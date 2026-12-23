import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Topology.Defs.Basic

open TensorProduct Module
noncomputable section

variable (p : ℕ) {L₀ : Type*} [Field L₀] (σ : L₀ →+* L₀) [RingHomSurjective σ] (G : Type*) [Group G]
  [MulSemiringAction G L₀]

/-- The underlying `(φ, N, G)`-module of a filtered module: an `L₀`-space `D`, an injective
`σ`-semilinear `φ` (`σ` surjective, so bijective), linear `N` with `N φ = p φ N`, and a semilinear
`G`-action commuting with both.
See more: Fontaine, *Représentations p-adiques semi-stables*, Définition 4.3.2 (p. 148).
Catalogue: nt-def-filtered-n-module. -/
structure PhiNGModule (D : Type*) [AddCommGroup D] [Module L₀ D] where
  /-- The Frobenius `φ`. -/
  phi : D →ₛₗ[σ] D
  phi_injective : Function.Injective phi
  /-- The monodromy operator `N`. -/
  monodromy : D →ₗ[L₀] D
  monodromy_phi : ∀ d, monodromy (phi d) = p • phi (monodromy d)
  /-- The semilinear action of `G`. -/
  act : (g : G) → D →ₛₗ[MulSemiringAction.toRingHom G L₀ g] D
  act_one : ∀ d, act 1 d = d
  act_mul : ∀ g h d, act (g * h) d = act g (act h d)
  act_phi : ∀ g d, act g (phi d) = phi (act g d)
  act_monodromy : ∀ g d, act g (monodromy d) = monodromy (act g d)

variable (L : Type*) [Field L] [Algebra L₀ L] [MulSemiringAction G L]
  (hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a)

variable {G} in
/-- `g ∈ G` acting on `L`, `L₀`-semilinearly (`hG`: `L₀ → L` is equivariant); `g ⊗ g` acts on `D_L`.
See more: Fontaine, *Représentations p-adiques semi-stables*, Définition 4.3.2 (p. 148).
Catalogue: nt-def-filtered-n-module. -/
def PhiNGModule.galoisSemilinear (g : G) : L →ₛₗ[MulSemiringAction.toRingHom G L₀ g] L where
  toFun x := g • x
  map_add' := smul_add g
  map_smul' a x := by
    simp only [Algebra.smul_def, smul_mul', MulSemiringAction.toRingHom_apply, hG]

/-- A filtered `(φ, N, G_{L/K})`-module: a `(φ, N, G)`-module `D` with a decreasing, exhaustive,
separated filtration `(Fil^i D_L)_{i ∈ ℤ}` of `D_L = L ⊗_{L₀} D` by `G`-stable `L`-subspaces.
See more: Fontaine, *Représentations p-adiques semi-stables*, Définition 4.3.2 (p. 148).
Catalogue: nt-def-filtered-n-module. -/
structure FilteredPhiNModule (D : Type*) [AddCommGroup D] [Module L₀ D]
    extends PhiNGModule p σ G D where
  /-- The filtration `Fil^i D_L`. -/
  fil : ℤ → Submodule L (L ⊗[L₀] D)
  fil_antitone : Antitone fil
  iSup_fil : ⨆ i, fil i = ⊤
  iInf_fil : ⨅ i, fil i = ⊥
  map_mem_fil : ∀ g i x, x ∈ fil i →
    TensorProduct.map (PhiNGModule.galoisSemilinear L hG g) (act g) x ∈ fil i

namespace FilteredPhiNModule

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  (F : ℤ → Submodule K V) (F' : ℤ → Submodule K V')

/-- The tensor filtration `Fil^i(V ⊗ V') = Σ_{a + b = i} Fil^a V ⊗ Fil^b V'` (on `D_L ⊗_L D'_L`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.3.4 (p. 149).
Catalogue: nt-con-tensor-product-internal-hom-and-unit-object-for-mf-l-k-n. -/
def tensorFil (i : ℤ) : Submodule K (V ⊗[K] V') :=
  ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K V V') (F a) (F' (i - a))

/-- The internal-Hom filtration `Fil^i Hom(V, V') = {η | η(Fil^j V) ⊆ Fil^{i+j} V' for all j}`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.3.4 (p. 149).
Catalogue: nt-con-tensor-product-internal-hom-and-unit-object-for-mf-l-k-n. -/
def homFil (i : ℤ) : Submodule K (V →ₗ[K] V') :=
  ⨅ (j : ℤ) (x ∈ F j), (F' (i + j)).comap (LinearMap.applyₗ x)

/-- The filtration of the unit object on `L ⊗_{L₀} L₀ = L`: `Fil^i = L` (`i ≤ 0`), `0` (`i > 0`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.3.4 (p. 149).
Catalogue: nt-con-tensor-product-internal-hom-and-unit-object-for-mf-l-k-n. -/
def unitFil (i : ℤ) : Submodule K K := if i ≤ 0 then ⊤ else ⊥

/-- The filtration of the dual `D* = Hom(D, L₀)`: the internal-Hom filtration into the unit object.
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.3.4, unnumbered (p. 149).
Catalogue: nt-con-dual-d-hom-d-l-0-of-a-filtered-n-g-l-k-module. -/
def dualFil : ℤ → Submodule K (V →ₗ[K] K) := homFil F unitFil

/-- `η_L` is strictly compatible with the filtrations: `η(Fil^i V) = η(V) ∩ Fil^i V'` for all `i`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.3.3 (p. 149).
Catalogue: nt-def-strictly-compatible-with-filtrations. -/
def IsStrict (η : V →ₗ[K] V') : Prop :=
  ∀ i, (F i).map η = LinearMap.range η ⊓ F' i

/-- The Hodge polygon of a filtered finite-dimensional space, on `[0, dim V]`: it starts at `0`
and has slope `i` on `[dim V - dim Fil^i, dim V - dim Fil^{i+1}]` (the jumps, in increasing order).
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.4.6, Remarque (p. 152).
Catalogue: nt-def-hodge-polygon-3. -/
def hodgePolygon (x : ℝ) : ℝ :=
  ∑ᶠ i : ℤ, (i : ℝ) * (min x ((finrank K V : ℝ) - finrank K (F (i + 1)))
    - min x ((finrank K V : ℝ) - finrank K (F i)))

/-- `t_H(W) = Σ_i i · dim gr^i W` for the filtration induced on a subspace `W`.
See more: Fontaine, *Représentations p-adiques semi-stables*, Définition 4.4.3 (p. 151).
Catalogue: nt-def-weakly-admissible-filtered-n-module. -/
def tH (W : Submodule K V) : ℤ :=
  ∑ᶠ i : ℤ, i * ((finrank K ↥(W ⊓ F i) : ℤ) - finrank K ↥(W ⊓ F (i + 1)))

/-- `t_N(W) = v(det ψ)` for a `σ`-semilinear `ψ` on a finite-dimensional `W`: `v` of the determinant
of the matrix of `ψ` in `Module.finBasis`. `v` is any additive valuation of `L₀` and `σ` any ring
endomorphism; the source takes `v = v_p` with `v(p) = 1` and `σ` the Frobenius, so `v ∘ σ = v`.
The value is basis-independent when `v ∘ σ = v`; otherwise it depends on `Module.finBasis`.
See more: Fontaine, *Représentations p-adiques semi-stables*, Définition 4.4.3 (p. 151).
Catalogue: nt-def-weakly-admissible-filtered-n-module. -/
def tN {σ : L₀ →+* L₀} (v : AddValuation L₀ (WithTop ℤ)) {W : Type*} [AddCommGroup W] [Module L₀ W]
    [Module.Finite L₀ W] (ψ : W →ₛₗ[σ] W) : ℤ :=
  (v (Matrix.of fun i j ↦ (Module.finBasis L₀ W).repr (ψ (Module.finBasis L₀ W j)) i).det).untopD 0

/-- The Newton polygon of the isocrystal `(D, φ)` on `[0, dim D]`: the lower convex hull of the
points `(dim W, t_N(W))` over the `φ`-stable subspaces `W` (`0` off `[0, dim D]`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.4.6, Remarque (p. 152).
Catalogue: nt-def-newton-polygon-2. -/
def newtonPolygon {σ : L₀ →+* L₀} (v : AddValuation L₀ (WithTop ℤ)) {D : Type*} [AddCommGroup D]
    [Module L₀ D] [FiniteDimensional L₀ D] (φ : D →ₛₗ[σ] D) (x : ℝ) : ℝ :=
  sInf {y | ∃ (W₁ W₂ : Submodule L₀ D) (h₁ : ∀ d ∈ W₁, φ d ∈ W₁) (h₂ : ∀ d ∈ W₂, φ d ∈ W₂) (c : ℝ),
    0 ≤ c ∧ c ≤ 1 ∧ x = (1 - c) * (finrank L₀ W₁ : ℝ) + c * (finrank L₀ W₂ : ℝ) ∧
      y = (1 - c) * (tN v (φ.restrict h₁) : ℝ) + c * (tN v (φ.restrict h₂) : ℝ)}

variable {p σ G L hG} {D : Type*} [AddCommGroup D] [Module L₀ D]

/-- Weak admissibility: `D` is discrete, `t_H(D) = t_N(D)`, and `t_H(D') ≤ t_N(D')` for every
subobject `D'` (a `φ`-, `N`-, `G`-stable subspace; `D'_L ⊆ D_L` carries the induced filtration).
See more: Fontaine, *Représentations p-adiques semi-stables*, Définition 4.4.3 (p. 151).
Catalogue: nt-def-weakly-admissible-filtered-n-module. -/
def IsWeaklyAdmissible [TopologicalSpace G] (v : AddValuation L₀ (WithTop ℤ))
    [FiniteDimensional L₀ D] (M : FilteredPhiNModule p σ G L hG D) : Prop :=
  (∀ d, IsOpen {g : G | M.act g d = d}) ∧ tH M.fil ⊤ = tN v M.phi ∧
    ∀ (W : Submodule L₀ D) (hφ : ∀ d ∈ W, M.phi d ∈ W), (∀ d ∈ W, M.monodromy d ∈ W) →
      (∀ g, ∀ d ∈ W, M.act g d ∈ W) → tH M.fil (W.baseChange L) ≤ tN v (M.phi.restrict hφ)

end FilteredPhiNModule

namespace PhiNGModule

variable {p σ G} {D : Type*} [AddCommGroup D] [Module L₀ D]

/-- `D` is semi-stable over `L` (`I` the inertia group `I_L`): discrete, and `I` acts trivially.
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.4.8, unnumbered (p. 153).
Catalogue: nt-def-d-semi-stable-sur-l-and-d-a-bonne-r-duction-sur-l. -/
def IsSemistableOver [TopologicalSpace G] (M : PhiNGModule p σ G D) (I : Subgroup G) : Prop :=
  (∀ d, IsOpen {g : G | M.act g d = d}) ∧ ∀ g ∈ I, ∀ d, M.act g d = d

/-- `D` has good reduction over `L`: semi-stable over `L` with `N = 0`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.4.8, unnumbered (p. 153).
Catalogue: nt-def-d-semi-stable-sur-l-and-d-a-bonne-r-duction-sur-l. -/
def HasGoodReductionOver [TopologicalSpace G] (M : PhiNGModule p σ G D) (I : Subgroup G) : Prop :=
  M.IsSemistableOver I ∧ M.monodromy = 0

variable {L₀' : Type*} [Field L₀'] [Algebra L₀ L₀']

/-- A ring endomorphism `τ'` of `L₀'` extending `τ` of `L₀` (a Frobenius `σ'` of `L₀'` extending
`σ`, or `g ∈ G`), as a `τ`-semilinear map over `L₀`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.4.10, Remarque (p. 154).
Catalogue: nt-con-the-associated-object-d-hat-over-the-completed-maximal-unram. -/
def frobeniusSemilinear {τ : L₀ →+* L₀} (τ' : L₀' →+* L₀')
    (hτ : ∀ a, τ' (algebraMap L₀ L₀' a) = algebraMap L₀ L₀' (τ a)) : L₀' →ₛₗ[τ] L₀' where
  toFun := τ'
  map_add' := map_add τ'
  map_smul' a x := by simp only [Algebra.smul_def, map_mul, hτ]

/-- `τ' ⊗ f` on `L₀' ⊗_{L₀} D`, for `τ'` extending `τ` and a `τ`-semilinear `f`: a `τ'`-semilinear
map over `L₀'` (the Frobenius `σ' ⊗ φ` and the action `g ⊗ g` of `D̂ = L₀' ⊗_{L₀} D`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.4.10, Remarque (p. 154).
Catalogue: nt-con-the-associated-object-d-hat-over-the-completed-maximal-unram. -/
def baseChangeSemilinear {τ : L₀ →+* L₀} (τ' : L₀' →+* L₀')
    (hτ : ∀ a, τ' (algebraMap L₀ L₀' a) = algebraMap L₀ L₀' (τ a)) (f : D →ₛₗ[τ] D) :
    L₀' ⊗[L₀] D →ₛₗ[τ'] L₀' ⊗[L₀] D where
  toFun := TensorProduct.map (frobeniusSemilinear τ' hτ) f
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul a d =>
      simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul, smul_eq_mul, frobeniusSemilinear,
        LinearMap.coe_mk, AddHom.coe_mk, map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

variable [MulSemiringAction G L₀'] in
/-- The base change `D̂ = L₀' ⊗_{L₀} D` of a `(φ, N, G)`-module along `L₀ → L₀'` (`G`-equivariant):
Frobenius `σ' ⊗ φ` (`σ'` a bijective endomorphism of `L₀'` extending `σ`, commuting with `G`),
monodromy `1 ⊗ N`, and `g ∈ G` acting by `g ⊗ g`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.4.10, Remarque (p. 154).
Catalogue: nt-con-the-associated-object-d-hat-over-the-completed-maximal-unram. -/
def baseChange (M : PhiNGModule p σ G D) (σ' : L₀' →+* L₀') [RingHomSurjective σ']
    (hσ : ∀ a, σ' (algebraMap L₀ L₀' a) = algebraMap L₀ L₀' (σ a))
    (hG' : ∀ (g : G) (a : L₀), algebraMap L₀ L₀' (g • a) = g • algebraMap L₀ L₀' a)
    (hσG : ∀ (g : G) (a : L₀'), σ' (g • a) = g • σ' a) :
    PhiNGModule p σ' G (L₀' ⊗[L₀] D) where
  phi := baseChangeSemilinear (τ := σ) σ' hσ M.phi
  phi_injective := by
    classical
    let eσ := RingEquiv.ofBijective σ ⟨σ.injective, RingHomSurjective.is_surjective⟩
    let eσ' := RingEquiv.ofBijective σ' ⟨σ'.injective, RingHomSurjective.is_surjective⟩
    have hσσ : ∀ c, σ (eσ.symm c) = c := eσ.apply_symm_apply
    let b := Basis.ofVectorSpace L₀ D
    let κ : D →ₛₗ[σ] (Basis.ofVectorSpaceIndex L₀ D →₀ L₀) :=
      { toFun := fun d => (b.repr d).mapRange σ (map_zero σ)
        map_add' := fun d e => by rw [map_add]; exact Finsupp.mapRange_add (map_add σ) _ _
        map_smul' := fun c d => by
          ext i
          simp only [map_smul, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, map_mul] }
    let κ' : (Basis.ofVectorSpaceIndex L₀ D →₀ L₀) →ₛₗ[(eσ.symm : L₀ →+* L₀)] D :=
      { toFun := fun f => b.repr.symm (f.mapRange eσ.symm (map_zero eσ.symm))
        map_add' := fun f f' => by rw [← map_add, Finsupp.mapRange_add (map_add eσ.symm)]
        map_smul' := fun c f => by
          rw [← LinearEquiv.map_smul]
          congr 1
          ext i
          simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]
          rfl }
    have hκ : ∀ d, κ' (κ d) = d := fun d => by
      change b.repr.symm (((b.repr d).mapRange σ (map_zero σ)).mapRange eσ.symm
        (map_zero eσ.symm)) = d
      rw [← b.repr.symm_apply_apply d]
      congr 1
      ext i
      simp only [Finsupp.mapRange_apply, LinearEquiv.apply_symm_apply]
      exact eσ.symm_apply_apply _
    have hκ' : ∀ f, κ (κ' f) = f := fun f => by
      change (b.repr (b.repr.symm (f.mapRange eσ.symm (map_zero eσ.symm)))).mapRange σ
        (map_zero σ) = f
      ext i
      simp only [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, hσσ]
    let ℓ := Finsupp.linearCombination L₀ (fun i => M.phi (b i))
    have hℓ : ∀ f, ℓ f = M.phi (κ' f) := fun f => by
      induction f using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add f f' hf hf' => simp only [map_add, hf, hf']
      | single i c =>
        change ℓ (Finsupp.single i c) =
          M.phi (b.repr.symm ((Finsupp.single i c).mapRange eσ.symm (map_zero eσ.symm)))
        simp only [ℓ, Finsupp.linearCombination_single, Finsupp.mapRange_single,
          Basis.repr_symm_single, map_smulₛₗ, hσσ]
    have hℓinj : Function.Injective ℓ := fun f f' h => by
      rw [hℓ, hℓ] at h
      rw [← hκ' f, ← hκ' f', M.phi_injective h]
    have hσs : ∀ a, eσ'.symm (algebraMap L₀ L₀' a) = algebraMap L₀ L₀' (eσ.symm a) := fun a =>
      eσ'.symm_apply_eq.2 (by
        change algebraMap L₀ L₀' a = σ' (algebraMap L₀ L₀' (eσ.symm a))
        rw [hσ, hσσ])
    let R := TensorProduct.map (frobeniusSemilinear (τ := σ) σ' hσ) κ
    let R' := TensorProduct.map
      (frobeniusSemilinear (τ := (eσ.symm : L₀ →+* L₀)) (eσ'.symm : L₀' →+* L₀') hσs) κ'
    have hR : ∀ x, R' (R x) = x := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a d =>
        simp only [R, R', TensorProduct.map_tmul, hκ]
        exact congrArg (· ⊗ₜ[L₀] d) (eσ'.symm_apply_apply a)
      | add x y hx hy => simp only [map_add, hx, hy]
    have hfac : ∀ x,
        baseChangeSemilinear (τ := σ) σ' hσ M.phi x =
          ℓ.lTensor L₀' (R x) :=
      fun x => by
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul a d =>
          simp only [R, LinearMap.lTensor_tmul, TensorProduct.map_tmul, hℓ, hκ]
          rfl
        | add x y hx hy => simp only [map_add, hx, hy]
    intro x y hxy
    rw [hfac, hfac] at hxy
    rw [← hR x, ← hR y, Module.Flat.lTensor_preserves_injective_linearMap ℓ hℓinj hxy]
  monodromy := M.monodromy.baseChange L₀'
  monodromy_phi x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul a d =>
      simp only [baseChangeSemilinear, frobeniusSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, LinearMap.baseChange_tmul, M.monodromy_phi,
        TensorProduct.tmul_smul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  act g := baseChangeSemilinear (τ := MulSemiringAction.toRingHom G L₀ g)
    (MulSemiringAction.toRingHom G L₀' g) (fun a => (hG' g a).symm) (M.act g)
  act_one x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a d =>
      simp only [baseChangeSemilinear, frobeniusSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, MulSemiringAction.toRingHom_apply, one_smul, M.act_one]
    | add x y hx hy => simp only [map_add, hx, hy]
  act_mul g h x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a d =>
      simp only [baseChangeSemilinear, frobeniusSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, MulSemiringAction.toRingHom_apply, mul_smul, M.act_mul]
    | add x y hx hy => simp only [map_add, hx, hy]
  act_phi g x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a d =>
      simp only [baseChangeSemilinear, frobeniusSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, MulSemiringAction.toRingHom_apply, hσG,
        M.act_phi]
    | add x y hx hy => simp only [map_add, hx, hy]
  act_monodromy g x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a d =>
      simp only [baseChangeSemilinear, frobeniusSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, MulSemiringAction.toRingHom_apply, LinearMap.baseChange_tmul,
        M.act_monodromy]
    | add x y hx hy => simp only [map_add, hx, hy]

end PhiNGModule

namespace FilteredPhiNModule

variable {p σ G L hG} {D : Type*} [AddCommGroup D] [Module L₀ D] {L₀' : Type*} [Field L₀']
  [Algebra L₀ L₀'] (L' : Type*) [Field L'] [Algebra L₀' L'] [Algebra L L'] [Algebra L₀ L']
  [IsScalarTower L₀ L₀' L'] [IsScalarTower L₀ L L']

variable (L L₀' D) in
/-- The map `D_L → L' ⊗_{L₀'} (L₀' ⊗_{L₀} D)`, `b ⊗ d ↦ b ⊗ (1 ⊗ d)`; the `L'`-span of the image
of `Fil^i D_L` is `Fil^i` of the base change (`L' ⊗_{L₀'} Δ = L' ⊗_L D_L`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.4, unnumbered (p. 161).
Catalogue: nt-con-base-change-of-a-filtered-n-module-relative-to-k-to-a-filter. -/
def baseChangeIncl : L ⊗[L₀] D →ₗ[L₀] L' ⊗[L₀'] (L₀' ⊗[L₀] D) :=
  ((TensorProduct.AlgebraTensorModule.cancelBaseChange L₀ L₀' L' L' D).symm.toLinearMap
    |>.restrictScalars L₀) ∘ₗ
    TensorProduct.map (IsScalarTower.toAlgHom L₀ L L').toLinearMap LinearMap.id

variable [MulSemiringAction G L₀'] [MulSemiringAction G L']

/-- The base change `Δ = L₀' ⊗_{L₀} D` of a finite-dimensional filtered `(φ, N, G)`-module along
`L₀ → L₀'` and `L → L'` (`L'` an `L₀'`-algebra; `L₀ → L₀' → L'` and `L₀ → L → L'` commute; all maps
`G`-equivariant): the `(φ, N, G)`-module `PhiNGModule.baseChange`, with `Fil^i Δ_{L'}` the
`L'`-span of `Fil^i D_L` in `Δ_{L'} = L' ⊗_{L₀'} Δ` (`= L' ⊗_L Fil^i D_L` in `L' ⊗_L D_L`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.4, unnumbered (p. 161);
§4.4.10, Remarque (p. 154).
Catalogue: nt-con-base-change-of-a-filtered-n-module-relative-to-k-to-a-filter,
nt-con-the-associated-object-d-hat-over-the-completed-maximal-unram. -/
def baseChange [FiniteDimensional L₀ D] (M : FilteredPhiNModule p σ G L hG D) (σ' : L₀' →+* L₀')
    [RingHomSurjective σ'] (hσ : ∀ a, σ' (algebraMap L₀ L₀' a) = algebraMap L₀ L₀' (σ a))
    (hG' : ∀ (g : G) (a : L₀), algebraMap L₀ L₀' (g • a) = g • algebraMap L₀ L₀' a)
    (hσG : ∀ (g : G) (a : L₀'), σ' (g • a) = g • σ' a)
    (hG'' : ∀ (g : G) (a : L₀'), algebraMap L₀' L' (g • a) = g • algebraMap L₀' L' a)
    (hGL : ∀ (g : G) (b : L), algebraMap L L' (g • b) = g • algebraMap L L' b) :
    FilteredPhiNModule p σ' G L' hG'' (L₀' ⊗[L₀] D) where
  toPhiNGModule := M.toPhiNGModule.baseChange σ' hσ hG' hσG
  fil i := Submodule.span L' (baseChangeIncl L D L₀' L' '' M.fil i)
  fil_antitone _ _ h := Submodule.span_mono (Set.image_mono (M.fil_antitone h))
  iSup_fil := by
    set j := baseChangeIncl (L₀ := L₀) L D L₀' L'
    have hj : ∀ y ∈ ⨆ i, M.fil i, j y ∈ ⨆ i, Submodule.span L' (j '' M.fil i) := fun y hy =>
      Submodule.iSup_induction _ (motive := fun y => j y ∈ ⨆ i, Submodule.span L' (j '' M.fil i))
        hy (fun i y hy => Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨y, hy, rfl⟩))
        (by simp only [map_zero, zero_mem])
        (fun y z hy hz => by simp only [map_add]; exact add_mem hy hz)
    refine Submodule.eq_top_iff'.2 fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul l y =>
      induction y using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | tmul a d =>
        have h1 : j (1 ⊗ₜ d) = (1 : L') ⊗ₜ[L₀'] ((1 : L₀') ⊗ₜ[L₀] d) := by
          simp only [j, baseChangeIncl, LinearMap.coe_comp, Function.comp_apply,
            TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_coe, id_eq,
            LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
        have h2 : l ⊗ₜ[L₀'] (a ⊗ₜ[L₀] d) = (l * algebraMap L₀' L' a) • j (1 ⊗ₜ d) := by
          rw [h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm, ← Algebra.smul_def,
            TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h2]
        exact Submodule.smul_mem _ _ (hj _ (by rw [M.iSup_fil]; exact Submodule.mem_top))
      | add y z hy hz => rw [TensorProduct.tmul_add]; exact add_mem hy hz
    | add x y hx hy => exact add_mem hx hy
  iInf_fil := by
    obtain ⟨_, ⟨i₀, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule L (L ⊗[L₀] D))).has_min
      (Set.range M.fil) ⟨_, 0, rfl⟩
    have h0 : M.fil i₀ = ⊥ := by
      rw [← M.iInf_fil]
      refine le_antisymm (le_iInf fun k => ?_) (iInf_le _ _)
      rcases le_total i₀ k with h | h <;> have := M.fil_antitone h <;>
        first | exact this | exact (eq_of_le_of_not_lt this (hmin _ ⟨k, rfl⟩)).ge
    refine eq_bot_iff.2 ((iInf_le _ i₀).trans ?_)
    rw [h0, Submodule.bot_coe, Set.image_singleton, map_zero, Submodule.span_zero_singleton]
  map_mem_fil g i x hx := by
    set j := baseChangeIncl (L₀ := L₀) L D L₀' L'
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      refine Submodule.subset_span ⟨_, M.map_mem_fil g i z hz, ?_⟩
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b d =>
        simp only [j, baseChangeIncl, LinearMap.coe_comp, Function.comp_apply,
          TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
          LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
          PhiNGModule.galoisSemilinear, PhiNGModule.baseChange, PhiNGModule.baseChangeSemilinear,
          PhiNGModule.frobeniusSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
          MulSemiringAction.toRingHom_apply, smul_one, IsScalarTower.coe_toAlgHom', hGL]
      | add z z' hz hz' => simp only [map_add, hz, hz']
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy =>
      have hT : ∀ y, TensorProduct.map (PhiNGModule.galoisSemilinear L' hG'' g)
          ((M.toPhiNGModule.baseChange σ' hσ hG' hσG).act g) (c • y) =
          (g • c) • TensorProduct.map (PhiNGModule.galoisSemilinear L' hG'' g)
            ((M.toPhiNGModule.baseChange σ' hσ hG' hσG).act g) y := fun y => by
        induction y using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | tmul l z =>
          simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul, PhiNGModule.galoisSemilinear,
            LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, smul_mul']
        | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
      rw [hT]
      exact Submodule.smul_mem _ _ hy

end FilteredPhiNModule
