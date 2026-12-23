import Canon.NumberTheory.PAdicHodge.TateSen.Formalism
import Canon.NumberTheory.PAdicHodge.Sen.CRepresentation
import Canon.NumberTheory.PAdicHodge.Sen.CyclotomicTower
import Canon.NumberTheory.PAdicHodge.Representation
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.FieldTheory.Galois.Profinite

open Filter Topology CategoryTheory

noncomputable section

universe u

attribute [local instance] krullTopology_t2

namespace TateSen

/-- Sen's situation: the Tate–Sen inputs for `G₀ = G_K`, `K` a `p`-adic field, `A` the ring of
integers of a finite extension of `ℚ_p` inside `K`, `ψ : G_K → A^×` continuous and infinitely
ramified with splitting field `K_∞ = K̄^{ker ψ}`, `Λ̃ = C_K`, `v(x) = -log_p ‖x‖`, `v(p) = 1`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and p. 237,
prose ('Sen's situation').
Catalogue: nt-con-sen-s-situation. -/
structure SenSituation (p : ℕ) [Fact p.Prime] (K Kbar C A : Type*) [Field K] [NormedField Kbar]
    [Algebra K Kbar] [IsGalois K Kbar] [NormedField C] [NormedAlgebra Kbar C] [Algebra K C]
    [IsScalarTower K Kbar C] [MulSemiringAction Gal(Kbar/K) C] [CommRing A] [IsDomain A]
    [Algebra ℤ_[p] A] [TopologicalSpace A] [Algebra A C] [SMulCommClass Gal(Kbar/K) A C] where
  /-- Input 1 for `G₀ = G_K`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  groupData : GroupData p Gal(Kbar/K) A
  /-- Input 2 for `Λ̃ = C`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  valuedAlgebra : ValuedAlgebra p Gal(Kbar/K) A C
  /-- `K̄` is an algebraic closure of `K`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  isAlgClosed : IsAlgClosed Kbar
  /-- `K̄` is dense in `C` (complete by `valuedAlgebra.complete`).
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  denseRange : DenseRange (algebraMap Kbar C)
  /-- The action of `G_K` on `C` extends its action on `K̄`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  smul_algebraMap (g : Gal(Kbar/K)) (x : Kbar) : g • algebraMap Kbar C x = algebraMap Kbar C (g x)
  /-- `‖p‖ = p⁻¹`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  norm_p : ‖(p : C)‖ = (p : ℝ)⁻¹
  /-- `v = -log_p ‖·‖` off `0`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  v_eq (x : C) (hx : x ≠ 0) : valuedAlgebra.v x = ((-Real.logb p ‖x‖ : ℝ) : WithTop ℝ)
  /-- The valuation of `K`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  valuationField : ValuationField K
  /-- `K` is a `p`-adic field.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  isPAdicField : valuationField.IsPAdicField p
  /-- `v` restricts on `K` to a valuation equivalent to that of `K`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  v_le_iff (x y : K) : valuationField.v x ≤ valuationField.v y ↔
    valuedAlgebra.v (algebraMap K C x) ≤ valuedAlgebra.v (algebraMap K C y)
  /-- `A` is a discrete valuation ring.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  isDVR : IsDiscreteValuationRing A
  /-- `A` is finite over `ℤ_p`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  finite : Module.Finite ℤ_[p] A
  /-- `A` embeds into `C`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  injective : Function.Injective (algebraMap A C)
  /-- `A` lies in `K`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  range_subset : Set.range (algebraMap A C) ⊆ Set.range (algebraMap K C)
  /-- `ψ` is infinitely ramified: `e(K_∞/K)` is unbounded, `K_∞ = K̄^{H₀}`.
  See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and
  p. 237, prose ('Sen's situation').
  Catalogue: nt-con-sen-s-situation. -/
  infinitelyRamified (e : ℕ) : ∃ x ∈ IntermediateField.fixedField groupData.H₀, x ≠ 0 ∧
    ∀ (y : K) (n : ℕ), 0 < n → n ≤ e →
      valuedAlgebra.v (algebraMap Kbar C (x ^ n)) ≠ valuedAlgebra.v (algebraMap K C y)

namespace SenSituation

variable {p : ℕ} [Fact p.Prime] {K Kbar C A : Type*} [Field K] [NormedField Kbar]
  [Algebra K Kbar] [IsGalois K Kbar] [NormedField C] [NormedAlgebra Kbar C] [Algebra K C]
  [IsScalarTower K Kbar C] [MulSemiringAction Gal(Kbar/K) C] [CommRing A] [IsDomain A]
  [Algebra ℤ_[p] A] [TopologicalSpace A] [Algebra A C] [SMulCommClass Gal(Kbar/K) A C]
  (S : SenSituation p K Kbar C A) (L : IntermediateField K Kbar)

/-- `K_∞ = K̄^{H₀}`, `H₀ = ker ψ`: the splitting field of `ψ`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and p. 237,
prose ('Sen's situation').
Catalogue: nt-con-sen-s-situation. -/
def kInfty : IntermediateField K Kbar := IntermediateField.fixedField S.groupData.H₀

/-- `K_n = K_∞^{Γ_n}`: the fixed field of `ψ⁻¹(Γ_n)`, `Γ_n = p^n Γ`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and p. 237,
prose ('Sen's situation').
Catalogue: nt-con-sen-s-situation. -/
def layer (n : ℕ) : IntermediateField K Kbar :=
  IntermediateField.fixedField (Subgroup.closure (S.groupData.ψ ⁻¹' S.groupData.gammaPow n))

/-- `L_∞ = L K_∞`, fixed by `H = G ∩ H₀` for `G = G_L`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and p. 237,
prose ('Sen's situation').
Catalogue: nt-con-sen-s-situation. -/
def tower : IntermediateField K Kbar := L ⊔ S.kInfty

/-- `L_n = L K_n`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §14.1, p. 235 and p. 237,
prose ('Sen's situation').
Catalogue: nt-con-sen-s-situation. -/
def towerLayer (n : ℕ) : IntermediateField K Kbar := L ⊔ S.layer n

/-- Tate's normalized trace `R_{M,n} : M = L_∞ → L_n`, `x ↦ p^{-(m-n)} Tr_{L_m/L_n}(x)` for
`x ∈ L_m`: the normalized trace of `K̄` over `L_n` (an `L_n`-linear retraction) on `L_∞`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 237-238, prose
(unnumbered, preceding Lemma 14.1.4).
Catalogue: nt-con-normalized-trace-tate-s-method. -/
def normalizedTrace (n : ℕ) : S.tower L →ₗ[K] S.towerLayer L n :=
  haveI := S.isPAdicField.charZero
  haveI : CharZero (S.towerLayer L n) :=
    charZero_of_injective_algebraMap (algebraMap K (S.towerLayer L n)).injective
  haveI : Algebra.IsIntegral (S.towerLayer L n) Kbar :=
    Algebra.IsIntegral.tower_top (R := K) (S := S.towerLayer L n) (T := Kbar)
  ((Algebra.normalizedTrace (S.towerLayer L n) Kbar).restrictScalars K).comp
    (S.tower L).val.toLinearMap

/-- `R̂_{M,n} : L̂_∞ → L_n`, the extension of `R_{M,n}` by continuity: `R̂(x) = lim R(y)` as
`y ∈ L_∞ ⊆ C` tends to `x` (on `C`, junk off the closure `L̂_∞ = C^H` of `L_∞`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 238, prose (unnumbered,
following Lemma 14.1.4).
Catalogue: nt-con-completed-normalized-trace-r-m-n-and-the-splitting-l-l-n-ker. -/
def completedNormalizedTrace (n : ℕ) (x : C) : C :=
  limUnder (comap (fun y : S.tower L => algebraMap Kbar C y) (𝓝 x))
    fun y => algebraMap Kbar C (S.normalizedTrace L n y)

/-- `ker R̂_{M,n} ⊆ L̂_∞ = C^H`, `H = G_{L_∞}`, the complement of `L_n` in `L̂_∞ = L_n ⊕ ker R̂`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 238, prose (unnumbered,
following Lemma 14.1.4).
Catalogue: nt-con-completed-normalized-trace-r-m-n-and-the-splitting-l-l-n-ker. -/
def completedNormalizedTraceKernel (n : ℕ) : Set C :=
  {x | (∀ h ∈ (S.tower L).fixingSubgroup, h • x = x) ∧ S.completedNormalizedTrace L n x = 0}

end SenSituation

end TateSen

/-- `Rep_F(Γ)`, `Γ = Gal(F/K)`: finite-dimensional `F`-vector spaces with a continuous semilinear
action of `Γ` (`F ⊆ K̄` with the subspace topology), `F`-linear `Γ`-equivariant maps.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §15, prose.
Catalogue: nt-def-continuous-semilinear-representations-of-over-k-infty. -/
abbrev IntermediateField.ContinuousSemilinearRepCat {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] [TopologicalSpace Kbar] (F : IntermediateField K Kbar) : Type _ :=
  (SemilinearModuleCat.continuousFiniteDimensional F Gal(F/K)).FullSubcategory

/-- `S_F`: pairs consisting of a finite-dimensional `F`-vector space and an `F`-linear
endomorphism of it, with morphisms the linear maps intertwining the endomorphisms
(finite-dimensional `F[X]`-modules); `S_{K_∞}` for `F = K_∞`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 264, prose (unnumbered,
preceding Proposition 15.1.12).
Catalogue: nt-con-the-category-s-k-infty-and-the-functor-d-d-theta-d. -/
abbrev FGModuleCat.EndoCat (F : Type u) [Field F] : Type _ :=
  Endofunctor.Algebra (𝟭 (FGModuleCat.{u} F))

namespace SemilinearModuleCat

variable (p : ℕ) [Fact p.Prime] {K Kbar C : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  [Field C] [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C] [SMulCommClass Gal(Kbar/K) ℚ_[p] C]

/-- `D_Sen(W)`: the `w ∈ W^H`, `H = G_{K_∞}`, `K_∞ = K(μ_{p^∞})`, lying in a finitely generated
`G_K`-stable `K`-subspace (`K = C^{G_K}`); a `K_∞`-subspace, `K_∞` acting through an embedding
`ι : K̄ → C` with `g ∘ ι = ι ∘ g` (`hC`); the unique `G_K`-stable `K_∞`-form of `W` (Thm 15.1.2).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Theorem 15.1.2 and
surrounding prose.
Catalogue: nt-con-sen-operator-functor-d-sen. -/
def senModule [Algebra Kbar C]
    (hC : ∀ (g : Gal(Kbar/K)) (x : Kbar), g • algebraMap Kbar C x = algebraMap Kbar C (g x))
    (W : SemilinearModuleCat C Gal(Kbar/K)) [Module (IntermediateField.pPowCyclotomic p K Kbar) W]
    [IsScalarTower (IntermediateField.pPowCyclotomic p K Kbar) C W] :
    Submodule (IntermediateField.pPowCyclotomic p K Kbar) W where
  carrier := {w | (∀ h ∈ (IntermediateField.pPowCyclotomic p K Kbar).fixingSubgroup,
      W.act h w = w) ∧ ∃ N : Submodule (FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)) W,
      N.FG ∧ w ∈ N ∧ ∀ (g : Gal(Kbar/K)), ∀ x ∈ N, W.act g x ∈ N}
  add_mem' := by
    rintro a b ⟨ha, N, hN, haN, hNs⟩ ⟨hb, M, hM, hbM, hMs⟩
    refine ⟨fun h hh => by rw [map_add, ha h hh, hb h hh], N ⊔ M, hN.sup hM,
      Submodule.add_mem_sup haN hbM, fun g x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    simpa only [map_add] using Submodule.add_mem_sup (hNs g y hy) (hMs g z hz)
  zero_mem' := ⟨fun _ _ => map_zero _, ⊥, Submodule.fg_bot, Submodule.zero_mem _,
    fun g x hx => by rw [(Submodule.mem_bot _).1 hx, map_zero]; exact Submodule.zero_mem _⟩
  smul_mem' a w := by
    rintro ⟨hw, N, hN, hwN, hNs⟩
    have hact : ∀ (g : Gal(Kbar/K)) (b : Kbar) (x : W),
        W.act g (algebraMap Kbar C b • x) = algebraMap Kbar C (g b) • W.act g x := fun g b x => by
      rw [W.act_smul, hC]
    have ha : IsIntegral K (a : Kbar) := by
      have : Algebra.IsIntegral K (IntermediateField.pPowCyclotomic p K Kbar) := by
        unfold IntermediateField.pPowCyclotomic
        refine (IntermediateField.isAlgebraic_adjoin fun x hx => ?_).isIntegral
        obtain ⟨n, hn⟩ := hx
        exact .of_pow (pow_pos (Fact.out : p.Prime).pos n) (hn ▸ isIntegral_one)
      exact (isIntegral_algebraMap_iff Subtype.val_injective).2 (Algebra.IsIntegral.isIntegral a)
    have hfin : (Set.range fun g : Gal(Kbar/K) => g (a : Kbar)).Finite :=
      ((minpoly K (a : Kbar)).rootSet_finite Kbar).subset <| by
        rintro _ ⟨g, rfl⟩
        rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero ha), Polynomial.aeval_algEquiv,
          AlgHom.comp_apply, minpoly.aeval, map_zero]
    have := hfin.to_subtype
    let f : Set.range (fun g : Gal(Kbar/K) => g (a : Kbar)) →
        W →ₗ[FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)] W := fun b =>
      (LinearMap.lsmul C W (algebraMap Kbar C b)).restrictScalars _
    have hsmul : a • w = algebraMap Kbar C a • w := by
      rw [← algebraMap_smul C a w]; rfl
    refine ⟨fun h hh => ?_, ⨆ b, N.map (f b), Submodule.fg_iSup _ fun b => hN.map _,
      ?_, fun g x hx => ?_⟩
    · rw [hsmul, hact, hw h hh, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh a a.2]
    · rw [hsmul]
      exact Submodule.mem_iSup_of_mem ⟨a, 1, rfl⟩ ⟨w, hwN, rfl⟩
    · refine Submodule.iSup_induction _ (motive := fun x => W.act g x ∈ ⨆ b, N.map (f b)) hx
        (fun b x hx => ?_) (by simpa only [map_zero] using Submodule.zero_mem _)
        fun x y hx hy => by simpa only [map_add] using Submodule.add_mem _ hx hy
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨_, g', rfl⟩ := b
      exact Submodule.mem_iSup_of_mem ⟨g (g' a), g * g', rfl⟩
        ⟨W.act g y, hNs g y hy, (hact g _ y).symm⟩

variable [TopologicalSpace Kbar] [Algebra ℚ_[p] K]

open Classical in
/-- Sen's operator `Θ_D(d) = lim_{γ → 1, γ ≠ 1} (γd - d)/log χ(γ)`, `D ∈ Rep_F(Γ)`, `Γ = Gal(F/K)`,
`F = K_∞`, `χ` the cyclotomic character (limit in the canonical topology of `D`; `0` if `Γ` is
discrete); `γ = exp(log χ(γ) Θ_D)` near `1` (Theorem 15.1.7).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 264, prose (unnumbered,
preceding Proposition 15.1.12).
Catalogue: nt-con-the-category-s-k-infty-and-the-functor-d-d-theta-d. -/
def senOperator (F : IntermediateField K Kbar) (D : SemilinearModuleCat F Gal(F/K)) (d : D) : D :=
  letI := moduleTopology F D
  if (𝓝[≠] (1 : Gal(F/K))).NeBot then
    limUnder (𝓝[≠] (1 : Gal(F/K))) fun γ =>
      algebraMap K F (algebraMap ℚ_[p] K (cyclotomicCharacter.log p K F γ)⁻¹) • (D.act γ d - d)
  else 0

end SemilinearModuleCat
