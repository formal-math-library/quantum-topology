import Canon.NumberTheory.Automorphic.AdmissibleRepresentation.Global
import Canon.NumberTheory.Automorphic.FiniteFunction
import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.GKModule
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.PiTensorProduct

open MeasureTheory Filter
open scoped NNReal TensorProduct

noncomputable section

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R]

/-- `diag(a, 1) ∈ GL(2, R)` for a unit `a` of `R`: the element by which growth is measured.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 168.
Catalogue: nt-def-slowly-increasing-function. -/
def diagLeftUnit (a : Rˣ) : GL (Fin 2) R where
  val := diagonal ![(a : R), 1]
  inv := diagonal ![((a⁻¹ : Rˣ) : R), 1]
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one,
        Units.mul_inv, mul_one]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one,
        Units.inv_mul, mul_one]

end Matrix.GeneralLinearGroup

namespace AutomorphicForm.GLTwo

open Matrix.GeneralLinearGroup

variable {A : Type*} [CommRing A] [TopologicalSpace A] (absI : Aˣ →* ℝ≥0)

/-- The slowly increasing `φ` on `G_A`: for every compact `Ω ⊆ G_A` and `c > 0` there are `M₁`,
`M₂` with `|φ(diag(a, 1) g)| ≤ M₂ |a|^{M₁}` for `g ∈ Ω` and `a ∈ I` with `|a| ≥ c`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 168.
Catalogue: nt-def-slowly-increasing-function. -/
def slowlyIncreasing : Submodule ℂ (GL (Fin 2) A → ℂ) where
  carrier := {φ | ∀ Ω : Set (GL (Fin 2) A), IsCompact Ω → ∀ c : ℝ, 0 < c → ∃ M₁ M₂ : ℝ,
    ∀ g ∈ Ω, ∀ a : Aˣ, c ≤ absI a → ‖φ (diagLeftUnit a * g)‖ ≤ M₂ * (absI a : ℝ) ^ M₁}
  zero_mem' _ _ _ _ := ⟨0, 0, fun _ _ _ _ => by simp only [Pi.zero_apply, norm_zero, zero_mul,
    le_refl]⟩
  add_mem' {φ ψ} hφ hψ Ω hΩ c hc := by
    obtain ⟨M₁, M₂, h₁⟩ := hφ Ω hΩ c hc
    obtain ⟨N₁, N₂, h₂⟩ := hψ Ω hΩ c hc
    refine ⟨max M₁ N₁, |M₂| * c ^ (M₁ - max M₁ N₁) + |N₂| * c ^ (N₁ - max M₁ N₁),
      fun g hg a ha => ?_⟩
    have hx : 0 < (absI a : ℝ) := hc.trans_le ha
    have e (L L₂ : ℝ) (hL : L ≤ max M₁ N₁) : L₂ * (absI a : ℝ) ^ L ≤
        |L₂| * c ^ (L - max M₁ N₁) * (absI a : ℝ) ^ max M₁ N₁ := by
      rw [← sub_add_cancel L (max M₁ N₁), Real.rpow_add hx, ← mul_assoc, add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_nonpos hc
        ha (by linarith)) (Real.rpow_nonneg hx.le _) (abs_nonneg _)) (Real.rpow_nonneg hx.le _)
    exact (norm_add_le _ _).trans ((add_le_add ((h₁ g hg a ha).trans (e M₁ M₂ (le_max_left _ _)))
      ((h₂ g hg a ha).trans (e N₁ N₂ (le_max_right _ _)))).trans_eq (by ring))
  smul_mem' r φ hφ Ω hΩ c hc := by
    obtain ⟨M₁, M₂, h⟩ := hφ Ω hΩ c hc
    refine ⟨M₁, ‖r‖ * M₂, fun g hg a ha => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h g hg a ha) (norm_nonneg r)

/-- `φ` is rapidly decreasing: the bound `|φ(diag(a, 1) g)| ≤ M₂ |a|^{M₁}` (`g ∈ Ω` compact,
`|a| ≥ c > 0`) holds for every real `M₁`, with `M₂` depending on `M₁`, `Ω`, `c`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 168.
Catalogue: nt-def-rapidly-decreasing-function. -/
def IsRapidlyDecreasing (φ : GL (Fin 2) A → ℂ) : Prop :=
  ∀ M₁ : ℝ, ∀ Ω : Set (GL (Fin 2) A), IsCompact Ω → ∀ c : ℝ, 0 < c → ∃ M₂ : ℝ,
    ∀ g ∈ Ω, ∀ a : Aˣ, c ≤ absI a → ‖φ (diagLeftUnit a * g)‖ ≤ M₂ * (absI a : ℝ) ^ M₁

/-- The local action `ρ(f_v)φ(g) = ∫_{G_v} φ(g h) f(h) dμ(h)` of the measure `f dμ` on `G_v`,
through `ι : G_v → G_A` (the inclusion of the `v`-component).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
def localHeckeAction {Gv : Type*} [Group Gv] [MeasurableSpace Gv] (ι : Gv →* GL (Fin 2) A)
    (μ : Measure Gv) (f : Gv → ℂ) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) : ℂ :=
  ∫ h, φ (g * ι h) * f h ∂μ

/-- `ρ(X)φ(g) = d/dt φ(g ι_v(exp(tX)))|_{t=0}` for `X ∈ 𝔤𝔩(2, F_v)` at an archimedean `v`:
`G_v = GL(2, F_v)` with `F_v = ℝ` or `ℂ`, `ι_v : G_v → G_A`, `exp` the matrix exponential.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
def lieDerivative {𝕜 : Type*} [RCLike 𝕜] (ι : GL (Fin 2) 𝕜 →* GL (Fin 2) A)
    (X : Matrix (Fin 2) (Fin 2) 𝕜) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) : ℂ :=
  deriv (fun t : ℝ => φ (g * ι (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) 0

section Enveloping

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ContDiff

/-- The archimedean completion `F_v` by the kind of the place: `ℝ` at a real place (`true`), `ℂ` at
a complex one (`false`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
def ArchCompletion : Bool → Type
  | true => ℝ
  | false => ℂ

set_option synthInstance.checkSynthOrder false in
/-- `F_v = ℝ` or `ℂ` as an `RCLike` field.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
instance ArchCompletion.instRCLike : ∀ b, RCLike (ArchCompletion b)
  | true => inferInstanceAs (RCLike ℝ)
  | false => inferInstanceAs (RCLike ℂ)

/-- `A_v = U(𝔤_v)` at a complex place `v`: `𝔤_v = ℂ ⊗_ℝ 𝔤𝔩(2, ℂ)`, the complexified Lie algebra of
`G_v = GL(2, ℂ)` (Mathlib's Lie base change of the real Lie algebra `𝔤𝔩(2, ℂ)`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
abbrev ComplexEnvelopingAlgebra : Type :=
  UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℂ)

/-- `A_v = U(𝔤_v)` at an archimedean place of kind `b`: at a real place the library's
`Real.GLTwo.EnvelopingAlgebra = U(𝔤𝔩(2, ℂ))` (`𝔤𝔩(2, ℂ) = ℂ ⊗_ℝ 𝔤𝔩(2, ℝ)`), at a complex place
`ComplexEnvelopingAlgebra`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
def ArchEnvelopingAlgebra : Bool → Type
  | true => Real.GLTwo.EnvelopingAlgebra
  | false => ComplexEnvelopingAlgebra

/-- `A_v` is a ring.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
instance ArchEnvelopingAlgebra.instRing : ∀ b, Ring (ArchEnvelopingAlgebra b)
  | true => inferInstanceAs (Ring Real.GLTwo.EnvelopingAlgebra)
  | false => inferInstanceAs (Ring ComplexEnvelopingAlgebra)

/-- `A_v` is a complex algebra.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
instance ArchEnvelopingAlgebra.instAlgebra : ∀ b, Algebra ℂ (ArchEnvelopingAlgebra b)
  | true => inferInstanceAs (Algebra ℂ Real.GLTwo.EnvelopingAlgebra)
  | false => inferInstanceAs (Algebra ℂ ComplexEnvelopingAlgebra)

/-- `X ∈ 𝔤𝔩(2, F_v)` as an element of `A_v`: at a real place `X` read in `𝔤𝔩(2, ℂ)`, at a complex
place `1 ⊗ X ∈ ℂ ⊗_ℝ 𝔤𝔩(2, ℂ)`, followed by `𝔤_v → U(𝔤_v)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
def archEnvelopingι : ∀ b, Matrix (Fin 2) (Fin 2) (ArchCompletion b) → ArchEnvelopingAlgebra b
  | true, X => UniversalEnvelopingAlgebra.ι ℂ ((X : Matrix (Fin 2) (Fin 2) ℝ).map ((↑) : ℝ → ℂ))
  | false, X => UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (X : Matrix (Fin 2) (Fin 2) ℂ))

/-- The action `ρ` of `A_v` on functions on `G_A` at an archimedean place `v` of kind `b`
(`ι : G_v → G_A`): an algebra map with `ρ(X)φ = d/dt φ(g ι(exp tX))|₀` (`lieDerivative`) for
`X ∈ 𝔤𝔩(2, F_v)` and every `φ` with `φ(g ι(·))` infinitely differentiable on `G_v` for all `g`
(read in the exponential chart `Y ↦ φ(g ι(exp Y))`, `Y ∈ 𝔤𝔩(2, F_v)`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
structure ArchEnvelopingAction (b : Bool) (ι : GL (Fin 2) (ArchCompletion b) →* GL (Fin 2) A) where
  /-- The action of `A_v`. -/ act : ArchEnvelopingAlgebra b →ₐ[ℂ] Module.End ℂ (GL (Fin 2) A → ℂ)
  /-- `ρ(X)φ = lieDerivative ι X φ` for `φ` smooth along `ι`. -/
  act_ι : ∀ (X : Matrix (Fin 2) (Fin 2) (ArchCompletion b)) (φ : GL (Fin 2) A → ℂ),
    (∀ g, ContDiff ℝ ∞ fun Y : Fin 2 → Fin 2 → ArchCompletion b =>
      φ (g * ι (Matrix.isUnit_exp (Matrix.of Y)).unit)) →
    act (archEnvelopingι b X) φ = lieDerivative ι X φ

variable {V : Type*}

/-- `A_S = ⊗_{v ∈ S} A_v` for a finite set `S` of archimedean places, `isReal v` the kind of `v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
abbrev EnvelopingAlgebraAt (isReal : V → Bool) (S : Finset V) : Type _ :=
  ⨂[ℂ] v : (S : Set V), ArchEnvelopingAlgebra (isReal v)

/-- The actions of the `A_v` (`v` archimedean of kind `isReal v`, `ι_v : G_v → G_A`) and of
`A_S = ⊗_{v ∈ S} A_v` (`S` finite) on functions on `G_A`: `ρ_v` as in `ArchEnvelopingAction`, and
`ρ(⊗_{v ∈ S} X_v) = ∏_{v ∈ S} ρ_v(X_v)` (composed in `S.toList` order).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
structure EnvelopingAction (isReal : V → Bool)
    (ι : ∀ v, GL (Fin 2) (ArchCompletion (isReal v)) →* GL (Fin 2) A) where
  /-- The action of `A_v` at each place `v`. -/
  toArch : ∀ v, ArchEnvelopingAction (isReal v) (ι v)
  /-- The action of `A_S`, `S` finite. -/
  actAt : ∀ S : Finset V, EnvelopingAlgebraAt isReal S →ₗ[ℂ] Module.End ℂ (GL (Fin 2) A → ℂ)
  /-- `ρ(⊗_{v ∈ S} X_v) = ∏_{v ∈ S} ρ_v(X_v)`. -/
  actAt_tprod : ∀ (S : Finset V) (x : ∀ v, ArchEnvelopingAlgebra (isReal v)),
    actAt S (PiTensorProduct.tprod ℂ fun v : (S : Set V) => x v) =
      (S.toList.map fun v => (toArch v).act (x v)).prod

end Enveloping

variable {V : Type*} {H : V → Type*} [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)]
  [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)] {ε : ∀ v, H v}
  [Fact (∀ᶠ v in cofinite, IsIdempotentElem (ε v))]

variable (H) in
/-- `H_S = ⊗_{v ∈ S} H_v` for a finite set `S` of places; `H_a = H_{S_a}` for `S_a` the archimedean
ones.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
abbrev HeckeAlgebraAt (S : Finset V) : Type _ := ⨂[ℂ] v : (S : Set V), H v

variable (ε) in
open Classical in
/-- The restricted tuple `(x_v)` extending `(x_v)_{v ∈ S}` by `x_v = ε_v` for `v ∉ S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
def extendTuple (S : Finset V) (x : ∀ v : (S : Set V), H v) : RestrictedTensorProduct.Tuple ε :=
  ⟨fun v => if h : v ∈ S then x ⟨v, h⟩ else ε v,
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => by
      by_contra h; exact hv (dif_neg h))⟩

variable (ε) in
/-- `H_S → H`, `⊗_{v ∈ S} x_v ↦ ⊗ x_v` with `x_v = ε_v` for `v ∉ S`: the inclusion of `H_S` in
`H`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 171.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
def heckeAlgebraAtToGlobal (S : Finset V) :
    (⨂[ℂ] v : (S : Set V), H v) →ₗ[ℂ] GlobalHeckeAlgebra H ε :=
  have extendTuple_update_of_ne [DecidableEq (S : Set V)] (x : ∀ v : (S : Set V), H v)
      (i : (S : Set V)) (c : H i) (w : V) (hw : w ≠ i) :
      (extendTuple ε S (Function.update x i c)).1 w = (extendTuple ε S x).1 w := by
    simp only [extendTuple]
    split_ifs with h
    · exact Function.update_of_ne
        (fun e : (⟨w, h⟩ : (S : Set V)) = i => hw (congrArg Subtype.val e)) c x
    · rfl
  have extendTuple_update_self [DecidableEq (S : Set V)] (x : ∀ v : (S : Set V), H v)
      (i : (S : Set V)) (c : H i) : (extendTuple ε S (Function.update x i c)).1 i = c := by
    simp only [extendTuple, dif_pos (show (i : V) ∈ S from i.2)]
    exact Function.update_self i c x
  PiTensorProduct.lift
    { toFun := fun x => RestrictedTensorProduct.tprod ℂ ε (extendTuple ε S x)
      map_update_add' := fun x i a b => by
        rw [(RestrictedTensorProduct.tprod ℂ ε).map_relation _
          (extendTuple ε S (Function.update x i a)) (extendTuple ε S (Function.update x i b)) i 1 1
          (fun w hw => ⟨(extendTuple_update_of_ne x i _ w hw).trans
            (extendTuple_update_of_ne x i a w hw).symm, (extendTuple_update_of_ne x i _ w
              hw).trans (extendTuple_update_of_ne x i b w hw).symm⟩)
          (by rw [extendTuple_update_self, extendTuple_update_self, extendTuple_update_self,
            one_smul, one_smul]), one_smul, one_smul]
      map_update_smul' := fun x i c a => by
        rw [(RestrictedTensorProduct.tprod ℂ ε).map_relation _
          (extendTuple ε S (Function.update x i a)) (extendTuple ε S (Function.update x i a)) i c 0
          (fun w hw => ⟨(extendTuple_update_of_ne x i _ w hw).trans
            (extendTuple_update_of_ne x i a w hw).symm, (extendTuple_update_of_ne x i _ w
              hw).trans (extendTuple_update_of_ne x i a w hw).symm⟩)
          (by rw [extendTuple_update_self, extendTuple_update_self, zero_smul, add_zero]),
          zero_smul, add_zero] }

variable (A H ε) in
/-- The action `ρ(f)φ(g) = ∫_{G_A} φ(gh) df(h)` of `H = ⊗_{ε_v} H_v` on functions on `G_A`, tied to
`K = ∏ K_v`: `f_v` is the measure `density_v(f_v) dμ_v` on `G_v` (`ι_v : G_v → G_A`, the images
commuting for `v ≠ w`), `K_v = ι_v⁻¹(K)`, `μ_v` left `K_v`-invariant with `0 < μ_v(K_v) < ∞`, `ε_v`
the normalised measure of `K_v` (so `ρ(ε_v)` averages over `K_v`), the densities `K_v`-finite, `K`
the closure of the group generated by the `ι_v(K_v)`, which shrink to `1`. `ρ` is multiplicative on
continuous `φ`, and on continuous `φ` fixed by `ρ(ε_v)` for `v ∉ S` (`S` finite, `x_v = ε_v` off
`S`) `ρ(⊗x_v)φ = ∏_{v ∈ S} ρ(x_v)φ`. `H_S = ⊗_{v ∈ S} H_v` (`S` finite) acts by `actAt S`, with
`ρ(⊗_{v ∈ S} f_v)φ = ∏_{v ∈ S} ρ(f_v)φ` on every continuous `φ`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 168.
Catalogue: nt-con-space-of-automorphic-forms. -/
structure HeckeAction (K : Subgroup (GL (Fin 2) A)) (Gv : V → Type*) [∀ v, Group (Gv v)]
    [∀ v, MeasurableSpace (Gv v)] where
  /-- The inclusions `G_v → G_A`. -/ ι : ∀ v, Gv v →* GL (Fin 2) A
  /-- The `G_v` are distinct factors of `G_A`: the images of `ι_v`, `ι_w` commute for `v ≠ w`. -/
  ι_comm : ∀ v w, v ≠ w → ∀ x y, Commute (ι v x) (ι w y)
  /-- `K` is the closure of the group generated by the `ι_v(K_v)`. -/
  closure_iSup_map : closure (((⨆ v, (K.comap (ι v)).map (ι v) : Subgroup (GL (Fin 2) A))) :
    Set (GL (Fin 2) A)) = K
  /-- Every neighbourhood of `1` contains `ι_v(K_v)` for almost all `v`. -/
  eventually_mem_nhds : ∀ U ∈ nhds (1 : GL (Fin 2) A), ∀ᶠ v in cofinite, ∀ k, ι v k ∈ K → ι v k ∈ U
  /-- The reference measures on `G_v`. -/ μ : ∀ v, Measure (Gv v)
  /-- `μ_v` is left `K_v`-invariant. -/
  integral_mul_left : ∀ v k, ι v k ∈ K → ∀ f : Gv v → ℂ, ∫ h, f (k * h) ∂μ v = ∫ h, f h ∂μ v
  /-- `μ_v(K_v) ≠ 0`. -/ measure_ne_zero : ∀ v, μ v (K.comap (ι v)) ≠ 0
  /-- `μ_v(K_v) ≠ ∞`. -/ measure_ne_top : ∀ v, μ v (K.comap (ι v)) ≠ ⊤
  /-- `f_v ∈ H_v` as a density against `μ_v`. -/ density : ∀ v, H v →ₗ[ℂ] Gv v → ℂ
  /-- `ε_v` is the normalised measure of `K_v`: `ρ(ε_v)φ(g) = vol(K_v)⁻¹ ∫_{K_v} φ(g ι_v(k)) dk`. -/
  density_ε : ∀ v, density v (ε v) =
    (K.comap (ι v) : Set (Gv v)).indicator fun _ => (((μ v (K.comap (ι v))).toReal : ℂ))⁻¹
  /-- The densities are `K_v`-finite, on the left and on the right. -/
  density_mem_translationFinite : ∀ v f, density v f ∈ Function.translationFinite
    ((fun k (h : Gv v) => k * h) '' (K.comap (ι v) : Set (Gv v)) ∪
      (fun k (h : Gv v) => h * k) '' (K.comap (ι v) : Set (Gv v)))
  /-- The action of `H`. -/ act : GlobalHeckeAlgebra H ε →ₗ[ℂ] Module.End ℂ (GL (Fin 2) A → ℂ)
  /-- `ρ(⊗x_v)φ = ∏_{v ∈ S} ρ(x_v)φ` for continuous `φ` fixed by `ρ(ε_v)`, `v ∉ S`. -/
  act_tprod : ∀ (x : RestrictedTensorProduct.Tuple ε) (S : Finset V), (∀ v ∉ S, x.1 v = ε v) →
    ∀ φ, Continuous φ → (∀ v ∉ S, localHeckeAction (ι v) (μ v) (density v (ε v)) φ = φ) →
    act (RestrictedTensorProduct.tprod ℂ ε x) φ =
      (S.toList.map fun v => localHeckeAction (ι v) (μ v) (density v (x.1 v))).foldr (· ∘ ·) id φ
  /-- `ρ(f f') = ρ(f) ρ(f')` on continuous `φ`. -/
  act_mul : ∀ f f' φ, Continuous φ → act (f * f') φ = act f (act f' φ)
  /-- The action of `H_S`, `S` finite. -/
  actAt : ∀ S : Finset V, (⨂[ℂ] v : (S : Set V), H v) →ₗ[ℂ] Module.End ℂ (GL (Fin 2) A → ℂ)
  /-- `ρ(⊗_{v ∈ S} f_v)φ = ∏_{v ∈ S} ρ(f_v)φ` for every continuous `φ`. -/
  actAt_tprod : ∀ (S : Finset V) (x : ∀ v, H v) φ, Continuous φ →
    actAt S (PiTensorProduct.tprod ℂ fun v : (S : Set V) => x v) φ =
      (S.toList.map fun v => localHeckeAction (ι v) (μ v) (density v (x v))).foldr (· ∘ ·) id φ

variable (F : Type*) [Field F] [Algebra F A] (K : Subgroup (GL (Fin 2) A)) (P : ∀ v, H v → Prop)
  {Gv : V → Type*} [∀ v, Group (Gv v)] [∀ v, MeasurableSpace (Gv v)] (ρ : HeckeAction A H ε K Gv)

/-- `φ : G_A → ℂ` is an automorphic form: continuous, left `G_F`-invariant, (i) right `K`-finite,
(ii) `{ρ(ξf)φ : f ∈ H}` finite dimensional for every elementary idempotent `ξ` (local notion `P`),
(iii) slowly increasing if `F` is a number field.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), Definition 10.2, p. 168.
Catalogue: nt-def-automorphic-form-3. -/
structure IsAutomorphicForm (φ : GL (Fin 2) A → ℂ) : Prop where
  /-- `φ` is continuous. -/ continuous : Continuous φ
  /-- `φ(γg) = φ(g)` for `γ ∈ G_F`. -/
  map_rational_mul : ∀ (γ : GL (Fin 2) F) g, φ (map (algebraMap F A) γ * g) = φ g
  /-- (i) -/
  kFinite : φ ∈ Function.translationFinite (Set.range fun (k : K) (x : GL (Fin 2) A) => x * k)
  /-- (ii) -/ finiteDimensional_hecke : ∀ ξ, GlobalHeckeAlgebra.IsElementaryIdempotent P ξ →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun f => ρ.act (ξ * f) φ))
  /-- (iii) -/ slowlyIncreasing : NumberField F → φ ∈ slowlyIncreasing absI

/-- The space `A` of automorphic forms on `G_F\G_A` (`H` acts on it through `ρ`;
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 168.
Catalogue: nt-con-space-of-automorphic-forms. -/
def automorphicForms : Submodule ℂ (GL (Fin 2) A → ℂ) where
  carrier := {φ | IsAutomorphicForm absI F K P ρ φ}
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, zero_mem _, fun ξ _ =>
    FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton 0).subset <| by
      rintro _ ⟨f, rfl⟩; exact map_zero (ρ.act (ξ * f))), fun _ => zero_mem _⟩
  add_mem' {φ ψ} hφ hψ := ⟨hφ.1.add hψ.1, fun γ g => by
    simp only [Pi.add_apply, hφ.2 γ g, hψ.2 γ g], add_mem hφ.3 hψ.3, fun ξ hξ => by
    have := hφ.4 ξ hξ; have := hψ.4 ξ hξ
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ Submodule.span ℂ
      (Set.range fun f => ρ.act (ξ * f) φ) ⊔ Submodule.span ℂ (Set.range fun f => ρ.act (ξ * f) ψ))
    rintro _ ⟨f, rfl⟩
    show ρ.act (ξ * f) (φ + ψ) ∈ _
    rw [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨f, rfl⟩) (Submodule.subset_span ⟨f, rfl⟩),
    fun hF => add_mem (hφ.5 hF) (hψ.5 hF)⟩
  smul_mem' r φ hφ := ⟨hφ.1.const_smul r, fun γ g => by simp only [Pi.smul_apply, hφ.2 γ g],
    Submodule.smul_mem _ r hφ.3, fun ξ hξ => by
    have := hφ.4 ξ hξ
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ (Set.range fun f => ρ.act (ξ * f) φ))
    rintro _ ⟨f, rfl⟩
    show ρ.act (ξ * f) (r • φ) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨f, rfl⟩),
    fun hF => Submodule.smul_mem _ r (hφ.5 hF)⟩

/-- The cuspidal `φ`: `∫_{F\A} φ(n(x) g) dx = 0` (the integral converging) for every `g ∈ G_A`,
`n(x) = (1 x; 0 1)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 168.
Catalogue: nt-def-cuspidal-condition. -/
def cuspidal [MeasurableSpace A] (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup)) :
    Submodule ℂ (GL (Fin 2) A → ℂ) where
  carrier := {φ | ∀ g, Integrable (fun x : A ⧸ (algebraMap F A).range.toAddSubgroup =>
    φ (upperRightHom (Quotient.out x) * g)) dx ∧
      ∫ x, φ (upperRightHom (Quotient.out x) * g) ∂dx = 0}
  zero_mem' _ := ⟨integrable_zero _ _ _, by simp only [Pi.zero_apply, integral_zero]⟩
  add_mem' hφ hψ g := ⟨(hφ g).1.add (hψ g).1, by
    simp only [Pi.add_apply]; rw [integral_add (hφ g).1 (hψ g).1, (hφ g).2, (hψ g).2, add_zero]⟩
  smul_mem' c _ hφ g := ⟨(hφ g).1.const_mul c, by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [integral_const_mul, (hφ g).2, mul_zero]⟩

/-- The space `A₀` of cusp forms: the automorphic forms which are cuspidal.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 169.
Catalogue: nt-def-cusp-form-4. -/
def cuspForms [MeasurableSpace A] (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup)) :
    Submodule ℂ (GL (Fin 2) A → ℂ) :=
  automorphicForms absI F K P ρ ⊓ cuspidal F dx

variable {K} in
/-- An irreducible admissible `π` of `H` on `W` is a constituent of `L` (`A` or `A₀`): there are
`ρ`-invariant `U' ≤ U ≤ L` with `U/U'` equivalent to `π`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 173.
Catalogue: nt-def-constituent-of-a-representation. -/
def IsConstituent [DecidableEq V] [∀ v, TopologicalSpace (H v)] (B : ∀ v, Submodule ℂ (H v))
    (Sa : Set V) (L : Submodule ℂ (GL (Fin 2) A → ℂ)) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ W) : Prop :=
  GlobalHeckeAlgebra.IsAdmissible P B Sa π ∧ Nontrivial W ∧
    (∀ U : Submodule ℂ W, (∀ f, ∀ w ∈ U, π f w ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    ∃ (U U' : Submodule ℂ (GL (Fin 2) A → ℂ)) (hU : ∀ f, ∀ φ ∈ U, ρ.act f φ ∈ U),
      U' ≤ U ∧ U ≤ L ∧ (∀ f, ∀ φ ∈ U', ρ.act f φ ∈ U') ∧
      ∃ e : W ≃ₗ[ℂ] U ⧸ U'.comap U.subtype, ∀ f (φ : U),
        e.symm (Submodule.Quotient.mk ⟨ρ.act f φ, hU f φ φ.2⟩) =
          π f (e.symm (Submodule.Quotient.mk φ))

end AutomorphicForm.GLTwo
