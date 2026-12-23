import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.RootExtension

/-!
# Roots of chains over polynomial rings

Over a polynomial ring with coefficients in an algebraically closed field all lines are trivial and
all units are squares.  So a map from a chain on the curve to a chain of one step on discs extends
to the roots of their ratios of determinants.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_square_eq`: a map of the squares of two trivial lines comes
  from the lines when units are squares.
* `SatakeTheory.MainEquivalence.exists_rootedCrossChain_of_mvPolynomial`: the extension to the roots.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace SatakeTheory.MainEquivalence

section Lines

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M W P Q : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W] [AddCommGroup P] [Module S P]
  [AddCommGroup Q] [Module S Q]

/-- A free module of rank one maps to a root of the image of its square, if units are squares. -/
theorem exists_map_square_eq [Module.Invertible S Q] (hS : ∀ c : S, IsUnit c → IsSquare c)
    (e : M ≃ₗ[R] R) (e' : P ≃ₗ[S] S) {μ : M ⊗[R] M →ₗ[R] W} (hμ : Function.Surjective μ)
    {q : P ⊗[S] P →ₗ[S] Q} (hq : Function.Surjective q) {χ : W →ₛₗ[σ] Q}
    (hχ : Submodule.span S (Set.range χ) = ⊤) :
    ∃ t : M →ₛₗ[σ] P, ∀ x y, q (t x ⊗ₜ t y) = χ (μ (x ⊗ₜ y)) := by
  let m := e.symm 1
  let p := e'.symm 1
  have hm : ∀ x, x = e x • m := fun x => e.injective (by simp [m])
  have hp : ∀ x, x = e' x • p := fun x => e'.injective (by simp [p])
  have hq' : ∀ z, ∃ c : S, z = c • q (p ⊗ₜ p) := fun z => by
    obtain ⟨t, rfl⟩ := hq z
    induction t with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨⟨c, hc⟩, d, hd⟩ := ha, hb
      exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩
    | tmul a b =>
      exact ⟨e' a * e' b, by
        conv_lhs => rw [hp a, hp b]
        rw [TensorProduct.smul_tmul_smul, map_smul]⟩
  obtain ⟨c, hc⟩ := hq' (χ (μ (m ⊗ₜ m)))
  have hμ' : ∀ x y, χ (μ (x ⊗ₜ y)) = (σ (e x) * σ (e y)) • χ (μ (m ⊗ₜ m)) := fun x y => by
    conv_lhs => rw [hm x, hm y]
    rw [TensorProduct.smul_tmul_smul, map_smul, map_smulₛₗ, map_mul]
  have hspan : ∀ z ∈ Submodule.span S (Set.range χ), ∃ b : S,
      z = b • χ (μ (m ⊗ₜ m)) := fun z hz => by
    induction hz using Submodule.span_induction with
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hx, hy
      exact ⟨a + b, by rw [add_smul, ← ha, ← hb]⟩
    | smul a x _ hx =>
      obtain ⟨b, rfl⟩ := hx
      exact ⟨a * b, by rw [mul_smul]⟩
    | mem z hz =>
      obtain ⟨w, rfl⟩ := hz
      obtain ⟨t, rfl⟩ := hμ w
      induction t with
      | zero => exact ⟨0, by simp⟩
      | add x y hx hy =>
        obtain ⟨⟨a, ha⟩, b, hb⟩ := hx, hy
        exact ⟨a + b, by rw [map_add, map_add, add_smul, ← ha, ← hb]⟩
      | tmul x y => exact ⟨_, hμ' x y⟩
  obtain ⟨b, hb⟩ := hspan (q (p ⊗ₜ p)) (hχ ▸ Submodule.mem_top)
  have hbc : c * b = 1 := eq_of_smul_eq_smul (α := Q) fun z => by
    obtain ⟨a, rfl⟩ := hq' z
    rw [one_smul, smul_comm, mul_comm, mul_smul, ← hc, ← hb]
  obtain ⟨d, hd⟩ := hS c (IsUnit.of_mul_eq_one b hbc)
  refine ⟨{ toFun x := σ (e x) • d • p
            map_add' x y := by rw [map_add, map_add, add_smul]
            map_smul' r x := by rw [map_smul, smul_eq_mul, map_mul, mul_smul] }, fun x y => ?_⟩
  change q ((σ (e x) • d • p) ⊗ₜ (σ (e y) • d • p)) = _
  rw [hμ', hc, hd, smul_smul, smul_smul, TensorProduct.smul_tmul_smul, map_smul, smul_smul,
    mul_mul_mul_comm]

end Lines

section Polynomials

variable {K : Type*} [Field K] {τ R : Type*} [CommRing R] (e : R ≃+* MvPolynomial τ K)

include e

/-- Invertible modules over polynomial rings over fields are trivial. -/
theorem subsingleton_pic_of_ringEquiv : Subsingleton (CommRing.Pic R) := by
  have := e.toMulEquiv.isDomain
  have := e.toMulEquiv.symm.uniqueFactorizationMonoid inferInstance
  infer_instance

/-- Units of polynomial rings over algebraically closed fields are squares. -/
theorem isSquare_of_isUnit_of_ringEquiv [IsAlgClosed K] {c : R} (hc : IsUnit c) : IsSquare c := by
  obtain ⟨u, -, hu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (hc.map e)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self u
  exact ⟨e.symm (.C d), e.injective (by simp [hu, hd])⟩

end Polynomials

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A : RootedGlobalChain.{u, w} L} {B : RootedColourChain.{u, w} k H X} {K τ : Type*} [Field K]
  [IsAlgClosed K]

/-- **A map to a chain of one step over a polynomial ring respects roots**, if the field is
algebraically closed. -/
theorem exists_rootedCrossChain_of_mvPolynomial (hχ : IsDetRatio χ)
    (f : CrossChain A.chain B.colourChain)
    (hsplit : ∀ {D₁ D₂ D₃ : RootSet B.colourChain.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (e : A.chain.algebra ≃+* MvPolynomial τ K)
    (e' : B.colourChain.chain.algebra ≃+* MvPolynomial τ K) :
    ∃ y : RootedCrossChain χ A B, y.chain = f := by
  have := subsingleton_pic_of_ringEquiv e
  have := subsingleton_pic_of_ringEquiv e'
  have key : ∀ D, ∃ t : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] B.rootModule D,
      f.RootSquaresTo t (B.square D) (χ f D) := fun D => by
    have := LanglandsTheory.invertible_rootRatio f D
    have := LanglandsSpectral.invertible_runDet B D
    obtain ⟨μ, hμ, hμ'⟩ := LanglandsTheory.exists_productRatio f D
    obtain ⟨a⟩ : Nonempty (f.RootRatio D ≃ₗ[A.chain.algebra] A.chain.algebra) :=
      Module.Invertible.free_iff_linearEquiv.1 inferInstance
    obtain ⟨b⟩ : Nonempty (B.rootModule D ≃ₗ[B.colourChain.chain.algebra]
        B.colourChain.chain.algebra) := Module.Invertible.free_iff_linearEquiv.1 inferInstance
    obtain ⟨t, ht⟩ := exists_map_square_eq (M := f.RootRatio D) (P := B.rootModule D)
      (W := f.LineRatio L D.before D.after rfl rfl) (Q := B.colourChain.chain.RunDet D)
      (q := B.square D) (χ := χ f D) (fun c => isSquare_of_isUnit_of_ringEquiv e') a b hμ
      (B.point.square_bijective D).2 (hχ.span_range f D)
    refine ⟨t, fun u v w hw => (ht u v).trans (congrArg (χ f D) (LinearMap.ext fun z => ?_))⟩
    obtain ⟨z, rfl⟩ := A.square_surjective (f.cutBefore D) z
    induction z with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul x y =>
      rw [TensorProduct.lift.tmul]
      exact (hμ' u v x y).trans (hw x y).symm
  choose r hr using key
  exact ⟨⟨f, r, fun D => LanglandsTheory.SegalSquare.span_of_rootSquaresTo hχ f (hr D), hr,
    fun h => (hsplit h).elim, hχ⟩, rfl⟩

end SatakeTheory.MainEquivalence

end
