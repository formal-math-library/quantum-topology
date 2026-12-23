import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.MainEquivalence.Levels.RelativeLifting

/-!
# Square roots of a line lift along thickenings

A morphism of square roots of a line to the target of a square-zero thickening lifts to the source
as soon as the morphism of the points under it does.

## Main results

* `LanglandsStatement.SquareRootPoint.exists_lift_along`: the lift.
* `DerivedGeometry.ClassicalPrestack.HasRelativeLifting.squareRootGerbe`: relative lifting passes
  to the gerbe of square roots.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

section Semilinear

variable {S T N P : Type u} [CommRing S] [CommRing T] {σ : S →+* T} (hσ : Function.Surjective σ)
  [AddCommGroup N] [Module S N] [AddCommGroup P] [Module T P] {p : N →+ P}
  (hp : ∀ s y, p (s • y) = σ s • p y) (hspan : Submodule.span T (Set.range p) = ⊤)

include hσ hp hspan

/-- Semilinear maps with spanning image over a surjection are surjective. -/
theorem surjective_of_span_range : Function.Surjective p := fun z => by
  have h : z ∈ Submodule.span T (Set.range p) := hspan ▸ Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem z hz => exact hz
  | zero => exact ⟨0, map_zero _⟩
  | add z w _ _ hz hw =>
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨y, rfl⟩ := hw
    exact ⟨x + y, map_add _ _ _⟩
  | smul r z _ hz =>
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨r, rfl⟩ := hσ r
    exact ⟨r • x, hp r x⟩

/-- Semilinear maps from a projective module lift along such maps. -/
theorem exists_semilinear_lift {R M : Type u} [CommRing R] {χ : R →+* S} [AddCommGroup M]
    [Module R M] [Module.Projective R M] (f : M →+ P) (hf : ∀ r x, f (r • x) = σ (χ r) • f x) :
    ∃ g : M →+ N, (∀ r x, g (r • x) = χ r • g x) ∧ ∀ x, p (g x) = f x := by
  let _ : Module R N := Module.compHom N χ
  let _ : Module R P := Module.compHom P (σ.comp χ)
  let pl : N →ₗ[R] P := { toFun := p, map_add' := p.map_add, map_smul' := fun r y => hp (χ r) y }
  let fl : M →ₗ[R] P := { toFun := f, map_add' := f.map_add, map_smul' := hf }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property pl fl (surjective_of_span_range hσ hp hspan)
  exact ⟨g.toAddMonoidHom, g.map_smul, fun x => LinearMap.congr_fun hg x⟩

end Semilinear

namespace SquareRootPoint

/-- **Square roots lift along square-zero thickenings** when the points under them do. -/
theorem exists_lift_along (h2 : IsUnit (2 : k)) {P Q Q₀ : SquareRootPoint L} (p : Q ⟶ Q₀)
    (hs : Function.Surjective (X.p.map p.point).hom)
    (hz : ∀ x y, (X.p.map p.point).hom x = 0 → (X.p.map p.point).hom y = 0 → x * y = 0)
    (f : P ⟶ Q₀) (χ : P.point ⟶ Q.point) (hχ : χ ≫ p.point = f.point) :
    ∃ g : P ⟶ Q, g.point = χ ∧ g ≫ p = f := by
  let σ : X.p.obj Q.point →+* X.p.obj Q₀.point := (X.p.map p.point).hom.toRingHom
  have hχ' : ∀ r, σ ((X.p.map χ).hom r) = (X.p.map f.point).hom r := fun r => by
    rw [← hχ, X.p.map_comp]; rfl
  obtain ⟨φ, hφ, hφp⟩ := exists_semilinear_lift (χ := (X.p.map χ).hom.toRingHom) (σ := σ) hs
    p.root_smul p.span_range_root f.root
    fun r x => (f.root_smul r x).trans (congrArg (· • f.root x) (hχ' r).symm)
  -- the unit that compares the squares of the lift with those of the root
  obtain ⟨v, hv⟩ : ∃ v : X.p.obj Q.point, ∀ x y,
      Q.square (φ x) (φ y) = v • L.map χ (P.square x y) := by
    have hb : Function.Bijective (TensorProduct.lift P.square) :=
      Module.Invertible.bijective_of_surjective P.square_surjective
    let _ : Module (X.p.obj P.point) Q.root := Module.compHom _ (X.p.map χ).hom.toRingHom
    let _ : Module (X.p.obj P.point) (L.module Q.point) :=
      Module.compHom _ (X.p.map χ).hom.toRingHom
    let t : P.root ⊗[X.p.obj P.point] P.root →ₗ[X.p.obj P.point] L.module Q.point :=
      TensorProduct.lift (LinearMap.mk₂ _ (fun x y => Q.square (φ x) (φ y))
        (fun x x' y => by rw [map_add, map_add, LinearMap.add_apply])
        (fun r x y => by rw [hφ, LinearMap.map_smul₂]; rfl)
        (fun x y y' => by rw [map_add, map_add])
        (fun r x y => by rw [hφ, map_smul]; rfl))
    obtain ⟨θ, ⟨hθ, hθt⟩, -⟩ := existsUnique_semilinear_factor (τ := RingHom.id _) (L.map χ)
      (L.map_smul χ) (L.span_range_map χ)
      (t ∘ₗ (LinearEquiv.ofBijective _ hb).symm.toLinearMap).toAddMonoidHom
      fun r x => map_smul (t ∘ₗ (LinearEquiv.ofBijective _ hb).symm.toLinearMap) r x
    obtain ⟨v, hv⟩ := (Module.Invertible.toModuleEnd_bijective (R := X.p.obj Q.point)
      (M := L.module Q.point)).2 { toFun := θ, map_add' := θ.map_add, map_smul' := hθ }
    refine ⟨v, fun x y => Eq.trans ?_ (LinearMap.congr_fun hv (L.map χ (P.square x y))).symm⟩
    have hxy : (LinearEquiv.ofBijective _ hb).symm (P.square x y) = x ⊗ₜ y :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    exact Eq.trans (congrArg t hxy).symm (hθt _).symm
  have hσv : σ v = 1 := by
    have h₀ (z : L.module P.point) : σ v • L.map f.point z = L.map f.point z := by
      obtain ⟨t, rfl⟩ := P.square_surjective z
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        have h := p.map_square (φ x) (φ y)
        rw [hφp, hφp, ← f.map_square, hv, L.map_smul, ← L.map_comp, hχ] at h
        exact h
      | add t t' h h' => rw [map_add, map_add, smul_add, h, h']
    refine FaithfulSMul.eq_of_smul_eq_smul (α := L.module Q₀.point) fun z => ?_
    rw [one_smul]
    have hz : z ∈ Submodule.span (X.p.obj Q₀.point) (Set.range (L.map f.point)) :=
      L.span_range_map f.point ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨z, rfl⟩ := hz; exact h₀ z
    | zero => rw [smul_zero]
    | add x y _ _ hx hy => rw [smul_add, hx, hy]
    | smul r x _ hx => rw [smul_comm, hx]
  -- its square root
  obtain ⟨c, hc⟩ := (show IsUnit (2 : X.p.obj Q.point) by
    have h := h2.map (algebraMap k (X.p.obj Q.point))
    rwa [map_ofNat] at h).exists_right_inv
  let s : X.p.obj Q.point := 1 - c * (v - 1)
  have hv1 : σ (v - 1) = 0 := by rw [map_sub, hσv, map_one, sub_self]
  have hsv : s * s * v = 1 := by
    have h := hz _ _ hv1 hv1
    simp only [s]
    linear_combination (c * c * v - 2 * c) * h - (v - 1) * hc
  have hs1 : σ s = 1 := by rw [map_sub, map_one, map_mul, hv1, mul_zero, sub_zero]
  have hsq (x y : P.root) : L.map χ (P.square x y) = Q.square (s • φ x) (s • φ y) := by
    rw [LinearMap.map_smul₂, map_smul, hv, smul_smul, smul_smul, hsv, one_smul]
  refine ⟨{ point := χ
            root := (DistribSMul.toAddMonoidHom Q.root s).comp φ
            root_smul := fun r x => (congrArg (s • ·) (hφ r x)).trans (smul_comm _ _ _)
            span_range_root := ?_
            map_square := hsq }, rfl, Hom.ext hχ (AddMonoidHom.ext fun x => ?_)⟩
  · let N := Submodule.span (X.p.obj Q.point) (Set.range fun x => s • φ x)
    have hb : Function.Bijective (TensorProduct.lift Q.square) :=
      Module.Invertible.bijective_of_surjective Q.square_surjective
    have h : Function.Surjective (TensorProduct.lift Q.square ∘ₗ N.subtype.lTensor Q.root) := by
      refine LinearMap.range_eq_top.1 (top_unique (L.span_range_map χ ▸ Submodule.span_le.2 ?_))
      rintro _ ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := P.square_surjective z
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        exact ⟨(s • φ x) ⊗ₜ ⟨s • φ y, Submodule.subset_span ⟨y, rfl⟩⟩, (hsq x y).symm⟩
      | add t t' h h' => rw [map_add, map_add]; exact add_mem h h'
    have h' := LinearMap.range_eq_top.2 ((Module.Invertible.lTensor_surjective_iff Q.root).1
      (Function.Surjective.of_comp_left (f := TensorProduct.lift Q.square) h hb.1))
    rwa [Submodule.range_subtype] at h'
  · exact (p.root_smul s (φ x)).trans ((congrArg₂ (· • ·) hs1 (hφp x)).trans (one_smul _ _))

end SquareRootPoint

end LanglandsStatement

namespace DerivedGeometry.ClassicalPrestack

open LanglandsStatement

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Relative lifting passes to the square roots of a line.** -/
theorem HasRelativeLifting.squareRootGerbe (h2 : IsUnit (2 : k)) {P : SquareRootPoint L}
    {B : CommAlgCat.{u} k} {ρ : B ⟶ X.p.obj P.point}
    (h : HasRelativeLifting (W := X) (w := P.point) ρ) :
    HasRelativeLifting (W := squareRootGerbe L) (w := P) ρ := by
  intro (Q : SquareRootPoint L) (Q₀ : SquareRootPoint L) (p : Q ⟶ Q₀) hs hz (f : P ⟶ Q₀) b hb
  obtain ⟨χ, hχ, hb⟩ := h p.point hs hz f.point b hb
  obtain ⟨g, rfl, hg⟩ := SquareRootPoint.exists_lift_along h2 p hs hz f χ hχ
  exact ⟨g, hg, hb⟩

end DerivedGeometry.ClassicalPrestack

end
