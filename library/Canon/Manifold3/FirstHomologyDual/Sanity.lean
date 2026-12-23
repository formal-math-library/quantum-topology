import Canon.Lemmas.SingularCohomology.LoopClassKronecker
import Canon.Manifold3.FirstHomologyDual
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# Tests for the dual map on first homology modulo torsion

* The dual of the identity is the identity, and of `n` times the identity `n` times it.
* The dual of a composite is the composite of the duals in the opposite order.
* On the circle the dual of `n` times the identity is no other multiple of the identity, and the
  zero map has only the zero map as its dual.
-/

noncomputable section

open AlgebraicTopology

namespace Manifold3.FirstHomologyDualSanity

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- The value of a class as a homomorphism on first homology modulo torsion. -/
def freeValue (α : singularCohomologyB ℤ X ℤ 1) (x₀ : X) : FreeFirstHomology X x₀ →+ ℤ :=
  QuotientAddGroup.lift _
    (MonoidHom.toAdditiveLeft (Abelianization.lift
      (AddMonoidHom.toMultiplicativeRight
        (((singularCohomologyB.kronecker ℤ X ℤ 1 α).toAddMonoidHom).comp
          (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv x₀)))))
    (fun a ha => by
      rw [AddMonoidHom.mem_ker]
      exact (isAddTorsionFree_iff_not_isOfFinAddOrder.1 inferInstance).mtr
        ((MonoidHom.toAdditiveLeft _).isOfFinAddOrder ha))

@[simp]
theorem freeValue_freeClass (α : singularCohomologyB ℤ X ℤ 1) (p : FundamentalGroup X x₀) :
    freeValue α x₀ (freeClass (Additive.ofMul (Abelianization.of p))) = loopValue α p :=
  rfl

/-- A map is dual exactly when it pulls values back. -/
theorem isDualHom_iff (g : singularCohomologyB ℤ Y ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ X ℤ 1)
    (h : FreeFirstHomology X x₀ →+ FreeFirstHomology Y y₀) :
    IsDualHom g h ↔ ∀ α, (freeValue α y₀).comp h = freeValue (g α) x₀ := by
  constructor
  · intro hd α
    refine AddMonoidHom.ext fun a => ?_
    obtain ⟨p, rfl⟩ : ∃ p, freeClass (Additive.ofMul (Abelianization.of p)) = a := by
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
      obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective c.toMul
      exact ⟨p, by rw [show Additive.ofMul (Abelianization.of p) = c from hp]; rfl⟩
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective _
      (h (freeClass (Additive.ofMul (Abelianization.of p))))
    obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective c.toMul
    have hhq : h (freeClass (Additive.ofMul (Abelianization.of p))) =
        freeClass (Additive.ofMul (Abelianization.of q)) := by
      rw [← hc, show Additive.ofMul (Abelianization.of q) = c from hq]
      rfl
    rw [AddMonoidHom.comp_apply, freeValue_freeClass, hd α p q hhq, hhq, freeValue_freeClass]
  · intro hd α p q hpq
    rw [← freeValue_freeClass, ← hd α, AddMonoidHom.comp_apply, hpq, freeValue_freeClass]

/-- Example. The dual of `n` times the identity is `n` times the identity. -/
theorem isDualHom_smul_id (n : ℤ) :
    IsDualHom (n • LinearMap.id : singularCohomologyB ℤ X ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ X ℤ 1)
      (n • AddMonoidHom.id (FreeFirstHomology X x₀)) := by
  rw [isDualHom_iff]
  intro α
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective c.toMul
  rw [show c = Additive.ofMul (Abelianization.of p) from hp.symm]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_zsmul]
  change n • loopValue α p = loopValue (n • α) p
  simp [loopValue]

/-- The dual of a composite is the composite of the duals, in the opposite order. -/
theorem isDualHom_comp {g : singularCohomologyB ℤ Y ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ X ℤ 1}
    {g' : singularCohomologyB ℤ Z ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ Y ℤ 1}
    {h : FreeFirstHomology X x₀ →+ FreeFirstHomology Y y₀}
    {h' : FreeFirstHomology Y y₀ →+ FreeFirstHomology Z z₀} (hg : IsDualHom g h)
    (hg' : IsDualHom g' h') : IsDualHom (g.comp g') (h'.comp h) := by
  rw [isDualHom_iff] at hg hg' ⊢
  intro α
  rw [← AddMonoidHom.comp_assoc, hg', hg]
  rfl

/-- Example and non-example. On the circle the dual of `n` times the identity is `m` times the
identity for `m = n` alone. -/
theorem isDualHom_circle_iff (n m : ℤ) :
    IsDualHom (n • LinearMap.id :
        singularCohomologyB ℤ Circle ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ Circle ℤ 1)
      (m • AddMonoidHom.id (FreeFirstHomology Circle (Circle.exp 0))) ↔ m = n := by
  refine ⟨fun h => ?_, fun h => by subst h; exact isDualHom_smul_id m⟩
  rw [isDualHom_iff] at h
  let f := (Circle.fundamentalGroupEquiv (Circle.exp 0)).toMonoidHom.toAdditiveLeft
  let α := (singularCohomologyOneEquivHom ℤ Circle ℤ (Circle.exp 0)).symm f
  let p := (Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd (1 : ℤ))
  have hα : loopValue α p = 1 := by
    rw [loopValue, singularCohomologyB.kronecker_loopClass, LinearEquiv.apply_symm_apply]
    simp [f, p]
  have h1 := DFunLike.congr_fun (h α) (freeClass (Additive.ofMul (Abelianization.of p)))
  rw [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_zsmul,
    freeValue_freeClass, freeValue_freeClass] at h1
  have h2 : loopValue (n • α) p = n • loopValue α p := by simp [loopValue]
  change m • loopValue α p = loopValue (n • α) p at h1
  rw [h2, hα] at h1
  simpa using h1

end Manifold3.FirstHomologyDualSanity

end
