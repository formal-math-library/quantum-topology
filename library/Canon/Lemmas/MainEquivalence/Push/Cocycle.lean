import Canon.MainEquivalence.LinePush

/-!
# The cocycle of the push along a section of a line

## Main results

* `MainEquivalence.isCocycle_pushCocycle`: it is a cocycle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [CommRing k] {Y P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  (c : Contraction P) {L : SchemeTorsor (lineUnits k) Y} (s : SectionOfLine L)

/-- The cocycle of the push at points. -/
theorem lift_pushCocycle (E : SchemeTorsor P Y) {V : Over (Spec (CommRingCat.of k))}
    (x : V ⟶ (E.prod L).tot) (p : V ⟶ P) (u : V ⟶ lineUnits k) :
    lift x (lift p u) ≫ pushCocycle c s E =
      (lift (x ≫ E.prodSnd L ≫ s.toFun) p ≫ c.act) * (u ≫ c.cocharacter) := by
  simp [pushCocycle, MonObj.comp_mul]

/-- A section of a line at points. -/
theorem SectionOfLine.lift_act_mul {V : Over (Spec (CommRingCat.of k))} (l : V ⟶ L.tot)
    (u : V ⟶ lineUnits k) :
    (lift l u ≫ L.act ≫ s.toFun) * (u ≫ lineUnitsInclusion k) = l ≫ s.toFun := by
  have h := lift l u ≫= s.act_mul
  rwa [MonObj.comp_mul, lift_snd_assoc, lift_fst_assoc] at h

/-- **The cocycle of the push is a cocycle.** -/
theorem isCocycle_pushCocycle (E : SchemeTorsor P Y) :
    (E.prod L).IsCocycle (pushCocycle c s E) := by
  intro V x g h
  obtain ⟨p, u, rfl⟩ : ∃ p u, lift p u = g := ⟨g ≫ fst _ _, g ≫ snd _ _, by simp⟩
  obtain ⟨q, v, rfl⟩ : ∃ q v, lift q v = h := ⟨h ≫ fst _ _, h ≫ snd _ _, by simp⟩
  have := c.isMonHom
  have e : lift p u * lift q v = lift (p * q) (u * v) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_comp]
  have hs : (lift x (lift p u) ≫ (E.prod L).act) ≫ E.prodSnd L ≫ s.toFun =
      lift (x ≫ E.prodSnd L) u ≫ L.act ≫ s.toFun := by
    rw [Category.assoc, SchemeTorsor.act_prodSnd_assoc]
    simp
  have h₁ := s.lift_act_mul (x ≫ E.prodSnd L) u
  rw [Category.assoc] at h₁
  have h₂ : lift (x ≫ E.prodSnd L ≫ s.toFun) q ≫ c.act = (u ≫ c.cocharacter) *
      (lift (lift (x ≫ E.prodSnd L) u ≫ L.act ≫ s.toFun) q ≫ c.act) * (u ≫ c.cocharacter)⁻¹ := by
    rw [← h₁, mul_comm, c.mul_act, c.units_act]
  rw [e, lift_pushCocycle, lift_pushCocycle, lift_pushCocycle, c.isHomFamily, hs, h₂]
  simp [MonObj.mul_comp, mul_assoc]

end MainEquivalence

end
