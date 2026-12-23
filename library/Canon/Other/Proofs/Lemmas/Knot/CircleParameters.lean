import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Parameters of the circle

Functions of period one depend only on the point of the circle, and of three parameters over one
point of the shadow of a link in general position two give the same point of the circle.
-/

noncomputable section

open Function

namespace Canon

namespace CircleParam

/-- A function of period one takes equal values at congruent parameters. -/
lemma eq_of_coe_eq {X : Type*} {g : ℝ → X} (hg : Periodic g 1) {s t : ℝ}
    (h : (s : UnitAddCircle) = t) : g s = g t := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp h)
  simp at hk
  rw [← (show s + k = t by linarith)]
  simpa using ((hg.int_mul k) s).symm

lemma coe_fract (s : ℝ) : ((Int.fract s : ℝ) : UnitAddCircle) = s :=
  (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr
    ⟨⌊s⌋, by rw [zsmul_eq_mul, mul_one, Int.fract]; ring⟩)

lemma coe_add_int (s : ℝ) (k : ℤ) : ((s + k : ℝ) : UnitAddCircle) = s :=
  (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr
    ⟨-k, by rw [zsmul_eq_mul, mul_one]; push_cast; ring⟩)

/-- Congruent parameters in `[0, 1)` are equal. -/
lemma eq_of_coe_eq_of_mem {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (h : (s : UnitAddCircle) = t) : s = t :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by simpa using hs) (by simpa using ht)).1 h

end CircleParam

open CircleParam in
/-- Of three parameters over one point two are congruent. -/
lemma Link.IsGeneric.coe_eq_or {L : Link} (hL : L.IsGeneric) {z : Fin L.numComponents}
    {a b t : ℝ} (hab : L.shadow z a = L.shadow z b) (ha : L.shadow z a = L.shadow z t) :
    (a : UnitAddCircle) = b ∨ (a : UnitAddCircle) = t ∨ (b : UnitAddCircle) = t := by
  have hf : ∀ x : ℝ, L.shadow z (Int.fract x) = L.shadow z x := fun x =>
    eq_of_coe_eq (L.shadow_periodic z) (coe_fract x)
  have hm : ∀ x : ℝ, (z, Int.fract x).2 ∈ Set.Ico (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  rcases hL.double (z, Int.fract a) (z, Int.fract b) (z, Int.fract t) (hm a) (hm b) (hm t)
    (by simp only [hf, hab]) (by simp only [hf, ha]) with h | h | h
  · exact Or.inl (by rw [← coe_fract a, ← coe_fract b,
      show Int.fract a = Int.fract b from congrArg Prod.snd h])
  · exact Or.inr (Or.inl (by rw [← coe_fract a, ← coe_fract t,
      show Int.fract a = Int.fract t from congrArg Prod.snd h]))
  · exact Or.inr (Or.inr (by rw [← coe_fract b, ← coe_fract t,
      show Int.fract b = Int.fract t from congrArg Prod.snd h]))

end Canon

end
