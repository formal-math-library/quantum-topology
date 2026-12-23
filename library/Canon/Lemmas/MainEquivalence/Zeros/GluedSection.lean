import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OfCocycle
import Canon.Lemmas.MainEquivalence.Push.Cocycle
import Canon.Lemmas.MainEquivalence.Zeros.LineFunctions

/-!
# Sections of lines from their values at frames

Functions that change like the frames of a line on the members of an open cover are the values of a
section of the line.

## Main result

* `MainEquivalence.SectionOfLine.exists_of_frames`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace MainEquivalence.SectionOfLine

variable {k : Type u} [CommRing k] {Y T : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor (lineUnits k) Y} {S : Y.left.Opens → Prop}
  (hS : ∀ V' V, V' ≤ V → S V → S V') {σ : ∀ i : {V // S V}, openOver i.1 ⟶ F.tot}
  (hσ : ∀ i, σ i ≫ F.proj = openι i.1) {e : ∀ i : {V // S V}, openOver i.1 ⟶ lineMonoid k}
  (hc : ∀ (i j : {V // S V}) (h : j.1 ≤ i.1), ∃ c : openOver j.1 ⟶ lineUnits k,
    lift (openIncl h ≫ σ i) c ≫ F.act = σ j ∧ e j * c ≫ lineUnitsInclusion k = openIncl h ≫ e i)

include hS hσ hc

/-- The value does not depend on the frame. -/
theorem eq_of_frames {i j : {V // S V}} {a : T ⟶ openOver i.1} {b : T ⟶ openOver j.1}
    {v w : T ⟶ lineUnits k} {f g : T ⟶ lineMonoid k}
    (h : lift (a ≫ σ i) v ≫ F.act = lift (b ≫ σ j) w ≫ F.act)
    (hf : f * v ≫ lineUnitsInclusion k = a ≫ e i) (hg : g * w ≫ lineUnitsInclusion k = b ≫ e j) :
    f = g := by
  have hab : a ≫ openι i.1 = b ≫ openι j.1 := by
    have h' := congrArg (· ≫ F.proj) h
    simp only [Category.assoc] at h'
    rwa [F.lift_act_proj, F.lift_act_proj, Category.assoc, Category.assoc, hσ, hσ] at h'
  let l : {V // S V} := ⟨i.1 ⊓ j.1, hS _ _ inf_le_left i.2⟩
  obtain ⟨t, ht, -⟩ := openOver_lift l.1 (a ≫ openι i.1) (by
    rintro _ ⟨z, rfl⟩
    exact ⟨(a.left z).2, (congrArg (fun f => f.left z) hab).symm ▸ (b.left z).2⟩)
  obtain ⟨c, hc₁, hc₂⟩ := hc i l inf_le_left
  obtain ⟨d, hd₁, hd₂⟩ := hc j l inf_le_right
  obtain rfl : t ≫ openIncl inf_le_left = a :=
    openι_cancel (by rw [Category.assoc, openIncl_ι, ht])
  obtain rfl : t ≫ openIncl inf_le_right = b :=
    openι_cancel (by rw [Category.assoc, openIncl_ι, ht, hab])
  have hm (x : T ⟶ F.tot) (g h : T ⟶ lineUnits k) :
      lift x (g * h) ≫ F.act = lift (lift x g ≫ F.act) h ≫ F.act := F.action.act_mul x g h
  have hl {i : {V // S V}} {h : l.1 ≤ i.1} {c : openOver l.1 ⟶ lineUnits k}
      (hc : lift (openIncl h ≫ σ i) c ≫ F.act = σ l) (v : T ⟶ lineUnits k) :
      lift (t ≫ σ l) v ≫ F.act =
        lift (lift ((t ≫ openIncl h) ≫ σ i) v ≫ F.act) (t ≫ c) ≫ F.act := by
    rw [← hc, ← hm, mul_comm, hm, Category.assoc, ← comp_lift_assoc]
  have hvw : v * t ≫ d = w * t ≫ c := by
    refine (F.existsUnique_translation (t ≫ σ l) _ ?_).unique rfl ?_
    · rw [Category.assoc (lift _ _), F.lift_act_proj]
    · rw [hm, hm, hl hd₁ w, hl hc₁ v, h]
      generalize lift _ w ≫ F.act = z
      rw [← hm, ← hm, mul_comm]
  refine eq_of_mul_lineUnitsInclusion (v * t ≫ d) (Eq.trans ?_
    (congrArg (fun u => g * u ≫ lineUnitsInclusion k) hvw.symm))
  rw [mul_comp_lineUnitsInclusion, mul_comp_lineUnitsInclusion, ← mul_assoc, ← mul_assoc, hf, hg]
  simp only [Category.assoc]
  rw [← hc₂, ← hd₂, MonObj.comp_mul, MonObj.comp_mul, mul_right_comm]

/-- **Sections of lines from their values at frames.** -/
theorem exists_of_frames (hcov : ∀ y : Y.left, ∃ V, y ∈ V ∧ S V) :
    ∃ s : SectionOfLine F, ∀ i, σ i ≫ s.toFun = e i := by
  choose q hq using fun i : {V // S V} => exists_lift_preimage F.proj i.1
  have hv (i : {V // S V}) := (F.existsUnique_translation (q i ≫ σ i) (openι _) (by
    rw [Category.assoc, hσ, hq])).exists
  choose v hv using hv
  have hm (i : {V // S V}) := exists_mul_lineUnitsInclusion (q i ≫ e i) (v i)
  choose m hm using hm
  have hg (i j : {V // S V}) (Z : Over (Spec (CommRingCat.of k)))
      (a : Z ⟶ openOver (F.proj.left ⁻¹ᵁ i.1)) (b : Z ⟶ openOver (F.proj.left ⁻¹ᵁ j.1))
      (hab : a ≫ openι (F.proj.left ⁻¹ᵁ i.1) = b ≫ openι (F.proj.left ⁻¹ᵁ j.1)) :
      a ≫ m i = b ≫ m j := by
    refine eq_of_frames hS hσ hc (a := a ≫ q i) (b := b ≫ q j) (v := a ≫ v i) (w := b ≫ v j)
      ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, ← comp_lift_assoc, ← comp_lift_assoc, hv, hv, hab]
    · rw [Category.assoc, Category.assoc, ← MonObj.comp_mul, hm]
    · rw [Category.assoc, Category.assoc, ← MonObj.comp_mul, hm]
  obtain ⟨s, hs, -⟩ := existsUnique_openOver_glue (isOpenCover_preimage hcov F.proj) m hg
  have h {T : Over (Spec (CommRingCat.of k))} (i : {V // S V}) (t : T ⟶ openOver i.1)
      (w : T ⟶ lineUnits k) :
      (lift (t ≫ σ i) w ≫ F.act ≫ s) * w ≫ lineUnitsInclusion k = t ≫ e i := by
    obtain ⟨g, hg⟩ := exists_mul_lineUnitsInclusion (t ≫ e i) w
    obtain ⟨a, ha, -⟩ := openOver_lift (F.proj.left ⁻¹ᵁ i.1) (lift (t ≫ σ i) w ≫ F.act) (by
      rintro _ ⟨z, rfl⟩
      have h := congrArg (fun f => f.left z) (F.lift_act_proj (t ≫ σ i) w)
      rw [Category.assoc, hσ] at h
      exact (congrArg (· ∈ i.1) h).mpr (t.left z).2)
    have h : a ≫ m i = g := by
      refine eq_of_frames hS hσ hc (a := a ≫ q i) (b := t) (v := a ≫ v i) (w := w) ?_ ?_ hg
      · rw [Category.assoc, ← comp_lift_assoc, hv, ha]
      · rw [Category.assoc, Category.assoc, ← MonObj.comp_mul, hm]
    rw [← hg, ← h, ← hs, ← Category.assoc a, ha, Category.assoc]
  let s' : SectionOfLine F := ⟨s, hom_ext_family hcov (fst _ _ ≫ F.proj) fun i => by
    let j := openι ((fst F.tot (lineUnits k) ≫ F.proj).left ⁻¹ᵁ i.1)
    obtain ⟨t, ht⟩ := exists_lift_preimage (fst F.tot (lineUnits k) ≫ F.proj) i.1
    obtain ⟨w, hw, -⟩ := F.existsUnique_translation (t ≫ σ i) (j ≫ fst _ _) (by
      rw [Category.assoc, hσ, ht, Category.assoc])
    have ha : lift (t ≫ σ i) (w * j ≫ snd _ _) ≫ F.act = j ≫ F.act := by
      refine (F.action.act_mul _ _ _).trans ?_
      rw [show lift (t ≫ σ i) w ≫ F.action.act = _ from hw, ← comp_lift, lift_fst_snd,
        Category.comp_id]
    have h₁ := h i t w
    have h₂ := h i t (w * j ≫ snd _ _)
    rw [← Category.assoc, hw] at h₁
    rw [← Category.assoc, ha, ← h₁, mul_comp_lineUnitsInclusion] at h₂
    refine eq_of_mul_lineUnitsInclusion w ?_
    rw [MonObj.comp_mul, mul_right_comm, mul_assoc]
    simpa only [Category.assoc] using h₂⟩
  refine ⟨s', fun i => ?_⟩
  have h₁ := h i (𝟙 _) 1
  rw [Category.id_comp, Category.id_comp] at h₁
  exact (s'.lift_act_mul (σ i) 1).symm.trans h₁

end MainEquivalence.SectionOfLine

end
