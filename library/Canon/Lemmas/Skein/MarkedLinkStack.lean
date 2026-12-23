/-
Links of a marked surface under height changes and stacking.
-/
import Canon.Skein.MarkedLink
import Canon.Lemmas.Skein.TangleStack

/-!
# Stacking links of a marked surface

The links of a marked surface `(F, B)` in the thickened surface `F × ℝ` are preserved by changes
of height with positive derivative and by the union of two links lying at different heights.
Hence two links can be stacked: the first is pushed to positive heights, the second to negative
heights.  Stacking is compatible with isotopy, associative up to isotopy, and the empty link is
a unit up to isotopy.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

open TangleStack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-- A change of heights does not change the projection to the surface, so it keeps a flat band
flat. -/
theorem IsFlatBand.prodMap_id {g : ℝ × ℝ → F × ℝ} (hg : IsFlatBand I g) (k : ℝ → ℝ) :
    IsFlatBand I (Prod.map id k ∘ g) :=
  hg

/-- A change of heights with positive derivative keeps an untwisted band untwisted. -/
theorem IsUntwistedBand.prodMap_id {g : ℝ × ℝ → F × ℝ} (hg : IsUntwistedBand I g) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hd : ∀ t, 0 < deriv k t) :
    IsUntwistedBand I (Prod.map id k ∘ g) := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := hg
  have e : ∀ f : Fin 0 → ℝ × ℝ → F × ℝ, f = Fin.elim0 := fun f => funext fun i => i.elim0
  refine ⟨fun u j => Prod.map id k ∘ G u j, ?_, fun u hu => ?_, fun u hu p hp hp' => ?_,
    fun p hp => ?_, h5.prodMap_id k⟩
  · have h := isSmoothBandDeformation_push h1 (Hf := fun _ => k) (hk.comp contDiff_snd)
    have e' : (fun (_ : ℝ) (i : Fin 0) => Prod.map id k ∘ (Fin.elim0 i : ℝ × ℝ → F × ℝ)) =
        fun _ => Fin.elim0 := funext fun _ => e _
    rwa [e'] at h
  · have h := isBandSystem_push (h2 u hu) hk hd
    rwa [e fun i => Prod.map id k ∘ (Fin.elim0 i : ℝ × ℝ → F × ℝ)] at h
  · simp only [Function.comp_apply, h3 u hu p hp hp']
  · simp only [Function.comp_apply, h4 p hp]

/-- A change of heights with positive derivative carries a parametrised link of the marked
surface to a parametrised link of the marked surface. -/
theorem IsMarkedLinkParam.prodMap_id {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsMarkedLinkParam I B c a) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hd : ∀ t, 0 < deriv k t) :
    IsMarkedLinkParam I B (fun i => Prod.map id k ∘ c i) (fun j => Prod.map id k ∘ a j) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨isBandSystem_push h1 hk hd, fun j p hp q hq e e' => ?_, fun j t ht => h3 j t ht,
    fun j => (h4 j).prodMap_id hk hd⟩
  exact congrArg k (h2 j p hp q hq e e')

/-- Two parametrised links of the marked surface with disjoint sets of points form, side by
side, a parametrised link of the marked surface. -/
theorem IsMarkedLinkParam.append {n n' m m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {c' : Fin n' → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}
    (h : IsMarkedLinkParam I B c a) (h' : IsMarkedLinkParam I B c' a')
    (hd : Disjoint (bandSystemSet c a) (bandSystemSet c' a')) :
    IsMarkedLinkParam I B (Fin.append c c') (Fin.append a a') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨isBandSystem_append h1 h1' hd, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h2 j
    | right j => rw [Fin.append_right]; exact h2' j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h3 j
    | right j => rw [Fin.append_right]; exact h3' j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h4 j
    | right j => rw [Fin.append_right]; exact h4' j

/-- The image of a link of the marked surface under a change of heights with positive derivative
is a link of the marked surface. -/
theorem IsMarkedLink.prodMap_id {L : Set (F × ℝ)} (h : IsMarkedLink I B L) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hd : ∀ t, 0 < deriv k t) :
    IsMarkedLink I B (Prod.map id k '' L) := by
  obtain ⟨n, m, c, a, hP, rfl⟩ := h
  exact ⟨n, m, _, _, hP.prodMap_id hk hd, (bandSystemSet_comp _ c a).symm⟩

/-- The union of two disjoint links of the marked surface is a link of the marked surface. -/
theorem IsMarkedLink.union {L L' : Set (F × ℝ)} (h : IsMarkedLink I B L)
    (h' : IsMarkedLink I B L') (hd : Disjoint L L') : IsMarkedLink I B (L ∪ L') := by
  obtain ⟨n, m, c, a, hP, rfl⟩ := h
  obtain ⟨n', m', c', a', hP', rfl⟩ := h'
  exact ⟨_, _, _, _, hP.append hP' hd, (bandSystemSet_append c a c' a').symm⟩

/-- Stacking: the first link pushed to positive heights together with the second link pushed to
negative heights is a link of the marked surface. -/
theorem IsMarkedLink.stack {L L' : Set (F × ℝ)} (h : IsMarkedLink I B L)
    (h' : IsMarkedLink I B L') :
    IsMarkedLink I B (Prod.map id Height.up '' L ∪ Prod.map id Height.down '' L') :=
  (h.prodMap_id Height.contDiff_up Height.deriv_up_pos).union
    (h'.prodMap_id Height.contDiff_down Height.deriv_down_pos) (Height.disjoint_image_up_down L L')

/-- The empty family of bands is a parametrised link of the marked surface. -/
theorem isMarkedLinkParam_empty :
    IsMarkedLinkParam I B (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → F × ℝ))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → F × ℝ)) :=
  ⟨(isTangleParam_empty (X := (∅ : Set F))).1, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩

/-- The empty set is a link of the marked surface. -/
theorem isMarkedLink_empty : IsMarkedLink I B (∅ : Set (F × ℝ)) := by
  refine ⟨0, 0, _, _, isMarkedLinkParam_empty, ?_⟩
  ext x
  simp only [bandSystemSet, bandSet, arcBandSet, mem_empty_iff_false, mem_union, mem_ofPred_eq,
    mem_iUnion, false_iff, not_or, not_exists]
  exact ⟨fun i => i.elim0, fun j => j.elim0⟩

omit [TopologicalSpace F] in
/-- Applying two changes of height in succession to a set is applying their composite. -/
theorem image_prodMap_id_image (f g : ℝ → ℝ) (S : Set (F × ℝ)) :
    Prod.map (id : F → F) f '' (Prod.map (id : F → F) g '' S) =
      Prod.map (id : F → F) (fun t => f (g t)) '' S := by
  rw [image_image]
  rfl

namespace MarkedLink

/-- Stacking is compatible with isotopy in the first link. -/
theorem IsotopicB.stack_left {L₁ L₁' : MarkedLink I B} (h : L₁.IsotopicB L₁')
    (L₂ : MarkedLink I B) :
    MarkedLink.IsotopicB (⟨_, L₁.2.stack L₂.2⟩ : MarkedLink I B) ⟨_, L₁'.2.stack L₂.2⟩ := by
  obtain ⟨n, m, c, a, hs, hP, e0, e1⟩ := h
  obtain ⟨n₂, m₂, c₂, a₂, hP₂, e₂⟩ := L₂.2
  have hP₂' := hP₂.prodMap_id Height.contDiff_down Height.deriv_down_pos
  refine ⟨n + n₂, m + m₂,
    fun u => Fin.append (fun i => Prod.map id Height.up ∘ c u i)
      (fun i => Prod.map id Height.down ∘ c₂ i),
    fun u => Fin.append (fun j => Prod.map id Height.up ∘ a u j)
      (fun j => Prod.map id Height.down ∘ a₂ j), ?_, fun u hu => ?_, ?_, ?_⟩
  · exact isSmoothBandDeformation_append
      (isSmoothBandDeformation_push hs (Hf := fun _ => Height.up)
        (Height.contDiff_up.comp contDiff_snd))
      (isSmoothBandDeformation_const hP₂'.1)
  · refine ((hP u hu).prodMap_id Height.contDiff_up Height.deriv_up_pos).append hP₂' ?_
    rw [bandSystemSet_comp, bandSystemSet_comp]
    exact Height.disjoint_image_up_down _ _
  · show Prod.map id Height.up '' L₁.1 ∪ Prod.map id Height.down '' L₂.1 = _
    rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, ← e0, ← e₂]
  · show Prod.map id Height.up '' L₁'.1 ∪ Prod.map id Height.down '' L₂.1 = _
    rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, ← e1, ← e₂]

/-- Stacking is compatible with isotopy in the second link. -/
theorem IsotopicB.stack_right (L₁ : MarkedLink I B) {L₂ L₂' : MarkedLink I B}
    (h : L₂.IsotopicB L₂') :
    MarkedLink.IsotopicB (⟨_, L₁.2.stack L₂.2⟩ : MarkedLink I B) ⟨_, L₁.2.stack L₂'.2⟩ := by
  obtain ⟨n, m, c, a, hs, hP, e0, e1⟩ := h
  obtain ⟨n₁, m₁, c₁, a₁, hP₁, e₁⟩ := L₁.2
  have hP₁' := hP₁.prodMap_id Height.contDiff_up Height.deriv_up_pos
  refine ⟨n₁ + n, m₁ + m,
    fun u => Fin.append (fun i => Prod.map id Height.up ∘ c₁ i)
      (fun i => Prod.map id Height.down ∘ c u i),
    fun u => Fin.append (fun j => Prod.map id Height.up ∘ a₁ j)
      (fun j => Prod.map id Height.down ∘ a u j), ?_, fun u hu => ?_, ?_, ?_⟩
  · exact isSmoothBandDeformation_append (isSmoothBandDeformation_const hP₁'.1)
      (isSmoothBandDeformation_push hs (Hf := fun _ => Height.down)
        (Height.contDiff_down.comp contDiff_snd))
  · refine hP₁'.append ((hP u hu).prodMap_id Height.contDiff_down Height.deriv_down_pos) ?_
    rw [bandSystemSet_comp, bandSystemSet_comp]
    exact Height.disjoint_image_up_down _ _
  · show Prod.map id Height.up '' L₁.1 ∪ Prod.map id Height.down '' L₂.1 = _
    rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, ← e0, ← e₁]
  · show Prod.map id Height.up '' L₁.1 ∪ Prod.map id Height.down '' L₂'.1 = _
    rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, ← e1, ← e₁]

/-- The empty link is a right unit for stacking, up to isotopy: the heights of the first factor
are moved from the positive ones back to all real numbers. -/
theorem isotopic_stack_empty_right (L : MarkedLink I B) :
    MarkedLink.IsotopicB (⟨_, L.2.stack isMarkedLink_empty⟩ : MarkedLink I B) L := by
  obtain ⟨n, m, c, a, hP, e⟩ := L.2
  refine ⟨n, m, fun u i => Prod.map id (Height.unitUp u) ∘ c i,
    fun u j => Prod.map id (Height.unitUp u) ∘ a j, ?_, fun u _ => ?_, ?_, ?_⟩
  · exact isSmoothBandDeformation_push (isSmoothBandDeformation_const hP.1)
      Height.contDiff_unitUp
  · exact hP.prodMap_id (Height.contDiff_mix_apply Height.contDiff_up contDiff_id u)
      (Height.deriv_unitUp_pos u)
  · show Prod.map id Height.up '' L.1 ∪ Prod.map id Height.down '' ∅ = _
    rw [image_empty, union_empty, bandSystemSet_comp, ← e,
      (funext Height.unitUp_zero : Height.unitUp 0 = Height.up)]
  · show L.1 = _
    rw [bandSystemSet_comp, ← e, (funext Height.unitUp_one : Height.unitUp 1 = id),
      Prod.map_id, image_id]

/-- The empty link is a left unit for stacking, up to isotopy. -/
theorem isotopic_stack_empty_left (L : MarkedLink I B) :
    MarkedLink.IsotopicB (⟨_, (isMarkedLink_empty (I := I) (B := B)).stack L.2⟩ : MarkedLink I B)
      L := by
  obtain ⟨n, m, c, a, hP, e⟩ := L.2
  refine ⟨n, m, fun u i => Prod.map id (Height.unitDown u) ∘ c i,
    fun u j => Prod.map id (Height.unitDown u) ∘ a j, ?_, fun u _ => ?_, ?_, ?_⟩
  · exact isSmoothBandDeformation_push (isSmoothBandDeformation_const hP.1)
      Height.contDiff_unitDown
  · exact hP.prodMap_id (Height.contDiff_mix_apply Height.contDiff_down contDiff_id u)
      (Height.deriv_unitDown_pos u)
  · show Prod.map id Height.up '' ∅ ∪ Prod.map id Height.down '' L.1 = _
    rw [image_empty, empty_union, bandSystemSet_comp, ← e,
      (funext Height.unitDown_zero : Height.unitDown 0 = Height.down)]
  · show L.1 = _
    rw [bandSystemSet_comp, ← e, (funext Height.unitDown_one : Height.unitDown 1 = id),
      Prod.map_id, image_id]

/-- Stacking is associative up to isotopy: the three layers are moved by three families of
changes of height whose ranges stay separated. -/
theorem isotopic_stack_assoc (L₁ L₂ L₃ : MarkedLink I B) :
    MarkedLink.IsotopicB (⟨_, (L₁.2.stack L₂.2).stack L₃.2⟩ : MarkedLink I B)
      ⟨_, L₁.2.stack (L₂.2.stack L₃.2)⟩ := by
  obtain ⟨n₁, m₁, c₁, a₁, hP₁, e₁⟩ := L₁.2
  obtain ⟨n₂, m₂, c₂, a₂, hP₂, e₂⟩ := L₂.2
  obtain ⟨n₃, m₃, c₃, a₃, hP₃, e₃⟩ := L₃.2
  have hT : ∀ u, ContDiff ℝ ∞ (Height.assocTop u) := fun u =>
    Height.contDiff_mix_apply (Height.contDiff_up.comp Height.contDiff_up) Height.contDiff_up u
  have hM : ∀ u, ContDiff ℝ ∞ (Height.assocMid u) := fun u =>
    Height.contDiff_mix_apply (Height.contDiff_up.comp Height.contDiff_down)
      (Height.contDiff_down.comp Height.contDiff_up) u
  have hB : ∀ u, ContDiff ℝ ∞ (Height.assocBot u) := fun u =>
    Height.contDiff_mix_apply Height.contDiff_down
      (Height.contDiff_down.comp Height.contDiff_down) u
  refine ⟨n₁ + n₂ + n₃, m₁ + m₂ + m₃,
    fun u => Fin.append (Fin.append (fun i => Prod.map id (Height.assocTop u) ∘ c₁ i)
      (fun i => Prod.map id (Height.assocMid u) ∘ c₂ i))
      (fun i => Prod.map id (Height.assocBot u) ∘ c₃ i),
    fun u => Fin.append (Fin.append (fun j => Prod.map id (Height.assocTop u) ∘ a₁ j)
      (fun j => Prod.map id (Height.assocMid u) ∘ a₂ j))
      (fun j => Prod.map id (Height.assocBot u) ∘ a₃ j), ?_, fun u _ => ?_, ?_, ?_⟩
  · exact isSmoothBandDeformation_append (isSmoothBandDeformation_append
      (isSmoothBandDeformation_push (isSmoothBandDeformation_const hP₁.1)
        Height.contDiff_assocTop)
      (isSmoothBandDeformation_push (isSmoothBandDeformation_const hP₂.1)
        Height.contDiff_assocMid))
      (isSmoothBandDeformation_push (isSmoothBandDeformation_const hP₃.1)
        Height.contDiff_assocBot)
  · refine (((hP₁.prodMap_id (hT u) (Height.deriv_assocTop_pos u)).append
      (hP₂.prodMap_id (hM u) (Height.deriv_assocMid_pos u)) ?_).append
      (hP₃.prodMap_id (hB u) (Height.deriv_assocBot_pos u)) ?_)
    · rw [bandSystemSet_comp, bandSystemSet_comp]
      exact Height.disjoint_image_of_forall_ne (Height.assocTop_ne_assocMid u) _ _
    · rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, bandSystemSet_comp]
      exact (Height.disjoint_image_of_forall_ne (Height.assocTop_ne_assocBot u) _ _).union_left
        (Height.disjoint_image_of_forall_ne (Height.assocMid_ne_assocBot u) _ _)
  · show Prod.map id Height.up '' (Prod.map id Height.up '' L₁.1 ∪ Prod.map id Height.down '' L₂.1)
      ∪ Prod.map id Height.down '' L₃.1 = _
    rw [bandSystemSet_append, bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp,
      bandSystemSet_comp, ← e₁, ← e₂, ← e₃, image_union, image_prodMap_id_image,
      image_prodMap_id_image, (funext Height.assocTop_zero : Height.assocTop 0 = _),
      (funext Height.assocMid_zero : Height.assocMid 0 = _),
      (funext Height.assocBot_zero : Height.assocBot 0 = _)]
  · show Prod.map id Height.up '' L₁.1 ∪ Prod.map id Height.down ''
      (Prod.map id Height.up '' L₂.1 ∪ Prod.map id Height.down '' L₃.1) = _
    rw [bandSystemSet_append, bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp,
      bandSystemSet_comp, ← e₁, ← e₂, ← e₃, image_union, image_prodMap_id_image,
      image_prodMap_id_image, (funext Height.assocTop_one : Height.assocTop 1 = _),
      (funext Height.assocMid_one : Height.assocMid 1 = _),
      (funext Height.assocBot_one : Height.assocBot 1 = _), union_assoc]

end MarkedLink

end Skein
