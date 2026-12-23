import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SurfaceAgreement
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MotionAgreement

/-!
# Motions of surfaces that agree over a part of the plane

Let two cobordisms agree over a part of the plane during an interval, and let motions of one
column of each keep the part. Over it and outside the disc of the column the path of a point
under one motion lies in both surfaces, so the two motions agree at the crossings and rims there
and carry the components there alike.

## Main results

* `LinkCobordism.AgreeOn.agreesOn`;
* `LinkCobordism.AgreeOn.planeMap_eq_of_isSlotList`,
  `LinkCobordism.AgreeOn.spaceMap_eq_of_isSlotList`,
  `LinkCobordism.AgreeOn.spaceMap_eq_of_isRimList`, `LinkCobordism.AgreeOn.spaceMap_image_range`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.AgreeOn

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁}
  {Ω : Set (ℝ × ℝ)} {L L' : Link}

/-- Slices at a time of agreement agree over the part. -/
theorem agreesOn {I : Set ℝ} {t : ℝ} (h : AgreeOn T T' Ω I) (hL : T.IsSliceAt t L)
    (hL' : T'.IsSliceAt t L') (ht : t ∈ I) : L.AgreesOn L' Ω where
  mem_iff _ hx := (h.mem_image_iff hL hL' ht hx).symm
  exists_pos_smul _ _ hs _ _ he := h.exists_pos_smul hL hL' ht he hs

variable {c₁ c₀ c₀' : ℝ × ℝ} {r₁ ρ ρ' s t : ℝ} (h : AgreeOn T T' Ω (Icc s t))
  (hst : s ≤ t) (hL : T.IsSliceAt s L)
  (M : T.ColumnMotion c₁ r₁ c₀ ρ s t) (M' : T'.ColumnMotion c₁ r₁ c₀' ρ' s t)
  (hkeep' : ∀ u x, (M'.planeFlow u x).1 ∈ Ω ↔ x.1 ∈ Ω)
include h hst hL hkeep'

/-- Over the part, outside the disc, the path of a point under a motion of one surface lies in
the other. -/
theorem flow_mem {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.image)
    (hout : (x 0, x 1) ∈ Ω) (hout₁ : (x 0, x 1) ∉ openRoundDisc c₁ r₁) :
    ∀ σ ∈ Icc s t, (((M'.flow (σ - s) (x, s)).1, σ) : SpaceTime) ∈ T.carrier ∧
      T.IsMovingPart c₁ r₁ s t
        ((M'.flow (σ - s) (x, s)).1 0, (M'.flow (σ - s) (x, s)).1 1) := by
  intro σ hσ
  have hxT' : ((x, s) : SpaceTime) ∈ T'.carrier :=
    (h.mem_carrier_iff (p := (x, s)) (left_mem_Icc.2 hst) hout).1 (hL.1.symm.subset hx)
  obtain ⟨hmem, htime, -⟩ :=
    M'.orbit_mem (p := (x, s)) hxT' (left_mem_Icc.2 hst) (.inl hout₁) hσ
  have hout' : shadowPoint (M'.flow (σ - s) (x, s)) ∈ Ω ∧
      shadowPoint (M'.flow (σ - s) (x, s)) ∉ openRoundDisc c₁ r₁ := by
    rw [M'.shadowPoint_flow, hkeep', M'.mem_openRoundDisc_iff]
    exact ⟨hout, hout₁⟩
  have e : (((M'.flow (σ - s) (x, s)).1, σ) : SpaceTime) = M'.flow (σ - s) (x, s) :=
    Prod.ext rfl htime.symm
  rw [e]
  exact ⟨(h.mem_carrier_iff (htime.symm ▸ hσ) hout'.1).2 hmem, .inl hout'.2⟩

/-- The two motions agree at the points over a crossing over the part outside the disc. -/
theorem spaceMap_eq_of_isSlotList {D : LinkDiagram} (V : D.Drawing L) {P : ℝ × ℝ} {k : ℕ}
    {e : Fin k → PictureEnd} (he : L.IsSlotList P e) (hP : P ∈ Ω)
    (hP₁ : P ∉ openRoundDisc c₁ r₁) (j : Fin k) :
    M.spaceMap (e j).1 = M'.spaceMap (e j).1 := by
  obtain ⟨hk, ⟨i, u⟩, ⟨i', u'⟩, positive, hu, hw, hz, -, -, -, hlist⟩ := he
  dsimp only at hu hw hz hlist
  have key : ∀ x ∈ L.image, ∀ y ∈ L.image, x ≠ y → (x 0, x 1) = P → (y 0, y 1) = P →
      M.spaceMap x = M'.spaceMap x := fun x hx y hy hxy hxP hyP => by
    subst hxP
    have hpx := h.flow_mem hst hL M' hkeep' hx hP hP₁
    have hpy := h.flow_mem hst hL M' hkeep' hy (hyP ▸ hP) (hyP ▸ hP₁)
    have hc : ∀ z, Continuous fun σ => (M'.flow (σ - s) (z, s)).1 := fun z =>
      (M'.contDiff_flow.continuous.comp
        ((continuous_id.sub continuous_const).prodMk continuous_const)).fst
    have h' := M.spaceMap_eq_of_crossingPath hL hst V (hc x).continuousOn
      (fun σ hσ => (hpx σ hσ).1) (fun σ hσ => (hpy σ hσ).1) (fun σ _ he => hxy <| by
        have e' : M'.flow (σ - s) (x, s) = M'.flow (σ - s) (y, s) :=
          Prod.ext he ((M'.flow_time (σ - s) (x, s)).trans (M'.flow_time (σ - s) (y, s)).symm)
        have e'' := congrArg (M'.flow (-(σ - s))) e'
        simp only [← M'.flow_add, neg_add_cancel, M'.flow_zero, Prod.mk.injEq, and_true] at e''
        exact e'')
      (fun σ _ => (M'.shadowPoint_flow (σ - s) (x, s)).trans
        ((congrArg (fun Q => (M'.planeFlow (σ - s) (Q, s)).1) hyP.symm).trans
          (M'.shadowPoint_flow (σ - s) (y, s)).symm)) fun σ hσ => (hpx σ hσ).2
    simp only [sub_self, M'.flow_zero] at h'
    exact h'
  have hux : L.curve i u ∈ L.image := mem_iUnion.2 ⟨i, u, rfl⟩
  have hwx : L.curve i' u' ∈ L.image := mem_iUnion.2 ⟨i', u', rfl⟩
  have hne : L.curve i u ≠ L.curve i' u' := fun e' => hz.ne (congrArg (fun z => z 2) e').symm
  have hup := key _ hux _ hwx hne hu hw
  have hlow := key _ hwx _ hux hne.symm hw hu
  rw [hlist j]
  subst hk
  fin_cases j <;> assumption

/-- The two plane maps agree at a crossing over the part outside the disc. -/
theorem planeMap_eq_of_isSlotList {D : LinkDiagram} (V : D.Drawing L) {P : ℝ × ℝ} {k : ℕ}
    {e : Fin k → PictureEnd} (he : L.IsSlotList P e) (hP : P ∈ Ω)
    (hP₁ : P ∉ openRoundDisc c₁ r₁) : M.planeMap P = M'.planeMap P := by
  obtain ⟨rfl, ⟨i, u⟩, ⟨i', u'⟩, positive, hu, -, -, -, -, -, hlist⟩ := id he
  have hj : (e 1).1 = L.curve i u := by
    rw [hlist 1]
    rfl
  have h' := h.spaceMap_eq_of_isSlotList hst hL M M' hkeep' V he hP hP₁ 1
  rw [hj] at h'
  rw [← hu]
  show M.planeMap (L.curve i u 0, L.curve i u 1) = M'.planeMap (L.curve i u 0, L.curve i u 1)
  rw [← M.spaceMap_shadow, ← M'.spaceMap_shadow, h']

/-- The two motions agree at the points over a rim kept by both and over the part outside the disc. -/
theorem spaceMap_eq_of_isRimList {c₂ : ℝ × ℝ} {r₂ : ℝ} {m : ℕ} {e : Fin m → PictureEnd}
    (he : L.IsRimList c₂ r₂ e)
    (hrim : ∀ u x, (M.planeFlow u x).1 ∈ roundDisc c₂ r₂ \ openRoundDisc c₂ r₂ ↔
      x.1 ∈ roundDisc c₂ r₂ \ openRoundDisc c₂ r₂)
    (hrim' : ∀ u x, (M'.planeFlow u x).1 ∈ roundDisc c₂ r₂ \ openRoundDisc c₂ r₂ ↔
      x.1 ∈ roundDisc c₂ r₂ \ openRoundDisc c₂ r₂)
    (j : Fin m) (hj : ((e j).1 0, (e j).1 1) ∈ Ω)
    (hj₁ : ((e j).1 0, (e j).1 1) ∉ openRoundDisc c₁ r₁) :
    M.spaceMap (e j).1 = M'.spaceMap (e j).1 := by
  obtain ⟨i, u, hu, -⟩ := he.1 j
  have hp := h.flow_mem hst hL M' hkeep' (hu ▸ mem_iUnion.2 ⟨i, u, rfl⟩) hj hj₁
  have h' := M.spaceMap_eq_of_path hst (x := fun σ => (M'.flow (σ - s) ((e j).1, s)).1)
    ((M'.contDiff_flow.continuous.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).fst).continuousOn
    (finite_range fun l => (e l).1) fun σ hσ => by
      obtain ⟨i', u', hu'⟩ :=
        mem_iUnion.1 (M.flow_back_mem_image hL hst hσ (hp σ hσ).1 (hp σ hσ).2)
      rw [← hu']
      refine he.2.1 i' u' ?_
      have hm : L.shadow i' u' ∈ roundDisc c₂ r₂ \ openRoundDisc c₂ r₂ := by
        rw [show L.shadow i' u' = _ from (congrArg (fun z => ((z 0, z 1) : ℝ × ℝ)) hu').trans
            (M.shadowPoint_flow (s - σ) _), hrim]
        show shadowPoint (M'.flow (σ - s) ((e j).1, s)) ∈ _
        rw [M'.shadowPoint_flow, hrim']
        exact ⟨he.mem_roundDisc j, he.notMem_openRoundDisc j⟩
      exact le_antisymm hm.1 (not_lt.1 hm.2)
  simp only [sub_self, M'.flow_zero] at h'
  exact h'

variable (hL' : T'.IsSliceAt s L')
  (hkeep : ∀ u x, (M.planeFlow u x).1 ∈ Ω ↔ x.1 ∈ Ω)
include hL' hkeep

/-- The two motions carry a component over an open subset of the part, outside the disc, onto the
same set. -/
theorem spaceMap_image_range {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {i : Fin L.numComponents} (hi : ∀ u, L.shadow i u ∈ U ∧ L.shadow i u ∉ openRoundDisc c₁ r₁) :
    M.spaceMap '' range (L.curve i) = M'.spaceMap '' range (L.curve i) := by
  obtain ⟨j, hj⟩ := (h.agreesOn hL hL' (left_mem_Icc.2 hst)).exists_range_eq hU hUΩ
    fun u => (hi u).1
  have hout : ∀ x ∈ range (L.curve i),
      (x 0, x 1) ∈ Ω ∧ (x 0, x 1) ∉ openRoundDisc c₁ r₁ := by
    rintro _ ⟨u, rfl⟩
    exact ⟨hUΩ (hi u).1, (hi u).2⟩
  have hc : ∀ {K₀ K₁ : Link} {S : LinkCobordism K₀ K₁} {c₀ : ℝ × ℝ} {ρ : ℝ}
      (N : S.ColumnMotion c₁ r₁ c₀ ρ s t) (x : EuclideanSpace ℝ (Fin 3)),
      ContinuousOn (fun σ => (N.flow (σ - s) (x, s)).1) (Icc s t) := fun N x =>
    (N.contDiff_flow.continuous.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).fst.continuousOn
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hp := h.symm.flow_mem hst hL' M hkeep (mem_iUnion.2 ⟨j, hj ▸ hx⟩) (hout x hx).1
      (hout x hx).2
    have h' := M'.spaceMap_symm_mem_range_of_path hL' hst (i := j) (hc M x)
      (fun σ hσ => (hp σ hσ).1) (fun σ hσ => (hp σ hσ).2) (by simpa [M.flow_zero, hj] using hx)
    exact ⟨_, hj ▸ h', M'.spaceMap.apply_symm_apply _⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hp := h.flow_mem hst hL M' hkeep' (mem_iUnion.2 ⟨i, hx⟩) (hout x hx).1 (hout x hx).2
    have h' := M.spaceMap_symm_mem_range_of_path hL hst (i := i) (hc M' x)
      (fun σ hσ => (hp σ hσ).1) (fun σ hσ => (hp σ hσ).2) (by simpa [M'.flow_zero] using hx)
    exact ⟨_, h', M.spaceMap.apply_symm_apply _⟩

end Canon.LinkCobordism.AgreeOn

end
