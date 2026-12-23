/-
Two loops off a band taken out, leaving one cell around the band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreeEquiv
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainMerge
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergedVertices
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBandSteps

/-!
# Two loops off a band

A band whose spine leaves out two loops between three ordinary 2-cells, the second loop in the
2-cell on the far side of the first, is one cell around a band after the 2-cells are merged along
the two loops and the merged one is read from the first side of the rim.  The two merges keep
fixed graphs and keep the functional.

## Main results

* `IsBandIn.exists_mergedBand`: **the two merges.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours base_eq_of_leftDualColours_ne_none)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {Rm κ : Type t} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ} {Γ : Set E} {j : Rm → D}
  {disc : κ → F} {pair : Rm → Rm} {b₀ : Rm} {d₁ d₂ : D}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- A dart kept by a merge is no dart of its side. -/
theorem IsMergeAlong.mem_range_iff {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'} {base₀ : F → D}
    {base' : F' → D'} {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D}
    {L : extendedSpace k C M o base₀ Z →ₗ[k] extendedSpace k C M' o' base' Z'} {d : D}
    (hL : IsMergeAlong k M o base₀ Z M' o' base' Z' ι d L) (x : D) :
    x ∈ Set.range ι ↔ x ≠ d ∧ x ≠ M.flip d := by
  rw [hL.1]
  simp

open Classical in
/-- **The 2-cells at two loops off a band merged.** -/
theorem IsBandIn.exists_mergedBand
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {w : k} (hw : w ≠ 0) (h : IsBandIn S M o base Y Γ j disc)
    (hs : h.cutRim.IsCutSphere k C o base)
    (hloop₁ : M.vert (M.flip d₁) = M.vert d₁) (hloop₂ : M.vert (M.flip d₂) = M.vert d₂)
    (hvert : M.vert d₂ ≠ M.vert d₁) (hne₁ : M.face d₁ ≠ M.face (M.flip d₁))
    (hface : M.face d₂ = M.face (M.flip d₁)) (hne₂ : M.face (M.flip d₂) ≠ M.face d₁)
    (hne₃ : M.face (M.flip d₂) ≠ M.face (M.flip d₁))
    (hY₁ : Y (M.face d₁) = none) (hY₂ : Y (M.face (M.flip d₁)) = none)
    (hY₃ : Y (M.face (M.flip d₂)) = none)
    (hb₁ : base.1 (M.face d₁) = d₁) (hb₂ : base.1 (M.face (M.flip d₁)) = M.flip d₁)
    (hb₃ : base.1 (M.face (M.flip d₂)) = M.flip d₂)
    (hΓ : ∀ x, M.edge x ∈ Γ ↔ x ∉ ({d₁, M.flip d₁, d₂, M.flip d₂} : Set D))
    (hcell : ∀ x, Y (M.face x) = none → M.face x = M.face d₁ ∨ M.face x = M.face (M.flip d₁) ∨
      M.face x = M.face (M.flip d₂))
    (hfull : ∀ x, M.edge x ∈ Γ → Y (M.face x) = none ∨ Y (M.face (M.flip x)) = none)
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hv₀ : M.vert (j b₀) ≠ M.vert (M.flip (j b₀))) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (o₁ : Orientation M₁) (base₁ c₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f})
      (Y₁ : F₁ → Option (Center C)) (hc₁ : ∀ f, Y₁ f ≠ none → base₁.1 f = c₁.1 f) (ι₁ : D₁ → D)
      (L₁ : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M₁ o₁ base₁.1 (leftDualColours Y₁)) (d' : D₁)
      (D₂ V₂ E₂ F₂ : Type t) (_ : Finite D₂) (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂)
      (o₂ : Orientation M₂) (base₂ c₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f})
      (Y₂ : F₂ → Option (Center C)) (hc₂ : ∀ f, Y₂ f ≠ none → base₂.1 f = c₂.1 f) (ι₂ : D₂ → D₁)
      (L₂ : extendedSpace k C M₁ o₁ c₁.1 (leftDualColours Y₁) →ₗ[k]
        extendedSpace k C M₂ o₂ base₂.1 (leftDualColours Y₂))
      (Γ₂ : Set E₂) (j₂ : Rm → D₂) (disc₂ : κ → F₂)
      (h₂ : IsOneCellBand k S pair b₀ M₂ o₂ c₂ Y₂ Γ₂ j₂ disc₂),
      IsMergeAlong k M o base.1 (leftDualColours Y) M₁ o₁ base₁.1 (leftDualColours Y₁) ι₁ d₁ L₁ ∧
        IsMergeAlong k M₁ o₁ c₁.1 (leftDualColours Y₁) M₂ o₂ base₂.1 (leftDualColours Y₂) ι₂ d'
          L₂ ∧
        ι₁ d' = d₂ ∧ M₁.vert (M₁.flip d') = M₁.vert d' ∧
        M₁.face d' ≠ M₁.face (M₁.flip d') ∧
        (∀ f, f ≠ M₁.face d' → c₁.1 f = base₁.1 f) ∧
        (∀ f, f ≠ M₂.face (j₂ b₀) → c₂.1 f = base₂.1 f) ∧
        (∀ b, ι₁ (ι₂ (j₂ b)) = j b) ∧
        ∀ x ∈ fixedNets k M o base.1 (leftDualColours Y),
          ∃ y ∈ fixedNets k M₂ o₂ c₂.1 (leftDualColours Y₂),
            y = extendedRebase k o₂ (fun f => (base₂.2 f).trans (c₂.2 f).symm)
              (base_eq_of_leftDualColours_ne_none Y₂ hc₂)
              (L₂ (extendedRebase k o₁ (fun f => (base₁.2 f).trans (c₁.2 f).symm)
                (base_eq_of_leftDualColours_ne_none Y₁ hc₁) (L₁ x))) ∧
            ∀ g θ, h₂.band.bandNet h₂.sphere g θ r w y = h.bandNet hs g θ r w x := by
  have hw' : ∀ z, walk M z = z :: (walk M z).tail := fun z =>
    CombinatorialMapB.iterate_eq_cons_tail _ _ (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts z))
  have hd₁ : M.edge d₁ ∉ Γ := fun e => (hΓ d₁).1 e (by simp)
  have hmem₂ : d₂ ∈ (walk M (M.flip d₁)).tail := by
    have hm := (mem_walk_iff M (M.flip d₁) d₂).2 hface
    rw [hw', List.mem_cons] at hm
    exact hm.resolve_left fun e => hvert (by rw [e, hloop₁])
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, Y₁, ι₁, em₁, g₁, hM₁, hg₁, hY₁', L₁, hr₁, hold₁, hf₁,
      hP₁⟩ :=
    exists_loopMerge k (C := C) (Γ := Γ) hdim hloop₁ hne₁ hY₁ hY₂ hb₁ hb₂ hd₁ (hw' _) (hw' _)
      ⟨d₂, List.mem_append_right _ hmem₂, hvert⟩
  have hn : ∀ {f : F}, Y f = none → leftDualColours Y f = none := fun e =>
    Option.map_eq_none_iff.2 e
  have hL₁ : IsMergeAlong k M o base.1 (leftDualColours Y) M₁ o₁ base₁.1 (leftDualColours Y₁) ι₁
      d₁ L₁ :=
    ⟨hr₁, hb₁, hb₂, hn hY₁, hn hY₂, em₁, g₁, _, _, hM₁, hg₁, hY₁', hw' _, hw' _, hf₁⟩
  have hout : ∀ x, x ≠ d₁ → x ≠ M.flip d₁ → ∃ y, ι₁ y = x := fun x h₁ h₂ =>
    (hL₁.mem_range_iff x).2 ⟨h₁, h₂⟩
  obtain ⟨d', hd'⟩ := hout d₂ (fun e => hvert (by rw [e]))
    fun e => hvert (by rw [e, hloop₁])
  have hfd' : ι₁ (M₁.flip d') = M.flip d₂ := by rw [hM₁.flip_apply, hd']
  have hK₁ : ∀ y ∈ (walk M d₁).tail ++ (walk M (M.flip d₁)).tail,
      leftDualColours Y (M.face y) = none := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy <;>
      rw [(mem_walk_iff M _ y).1 (List.mem_of_mem_tail hy)]
    exacts [hn hY₁, hn hY₂]
  have hcol₁ : ∀ x, Y₁ (M₁.face x) = none ↔ Y (M.face (ι₁ x)) = none := fun x => by
    rw [← Option.map_eq_none_iff, ← Option.map_eq_none_iff (x := Y (M.face (ι₁ x)))]
    exact Iff.of_eq (congrArg (· = none) (hM₁.colour_face hg₁ hY₁' hK₁ x))
  have hnew : M₁.face d' = g₁ :=
    hM₁.face_eq_new_of_face (hw' _) (hw' _) hr₁ (Or.inr (by rw [hd', hface]))
  have holdd : M₁.face (M₁.flip d') ≠ g₁ := fun e => by
    have := hM₁.face_of_face_eq_new (hw' _) (hw' _) e
    rw [hfd'] at this
    exact this.elim hne₂ hne₃
  have hbd : base₁.1 (M₁.face (M₁.flip d')) = M₁.flip d' := hM₁.injective (by
    rw [← hM₁.base_old _ holdd, hM₁.face_old _ holdd, hfd', hb₃])
  have hloop' : M₁.vert (M₁.flip d') = M₁.vert d' :=
    (hM₁.vert_eq_of_ne (hw' _) (hw' _) hloop₁ (by rw [hd']; exact hvert)
      (by rw [hd', hfd', hloop₂])).symm
  have hne' : M₁.face d' ≠ M₁.face (M₁.flip d') := hnew ▸ holdd.symm
  have hY₁d : Y₁ (M₁.face d') = none := (hcol₁ d').2 (by rw [hd', hface, hY₂])
  have hY₁d' : Y₁ (M₁.face (M₁.flip d')) = none := (hcol₁ _).2 (by rw [hfd', hY₃])
  let c₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f} :=
    ⟨Function.update base₁.1 (M₁.face d') d', fun f => by
      by_cases hf : f = M₁.face d'
      · subst hf
        simp
      · rw [Function.update_of_ne hf, base₁.2]⟩
  have hc₁ : ∀ f, f ≠ M₁.face d' → c₁.1 f = base₁.1 f := fun f hf => Function.update_of_ne hf _ _
  have hc₁Y : ∀ f, Y₁ f ≠ none → base₁.1 f = c₁.1 f := fun f hf =>
    (hc₁ f fun e => hf (by rw [e, hY₁d])).symm
  have hc₁d : c₁.1 (M₁.face d') = d' := by simp [c₁]
  have hc₁d' : c₁.1 (M₁.face (M₁.flip d')) = M₁.flip d' := (hc₁ _ hne'.symm).trans hbd
  -- the band after the first merge
  obtain ⟨Γ₁, j₁, disc₁, h₁, hs₁, hΓ₁, hj₁, -, hv₁⟩ := hP₁.2 h subset_rfl hs
  obtain ⟨Γ₁', j₁', disc₁', h₁', hs₁', hΓ₁', hj₁', -, hv₁'⟩ :=
    (BandMoves.rebase (k := k) o₁ Γ₁ hc₁Y).exists_band hdim h₁ subset_rfl hs₁
  have hΓd : M₁.edge d' ∉ Γ₁' := fun e => by
    have := (hΓ₁ _).1 ((hΓ₁' d').1 e)
    rw [id_eq, hd', hΓ] at this
    exact this (by simp)
  have hw₁ : ∀ z, walk M₁ z = z :: (walk M₁ z).tail := fun z =>
    CombinatorialMapB.iterate_eq_cons_tail _ _ (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M₁.rot⁻¹ * M₁.flip).injective.mem_periodicPts z))
  -- a dart of the merged cell at the vertex of the first loop
  set s := (M.rot⁻¹ * M.flip) (M.flip d₁)
  have hsv : M.vert s = M.vert d₁ := (vert_faceStep _).trans (by rw [M.flip_flip])
  have hsf : M.face s = M.face (M.flip d₁) :=
    ((M.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _))).symm
  have hs₀ : s ≠ M.flip d₁ := fun e => by
    have hc := ((M.face_eq_iff _ _).1 hface.symm).eq_of_left e
    exact hvert (by rw [← hc, hloop₁])
  obtain ⟨s', hs'⟩ := hout s (fun e => hne₁ (by rw [← hsf, e])) hs₀
  have hsd : M₁.vert s' ≠ M₁.vert d' := fun e => hvert (by
    have := hM₁.vert_eq (hw' _) (hw' _) hloop₁ e
    rwa [hs', hd', hsv, eq_comm] at this)
  have hsg : M₁.face s' = M₁.face d' := by
    rw [hnew]
    exact hM₁.face_eq_new_of_face (hw' _) (hw' _) hr₁ (Or.inr (by rw [hs', hsf]))
  have hK₂ : ∃ x ∈ (walk M₁ d').tail ++ (walk M₁ (M₁.flip d')).tail, M₁.vert x ≠ M₁.vert d' := by
    have hm := (mem_walk_iff M₁ d' s').2 hsg
    rw [hw₁, List.mem_cons] at hm
    exact ⟨s', List.mem_append_left _ (hm.resolve_left fun e => hsd (by rw [e])), hsd⟩
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, base₂, Y₂, ι₂, em₂, g₂, hM₂, hg₂, hY₂', L₂, hr₂, hold₂, hf₂,
      hP₂⟩ :=
    exists_loopMerge k (C := C) (base := c₁) (Γ := Γ₁') hdim hloop' hne' hY₁d hY₁d' hc₁d hc₁d' hΓd
      (hw₁ _) (hw₁ _) hK₂
  have hn₁ : ∀ {f : F₁}, Y₁ f = none → leftDualColours Y₁ f = none := fun e =>
    Option.map_eq_none_iff.2 e
  have hL₂ : IsMergeAlong k M₁ o₁ c₁.1 (leftDualColours Y₁) M₂ o₂ base₂.1 (leftDualColours Y₂) ι₂
      d' L₂ :=
    ⟨hr₂, hc₁d, hc₁d', hn₁ hY₁d, hn₁ hY₁d', em₂, g₂, _, _, hM₂, hg₂, hY₂', hw₁ _, hw₁ _, hf₂⟩
  obtain ⟨Γ₂, j₂, disc₂, h₂, hs₂, hΓ₂, hj₂, -, hv₂⟩ := hP₂.2 h₁' subset_rfl hs₁'
  have hj : ∀ b, ι₁ (ι₂ (j₂ b)) = j b := fun b => by
    rw [hj₂, ← hj₁ b]
    exact congrArg ι₁ (hj₁' b)
  have hK₂' : ∀ y ∈ (walk M₁ d').tail ++ (walk M₁ (M₁.flip d')).tail,
      leftDualColours Y₁ (M₁.face y) = none := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy <;>
      rw [(mem_walk_iff M₁ _ y).1 (List.mem_of_mem_tail hy)]
    exacts [hn₁ hY₁d, hn₁ hY₁d']
  have hcol₂ : ∀ x, Y₂ (M₂.face x) = none ↔ Y (M.face (ι₁ (ι₂ x))) = none := fun x => by
    rw [← hcol₁, ← Option.map_eq_none_iff, ← Option.map_eq_none_iff (x := Y₁ (M₁.face (ι₂ x)))]
    exact Iff.of_eq (congrArg (· = none) (hM₂.colour_face hg₂ hY₂' hK₂' x))
  have hone : ∀ f, Y₂ f = none → f = g₂ := fun f hf => by
    by_contra hne
    obtain ⟨hA, hB⟩ := hold₂ f hne
    set y := ι₂ (base₂.1 f)
    have hy : M₁.face y ≠ g₁ := fun e => hA (e.trans hnew.symm)
    have hYy : Y (M.face (ι₁ y)) = none := (hcol₂ _).1 (by rwa [base₂.2])
    obtain ⟨h₁₁, h₁₂⟩ := hold₁ _ hy
    rw [hM₁.face_old _ hy] at h₁₁ h₁₂
    rcases hcell _ hYy with e | e | e
    · exact h₁₁ e
    · exact h₁₂ e
    · exact hB (hM₁.face_eq_of_face_eq hy holdd (by rw [hfd', e]))
  have hedge : ∀ x, M₂.edge x ∈ Γ₂ := fun x => by
    rw [hΓ₂]
    refine (hΓ₁' (ι₂ x)).2 ((hΓ₁ _).2 ((hΓ _).2 ?_))
    have h' := (hL₂.mem_range_iff _).1 ⟨x, rfl⟩
    have h'' := (hL₁.mem_range_iff _).1 ⟨ι₂ x, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h''.1, h''.2, fun e => h'.1 (hM₁.injective (e.trans hd'.symm)),
      fun e => h'.2 (hM₁.injective (e.trans hfd'.symm))⟩
  have hflip : ∀ x, ι₁ (ι₂ (M₂.flip x)) = M.flip (ι₁ (ι₂ x)) := fun x => by
    rw [hM₂.flip_apply, hM₁.flip_apply]
  have hinj : ∀ {x y}, ι₁ (ι₂ x) = ι₁ (ι₂ y) → x = y := fun e =>
    hM₂.injective (hM₁.injective e)
  have hrim : Y₂ (M₂.face (j₂ b₀)) = none := h₂.cutRim.face_rim b₀
  let c₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f} :=
    ⟨Function.update base₂.1 (M₂.face (j₂ b₀)) (j₂ b₀), fun f => by
      by_cases hf : f = M₂.face (j₂ b₀)
      · subst hf
        simp
      · rw [Function.update_of_ne hf, base₂.2]⟩
  have hc₂ : ∀ f, f ≠ M₂.face (j₂ b₀) → c₂.1 f = base₂.1 f := fun f hf =>
    Function.update_of_ne hf _ _
  have hc₂Y : ∀ f, Y₂ f ≠ none → base₂.1 f = c₂.1 f := fun f hf =>
    (hc₂ f fun e => hf (by rw [e, hrim])).symm
  have h₃ := h₂.rebase hc₂Y
  have hs₃ : h₃.cutRim.IsCutSphere k C o₂ c₂ := h₂.cutRim.isCutSphere_rebase hs₂
  obtain ⟨hcomp, heuler⟩ := h₃.cutRim.sphere_of_one_cell
    (fun f g hf hg => (hone f hf).trans (hone g hg).symm)
    (fun e => by obtain ⟨x, rfl⟩ := M₂.edge_surjective e; exact hedge x) hroot b₀
  have key : IsOneCellBand k S pair b₀ M₂ o₂ c₂ Y₂ Γ₂ j₂ disc₂ := by
    refine ⟨h₃, hs₃, fun f g hf hg => (hone f hf).trans (hone g hg).symm, fun e => ?_,
      fun b hb => hinj ?_, fun b hb hn' => hpair' b hb ?_, by simp [c₂], fun e => ?_,
      hroot, hcomp, heuler⟩
    · obtain ⟨x, rfl⟩ := M₂.edge_surjective e
      rcases hfull (ι₁ (ι₂ x)) ((hΓ₁ _).1 ((hΓ₁' _).1 ((hΓ₂ x).1 (hedge x)))) with hx | hx
      · obtain ⟨b, hb⟩ := h₃.cutRim.mem_range.2 ⟨(hcol₂ x).2 hx, hedge x⟩
        exact ⟨b, congrArg _ hb⟩
      · obtain ⟨b, hb⟩ := h₃.cutRim.mem_range.2
          ⟨(hcol₂ (M₂.flip x)).2 (by rw [hflip]; exact hx), hedge _⟩
        exact ⟨b, by rw [hb, M₂.edge_flip_eq]⟩
    · rw [hflip, hj, hj]
      exact hpair b hb
    · have hy := (hcol₂ _).1 hn'
      rwa [hflip, hj] at hy
    · refine hv₀ ?_
      have := hM₁.vert_eq (hw' _) (hw' _) hloop₁ (hM₂.vert_eq (hw₁ _) (hw₁ _) hloop' e)
      rwa [hflip, hj] at this
  refine ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, o₁, base₁, c₁, Y₁, hc₁Y, ι₁, L₁, d', D₂, V₂, E₂, F₂, ‹_›, M₂,
    o₂, base₂, c₂, Y₂, hc₂Y, ι₂, L₂, Γ₂, j₂, disc₂, key, hL₁, hL₂, hd', hloop', hne', hc₁, hc₂,
    hj, fun x hx => ⟨_, ?_, rfl, fun g θ => ?_⟩⟩
  · exact extendedRebase_mem_fixedNets k _ _ (hP₂.1 _ (extendedRebase_mem_fixedNets k _ _
      (hP₁.1 _ hx)))
  · rw [hv₁ g θ r w hw x, hv₁' g θ r w, hv₂ g θ r w hw,
      h₂.bandNet_rebase r hc₂Y h₃ hs₂ hs₃ g θ w]
    simp only [pow_zero, one_mul]
    rfl

end ShortProofs.TuraevViroExtended

end
