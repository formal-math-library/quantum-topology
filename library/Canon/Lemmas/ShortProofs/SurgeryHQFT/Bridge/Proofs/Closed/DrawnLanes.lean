/-
The lanes of a drawn closed braid and their value.
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.Drawing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.WordLanes

/-!
# The lanes of a drawing

The strands of a word at their places in the box of a drawing, run backwards along a depth that
falls from beyond the length of the word to below zero, are lanes.  Sliding their ends to the
places on the straight page and mixing the two places does not change the value, which is the
braid of the word on the slots.

## Main definitions

* `ShortProofs.SurgeryHQFT.drawnLanes`: the lanes.

## Main results

* `ShortProofs.SurgeryHQFT.labelVal_drawnLanes`: their value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set FieldTheoryResults.Orbifold
open LatticeConjectures.Skein.LabelledLanes
open Braid (strand strandPerm)
open scoped ContDiff

universe w v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {n : ℕ}

/-- A depth that rests beyond the ends of the word near the ends of the interval. -/
def IsDrawnDepth (L : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ ∃ δ > 0, ∀ t, (t ≤ δ → L ≤ ψ t) ∧ (1 - δ ≤ t → ψ t ≤ 0)

variable {W : List (Fin (n - 1) × Bool)} {ψ : ℝ → ℝ}

/-- Near the ends the strands rest in their slots. -/
theorem IsDrawnDepth.exists_rest (h : IsDrawnDepth W.length ψ) : ∃ δ > 0, ∀ k t,
    (t ≤ δ → strand W k (ψ t) = ((strandPerm W k).val : ℂ)) ∧
      (1 - δ ≤ t → strand W k (ψ t) = (k.val : ℂ)) := by
  obtain ⟨-, δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun k t => ⟨fun ht => Braid.strand_of_length_le W k ((h t).1 ht),
    fun ht => Braid.strand_of_nonpos W k ((h t).2 ht)⟩⟩

/-- The bottom of a strand. -/
theorem IsDrawnDepth.strand_zero (h : IsDrawnDepth W.length ψ) (k : Fin n) :
    strand W k (ψ 0) = ((strandPerm W k).val : ℂ) := by
  obtain ⟨δ, hδ, h⟩ := h.exists_rest
  exact (h k 0).1 hδ.le

/-- The top of a strand. -/
theorem IsDrawnDepth.strand_one (h : IsDrawnDepth W.length ψ) (k : Fin n) :
    strand W k (ψ 1) = (k.val : ℂ) := by
  obtain ⟨δ, hδ, h⟩ := h.exists_rest
  exact (h k 1).2 (by linarith)

/-- The strands of a word stand at places in the square. -/
theorem drawnPlace_strand_mem (W : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    drawnPlace n (strand W k t) ∈ openSquare := by
  obtain ⟨h₁, h₂⟩ := Braid.strand_re_mem W k t
  exact drawnPlace_mem (by linarith) (by linarith)
    ((Braid.strand_abs_im_le W _ _).trans_lt (by norm_num))

/-- **The lanes of the strands of a word in the box of a drawing.** -/
def drawnLanes (W : List (Fin (n - 1) × Bool)) (ψ : ℝ → ℝ) (h : IsDrawnDepth W.length ψ) :
    Lanes n where
  pos k t := drawnPlace n (strand W k (ψ t))
  contDiff_pos k := (contDiff_drawnPlace n).comp ((Braid.contDiff_strand W k).comp h.1)
  pos_mem k _ := drawnPlace_strand_mem W k _
  pos_injective _ _ _ he := Braid.strand_injective W _ (drawnPlace_injective he)
  const_near := by
    obtain ⟨δ, hδ, hh⟩ := h.exists_rest
    exact ⟨δ, hδ, fun k t => ⟨fun ht => by rw [(hh k t).1 ht, (hh k 0).1 hδ.le],
      fun ht => by rw [(hh k t).2 ht, (hh k 1).2 (by linarith)]⟩⟩
  fst_zero k := by rw [h.strand_zero, drawnPlace_natCast]
  fst_one k := by rw [h.strand_one, drawnPlace_natCast]

/-- The place of a lane of a drawing. -/
theorem drawnLanes_pos (h : IsDrawnDepth W.length ψ) (k : Fin n) (t : ℝ) :
    (drawnLanes W ψ h).pos k t = drawnPlace n (strand W k (ψ t)) :=
  rfl

variable {ι : Type w}

/-- At the bottom a strand stands at the slot where it ends. -/
theorem hasLabels_drawnLanes_zero (h : IsDrawnDepth W.length ψ) (lab : Fin n → ι) :
    HasLabels (drawnLanes W ψ h) lab 0 (slotRow fun s => lab ((strandPerm W).symm s)) :=
  ⟨(strandPerm W).symm, fun i j hij => by
      simpa [drawnLanes_pos, h.strand_zero] using strictMono_drawnPlace_slot hij,
    (labels_slotRow _).symm⟩

/-- At the top a strand stands at its slot. -/
theorem hasLabels_drawnLanes_one (h : IsDrawnDepth W.length ψ) (lab : Fin n → ι) :
    HasLabels (drawnLanes W ψ h) lab 1 (slotRow lab) :=
  ⟨Equiv.refl _, fun i j hij => by
      simpa [drawnLanes_pos, h.strand_one] using strictMono_drawnPlace_slot hij,
    (labels_slotRow _).symm⟩

/-- The two places of a point of the page mixed in the proportion `r`. -/
def mixedPlace (n : ℕ) (r : ℝ) (z : ℂ) : ℝ × ℝ :=
  (1 - r) • drawnPlace n z + r • pagePlace n z

/-- Mixing keeps different points apart. -/
theorem mixedPlace_injective {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Function.Injective (mixedPlace n r) := fun z z' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  simp only [drawnPlace, pagePlace, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  have hs := DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.straightScale_pos n
  set s := DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.straightScale n
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1 / 2) := by positivity
  have hc : 0 < (1 - r) * (1 / ((n : ℝ) + 1 / 2)) + r * (4 / 3 * s) := by
    rcases hr.1.eq_or_lt with h | h
    · subst h; simpa using hn
    · have := mul_nonneg (sub_nonneg.2 hr.2) hn.le
      have := mul_pos h hs
      linarith
  have hd : 0 < (1 - r) / 2 + r * s := by
    rcases hr.1.eq_or_lt with h | h
    · subst h; norm_num
    · have := mul_pos h hs
      linarith [hr.2]
  refine Complex.ext ?_ ?_
  · exact sub_eq_zero.1 ((mul_eq_zero.1 (show ((1 - r) * (1 / ((n : ℝ) + 1 / 2)) + r * (4 / 3 * s)) *
      (z.re - z'.re) = 0 by linear_combination h₂)).resolve_left hc.ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 (show ((1 - r) / 2 + r * s) *
      (z.im - z'.im) = 0 by linear_combination -h₁)).resolve_left hd.ne')

/-- Mixed places of the strands are in the square. -/
theorem mixedPlace_strand_mem (W : List (Fin (n - 1) × Bool)) (k : Fin n) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) : mixedPlace n r (strand W k t) ∈ openSquare :=
  ((convex_Ioo _ _).prod (convex_Ioo _ _)) (drawnPlace_strand_mem W k t)
    (pagePlace_strand_mem W k t) (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)

/-- Mixing two slots. -/
theorem mixedPlace_natCast (r : ℝ) (j : ℕ) : mixedPlace n r (j : ℂ) =
    (1 / 2, (1 - r) * (drawnPlace n (j : ℂ)).2 + r * (pagePlace n (j : ℂ)).2) := by
  simp [mixedPlace, drawnPlace, pagePlace]
  ring

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) (pt : ι → V × Bool)

/-- **The value of the lanes of a drawing is the braid of the word on the slots.** -/
theorem labelVal_drawnLanes (h : IsDrawnDepth W.length ψ) (lab : Fin n → ι)
    (hlab : Function.Injective lab) :
    labelVal pt hθ (drawnLanes W ψ h) lab (hasLabels_drawnLanes_zero h lab)
        (hasLabels_drawnLanes_one h lab) =
      eqToHom (labelObj_slotRow pt fun s => lab ((strandPerm W).symm s)) ≫
        slotBraid W (fun s => RibbonDiagramB.signedObj (pt (lab s))) ≫
        eqToHom (labelObj_slotRow pt lab).symm := by
  let g : ℝ → ℝ := smoothStep (1 / 3) (2 / 3)
  have hg13 : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  let φ : ℝ → ℝ := fun t => (W.length : ℝ) * (1 - g t)
  have hφ : IsDepthProfile W.length φ := isDepthProfile_step _
  let a : Fin n → ℝ := fun k => (drawnPlace n (((strandPerm W k : Fin n) : ℕ) : ℂ)).2
  let b : Fin n → ℝ := fun k => (pagePlace n (((strandPerm W k : Fin n) : ℕ) : ℂ)).2
  let c : Fin n → ℝ := fun k => (pagePlace n ((k : ℕ) : ℂ)).2
  let d : Fin n → ℝ := fun k => (drawnPlace n ((k : ℕ) : ℂ)).2
  have hp : ∀ k : Fin n, pagePlace n ((k : ℕ) : ℂ) ∈ openSquare := fun k => by
    simpa [Braid.strand_zero] using pagePlace_strand_mem W k 0
  have hab : ∀ i j, a i < a j → b i < b j := fun i j e =>
    strictMono_snd_pagePlace (strictMono_drawnPlace_slot.lt_iff_lt.1 e)
  have hcd : ∀ i j, c i < c j → d i < d j := fun i j e =>
    strictMono_drawnPlace_slot (strictMono_snd_pagePlace.lt_iff_lt.1 e)
  let S := Lanes.slide a b (fun k => (drawnPlace_slot_mem _).2) (fun k => (hp _).2)
    (strictMono_drawnPlace_slot.injective.comp (strandPerm W).injective) hab
  let S' := Lanes.slide c d (fun k => (hp k).2) (fun k => (drawnPlace_slot_mem k).2)
    strictMono_snd_pagePlace.injective hcd
  let N := wordLanes W φ hφ
  have hpage : ∀ (k : Fin n), pagePlace n ((k : ℕ) : ℂ) = (1 / 2, c k) := fun k =>
    Prod.ext (by simp [pagePlace]) rfl
  have hNS' : ∀ k, N.pos k 1 = S'.pos k 0 := fun k => by
    rw [show S'.pos k 0 = _ from Lanes.slide_pos_zero .., wordLanes_pos,
      hφ.apply_one, Braid.strand_zero, hpage]
  have hSN : ∀ k, S.pos k 1 = (N.concat S' hNS').pos k 0 := fun k => by
    rw [show S.pos k 1 = _ from Lanes.slide_pos_one .., Lanes.concat_pos_zero,
      wordLanes_pos, hφ.apply_zero, Braid.strand_length, hpage]
  let M := S.concat (N.concat S' hNS') hSN
  -- `M` is one family of mixed places
  let mix : ℝ → ℝ := fun t => g (2 * t) - g (4 * t - 3)
  let dep : ℝ → ℝ := fun t => φ (4 * t - 2)
  have hmix : ∀ t, mix t ∈ Icc (0 : ℝ) 1 := fun t => by
    have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (4 * t - 3)
    have h1 := smoothStep_le_one (1 / 3) (2 / 3) (2 * t)
    refine ⟨sub_nonneg.2 ?_, by show g _ - g _ ≤ 1; simp only [g]; linarith⟩
    rcases le_total t (3 / 4) with ht | ht
    · show g _ ≤ g _
      simp only [g]
      rw [smoothStep_of_le hg13 (by linarith : 4 * t - 3 ≤ 1 / 3)]
      exact smoothStep_nonneg _ _ _
    · simp only [g]
      rw [smoothStep_of_ge hg13 (by linarith : 2 / 3 ≤ 2 * t)]
      exact smoothStep_le_one _ _ _
  have hM : ∀ k t, M.pos k t = mixedPlace n (mix t) (strand W k (dep t)) := by
    intro k t
    rcases le_total t (1 / 2) with ht | ht
    · rw [show M.pos k t = _ from Lanes.concat_pos_of_le S _ hSN k ht]
      simp only [mix, dep, φ, g]
      rw [smoothStep_of_le hg13 (by linarith : 4 * t - 3 ≤ 1 / 3),
        smoothStep_of_le hg13 (by linarith : 4 * t - 2 ≤ 1 / 3), sub_zero, sub_zero, mul_one,
        Braid.strand_length, mixedPlace_natCast]
      rfl
    · rw [show M.pos k t = _ from Lanes.concat_pos_of_ge S _ hSN k ht]
      have h2 : g (2 * t) = 1 := smoothStep_of_ge hg13 (by linarith)
      rcases le_total (2 * t - 1) (1 / 2) with ht' | ht'
      · rw [Lanes.concat_pos_of_le N S' hNS' k ht', wordLanes_pos]
        simp only [mix, dep, h2]
        rw [show g (4 * t - 3) = 0 from smoothStep_of_le hg13 (by linarith), sub_zero,
          show 2 * (2 * t - 1) = 4 * t - 2 by ring]
        simp [mixedPlace]
      · rw [Lanes.concat_pos_of_ge N S' hNS' k ht']
        simp only [mix, dep, φ, h2]
        rw [show g (4 * t - 2) = 1 from smoothStep_of_ge hg13 (by linarith), sub_self, mul_zero,
          Braid.strand_zero, mixedPlace_natCast, show 4 * t - 3 = 2 * (2 * t - 1) - 1 by ring]
        show ((1 / 2 : ℝ), _) = _
        refine Prod.ext rfl ?_
        show (1 - _) * c k + _ * d k = (1 - (1 - _)) * d k + (1 - _) * c k
        ring
  -- the rows
  have hS₀ : HasLabels S lab 0 (slotRow fun s => lab ((strandPerm W).symm s)) :=
    ⟨(strandPerm W).symm, fun i j hij => by
        simpa [S, Lanes.slide_pos_zero, a] using strictMono_drawnPlace_slot hij,
      (labels_slotRow _).symm⟩
  have hS₁ : HasLabels S lab 1 (slotRow fun s => lab ((strandPerm W).symm s)) :=
    ⟨(strandPerm W).symm, fun i j hij => by
        simpa [S, Lanes.slide_pos_one, b] using strictMono_snd_pagePlace hij,
      (labels_slotRow _).symm⟩
  have hN₀ := hasLabels_wordLanes_zero hφ lab
  have hN₁ := hasLabels_wordLanes_one hφ lab
  have hS'₀ : HasLabels S' lab 0 (slotRow lab) :=
    ⟨Equiv.refl _, fun i j hij => by
        simpa [S', Lanes.slide_pos_zero, c] using strictMono_snd_pagePlace hij,
      (labels_slotRow _).symm⟩
  have hS'₁ : HasLabels S' lab 1 (slotRow lab) :=
    ⟨Equiv.refl _, fun i j hij => by
        simpa [S', Lanes.slide_pos_one, d] using strictMono_drawnPlace_slot hij,
      (labels_slotRow _).symm⟩
  have hNS₀ : HasLabels (N.concat S' hNS') lab 0
      (slotRow fun s => lab ((strandPerm W).symm s)) := by
    simpa only [HasLabels, Lanes.concat_pos_zero] using hN₀
  have hNS₁ : HasLabels (N.concat S' hNS') lab 1 (slotRow lab) := by
    simpa only [HasLabels, Lanes.concat_pos_one] using hS'₁
  have hM₀ : HasLabels M lab 0 (slotRow fun s => lab ((strandPerm W).symm s)) := by
    simpa only [M, HasLabels, Lanes.concat_pos_zero] using hS₀
  have hM₁ : HasLabels M lab 1 (slotRow lab) := by
    simpa only [M, HasLabels, Lanes.concat_pos_one] using hNS₁
  -- the value of `M`
  have hvM : labelVal pt hθ M lab hM₀ hM₁ =
      eqToHom (labelObj_slotRow pt fun s => lab ((strandPerm W).symm s)) ≫
        slotBraid W (fun s => RibbonDiagramB.signedObj (pt (lab s))) ≫
        eqToHom (labelObj_slotRow pt lab).symm := by
    have e₁ := labelVal_slide pt hθ _ _ _ hab lab hS₀ hS₁ rfl
    have e₂ := labelVal_slide pt hθ _ _ _ hcd lab hS'₀ hS'₁ rfl
    rw [← rowMap_eq_rebracket (𝟙 _) rfl, RibbonDiagramB.rowMap_id] at e₁ e₂
    rw [labelVal_concat pt hθ S _ lab hSN hS₀ hS₁ hNS₁ hM₀ hM₁ hNS₀,
      labelVal_concat pt hθ N S' lab hNS' hN₀ hN₁ hS'₁ hNS₀ hNS₁ hS'₀,
      show labelVal pt hθ S lab hS₀ hS₁ = _ from e₁,
      show labelVal pt hθ S' lab hS'₀ hS'₁ = _ from e₂, Category.id_comp, Category.comp_id]
    exact labelVal_wordLanes hθ pt W hφ lab hlab
  -- the homotopy
  refine Eq.trans ?_ hvM
  set L := drawnLanes W ψ h
  have hb : ∀ k, L.pos k 0 = M.pos k 0 ∧ L.pos k 1 = M.pos k 1 := fun k => by
    simp only [L, drawnLanes_pos, h.strand_zero, h.strand_one, M, Lanes.concat_pos_zero,
      Lanes.concat_pos_one, S, S', Lanes.slide_pos_zero, Lanes.slide_pos_one, a, d,
      drawnPlace_natCast, and_self]
  obtain ⟨D, hD⟩ := (labelTracks pt M lab).exists_diagram
    ((labelTracks pt L lab).boundary 0) ((labelTracks pt L lab).boundary 1)
    (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, fun i => (hb i).1])
    (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, fun i => (hb i).2])
  have hval := presentedVal_eq_labelVal pt hθ M lab hM₀ hM₁ (L.isCentred_tracks_zero _ _)
    (L.isCentred_tracks_one _ _)
    (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, fun i => (hb i).1])
    (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, fun i => (hb i).2])
    (hasLabels_drawnLanes_zero h lab).map_ptObj (hasLabels_drawnLanes_one h lab).map_ptObj hD
  conv_lhs => rw [labelVal]
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv, Category.assoc, ← hval]
  obtain ⟨hψ, δ, hδ, hh⟩ := id h
  have hgs : ContDiff ℝ ∞ g := contDiff_smoothStep _ _
  have hmixs : ContDiff ℝ ∞ mix := (hgs.comp (contDiff_const.mul contDiff_id)).sub
    (hgs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hdeps : ContDiff ℝ ∞ dep := hφ.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine Lanes.presentedVal_eq_of_homotopy hθ _ _ L M (fun k z => mixedPlace n (z.1 * mix z.2)
    (strand W k ((1 - z.1) * ψ z.2 + z.1 * dep z.2))) (fun k => ?_) (fun k u hu t => ?_)
    (fun i j u hu t e => Braid.strand_injective W _ (mixedPlace_injective ?_ e))
    ⟨min δ (1 / 12), lt_min hδ (by norm_num), fun k u hu t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    (fun k t => by simp [L, drawnLanes_pos, mixedPlace]) (fun k t => by simp [hM])
    (L.isCentred_tracks_zero _ _) (L.isCentred_tracks_one _ _) rfl rfl
    (MovingPoints.figure_diagram _) hD
  · have hz := (Braid.contDiff_strand W k).comp (((contDiff_const (c := (1 : ℝ))).sub
      (contDiff_fst (F := ℝ))).mul (hψ.comp contDiff_snd) |>.add
        (contDiff_fst.mul (hdeps.comp contDiff_snd)))
    have hr : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 * mix z.2 :=
      contDiff_fst.mul (hmixs.comp contDiff_snd)
    unfold mixedPlace pagePlace drawnPlace
    fun_prop
  · exact mixedPlace_strand_mem W k ⟨mul_nonneg hu.1 (hmix t).1,
      mul_le_one₀ hu.2 (hmix t).1 (hmix t).2⟩ _
  · exact ⟨mul_nonneg hu.1 (hmix t).1, mul_le_one₀ hu.2 (hmix t).1 (hmix t).2⟩
  · have e : ∀ t ≤ min δ (1 / 12), ∀ u ∈ Icc (0 : ℝ) 1,
        mixedPlace n (u * mix t) (strand W k ((1 - u) * ψ t + u * dep t)) =
          drawnPlace n ((strandPerm W k).val : ℂ) := fun t ht u hu => by
      have h₁ := (hh t).1 (ht.trans (min_le_left _ _))
      have h₆ := ht.trans (min_le_right _ _)
      simp only [mix, dep, φ, g]
      rw [smoothStep_of_le hg13 (by linarith : 2 * t ≤ 1 / 3),
        smoothStep_of_le hg13 (by linarith : 4 * t - 3 ≤ 1 / 3),
        smoothStep_of_le hg13 (by linarith : 4 * t - 2 ≤ 1 / 3), Braid.strand_of_length_le W k]
      · simp [mixedPlace]
      · nlinarith [hu.1, hu.2]
    simp only
    rw [e t ht u hu, e 0 (le_min hδ.le (by norm_num)) 0 ⟨le_rfl, zero_le_one⟩]
  · have e : ∀ t, 1 - min δ (1 / 12) ≤ t → ∀ u ∈ Icc (0 : ℝ) 1,
        mixedPlace n (u * mix t) (strand W k ((1 - u) * ψ t + u * dep t)) =
          drawnPlace n (k.val : ℂ) := fun t ht u hu => by
      have h₁ := (hh t).2 (by linarith [min_le_left δ (1 / 12 : ℝ)])
      have h₆ := min_le_right δ (1 / 12 : ℝ)
      simp only [mix, dep, φ, g]
      rw [smoothStep_of_ge hg13 (by linarith : 2 / 3 ≤ 2 * t),
        smoothStep_of_ge hg13 (by linarith : 2 / 3 ≤ 4 * t - 3),
        smoothStep_of_ge hg13 (by linarith : 2 / 3 ≤ 4 * t - 2), Braid.strand_of_nonpos W k]
      · simp [mixedPlace]
      · nlinarith [hu.1, hu.2]
    simp only
    rw [e t ht u hu, e 1 (by linarith [lt_min hδ (show (0 : ℝ) < 1 / 12 by norm_num)]) 0
      ⟨le_rfl, zero_le_one⟩]

end ShortProofs.SurgeryHQFT

end
