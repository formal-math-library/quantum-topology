import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Box
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.LoopHomotopy
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.LoopWord
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Slam
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotChart

/-!
# The local model of surgery along a Y-graph

The slam-dunks, seen in the coordinates in which the lines are vertical and squeezed into the box,
make the lines a track. The deformation of the straightened finger's loop to the four circles and
of the circles to the track of the word joins it to a conjugate of the Borromean braid.

## Main results

* `Canon.YGraphModel.exists_boxModel`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.YGraphModel

open StrandSystem
open UnknotTube (V)

/-- An embedding of space keeps Seifert framings. -/
theorem isSeifertFramedTube_embedding {e : V → V}
    (he : Clasper.IsPositiveEmbeddingOn (standardOrientation 3) univ e) {K : Set V}
    {τ : Circle × ℂ → V} (h : IsSeifertFramedTube (standardOrientation 3) K τ) :
    IsSeifertFramedTube (standardOrientation 3) (e '' K) (e ∘ τ) := by
  obtain ⟨hτ, hl⟩ := h
  have hc : coreCircle (e ∘ τ) = e '' K := by
    rw [← hτ.range_core, coreCircle, ← range_comp]
    rfl
  refine ⟨hc ▸ hτ.comp_of_subset (subset_univ _) he.injOn (fun p _ => he.isLocalDiffeomorphAt p)
    fun p _ => he.preservesOrientationAt (mem_univ p), ?_⟩
  let g : C(↥Kᶜ, ↥(e '' K)ᶜ) :=
    ⟨fun x => ⟨e x, fun ⟨y, hy, hxy⟩ => x.2 (he.injOn (mem_univ _) (mem_univ _) hxy ▸ hy)⟩,
      (((contMDiffOn_univ.1 he.2.1).continuous).comp continuous_subtype_val).subtype_mk _⟩
  exact hl.comp g

/-- Space straightened and then embedded in space is embedded in space. -/
theorem isPositiveEmbeddingOn_chart {G : V → V}
    (hG : Clasper.IsPositiveEmbeddingOn (standardOrientation 3) univ G) :
    Clasper.IsPositiveEmbeddingOn (standardOrientation 3) univ (G ∘ straightenMap) := by
  have hGs : ContDiff ℝ ∞ G := (contMDiffOn_univ.1 hG.2.1).contDiff
  refine Clasper.isPositiveEmbeddingOn_of_det_pos isOpen_univ
    (hGs.comp contDiff_straightenMap).contDiffOn
    (fun p _ q _ h => straightenDiffeo.injective (hG.injOn (mem_univ _) (mem_univ _) h))
    fun p _ => ?_
  refine ⟨_, ((hGs.differentiable (by simp) _).hasFDerivAt.comp p
    (contDiff_straightenMap.differentiable (by simp) p).hasFDerivAt), ?_⟩
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine mul_pos ?_ (det_fderiv_straightenMap_pos p)
  have h := hG.preservesOrientationAt (mem_univ (straightenMap p))
  unfold PreservesOrientationAt at h
  rw [show differential (𝓡 3) (𝓡 3) G (straightenMap p) = fderiv ℝ G (straightenMap p) from
    mfderiv_eq_fderiv] at h
  exact (preservesOrientation_self_iff_det_pos _ _).1 h

/-- Outside a part of the unit of time the loop of the straightened finger rests. -/
theorem fingerLoop_of_rest {t : ℝ} (h : t ≤ 1 / 10 ∨ 9 / 10 ≤ t) : fingerLoop t = (2, 0) := by
  refine loopPoint_standardFinger_far ?_
  rcases h with h | h
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

theorem isApart_fingerLoop (t : ℝ) : IsApart (fingerLoop t) :=
  loopPoint_standardFinger_apart _

/-- The middle point moving clear of the outer ones keeps the three points apart. -/
theorem injective_middlePoint {γ : ℝ → ℝ × ℝ} {t : ℝ} (h : IsApart (γ t)) :
    Injective fun q => middlePoint γ q t := by
  obtain ⟨h₁, h₃⟩ := h
  intro p q e
  fin_cases p <;> fin_cases q <;> simp [middlePoint, base] at e ⊢
  all_goals first
    | exact h₁ e | exact h₁ e.symm
    | exact h₃ (by rw [e]; norm_num) | exact h₃ (by rw [← e]; norm_num)

theorem middlePoint_rest {γ : ℝ → ℝ × ℝ} {t : ℝ} (h : γ t = (2, 0)) (q : Fin 3) :
    middlePoint γ q t = base q := by
  unfold middlePoint
  split_ifs with hq
  · subst hq; norm_num [h, base]
  · rfl

theorem contDiff_middlePoint {γ : ℝ → ℝ → ℝ × ℝ}
    (h : ContDiff ℝ ∞ fun x : ℝ × ℝ => γ x.1 x.2) (q : Fin 3) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => middlePoint (γ x.1) q x.2 := by
  unfold middlePoint
  split_ifs
  · exact h
  · exact contDiff_const

/-- Increasing maps fixing the three positions keep the squeezed loop clear of the outer two. -/
theorem isApart_squeezed {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (ff : ∀ x ∈ Icc (1 : ℝ) 3, f x = x) (fg : g 0 = 0) (t : ℝ) :
    IsApart (f (fingerLoop t).1, g (fingerLoop t).2) := by
  obtain ⟨h₁, h₃⟩ := isApart_fingerLoop t
  have key : ∀ a ∈ Icc (1 : ℝ) 3, (f (fingerLoop t).1, g (fingerLoop t).2) = (a, 0) →
      fingerLoop t = (a, 0) := fun a ha h => by
    simp only [Prod.ext_iff] at h ⊢
    exact ⟨hf.injective (h.1.trans (ff a ha).symm), hg.injective (h.2.trans fg.symm)⟩
  exact ⟨fun h => h₁ (key 1 ⟨le_rfl, by norm_num⟩ h), fun h => h₃ (key 3 ⟨by norm_num, le_rfl⟩ h)⟩

/-- Two increasing maps of the lines which fix the three positions squeeze the straightened loop;
it is joined to the track of a word of a conjugate of the Borromean braid. -/
theorem exists_family_squeezed {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g) (ff : ∀ x ∈ Icc (1 : ℝ) 3, f x = x)
    (fg : g 0 = 0) :
    ∃ (J : BraidWord 3) (H : ℝ → Fin 3 → ℝ → ℝ × ℝ),
      (∃ k : BraidGroup 3, BraidGroup.ofWord J = k * BraidGroup.borromeanBraid 3 * k⁻¹ ∨
        BraidGroup.ofWord J = k * (BraidGroup.borromeanBraid 3)⁻¹ * k⁻¹) ∧
      (∀ q, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 q x.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ q t, t ≤ 0 ∨ 1 ≤ t → H u q t = base q) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun q => H u q t) ∧
      (∀ q t, H 0 q t = (BraidWord.track J).point q (t * J.length)) ∧
      ∀ q t, H 1 q t = middlePoint (fun s => (f (fingerLoop s).1, g (fingerLoop s).2)) q t := by
  obtain ⟨J, k, W, hJ, cW, W₀, W₁, iW, hW₀, hW₁⟩ := exists_word_circleLoop
  obtain ⟨L, hL, hL₀, hL₁⟩ := exists_family_circleLoop
  have f2 : f 2 = 2 := ff 2 ⟨by norm_num, by norm_num⟩
  have cfinger : ContDiff ℝ ∞ fingerLoop := by
    rw [show fingerLoop = fun t => L 0 t from funext fun t => (hL₀ t).symm]
    exact hL.1.comp (contDiff_const.prodMk contDiff_id)
  let S : ℝ × ℝ → ℝ × ℝ := fun v => (f v.1, g v.2)
  have hrev : IsLoopFamily fun u t => L (1 - u) t :=
    ⟨hL.1.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
      fun u hu t => hL.2 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ t⟩
  have hsq : IsLoopFamily fun u t => (1 - u) • fingerLoop t + u • S (fingerLoop t) := by
    have c := cfinger.comp (contDiff_snd (E := ℝ) (F := ℝ))
    refine ⟨((contDiff_const.sub contDiff_fst).smul c).add (contDiff_fst.smul
      ((cf.comp (contDiff_fst.comp c)).prodMk (cg.comp (contDiff_snd.comp c)))),
      fun u hu t => ⟨?_, fun ht => ?_⟩⟩
    · have hmix : ∀ {h : ℝ → ℝ}, StrictMono h → StrictMono fun x => (1 - u) * x + u * h x := by
        intro h hh a b hab
        have := hh hab
        rcases eq_or_lt_of_le hu.1 with e | e
        · subst e; simpa using hab
        · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hab.le)]
      convert isApart_squeezed (hmix hf) (hmix hg)
        (fun a ha => by rw [ff a ha]; ring) (by rw [fg]; ring) t using 1
      ext <;> simp [S]
    · simp [S, fingerLoop_of_rest (t := t) (ht.imp (by intro; linarith) (by intro; linarith)),
        f2, fg]
      ring
  obtain ⟨M, hM, hM₀, hM₁⟩ := hrev.exists_trans hsq fun t => by simp [hL₀]
  have e₁ : ∀ q t, W 1 q t = middlePoint (M 0) q t := fun q t => by
    rw [hW₁]
    simp [middlePoint, hM₀, hL₁]
  refine ⟨J, fun u q t => W (smoothTransition (2 * u)) q t +
    middlePoint (M (smoothTransition (2 * u - 1))) q t - middlePoint (M 0) q t,
    ⟨k, hJ⟩, fun q => ?_, fun u _ q t ht => ?_, fun u _ t => ?_, fun q t => ?_, fun q t => ?_⟩
  · exact (((cW q).comp ((smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).add
      ((contDiff_middlePoint hM.1 q).comp ((smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd))).sub
      ((contDiff_middlePoint hM.1 q).comp (contDiff_const.prodMk contDiff_snd))
  · have hm : ∀ v ∈ Icc (0 : ℝ) 1, middlePoint (M v) q t = base q := fun v hv =>
      middlePoint_rest ((hM.2 v hv t).2 ht) q
    beta_reduce
    rw [hm _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
      hm 0 (left_mem_Icc.2 zero_le_one), add_sub_cancel_right]
    rcases ht with ht | ht
    exacts [W₀ _ q t ht, W₁ _ q t ht]
  · beta_reduce
    rcases le_or_gt (2 * u) 1 with h | h
    · simp only [smoothTransition.zero_of_nonpos (show 2 * u - 1 ≤ 0 by linarith),
        add_sub_cancel_right]
      exact iW _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ t
    · simp only [smoothTransition.one_of_one_le h.le, e₁, add_sub_cancel_left]
      exact injective_middlePoint
        (hM.2 _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ t).1
  · simp [smoothTransition.zero_of_nonpos, hW₀]
  · simp [smoothTransition.one_of_one_le, show (1 : ℝ) ≤ 2 by norm_num,
      show (1 : ℝ) ≤ 2 - 1 by norm_num, e₁, middlePoint, hM₁, S]

/-- A line reaches the position over its point of the row at every height, and the slam-dunks
send that point to the point of the straightened finger's loop at the same height. -/
theorem exists_straighten_line (q : Fin 3) (s : ℝ) :
    ∃ b, straightenMap (line q b) = boxPoint (base q) s ∧
      straightenMap (![line 0, finalCurve, line 2] q b) =
        boxPoint (middlePoint fingerLoop q s) s := by
  obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  · refine ⟨5 * s - 7 / 3, ?_, ?_⟩ <;>
      simp [straighten_line_zero, middlePoint, boxPoint, base]
  · refine ⟨7 / 3 - 5 * s, ?_, ?_⟩
    · simp [straighten_line_one, boxPoint, base]; norm_num
    · simp [straighten_finalCurve, middlePoint, fingerLoop, boxPoint]
  · refine ⟨5 * s + 7 / 3, ?_, ?_⟩ <;>
      simp [straighten_line_two, middlePoint, boxPoint, base] <;> norm_num

/-- Seen in the squeezed coordinates, a gluing which sends the lines to the slid curves and is
the identity off a part of the box sends the vertical lines to the track of the squeezed loop. -/
theorem gluing_boxPoint {f g k : ℝ → ℝ} {G ψ ψ' : V → V} {K : Set V}
    (hk : StrictMono k) (ff : ∀ x ∈ Icc (1 : ℝ) 3, f x = x) (fg : g 0 = 0)
    (kk : ∀ t ∈ Icc (1 / 10 : ℝ) (9 / 10), k t = t)
    (hG : ∀ v s, G (boxPoint v s) = boxPoint (f v.1, g v.2) (k s))
    (hline : ∀ q b, ψ (line q b) = ![line 0, finalCurve, line 2] q b)
    (hψe : ∀ p, ψ' (G (straightenMap p)) = G (straightenMap (ψ p)))
    (hfix : ∀ p ∉ (G ∘ straightenMap) '' K, ψ' p = p) (q : Fin 3) (t : ℝ) :
    ψ' (boxPoint (base q) t) =
      boxPoint (middlePoint (fun s => (f (fingerLoop s).1, g (fingerLoop s).2)) q t) t := by
  have hbase : (f (base q).1, g (base q).2) = base q := by
    obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    all_goals norm_num [base, fg, ff]
  have mid : ∀ s, (f (middlePoint fingerLoop q s).1, g (middlePoint fingerLoop q s).2) =
      middlePoint (fun s => (f (fingerLoop s).1, g (fingerLoop s).2)) q s := fun s => by
    unfold middlePoint
    split_ifs
    · rfl
    · exact hbase
  have rest : ∀ s, s ≤ 1 / 10 ∨ 9 / 10 ≤ s →
      middlePoint (fun s => (f (fingerLoop s).1, g (fingerLoop s).2)) q s = base q := fun s hs =>
    middlePoint_rest (by simp [fingerLoop_of_rest hs, fg, ff 2 ⟨by norm_num, by norm_num⟩]) q
  have himg : ∀ s, k s = t → ψ' (boxPoint (base q) t) =
      boxPoint (middlePoint (fun s => (f (fingerLoop s).1, g (fingerLoop s).2)) q t) t := by
    intro s hks
    obtain ⟨b, hb, hb'⟩ := exists_straighten_line q s
    have h := hψe (line q b)
    rw [hline, hb, hb', hG, hG, hbase, mid, hks] at h
    rw [h]
    congr 1
    by_cases ht : t ∈ Icc (1 / 10 : ℝ) (9 / 10)
    · rw [hk.injective (hks.trans (kk t ht).symm)]
    · have hs : s ∉ Ioo (1 / 10 : ℝ) (9 / 10) := fun hs => ht <| by
        rw [← hks, kk s (Ioo_subset_Icc_self hs)]; exact Ioo_subset_Icc_self hs
      rw [rest s ((not_and_or.1 hs).imp le_of_not_gt le_of_not_gt),
        rest t ((not_and_or.1 ht).imp le_of_not_ge le_of_not_ge)]
  by_cases ht : t ∈ Icc (1 / 10 : ℝ) (9 / 10)
  · exact himg t (kk t ht)
  by_cases hm : boxPoint (base q) t ∈ (G ∘ straightenMap) '' K
  · obtain ⟨p, -, hp⟩ := hm
    refine himg (straightenMap p 2) ?_
    have e : boxPoint (straightenMap p 0, straightenMap p 1) (straightenMap p 2) =
        straightenMap p := by
      ext i; fin_cases i <;> simp [boxPoint]
    rw [comp_apply, ← e, hG] at hp
    simpa [boxPoint] using congrArg (fun v : V => v 2) hp
  · rw [hfix _ hm, rest t ((not_and_or.1 ht).imp le_of_not_ge le_of_not_ge)]

/-- Surgery on the six curves of a Y-graph in the box makes three vertical lines a track which is
deformed to the track of a conjugate of the Borromean braid or of its inverse. -/
theorem exists_boxModel : ∃ (e : V → V) (θ σ : Bool × Fin 3 → Circle × ℂ → V) (ψ : V → V)
    (K : Set V) (U : Track 3) (J : BraidWord 3), IsBoxModel e θ σ ψ K U J := by
  obtain ⟨θ, hθ, ⟨C, hC, hCd, hθC⟩, σ, ψ, K, hψ, hK, hfix, hθK, hline⟩ := exists_slamModel
  obtain ⟨f, cf, df, f_mem, f_eq⟩ := exists_lineSqueeze 2 (zero_le_one' ℝ) one_lt_two
  obtain ⟨g, cg, dg, g_mem, g_eq⟩ := exists_lineSqueeze 0 (le_refl (0 : ℝ)) one_pos
  obtain ⟨k, ck, dk, k_mem, k_eq⟩ :=
    exists_lineSqueeze (1 / 2) (show (0 : ℝ) ≤ 2 / 5 by norm_num)
      (show (2 / 5 : ℝ) < 1 / 2 by norm_num)
  have mono : ∀ {h : ℝ → ℝ}, (∀ t, ∃ d, 0 < d ∧ HasDerivAt h d t) → StrictMono h := fun hd =>
    strictMono_of_deriv_pos fun t => by
      obtain ⟨d, hd, h⟩ := hd t
      rwa [h.deriv]
  have ff : ∀ x ∈ Icc (1 : ℝ) 3, f x = x := fun x hx =>
    f_eq x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have fg : g 0 = 0 := g_eq 0 (by simp)
  have kk : ∀ t ∈ Icc (1 / 10 : ℝ) (9 / 10), k t = t := fun t ht =>
    k_eq t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  let G : V → V := fun p => !₂[f (p 0), g (1 * p 1), k (1 * p 2)]
  have he := isPositiveEmbeddingOn_chart (G := G)
    (SplitModel.isPositiveEmbeddingOn_triangular df dg dk cf cg ck contDiff_const contDiff_const
      (fun _ => one_pos) fun _ => one_pos)
  have hG : ∀ v s, G (boxPoint v s) = boxPoint (f v.1, g v.2) (k s) := fun v s => by
    simp [G, boxPoint]
  have hebox : ∀ p, (G ∘ straightenMap) p ∈ box := fun p => by
    obtain ⟨a, a'⟩ := f_mem (straightenMap p 0)
    obtain ⟨b, b'⟩ := g_mem (straightenMap p 1)
    obtain ⟨c, c'⟩ := k_mem (straightenMap p 2)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [G] <;> linarith
  obtain ⟨ψ', hψ', hψe, hfix'⟩ := he.exists_gluing hψ hK hθK hfix
  obtain ⟨J, H, hJ, cH, rH, iH, H₀, H₁⟩ :=
    exists_family_squeezed (mono df) (mono dg) cf cg ff fg
  let U : Track 3 :=
    { perm := 1
      len := 1
      point := middlePoint fun s => (f (fingerLoop s).1, g (fingerLoop s).2)
      len_nonneg := zero_le_one
      contDiff := fun q => by
        have h := (cH q).comp ((contDiff_const (c := (1 : ℝ))).prodMk (contDiff_id (E := ℝ)))
        convert h using 1
        funext t
        exact (H₁ q t).symm
      injective := fun t => injective_middlePoint (isApart_squeezed (mono df) (mono dg) ff fg t)
      before := fun q t ht => (H₁ q t).symm.trans (rH 1 (right_mem_Icc.2 zero_le_one) q t (.inl ht))
      after := fun q t ht =>
        (H₁ q t).symm.trans (rH 1 (right_mem_Icc.2 zero_le_one) q t (.inr ht)) }
  refine ⟨G ∘ straightenMap, θ, fun c => (G ∘ straightenMap) ∘ σ c, ψ',
    (G ∘ straightenMap) '' K, U, J,
    { isYGraph := ⟨(he.1.comp (Homeomorph.Set.univ V).symm.isOpenEmbedding).comp
          isOpen_yGraphDomain.isOpenEmbedding_subtypeVal, fun p _ =>
          he.isLocalDiffeomorphAt p, fun p _ => he.preservesOrientationAt (mem_univ p)⟩
      isStandardTubes := hθ
      exists_compact := ⟨C, hC, hCd, hθC⟩
      mem_box := fun p hp => ⟨hebox p, fun q t h => ?_⟩
      seifertFramed := fun c => isSeifertFramedTube_embedding he (hθ.1 c).1
      gluing := hψ'
      isCompact := hK.image (contMDiffOn_univ.1 he.2.1).continuous
      subset_box := image_subset_iff.2 fun p _ => hebox p
      range_subset := fun c => (range_comp _ (θ c)).trans_subset (image_mono (hθK c))
      fix := hfix'
      len_le := le_rfl
      perm_eq := rfl
      map_line := gluing_boxPoint (mono dk) ff fg kk hG hline hψe hfix'
      exists_family := ⟨H, cH, rH, iH, H₀, H₁⟩
      exists_conj := hJ }⟩
  obtain ⟨b, hb, -⟩ := exists_straighten_line q (straightenMap p 2)
  have h0 := congrArg (fun v : V => v 0) h
  have h1 := congrArg (fun v : V => v 1) h
  simp [G, boxPoint, base] at h0 h1
  have hq : ((q : ℕ) : ℝ) + 1 ∈ Icc (1 : ℝ) 3 := by
    obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    all_goals norm_num
  have : straightenMap p = boxPoint (base q) (straightenMap p 2) := by
    ext i
    fin_cases i <;> simp [boxPoint, base]
    · exact (mono df).injective (h0.trans (ff _ hq).symm)
    · exact (mono dg).injective (h1.trans fg.symm)
  exact notMem_yGraphDomain_iff.2 ⟨q, b, straightenDiffeo.injective (hb.trans this.symm)⟩ hp

end Canon.YGraphModel
