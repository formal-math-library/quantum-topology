import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.MovedLevels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Index
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Product
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Window

/-!
# The first piece has levels

For a knot of generic height there is a window in which, for small widths, the first piece of an
adapted tube has moved levels: the critical values of the height on the moved sheet, levels next
to each on both sides and one level more cut the run into monotone slabs, and on each of them the
index is at most twice the points of the knot less four.

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_hasMovedLevels`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {S : SpanningMap K}
  {Ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {W : Window K}

/-- The moved sheet is off the knot and next to it the moved sheet map is the moved angle. -/
private theorem IsSurfaceExterior.moved_sheet (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) (hfix : ∀ x ∈ K.1.sphereImage, Ψ x = x)
    {x : SphereThree} (hx : x ∈ (E.comap Ψ.symm).sheet (φ ∘ Ψ.symm)) :
    x ∉ K.1.sphereImage ∧ (φ ∘ Ψ.symm : SphereThree → ℂ) =ᶠ[𝓝 x] S.angle ∘ Ψ.symm := by
  refine ⟨fun hK => ?_,
    (hX.eventuallyEq_angle hS hA hx.1).comp_tendsto Ψ.symm.continuous.continuousAt⟩
  have he : Ψ.symm x = x := Ψ.injective ((Ψ.apply_symm_apply x).trans (hfix x hK).symm)
  obtain ⟨z, hz⟩ := S.coreCircle_tube.symm ▸ hK
  have h : x ∈ E.side := he ▸ hx.1
  rw [← hz, hX.mem_side_spanningTube_iff hS] at h
  norm_num at h

/-- For small width the levels of slabs of both signs are regular for the cuts. -/
private theorem isRegularLevel_of_slabs {Q : Piece SphereThree} {c : ℝ}
    (hc : c ∈ Ioo (-1 : ℝ) 1) (h₁ : IsMonotoneSlab levelHeight Q.height 1 c c)
    (h₂ : IsMonotoneSlab levelHeight Q.height (-1) c c) : Q.IsRegularLevel levelHeight c := by
  refine ⟨fun x hx => PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero fun e => ?_,
    fun x hx hxc => ?_⟩
  · change x.1 3 = c at hx
    rw [hx] at e
    nlinarith [hc.1, hc.2]
  · exact surjective_pair_of_signs ((Q.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
      ((PropertyR.SurgerySphere.contMDiff_sphereHeight x).mdifferentiableAt (by simp))
      (h₁ x hx ⟨hxc.ge, hxc.le⟩) (h₂ x hx ⟨hxc.ge, hxc.le⟩)

/-- The index of a middle level of the window in the moved first piece. -/
private theorem IsSurfaceExterior.eventually_startIndex (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (htube : ∀ p, W.tube p = Ψ (S.tube p)) {c : ℝ} (hc : c ∈ Icc W.bottom W.top) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree, P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = P₀.sutures → (P₀.comap Ψ.symm).IsRegularLevel levelHeight c →
        (P₀.comap Ψ.symm).levelIndex levelHeight c ≤
          2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard : ℤ) - 4 := by
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ levelHeight :=
    PropertyR.SurgerySphere.contMDiff_sphereHeight
  have hc' := W.straight.subset hc
  -- the level is a sphere
  have hsphere : Nonempty (((levelHeight ∘ Ψ) ⁻¹' {c} : Set SphereThree) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have hi : IsEmbedding fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        GordonLuecke.roundCollar (GordonLuecke.logRadius c) (y, 0) :=
      (GordonLuecke.isOpenEmbedding_roundCollar _).isEmbedding.comp (isEmbedding_prodMkLeft 0)
    refine ⟨(Ψ.toHomeomorph.subtype fun x => ?_).trans hi.toHomeomorph.symm⟩
    exact GordonLuecke.eq_level_iff_mem_range hc' (Ψ x)
  set g : Circle → ℝ := fun θ => levelHeight (W.tube (θ, 0))
  have hncard : {θ | g θ = c}.ncard = (K.1.sphereImage ∩ levelHeight ⁻¹' {c}).ncard := by
    rw [← ncard_image_of_injective _ (f := fun θ : Circle => W.tube (θ, 0))
      fun a b h => congrArg Prod.fst (W.seifert.1.isOpenEmbedding.injective h)]
    refine congrArg ncard (Set.ext fun x => ?_)
    rw [← W.seifert.1.range_core]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨⟨θ, rfl⟩, hθ⟩
    · rintro ⟨⟨θ, rfl⟩, hθ⟩
      exact ⟨θ, hθ, rfl⟩
  filter_upwards [hX.eventually_levelIndex_firstPiece_le (hz.comp Ψ.contMDiff) hsphere
    (g := g) (W.straight.meets c hc) (R := 7 / 5) (by norm_num)
    (fun θ v hv h => by
      obtain ⟨w, hw⟩ := exists_squeeze_two (v := v) (by linarith)
      have hw1 : ‖w‖ ≤ 1 := by
        have h4 := norm_squeeze_two_sq w
        rw [hw, eq_div_iff (by positivity)] at h4
        have hv2 : ‖v‖ ^ 2 ≤ 49 / 25 := by nlinarith [norm_nonneg v]
        nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_right hv2
          (show 0 ≤ 1 + ‖w‖ ^ 2 by positivity)]
      have he : (levelHeight ∘ Ψ) (toSphereThree (τ (θ, v))) = levelHeight (W.tube (θ, w)) := by
        rw [htube, hS, hw, comp_apply]
      rw [he] at h ⊢
      exact W.straight.straight θ w hw1
        (h.imp (fun e => mem_of_eq_of_mem e hc) fun e => mem_of_eq_of_mem e hc))
    (fun t ht h0 => W.straight.crossing (Circle.exp t) (mem_of_eq_of_mem ht hc) <| by
      rw [show (fun s => (W.tube (Circle.exp t * Circle.exp s, 0)).1 3) =
        fun s => g (Circle.exp (t + s)) from funext fun s => by rw [Circle.exp_add],
        deriv_comp_const_add (f := fun s => g (Circle.exp s)) t 0, add_zero, h0])]
    with ε hε P₀ hh hiff hfill hregc
  have hregc' : P₀.IsRegularLevel (levelHeight ∘ Ψ) c := by
    have h := hregc.comap hz Ψ
    rwa [Piece.comap_symm_comap] at h
  have hidx := Piece.levelIndex_comap (P₀.comap Ψ.symm) Ψ levelHeight c
  rw [Piece.comap_symm_comap] at hidx
  rw [← hidx, ← hncard]
  exact hε P₀ hh hiff hfill hregc'

/-- For a knot of generic height some window holds, up to a motion fixing the knot, levels of the
first piece of each small width. -/
theorem IsSurfaceExterior.exists_hasMovedLevels (hX : IsSurfaceExterior F τ E φ)
    (hK : HasGenericHeight K) :
    ∃ W : Window K, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree,
      E.IsAdmissibleWidth φ ε → P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = P₀.sutures → HasMovedLevels W P₀ := by
  classical
  obtain ⟨S, hS, hA⟩ := hX.exists_spanningMap
  obtain ⟨Ψ, W, C, δ, hδ, -, hfix, htube, htips, hC, hrad, hmorse⟩ :=
    hX.exists_startWindow hS hA hK
  refine ⟨W, ?_⟩
  have hW : IsStartWindow S Ψ W := ⟨htube, fun w hw he => htips w (by nlinarith [norm_nonneg w])
    (by nlinarith [norm_nonneg w]) (by
      have h0 : w - (‖w‖ : ℂ) = 0 := sub_eq_zero.2 he
      rw [h0, norm_zero]
      exact mul_pos hδ (by nlinarith [norm_nonneg w])), hrad⟩
  obtain ⟨hmor, hregC⟩ := hmorse (E.comap Ψ.symm) (φ ∘ Ψ.symm)
    fun x hx => hX.moved_sheet hS hA hfix hx
  set cut : ℝ → SphereThree → ℝ := fun ε => (E.comap Ψ.symm).cutHeight (φ ∘ Ψ.symm) ε
  have hrun : ∀ {c}, c ∈ Icc W.bottom W.top → c ∈ Icc W.low W.high := fun {c} hc =>
    ⟨W.low_lt_bottom.le.trans hc.1, hc.2.trans W.top_lt_high.le⟩
  -- slabs where the sheet is regular
  have hplain : ∀ {σ a b : ℝ}, W.Allows σ a b → (∀ c ∈ C, c ∉ Icc a b) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMonotoneSlab levelHeight (cut ε) σ a b := fun h hno =>
    hX.eventually_startSlab hS hA hW h fun x hx hxI =>
      hregC x hx ⟨h.2.1 hxI, fun hxC => hno _ hxC hxI⟩
  have hcrit : ∀ c ∈ C, ∀ᶠ η in 𝓝[>] (0 : ℝ), W.bottom < c - η ∧ c + η < W.top ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMonotoneSlab levelHeight (cut ε) (-1) (c - η) c ∧
        IsMonotoneSlab levelHeight (cut ε) 1 c (c + η) := fun c hc => by
    have hI := hC hc
    obtain ⟨η₀, hη₀, hev⟩ := hX.eventually_startSlab_critical hS hA hW (Ioo_subset_Icc_self hI)
      (hmor c (hrun (Ioo_subset_Icc_self hI)))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hη₀ (lt_min (sub_pos.2 hI.1) (sub_pos.2 hI.2)))]
      with η hη
    simp only [mem_Ioo, lt_min_iff] at hη
    refine ⟨by linarith, by linarith, hev.mono fun ε hε =>
      ⟨hε.1.mono (Icc_subset_Icc (by linarith) le_rfl),
        hε.2.mono (Icc_subset_Icc le_rfl (by linarith))⟩⟩
  obtain ⟨η, hη, hη0⟩ := (((Filter.eventually_all_finset C).2 hcrit).and
    (self_mem_nhdsWithin (α := ℝ) (s := Ioi (0 : ℝ)))).exists
  replace hη0 : (0 : ℝ) < η := hη0
  -- both signs at each middle level
  have hboth : ∀ c ∈ Icc W.bottom W.top, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsMonotoneSlab levelHeight (cut ε) 1 c c ∧
        IsMonotoneSlab levelHeight (cut ε) (-1) c c := fun c hc => by
    by_cases hcC : c ∈ C
    · exact (hη c hcC).2.2.mono fun ε hε =>
        ⟨hε.2.mono (Icc_subset_Icc le_rfl (by linarith)),
          hε.1.mono (Icc_subset_Icc (by linarith) le_rfl)⟩
    · have hallow : ∀ σ : ℝ, σ ^ 2 = 1 → W.Allows σ c c := fun σ hσ =>
        ⟨hσ, fun y hy => hrun ⟨hc.1.trans hy.1, hy.2.trans hc.2⟩, .inl hc.2, .inl hc.1⟩
      have hno : ∀ d ∈ C, d ∉ Icc c c := fun d hd hdI =>
        hcC (le_antisymm hdI.2 hdI.1 ▸ hd)
      exact (hplain (hallow 1 (one_pow 2)) hno).and (hplain (hallow (-1) neg_one_sq) hno)
  -- the levels
  set mid := (W.bottom + W.top) / 2
  set L : Finset ℝ := insert mid (C ∪ C.image (· - η) ∪ C.image (· + η))
  have hLI : ∀ c ∈ L, c ∈ Ioo W.bottom W.top := fun c hc => by
    simp only [L, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with rfl | (hc | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
    · constructor <;> · simp only [mid]; linarith [W.straight.lt]
    · exact hC hc
    · exact ⟨(hη d hd).1, by linarith [(hC hd).2]⟩
    · exact ⟨by linarith [(hC hd).1], (hη d hd).2.1⟩
  have hLC : ∀ c ∈ C, c ∈ L ∧ c - η ∈ L ∧ c + η ∈ L := fun c hc => by
    simp only [L, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨.inr (.inl (.inl hc)), .inr (.inl (.inr ⟨c, hc, rfl⟩)), .inr (.inr ⟨c, hc, rfl⟩)⟩
  have hlh : W.low < W.high := by linarith [W.low_lt_bottom, W.straight.lt, W.top_lt_high]
  -- a gap lies in one slab
  have hgap : ∀ a b, a < b → (a = W.low ∨ a ∈ L) → (b = W.high ∨ b ∈ L) →
      (∀ c ∈ L, c ∉ Ioo a b) → ∃ σ : ℝ, σ ^ 2 = 1 ∧
        (a = W.low → σ = 1) ∧ (b = W.high → σ = -1) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMonotoneSlab levelHeight (cut ε) σ a b := by
    intro a b hab ha hb hempty
    by_cases haC : a ∈ C
    · have hbη : b ≤ a + η := by
        by_contra h
        exact hempty _ (hLC a haC).2.2 ⟨by linarith, not_le.1 h⟩
      refine ⟨1, one_pow 2, fun _ => rfl, fun hb' => ?_,
        (hη a haC).2.2.mono fun ε hε => hε.2.mono (Icc_subset_Icc le_rfl hbη)⟩
      linarith [(hη a haC).2.1, W.top_lt_high]
    by_cases hbC : b ∈ C
    · have haη : b - η ≤ a := by
        by_contra h
        exact hempty _ (hLC b hbC).2.1 ⟨not_le.1 h, by linarith⟩
      refine ⟨-1, neg_one_sq, fun ha' => ?_, fun _ => rfl,
        (hη b hbC).2.2.mono fun ε hε => hε.1.mono (Icc_subset_Icc haη le_rfl)⟩
      linarith [(hη b hbC).1, W.low_lt_bottom]
    have hno : ∀ c ∈ C, c ∉ Icc a b := fun c hc hcI => by
      rcases eq_or_lt_of_le hcI.1 with rfl | hca
      · exact haC hc
      rcases eq_or_lt_of_le hcI.2 with rfl | hcb
      · exact hbC hc
      · exact hempty c (hLC c hc).1 ⟨hca, hcb⟩
    have hmid : mid ∈ L := Finset.mem_insert_self _ _
    have hm := hLI mid hmid
    rcases ha with rfl | ha
    · have hbm : b ≤ mid := by
        by_contra h
        exact hempty _ hmid ⟨W.low_lt_bottom.trans hm.1, not_le.1 h⟩
      refine ⟨1, one_pow 2, fun _ => rfl, fun hb' => ?_,
        hplain ⟨one_pow 2, Icc_subset_Icc le_rfl ?_, .inl ?_, .inr rfl⟩ hno⟩
      all_goals linarith [hm.2, W.top_lt_high]
    · refine ⟨-1, neg_one_sq, fun ha' => ?_, fun _ => rfl,
        hplain ⟨neg_one_sq, Icc_subset_Icc ?_ ?_, .inr rfl, .inl (hLI a ha).1.le⟩ hno⟩
      · linarith [(hLI a ha).1, W.low_lt_bottom]
      · linarith [(hLI a ha).1, W.low_lt_bottom]
      · rcases hb with rfl | hb
        · exact le_rfl
        · linarith [(hLI b hb).2, W.top_lt_high]
  -- the sorted levels
  obtain ⟨m, hm⟩ : ∃ m, L.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.Nonempty.card_ne_zero ⟨mid, Finset.mem_insert_self _ _⟩)
  set f := L.orderEmbOfFin hm
  let t : ℕ → ℝ := fun i => if hi : i < m + 1 then f ⟨i, hi⟩ else 0
  have htf : ∀ i (hi : i < m + 1), t i = f ⟨i, hi⟩ := fun i hi => dif_pos hi
  have htL : ∀ i ≤ m, t i ∈ L := fun i hi => by
    rw [htf i (by omega)]; exact L.orderEmbOfFin_mem hm _
  have hsurj : ∀ c ∈ L, ∃ i ≤ m, t i = c := fun c hc => by
    have : c ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hc
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, by omega, htf i hi⟩
  have hmono : ∀ i j, i ≤ j → j ≤ m → t i ≤ t j := fun i j hij hj => by
    rw [htf i (by omega), htf j (by omega)]
    exact f.monotone hij
  have hlt : ∀ i < m, t i < t (i + 1) := fun i hi => by
    rw [htf i (by omega), htf (i + 1) (by omega)]
    exact f.strictMono (Nat.lt_succ_self i)
  have hfree : ∀ i < m, ∀ c ∈ L, c ∉ Ioo (t i) (t (i + 1)) := fun i hi c hc hc' => by
    obtain ⟨j, hj, rfl⟩ := hsurj c hc
    rcases le_or_gt j i with hji | hji
    · exact (hmono j i hji (by omega)).not_gt hc'.1
    · exact (hmono (i + 1) j hji hj).not_gt hc'.2
  obtain ⟨σ₀, -, hσ₀, -, hlow⟩ := hgap W.low (t 0)
    (W.low_lt_bottom.trans (hLI _ (htL 0 (Nat.zero_le m))).1) (.inl rfl)
    (.inr (htL 0 (Nat.zero_le m))) fun c hc hc' => by
      obtain ⟨j, hj, rfl⟩ := hsurj c hc
      exact (hmono 0 j (Nat.zero_le j) hj).not_gt hc'.2
  obtain ⟨σ₁, -, -, hσ₁, hhigh⟩ := hgap (t m) W.high
    ((hLI _ (htL m le_rfl)).2.trans W.top_lt_high) (.inr (htL m le_rfl)) (.inl rfl)
    fun c hc hc' => by
      obtain ⟨j, hj, rfl⟩ := hsurj c hc
      exact (hmono j m hj le_rfl).not_gt hc'.1
  rw [hσ₀ rfl] at hlow
  rw [hσ₁ rfl] at hhigh
  choose! σ hσ _ _ hmiddle using fun i (hi : i < m) => hgap (t i) (t (i + 1)) (hlt i hi)
    (.inr (htL i hi.le)) (.inr (htL (i + 1) hi)) (hfree i hi)
  -- small widths
  filter_upwards [hX.eventually_startPiece hS hA htube hδ htips, hlow, hhigh,
    (Filter.eventually_all_finset L).2 fun c hc => hboth c (Ioo_subset_Icc_self (hLI c hc)),
    (Filter.eventually_all_finset L).2 fun c hc =>
      hX.eventually_startIndex hS htube (Ioo_subset_Icc_self (hLI c hc)),
    (Filter.eventually_all_finset (Finset.range m)).2
      fun i hi => hmiddle i (Finset.mem_range.1 hi)]
    with ε hpiece hlow' hhigh' hboth' hindex hmiddle' P₀ hadm hh hiff hfill
  obtain ⟨Q, hsame, hQ, hwin, htr⟩ := hpiece P₀ hadm hh hiff hfill
  replace hQ : Q.height = cut ε := hQ
  have hreg : ∀ c ∈ L, Q.IsRegularLevel levelHeight c := fun c hc => by
    obtain ⟨h₁, h₂⟩ := hboth' c hc
    rw [← hQ] at h₁ h₂
    exact isRegularLevel_of_slabs (W.straight.subset (Ioo_subset_Icc_self (hLI c hc))) h₁ h₂
  refine ⟨Ψ.symm, Q, fun x hx => Ψ.injective ((Ψ.apply_symm_apply x).trans (hfix x hx).symm), hsame,
    hwin, m, t, ?_⟩
  exact {
    bottom_lt := (hLI _ (htL 0 (Nat.zero_le m))).1
    lt_top := (hLI _ (htL m le_rfl)).2
    lt_succ := hlt
    regular := fun i hi => hreg _ (htL i hi)
    sutures_transverse := fun i hi x hx hx' hxt =>
      htr x hx hx' (hxt ▸ Ioo_subset_Icc_self (hLI _ (htL i hi)))
    index_le := fun i hi => by
      rw [hsame.levelIndex_eq]
      exact hindex _ (htL i hi) P₀ hh hiff hfill
        (hsame.symm.isRegularLevel PropertyR.SurgerySphere.contMDiff_sphereHeight
          (hreg _ (htL i hi)))
    slab := fun i hi => ⟨σ i, hσ i hi, hQ ▸ hmiddle' i (Finset.mem_range.2 hi)⟩
    slab_low := hQ ▸ hlow'
    slab_high := hQ ▸ hhigh' }

end Canon.Sutured

end
