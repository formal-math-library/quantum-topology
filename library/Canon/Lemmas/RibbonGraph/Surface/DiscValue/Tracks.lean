/-
An isotopy of embeddings conjugates the images of diagrams over its source, and small squares
about given points are moved into a row below a box, for the soundness of the value of the disc.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PieceIsotopy

/-!
# Strands of an isotopy, and the standard placement

In the category of ribbon diagrams, before any skein relation, the image of a diagram under the
first embedding of an isotopy is conjugate to its image under the last by strands that do not
depend on the diagram. The isotopy used is the one that carries small squares about points of
the open square into a row below a box, and the box about one more point into the upper half.

## Main statements

* `RibbonGraphB.SurfaceRibbonCat.exists_conj_mapLevel`: conjugation by the traced strands.
* `RibbonGraphB.exists_standardPlacement`: the isotopy of a box and small squares.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [T2Space N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [CommRing k]
  {U : Opens M} {V : Opens N} {f : ℝ → M → N}

/-- **Conjugation by the traced strands.** Between two objects one pair of morphisms conjugates
the image of every diagram under the last embedding of an isotopy to its image under the
first. -/
theorem SurfaceRibbonCat.exists_conj_mapLevel (hf : IsEmbeddingIsotopy f U V)
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ∃ (p : SurfaceRibbonCat.of k (hf.image (left_mem_Icc.2 zero_le_one) A) ⟶
        SurfaceRibbonCat.of k (hf.image (right_mem_Icc.2 zero_le_one) A))
      (q : SurfaceRibbonCat.of k (hf.image (right_mem_Icc.2 zero_le_one) B) ⟶
        SurfaceRibbonCat.of k (hf.image (left_mem_Icc.2 zero_le_one) B)),
      ∀ S : SurfaceDiagram U A B,
        (S.mapLevel hf (isLevelChange_const (left_mem_Icc.2 zero_le_one))).toHom k =
          p ≫ (S.mapLevel hf (isLevelChange_const (right_mem_Icc.2 zero_le_one))).toHom k ≫ q :=
  ⟨(trackIso k hf A).hom, (trackIso k hf B).inv, fun S => by
    rw [← Category.assoc, ← toHom_mapLevel_comp_track k hf S, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]⟩

/-- **The standard placement.** An isotopy of a row of squares into the open square starts with
small squares about the given framed points and a small box of aspect `2 : 1` about one more
point, and ends with the points in a row below the box, framed to the right, and the box grown
to the upper half of the square. -/
theorem exists_standardPlacement {m : ℕ} (p w : Fin m → ℝ × ℝ) {c : ℝ × ℝ}
    (hp : Function.Injective p) (hpm : ∀ i, p i ∈ openSquare) (hc : c ∈ openSquare)
    (hcp : ∀ i, p i ≠ c) (hw : ∀ i, w i ≠ 0) :
    ∃ s₀ > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) s₀,
      ∃ (W : Opens (ℝ × ℝ)) (f : ℝ → ℝ × ℝ → ℝ × ℝ) (b u : Fin m → ℝ × ℝ) (o : ℝ × ℝ),
        IsEmbeddingIsotopy f W openSquareOpens ∧ (∀ i, b i ∈ W ∧ u i ≠ 0) ∧
        (∀ i, f 0 (b i) = p i ∧ fderiv ℝ (f 0) (b i) (u i) = w i ∧
          f 1 (b i) = (1 / 2, ((i : ℕ) + 1 : ℝ) / (2 * ((m : ℝ) + 1))) ∧
          fderiv ℝ (f 1) (b i) (u i) = (1, 0)) ∧
        ∀ x ∈ openSquare, o + x ∈ W ∧
          f 0 (o + x) = (c.1 + 2 * s * (x.1 - 1 / 2), c.2 + s * (x.2 - 1 / 2)) ∧
          f 1 (o + x) = (x.1, (1 + x.2) / 2) := by
  classical
  set st := Real.smoothTransition with hst
  have hconv : Convex ℝ (openSquareOpens : Set (ℝ × ℝ)) :=
    (convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1)
  set r : Fin m → ℝ × ℝ := fun i => (1 / 2, ((i : ℕ) + 1 : ℝ) / (2 * ((m : ℝ) + 1))) with hr
  have hr2 : ∀ i, 0 < (r i).2 ∧ (r i).2 < 1 / 2 := fun i => by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.2
    refine ⟨by positivity, ?_⟩
    show ((i : ℕ) + 1 : ℝ) / (2 * ((m : ℝ) + 1)) < 1 / 2
    rw [div_lt_iff₀ (by positivity)]
    linarith
  -- the paths of all the centres
  have hPinj : Injective (Fin.cons c p : Fin (m + 1) → ℝ × ℝ) :=
    Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hcp i hi, hp⟩
  have hRinj : Injective (Fin.cons (1 / 2, 3 / 4) r : Fin (m + 1) → ℝ × ℝ) := by
    refine Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => ?_, fun i j h => ?_⟩
    · have := congrArg Prod.snd hi
      simp only at this
      linarith [(hr2 i).2]
    · have h2 := congrArg Prod.snd h
      simp only [hr] at h2
      rw [div_left_inj' (by positivity), add_left_inj] at h2
      exact Fin.ext (by exact_mod_cast h2)
  obtain ⟨γ, hγ, hγU, hγinj, hγ0, hγ1⟩ := exists_injective_paths hconv hPinj hRinj
    (Fin.cases (show c ∈ openSquareOpens from hc) fun i => by
      rw [Fin.cons_succ]
      exact hpm i)
    (Fin.cases (by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num) fun i => by
      rw [Fin.cons_succ]
      refine ⟨⟨?_, ?_⟩, (hr2 i).1, (hr2 i).2.trans (by norm_num)⟩ <;>
        show (_ : ℝ) < _ <;> norm_num [hr])
  choose v hvs hv0 hva hvb using fun i => exists_path_ne_zero (hw i) (b := ((1 : ℝ), (0 : ℝ)))
    (by simp)
  set ctr : ℝ × ℝ := (1 / 2, 1 / 2) with hctr
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hQdef
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hsub : openSquare ⊆ Q := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  -- the box
  set box : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun σ t x =>
    planeFrame (γ 0 t, (σ, 0)) (2 * (x.1 - 1 / 2) + 1 / 2, x.2) with hbox
  have hboxc : Continuous fun y : ℝ × ℝ × (ℝ × ℝ) => box y.1 y.2.1 y.2.2 := by
    have := (hγ 0).continuous
    exact contDiff_uncurry_planeFrame.continuous.comp
      (f := fun y : ℝ × ℝ × (ℝ × ℝ) =>
        ((γ 0 y.2.1, (y.1, (0 : ℝ))), (2 * (y.2.2.1 - 1 / 2) + 1 / 2, y.2.2.2))) (by fun_prop)
  have hbox0 : ∀ t x, box 0 t x = γ 0 t := fun t x => planeFrame_zero _ _
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Q,
      box s z.1 z.2 ∈ openSquareOpens ∧ ∀ i, box s z.1 z.2 ≠ γ (Fin.succ i) z.1 := by
    refine (isCompact_Icc.prod hQ).eventually_forall_of_forall_eventually fun z _ => ?_
    refine Filter.Eventually.and (hboxc.continuousAt.eventually
      (openSquareOpens.isOpen.mem_nhds (show box 0 z.1 z.2 ∈ openSquareOpens by
        rw [hbox0]
        exact hγU _ _))) (Filter.eventually_all.2 fun i => ?_)
    refine (hboxc.prodMk ((hγ (Fin.succ i)).continuous.comp
      (continuous_fst.comp continuous_snd))).continuousAt.eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds ?_)
    simp only [mem_compl_iff, mem_diagonal_iff, Function.comp_apply, hbox0]
    exact fun h => Fin.succ_ne_zero i (hγinj z.1 h).symm
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  refine ⟨min (e / 2) (1 / 2), lt_min (by linarith) (by norm_num), fun s hs => ?_⟩
  have hs0 := hs.1
  have hse : dist s 0 < e := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    linarith [hs.2.trans (min_le_left _ _)]
  have hs2 : s ≤ 1 / 2 := hs.2.trans (min_le_right _ _)
  have hgood := hball hse
  set σ : ℝ → ℝ := fun t => s + st (3 * t - 2) * (1 / 2 - s) with hσ
  have hσpos : ∀ t, 0 < σ t := fun t =>
    add_pos_of_pos_of_nonneg hs0 (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))
  have hσle : ∀ t, σ t ≤ 1 / 2 := fun t => by
    have := mul_le_of_le_one_left (show (0 : ℝ) ≤ 1 / 2 - s by linarith)
      (Real.smoothTransition.le_one (3 * t - 2))
    simp only [hσ]
    linarith
  have hσs : ∀ t, t ≤ 2 / 3 → σ t = s := fun t ht => by
    simp only [hσ, hst, Real.smoothTransition.zero_of_nonpos (x := 3 * t - 2) (by linarith),
      zero_mul, add_zero]
  have hσc : ContDiff ℝ ∞ σ := contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)
  -- the box at the times after `2 / 3` lies in the upper half
  have hlate : ∀ t, 2 / 3 ≤ t → ∀ x ∈ openSquare,
      box (σ t) t x ∈ openSquareOpens ∧ 1 / 2 < (box (σ t) t x).2 := by
    rintro t ht x ⟨⟨h1, h2⟩, h3, h4⟩
    have hb : box (σ t) t x =
        (1 / 2 + 2 * σ t * (x.1 - 1 / 2), 3 / 4 + σ t * (x.2 - 1 / 2)) := by
      simp only [hbox, planeFrame, hγ1 t ht 0, Fin.cons_zero]
      refine Prod.ext ?_ ?_ <;> ring
    have := hσpos t
    have := hσle t
    rw [hb]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> nlinarith
  -- a scale of the squares about the points
  set sq : Fin m → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun i κ t x =>
    planeFrame (γ (Fin.succ i) t, κ • v i t) x with hsq
  have hsqc : ∀ i, Continuous fun y : ℝ × ℝ × (ℝ × ℝ) => sq i y.1 y.2.1 y.2.2 := fun i => by
    have := (hγ (Fin.succ i)).continuous
    have := (hvs i).continuous
    exact contDiff_uncurry_planeFrame.continuous.comp
      (f := fun y : ℝ × ℝ × (ℝ × ℝ) => ((γ (Fin.succ i) y.2.1, y.1 • v i y.2.1), y.2.2))
      (by fun_prop)
  have hsq0 : ∀ i t x, sq i 0 t x = γ (Fin.succ i) t := fun i t x => by
    simp only [hsq, zero_smul, planeFrame_zero]
  have hscale : ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Q ×ˢ Q), ∀ i,
      sq i κ z.1 z.2.1 ∈ openSquareOpens ∧
      (∀ j, i ≠ j → sq i κ z.1 z.2.1 ≠ sq j κ z.1 z.2.2) ∧
      (z.1 ≤ 2 / 3 → sq i κ z.1 z.2.1 ≠ box s z.1 z.2.2) ∧
      (2 / 3 ≤ z.1 → (sq i κ z.1 z.2.1).2 < 1 / 2) := by
    refine (isCompact_Icc.prod (hQ.prod hQ)).eventually_forall_of_forall_eventually fun z hz => ?_
    have hA : ∀ i, Continuous fun y : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) => sq i y.1 y.2.1 y.2.2.1 :=
      fun i => (hsqc i).comp (f := fun y : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        (y.1, y.2.1, y.2.2.1)) (by fun_prop)
    have hB : ∀ i, Continuous fun y : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) => sq i y.1 y.2.1 y.2.2.2 :=
      fun i => (hsqc i).comp (f := fun y : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        (y.1, y.2.1, y.2.2.2)) (by fun_prop)
    have hC : Continuous fun y : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) => box s y.2.1 y.2.2.2 :=
      hboxc.comp (f := fun y : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (s, y.2.1, y.2.2.2)) (by fun_prop)
    refine Filter.eventually_all.2 fun i => ((hA i).continuousAt.eventually
      (openSquareOpens.isOpen.mem_nhds (show sq i 0 z.1 z.2.1 ∈ openSquareOpens by
        rw [hsq0]
        exact hγU _ _))).and
      ((Filter.eventually_all.2 fun j => ?_).and (Filter.Eventually.and ?_ ?_))
    · by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun y h => absurd hij h
      · refine (((hA i).prodMk (hB j)).continuousAt.eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds ?_)).mono fun y h _ => h
        simp only [mem_compl_iff, mem_diagonal_iff, hsq0]
        exact fun h => hij (Fin.succ_injective m (hγinj z.1 h))
    · by_cases ht : z.1 ≤ 2 / 3
      · refine (((hA i).prodMk hC).continuousAt.eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds ?_)).mono fun y h _ => h
        simp only [mem_compl_iff, mem_diagonal_iff, hsq0]
        exact fun h => (hgood (z.1, z.2.2) ⟨hz.1, hz.2.2⟩).2 i h.symm
      · exact ((continuous_fst.comp continuous_snd).continuousAt.eventually
          (eventually_gt_nhds (not_le.1 ht))).mono fun y h h' => absurd h' h.not_ge
    · by_cases ht : 2 / 3 ≤ z.1
      · refine ((continuous_snd.comp (hA i)).continuousAt.eventually
          (isOpen_Iio.mem_nhds ?_)).mono fun y h _ => h
        show (sq i 0 z.1 z.2.1).2 < 1 / 2
        rw [hsq0, hγ1 _ ht, Fin.cons_succ]
        exact (hr2 i).2
      · exact ((continuous_fst.comp continuous_snd).continuousAt.eventually
          (eventually_lt_nhds (not_le.1 ht))).mono fun y h h' => absurd h' h.not_ge
  obtain ⟨κ, hκs, hκ⟩ := ((hscale.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Ioi (0 : ℝ))).exists
  replace hκ : 0 < κ := hκ
  have hκv : ∀ i t, κ • v i t ≠ 0 := fun i t => smul_ne_zero hκ.ne' (hv0 i t)
  -- the pieces
  set η : Fin (m + 1) → ℝ → ℝ × ℝ → ℝ × ℝ :=
    Fin.cons (fun t x => box (σ t) t x) fun i t x => sq i κ t x with hη
  have hη0 : ∀ t x, η 0 t x = box (σ t) t x := fun t x => by simp [hη]
  have hηs : ∀ i t x, η (Fin.succ i) t x = sq i κ t x := fun i t x => by simp [hη]
  have hd0 : ∀ t x, HasFDerivAt (η 0 t) ((planeFrameLinear (σ t, 0)).comp
      (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) x := by
    intro t x
    rw [funext (hη0 t)]
    exact (hasFDerivAt_planeFrame _ _).comp x
      (((((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const _).const_mul (2 : ℝ)).add_const _).prodMk
        hasFDerivAt_snd)
  have hds : ∀ i t x, HasFDerivAt (η (Fin.succ i) t) (planeFrameLinear (κ • v i t)) x :=
    fun i t x => by
      rw [funext (hηs i t)]
      exact hasFDerivAt_planeFrame _ _
  have hiso : IsEmbeddingIsotopy (piecesMap η) (pieceDomain (m + 1)) openSquareOpens := by
    refine isEmbeddingIsotopy_piecesMap (Fin.cases ?_ fun i => ?_)
      (fun t ht => Fin.cases ?_ fun i => ?_) (fun t ht => Fin.cases ?_ fun i => ?_)
      (fun t ht => Fin.cases (fun x _ => ?_) fun i x _ => ?_) fun t ht => ?_
    · have key : ∀ i x y, x ∈ openSquare → y ∈ openSquare → sq i κ t x ≠ box (σ t) t y := by
        intro i x y hx hy h
        have := hκs (t, x, y) ⟨ht, hsub hx, hsub hy⟩ i
        rcases le_total t (2 / 3) with h' | h'
        · exact this.2.2.1 h' (by rw [h, hσs t h'])
        · linarith [this.2.2.2 h', congrArg Prod.snd h, (hlate t h' y hy).2]
      intro i j hij
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact hij rfl
        | succ j => exact key j y x hy hx (by rw [← hηs, ← hη0, h])
      | succ i =>
        cases j using Fin.cases with
        | zero => exact key i x y hx hy (by rw [← hηs, ← hη0, h])
        | succ j =>
          rw [hηs, hηs] at h
          exact (hκs (t, x, y) ⟨ht, hsub hx, hsub hy⟩ i).2.1 j
            (fun e => hij (congrArg Fin.succ e)) h.symm
    · simp only [hη0, hbox]
      refine contDiff_uncurry_planeFrame.comp (f := fun z : ℝ × ℝ × ℝ =>
        ((γ 0 z.1, (σ z.1, (0 : ℝ))), (2 * (z.2.1 - 1 / 2) + 1 / 2, z.2.2))) ?_
      have := hγ 0
      fun_prop
    · simp only [hηs, hsq]
      refine contDiff_uncurry_planeFrame.comp (f := fun z : ℝ × ℝ × ℝ =>
        ((γ (Fin.succ i) z.1, κ • v i z.1), z.2)) ?_
      have := hγ (Fin.succ i)
      have := hvs i
      fun_prop
    · intro x hx
      rw [hη0]
      rcases le_total t (2 / 3) with h | h
      · rw [hσs t h]
        exact (hgood (t, x) ⟨ht, hsub hx⟩).1
      · exact (hlate t h x hx).1
    · intro x hx
      rw [hηs]
      exact (hκs (t, x, x) ⟨ht, hsub hx, hsub hx⟩ i).1
    · intro x _ y _ h
      rw [hη0, hη0] at h
      have h' := injective_planeFrame (u := (γ 0 t, (σ t, (0 : ℝ))))
        (fun h => (hσpos t).ne' (congrArg Prod.fst h :)) h
      simp only [Prod.mk.injEq, add_left_inj, mul_eq_mul_left_iff, sub_left_inj,
        OfNat.ofNat_ne_zero, or_false] at h'
      exact Prod.ext h'.1 h'.2
    · intro x _ y _ h
      rw [hηs, hηs] at h
      exact injective_planeFrame (u := (γ (Fin.succ i) t, κ • v i t)) (hκv i t) h
    · rw [(hd0 t x).fderiv, det_plane]
      simp
      exact mul_pos (mul_pos (hσpos t) two_pos) (hσpos t)
    · rw [(hds i t x).fderiv, det_plane]
      simpa [sub_neg_eq_add, mul_comm] using normSq_pos_of_ne_zero (hκv i t)
  have hmemb : ∀ i : Fin m, pieceUnshift (Fin.succ i : Fin (m + 1)) ctr ∈
      pieceOpens (Fin.succ i : Fin (m + 1)) := fun i =>
    pieceUnshift_mem _ (show ctr ∈ openSquare from by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [hctr])
  have hval : ∀ (i : Fin m) t, piecesMap η t (pieceUnshift (Fin.succ i : Fin (m + 1)) ctr) =
      γ (Fin.succ i) t := fun i t => by
    rw [piecesMap_eq t (hmemb i), pieceShift_pieceUnshift, hηs]
    exact planeFrame_centre _
  have hder : ∀ (i : Fin m) t, fderiv ℝ (piecesMap η t)
      (pieceUnshift (Fin.succ i : Fin (m + 1)) ctr) (κ⁻¹, 0) = v i t := fun i t => by
    rw [(piecesMap_eventuallyEq t (hmemb i)).fderiv_eq,
      ((hds i t _).comp _ (hasFDerivAt_pieceShift _ _)).fderiv]
    show planeFrameLinear (κ • v i t) (κ⁻¹, (0 : ℝ)) = v i t
    rw [planeFrameLinear_apply]
    refine Prod.ext ?_ ?_ <;> simp <;> field_simp
  have hmem0 : ∀ x ∈ openSquare, x ∈ pieceOpens ((0 : Fin (m + 1)) : ℕ) := fun x hx => by
    show pieceShift ((0 : Fin (m + 1)) : ℕ) x ∈ openSquare
    simpa [pieceShift] using hx
  have hval0 : ∀ x ∈ openSquare, ∀ t, piecesMap η t x = box (σ t) t x := fun x hx t => by
    rw [piecesMap_eq t (hmem0 x hx), hη0]
    simp [pieceShift]
  refine ⟨pieceDomain (m + 1), piecesMap η, fun i => pieceUnshift (Fin.succ i : Fin (m + 1)) ctr,
    fun _ => (κ⁻¹, 0), 0, hiso, fun i => ⟨pieceOpens_le_domain _ (hmemb i),
      fun h => inv_ne_zero hκ.ne' (congrArg Prod.fst h :)⟩, fun i => ⟨?_, ?_, ?_, ?_⟩,
    fun x hx => ⟨?_, ?_, ?_⟩⟩
  · rw [hval, hγ0, Fin.cons_succ]
  · rw [hder, hva]
  · rw [hval, hγ1 1 (by norm_num), Fin.cons_succ]
  · rw [hder, hvb]
  · rw [zero_add]
    exact pieceOpens_le_domain _ (hmem0 x hx)
  · rw [zero_add, hval0 x hx, hσs 0 (by norm_num)]
    simp only [hbox, planeFrame, hγ0, Fin.cons_zero]
    refine Prod.ext ?_ ?_ <;> ring
  · have hσ1 : σ 1 = 1 / 2 := by
      simp only [hσ, hst, Real.smoothTransition.one_of_one_le (x := 3 * 1 - 2) (by norm_num),
        one_mul, add_sub_cancel]
    rw [zero_add, hval0 x hx, hσ1]
    simp only [hbox, planeFrame, hγ1 1 (by norm_num), Fin.cons_zero]
    refine Prod.ext ?_ ?_ <;> ring

end RibbonGraphB

end
