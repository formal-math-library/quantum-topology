/-
Isotopies and skein pictures of an open subset beside thin spectator bands.
-/
import Canon.Lemmas.Skein.BandFamilyUnion
import Canon.Lemmas.Skein.LinkingSign.Spectator0

/-!
# Pictures of an open subset beside thin spectator bands

Let `c` be a family of bands of a Hausdorff manifold `M` and `U` an open subset of `M` which
contains no point of the cores of `c`.  A compact subset of `U` misses the bands of `c` once
these are made thin enough.  Hence an isotopy of framed links of `U`, a skein triple of `U` and
a union with a trivial framed knot in `U` stay an isotopy, a skein triple and such a union in
`M` when the thin bands of `c` are added to every link as spectators.

## Main results

* `Skein.FramedLink.IsotopicB.exists_pos_union_thinBand`: isotopies beside thin spectators.
* `Skein.IsSkeinTriple.exists_pos_union_thinBand`: skein triples beside thin spectators.
* `Skein.IsTrivialUnion.exists_pos_union_thinBand`: unions with a trivial framed knot beside thin
  spectators.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- **Isotopies beside thin spectators.**  Let `c` be a family of bands of `M` whose cores lie
outside the open subset `U`, and let `X` and `Y` be isotopic framed links of `U`.  Then for every
small enough width `w`, any two framed links of `M` which consist of the images of `X` and of
`Y` together with the bands of `c` made thinner by the factor `w` are isotopic in `M`. -/
theorem FramedLink.IsotopicB.exists_pos_union_thinBand {U : Opens M} {m : ℕ}
    {c : Fin m → ℝ × ℝ → M} (hc : IsBandFamily I c) (hcU : ∀ i s, c i (s, 0) ∉ U)
    {X Y : FramedLink I U} (h : X.IsotopicB Y) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ X' Y' : FramedLink I M,
      (X' : Set M) = Subtype.val '' (X : Set U) ∪ bandSet (thinBand w c) →
      (Y' : Set M) = Subtype.val '' (Y : Set U) ∪ bandSet (thinBand w c) →
      X'.IsotopicB Y' := by
  suffices key : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ →
      Disjoint (Subtype.val '' (X : Set U)) (bandSet (thinBand w c)) ∧
      Disjoint (Subtype.val '' (Y : Set U)) (bandSet (thinBand w c)) ∧
      ∀ X' Y' : FramedLink I M,
        (X' : Set M) = Subtype.val '' (X : Set U) ∪ bandSet (thinBand w c) →
        (Y' : Set M) = Subtype.val '' (Y : Set U) ∪ bandSet (thinBand w c) →
        X'.IsotopicB Y' by
    obtain ⟨w₀, h0, h1, hw⟩ := key
    exact ⟨w₀, h0, h1, fun w hw0 hww => (hw w hw0 hww).2.2⟩
  have hvalU : ∀ S : Set U, Subtype.val '' S ⊆ (U : Set M) := by
    rintro S _ ⟨x, -, rfl⟩
    exact x.2
  induction h with
  | rel X Y hXY =>
    obtain ⟨n, F, hF, hband, hX, hY⟩ := hXY
    -- the isotopy seen in `M`, and its track
    have hG : IsBandDeformation I fun u i p => (F u i p : M) :=
      ⟨fun i => contMDiff_subtype_val.comp (hF i), fun u hu => (hband u hu).subtype_val⟩
    set T : Set M := ⋃ i, (fun q : ℝ × ℝ × ℝ => (F q.1 i q.2 : M)) ''
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) with hT
    have hTc : IsCompact T := isCompact_iUnion fun i =>
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (hG.1 i).continuous
    have hTU : T ⊆ (U : Set M) := by
      intro x hx
      obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      obtain ⟨q, -, rfl⟩ := hx
      exact (F q.1 i q.2).2
    have hsub : ∀ u ∈ Icc (0 : ℝ) 1, bandSet (fun i p => (F u i p : M)) ⊆ T := by
      rintro u hu _ ⟨i, s, t, ht, rfl⟩
      have hper := apply_add_int_of_periodic (f := fun p => (F u i p : M)) ((hG.2 u hu).2.1 i)
        ⌊s⌋ (Int.fract s) t
      rw [Int.fract_add_floor] at hper
      change (F u i (s, t) : M) ∈ T
      rw [hper]
      exact mem_iUnion.2 ⟨i, (u, Int.fract s, t), ⟨hu, ⟨Int.fract_nonneg s,
        (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, rfl⟩
    have hX' : Subtype.val '' (X : Set U) = bandSet fun i p => (F 0 i p : M) := by
      rw [hX, bandSet_comp]
    have hY' : Subtype.val '' (Y : Set U) = bandSet fun i p => (F 1 i p : M) := by
      rw [hY, bandSet_comp]
    obtain ⟨w₀, hw₀, hw₀1, hdisj⟩ := exists_pos_forall_disjoint_thinBand hc hTc.isClosed
      fun i s h => hcU i s (hTU h)
    refine ⟨w₀, hw₀, hw₀1, fun w hw hww => ⟨?_, ?_, fun X' Y' hX'' hY'' => ?_⟩⟩
    · rw [hX']
      exact (hdisj w hw hww).mono_left (hsub 0 (left_mem_Icc.2 zero_le_one))
    · rw [hY']
      exact (hdisj w hw hww).mono_left (hsub 1 (right_mem_Icc.2 zero_le_one))
    · have hthin := hc.thinBand hw (hww.trans hw₀1)
      have hconst : IsBandDeformation I fun _ : ℝ => thinBand w c :=
        ⟨fun i => contMDiff_const_family (hthin.1 i), fun _ _ => hthin⟩
      refine ((hG.append hconst fun u hu => (hdisj w hw hww).mono_left (hsub u hu)).bandIsotopic
        ?_ ?_).isotopic
      · rw [hX'', hX', bandSet_append]
      · rw [hY'', hY', bandSet_append]
  | refl X =>
    obtain ⟨w₀, hw₀, hw₀1, hdisj⟩ := exists_pos_forall_disjoint_thinBand hc
      (X.isCompact_coe.image continuous_subtype_val).isClosed fun i s h => hcU i s (hvalU _ h)
    refine ⟨w₀, hw₀, hw₀1, fun w hw hww => ⟨hdisj w hw hww, hdisj w hw hww,
      fun X' Y' hX' hY' => ?_⟩⟩
    have : X' = Y' := FramedLink.ext (hX'.trans hY'.symm)
    rw [this]
    exact Relation.EqvGen.refl _
  | symm X Y _ ih =>
    obtain ⟨w₀, hw₀, hw₀1, hw⟩ := ih
    refine ⟨w₀, hw₀, hw₀1, fun w hw0 hww => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hw w hw0 hww
    exact ⟨h2, h1, fun X' Y' hX' hY' => Relation.EqvGen.symm _ _ (h3 Y' X' hY' hX')⟩
  | trans X Y Z _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁, hw₁1, h₁⟩ := ih₁
    obtain ⟨w₂, hw₂, -, h₂⟩ := ih₂
    refine ⟨min w₁ w₂, lt_min hw₁ hw₂, (min_le_left _ _).trans hw₁1, fun w hw hww => ?_⟩
    obtain ⟨hdX, hdY, f₁⟩ := h₁ w hw (hww.trans (min_le_left _ _))
    obtain ⟨-, hdZ, f₂⟩ := h₂ w hw (hww.trans (min_le_right _ _))
    refine ⟨hdX, hdZ, fun X' Z' hX' hZ' => ?_⟩
    obtain ⟨n, b, hb, -, hYb⟩ := Y.exists_bands_subtype_val
    have hthin := hc.thinBand hw ((hww.trans (min_le_left _ _)).trans hw₁1)
    have hYc : bandSet (Fin.append b (thinBand w c)) =
        Subtype.val '' (Y : Set U) ∪ bandSet (thinBand w c) := by
      rw [bandSet_append, hYb]
    exact Relation.EqvGen.trans _ _ _
      (f₁ X' ⟨_, n + m, _, hb.append hthin (hYb ▸ hdY), rfl⟩ hX' hYc)
      (f₂ ⟨_, n + m, _, hb.append hthin (hYb ▸ hdY), rfl⟩ Z' hYc hZ')

/-- The open subset of the open set `U` off the set `S` closed in `M`. -/
def opensDiff (U : Opens M) {S : Set M} (hS : IsClosed S) : Opens U :=
  ⟨{x : U | (x : M) ∉ S}, hS.isOpen_compl.preimage continuous_subtype_val⟩

omit [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A subset of `U` whose image in `M` misses the closed set `S` lies in the open subset of `U`
off `S`. -/
theorem subset_opensDiff {U : Opens M} {S : Set M} (hS : IsClosed S) {A : Set U}
    (hA : Disjoint (Subtype.val '' A) S) : A ⊆ opensDiff U hS := fun x hx hmem =>
  Set.disjoint_left.1 hA ⟨x, hx, rfl⟩ hmem

omit [T2Space M] in
/-- The inclusion into `M` of the open subset of `U` off a closed set is smooth, injective and
orientation preserving, and its range misses the closed set. -/
theorem opensDiff_val (o : Manifold.Orientation I M) (U : Opens M) {S : Set M}
    (hS : IsClosed S) :
    ContMDiff I I ∞ (fun x : opensDiff U hS => ((x : U) : M)) ∧
      Injective (fun x : opensDiff U hS => ((x : U) : M)) ∧
      ((o.restrictOpens U).restrictOpens (opensDiff U hS)).Preserves o
        (fun x : opensDiff U hS => ((x : U) : M)) ∧
      Disjoint (range fun x : opensDiff U hS => ((x : U) : M)) S := by
  refine ⟨contMDiff_subtype_val.comp contMDiff_subtype_val,
    Subtype.val_injective.comp Subtype.val_injective, ?_, ?_⟩
  · exact (o.restrictOpens_preserves U).comp
      ((o.restrictOpens U).restrictOpens_preserves (opensDiff U hS))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hmem
    exact x.2 hmem

/-- **Skein triples beside thin spectators.**  Let `c` be a family of bands of the oriented
manifold `M` whose cores lie outside the open subset `U`, and let three framed links of `U` form
a skein triple of `U`.  Then for every small enough width `w`, any three framed links of `M`
which consist of the images of the three links together with the bands of `c` made thinner by
the factor `w` form a skein triple of `M`. -/
theorem IsSkeinTriple.exists_pos_union_thinBand (o : Manifold.Orientation I M) {U : Opens M}
    {m : ℕ} {c : Fin m → ℝ × ℝ → M} (hc : IsBandFamily I c) (hcU : ∀ i s, c i (s, 0) ∉ U)
    {Kp K0 Ki : FramedLink I U} (h : IsSkeinTriple (o.restrictOpens U) Kp K0 Ki) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ Lp L0 Li : FramedLink I M,
      (Lp : Set M) = Subtype.val '' (Kp : Set U) ∪ bandSet (thinBand w c) →
      (L0 : Set M) = Subtype.val '' (K0 : Set U) ∪ bandSet (thinBand w c) →
      (Li : Set M) = Subtype.val '' (Ki : Set U) ∪ bandSet (thinBand w c) →
      IsSkeinTriple o Lp L0 Li := by
  obtain ⟨φ, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, hat⟩ := KCF.isSkeinTriple_iff_exists.1 h
  -- the compact part of `U` occupied by the picture
  have hKc : IsCompact (Subtype.val '' (φ '' standardBall ∪
      ((Kp : Set U) ∪ ((K0 : Set U) ∪ (Ki : Set U))))) :=
    ((isCompact_standardBall.image hat.ball.1.continuous).union (Kp.isCompact_coe.union
      (K0.isCompact_coe.union Ki.isCompact_coe))).image continuous_subtype_val
  obtain ⟨w₀, hw₀, hw₀1, hdisj⟩ := exists_pos_forall_disjoint_thinBand hc hKc.isClosed (by
    rintro i s ⟨x, -, hx⟩
    exact hcU i s (hx ▸ x.2))
  refine ⟨w₀, hw₀, hw₀1, fun w hw hww Lp L0 Li hLp hL0 hLi => ?_⟩
  have hthin := hc.thinBand hw (hww.trans hw₀1)
  have hS : IsClosed (bandSet (thinBand w c)) :=
    (⟨_, m, _, hthin, rfl⟩ : FramedLink I M).isClosed_coe
  have hin : ∀ A : Set U, A ⊆ φ '' standardBall ∪
      ((Kp : Set U) ∪ ((K0 : Set U) ∪ (Ki : Set U))) → A ⊆ opensDiff U hS := fun A hA =>
    subset_opensDiff hS ((hdisj w hw hww).mono_left (image_mono hA))
  obtain ⟨Jp, J0, Ji, hJ, hJp, hJ0, hJi⟩ := CoreComplement.exists_isSkeinTriple_opens hat
    (U := opensDiff U hS) (hin _ subset_union_left)
    (hin _ (subset_union_left.trans subset_union_right))
    (hin _ ((subset_union_left.trans subset_union_right).trans subset_union_right))
    (hin _ ((subset_union_right.trans subset_union_right).trans subset_union_right))
  obtain ⟨hj, hinj, ho, hr⟩ := opensDiff_val o U hS
  refine hJ.of_image_union hj hinj ho hthin hr ?_ ?_ ?_
  · rw [hLp, ← hJp, image_image]
  · rw [hL0, ← hJ0, image_image]
  · rw [hLi, ← hJi, image_image]

/-- **Unions with a trivial framed knot beside thin spectators.**  Let `c` be a family of bands
of the oriented manifold `M` whose cores lie outside the open subset `U`, and let the framed
link `K'` of `U` be the union of the framed link `K` of `U` and a trivial framed knot.  Then for
every small enough width `w`, any two framed links of `M` which consist of the images of `K` and
of `K'` together with the bands of `c` made thinner by the factor `w` are a framed link and its
union with a trivial framed knot. -/
theorem IsTrivialUnion.exists_pos_union_thinBand (o : Manifold.Orientation I M) {U : Opens M}
    {m : ℕ} {c : Fin m → ℝ × ℝ → M} (hc : IsBandFamily I c) (hcU : ∀ i s, c i (s, 0) ∉ U)
    {K K' : FramedLink I U} (h : IsTrivialUnion (o.restrictOpens U) K K') :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ L L' : FramedLink I M,
      (L : Set M) = Subtype.val '' (K : Set U) ∪ bandSet (thinBand w c) →
      (L' : Set M) = Subtype.val '' (K' : Set U) ∪ bandSet (thinBand w c) →
      IsTrivialUnion o L L' := by
  obtain ⟨φ, hφ, hd, hK'⟩ := h
  have hKc : IsCompact (Subtype.val '' (φ '' standardBall ∪ (K : Set U))) :=
    ((isCompact_standardBall.image hφ.1.continuous).union K.isCompact_coe).image
      continuous_subtype_val
  obtain ⟨w₀, hw₀, hw₀1, hdisj⟩ := exists_pos_forall_disjoint_thinBand hc hKc.isClosed (by
    rintro i s ⟨x, -, hx⟩
    exact hcU i s (hx ▸ x.2))
  refine ⟨w₀, hw₀, hw₀1, fun w hw hww L L' hL hL' => ?_⟩
  have hthin := hc.thinBand hw (hww.trans hw₀1)
  have hS : IsClosed (bandSet (thinBand w c)) :=
    (⟨_, m, _, hthin, rfl⟩ : FramedLink I M).isClosed_coe
  have hin : ∀ A : Set U, A ⊆ φ '' standardBall ∪ (K : Set U) → A ⊆ opensDiff U hS :=
    fun A hA => subset_opensDiff hS ((hdisj w hw hww).mono_left (image_mono hA))
  obtain ⟨J, J', hJ, hJK, hJK'⟩ := CoreComplement.exists_isTrivialUnion_opens hφ hd hK'
    (U := opensDiff U hS) (hin _ subset_union_left) (hin _ subset_union_right)
  obtain ⟨hj, hinj, ho, hr⟩ := opensDiff_val o U hS
  refine hJ.of_image_union hj hinj ho hr ?_ ?_
  · rw [hL, ← hJK, image_image]
  · rw [hL', ← hJK', image_image]

end Skein
