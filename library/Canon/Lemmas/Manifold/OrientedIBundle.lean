/-
The total space of an oriented `I`-bundle is the twisted `I`-bundle over its base.
-/
import Canon.Lemmas.Manifold.IBundleTotalSpace
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.TwistedIBundle
import Canon.Lemmas.FurtherNotions.Column.Bundle.Transition
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Topology.IBundle
import Mathlib.Topology.PartitionOfUnity

/-!
# Oriented `I`-bundles

Let `p : W → F` and `s : F → W` be a smooth `I`-bundle with zero section and let `W` be oriented.
Then `W` is the twisted `I`-bundle over `F`: there is no other `I`-bundle over `F` whose total space
is orientable.  In particular `W` is the product `F × [0, 1]` when `F` is orientable.

A local orientation of `F` at a point is followed by one of the two directions of the fibre to give
the orientation of `W`.  So over the orientation cover of `F` the heights of the local
trivialisations can be turned to grow in the same direction, and their mean with the weights of a
partition of unity is a height on the whole pull-back of `W` to the cover.

## Main definitions

* `Manifold.OrientedIBundle.PointsUp`: a local orientation of the base points up a trivialisation.
* `Manifold.OrientedIBundle.meanHeight`: the height along a local orientation.

## Main results

* `Manifold.IsIBundleWithZeroSection.exists_homeomorph_twistedIBundle`: the total space is the
  twisted `I`-bundle.
* `Manifold.IsIBundleWithZeroSection.exists_homeomorph_prod_iff`: it is a product exactly when the
  base is orientable.
-/

open Set Bundle Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.OrientedIBundle

open TwistedIBundle FurtherNotions.Column

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : W → F} {s : F → W}
  {e e' : Trivialization unitInterval p}

/-- The height of a point in a local trivialisation with fibre the unit interval. -/
def height (e : Trivialization unitInterval p) (x : W) : ℝ := (e x).2

theorem height_mem_Icc (e : Trivialization unitInterval p) (x : W) : height e x ∈ Icc (0 : ℝ) 1 :=
  (e x).2.2

/-- The height is smooth. -/
theorem contMDiffAt_height (he : IsLevelled I J s e) {x : W} (hx : p x ∈ e.baseSet) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (height e) x :=
  (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt.comp x
    ((he.contMDiffOn).contMDiffAt (e.open_source.mem_nhds (e.mem_source.2 hx)))

/-- **A common upward direction.**  If two trivialisations give a point of a fibre the height `1`,
there is a vector at the zero section along which both heights grow. -/
theorem exists_mvfderiv_height_pos (he : IsLevelled I J s e) (he' : IsLevelled I J s e') {z : W}
    (hz : p z ∈ e.baseSet) (hz' : p z ∈ e'.baseSet) (h1 : (e z).2 = 1) (h1' : (e' z).2 = 1) :
    ∃ N : E, 0 < (mvfderiv I (height e) (s (p z)) : E →L[ℝ] ℝ) N ∧
      0 < (mvfderiv I (height e') (s (p z)) : E →L[ℝ] ℝ) N := by
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  set φ : ℝ → W := fun t =>
    e.toOpenPartialHomeomorph.symm (p z, projIcc 0 1 zero_le_one t) with hφ
  have hφd : MDifferentiableAt 𝓘(ℝ, ℝ) I φ (1 / 2) :=
    ((he.contMDiffOn_fibre hz).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hφs : φ (1 / 2) = s (p z) := by
    have h2 := e.symm_apply_mk_proj (x := s (p z))
      (e.mem_source.2 (by rw [(he.level _ hz).1]; exact hz))
    rw [(he.level _ hz).1] at h2
    refine Eq.trans ?_ h2
    simp only [hφ]
    congr 2
    exact Subtype.ext (by rw [projIcc_of_mem _ hmem, (he.level _ hz).2])
  have key : ∀ e'' : Trivialization unitInterval p, IsLevelled I J s e'' → p z ∈ e''.baseSet →
      (e'' z).2 = 1 → 0 < (mvfderiv I (height e'') (s (p z)) : E →L[ℝ] ℝ)
        (mfderiv 𝓘(ℝ, ℝ) I φ (1 / 2) (1 : ℝ)) := by
    intro e'' he'' hz'' h1''
    obtain ⟨-, -, hd⟩ := he.hasDerivWithinAt_coordChange he'' hz hz'' h1 h1''
    obtain ⟨d, hd0, hd⟩ := hd (1 / 2) hmem
    have hhd : MDifferentiableAt I 𝓘(ℝ, ℝ) (height e'') (φ (1 / 2)) :=
      (contMDiffAt_height he'' (by rw [hφs, (he.level _ hz).1]; exact hz'')).mdifferentiableAt
        (by simp)
    have hc : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (height e'' ∘ φ) (1 / 2) : ℝ →L[ℝ] ℝ) 1 = d := by
      rw [mfderiv_eq_fderiv]
      have hg : height e'' ∘ φ =
          fun t => (e.coordChange e'' (p z) (projIcc 0 1 zero_le_one t) : ℝ) := rfl
      rw [hg, (hd.hasDerivAt hnhds).hasFDerivAt.fderiv]
      exact one_smul ℝ d
    rw [← hφs]
    refine lt_of_lt_of_eq hd0 (hc.symm.trans ?_)
    exact mvfderiv_comp_apply (1 / 2) hhd hφd (1 : ℝ)
  exact ⟨_, key e he hz h1, key e' he' hz' h1'⟩

/-- At the zero section there is a vector along which the height grows. -/
theorem exists_upward (he : IsLevelled I J s e) {y : F} (hy : y ∈ e.baseSet) :
    ∃ N : E, 0 < (mvfderiv I (height e) (s y) : E →L[ℝ] ℝ) N := by
  have hz := e.proj_symm_apply' (x := (1 : unitInterval)) hy
  obtain ⟨N, hN, -⟩ := exists_mvfderiv_height_pos he he
    (z := e.toOpenPartialHomeomorph.symm (y, 1)) (hz.symm ▸ hy) (hz.symm ▸ hy)
    (by rw [e.apply_symm_apply' hy]) (by rw [e.apply_symm_apply' hy])
  exact ⟨N, hz ▸ hN⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ W] [IsManifold J ∞ F]

/-- The local orientation `ξ` of the base **points up** the trivialisation `e`: followed by every
direction in which the height grows it is the orientation `o` of the total space, at the zero
section. -/
def PointsUp (o : Orientation I W) (s : F → W) (e : Trivialization unitInterval p)
    (ξ : Cover J F) : Prop :=
  ∀ N : E, 0 < (mvfderiv I (height e) (s (Cover.proj ξ)) : E →L[ℝ] ℝ) N →
    CarriesOrientation (E := E' × ℝ) (E' := E)
      (_root_.Orientation.prod (Cover.orient ξ) (finBasis ℝ ℝ).orientation)
      (o.toFun (s (Cover.proj ξ)))
      (normalExtension (E := E') (E' := E) (mfderiv J I s (Cover.proj ξ)) N)

variable {o : Orientation I W}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ W] [IsManifold J ∞ F] in
/-- The zero section is an immersion. -/
theorem injective_mfderiv_section (h : IsIBundleWithZeroSection I J p s) (y : F) :
    Function.Injective (mfderiv J I s y : E' →L[ℝ] E) := by
  have h1 := mfderiv_comp y ((h.contMDiff_proj (s y)).mdifferentiableAt (by simp))
    ((h.contMDiff_section y).mdifferentiableAt (by simp))
  have h2 : HasMFDerivAt J J (p ∘ s) y (ContinuousLinearMap.id ℝ (TangentSpace J y)) :=
    (hasMFDerivAt_id y).congr_of_eventuallyEq (.of_forall h.proj_section)
  refine Function.LeftInverse.injective (g := (mfderiv I J p (s y) : E →L[ℝ] E')) fun v => ?_
  exact (DFunLike.congr_fun (h1.symm.trans h2.mfderiv) v)

/-- Exactly one of the two local orientations at a point of the base points up. -/
theorem existsUnique_pointsUp (h : IsIBundleWithZeroSection I J p s) (he : IsLevelled I J s e)
    {y : F} (hy : y ∈ e.baseSet) :
    ∃! R : _root_.Orientation ℝ E' (Fin (finrank ℝ E')),
      PointsUp o s e (Cover.mk y R : Cover J F) := by
  have hsy : p (s y) ∈ e.baseSet := by rwa [h.proj_section]
  have : Nonempty F := ⟨y⟩
  obtain ⟨N, hN⟩ := exists_upward he hy
  refine existsUnique_coorientation (E := E') (E' := E) (ι := (mfderiv J I s y : E' →L[ℝ] E))
    (φ := (mvfderiv I (height e) (s y) : E →L[ℝ] ℝ)) (injective_mfderiv_section h y)
    (mvfderiv_mfderiv_eq_zero_of_eventually (c := 1 / 2)
      ((h.contMDiff_section y).mdifferentiableAt (by simp))
      ((contMDiffAt_height he hsy).mdifferentiableAt (by simp)) ?_)
    (fun h0 => ?_) h.finrank_eq.symm _ (o.toFun (s y))
  · filter_upwards [e.open_baseSet.mem_nhds hy] with y' hy'
    exact (he.level y' hy').2
  · rw [h0] at hN
    exact lt_irrefl _ hN

/-- One vector on which the height grows decides whether a local orientation points up. -/
theorem pointsUp_of_carriesOrientation (h : IsIBundleWithZeroSection I J p s)
    (he : IsLevelled I J s e) {ξ : Cover J F} (hξ : Cover.proj ξ ∈ e.baseSet) {N : E}
    (hN : 0 < (mvfderiv I (height e) (s (Cover.proj ξ)) : E →L[ℝ] ℝ) N)
    (hc : CarriesOrientation (E := E' × ℝ) (E' := E)
      (_root_.Orientation.prod (Cover.orient ξ) (finBasis ℝ ℝ).orientation)
      (o.toFun (s (Cover.proj ξ)))
      (normalExtension (E := E') (E' := E) (mfderiv J I s (Cover.proj ξ)) N)) :
    PointsUp o s e ξ := by
  obtain ⟨R, hR, -⟩ := existsUnique_pointsUp (o := o) h he hξ
  have hR' : Cover.orient ξ = R := eq_of_orientation_prod_eq (hc.eq_left (hR N hN))
  rwa [← hR'] at hR

/-- Of the two local orientations at a point exactly one points up. -/
theorem pointsUp_deck_iff (h : IsIBundleWithZeroSection I J p s) (he : IsLevelled I J s e)
    {ξ : Cover J F} (hξ : Cover.proj ξ ∈ e.baseSet) :
    PointsUp o s e (Cover.deck ξ) ↔ ¬ PointsUp o s e ξ := by
  obtain ⟨R, hR, hu⟩ := existsUnique_pointsUp (o := o) h he hξ
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
  · exact Module.Ray.ne_neg_self _ ((hu (Cover.orient ξ) h2).trans (hu (-Cover.orient ξ) h1).symm)
  · rcases _root_.Orientation.eq_or_eq_neg R (Cover.orient ξ) (Fintype.card_fin _) with rfl | rfl
    · exact absurd hR h1
    · exact hR

/-- The local orientations that point up form an open set. -/
theorem eventually_pointsUp (h : IsIBundleWithZeroSection I J p s) (he : IsLevelled I J s e)
    {ξ : Cover J F} (hξ : Cover.proj ξ ∈ e.baseSet) (hup : PointsUp o s e ξ) :
    ∀ᶠ η in 𝓝 ξ, PointsUp o s e η := by
  obtain ⟨N, hN⟩ := exists_upward he hξ
  have hs := (h.contMDiff_section (Cover.proj ξ)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hsξ : p (s (Cover.proj ξ)) ∈ e.baseSet := by rwa [h.proj_section]
  refine (Cover.nhds_hasBasis ξ).eventually_iff.2 ⟨_, Eventually.and (e.open_baseSet.mem_nhds hξ)
    ((o.eventually_carriesOrientation_normalExtension hs (finBasis ℝ ℝ).orientation
      (hup N hN)).and (hs.continuousAt.eventually (eventually_mvfderiv_tangentCoordChange_pos
        ((contMDiffAt_height he hsξ).of_le (by simp)) hN))), fun η hη => ?_⟩
  obtain ⟨⟨hηe, ⟨B, hB, hBR⟩, hηN⟩, A, hA, hAη⟩ := hη
  have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact pointsUp_of_carriesOrientation h he hηe hηN (hBR (Cover.orient η) (hAB ▸ hAη))

omit [FiniteDimensional ℝ E] in
/-- No local orientation points up a trivialisation and the one with the heights turned around. -/
theorem PointsUp.not_symm_height (h : IsIBundleWithZeroSection I J p s) (he : IsLevelled I J s e)
    {ξ : Cover J F} (hξ : Cover.proj ξ ∈ e.baseSet) (hup : PointsUp o s e ξ) :
    ¬ PointsUp o s (e.transFiberHomeomorph unitInterval.symmHomeomorph) ξ := by
  intro hup'
  obtain ⟨N, hN⟩ := exists_upward he hξ
  have hflip : height (e.transFiberHomeomorph unitInterval.symmHomeomorph) =
      (fun _ => (1 : ℝ)) - height e := rfl
  refine (hup' (-N) ?_).not_neg (hup N hN).normalExtension_neg
  rw [hflip, mvfderiv_sub mdifferentiableAt_const ((contMDiffAt_height he
    (by rwa [h.proj_section])).mdifferentiableAt (by simp)), mvfderiv_const, zero_sub]
  refine lt_of_lt_of_eq hN (neg_neg _).symm |>.trans_eq ?_
  exact congrArg Neg.neg
    (map_neg (mvfderiv I (height e) (s (Cover.proj ξ)) : E →L[ℝ] ℝ) N).symm

/-- **The direction of the heights.**  If a local orientation points up two trivialisations, the
change of the heights between them is increasing. -/
theorem PointsUp.strictMono_coordChange (h : IsIBundleWithZeroSection I J p s)
    (he : IsLevelled I J s e) (he' : IsLevelled I J s e') {ξ : Cover J F}
    (hξ : Cover.proj ξ ∈ e.baseSet) (hξ' : Cover.proj ξ ∈ e'.baseSet) (hup : PointsUp o s e ξ)
    (hup' : PointsUp o s e' ξ) : StrictMono (e.coordChange e' (Cover.proj ξ)) := by
  have hg := (e.coordChangeHomeomorph e' hξ hξ').continuous
  have hinj := (e.coordChangeHomeomorph e' hξ hξ').injective
  refine (hg.strictMono_of_inj_boundedOrder' hinj).resolve_right fun hanti => ?_
  obtain ⟨t, ht⟩ := (e.coordChangeHomeomorph e' hξ hξ').surjective 0
  have h0 : e.coordChange e' (Cover.proj ξ) 1 = 0 :=
    le_antisymm ((hanti.antitone (unitInterval.le_one' : t ≤ 1)).trans ht.le) unitInterval.nonneg'
  have hz := e.proj_symm_apply' (x := (1 : unitInterval)) hξ
  obtain ⟨N, hN, hN'⟩ := exists_mvfderiv_height_pos he he'.symm_height
    (z := e.toOpenPartialHomeomorph.symm (Cover.proj ξ, 1)) (hz.symm ▸ hξ) (hz.symm ▸ hξ')
    (by rw [e.apply_symm_apply' hξ]) (by
      rw [Trivialization.transFiberHomeomorph_apply]
      exact (congrArg unitInterval.symm h0).trans unitInterval.symm_zero)
  rw [hz] at hN hN'
  exact hup'.not_symm_height h he' hξ'
    (pointsUp_of_carriesOrientation h he'.symm_height hξ' hN' (hup N hN))

open Classical in
/-- The trivialisation `e`, or `e` with the heights turned around, so that `ξ` points up. -/
def along (o : Orientation I W) (s : F → W) (e : Trivialization unitInterval p)
    (ξ : Cover J F) : Trivialization unitInterval p :=
  if PointsUp o s e ξ then e else e.transFiberHomeomorph unitInterval.symmHomeomorph

omit [FiniteDimensional ℝ E] in
@[simp]
theorem baseSet_along (o : Orientation I W) (s : F → W) (e : Trivialization unitInterval p)
    (ξ : Cover J F) : (along o s e ξ).baseSet = e.baseSet := by
  unfold along
  split_ifs <;> rfl

omit [FiniteDimensional ℝ E] in
theorem isLevelled_along (he : IsLevelled I J s e) (ξ : Cover J F) :
    IsLevelled I J s (along o s e ξ) := by
  unfold along
  split_ifs
  exacts [he, he.symm_height]

/-- The local orientation `ξ` points up the trivialisation along `ξ`. -/
theorem pointsUp_along (h : IsIBundleWithZeroSection I J p s) (he : IsLevelled I J s e)
    {ξ : Cover J F} (hξ : Cover.proj ξ ∈ e.baseSet) : PointsUp o s (along o s e ξ) ξ := by
  unfold along
  split_ifs with hup
  · exact hup
  · by_contra hcon
    exact PointsUp.not_symm_height h he (ξ := Cover.deck ξ) hξ
      ((pointsUp_deck_iff h he hξ).2 hup) ((pointsUp_deck_iff h he.symm_height hξ).2 hcon)

/-- The opposite local orientation turns the heights around. -/
theorem height_along_deck (h : IsIBundleWithZeroSection I J p s) (he : IsLevelled I J s e)
    {ξ : Cover J F} (hξ : Cover.proj ξ ∈ e.baseSet) (x : W) :
    height (along o s e (Cover.deck ξ)) x = 1 - height (along o s e ξ) x := by
  unfold along
  by_cases hup : PointsUp o s e ξ
  · rw [if_pos hup, if_neg fun hd => (pointsUp_deck_iff h he hξ).1 hd hup]
    rfl
  · rw [if_neg hup, if_pos ((pointsUp_deck_iff h he hξ).2 hup)]
    exact (sub_sub_cancel (1 : ℝ) (height e x)).symm

/-- The trivialisation along a local orientation is locally constant. -/
theorem eventually_along_eq (h : IsIBundleWithZeroSection I J p s) (he : IsLevelled I J s e)
    {ξ : Cover J F} (hξ : Cover.proj ξ ∈ e.baseSet) :
    ∀ᶠ η in 𝓝 ξ, along o s e η = along o s e ξ := by
  by_cases hup : PointsUp o s e ξ
  · filter_upwards [eventually_pointsUp h he hξ hup] with η hη
    simp only [along, if_pos hη, if_pos hup]
  · have hd := eventually_pointsUp h he (ξ := Cover.deck ξ) hξ ((pointsUp_deck_iff h he hξ).2 hup)
    filter_upwards [Cover.continuous_deck.continuousAt.eventually hd,
      Cover.continuous_proj.continuousAt.eventually (e.open_baseSet.mem_nhds hξ)] with η hη hηe
    simp only [along, if_neg hup, if_neg ((pointsUp_deck_iff h he hηe).1 hη)]

variable {ι : Type*} {ε : ι → Trivialization unitInterval p} {ρ : PartitionOfUnity ι F}

/-- The mean of the heights in the trivialisations `ε i`, in the direction of `ξ`, with the weights
of a partition of unity. -/
def meanHeight (o : Orientation I W) (s : F → W) (ε : ι → Trivialization unitInterval p)
    (ρ : PartitionOfUnity ι F) (ξ : Cover J F) (x : W) : ℝ :=
  ∑ i ∈ ρ.finsupport (p x), ρ i (p x) * height (along o s (ε i) ξ) x

omit [FiniteDimensional ℝ E] in
/-- The mean height lies between `0` and `1`. -/
theorem meanHeight_mem_Icc (ξ : Cover J F) (x : W) : meanHeight o s ε ρ ξ x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (ρ.nonneg i _)
    (height_mem_Icc _ x).1, ?_⟩
  rw [← ρ.sum_finsupport (mem_univ (p x))]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (ρ.nonneg i _)
    (height_mem_Icc _ x).2

theorem mem_baseSet_of_mem_finsupport (hρ : ρ.IsSubordinate fun i => (ε i).baseSet) {y : F} {i : ι}
    (hi : i ∈ ρ.finsupport y) : y ∈ (ε i).baseSet :=
  hρ i (subset_tsupport _ ((ρ.mem_finsupport y).1 hi))

/-- The opposite local orientation turns the mean height around. -/
theorem meanHeight_deck (h : IsIBundleWithZeroSection I J p s) (hε : ∀ i, IsLevelled I J s (ε i))
    (hρ : ρ.IsSubordinate fun i => (ε i).baseSet) {ξ : Cover J F} {x : W}
    (hx : Cover.proj ξ = p x) :
    meanHeight o s ε ρ (Cover.deck ξ) x = 1 - meanHeight o s ε ρ ξ x := by
  rw [eq_sub_iff_add_eq, ← ρ.sum_finsupport (mem_univ (p x))]
  unfold meanHeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [height_along_deck h (hε i) (hx ▸ mem_baseSet_of_mem_finsupport hρ hi)]
  ring

omit [FiniteDimensional ℝ E] in
/-- The zero section has the mean height `1/2`. -/
theorem meanHeight_section (h : IsIBundleWithZeroSection I J p s)
    (hε : ∀ i, IsLevelled I J s (ε i)) (hρ : ρ.IsSubordinate fun i => (ε i).baseSet)
    (ξ : Cover J F) (y : F) : meanHeight o s ε ρ ξ (s y) = 1 / 2 := by
  have h2 : ∀ i ∈ ρ.finsupport y,
      ρ i y * height (along o s (ε i) ξ) (s y) = ρ i y * (1 / 2) := fun i hi =>
    congrArg (ρ i y * ·) ((isLevelled_along (o := o) (hε i) ξ).level y
      ((baseSet_along o s (ε i) ξ).symm ▸ mem_baseSet_of_mem_finsupport hρ hi)).2
  rw [meanHeight, h.proj_section, Finset.sum_congr rfl h2, ← Finset.sum_mul,
    ρ.sum_finsupport (mem_univ y), one_mul]

/-- **The mean height parametrises the fibres.**  Over the base point of `ξ` it is continuous and
strictly increasing from `0` to `1` along the fibre of some trivialisation. -/
theorem exists_strictMono_meanHeight (h : IsIBundleWithZeroSection I J p s)
    (hε : ∀ i, IsLevelled I J s (ε i)) (hρ : ρ.IsSubordinate fun i => (ε i).baseSet)
    (ξ : Cover J F) :
    ∃ e : Trivialization unitInterval p, Cover.proj ξ ∈ e.baseSet ∧
      ∃ G : unitInterval → ℝ, (∀ t, meanHeight o s ε ρ ξ
        (e.toOpenPartialHomeomorph.symm (Cover.proj ξ, t)) = G t) ∧
        Continuous G ∧ StrictMono G ∧ G 0 = 0 ∧ G 1 = 1 := by
  obtain ⟨i₀, hi₀⟩ := ρ.exists_pos (mem_univ (Cover.proj ξ))
  have hb : ∀ i ∈ ρ.finsupport (Cover.proj ξ), Cover.proj ξ ∈ (along o s (ε i) ξ).baseSet :=
    fun i hi => (baseSet_along o s (ε i) ξ).symm ▸ mem_baseSet_of_mem_finsupport hρ hi
  have hi₀' : i₀ ∈ ρ.finsupport (Cover.proj ξ) := (ρ.mem_finsupport _).2 hi₀.ne'
  have hmono : ∀ i ∈ ρ.finsupport (Cover.proj ξ), StrictMono
      ((along o s (ε i₀) ξ).coordChange (along o s (ε i) ξ) (Cover.proj ξ)) := fun i hi =>
    PointsUp.strictMono_coordChange h (isLevelled_along (hε i₀) ξ) (isLevelled_along (hε i) ξ)
      (hb i₀ hi₀') (hb i hi)
      (pointsUp_along h (hε i₀) (mem_baseSet_of_mem_finsupport hρ hi₀'))
      (pointsUp_along h (hε i) (mem_baseSet_of_mem_finsupport hρ hi))
  have hsurj : ∀ i (hi : i ∈ ρ.finsupport (Cover.proj ξ)), Function.Surjective
      ((along o s (ε i₀) ξ).coordChange (along o s (ε i) ξ) (Cover.proj ξ)) := fun i hi =>
    ((along o s (ε i₀) ξ).coordChangeHomeomorph _ (hb i₀ hi₀') (hb i hi)).surjective
  refine ⟨along o s (ε i₀) ξ, hb i₀ hi₀', fun t => ∑ i ∈ ρ.finsupport (Cover.proj ξ),
    ρ i (Cover.proj ξ) *
      ((along o s (ε i₀) ξ).coordChange (along o s (ε i) ξ) (Cover.proj ξ) t : ℝ),
    fun t => ?_, ?_, fun t t' ht => ?_, ?_, ?_⟩
  · unfold meanHeight
    rw [Trivialization.proj_symm_apply' _ (hb i₀ hi₀')]
    rfl
  · exact continuous_finsetSum _ fun i hi => continuous_const.mul (continuous_subtype_val.comp
      ((along o s (ε i₀) ξ).coordChangeHomeomorph _ (hb i₀ hi₀') (hb i hi)).continuous)
  · refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀', ?_⟩
    · exact mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 ((hmono i hi).monotone ht.le))
        (ρ.nonneg i _)
    · exact mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.2 (hmono i₀ hi₀' ht)) hi₀
  · refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨t, ht⟩ := hsurj i hi 0
    have h0 := le_antisymm (((hmono i hi).monotone (unitInterval.nonneg' : 0 ≤ t)).trans ht.le)
      unitInterval.nonneg'
    rw [h0]
    exact mul_zero _
  · rw [← ρ.sum_finsupport (mem_univ (Cover.proj ξ))]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨t, ht⟩ := hsurj i hi 1
    have h1 := le_antisymm unitInterval.le_one'
      (ht.symm.le.trans ((hmono i hi).monotone (unitInterval.le_one' : t ≤ 1)))
    rw [h1]
    exact mul_one _

/-- The mean height is continuous on the pull-back of the total space to the orientation cover. -/
theorem continuous_meanHeight (h : IsIBundleWithZeroSection I J p s)
    (hε : ∀ i, IsLevelled I J s (ε i)) (hρ : ρ.IsSubordinate fun i => (ε i).baseSet) :
    Continuous fun a : {a : Cover J F × W // Cover.proj a.1 = p a.2} =>
      meanHeight o s ε ρ a.1.1 a.1.2 := by
  have hsnd : Continuous fun a : {a : Cover J F × W // Cover.proj a.1 = p a.2} => a.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hp := h.continuous_proj.comp hsnd
  have hsum : (fun a : {a : Cover J F × W // Cover.proj a.1 = p a.2} =>
      meanHeight o s ε ρ a.1.1 a.1.2) = fun a =>
        ∑ᶠ i, ρ i (p a.1.2) • height (along o s (ε i) a.1.1) a.1.2 :=
    funext fun a => ρ.sum_finsupport_smul_eq_finsum
      fun i _ => height (along o s (ε i) a.1.1) a.1.2
  rw [hsum]
  refine continuous_finsum (fun i => continuous_iff_continuousAt.2 fun a => ?_)
    ((ρ.locallyFinite.preimage_continuous hp).subset fun i a ha => left_ne_zero_of_smul ha)
  by_cases ha : p a.1.2 ∈ tsupport (ρ i)
  · have hb : Cover.proj a.1.1 ∈ (ε i).baseSet := a.2 ▸ hρ i ha
    have hev := (continuous_fst.comp continuous_subtype_val).continuousAt (x := a).eventually
      (eventually_along_eq (o := o) h (hε i) hb)
    have hh : ContinuousAt (height (along o s (ε i) a.1.1)) a.1.2 :=
      (contMDiffAt_height (isLevelled_along (hε i) _)
        ((baseSet_along o s (ε i) a.1.1).symm ▸ hρ i ha)).continuousAt
    refine (((ρ i).continuous.comp hp).continuousAt.smul
      (ContinuousAt.comp (f := fun a => a.1.2) hh hsnd.continuousAt)).congr ?_
    filter_upwards [hev] with b hb
    exact congrArg (fun e => ρ i (p b.1.2) • height e b.1.2) hb.symm
  · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [hp.continuousAt.eventually ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds ha)]
      with b hb
    exact (smul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hb) _).symm

/-- **The orientable `I`-bundle over a manifold.**  The total space of an `I`-bundle, if it is
oriented, is homeomorphic over the base to the twisted `I`-bundle of the base, with the zero section
the level `1/2`. -/
theorem _root_.Manifold.IsIBundleWithZeroSection.exists_homeomorph_twistedIBundle
    [T2Space F] [ParacompactSpace F]
    (h : IsIBundleWithZeroSection I J p s) (o : Orientation I W) :
    ∃ Θ : W ≃ₜ TwistedIBundle J F, (∀ x, TwistedIBundle.proj (Θ x) = p x) ∧
      ∀ (ξ : Cover J F) (t : unitInterval), (t : ℝ) = 1 / 2 →
        Θ (s (Cover.proj ξ)) = TwistedIBundle.mk (ξ, t) := by
  choose ε hεb hε1 hε2 hε3 using id h
  have hε : ∀ y, IsLevelled I J s (ε y) := fun y => ⟨hε1 y, hε2 y, hε3 y⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun y => (ε y).baseSet) (fun y => (ε y).open_baseSet) fun y _ => mem_iUnion.2 ⟨y, hεb y⟩
  choose c hc using Cover.surjective_proj (I := J) (S := F)
  let m : Cover J F → W → unitInterval := fun ξ x =>
    ⟨meanHeight o s ε ρ ξ x, meanHeight_mem_Icc ξ x⟩
  let Θ : W → TwistedIBundle J F := fun x => mk (c (p x), m (c (p x)) x)
  have hΘ : ∀ (ξ : Cover J F) (x : W), Cover.proj ξ = p x → Θ x = mk (ξ, m ξ x) := by
    intro ξ x hx
    rcases Cover.eq_or_eq_deck_of_proj_eq ((hc _).trans hx.symm) with h1 | h1
    · simp only [Θ, h1]
    · have h2 : m (Cover.deck ξ) x = unitInterval.symm (m ξ x) :=
        Subtype.ext (meanHeight_deck h hε hρ hx)
      simp only [Θ, h1, h2]
      exact mk_flip (ξ, m ξ x)
  have hproj : ∀ x, proj (Θ x) = p x := fun x => hc (p x)
  have hcont : Continuous Θ := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    obtain ⟨σ, hσ, hpσ, -⟩ := Cover.exists_continuousOn_section (p x₀) (c (p x₀))
      (by rw [hc]; exact mem_chart_source H' _)
    have hσ' : ContinuousAt (fun x => σ (p x)) x₀ :=
      ContinuousAt.comp (g := σ) (hσ.continuousAt ((chartAt H' (p x₀)).open_source.mem_nhds
        (mem_chart_source H' _))) h.continuous_proj.continuousAt
    have hpull : ContinuousAt (fun x => (⟨(σ (p x), x), hpσ (p x)⟩ :
        {a : Cover J F × W // Cover.proj a.1 = p a.2})) x₀ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hσ'.prodMk continuousAt_id)
    have hm : ContinuousAt (fun x => m (σ (p x)) x) x₀ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2
        (ContinuousAt.comp (f := fun x => (⟨(σ (p x), x), hpσ (p x)⟩ :
          {a : Cover J F × W // Cover.proj a.1 = p a.2}))
          (continuous_meanHeight (o := o) h hε hρ).continuousAt hpull)
    have hΘσ : Θ = TwistedIBundle.mk ∘ fun x => (σ (p x), m (σ (p x)) x) :=
      funext fun x => hΘ _ x (hpσ _)
    rw [hΘσ]
    exact continuous_mk.continuousAt.comp (hσ'.prodMk hm)
  have hbij : Function.Bijective Θ := by
    refine ⟨fun x x' hxx' => ?_, fun q => ?_⟩
    · have hp : p x = p x' := by rw [← hproj, hxx', hproj]
      rw [hΘ _ x (hc _), hΘ _ x' ((hc _).trans hp), mk_eq_mk_iff] at hxx'
      have hm : meanHeight o s ε ρ (c (p x)) x' = meanHeight o s ε ρ (c (p x)) x := by
        rcases hxx' with h1 | h1
        · exact congrArg Subtype.val (Prod.ext_iff.1 h1).2
        · exact absurd (Prod.ext_iff.1 h1).1.symm (Cover.deck_ne _)
      obtain ⟨e, he, G, hG, -, hGm, -⟩ := exists_strictMono_meanHeight (o := o) h hε hρ (c (p x))
      rw [hc] at he hG
      have hx := e.symm_apply_mk_proj (e.mem_source.2 he)
      have hx' := e.symm_apply_mk_proj (x := x') (e.mem_source.2 (hp ▸ he))
      rw [← hp] at hx'
      rw [← hx, ← hx', hGm.injective ((hG _).symm.trans ((congrArg _ hx).trans
        (hm.symm.trans ((congrArg _ hx').symm.trans (hG _)))))]
    · obtain ⟨⟨ξ, t⟩, rfl⟩ := surjective_mk q
      obtain ⟨e, he, G, hG, hGc, -, hG0, hG1⟩ :=
        exists_strictMono_meanHeight (o := o) h hε hρ ξ
      obtain ⟨τ, hτ⟩ := mem_range_of_exists_le_of_exists_ge hGc ⟨0, hG0.trans_le t.2.1⟩
        ⟨1, t.2.2.trans_eq hG1.symm⟩
      refine ⟨e.toOpenPartialHomeomorph.symm (Cover.proj ξ, τ), ?_⟩
      rw [hΘ ξ _ (e.proj_symm_apply' he).symm]
      exact congrArg (fun t => mk (ξ, t)) (Subtype.ext ((hG τ).trans hτ))
  have hclosed : IsClosedMap Θ := by
    have hT : IsIBundle (proj : TwistedIBundle J F → F) := exists_trivialization
    have hW : IsIBundle p := fun y => ⟨ε y, hεb y⟩
    have : T2Space (TwistedIBundle J F) := hT.t2Space
    refine (isProperMap_of_comp_of_t2 hcont hT.continuous ?_).isClosedMap
    rw [show proj ∘ Θ = p from funext hproj]
    exact hW.isProperMap
  refine ⟨(Equiv.ofBijective Θ hbij).toHomeomorphOfContinuousClosed hcont hclosed, hproj,
    fun ξ t ht => ?_⟩
  refine (hΘ ξ _ (h.proj_section _).symm).trans (congrArg (fun t => mk (ξ, t)) (Subtype.ext ?_))
  exact (meanHeight_section h hε hρ ξ _).trans ht.symm

/-- **Products.**  The total space of an `I`-bundle, if it is oriented, is the product of the base
and the interval exactly when the base is orientable. -/
theorem _root_.Manifold.IsIBundleWithZeroSection.exists_homeomorph_prod_iff
    [T2Space F] [ParacompactSpace F] (h : IsIBundleWithZeroSection I J p s)
    (o : Orientation I W) :
    (∃ Φ : W ≃ₜ F × unitInterval, ∀ x, (Φ x).1 = p x) ↔ IsOrientableB J F := by
  obtain ⟨Θ, hΘ, -⟩ := h.exists_homeomorph_twistedIBundle o
  refine ⟨fun ⟨Φ, hΦ⟩ => ?_, fun ⟨o'⟩ => ?_⟩
  · exact isOrientable_of_homeomorph_prod (Θ.symm.trans Φ) fun q => by
      rw [← Θ.apply_symm_apply q, hΘ, Θ.apply_symm_apply]
      exact hΦ _
  · obtain ⟨φ, hφ⟩ := exists_homeomorph_prod o'
    exact ⟨Θ.trans φ, fun x => (hφ _).trans (hΘ x)⟩

end Manifold.OrientedIBundle
