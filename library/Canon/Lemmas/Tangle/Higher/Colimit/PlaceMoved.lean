import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMovedFrame
import Canon.Lemmas.Bordism.Higher.StrHomeomorph

/-!
# Moving a framed bordism into spare coordinates

A framed bordism embedded in `ℝ^r × ℝ^k` moves, at the time `moveTime c`, to given first
coordinates followed by its coordinates squashed twice, while its framing is composed with the
comparison along the path of frames of the point.  The moved graph depends only on the graph of
the bordism, and the move restricts along the maps of extended simplices.

## Main definitions and results

* `HigherTangle.Bridge.movedEntry`: the moved framed bordism.
* `HigherTangle.Bridge.mem_graphInf_movedEntry`: its graph.
* `HigherTangle.Bridge.graphInf_movedEntry_congr`,
  `HigherTangle.Bridge.graphInf_movedEntry_spatial`,
  `HigherTangle.Bridge.graphInf_movedEntry_zero`: independence of the representative,
  naturality in the simplex and the beginning.
-/

open Bundle ProjectionPath Filter Topology RangeProjection

open scoped ContDiff

namespace HigherTangle.Bridge

open HigherBord

variable {M M' k l l' q r r' : ℕ} {K : Fin k → ℕ}
  (σ : StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
    r k k K l)

/-- The time of the comparison of the frames. -/
noncomputable def moveInstant (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) : unitInterval :=
  ⟨moveTime c s, moveTime_mem c s⟩

/-- The moved first coordinates of a point. -/
noncomputable def entryHead (M q : ℕ) (c : Fin (l + 1) → ℝ) (ν : ℕ → ℝ) (x : Total r k l) :
    Fin M → ℝ :=
  mixFin q (moveTime c x.2.2) ν (squash ∘ squash) r M x.1

/-- The moved vector of a value of the framing. -/
noncomputable def entryMovedVec (M q : ℕ) (c : Fin (l + 1) → ℝ) (x : σ.M) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin M → ℝ) × (Fin k → ℝ) where
  toFun w :=
    (fun i => entryFrame σ M q (squash ∘ squash) (moveTime c x.1.2.2) x w
        (Sum.inr (Fin.castAdd k i)),
      fun j => entryFrame σ M q (squash ∘ squash) (moveTime c x.1.2.2) x w
        (Sum.inr (Fin.natAdd M j)))
  map_add' w w' := by
    simp only [map_add, PiLp.add_apply]
    rfl
  map_smul' a w := by
    simp only [map_smul, PiLp.smul_apply]
    rfl

/-- A moved vector pads to the moved frame. -/
theorem padVec_entryMovedVec (c : Fin (l + 1) → ℝ) (x : σ.M) (w : EuclideanSpace ℝ (Fin k)) :
    padVec M M k (entryMovedVec σ M q c x w) =
      entryFrame σ M q (squash ∘ squash) (moveTime c x.1.2.2) x w := by
  ext a
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | left i =>
    rw [padVec_castAdd, extendZero_val]
    rfl
  | right j =>
    rw [padVec_natAdd]
    rfl

/-- The last coordinates of a moved vector do not move. -/
theorem entryMovedVec_snd (c : Fin (l + 1) → ℝ) (x : σ.M) (w : EuclideanSpace ℝ (Fin k)) :
    (entryMovedVec σ M q c x w).2 = (entryVec σ x w).2 :=
  funext fun j => (shiftLin_natAdd _ j).trans (padVec_natAdd _ j)

/-- The first coordinates of a moved vector. -/
theorem entryMovedVec_fst (c : Fin (l + 1) → ℝ) (x : σ.M) (w : EuclideanSpace ℝ (Fin k))
    (i : Fin M) : (entryMovedVec σ M q c x w).1 i =
      (1 - moveTime c x.1.2.2) * extendZero r (entryVec σ x w).1 i + moveTime c x.1.2.2 *
        (if (i : ℕ) < q then 0 else deriv (squash ∘ squash) (extendZero r x.1.1 (i - q)) *
          extendZero r (entryVec σ x w).1 (i - q)) :=
  shiftLin_padVec_castAdd _ _ _ i

/-- The moved vector as a sequence. -/
theorem extendZero_entryMovedVec (hM : q + r ≤ M) (c : Fin (l + 1) → ℝ) (x : σ.M)
    (w : EuclideanSpace ℝ (Fin k)) (i : ℕ) :
    extendZero M (entryMovedVec σ M q c x w).1 i =
      (1 - moveTime c x.1.2.2) * extendZero r (entryVec σ x w).1 i + moveTime c x.1.2.2 *
        (if i < q then 0 else deriv (squash ∘ squash) (extendZero r x.1.1 (i - q)) *
          extendZero r (entryVec σ x w).1 (i - q)) := by
  by_cases hi : i < M
  · exact (dif_pos hi).trans (entryMovedVec_fst σ c x w ⟨i, hi⟩)
  · simp [extendZero_of_le _ (not_lt.1 hi), extendZero_of_le _ (show r ≤ i by omega),
      extendZero_of_le _ (show r ≤ i - q by omega)]

/-- The values of the inverse of the framing are vertical. -/
theorem entryVec_mem (x : σ.M) (w : EuclideanSpace ℝ (Fin k)) :
    entryVec σ x w ∈ verticalSpace σ.M x.1 :=
  ((σ.triv x).symm w).2

/-- A vertical vector is a value of the inverse of the framing. -/
theorem exists_entryVec_eq (x : σ.M) {v : (Fin r → ℝ) × (Fin k → ℝ)}
    (hv : v ∈ verticalSpace σ.M x.1) : ∃ w, entryVec σ x w = v :=
  ⟨σ.triv x ⟨v, hv⟩, congrArg Subtype.val ((σ.triv x).symm_apply_apply ⟨v, hv⟩)⟩

variable (c : Fin (l + 1) → ℝ) (ν : ℕ → ℝ) (hM : q + r ≤ M)

/-- Near every point the move is a smooth map with injective derivative in the first
coordinates, whose derivative is the moved vector. -/
theorem exists_entryHead_local (hM : q + r ≤ M) {x : Total r k l} :
    ∃ G : Ambient r k l → Fin M → ℝ, ContDiff ℝ ∞ G ∧
      (∀ u, fderiv ℝ G x.toAmbient (u, 0, 0) = 0 → u = 0) ∧
      (∀ᶠ z in 𝓝[σ.M] x, entryHead M q c ν z = G z.toAmbient) ∧
      ∀ (hx : x ∈ σ.M) w, fderiv ℝ G x.toAmbient
        ((entryVec σ ⟨x, hx⟩ w).1, (entryVec σ ⟨x, hx⟩ w).2, 0) =
          (entryMovedVec σ M q c ⟨x, hx⟩ w).1 := by
  obtain ⟨τ, hτ, hτs⟩ := isSmooth_moveTime c
  have hφ : ContDiff ℝ ∞ (squash ∘ squash) := contDiff_squash.comp contDiff_squash
  have hν : ∀ i, ContDiff ℝ ∞ fun _ : Fin (l + 1) → ℝ => ν i := fun i => contDiff_const
  refine ⟨fun e => mixFin q (τ e.2.2) ν (squash ∘ squash) r M e.1,
    contDiff_mixFin (ν := fun _ => ν) hτ hν hφ, fun u hu =>
      mixFin_fderiv_eq_zero (ν := fun _ => ν) hM hτ hν hφ deriv_squash_squash_pos x.toAmbient
        (by change τ x.2.2.1 ∈ _; rw [hτs]; exact moveTime_mem c _) u hu,
    Eventually.of_forall fun z => ?_, fun hx w => funext fun i => ?_⟩
  · simp only [entryHead, Total.toAmbient, hτs]
  · rw [mixFin_fderiv_apply (ν := fun _ => ν) hτ hν hφ x.toAmbient _ _ i, entryMovedVec_fst]
    simp only [Total.toAmbient, hτs]

/-- The move is injective on the bordism. -/
theorem injOn_entryHead (hM : q + r ≤ M) :
    Set.InjOn (fun x : Total r k l => ((entryHead M q c ν x, x.2) : Total M k l)) σ.M := by
  intro x _ x' _ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [entryHead] at h1 h2
  rw [h2] at h1
  exact Prod.ext
    (eq_of_mixFin_eq hM (moveTime_mem c _) strictMono_squash_squash squash_squash_zero h1) h2

/-- The moved points form a family. -/
theorem isFamily_entryHead (hM : q + r ≤ M) :
    IsFamily k σ.I ((fun x : Total r k l => ((entryHead M q c ν x, x.2) : Total M k l)) '' σ.M) :=
  σ.toPBordSimplex.isFamily.image (entryHead M q c ν)
    (fun x _ => by
      obtain ⟨G, h1, h2, h3, -⟩ := exists_entryHead_local σ c ν hM (x := x)
      exact ⟨G, h1, h2, h3⟩)
    (injOn_entryHead σ c ν hM)

/-- The moved points are bounded. -/
theorem isBounded_entryHead :
    Bornology.IsBounded (Prod.fst ''
      ((fun x : Total r k l => ((entryHead M q c ν x, x.2) : Total M k l)) '' σ.M)) := by
  obtain ⟨R, hR⟩ := σ.isBounded.exists_norm_le
  refine (Metric.isBounded_closedBall (x := (0 : Fin M → ℝ))
    (r := |R| + (∑ i ∈ Finset.range q, |ν i|) + 1)).subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hS : 0 ≤ ∑ i ∈ Finset.range q, |ν i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hR0 : 0 ≤ |R| := abs_nonneg R
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨t0, t1⟩ := moveTime_mem c x.2.2
  have hv : |extendZero r x.1 i| ≤ |R| := by
    by_cases hi : (i : ℕ) < r
    · rw [show extendZero r x.1 i = x.1 ⟨i, hi⟩ from dif_pos hi]
      exact ((norm_le_pi_norm x.1 ⟨i, hi⟩).trans (hR _ ⟨x, hx, rfl⟩)).trans (le_abs_self R)
    · rw [extendZero_of_le _ (not_lt.1 hi), abs_zero]
      exact hR0
  have hz : |if (i : ℕ) < q then ν i else (squash ∘ squash) (extendZero r x.1 (i - q))| ≤
      (∑ i ∈ Finset.range q, |ν i|) + 1 := by
    split_ifs with hi
    · have h1 := Finset.single_le_sum (f := fun j => |ν j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 hi)
      linarith
    · have := abs_le_of_sq_le_sq (show squash (squash (extendZero r x.1 (i - q))) ^ 2 ≤ 1 ^ 2 by
        rw [one_pow]; exact (squash_sq_lt_one _).le) zero_le_one
      simp only [Function.comp_apply]
      linarith [abs_le.1 this |>.1, abs_le.2 (abs_le.1 this)]
  change |(1 - moveTime c x.2.2) * _ + moveTime c x.2.2 * _| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (sub_nonneg.2 t1)]
  nlinarith [mul_le_mul_of_nonneg_left hv (sub_nonneg.2 t1), mul_le_mul_of_nonneg_left hz t0,
    mul_nonneg t0 hR0, mul_nonneg (sub_nonneg.2 t1) (add_nonneg hS zero_le_one)]

/-- The moved bordism without its framing. -/
noncomputable def entryBord (hM : q + r ≤ M) : PBordSimplex M k k K l :=
  (isFamily_entryHead σ c ν hM).toPBord (isBounded_entryHead σ c ν)

/-- The moved point of a point. -/
noncomputable def entryImage (hM : q + r ≤ M) (x : σ.M) : (entryBord σ c ν hM).M :=
  ⟨(entryHead M q c ν x.1, x.1.2), x.1, x.2, rfl⟩

/-- The point under a moved point. -/
noncomputable def entrySource (hM : q + r ≤ M) (y : (entryBord σ c ν hM).M) : σ.M :=
  ⟨y.2.choose, y.2.choose_spec.1⟩

/-- The point under a moved point moves to it. -/
theorem entryImage_entrySource (hM : q + r ≤ M) (y : (entryBord σ c ν hM).M) :
    entryImage σ c ν hM (entrySource σ c ν hM y) = y :=
  Subtype.ext y.2.choose_spec.2

/-- The point under the moved point of a point is that point. -/
theorem entrySource_entryImage (hM : q + r ≤ M) (x : σ.M) :
    entrySource σ c ν hM (entryImage σ c ν hM x) = x :=
  Subtype.ext (injOn_entryHead σ c ν hM (entrySource σ c ν hM _).2 x.2
    (entryImage σ c ν hM x).2.choose_spec.2)

/-- The point under a moved point depends continuously on it. -/
theorem continuous_entrySource (hM : q + r ≤ M) : Continuous (entrySource σ c ν hM) := by
  refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun y => ?_)
  intro W hW
  have h := σ.toPBordSimplex.isFamily.eventually_mem_image_move (entryHead M q c ν)
    (fun x _ => by
      obtain ⟨G, h1, h2, h3, -⟩ := exists_entryHead_local σ c ν hM (x := x)
      exact ⟨G, h1, h2, h3⟩)
    (injOn_entryHead σ c ν hM) (entrySource σ c ν hM y).2 hW
  rw [show ((entryHead M q c ν (entrySource σ c ν hM y).1, (entrySource σ c ν hM y).1.2) :
    Total M k l) = y.1 from congrArg Subtype.val (entryImage_entrySource σ c ν hM y)] at h
  rw [mem_map]
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds h] with z hz
  obtain ⟨x, ⟨hx, hxW⟩, hxz⟩ := hz z.2
  rw [Set.mem_preimage, Function.comp_apply,
    ← Subtype.ext (a1 := entryImage σ c ν hM ⟨x, hx⟩) hxz, entrySource_entryImage]
  exact hxW

/-- The moved vectors are the vertical vectors at the moved point. -/
theorem mem_verticalSpace_entryBord (hM : q + r ≤ M) (x : σ.M)
    (u : (Fin M → ℝ) × (Fin k → ℝ)) :
    u ∈ verticalSpace (entryBord σ c ν hM).M (entryImage σ c ν hM x).1 ↔
      ∃ w, entryMovedVec σ M q c x w = u := by
  obtain ⟨G, hG, hGinj, heq, hd⟩ := exists_entryHead_local σ c ν hM (x := x.1)
  refine (σ.toPBordSimplex.isFamily.verticalSpace_image (entryHead M q c ν)
    (fun x _ => by
      obtain ⟨G, h1, h2, h3, -⟩ := exists_entryHead_local σ c ν hM (x := x)
      exact ⟨G, h1, h2, h3⟩)
    (injOn_entryHead σ c ν hM) x.2 hG hGinj heq u).trans ?_
  constructor
  · rintro ⟨v, hv, h1, h2⟩
    obtain ⟨w, rfl⟩ := exists_entryVec_eq σ x hv
    exact ⟨w, Prod.ext ((hd x.2 w).symm.trans h1) ((entryMovedVec_snd σ c x w).trans h2)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, entryVec_mem σ x w, hd x.2 w, (entryMovedVec_snd σ c x w).symm⟩

/-- The moved framing on all vectors at a point: read in the moved frame, then compared along the
path. -/
noncomputable def entryReading (hkq : k ≤ q) (hM : q + r ≤ M) (x : σ.M) :
    ((Fin M → ℝ) × (Fin k → ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (frameTransport (entryPath σ hkq (le_of_add_le_left hM) x) (moveInstant c x.1.2.2)).comp
    ((leftInv (entryFrame σ M q (squash ∘ squash) (moveTime c x.1.2.2) x)).comp (padVec M M k))

/-- The moved framing on a moved vector. -/
theorem entryReading_entryMovedVec (hkq : k ≤ q) (hM : q + r ≤ M) (x : σ.M)
    (w : EuclideanSpace ℝ (Fin k)) :
    entryReading σ c hkq hM x (entryMovedVec σ M q c x w) =
      frameTransport (entryPath σ hkq (le_of_add_le_left hM) x) (moveInstant c x.1.2.2) w := by
  rw [entryReading, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    padVec_entryMovedVec,
    leftInv_apply (injective_entryFrame σ hM deriv_squash_squash_pos (moveTime_mem c _) x)]

/-- The comparison along the path at a point is continuous and injective. -/
theorem injective_entryTransport (hkq : k ≤ q) (hM : q + r ≤ M) (x : σ.M) (τ : unitInterval) :
    Function.Injective (frameTransport (entryPath σ hkq (le_of_add_le_left hM) x) τ) :=
  injective_frameTransport
    ((continuous_entryPath σ hkq _).comp (continuous_const.prodMk continuous_id))
    (injective_entryPath σ hkq hM x) τ

/-- The moved framing is continuous. -/
theorem continuous_entryReading (hkq : k ≤ q) (hM : q + r ≤ M) :
    Continuous (entryReading σ c hkq hM) := by
  have ht : Continuous fun x : σ.M => moveTime c x.1.2.2 := by
    obtain ⟨τ, hτ, hτs⟩ := isSmooth_moveTime c
    exact (hτ.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtype_val)))).congr fun x => hτs _
  exact ((continuous_frameTransport (continuous_entryPath σ hkq (le_of_add_le_left hM))
    (injective_entryPath σ hkq hM)).comp (continuous_id.prodMk (ht.subtype_mk _))).clm_comp
      ((continuous_leftInv (continuous_entryFrame σ (contDiff_squash.comp contDiff_squash) ht)
        fun x => injective_entryFrame σ hM deriv_squash_squash_pos (moveTime_mem c _) x).clm_comp
          continuous_const)

/-- The moved framing is injective on vertical vectors. -/
theorem injective_entryReading (hkq : k ≤ q) (hM : q + r ≤ M) (y : (entryBord σ c ν hM).M) :
    Function.Injective ((entryReading σ c hkq hM (entrySource σ c ν hM y)).toLinearMap.domRestrict
      (verticalSpace (entryBord σ c ν hM).M y.1)) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨u, hu⟩ h => Subtype.ext ?_
  rw [← congrArg Subtype.val (entryImage_entrySource σ c ν hM y),
    mem_verticalSpace_entryBord σ c ν hM] at hu
  obtain ⟨w, rfl⟩ := hu
  have h' := (entryReading_entryMovedVec σ c hkq hM _ w).symm.trans h
  obtain rfl := (injective_iff_map_eq_zero _).1 (injective_entryTransport σ hkq hM _ _) w h'
  exact map_zero _

/-- **The moved framed bordism.** -/
noncomputable def movedEntry (hkq : k ≤ q) (hM : q + r ≤ M) :
    StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
      M k k K l :=
  StrSimplex.ofContinuous (entryBord σ c ν hM) (fun _ => PUnit.unit) continuous_const
    (fun y => LinearMap.linearEquivOfInjective
      ((entryReading σ c hkq hM (entrySource σ c ν hM y)).toLinearMap.domRestrict
        (verticalSpace (entryBord σ c ν hM).M y.1))
      (injective_entryReading σ c ν hkq hM y)
      (((entryBord σ c ν hM).finrank_verticalSpace y.2).trans finrank_euclideanSpace_fin.symm))
    (by
      refine ((FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) PUnit.unit).comp
          (((continuous_entryReading σ c hkq hM).comp ((continuous_entrySource σ c ν hM).comp
            (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
              fun p : verticalBundle (entryBord σ c ν hM).M => p.2.1))).clm_apply
            (continuous_snd.comp continuous_subtype_val))).congr fun p => ?_
      refine congrArg (TotalSpace.mk' _ PUnit.unit) ?_
      rw [LinearMap.linearEquivOfInjective_apply]
      rfl)

/-- The image in the graph space of a point and a value of the framing. -/
noncomputable def movedGraphPoint (hkq : k ≤ q) (hM : q + r ≤ M) (x : σ.M)
    (w : EuclideanSpace ℝ (Fin k)) :
    GraphInf (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l :=
  (((mix q (moveTime c x.1.2.2) ν (squash ∘ squash) (extendZero r x.1.1), x.1.2),
      (extendZero M (entryMovedVec σ M q c x w).1, (entryVec σ x w).2)),
    TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) PUnit.unit
      (frameTransport (entryPath σ hkq (le_of_add_le_left hM) x) (moveInstant c x.1.2.2) w))

/-- **The graph of the moved bordism.** -/
theorem mem_graphInf_movedEntry (hkq : k ≤ q) (hM : q + r ≤ M)
    {z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l} :
    z ∈ (movedEntry σ c ν hkq hM).graphInf ↔ ∃ x w, movedGraphPoint σ c ν hkq hM x w = z := by
  have key : ∀ x w, ∀ hq : ((entryImage σ c ν hM x).1, entryMovedVec σ M q c x w) ∈
      verticalBundle (movedEntry σ c ν hkq hM).M,
      movedGraphPoint σ c ν hkq hM x w =
        (((entryImage σ c ν hM x).1.toInf, (extendZero M (entryMovedVec σ M q c x w).1,
          (entryMovedVec σ M q c x w).2)),
          (movedEntry σ c ν hkq hM).total ⟨_, hq⟩) := fun x w hq => by
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl (entryMovedVec_snd σ c x w).symm))
      (congrArg (TotalSpace.mk' _ PUnit.unit) ?_)
    · exact (extendZero_mixFin hM _ ν squash_squash_zero x.1.1).symm
    · refine Eq.trans ?_ (LinearMap.linearEquivOfInjective_apply
        (injective_entryReading σ c ν hkq hM (entryImage σ c ν hM x))
        (((entryBord σ c ν hM).finrank_verticalSpace (entryImage σ c ν hM x).2).trans
          finrank_euclideanSpace_fin.symm) ⟨_, hq.2⟩).symm
      change _ = entryReading σ c hkq hM (entrySource σ c ν hM (entryImage σ c ν hM x))
        (entryMovedVec σ M q c x w)
      rw [entrySource_entryImage, entryReading_entryMovedVec]
  constructor
  · rintro ⟨⟨⟨y, u⟩, hy, hu⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := id hy
    obtain ⟨w, hw⟩ := (mem_verticalSpace_entryBord σ c ν hM ⟨x, hx⟩ u).1 hu
    subst hw
    exact ⟨⟨x, hx⟩, w, key ⟨x, hx⟩ w ⟨hy, hu⟩⟩
  · rintro ⟨x, w, rfl⟩
    have hq : ((entryImage σ c ν hM x).1, entryMovedVec σ M q c x w) ∈
        verticalBundle (movedEntry σ c ν hkq hM).M :=
      ⟨(entryImage σ c ν hM x).2, (mem_verticalSpace_entryBord σ c ν hM x _).2 ⟨w, rfl⟩⟩
    exact ⟨⟨_, hq⟩, (key x w hq).symm⟩

variable {σ}
  {σ' : StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
    r' k k K l'}

/-- The data of the moved graph at two points with the same coordinates, values of the framings
and time agree. -/
theorem movedGraphPoint_data_congr (hkq : k ≤ q) (hM : q + r ≤ M) (hM' : q + r' ≤ M')
    {c' : Fin (l' + 1) → ℝ} {ν' : ℕ → ℝ} (hν : ∀ i < q, ν i = ν' i) {x : σ.M} {x' : σ'.M}
    (ht : moveTime c x.1.2.2 = moveTime c' x'.1.2.2)
    (hx : extendZero r x.1.1 = extendZero r' x'.1.1)
    (hu : ∀ w, extendZero r (entryVec σ x w).1 = extendZero r' (entryVec σ' x' w).1 ∧
      (entryVec σ x w).2 = (entryVec σ' x' w).2) (w : EuclideanSpace ℝ (Fin k)) :
    (movedGraphPoint σ c ν hkq hM x w).1.1.1 = (movedGraphPoint σ' c' ν' hkq hM' x' w).1.1.1 ∧
      (movedGraphPoint σ c ν hkq hM x w).1.2 = (movedGraphPoint σ' c' ν' hkq hM' x' w).1.2 ∧
      (movedGraphPoint σ c ν hkq hM x w).2 = (movedGraphPoint σ' c' ν' hkq hM' x' w).2 := by
  refine ⟨funext fun i => ?_, Prod.ext (funext fun i => ?_) (hu w).2, ?_⟩
  · simp only [movedGraphPoint, mix, ht, hx]
    split_ifs with hi
    · rw [hν i hi]
    · rfl
  · change extendZero M (entryMovedVec σ M q c x w).1 i =
      extendZero M' (entryMovedVec σ' M' q c' x' w).1 i
    rw [extendZero_entryMovedVec σ hM, extendZero_entryMovedVec σ' hM', ht, hx, (hu w).1]
  · refine congrArg (TotalSpace.mk' _ PUnit.unit) (DFunLike.congr_fun ?_ w)
    have hi : moveInstant c x.1.2.2 = moveInstant c' x'.1.2.2 := Subtype.ext ht
    have h₁ := frameTransport_entryPath_congr (σ := σ) (σ' := σ') (x := x) (x' := x') (M := M)
      (M' := max M M') (le_max_left M M') hkq hM hx hu (moveInstant c x.1.2.2)
    have h₂ := frameTransport_entryPath_congr (σ := σ') (σ' := σ') (x := x') (x' := x') (M := M')
      (M' := max M M') (le_max_right M M') hkq hM' rfl (fun _ => ⟨rfl, rfl⟩)
      (moveInstant c' x'.1.2.2)
    rw [← hi] at h₂
    change frameTransport _ (moveInstant c x.1.2.2) = frameTransport _ (moveInstant c' x'.1.2.2)
    rw [← hi]
    exact h₁.symm.trans h₂

omit σ' in
/-- Points of two bordisms with the same graph correspond, with the same values of the
framings. -/
theorem exists_entry_of_graphInf_eq
    {τ : StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
      r' k k K l} (h : σ.graphInf = τ.graphInf) (x : σ.M) :
    ∃ x' : τ.M, x'.1.2 = x.1.2 ∧ extendZero r x.1.1 = extendZero r' x'.1.1 ∧
      ∀ w, extendZero r (entryVec σ x w).1 = extendZero r' (entryVec τ x' w).1 ∧
        (entryVec σ x w).2 = (entryVec τ x' w).2 := by
  have key : ∀ w, ∃ x' : τ.M, x'.1.toInf = x.1.toInf ∧
      extendZero r (entryVec σ x w).1 = extendZero r' (entryVec τ x' w).1 ∧
        (entryVec σ x w).2 = (entryVec τ x' w).2 := fun w => by
    obtain ⟨⟨⟨y, u⟩, hy, hu⟩, he⟩ := (Set.ext_iff.1 h
      ((x.1.toInf, (extendZero r (entryVec σ x w).1, (entryVec σ x w).2)),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) PUnit.unit w)).1
      ⟨⟨(x.1, entryVec σ x w), x.2, entryVec_mem σ x w⟩,
        Prod.ext rfl (congrArg (TotalSpace.mk' _ PUnit.unit) ((σ.triv x).apply_symm_apply w))⟩
    have hw : τ.triv ⟨y, hy⟩ ⟨u, hu⟩ = w :=
      TotalSpace.mk_inj.1 (congrArg (fun z => z.2) he)
    have hu' : entryVec τ ⟨y, hy⟩ w = u :=
      congrArg Subtype.val ((LinearEquiv.symm_apply_eq (τ.triv ⟨y, hy⟩)).2 hw.symm)
    refine ⟨⟨y, hy⟩, congrArg (fun z => z.1.1) he, ?_, ?_⟩
    · rw [hu']
      exact (congrArg (fun z => z.1.2.1) he).symm
    · rw [hu']
      exact (congrArg (fun z => z.1.2.2) he).symm
  obtain ⟨x', hx', -⟩ := key 0
  refine ⟨x', congrArg Prod.snd hx', (congrArg Prod.fst hx').symm, fun w => ?_⟩
  obtain ⟨x'', hx'', h''⟩ := key w
  rwa [show x' = x'' from Subtype.ext (Total.toInf_injective (hx'.trans hx''.symm))]

omit σ' in
/-- **The moved graph depends only on the graph.** -/
theorem graphInf_movedEntry_congr
    {τ : StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
      r' k k K l} (h : σ.graphInf = τ.graphInf) (hkq : k ≤ q) (hM : q + r ≤ M)
    (hM' : q + r' ≤ M') {ν' : ℕ → ℝ} (hν : ∀ i < q, ν i = ν' i) :
    (movedEntry σ c ν hkq hM).graphInf = (movedEntry τ c ν' hkq hM').graphInf := by
  ext z
  rw [mem_graphInf_movedEntry, mem_graphInf_movedEntry]
  constructor
  · rintro ⟨x, w, rfl⟩
    obtain ⟨x', h2, hx, hu⟩ := exists_entry_of_graphInf_eq h x
    obtain ⟨e1, e2, e3⟩ := movedGraphPoint_data_congr c ν hkq hM hM' (c' := c) hν
      (by rw [h2]) hx hu w
    exact ⟨x', w, Prod.ext (Prod.ext (Prod.ext e1.symm h2) e2.symm) e3.symm⟩
  · rintro ⟨x, w, rfl⟩
    obtain ⟨x', h2, hx, hu⟩ := exists_entry_of_graphInf_eq h.symm x
    obtain ⟨e1, e2, e3⟩ := movedGraphPoint_data_congr c ν' hkq hM' hM (c' := c)
      (fun i hi => (hν i hi).symm) (by rw [h2]) hx hu w
    exact ⟨x', w, Prod.ext (Prod.ext (Prod.ext e1.symm h2) e2.symm) e3.symm⟩

/-- **The move restricts along the maps of extended simplices.** -/
theorem graphInf_movedEntry_spatial (f : Fin (l' + 1) → Fin (l + 1)) (hkq : k ≤ q)
    (hM : q + r ≤ M) :
    (movedEntry (σ.spatial f) (c ∘ f) ν hkq hM).graphInf =
      GraphInf.map f ⁻¹' (movedEntry σ c ν hkq hM).graphInf := by
  ext z
  rw [Set.mem_preimage, mem_graphInf_movedEntry, mem_graphInf_movedEntry]
  constructor
  · rintro ⟨x, w, rfl⟩
    obtain ⟨e1, e2, e3⟩ := movedGraphPoint_data_congr (σ := σ) (σ' := σ.spatial f) c ν hkq hM hM
      (c' := c ∘ f) (fun _ _ => rfl) (x := ⟨Total.map f x.1, x.2⟩) (x' := x)
      (moveTime_map c f x.1.2.2) rfl (fun w => ⟨rfl, rfl⟩) w
    exact ⟨⟨Total.map f x.1, x.2⟩, w, Prod.ext (Prod.ext (Prod.ext e1 rfl) e2) e3⟩
  · rintro ⟨x, w, he⟩
    obtain ⟨⟨⟨v, p, s⟩, a⟩, e⟩ := z
    have hp : x.1.2 = (p, ExtSimplex.map f s) := congrArg (fun y => y.1.1.2) he
    have hm : Total.map f (x.1.1, p, s) = x.1 := Prod.ext rfl hp.symm
    have hy : (x.1.1, p, s) ∈ (σ.spatial f).M := by
      change Total.map f (x.1.1, p, s) ∈ σ.M
      rw [hm]
      exact x.2
    have hsub : (⟨Total.map f (x.1.1, p, s), hy⟩ : σ.M) = x := Subtype.ext hm
    obtain ⟨e1, e2, e3⟩ := movedGraphPoint_data_congr (σ := σ) (σ' := σ.spatial f) c ν hkq hM hM
      (c' := c ∘ f) (fun _ _ => rfl) (x := ⟨Total.map f (x.1.1, p, s), hy⟩)
      (x' := ⟨(x.1.1, p, s), hy⟩) (moveTime_map c f s) rfl (fun w => ⟨rfl, rfl⟩) w
    rw [hsub] at e1 e2 e3
    exact ⟨⟨(x.1.1, p, s), hy⟩, w, Prod.ext (Prod.ext (Prod.ext
      (e1.symm.trans (congrArg (fun y => y.1.1.1) he)) rfl)
      (e2.symm.trans (congrArg (fun y => y.1.2) he))) (e3.symm.trans (congrArg Prod.snd he :))⟩

/-- **At the beginning nothing has moved.** -/
theorem graphInf_movedEntry_zero (hkq : k ≤ q) (hM : q + r ≤ M) (hc : ∀ j, c j = 0) :
    (movedEntry σ c ν hkq hM).graphInf = σ.graphInf := by
  have key : ∀ x w, movedGraphPoint σ c ν hkq hM x w =
      ((x.1.toInf, (extendZero r (entryVec σ x w).1, (entryVec σ x w).2)),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) PUnit.unit w) := fun x w => by
    have ht : moveTime c x.1.2.2 = 0 := (moveTime_frameTime_of_zero _ hc).1
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext (funext fun i => ?_) rfl))
      (congrArg (TotalSpace.mk' _ PUnit.unit) ?_)
    · simp only [movedGraphPoint, ht, mix_zero]
      rfl
    · change extendZero M _ i = _
      rw [extendZero_entryMovedVec σ hM, ht]
      simp
    · change frameTransport _ (moveInstant c x.1.2.2) w = w
      rw [show moveInstant c x.1.2.2 = 0 from Subtype.ext ht,
        frameTransport_zero (injective_entryPath σ hkq hM x)]
      rfl
  ext z
  rw [mem_graphInf_movedEntry]
  constructor
  · rintro ⟨x, w, rfl⟩
    refine ⟨⟨(x.1, entryVec σ x w), x.2, entryVec_mem σ x w⟩, Eq.trans ?_ (key x w).symm⟩
    refine Prod.ext rfl ?_
    exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) PUnit.unit)
      ((σ.triv x).apply_symm_apply w)
  · rintro ⟨⟨⟨x, u⟩, hx, hu⟩, rfl⟩
    refine ⟨⟨x, hx⟩, σ.triv ⟨x, hx⟩ ⟨u, hu⟩, (key _ _).trans (Prod.ext (Prod.ext rfl ?_) rfl)⟩
    rw [show entryVec σ ⟨x, hx⟩ (σ.triv ⟨x, hx⟩ ⟨u, hu⟩) = u from
      congrArg Subtype.val ((σ.triv ⟨x, hx⟩).symm_apply_apply ⟨u, hu⟩)]

end HigherTangle.Bridge
