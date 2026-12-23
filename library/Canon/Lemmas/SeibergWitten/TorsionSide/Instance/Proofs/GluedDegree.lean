/-
The degree of a glued field on an included piece.
-/
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.TupleClass
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ExteriorStep

/-!
# The degree of a glued field on a piece

A glued field read on an included piece, not pushed, and horizontal on its ends, has the degree of
the field of the piece from which it is glued.  The degree is that on the part below height one
half, where the frame of the necks, pulled back, has the plane of the datum near the boundary, and
the push carries the piece into this part with the directions of the glued field.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.IsGluedField.degree_eq_of_pullback`: the degree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Manifold VectorField AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The direction in a pulled back frame is that of the image in the frame. -/
private theorem direction_mpullback {X Y : Type*} [TopologicalSpace X] [ChartedSpace E3 X]
    [IsManifold (𝓡 3) ∞ X] [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : X) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) E3 ∞ e univ) {ψ : Y → X}
    (hbij : ∀ z, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ z))
    (hf : IsLocalFrameOn (𝓡 3) E3 ∞ (fun i => mpullback (𝓡 3) (𝓡 3) ψ (e i)) univ)
    {w : (z : Y) → TangentSpace (𝓡 3) z} {v : (x : X) → TangentSpace (𝓡 3) x} {z : Y} {c : ℝ}
    (hc : 0 < c) (hw : (mfderiv (𝓡 3) (𝓡 3) ψ z (w z) : E3) = c • (v (ψ z) : E3)) :
    direction hf w z = direction he v (ψ z) := by
  refine direction_eq_of_coeff_eq_mul he hf hc fun i => ?_
  set L := mfderiv (𝓡 3) (𝓡 3) ψ z with hL
  have h1 : (L (w z) : E3) = ∑ l, hf.coeff l z (w z) • (e l (ψ z) : E3) := by
    conv_lhs => rw [hf.coeff_sum_eq w (mem_univ z)]
    refine (map_sum L _ _).trans (Finset.sum_congr rfl fun l _ => (map_smul L _ _).trans ?_)
    exact congrArg (fun t : E3 => hf.coeff l z (w z) • t)
      (mfderiv_mpullback_of_bijective (hbij z) (e l))
  have h2 := congrArg (he.coeff i (ψ z)) (hw.symm.trans h1)
  rw [he.coeff_sum_smul (mem_univ _) _ i] at h2
  rw [← h2]
  exact map_smul _ _ _

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- An end below height one lies in the collar of its seam, its coordinate up to a sign that
across. -/
theorem exists_incl_endMap_seam (h : C.IsMatched d r) (a : ι) (i : Fin (P a).numEnds) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ y ∈ slab 1,
      C.incl a ((P a).endMap i ((d a).endCoord i) y) ∈ C.seamRegion d 1 ∧
      C.seamHeight d (C.incl a ((P a).endMap i ((d a).endCoord i) y)) = c * y 2 := by
  suffices H : ∀ σ : Σ a, Fin (P a).numEnds, ∀ s, C.side s = σ → ∃ c : ℝ, c ≠ 0 ∧
      ∀ y ∈ slab 1, C.incl σ.1 ((P _).endMap σ.2 ((d _).endCoord σ.2) y) ∈ C.seamRegion d 1 ∧
        C.seamHeight d (C.incl σ.1 ((P _).endMap σ.2 ((d _).endCoord σ.2) y)) = c * y 2 from
    H ⟨a, i⟩ _ (C.side.apply_symm_apply _)
  rintro σ ⟨k, c⟩ rfl
  cases c
  · refine ⟨1, one_ne_zero, fun y hy => ?_⟩
    show C.seamCollar d k y ∈ _ ∧ C.seamHeight d (C.seamCollar d k y) = _
    exact ⟨mem_iUnion.2 ⟨k, mem_image_of_mem _ hy⟩, by rw [h.seamHeight_seamCollar k hy, one_mul]⟩
  · refine ⟨-1, by norm_num, fun y hy => ?_⟩
    have hy' : seamFlip y ∈ slab 1 := by simpa [mem_slab, seamFlip] using hy
    show C.sideMap d (k, true) y ∈ _ ∧ C.seamHeight d (C.sideMap d (k, true) y) = _
    rw [← seamFlip_seamFlip y, ← h.seamCollar_eq_sideMap_true k (seamFlip y),
      h.seamHeight_seamCollar k hy', seamFlip_seamFlip]
    exact ⟨mem_iUnion.2 ⟨k, mem_image_of_mem _ hy'⟩, by simp [seamFlip]⟩

/-- Below height one of an end the pulled back frame of the necks has the plane of the datum. -/
theorem coeff_two_incl_eq_zero (N : C.Neck d) (h : C.IsMatched d r) (a : ι) {x : (P a).carrier}
    (hx0 : 0 < (d a).exhaustion x) (hx1 : (d a).exhaustion x < 1) {k : Fin 3} (hk : k ≠ 2)
    {X : TangentSpace (𝓡 3) x}
    (hX : (mfderiv (𝓡 3) (𝓡 3) (C.incl a) x X : E3) = (N.frame k (C.incl a x) : E3)) :
    (d a).isFrame.coeff 2 x X = 0 := by
  obtain ⟨i, p, hp, hpx⟩ := ((d a).exhaustion_pos_iff x).1 hx0
  obtain ⟨c, hc, hy⟩ := exists_incl_endMap_seam h a i
  rw [← hpx, (d a).exhaustion_torusEnd i p hp] at hx1
  have hpt : ∀ q : Torus × ℝ, 0 < q.2 → q.2 < 1 →
      C.incl a ((P a).torusEnd i q) ∈ C.seamRegion d 1 ∧
        C.seamHeight d (C.incl a ((P a).torusEnd i q)) = c * q.2 := fun q hq0 hq1 => by
    obtain ⟨v, rfl⟩ := TorusManifold.surjective_torusCover q
    have hv : ((d a).endCoord i).symm v 2 = v 2 := by
      conv_rhs => rw [← ((d a).endCoord i).apply_symm_apply v, (d a).endCoord_two]
    have hq0' : 0 < v 2 := hq0
    have hq1' : v 2 < 1 := hq1
    obtain ⟨h1, h2⟩ := hy (((d a).endCoord i).symm v)
      (by rw [mem_slab, hv, abs_lt]; constructor <;> linarith)
    simp only [TorusManifold.endMap, TorusManifold.endCollar,
      ContinuousLinearEquiv.apply_symm_apply, hv] at h1 h2
    exact ⟨h1, h2⟩
  have hev : C.seamHeight d ∘ C.incl a =ᶠ[𝓝 x] fun z => c * (d a).exhaustion z := by
    rw [← hpx]
    filter_upwards [((P a).isOpenEmbedding_torusEnd i).isOpenMap.image_mem_nhds
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds (⟨hp, hx1⟩ : p.2 ∈ Ioo (0 : ℝ) 1))]
      with z hz
    obtain ⟨q, hq, rfl⟩ := hz
    rw [(d a).exhaustion_torusEnd i q hq.1]
    exact (hpt q hq.1 hq.2).2
  have hmem : C.incl a x ∈ C.seamRegion d 1 := hpx ▸ (hpt p hp hx1).1
  have hSd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (C.seamHeight d) (C.incl a x) :=
    (h.contMDiffOn_seamHeight.contMDiffAt
      ((IsMatched.isOpen_seamRegion 1).mem_nhds hmem)).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt (𝓡 3) (𝓡 3) (C.incl a) x :=
    (C.isLocalDiffeomorph_incl a).mdifferentiable (by simp) x
  have hρd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (d a).exhaustion x :=
    (d a).contMDiff_exhaustion.mdifferentiableAt (by simp)
  set D : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ) (d a).exhaustion x with hD
  set S : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ) (C.seamHeight d) (C.incl a x) with hSdef
  have hS : S (N.frame k (C.incl a x)) = 0 :=
    (N.frameDeriv_seamHeight h hmem k).trans (Pi.single_eq_of_ne hk _)
  have h1 : S (mfderiv (𝓡 3) (𝓡 3) (C.incl a) x X) = c * D X :=
    (DFunLike.congr_fun ((mfderiv_comp x hSd hid).symm.trans hev.mfderiv_eq) X).trans
      (DFunLike.congr_fun (hρd.hasMFDerivAt.const_smul c).mfderiv X)
  have h3 : D X = 0 := (mul_eq_zero.1 (h1.symm.trans ((congrArg S hX).trans hS))).resolve_left hc
  let X' : (P a).Field := fun _ => (X : E3)
  have hsum : (X : E3) = ∑ l, (d a).isFrame.coeff l x X • ((d a).frame l x : E3) :=
    (d a).isFrame.coeff_sum_eq X' (mem_univ x)
  rw [show D X = ∑ l, (d a).isFrame.coeff l x X * D ((d a).frame l x) from
    (congrArg D hsum).trans ((map_sum D _ _).trans
      (Finset.sum_congr rfl fun l _ => (map_smul D _ _).trans (smul_eq_mul _ _)))] at h3
  rw [Finset.sum_eq_single (2 : Fin 3)] at h3
  · rwa [show D ((d a).frame 2 x) = 1 from
      ((d a).frameDeriv_exhaustion hx0 2).trans (Pi.single_eq_same _ _), mul_one] at h3
  · intro l _ hl
    rw [show D ((d a).frame l x) = 0 from
      ((d a).frameDeriv_exhaustion hx0 l).trans (Pi.single_eq_of_ne hl _), mul_zero]
  · exact fun hn => absurd (Finset.mem_univ _) hn

variable {N : C.Neck d}

/-- **The degree on the piece.** -/
theorem IsGluedField.degree_eq_of_pullback {w : ∀ a, (P a).Field} {v : M.Field}
    (hv : N.IsGluedField w v) (h : C.IsMatched d r) (a : ι) [ConnectedSpace (P a).carrier]
    {u : (P a).Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (P a).carrier))
    (hu0 : ∀ x, u x ≠ 0)
    (huv : ∀ x, (mfderiv (𝓡 3) (𝓡 3) (C.incl a) x (u x) : E3) = (v (C.incl a x) : E3))
    (hhor : ∀ x, 0 < (d a).exhaustion x → direction (d a).isFrame u x 2 = 0) (j : Fin (n a)) :
    (d a).degree u j = (d a).degree (w a) j := by
  have : SecondCountableTopology (P a).carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E3 (P a).carrier
  set e := d a
  let Q : TopologicalSpace.Opens (P a).carrier :=
    ⟨{x | e.exhaustion x < 1 / 2}, isOpen_lt e.contMDiff_exhaustion.continuous continuous_const⟩
  have : LocallyCompactSpace Q := Q.2.locallyCompactSpace
  have : SigmaCompactSpace Q := sigmaCompactSpace_of_locallyCompact_secondCountable
  let oQ := (P a).orientation.restrictOpens Q
  let val : Q → (P a).carrier := Subtype.val
  have hval : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ val := Manifold.isLocalDiffeomorph_subtype_val Q
  have hvalo : Topology.IsOpenEmbedding val := Q.2.isOpenEmbedding_subtypeVal
  have hvalp : oQ.Preserves (P a).orientation val :=
    fun x => (P a).orientation.restrictOpens_preserves Q x
  have hvalb : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) val x) := fun x =>
    ((hval x).mfderivToContinuousLinearEquiv (by simp)).bijective
  let χ : Q → M.carrier := fun x => C.incl a x.1
  have hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier (hval x) (C.isLocalDiffeomorph_incl a x.1)
  have hχp : oQ.Preserves M.orientation χ := fun x =>
    Orientation.PreservesAt.comp (C.preserves_incl a x.1) (hvalp x)
      ((C.isLocalDiffeomorph_incl a).mdifferentiable (by simp) _)
      (hval.mdifferentiable (by simp) x)
  have hχb : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) χ x) := fun x =>
    ((hχ x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hfd := isLocalFrameOn_mpullback_of_bijective e.isFrame hval.contMDiff hvalb
  have hfN := isLocalFrameOn_mpullback_of_bijective N.isFrame hχ.contMDiff hχb
  have hod := fun x => orientation_mpullback_eq finrank_euclideanSpace_fin (he := e.isFrame)
    (he' := hfd) (hvalp x) (e.orientation_eq _)
  have hoN := fun x => orientation_mpullback_eq finrank_euclideanSpace_fin (he := N.isFrame)
    (he' := hfN) (hχp x) (N.orientation_eq _)
  -- the field on the part
  let uQ : (x : Q) → TangentSpace (𝓡 3) x := fun x => mpullback (𝓡 3) (𝓡 3) val u x
  have huQ : ∀ x, (mfderiv (𝓡 3) (𝓡 3) val x (uQ x) : E3) = (u x.1 : E3) := fun x =>
    mfderiv_mpullback_of_bijective (hvalb x) u
  have huQs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, uQ x⟩ : TangentBundle (𝓡 3) Q) :=
    fun x => contMDiffAt_section_pullback (hval x) (hu _) (Eventually.of_forall huQ)
  have huQ0 : ∀ x, uQ x ≠ 0 := fun x h0 => hu0 x.1 (by
    refine (huQ x).symm.trans ?_
    rw [h0]
    exact map_zero _)
  have huQd : ∀ x, direction hfd uQ x = direction e.isFrame u x.1 := fun x =>
    direction_mpullback e.isFrame hvalb hfd one_pos ((huQ x).trans (one_smul ℝ _).symm)
  have huQN : ∀ x, direction hfN uQ x = direction N.isFrame v (C.incl a x.1) := fun x => by
    refine direction_mpullback N.isFrame hχb hfN one_pos (Eq.trans ?_ (one_smul ℝ _).symm)
    refine Eq.trans (DFunLike.congr_fun (mfderiv_comp x
      ((C.isLocalDiffeomorph_incl a).mdifferentiable (by simp) _)
      (hval.mdifferentiable (by simp) x)) (uQ x)) ?_
    exact (congrArg (mfderiv (𝓡 3) (𝓡 3) (C.incl a) x.1) (huQ x)).trans (huv x.1)
  have hseam : ∀ x : Q, x.1 ∉ (P a).inner → C.incl a x.1 ∈ C.seamRegion d 1 := fun x hx => by
    rcases e.forall_notMem_or_exists_endMap x.1 with hno | ⟨i, y, hy⟩
    · exact absurd (e.push_of_forall_notMem hno ▸ e.range_push ▸ mem_range_self _) hx
    have hy0 : 0 ≤ y 2 := not_lt.1 fun hneg => hx (hy ▸ ((P a).torusEnd_mem_inner_iff _ _).2
      (show e.endCoord i y 2 < 0 by rwa [e.endCoord_two]))
    have hy1 : y 2 < 1 := by
      rcases hy0.eq_or_lt with h0 | h0
      · rw [← h0]
        exact one_pos
      · have h2 : e.exhaustion x.1 < 1 / 2 := x.2
        rw [← hy, e.exhaustion_endMap i h0] at h2
        linarith
    obtain ⟨c, -, hc⟩ := exists_incl_endMap_seam h a i
    rw [← hy]
    exact (hc y (by rw [mem_slab, abs_of_nonneg hy0]; exact hy1)).1
  have hhorN : ∀ x : Q, C.incl a x.1 ∈ C.seamRegion d 1 → direction hfN uQ x 2 = 0 :=
    fun x hx => by
      rw [huQN, hv.direction_seamRegion _ hx]
      exact N.isRotatedFlatRegion.direction_two _ hx
  have hθ := e.contMDiff_circleMap j
  have hα := e.isWindingHom_circleMap j
  -- on the part below one half
  have h1 : IsTuraevClass.degree (P a).orientation e.isFrame (e.circleMap j) u =
      IsTuraevClass.degree oQ hfd (e.circleMap j ∘ val) uQ := by
    rw [degree_eq_sum_of_isOpenEmbedding (ι := Unit) (P a).orientation e.isFrame e.orientation_eq
      (fun _ => oQ) (fun _ => hfd) (ψ := fun _ => val) (fun _ => hval.contMDiff)
      (fun _ => hvalo) (fun _ => hvalp) (fun p q hpq => absurd (Subsingleton.elim p q) hpq) hθ
      hu hu0 (e.isCompact_le 0) (fun x hx => hhor x (not_le.1 hx))
      (fun x hx => by
        have hx' : 0 < e.exhaustion x := not_le.1 fun h0 =>
          hx () ⟨⟨x, show e.exhaustion x < 1 / 2 by linarith⟩, rfl⟩
        filter_upwards [(e.contMDiff_exhaustion.continuous.tendsto x).eventually
          (eventually_gt_nhds hx')] with z hz using hhor z hz)
      (v := fun _ => uQ) (fun _ => huQs) (fun _ => huQ0) fun _ z => huQd z]
    simp
  -- change to the frame of the necks
  have hK : IsCompact {x : Q | e.exhaustion x.1 ≤ 1 / 4} :=
    hvalo.isInducing.isCompact_preimage' (e.isCompact_le (1 / 4)) fun z hz =>
      ⟨⟨z, show e.exhaustion z < 1 / 2 by linarith [show e.exhaustion z ≤ 1 / 4 from hz]⟩, rfl⟩
  have hmid : ∀ x : Q, x ∉ {x : Q | e.exhaustion x.1 ≤ 1 / 4} →
      0 < e.exhaustion x.1 ∧ e.exhaustion x.1 < 1 := fun x hx =>
    ⟨by linarith [show 1 / 4 < e.exhaustion x.1 from not_le.1 hx],
      by linarith [show e.exhaustion x.1 < 1 / 2 from x.2]⟩
  have hout : ∀ x : Q, 0 < e.exhaustion x.1 → C.incl a x.1 ∈ C.seamRegion d 1 := fun x hx => by
    refine hseam x fun hi => ?_
    rw [← e.range_push] at hi
    obtain ⟨z, hz⟩ := hi
    exact absurd (hz ▸ e.exhaustion_push_nonpos z) (not_le.2 hx)
  have hplane : ∀ (x : Q) (k : Fin 3), x ∉ {x : Q | e.exhaustion x.1 ≤ 1 / 4} → k ≠ 2 →
      hfd.coeff 2 x (mpullback (𝓡 3) (𝓡 3) χ (N.frame k) x) = 0 := fun x k hx hk => by
    set Y := mpullback (𝓡 3) (𝓡 3) χ (N.frame k) x
    have hY : (mfderiv (𝓡 3) (𝓡 3) (C.incl a) x.1 (mfderiv (𝓡 3) (𝓡 3) val x Y) : E3) =
        (N.frame k (C.incl a x.1) : E3) :=
      (DFunLike.congr_fun (mfderiv_comp x
        ((C.isLocalDiffeomorph_incl a).mdifferentiable (by simp) _)
        (hval.mdifferentiable (by simp) x)) Y).symm.trans
        (mfderiv_mpullback_of_bijective (hχb x) (N.frame k))
    have h0 := N.coeff_two_incl_eq_zero h a (hmid x hx).1 (hmid x hx).2 hk hY
    let Y' : (x : Q) → TangentSpace (𝓡 3) x := fun _ => (Y : E3)
    have hsum : mfderiv (𝓡 3) (𝓡 3) val x (Y' x) =
        ∑ l, hfd.coeff l x (Y' x) • e.frame l x.1 := by
      conv_lhs => rw [hfd.coeff_sum_eq Y' (mem_univ x)]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans ?_)
      exact congrArg (hfd.coeff l x (Y' x) • ·) (mfderiv_mpullback_of_bijective (hvalb x) _)
    rw [show mfderiv (𝓡 3) (𝓡 3) val x Y = _ from hsum, e.isFrame.coeff_sum_smul (mem_univ _)]
      at h0
    exact h0
  have h2 : IsTuraevClass.degree oQ hfd (e.circleMap j ∘ val) uQ =
      IsTuraevClass.degree oQ hfN (e.circleMap j ∘ val) uQ :=
    degree_eq_of_plane oQ hfd hod hfN hoN (hθ.comp hval.contMDiff) (fun x => hα.2.1 _) huQs huQ0
      hK (fun x hx => hhorN x (hout x (hmid x hx).1)) (fun x hx => hplane x 0 hx (by decide))
      (fun x hx => hplane x 1 hx (by decide))
  -- the pushed piece
  let pQ : (P a).carrier → Q := fun z =>
    ⟨e.push z, lt_of_le_of_lt (e.exhaustion_push_nonpos z) (by norm_num)⟩
  have hpQs : ContMDiff (𝓡 3) (𝓡 3) ∞ pQ :=
    contMDiff_opens_iff.2 e.isLocalDiffeomorph_push.contMDiff
  have hpQo : Topology.IsOpenEmbedding pQ := .of_comp pQ hvalo e.isOpenEmbedding_push
  have hpQp : (P a).orientation.Preserves oQ pQ := fun z =>
    Orientation.PreservesAt.of_comp_left (g := val) (hvalp (pQ z)) (e.preservesAt_push z)
      (hval.mdifferentiable (by simp) _) (hpQs.mdifferentiableAt (by simp))
  have ho' : ∀ z, (((N.isFrame_piece a).toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (P a).orientation.toFun z :=
    fun z => (orientation_eq_of_det_frameMatrix_pos _ e.isFrame (N.isFrame_piece a)
      (by rw [N.det_frameMatrix]; exact zero_lt_one)).trans (e.orientation_eq z)
  have h3 : IsTuraevClass.degree oQ hfN (e.circleMap j ∘ val) uQ =
      IsTuraevClass.degree (P a).orientation (N.isFrame_piece a) (e.circleMap j ∘ e.push)
        (w a) := by
    rw [degree_eq_sum_of_isOpenEmbedding (ι := Unit) oQ hfN hoN (fun _ => (P a).orientation)
      (fun _ => N.isFrame_piece a) (ψ := fun _ => pQ) (fun _ => hpQs) (fun _ => hpQo)
      (fun _ => hpQp) (fun p q hpq => absurd (Subsingleton.elim p q) hpq)
      (hθ.comp hval.contMDiff) huQs huQ0 hK (fun x hx => hhorN x (hout x (hmid x hx).1))
      (fun x hx => by
        have hxi : x.1 ∉ (P a).inner := fun hi => by
          rw [← e.range_push] at hi
          obtain ⟨z, hz⟩ := hi
          exact hx () ⟨z, Subtype.ext hz⟩
        exact eventually_of_mem (((IsMatched.isOpen_seamRegion 1).preimage
          hχ.contMDiff.continuous).mem_nhds (hseam x hxi)) fun y hy => hhorN y hy)
      (v := fun _ => w a) (fun _ => (hv.isEndField a).contMDiff)
      (fun _ => (hv.isEndField a).ne_zero)
      fun _ z => (hv.direction_pushed a z).symm.trans (huQN (pQ z)).symm]
    simp [comp_def, val, pQ]
  have h4 : IsTuraevClass.degree (P a).orientation e.isFrame (e.circleMap j ∘ e.push) (w a) =
      IsTuraevClass.degree (P a).orientation (N.isFrame_piece a) (e.circleMap j ∘ e.push) (w a) :=
    degree_eq_of_plane (P a).orientation e.isFrame e.orientation_eq (N.isFrame_piece a) ho'
      (hθ.comp e.isLocalDiffeomorph_push.contMDiff) (fun x => hα.2.1 _)
      (hv.isEndField a).contMDiff (hv.isEndField a).ne_zero (K := {z | e.exhaustion z ≤ 5 / 2})
      (e.isCompact_le _)
      (fun z hz => by
        have hz' : 5 / 2 < e.exhaustion z := not_le.1 hz
        obtain ⟨i, y, hy, rfl⟩ := e.exists_endMap_eq (show 0 < e.exhaustion z by linarith)
        rw [e.exhaustion_endMap i hy] at hz'
        have hs : -1 < seamPush (y 2) := by
          have h1 := strictMono_seamPush hz'
          rw [seamPush_eq_sub_three (by norm_num) le_rfl] at h1
          linarith
        have hU := h.pushed_endMap_mem_seamRegion a i hs
        rw [← hv.direction_pushed a, hv.direction_seamRegion _ hU]
        exact N.isRotatedFlatRegion.direction_two _ hU)
      (fun z hz => (N.coeff_two_pieceFrame h a (not_le.1 hz)).1)
      (fun z hz => (N.coeff_two_pieceFrame h a (not_le.1 hz)).2)
  have hpushα : IsWindingHom (e.circleMap j ∘ e.push)
      ((((b a).coord j).toAddMonoidHom).comp (P a).classMap) := by
    have hid : integralH1.map e.push = LinearMap.id :=
      (integralH1.map_eq_of_homotopic e.homotopic_push).symm.trans
        integralH1.map_id
    have h1 : IsWindingHom (e.circleMap j ∘ e.push)
        (((((b a).coord j).toAddMonoidHom).comp (P a).classMap).comp
          (integralH1.map e.push).toAddMonoidHom) := hα.comp_continuousMap e.push
    rw [hid] at h1
    exact h1
  show IsTuraevClass.degree (P a).orientation e.isFrame (e.circleMap j) u = _
  rw [h1, h2, h3, ← h4, e.degree_eq_sum_coord (hv.isEndField a)
    (hθ.comp e.isLocalDiffeomorph_push.contMDiff) hpushα, Finset.sum_eq_single j]
  · simp [Basis.coord_apply]
  · intro l _ hl
    simp [Basis.coord_apply, hl]
  · exact fun hj => absurd (Finset.mem_univ j) hj

end SeibergWitten.TorsionSide.TorusCut.Neck

end
