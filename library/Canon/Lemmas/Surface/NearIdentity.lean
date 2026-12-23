/-
Self-maps of a compact manifold near the identity are joined to the identity.
-/
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Lemmas.Surface.InteriorDiscs
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.UrysohnsLemma

/-!
# Self-maps near the identity

The continuous self-maps of a compact manifold have the compact-open topology.  A map near the
identity is joined to the identity: in one convex chart after the other its values are moved to
the points along straight segments.  The points that are fixed by the map stay fixed, and the maps
on the way are near the identity.  About finitely many marked points this is replaced by
Alexander's trick, so that no other point is ever sent to a marked point.

## Main results

* `Manifold.NearIdentity.eventually_exists_joinedIn_of_convex`: a map near the identity is changed
  to the identity on a closed set, and not changed on another one.
* `Manifold.NearIdentity.eventually_joinedIn_id_of_discs`: maps near the identity and marked
  points.
* `Surface.eventually_joinedIn_id`: the case of a compact surface with boundary.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval

namespace Manifold.NearIdentity

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **One chart.** A map near the identity is changed to the identity where a bump function that is
supported in a chart with a convex image is one, and not changed where the function is zero. -/
theorem eventually_exists_joinedIn_of_bump {U : Set X} (hU : IsOpen U) {φ : X → E}
    (hφ : ContinuousOn φ U) (hc : Convex ℝ (φ '' U)) {ψ : E → X} (hψ : ContinuousOn ψ (φ '' U))
    (hl : ∀ x ∈ U, ψ (φ x) = x) (χ : C(X, ℝ)) (h01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hs : tsupport χ ⊆ U) {W : Set C(X, X)} (hW : W ∈ 𝓝 (ContinuousMap.id X)) :
    ∀ᶠ h in 𝓝 (ContinuousMap.id X), ∃ h' : C(X, X),
      JoinedIn {f | f ∈ W ∧ ∀ x, (h x = x → f x = x) ∧ (χ x = 0 → f x = h x)} h h' ∧
      ∀ x, χ x = 1 → h' x = x := by
  classical
  let N : Set C(X, X) := {h | MapsTo h (tsupport χ) U}
  have hN : IsOpen N := ContinuousMap.isOpen_setOfPred_mapsTo (isClosed_tsupport χ).isCompact hU
  have hid : ContinuousMap.id X ∈ N := hs
  -- the formula
  let Φ : (N × I) × X → X := fun q => if q.2 ∈ tsupport χ then
    ψ ((1 - (q.1.2 : ℝ) * χ q.2) • φ (q.1.1.1 q.2) + ((q.1.2 : ℝ) * χ q.2) • φ q.2)
    else q.1.1.1 q.2
  have hev : Continuous fun q : (N × I) × X => q.1.1.1 q.2 :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).eval continuous_snd
  have hcoef : ∀ (s : I) (x : X), 0 ≤ (s : ℝ) * χ x ∧ (s : ℝ) * χ x ≤ 1 := fun s x =>
    ⟨mul_nonneg s.2.1 (h01 x).1, mul_le_one₀ s.2.2 (h01 x).1 (h01 x).2⟩
  have hmem : ∀ (s : I) {x y : X}, x ∈ U → y ∈ U →
      (1 - (s : ℝ) * χ x) • φ y + ((s : ℝ) * χ x) • φ x ∈ φ '' U := fun s x y hx hy =>
    hc (mem_image_of_mem φ hy) (mem_image_of_mem φ hx) (sub_nonneg.2 (hcoef s x).2) (hcoef s x).1
      (sub_add_cancel _ _)
  have hΦU : ∀ q : (N × I) × X, q.2 ∈ U → q.1.1.1 q.2 ∈ U →
      Φ q = ψ ((1 - (q.1.2 : ℝ) * χ q.2) • φ (q.1.1.1 q.2) + ((q.1.2 : ℝ) * χ q.2) • φ q.2) :=
    fun q hq hq' => by
      by_cases h : q.2 ∈ tsupport χ
      · exact if_pos h
      · simp only [Φ, if_neg h, image_eq_zero_of_notMem_tsupport h, mul_zero, sub_zero, one_smul,
          zero_smul, add_zero, hl _ hq']
  have hΦ : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases h : q.2 ∈ tsupport χ
    · have hq : q.2 ∈ U := hs h
      have hq' : q.1.1.1 q.2 ∈ U := q.1.1.2 h
      have hnhds : ∀ᶠ r : (N × I) × X in 𝓝 q, r.2 ∈ U ∧ r.1.1.1 r.2 ∈ U :=
        (continuous_snd.continuousAt.eventually (hU.mem_nhds hq)).and
          (hev.continuousAt.eventually (hU.mem_nhds hq'))
      have h1 : ContinuousAt (fun r : (N × I) × X =>
          (1 - (r.1.2 : ℝ) * χ r.2) • φ (r.1.1.1 r.2) + ((r.1.2 : ℝ) * χ r.2) • φ r.2) q := by
        have e1 : ContinuousAt (fun r : (N × I) × X => φ (r.1.1.1 r.2)) q :=
          (hφ.continuousAt (hU.mem_nhds hq')).comp (f := fun r : (N × I) × X => r.1.1.1 r.2)
            hev.continuousAt
        have e2 : ContinuousAt (fun r : (N × I) × X => φ r.2) q :=
          (hφ.continuousAt (hU.mem_nhds hq)).comp (f := fun r : (N × I) × X => r.2)
            continuous_snd.continuousAt
        have e3 : Continuous fun r : (N × I) × X => (r.1.2 : ℝ) * χ r.2 := by fun_prop
        exact ((continuous_const.sub e3).continuousAt.smul e1).add (e3.continuousAt.smul e2)
      have h2 : Tendsto (fun r : (N × I) × X =>
          ψ ((1 - (r.1.2 : ℝ) * χ r.2) • φ (r.1.1.1 r.2) + ((r.1.2 : ℝ) * χ r.2) • φ r.2)) (𝓝 q)
          (𝓝 (Φ q)) := by
        rw [hΦU q hq hq']
        exact (hψ _ (hmem q.1.2 hq hq')).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨h1, hnhds.mono fun r hr => hmem r.1.2 hr.1 hr.2⟩)
      exact h2.congr' (hnhds.mono fun r hr => (hΦU r hr.1 hr.2).symm)
    · refine (hev.continuousAt (x := q)).congr ?_
      filter_upwards [continuous_snd.continuousAt ((isClosed_tsupport χ).isOpen_compl.mem_nhds h)]
        with r hr
      exact (if_neg hr).symm
  -- the paths
  let A : C(N × I, C(X, X)) := ContinuousMap.curry ⟨Φ, hΦ⟩
  have hA : ∀ (n : N) (s : I) (x : X), A (n, s) x = Φ ((n, s), x) := fun _ _ _ => rfl
  have hfix : ∀ (n : N) (s : I) (x : X), n.1 x = x → A (n, s) x = x := fun n s x hx => by
    rw [hA]
    by_cases h : x ∈ tsupport χ
    · rw [hΦU _ (hs h) (n.2 h)]
      simp only [hx]
      rw [← add_smul, sub_add_cancel, one_smul, hl _ (hs h)]
    · exact (if_neg h).trans hx
  have hzero : ∀ (n : N) (s : I) (x : X), χ x = 0 → A (n, s) x = n.1 x := fun n s x hx => by
    rw [hA]
    by_cases h : x ∈ tsupport χ
    · rw [hΦU _ (hs h) (n.2 h)]
      simp only [hx, mul_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact hl _ (n.2 h)
    · exact if_neg h
  have hAW : ∀ᶠ n in 𝓝 (⟨ContinuousMap.id X, hid⟩ : N), ∀ s ∈ (univ : Set I), A (n, s) ∈ W :=
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
      A.continuous.continuousAt (by
        have : A (⟨ContinuousMap.id X, hid⟩, s) = ContinuousMap.id X :=
          ContinuousMap.ext fun x => hfix _ s x rfl
        rwa [this])
  rw [← hN.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨ContinuousMap.id X, hid⟩, eventually_map]
  filter_upwards [hAW] with n hn
  have h0 : A (n, 0) = n.1 := ContinuousMap.ext fun x => by
    rw [hA]
    by_cases h : x ∈ tsupport χ
    · rw [hΦU _ (hs h) (n.2 h)]
      simp only [Icc.coe_zero, zero_mul, sub_zero, one_smul, zero_smul, add_zero]
      exact hl _ (n.2 h)
    · exact if_neg h
  refine ⟨A (n, 1), ⟨⟨⟨fun s => A (n, s), by fun_prop⟩, h0, rfl⟩, fun s => ⟨hn s (mem_univ s),
    fun x => ⟨hfix n s x, hzero n s x⟩⟩⟩, fun x hx => ?_⟩
  have h : x ∈ tsupport χ := subset_tsupport χ (by rw [Function.mem_support, hx]; exact one_ne_zero)
  rw [hA, hΦU _ (hs h) (n.2 h)]
  simp only [Icc.coe_one, hx, mul_one, sub_self, zero_smul, one_smul, zero_add]
  exact hl _ (hs h)

/-- **Maps near the identity of a compact, locally convex space.** A map near the identity is joined
through such maps to one that is the identity on a closed set `K`; on a disjoint closed set `A`, and
at the points that it fixes, the map does not change. -/
theorem eventually_exists_joinedIn_of_convex
    (hloc : ∀ x : X, ∃ (U : Set X) (φ : X → E) (ψ : E → X), IsOpen U ∧ x ∈ U ∧ ContinuousOn φ U ∧
      Convex ℝ (φ '' U) ∧ ContinuousOn ψ (φ '' U) ∧ ∀ y ∈ U, ψ (φ y) = y) {A K : Set X}
    (hA : IsClosed A) (hK : IsClosed K) (hAK : Disjoint A K) {W : Set C(X, X)}
    (hW : W ∈ 𝓝 (ContinuousMap.id X)) :
    ∀ᶠ h in 𝓝 (ContinuousMap.id X), ∃ h' : C(X, X),
      JoinedIn {f | f ∈ W ∧ ∀ x, (h x = x → f x = x) ∧ (x ∈ A → f x = h x)} h h' ∧
      ∀ x ∈ K, h' x = x := by
  refine hK.isCompact.induction_on (p := fun s => ∀ W ∈ 𝓝 (ContinuousMap.id X),
    ∀ᶠ h in 𝓝 (ContinuousMap.id X), ∃ h' : C(X, X),
      JoinedIn {f | f ∈ W ∧ ∀ x, (h x = x → f x = x) ∧ (x ∈ A → f x = h x)} h h' ∧
      ∀ x ∈ s, h' x = x) ?_ ?_ ?_ ?_ W hW
  · intro W hW
    filter_upwards [hW] with h hh
    exact ⟨h, JoinedIn.refl ⟨hh, fun x => ⟨id, fun _ => rfl⟩⟩, fun x hx => hx.elim⟩
  · intro s t hst ht W hW
    exact (ht W hW).mono fun h ⟨h', hh, hid⟩ => ⟨h', hh, fun x hx => hid x (hst hx)⟩
  · intro s t hs ht W hW
    refine (hs _ (inter_mem hW (ht W hW))).mono ?_
    rintro h ⟨h', hh, hid⟩
    obtain ⟨h'', hh', hid'⟩ := hh.target_mem.1.2
    have h1 := hh.target_mem.2
    have h2 : JoinedIn {f | f ∈ W ∧ ∀ x, (h x = x → f x = x) ∧ (x ∈ A → f x = h x)} h h' :=
      hh.mono fun f hf => ⟨hf.1.1, hf.2⟩
    exact ⟨h'', h2.trans (hh'.mono fun f hf => ⟨hf.1, fun x => ⟨fun hx => (hf.2 x).1 ((h1 x).1 hx),
      fun hx => ((hf.2 x).2 hx).trans ((h1 x).2 hx)⟩⟩), fun x hx =>
        hx.elim (fun hx => (hh'.target_mem.2 x).1 (hid x hx)) (hid' x)⟩
  · intro x hx
    obtain ⟨U, φ, ψ, hU, hxU, hφ, hc, hψ, hl⟩ := hloc x
    have hxA : x ∉ A := fun h => disjoint_left.1 hAK h hx
    obtain ⟨k₁, hk₁, -, hxk, hk₁U⟩ := exists_compact_closed_between isCompact_singleton
      (hU.inter hA.isOpen_compl) (singleton_subset_iff.2 ⟨hxU, hxA⟩)
    obtain ⟨k₂, -, hk₂, hk, hk₂U⟩ := exists_compact_closed_between hk₁
      (hU.inter hA.isOpen_compl) hk₁U
    obtain ⟨χ, hχ1, hχ0, -, hχ⟩ := exists_continuous_one_zero_of_isCompact hk₁
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hk)
    have hs : tsupport χ ⊆ k₂ := closure_minimal (fun y hy => by
      by_contra h
      exact hy (hχ0 fun h' => h (interior_subset h'))) hk₂
    refine ⟨k₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hxk rfl)), fun W hW => ?_⟩
    refine (eventually_exists_joinedIn_of_bump hU hφ hc hψ hl χ hχ (hs.trans (hk₂U.trans
      inter_subset_left)) hW).mono fun h ⟨h', hh, hid⟩ => ⟨h', hh.mono fun f hf => ⟨hf.1, fun y =>
        ⟨(hf.2 y).1, fun hy => (hf.2 y).2 (hχ0 fun h' => (hk₂U (interior_subset h')).2 hy)⟩⟩,
        fun y hy => hid y (hχ1 hy)⟩

section Discs

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

/-- **Alexander's trick for maps.** A self-map of a vector space that is the identity off the unit
ball is joined to the identity by such maps, and no further points are sent to the centre. -/
theorem exists_homotopy_id_of_one_le_norm {w : F → F} (hw : Continuous w)
    (h1 : ∀ z, 1 ≤ ‖z‖ → w z = z) :
    ∃ G : I × F → F, Continuous G ∧ (∀ z, G (0, z) = z) ∧ (∀ z, G (1, z) = w z) ∧
      (∀ t z, 1 ≤ ‖z‖ → G (t, z) = z) ∧
      ((∀ z, w z = 0 ↔ z = 0) → ∀ t z, G (t, z) = 0 ↔ z = 0) := by
  have hd : Continuous fun z => w z - z := hw.sub continuous_id
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : F) 1).exists_bound_of_continuousOn hd.continuousOn
  have hM' : ∀ z, ‖w z - z‖ ≤ |M| := fun z => by
    rcases le_total ‖z‖ 1 with h | h
    · exact (hM z (mem_closedBall_zero_iff.2 h)).trans (le_abs_self M)
    · rw [h1 z h, sub_self, norm_zero]
      exact abs_nonneg M
  have hval : ∀ (t : I) (z : F), (t : ℝ) ≠ 0 →
      z + (t : ℝ) • (w ((t : ℝ)⁻¹ • z) - (t : ℝ)⁻¹ • z) = (t : ℝ) • w ((t : ℝ)⁻¹ • z) :=
    fun t z ht => by rw [smul_sub, smul_inv_smul₀ ht, add_sub_cancel]
  refine ⟨fun q => q.2 + (q.1 : ℝ) • (w ((q.1 : ℝ)⁻¹ • q.2) - (q.1 : ℝ)⁻¹ • q.2),
    continuous_snd.add (continuous_iff_continuousAt.2 ?_), fun z => by simp, fun z => by simp,
    fun t z hz => ?_, fun h0 t z => ?_⟩
  · rintro ⟨t, z⟩
    have ht' : ContinuousAt (fun q : I × F => (q.1 : ℝ)) (t, z) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · have h' : ContinuousAt (fun q : I × F => |(q.1 : ℝ)| * |M|) (t, z) :=
        ht'.abs.mul continuousAt_const
      have h : Tendsto (fun q : I × F => |(q.1 : ℝ)| * |M|) (𝓝 (t, z)) (𝓝 0) := by
        simpa [ContinuousAt, ht] using h'
      have : (t : ℝ) • (w ((t : ℝ)⁻¹ • z) - (t : ℝ)⁻¹ • z) = 0 := by rw [ht, zero_smul]
      rw [ContinuousAt, this]
      refine squeeze_zero_norm (fun q => ?_) h
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM' _) (abs_nonneg _)
    · exact ht'.smul (ContinuousAt.comp (g := fun z => w z - z) hd.continuousAt
        ((ht'.inv₀ ht).smul continuousAt_snd))
  · rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · simp [ht]
    · have h : 1 ≤ ‖(t : ℝ)⁻¹ • z‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg t.2.1]
        have : (1 : ℝ) ≤ (t : ℝ)⁻¹ := (one_le_inv₀ (lt_of_le_of_ne t.2.1 ht.symm)).2 t.2.2
        nlinarith [norm_nonneg z]
      simp [h1 _ h]
  · rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · simp [ht]
    · show z + (t : ℝ) • (w ((t : ℝ)⁻¹ • z) - (t : ℝ)⁻¹ • z) = 0 ↔ z = 0
      rw [hval t z ht, smul_eq_zero_iff_right ht, h0, smul_eq_zero_iff_right (inv_ne_zero ht)]

/-- **Maps near the identity with marked points.** Let finitely many marked points be the centres
of disjoint discs.  A map near the identity that sends the marked points, and no others, to marked
points is joined to the identity through maps that fix the marked points and send no other point to
one.  The points off the discs that are fixed by the map stay fixed. -/
theorem eventually_joinedIn_id_of_discs
    (hloc : ∀ x : X, ∃ (U : Set X) (φ : X → E) (ψ : E → X), IsOpen U ∧ x ∈ U ∧ ContinuousOn φ U ∧
      Convex ℝ (φ '' U) ∧ ContinuousOn ψ (φ '' U) ∧ ∀ y ∈ U, ψ (φ y) = y)
    {ι : Type*} [Finite ι] {e : ι → F → X} (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    ∀ᶠ h in 𝓝 (ContinuousMap.id X),
      (∀ x, h x ∈ (range fun i => e i 0) ↔ x ∈ range fun i => e i 0) →
      JoinedIn {f : C(X, X) | (∀ i, f (e i 0) = e i 0) ∧
        (∀ x ∉ range fun i => e i 0, f x ∉ range fun i => e i 0) ∧
        ∀ x ∉ ⋃ i, range (e i), h x = x → f x = x} h (ContinuousMap.id X) := by
  classical
  have hfin : (range fun i => e i 0).Finite := finite_range _
  have hidx : ∀ {i j : ι} {z w : F}, e i z = e j w → i = j := fun {i j z w} h => by
    by_contra hij
    exact disjoint_left.1 (hd hij) ⟨z, rfl⟩ ⟨w, h.symm⟩
  -- small discs, where the maps are not changed, and larger ones
  let A : Set X := ⋃ i, e i '' closedBall 0 (1 / 2)
  let K : Set X := (⋃ i, e i '' ball 0 1)ᶜ
  let B : Set X := (⋃ i, e i '' ball 0 (1 / 2))ᶜ
  have hA : IsClosed A := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall 0 _).image (he i).continuous).isClosed
  have hK : IsClosed K := (isOpen_iUnion fun i => (he i).isOpenMap _ isOpen_ball).isClosed_compl
  have hB : IsClosed B := (isOpen_iUnion fun i => (he i).isOpenMap _ isOpen_ball).isClosed_compl
  have hAK : Disjoint A K := disjoint_compl_right_iff_subset.2 (iUnion_mono fun i =>
    image_mono (closedBall_subset_ball (by norm_num)))
  let W : Set C(X, X) := {f | MapsTo f B (range fun i => e i 0)ᶜ} ∩
    ⋂ i, {f | MapsTo f (e i '' closedBall 0 1) (range (e i))}
  have hW : W ∈ 𝓝 (ContinuousMap.id X) := by
    refine inter_mem ((ContinuousMap.isOpen_setOfPred_mapsTo hB.isCompact
      hfin.isClosed.isOpen_compl).mem_nhds ?_) ((iInter_mem.2 fun i =>
      (ContinuousMap.isOpen_setOfPred_mapsTo ((isCompact_closedBall 0 1).image (he i).continuous)
        (he i).isOpen_range).mem_nhds ?_))
    · rintro x hx ⟨i, rfl⟩
      exact hx (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_ball_self (by norm_num))⟩)
    · exact image_subset_range _ _
  filter_upwards [eventually_exists_joinedIn_of_convex hloc hA hK hAK hW, hW] with h hh hhW hC
  obtain ⟨h', hj, hid⟩ := hh
  have hcentre : ∀ i, h (e i 0) = e i 0 := fun i => by
    obtain ⟨j, hj⟩ := (hC (e i 0)).2 ⟨i, rfl⟩
    obtain ⟨w, hw⟩ := mem_iInter.1 hhW.2 i (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
    have : i = j := hidx (hw.trans hj.symm)
    rw [this]
    exact (this ▸ hj).symm
  have hoff : ∀ f : C(X, X), f ∈ W → (∀ x ∈ A, f x = h x) →
      ∀ x ∉ range fun i => e i 0, f x ∉ range fun i => e i 0 := fun f hf hfA x hx => by
    by_cases hxB : x ∈ B
    · exact hf.1 hxB
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (notMem_compl_iff.1 hxB)
      rw [hfA _ (mem_iUnion.2 ⟨i, z, ball_subset_closedBall hz, rfl⟩)]
      exact fun h => hx ((hC _).1 h)
  have hj' : JoinedIn {f : C(X, X) | (∀ i, f (e i 0) = e i 0) ∧
      (∀ x ∉ range fun i => e i 0, f x ∉ range fun i => e i 0) ∧
      ∀ x ∉ ⋃ i, range (e i), h x = x → f x = x} h h' := hj.mono fun f hf =>
    ⟨fun i => (hf.2 _).1 (hcentre i), hoff f hf.1 fun x hx => (hf.2 x).2 hx,
      fun x _ hx => (hf.2 x).1 hx⟩
  refine hj'.trans ?_
  -- the discs
  have hw : ∀ i z, ∃ w, e i w = h' (e i z) := fun i z => by
    by_cases hz : ‖z‖ < 1
    · exact mem_iInter.1 hj.target_mem.1.2 i
        (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz.le))
    · refine ⟨z, (hid _ fun h => ?_).symm⟩
      obtain ⟨j, w, hw, hjw⟩ := mem_iUnion.1 h
      obtain rfl := hidx hjw
      exact hz (mem_ball_zero_iff.1 ((he _).injective hjw ▸ hw))
  choose w hw using hw
  have hwc : ∀ i, Continuous (w i) := fun i => (he i).isInducing.continuous_iff.2
    ((h'.continuous.comp (he i).continuous).congr fun z => (hw i z).symm)
  have hw1 : ∀ i z, 1 ≤ ‖z‖ → w i z = z := fun i z hz => (he i).injective <| by
    refine (hw i z).trans (hid _ fun h => ?_)
    obtain ⟨j, v, hv, hjv⟩ := mem_iUnion.1 h
    obtain rfl := hidx hjv
    exact hz.not_gt (mem_ball_zero_iff.1 ((he _).injective hjv ▸ hv))
  have hcentre' : ∀ i, h' (e i 0) = e i 0 := fun i => hj'.target_mem.1 i
  have hw0 : ∀ i z, w i z = 0 ↔ z = 0 := fun i z => by
    constructor
    · intro h
      by_contra hz
      refine hj'.target_mem.2.1 (e i z) ?_ ⟨i, by rw [← hw, h]⟩
      rintro ⟨j, hj⟩
      obtain rfl := hidx hj
      exact hz ((he _).injective hj).symm
    · rintro rfl
      exact (he i).injective ((hw i 0).trans (hcentre' i))
  choose G hG hG0 hG1 hGn hGz using fun i => exists_homotopy_id_of_one_le_norm (hwc i) (hw1 i)
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let κ : ι × F → X := fun q => e q.1 q.2
  have hκ : IsOpenEmbedding κ := .of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun i => (he i).continuous)
    (by
      rintro ⟨i, z⟩ ⟨j, v⟩ (hij : e i z = e j v)
      obtain rfl := hidx hij
      exact Prod.ext rfl ((he i).injective hij))
    fun U hU => by
      have h : κ '' U = ⋃ i, e i '' (Prod.mk i ⁻¹' U) := by
        ext x
        simp [κ]
      rw [h]
      exact isOpen_iUnion fun i => (he i).isOpenMap _ (hU.preimage (by fun_prop))
  let g : I → ι × F → ι × F := fun t q => (q.1, G q.1 (t, q.2))
  have hg : Continuous fun p : I × ι × F => g p.1 p.2 := by
    have h : Continuous fun p : ι × I × F => (p.1, G p.1 p.2) :=
      continuous_prod_of_discrete_left.2 fun i => continuous_const.prodMk (hG i)
    exact h.comp (f := fun p : I × ι × F => (p.2.1, p.1, p.2.2)) (by fun_prop)
  have hF := Surface.continuous_extendThrough hκ hg (S := univ ×ˢ closedBall 0 1)
    (isCompact_univ.prod (isCompact_closedBall 0 1)) fun t q hq =>
      Prod.ext rfl (hGn _ _ _ (not_le.1 fun h => hq ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩).le)
  have hFe : ∀ t i z, Surface.extendThrough κ (g t) (e i z) = e i (G i (t, z)) := fun t i z =>
    Surface.extendThrough_apply hκ.injective (g t) (i, z)
  have hFo : ∀ t, ∀ x ∉ ⋃ i, range (e i), Surface.extendThrough κ (g t) x = x := fun t x hx =>
    Surface.extendThrough_of_notMem _ fun ⟨q, hq⟩ => hx (mem_iUnion.2 ⟨q.1, q.2, hq⟩)
  let γ : C(I, C(X, X)) := ContinuousMap.curry ⟨_, hF⟩
  refine JoinedIn.symm ⟨⟨γ, ContinuousMap.ext fun x => ?_, ContinuousMap.ext fun x => ?_⟩,
    fun t => ⟨fun i => ?_, fun x hx => ?_, fun x hx _ => hFo t x hx⟩⟩
  · change Surface.extendThrough κ (g 0) x = x
    by_cases hx : x ∈ ⋃ i, range (e i)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
      rw [hFe, hG0]
    · exact hFo 0 x hx
  · change Surface.extendThrough κ (g 1) x = h' x
    by_cases hx : x ∈ ⋃ i, range (e i)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
      rw [hFe, hG1, hw]
    · exact (hFo 1 x hx).trans (hid x fun h => hx (iUnion_mono (fun i => image_subset_range _ _)
        h)).symm
  · exact (hFe t i 0).trans (congrArg (e i) ((hGz i (hw0 i) t 0).2 rfl))
  · change Surface.extendThrough κ (g t) x ∉ _
    by_cases hx' : x ∈ ⋃ i, range (e i)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx'
      rw [hFe]
      rintro ⟨j, hj⟩
      obtain rfl := hidx hj
      exact hx ⟨j, by rw [(hGz j (hw0 j) t z).1 ((he j).injective hj).symm]⟩
    · rwa [hFo t x hx']

end Discs

omit [CompactSpace X] [T2Space X] in
/-- Every point of a manifold has a neighbourhood with a convex image under a chart. -/
theorem exists_chart_convex_image {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    [ChartedSpace H X] (x : X) : ∃ (U : Set X) (φ : X → E) (ψ : E → X), IsOpen U ∧ x ∈ U ∧
      ContinuousOn φ U ∧ Convex ℝ (φ '' U) ∧ ContinuousOn ψ (φ '' U) ∧ ∀ y ∈ U, ψ (φ y) = y := by
  let φ := extChartAt J x
  have hφ : φ.target ∈ 𝓝[range J] (φ x) := extChartAt_target_mem_nhdsWithin x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hφ
  have hU : φ '' (φ.source ∩ φ ⁻¹' ball (φ x) ε) = ball (φ x) ε ∩ range J := by
    refine Subset.antisymm ?_ fun y hy => ⟨φ.symm y, ⟨φ.map_target (hball hy), ?_⟩,
      φ.right_inv (hball hy)⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨hy.2, extChartAt_target_subset_range x (φ.map_source hy.1)⟩
    · rw [mem_preimage, φ.right_inv (hball hy)]
      exact hy.1
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) ε, φ, φ.symm,
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball,
    ⟨mem_extChartAt_source x, mem_ball_self hε⟩, (continuousOn_extChartAt x).mono inter_subset_left,
    ?_, ?_, fun y hy => φ.left_inv hy.1⟩
  · rw [hU]
    exact (convex_ball _ _).inter J.convex_range
  · rw [hU]
    exact (continuousOn_extChartAt_symm x).mono hball

end Manifold.NearIdentity

open Manifold.NearIdentity

/-- **Self-maps of a compact surface near the identity.** Let `P` be a finite set of interior
points.  A map near the identity that sends the points of `P`, and no others, to `P` is joined to
the identity through maps that fix the points of `P`, send no other point to `P`, and fix the
boundary points that are fixed by the map. -/
theorem Surface.eventually_joinedIn_id {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]
    {P : Set S} (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S) :
    ∀ᶠ h in 𝓝 (ContinuousMap.id S), (∀ x, h x ∈ P ↔ x ∈ P) →
      JoinedIn {f : C(S, S) | (∀ p ∈ P, f p = p) ∧ (∀ x ∉ P, f x ∉ P) ∧
        ∀ x ∈ (𝓡∂ 2).boundary S, h x = x → f x = x} h (ContinuousMap.id S) := by
  have := hP.to_subtype
  obtain ⟨e, he, hei, he0, heU, hd⟩ := exists_discs_interior hP hPi (U := (𝓡∂ 2).interior S)
    fun p hp => ((𝓡∂ 2).isOpen_interior (n := ∞) (M := S) (by simp)).mem_nhds (hPi hp)
  have hrange : (range fun p => e p 0) = P := by simp only [he0, Subtype.range_coe]
  filter_upwards [eventually_joinedIn_id_of_discs (exists_chart_convex_image (𝓡∂ 2)) (e := e)
    (fun p => .of_continuous_injective_isOpenMap (he p).contMDiff.continuous (hei p)
      (he p).isLocalHomeomorph.isOpenMap) hd] with h hh hP'
  rw [hrange] at hh
  refine (hh hP').mono fun f hf => ⟨fun p hp => ?_, hf.2.1, fun x hx => hf.2.2 x fun hx' => ?_⟩
  · have := hf.1 ⟨p, hp⟩
    rwa [he0] at this
  · obtain ⟨p, z, rfl⟩ := mem_iUnion.1 hx'
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (heU p z) hx
