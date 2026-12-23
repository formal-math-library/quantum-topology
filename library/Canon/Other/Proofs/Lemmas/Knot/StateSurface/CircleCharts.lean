import Canon.Other.Proofs.Lemmas.Knot.StateSurface.CirclePieces
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.FrameChart
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle

/-!
# The circles of the all-`A` state are Jordan curves

Near each of their points the circles of the all-`A` state are a straight line in some chart of
the plane. The circle of a slot is compact and connected, so it is the injective image of a
circle.

## Main results

* `Canon.StateSurface.Crossings.exists_lineChart`
* `Canon.StateSurface.Crossings.exists_circle_param`
-/

noncomputable section

open Set Filter Topology

namespace Canon.StateSurface

/-- An injective continuous map of an open set of the plane is a chart. -/
lemma exists_planeHomeomorph {f : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hi : InjOn f U) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), e.source = U ∧ ⇑e = f :=
  ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv _ _) hf
    (fun V hV => by
      obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
      change IsOpen (U.domRestrict f '' (Subtype.val ⁻¹' V'))
      rw [image_domRestrict, inter_comm]
      exact isOpen_image_of_continuousOn_injOn (hU.inter hV') (hf.mono inter_subset_left)
        (hi.mono inter_subset_left)) hU, rfl, rfl⟩

/-- A chart in which a set is the second axis can be centred, with a square as target. -/
lemma exists_centredChart {S : Set (ℝ × ℝ)} (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    {z : ℝ × ℝ} (hz : z ∈ e.source) (h0 : (e z).1 = 0)
    (h : ∀ q ∈ e.source, q ∈ S ↔ (e q).1 = 0) :
    ∃ (e' : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (δ : ℝ), 0 < δ ∧ z ∈ e'.source ∧ e' z = 0 ∧
      e'.target = Ioo (-δ) δ ×ˢ Ioo (-δ) δ ∧ ∀ q ∈ e'.source, q ∈ S ↔ (e' q).1 = 0 := by
  set e₁ := e.transHomeomorph (Homeomorph.addRight (-e z))
  have hz₁ : e₁ z = 0 := by simp [e₁]
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 e₁.open_target 0
    (hz₁ ▸ e₁.map_source (by simpa [e₁] using hz))
  have hbox : Metric.ball (0 : ℝ × ℝ) δ = Ioo (-δ) δ ×ˢ Ioo (-δ) δ := by
    rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl, ← ball_prod_same, Real.ball_eq_Ioo]
    simp
  rw [hbox] at hsub
  refine ⟨e₁.trans (OpenPartialHomeomorph.ofSet (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
    (isOpen_Ioo.prod isOpen_Ioo)), δ, hδ, ?_, hz₁,
    ?_, fun q hq => ?_⟩
  · refine ⟨by simpa [e₁] using hz, ?_⟩
    show e₁ z ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ
    rw [hz₁]
    exact ⟨⟨by simpa, hδ⟩, by simpa, hδ⟩
  · simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, preimage_id_eq, id_eq]
    exact inter_eq_left.2 hsub
  · rw [h q (by simpa [e₁] using hq.1)]
    simp [e₁, h0]

namespace Crossings

variable {D : LinkDiagram} {L : Link} (X : Crossings D L)

/-- Near a point of an arc in a square the circles are a line. -/
lemma exists_chart_corner (c : Fin D.numCrossings) {σ : Bool} {u : ℝ × ℝ}
    (hu : u ∈ cornerArc σ) (hu' : u ∈ innerSquare) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), X.square c u ∈ e.source ∧
      (e (X.square c u)).1 = 0 ∧ ∀ q ∈ e.source, q ∈ X.stateCurves ↔ (e q).1 = 0 := by
  set O : Set (ℝ × ℝ) := (Ioo (-3) 3 ×ˢ Ioo (-3) 3) \ cornerArc (!σ)
  have hsub : O ⊆ outerSquare := fun v hv =>
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hv.1
  obtain ⟨f, hfs, hf⟩ := exists_planeHomeomorph (U := O)
    ((isOpen_Ioo.prod isOpen_Ioo).sdiff (isClosed_cornerArc _))
    (X.continuous_square c).continuousOn ((X.injOn_chart c).mono hsub)
  have huO : u ∈ O := by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hu'
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      fun h => by simpa using cornerArc_unique hu h⟩
  have key : ∀ v ∈ O, X.square c v ∈ X.stateCurves ↔ (cornerCoord σ v).1 = 0 := fun v hv => by
    rw [X.square_mem_stateCurves_iff c (hsub hv), ← mem_cornerArc_iff]
    have := hv.2
    cases σ <;> simp_all
  refine ⟨f.symm.transHomeomorph (cornerCoord σ), ?_, ?_, fun q hq => ?_⟩
  · have := f.map_source (hfs ▸ huO)
    simpa [hf] using this
  · have := f.left_inv (hfs ▸ huO)
    rw [hf] at this
    simpa [this] using (mem_cornerArc_iff σ u).1 hu
  · have hq' : q ∈ f.target := by simpa using hq
    have hv := f.map_target hq'
    rw [hfs] at hv
    have := key _ hv
    rw [← hf, f.right_inv hq'] at this
    simpa using this

/-- The cuts are compact. -/
lemma isCompact_cuts : IsCompact X.cuts :=
  isCompact_iUnion fun c => isCompact_iUnion fun σ =>
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((isClosed_cornerArc σ).inter (isClosed_le
        (f := fun u : ℝ × ℝ => |u.1| + |u.2|) (g := fun _ => (1 : ℝ))
            (by fun_prop) continuous_const))
      fun _ h => mem_outerSquare_of_norm_le h.2).image (X.continuous_square c)

/-- Near an inner point of an edge the circles are a line. -/
lemma exists_chart_edge (x : Fin D.numCrossings × Bool) {u : ℝ}
    (hu : u ∈ Ioo (X.time x + 2 * X.radius) (X.time x + X.edgeLength x - 2 * X.radius)) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), L.shadow (X.comp x) u ∈ e.source ∧
      (e (L.shadow (X.comp x) u)).1 = 0 ∧ ∀ q ∈ e.source, q ∈ X.stateCurves ↔ (e q).1 = 0 := by
  classical
  have hr := X.radius_pos
  set n : ℝ × ℝ := (-(deriv (L.shadow (X.comp x)) u).2, (deriv (L.shadow (X.comp x)) u).1)
  let F : PlaneFrame :=
    { fst := L.shadow (X.comp x)
      snd := fun a => L.shadow (X.comp x) u + a • n
      fstTime := u
      sndTime := 0
      fst_smooth := L.contDiff_shadow_infty _
      snd_smooth := by fun_prop
      meets := by simp
      transverse := by
        have hd : deriv (fun a : ℝ => L.shadow (X.comp x) u + a • n) 0 = n :=
          (((hasDerivAt_id (0 : ℝ)).smul_const n).const_add _).deriv.trans (one_smul _ _)
        rw [hd]
        intro h0
        refine X.generic.immersed (X.comp x) u ?_
        simp only [Link.planeCross, n] at h0
        obtain ⟨h1, h2⟩ := mul_self_add_mul_self_eq_zero.1
          (show (deriv (L.shadow (X.comp x)) u).1 * (deriv (L.shadow (X.comp x)) u).1 +
            (deriv (L.shadow (X.comp x)) u).2 * (deriv (L.shadow (X.comp x)) u).2 = 0 by linarith)
        exact Prod.ext h1 h2 }
  obtain ⟨r, hr', φ, hφs, hφ⟩ := F.exists_planeChart
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4⟩ : ∃ η > 0, η ≤ r ∧ η ≤ 1 / 4 ∧
      η ≤ u - (X.time x + 2 * X.radius) ∧ η ≤ X.time x + X.edgeLength x - 2 * X.radius - u :=
    ⟨min (min r (1 / 4)) (min (u - (X.time x + 2 * X.radius))
        (X.time x + X.edgeLength x - 2 * X.radius - u)),
      lt_min (lt_min hr' (by norm_num)) (lt_min (by linarith [hu.1]) (by linarith [hu.2])),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- everything else of the circles
  set P : Fin L.numComponents → Set ℝ := fun i =>
    Icc (u - 1 / 2) (u + 1 / 2) \ if i = X.comp x then Ioo (u - η) (u + η) else ∅
  set K := X.cuts ∪ ⋃ i, L.shadow i '' P i
  have hK : IsClosed K := by
    refine (X.isCompact_cuts.union (isCompact_iUnion fun i => ?_)).isClosed
    refine IsCompact.image ?_ (L.contDiff_shadow i).continuous
    by_cases h : i = X.comp x
    · simp only [P, if_pos h]
      exact isCompact_Icc.diff isOpen_Ioo
    · simp only [P, if_neg h, sdiff_empty]
      exact isCompact_Icc
  have hzK : L.shadow (X.comp x) u ∉ K := by
    rintro (hcut | hsh)
    · obtain ⟨d, σ, v, ⟨-, hv⟩, he⟩ : ∃ d σ v, (v ∈ cornerArc σ ∧ |v.1| + |v.2| ≤ 1) ∧
          X.square d v = L.shadow (X.comp x) u := by simpa [cuts] using hcut
      rcases X.edge_cases (x := x) (k := 0) (u := u)
        (by push_cast; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (mem_outerSquare_of_norm_le hv) he.symm with
        ⟨a, ha, hua, -, rfl⟩ | ⟨a, ha, hua, -, rfl⟩ <;>
        rw [axisPoint_norm] at hv <;> push_cast at hua <;>
        nlinarith [abs_le.1 hv, hu.1, hu.2]
    · obtain ⟨i, t, ht, he⟩ : ∃ i, ∃ t ∈ P i, L.shadow i t = L.shadow (X.comp x) u := by
        simpa using hsh
      obtain ⟨rfl, m, rfl⟩ := X.sameParam_of_shadow_eq (x := x) (k := 0) (u := u)
        (by push_cast; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩) he
      simp only [P, if_true, Set.mem_sdiff, mem_Icc, mem_Ioo, not_and, not_lt] at ht
      have h1 : (m : ℝ) < 1 := by linarith [ht.1.2]
      have h2 : (-1 : ℝ) < m := by linarith [ht.1.1]
      obtain rfl : m = 0 := by
        have : m < 1 := by exact_mod_cast h1
        have : -1 < m := by exact_mod_cast h2
        omega
      push_cast at ht
      linarith [ht.2 (by linarith)]
  have hsq : F.square η ⊆ φ.source := by
    rw [hφs]
    exact prod_mono (Ioo_subset_Ioo (by linarith) (by linarith))
      (Ioo_subset_Ioo (by linarith) (by linarith))
  set g := ((φ.restrOpen (F.square η) (F.isOpen_square η)).symm.restrOpen Kᶜ
    hK.isOpen_compl).transHomeomorph (Homeomorph.prodComm ℝ ℝ)
  have hu0 : (u, (0 : ℝ)) ∈ F.square η := ⟨⟨by show u - η < u; linarith,
      by show u < u + η; linarith⟩,
    by show (0 : ℝ) - η < 0; linarith, by show (0 : ℝ) < 0 + η; linarith⟩
  have hz : φ (u, 0) = L.shadow (X.comp x) u := by
    rw [hφ]; exact F.map_fst_axis u
  have hmem : ∀ q, q ∈ g.source ↔ q ∈ φ.target ∧ φ.symm q ∈ F.square η ∧ q ∉ K := fun q => by
    simp [g, and_assoc]
  refine ⟨g, (hmem _).2 ⟨hz ▸ φ.map_source (hsq hu0), ?_, hzK⟩, ?_, fun q hq => ?_⟩
  · rw [← hz, φ.left_inv (hsq hu0)]; exact hu0
  · rw [← hz]
    simp [g, φ.left_inv (hsq hu0)]
  obtain ⟨hqt, hqs, hqK⟩ := (hmem q).1 hq
  show q ∈ X.stateCurves ↔ (φ.symm q).2 = 0
  constructor
  · intro hc
    rcases hc with ⟨hs, -⟩ | hc
    · obtain ⟨i, t, ht⟩ : ∃ i t, L.shadow i t = q := by simpa using hs
      set m : ℤ := ⌊t - u + 1 / 2⌋
      have hm1 := Int.floor_le (t - u + 1 / 2)
      have hm2 := Int.lt_floor_add_one (t - u + 1 / 2)
      have ht' : L.shadow i (t - m) = q := by
        rw [show t - (m : ℝ) = t + ((-m : ℤ) : ℝ) by push_cast; ring, L.shadow_add_int, ht]
      have hP : t - m ∉ P i := fun h => hqK (Or.inr (mem_iUnion.2 ⟨i, _, h, ht'⟩))
      have hI : t - (m : ℝ) ∈ Icc (u - 1 / 2) (u + 1 / 2) :=
        ⟨by linarith, by linarith⟩
      obtain rfl : i = X.comp x := by
        by_contra hi
        exact hP (by simpa [P, hi] using hI)
      have hI' : t - (m : ℝ) ∈ Ioo (u - η) (u + η) := by
        by_contra h
        exact hP ⟨hI, by rwa [if_pos rfl]⟩
      have hw : (t - (m : ℝ), (0 : ℝ)) ∈ φ.source :=
        hsq ⟨hI', by show (0 : ℝ) - η < 0; linarith, by show (0 : ℝ) < 0 + η; linarith⟩
      have : φ.symm q = (t - (m : ℝ), 0) := by
        rw [← φ.left_inv hw, hφ, F.map_fst_axis]
        exact congrArg φ.symm ht'.symm
      simp [this]
    · exact absurd (Or.inl hc) hqK
  · intro h0
    have e : L.shadow (X.comp x) (φ.symm q).1 = q := by
      calc L.shadow (X.comp x) (φ.symm q).1 = F.map ((φ.symm q).1, F.sndTime) :=
            (F.map_fst_axis _).symm
        _ = φ (φ.symm q) := by
            rw [hφ]
            exact congrArg F.map (Prod.ext rfl h0.symm)
        _ = q := φ.right_inv hqt
    rw [← e]
    obtain ⟨⟨a1, a2⟩, -⟩ := hqs
    simp only [F] at a1 a2
    exact X.piece_subset_stateCurves (.inl x) ⟨_, ⟨by linarith, by linarith⟩, rfl⟩

/-- When every component has a crossing, each point of the circles has a centred chart of the
plane in which the circles are the second axis. -/
theorem exists_lineChart (hfree : ∀ i, ∃ x, X.comp x = i) {z : ℝ × ℝ} (hz : z ∈ X.stateCurves) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (δ : ℝ), 0 < δ ∧ z ∈ e.source ∧ e z = 0 ∧
      e.target = Ioo (-δ) δ ×ˢ Ioo (-δ) δ ∧ ∀ q ∈ e.source, q ∈ X.stateCurves ↔ (e q).1 = 0 := by
  suffices h : ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), z ∈ e.source ∧ (e z).1 = 0 ∧
      ∀ q ∈ e.source, q ∈ X.stateCurves ↔ (e q).1 = 0 by
    obtain ⟨e, h1, h2, h3⟩ := h
    exact exists_centredChart e h1 h2 h3
  have corner : ∀ {y}, z ∈ X.piece (.inr y) → ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      z ∈ e.source ∧ (e z).1 = 0 ∧ ∀ q ∈ e.source,
          q ∈ X.stateCurves ↔ (e q).1 = 0 := fun {y} h => by
    obtain ⟨u, ⟨hu, hu'⟩, rfl⟩ := h
    exact X.exists_chart_corner y.1 hu hu'
  obtain ⟨P, hP⟩ := mem_iUnion.1 ((X.stateCurves_eq_iUnion_piece hfree) ▸ hz)
  rcases P with x | y
  · obtain ⟨u, hu, rfl⟩ := hP
    rcases hu.1.eq_or_lt with rfl | h1
    · refine corner (y := (x.1, decide ((D.outSlot x.1 x.2).val < 2))) ?_
      have := X.slotPoint_mem_corner x.1 (decide ((D.outSlot x.1 x.2).val < 2))
        (s := D.outSlot x.1 x.2) (by simp)
      rwa [slotPoint, slotCoord_outSlot, ← X.shadow_axisPoint x 0, Int.cast_zero, add_zero,
        mul_comm] at this
    rcases hu.2.eq_or_lt with rfl | h2
    · obtain ⟨-, -, ⟨j, hj⟩, -⟩ := X.edgeLength_spec x
      set y := X.nextVisit x
      refine corner (y := (y.1, decide ((D.inSlot y.1 y.2).val < 2))) ?_
      have := X.slotPoint_mem_corner y.1 (decide ((D.inSlot y.1 y.2).val < 2))
        (s := D.inSlot y.1 y.2) (by simp)
      rw [slotPoint, slotCoord_inSlot, ← X.shadow_axisPoint y j, X.comp_nextVisit] at this
      convert this using 3
      linarith
    exact X.exists_chart_edge x ⟨h1, h2⟩
  · exact corner hP

/-- When every component has a crossing, near each point of a circle there is no other circle. -/
theorem exists_chart_stateCircle (hfree : ∀ i, ∃ x, X.comp x = i)
    {x : Fin D.numCrossings × Fin 4} {z : ℝ × ℝ} (hz : z ∈ X.stateCircle x) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (δ : ℝ), 0 < δ ∧ z ∈ e.source ∧ e z = 0 ∧
      e.target = Ioo (-δ) δ ×ˢ Ioo (-δ) δ ∧
      (∀ q ∈ e.source, q ∈ X.stateCurves ↔ (e q).1 = 0) ∧
      ∀ q ∈ e.source, q ∈ X.stateCircle x ↔ (e q).1 = 0 := by
  obtain ⟨e, δ, hδ, hzs, hz0, ht, hcv⟩ := X.exists_lineChart hfree
    (connectedComponentIn_subset _ _ hz)
  refine ⟨e, δ, hδ, hzs, hz0, ht, hcv, fun q hq => ⟨fun h =>
    (hcv q hq).1 (connectedComponentIn_subset _ _ h), fun h0 => ?_⟩⟩
  have hsub : ({0} ×ˢ Ioo (-δ) δ : Set (ℝ × ℝ)) ⊆ e.target :=
    ht ▸ prod_mono (by simpa using hδ) subset_rfl
  have hcon : IsPreconnected (e.symm '' ({0} ×ˢ Ioo (-δ) δ)) :=
    (isPreconnected_singleton.prod isPreconnected_Ioo).image _ (e.continuousOn_symm.mono hsub)
  rw [stateCircle, connectedComponentIn_eq hz]
  refine hcon.subset_connectedComponentIn ⟨e z, ?_, e.left_inv hzs⟩ ?_ ⟨e q, ?_, e.left_inv hq⟩
  · rw [hz0]; exact ⟨rfl, by simpa, hδ⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [hcv _ (e.map_target (hsub hw)), e.right_inv (hsub hw)]
    exact hw.1
  · have := e.map_source hq
    rw [ht] at this
    exact ⟨h0, this.2⟩

/-- When every component has a crossing, the circle of a slot is a Jordan curve. -/
theorem exists_circle_param (hfree : ∀ i, ∃ x, X.comp x = i) (x : Fin D.numCrossings × Fin 4) :
    ∃ γ : Circle → ℝ × ℝ, Continuous γ ∧ Function.Injective γ ∧ range γ = X.stateCircle x := by
  have : CompactSpace (X.stateCircle x) :=
    isCompact_iff_compactSpace.1 (X.isCompact_stateCircle hfree x)
  have : ConnectedSpace (X.stateCircle x) := isConnected_iff_connectedSpace.1
    (isConnected_connectedComponentIn_iff.2 (X.slotPoint_mem_stateCurves x))
  have harcs : HasArcs (X.stateCircle x) := by
    rintro ⟨z, hz⟩
    obtain ⟨e, δ, hδ, hzs, hz0, ht, -, hci⟩ := X.exists_chart_stateCircle hfree hz
    set φ := OpenPartialHomeomorph.univBall (0 : ℝ) δ
    have hφ : ∀ t, φ t ∈ Ioo (-δ) δ := fun t => by
      have := φ.map_source (x := t) (by simp [φ])
      rwa [OpenPartialHomeomorph.univBall_target _ hδ, Real.ball_eq_Ioo, zero_sub, zero_add]
        at this
    have ht' : ∀ t, ((0 : ℝ), φ t) ∈ e.target := fun t =>
      ht ▸ ⟨⟨by simpa, hδ⟩, hφ t⟩
    have hφi : Function.Injective φ := fun a b h =>
      φ.injOn (by simp [φ]) (by simp [φ]) h
    refine ⟨fun t => ⟨e.symm (0, φ t),
      (hci _ (e.map_target (ht' t))).2 (by rw [e.right_inv (ht' t)])⟩,
      .of_continuous_injective_isOpenMap ?_ ?_ fun U hU => ?_, ?_⟩
    · refine Continuous.subtype_mk (e.continuousOn_symm.comp_continuous ?_ ht') _
      exact continuous_const.prodMk (OpenPartialHomeomorph.continuous_univBall _ _)
    · intro a b h
      have := e.symm.injOn (ht' a) (ht' b) (congrArg Subtype.val h)
      exact hφi (congrArg Prod.snd this)
    · have hopen : IsOpen (φ '' U) := φ.isOpen_image_of_subset_source hU (by simp [φ])
      rw [isOpen_induced_iff]
      refine ⟨e.source ∩ e ⁻¹' (univ ×ˢ (φ '' U)),
        e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_univ.prod hopen), ?_⟩
      ext ⟨q, hq⟩
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and, mem_image,
        Subtype.mk.injEq]
      constructor
      · rintro ⟨hqs, t, ht0, hte⟩
        refine ⟨t, ht0, ?_⟩
        rw [hte, ← (hci q hqs).1 hq]
        exact e.left_inv hqs
      · rintro ⟨t, ht0, rfl⟩
        exact ⟨e.map_target (ht' t), t, ht0, by rw [e.right_inv (ht' t)]⟩
    · have h0 : φ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
      exact ⟨0, Subtype.ext ((congrArg (fun a => e.symm (0, a)) h0).trans
        (by rw [show ((0 : ℝ), (0 : ℝ)) = e z from hz0.symm]; exact e.left_inv hzs))⟩
  obtain ⟨h⟩ := harcs.nonempty_homeomorph_circle
  refine ⟨Subtype.val ∘ h.symm, continuous_subtype_val.comp h.symm.continuous,
    Subtype.val_injective.comp h.symm.injective, ?_⟩
  rw [h.symm.surjective.range_comp, Subtype.range_coe]

end Crossings

end Canon.StateSurface
