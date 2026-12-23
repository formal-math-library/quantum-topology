import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.HeightMap
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SourcePairs
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Tame

/-!
# A twist at a branch of a saddle of index two

A disc across the flow at a point of an ascending branch of a saddle of index two meets, off its
centre, orbits through the middle surface: their feet are the disc without its centre, laid on
one side of the upper curve of the saddle. An isotopy of the disc, put into the flow above the
middle surface, moves the upper curves of the other saddles across the centre: a slide over the
upper curve of the saddle. The lower curves stay.

## Main definitions

* `HeegaardFlow.MiddleSurface.BranchDisc m q`: a disc at a branch of `q`, as a flow collar;
* `BranchDisc.twistFlow`, `BranchDisc.twistSurface`: the twisted flow and its middle surface.

## Main results

* `BranchDisc.comingFrom_twistSurface`: the lower curves stay;
* `BranchDisc.comingFrom_reverse_twistSurface`: the upper curves.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- A point of the surface goes to a zero when its orbit does. -/
theorem mem_reverse_comingFrom_iff {a : M.carrier} {p : m.surface.carrier} :
    p ∈ m.reverse.comingFrom a ↔
      Tendsto (fun t => H.flow t (m.collar (p, 0))) atTop (𝓝 a) := by
  simp only [m.flow_collar, add_zero]
  exact ⟨fun h => (h.comp tendsto_neg_atTop_atBot).congr fun t =>
      (m.reverse_collar p (-t)).trans (by rw [neg_neg]),
    fun h => h.comp tendsto_neg_atBot_atTop⟩

/-- A flow collar over the plane about an ascending branch of `q`: off the centre it lies in the
collar of the middle surface, and at times between zero and one above the surface. -/
structure BranchDisc (q : M.carrier) where
  /-- The collar. -/
  param : EuclideanSpace ℝ (Fin 2) × ℝ → M.carrier
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ param
  injective : Injective param
  flow_param : ∀ w s t, H.flow t (param (w, s)) = param (w, t + s)
  mem_zeros : q ∈ H.zeros 2
  tendsto_centre : Tendsto (fun t => param (0, t)) atBot (𝓝 q)
  mem_range : ∀ w, w ≠ 0 → ∀ t, param (w, t) ∈ range m.collar
  mem_upperHalf : ∀ w, ∀ u ∈ Icc (0 : ℝ) 1, param (w, u) ∈ m.upperHalf

namespace BranchDisc

variable {m} {q : M.carrier} (D : m.BranchDisc q)

/-- The foot of a point of the disc. -/
def foot (w : EuclideanSpace ℝ (Fin 2)) : m.surface.carrier := m.foot (D.param (w, 0))

/-- The feet of the disc without its centre. -/
def side : Set m.surface.carrier := D.foot '' {0}ᶜ

/-- The centre of the disc lies on the upper graph. -/
theorem centre_mem_highGraph (t : ℝ) : D.param (0, t) ∈ H.highGraph := by
  refine Or.inr ⟨q, D.mem_zeros, ?_⟩
  simp only [D.flow_param]
  exact D.tendsto_centre.comp (tendsto_atBot_add_const_right atBot t tendsto_id)

/-- The height of a point of the disc over the middle surface. -/
def height (w : EuclideanSpace ℝ (Fin 2)) : ℝ := (m.coords (D.param (w, 0))).2

/-- The point of the surface below a point of the disc, in the disc's collar. -/
theorem collar_foot_zero {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    m.collar (D.foot w, 0) = D.param (w, -D.height w) := by
  rw [foot, ← m.flow_eq_collar_foot (D.mem_range w hw 0), D.flow_param, add_zero]
  rfl

/-- The disc lies above the surface. -/
theorem height_pos {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) : 0 < D.height w := by
  rcases D.mem_upperHalf w 0 ⟨le_rfl, zero_le_one⟩ with h | ⟨z, hz, e⟩
  · exact absurd h (m.mem_range_iff.1 (D.mem_range w hw 0)).2
  · rw [height, ← e, coords_collar]
    exact hz.2

/-- The orbits through the middle surface which meet the disc are those over its side. -/
theorem collar_mem_range_param_iff {p : m.surface.carrier} {t : ℝ} :
    m.collar (p, t) ∈ range D.param ↔ p ∈ D.side := by
  constructor
  · rintro ⟨⟨w, s⟩, e⟩
    have hw : w ≠ 0 := fun h =>
      (m.mem_range_iff.1 (mem_range_self (p, t))).2 (e ▸ h ▸ D.centre_mem_highGraph s)
    refine ⟨w, hw, ?_⟩
    have h := m.foot_flow (D.mem_range w hw 0) s
    rw [D.flow_param, add_zero, e] at h
    simpa [foot, MiddleSurface.foot] using h.symm
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(w, t - D.height w), ?_⟩
    have h := congrArg (H.flow t) (D.collar_foot_zero hw)
    rw [m.flow_collar, D.flow_param, add_zero] at h
    rw [h]
    rfl

/-- The feet of different points of the disc are different. -/
theorem injOn_foot : InjOn D.foot {0}ᶜ := fun w hw w' hw' e => by
  have h := D.collar_foot_zero hw
  rw [e, D.collar_foot_zero hw'] at h
  exact (Prod.ext_iff.1 (D.injective h)).1.symm

/-- An orbit through the surface ends at the sink or at a saddle of index two. -/
theorem _root_.Canon.HeegaardFlow.MiddleSurface.exists_tendsto_atTop_collar
    (p : m.surface.carrier) (t : ℝ) :
    ∃ a, (a ∈ H.zeros 2 ∨ a ∈ H.zeros 3) ∧
      Tendsto (fun s => H.flow s (m.collar (p, t))) atTop (𝓝 a) := by
  obtain ⟨a, ha, hlim⟩ := H.exists_tendsto_atTop (m.collar (p, t))
  obtain ⟨i, hi⟩ := H.exists_mem_zeros a ha
  refine ⟨a, ?_, hlim⟩
  have hx := m.mem_range_iff.1 (mem_range_self (p, t))
  have h3 := H.toLinearZeroFlow.le_three_of_mem_zeros hi
  interval_cases i
  · exact absurd (Or.inl ((H.isLinearZero 0 a hi).eq_of_tendsto_atTop H.isFlow H.contMDiff_field
      hlim ▸ hi)) hx.1
  · exact absurd (Or.inr ⟨a, hi, hlim⟩) hx.1
  · exact .inl hi
  · exact .inr hi

/-- A branch of a saddle of index two ends at the sink. -/
theorem tendsto_centre_atTop (t : ℝ) :
    ∃ a ∈ H.zeros 3, Tendsto (fun s => H.flow s (D.param (0, t))) atTop (𝓝 a) := by
  refine H.hasBranchesToExtrema.2 _ q D.mem_zeros (fun e => ?_) ?_
  · have h := congrArg (H.flow 1) e
    rw [D.flow_param, H.toLinearZeroFlow.flow_zero_eq D.mem_zeros] at h
    simpa using D.injective (h.trans e.symm)
  · simp only [D.flow_param]
    exact D.tendsto_centre.comp (tendsto_atBot_add_const_right atBot t tendsto_id)

variable {Φ : ℝ → (EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2))}
  (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Φ p.1 p.2)
  (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (Φ p.1).symm p.2)
  (h0 : ∀ w, Φ 0 w = w) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
  (hfix : ∀ t, ∀ w ∉ K, Φ t w = w)
  (hcentre : ∀ l ∈ H.zeros 2, (Φ 1).symm 0 ≠ 0 →
    D.foot ((Φ 1).symm 0) ∉ m.reverse.comingFrom l)

/-- The part of the manifold below the surface is invariant backwards. -/
theorem _root_.Canon.HeegaardFlow.MiddleSurface.flow_notMem_upperHalf {x : M.carrier}
    (hx : x ∉ m.upperHalf) {t : ℝ} (ht : t ≤ 0) : H.flow t x ∉ m.upperHalf := by
  rintro (h | ⟨⟨p, s⟩, hs, e⟩)
  · exact hx (.inl ((H.toLinearZeroFlow.flow_mem_highGraph_iff t).1 h))
  · refine hx (.inr ⟨(p, -t + s), ⟨mem_univ _, ?_⟩, ?_⟩)
    · change 0 < -t + s
      linarith [show 0 < s from hs.2]
    · rw [← m.flow_collar, e, H.isFlow.neg_apply]

include D hΦ hΦ' h0 hK hfix hcentre in
/-- The twisted flow. -/
theorem exists_twistFlow : ∃ H' : HeegaardFlow M, H'.zeros = H.zeros ∧
    H'.lowGraph = H.lowGraph ∧
    (∀ w s t, H'.flow t (D.param (collarTwistMap Φ hΦ hΦ' (w, s))) =
      D.param (collarTwistMap Φ hΦ hΦ' (w, t + s))) ∧
    (∀ x ∉ range D.param, ∀ t, H'.flow t x = H.flow t x) ∧
    (∀ x ∉ m.upperHalf, ∀ t ≤ 0, H'.flow t x = H.flow t x) := by
  have : Nonempty (EuclideanSpace ℝ (Fin 2)) := ⟨0⟩
  obtain ⟨L, hz, hcol, hout, -, hseg⟩ := LinearZeroFlow.exists_twist (L := H.toLinearZeroFlow)
    (hΦ := hΦ) (hΦ' := hΦ') D.injective D.flow_param hfix hK D.isLocalDiffeomorph h0
  have hback : ∀ x ∉ m.upperHalf, ∀ t ≤ 0, L.flow t x = H.flow t x := fun x hx t ht =>
    hseg x t fun u hu ⟨z, hz', e⟩ => by
      rw [uIcc_of_ge ht] at hu
      exact m.flow_notMem_upperHalf hx hu.2 (e ▸ D.mem_upperHalf z.1 z.2 hz'.2)
  -- the forward limit of an orbit through the disc
  have hfwd : ∀ w s a, Tendsto (fun t => L.flow t (D.param (collarTwistMap Φ hΦ hΦ' (w, s)))) atTop
      (𝓝 a) → Tendsto (fun t => H.flow t (D.param ((Φ 1).symm w, s))) atTop (𝓝 a) := by
    intro w s a h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 - s)] with t ht
    rw [hcol, collarTwistMap_of_one_le (by linarith : (1 : ℝ) ≤ t + s), D.flow_param]
  have hone : ∀ {x a}, a ∈ H.zeros 1 → Tendsto (fun t => L.flow t x) atTop (𝓝 a) →
      x ∉ range D.param := fun {x a} ha hlim hx => by
    obtain ⟨w, s, rfl⟩ := LinearZeroFlow.exists_collarTwistMap_eq (hΦ := hΦ) (hΦ' := hΦ') hx
    have h := hfwd w s a hlim
    by_cases hw : (Φ 1).symm w = 0
    · rw [hw] at h
      obtain ⟨b, hb, hb'⟩ := D.tendsto_centre_atTop s
      exact LinearZeroFlow.notMem_zeros_of_le_one le_rfl (show 2 ≤ 3 by omega) ha
        (tendsto_nhds_unique h hb' ▸ hb)
    · exact (m.mem_range_iff.1 (D.mem_range _ hw s)).1 (.inr ⟨a, ha, h⟩)
  have hlow : L.lowGraph = H.lowGraph := by
    ext x
    simp only [LinearZeroFlow.lowGraph, hz, mem_union, mem_ofPred_eq]
    refine or_congr_right ⟨fun ⟨a, ha, hlim⟩ => ⟨a, ha, ?_⟩, fun ⟨a, ha, hlim⟩ => ⟨a, ha, ?_⟩⟩
    · exact hlim.congr fun t => hout x (hone ha hlim) t
    · refine hlim.congr fun t => (hout x (fun hx => ?_) t).symm
      obtain ⟨⟨w, s⟩, rfl⟩ := hx
      by_cases hw : w = 0
      · subst hw
        exact disjoint_left.1 m.isTame.disjoint (Or.inr ⟨a, ha, hlim⟩) (D.centre_mem_highGraph s)
      · exact (m.mem_range_iff.1 (D.mem_range w hw s)).1 (.inr ⟨a, ha, hlim⟩)
  refine ⟨{
    toLinearZeroFlow := L
    hasBranchesToExtrema := ⟨fun x a ha hne hlim => ?_, fun x a ha hne hlim => ?_⟩
    card_zeros_zero := by rw [hz]; exact H.card_zeros_zero
    card_zeros_three := by rw [hz]; exact H.card_zeros_three }, hz, hlow, hcol, hout, hback⟩
  · rw [hz] at ha ⊢
    have e := hout x (hone ha hlim)
    obtain ⟨b, hb, hb'⟩ := H.hasBranchesToExtrema.1 x a ha hne (hlim.congr e)
    exact ⟨b, hb, hb'.congr fun t => (e t).symm⟩
  · rw [hz] at ha ⊢
    by_cases hx : x ∈ range D.param
    swap
    · have e := hout x hx
      obtain ⟨b, hb, hb'⟩ := H.hasBranchesToExtrema.2 x a ha hne (hlim.congr e)
      exact ⟨b, hb, hb'.congr fun t => (e t).symm⟩
    obtain ⟨w, s, rfl⟩ := LinearZeroFlow.exists_collarTwistMap_eq (hΦ := hΦ) (hΦ' := hΦ') hx
    obtain rfl : w = 0 := by
      by_contra hw
      refine (m.mem_range_iff.1 (D.mem_range w hw s)).2 (.inr ⟨a, ha, hlim.congr' ?_⟩)
      filter_upwards [eventually_le_atBot (-s)] with t ht
      rw [hcol, collarTwistMap_of_nonpos h0 (by linarith : t + s ≤ 0), D.flow_param]
    obtain ⟨b, hb0, hb'⟩ := L.exists_tendsto_atTop (D.param (collarTwistMap Φ hΦ hΦ' (0, s)))
    refine ⟨b, ?_, hb'⟩
    have h := hfwd 0 s b hb'
    by_cases hw : (Φ 1).symm 0 = 0
    · rw [hw] at h
      obtain ⟨b', hb'', h'⟩ := D.tendsto_centre_atTop s
      exact tendsto_nhds_unique h h' ▸ hb''
    obtain ⟨p, r, he⟩ : ∃ p r, D.param ((Φ 1).symm 0, s) = m.collar (p, r) := by
      obtain ⟨⟨p, r⟩, he⟩ := D.mem_range _ hw s
      exact ⟨p, r, he.symm⟩
    obtain ⟨c, hc, hc'⟩ := m.exists_tendsto_atTop_collar p r
    rw [he] at h
    obtain rfl := tendsto_nhds_unique h hc'
    refine hc.resolve_left fun hc2 => hcentre b hc2 hw ?_
    rw [m.mem_reverse_comingFrom_iff, D.collar_foot_zero hw,
      ← H.toLinearZeroFlow.tendsto_atTop_flow_iff (s + D.height ((Φ 1).symm 0)),
      D.flow_param, add_neg_cancel_right, he]
    exact hc'

/-- The flow twisted at the branch. -/
def twistFlow : HeegaardFlow M := (D.exists_twistFlow hΦ hΦ' h0 hK hfix hcentre).choose

/-- The twisted flow has the same zeros. -/
theorem twistFlow_zeros : (D.twistFlow hΦ hΦ' h0 hK hfix hcentre).zeros = H.zeros :=
  (D.exists_twistFlow hΦ hΦ' h0 hK hfix hcentre).choose_spec.1

/-- The twisted flow has the same lower graph. -/
theorem twistFlow_lowGraph : (D.twistFlow hΦ hΦ' h0 hK hfix hcentre).lowGraph = H.lowGraph :=
  (D.exists_twistFlow hΦ hΦ' h0 hK hfix hcentre).choose_spec.2.1

/-- The twisted flow translates the twisted collar of the disc. -/
theorem twistFlow_param (w : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    (D.twistFlow hΦ hΦ' h0 hK hfix hcentre).flow t (D.param (collarTwistMap Φ hΦ hΦ' (w, s))) =
      D.param (collarTwistMap Φ hΦ hΦ' (w, t + s)) :=
  (D.exists_twistFlow hΦ hΦ' h0 hK hfix hcentre).choose_spec.2.2.1 w s t

/-- The twisted flow is the old one on the orbits missing the disc. -/
theorem twistFlow_of_notMem {x : M.carrier} (hx : x ∉ range D.param) (t : ℝ) :
    (D.twistFlow hΦ hΦ' h0 hK hfix hcentre).flow t x = H.flow t x :=
  (D.exists_twistFlow hΦ hΦ' h0 hK hfix hcentre).choose_spec.2.2.2.1 x hx t

/-- Below the surface the twisted flow is the old one backwards. -/
theorem twistFlow_of_nonpos {x : M.carrier} (hx : x ∉ m.upperHalf) {t : ℝ} (ht : t ≤ 0) :
    (D.twistFlow hΦ hΦ' h0 hK hfix hcentre).flow t x = H.flow t x :=
  (D.exists_twistFlow hΦ hΦ' h0 hK hfix hcentre).choose_spec.2.2.2.2 x hx t ht

/-- The surface lies outside the upper half. -/
theorem _root_.Canon.HeegaardFlow.MiddleSurface.collar_zero_notMem_upperHalf
    (p : m.surface.carrier) : m.collar (p, 0) ∉ m.upperHalf := by
  rintro (h | ⟨z, hz, e⟩)
  · exact (m.mem_range_iff.1 (mem_range_self _)).2 h
  · rw [m.injective e] at hz
    exact lt_irrefl (0 : ℝ) hz.2

/-- The middle surface carried by the twisted flow. -/
def twistCollar (z : m.surface.carrier × ℝ) : M.carrier :=
  (D.twistFlow hΦ hΦ' h0 hK hfix hcentre).flow z.2 (m.collar (z.1, 0))

/-- Below the surface the collar is the old one. -/
theorem twistCollar_of_nonpos {z : m.surface.carrier × ℝ} (hz : z.2 ≤ 0) :
    D.twistCollar hΦ hΦ' h0 hK hfix hcentre z = m.collar z := by
  rw [twistCollar, D.twistFlow_of_nonpos hΦ hΦ' h0 hK hfix hcentre
    (m.collar_zero_notMem_upperHalf z.1) hz, m.flow_collar, add_zero]

/-- The new collar is translated by the new flow. -/
theorem flow_twistCollar (p : m.surface.carrier) (s t : ℝ) :
    (D.twistFlow hΦ hΦ' h0 hK hfix hcentre).flow t
      (D.twistCollar hΦ hΦ' h0 hK hfix hcentre (p, s)) =
      D.twistCollar hΦ hΦ' h0 hK hfix hcentre (p, t + s) :=
  ((D.twistFlow hΦ hΦ' h0 hK hfix hcentre).isFlow.map_add t s _).symm

/-- The new collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_twistCollar :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (D.twistCollar hΦ hΦ' h0 hK hfix hcentre) :=
  fun z => by
    set H' := D.twistFlow hΦ hΦ' h0 hK hfix hcentre
    set c : ℝ := z.2 + 1
    let T : (m.surface.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
        (m.surface.carrier × ℝ) :=
      { toFun := fun y => (y.1, y.2 - c)
        invFun := fun y => (y.1, y.2 + c)
        left_inv := fun y => by simp
        right_inv := fun y => by simp
        contMDiff_toFun := contMDiff_fst.prodMk
          ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)
        contMDiff_invFun := contMDiff_fst.prodMk
          ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd) }
    refine (((T.isLocalDiffeomorph z).comp (K := 𝓡 3) (P := M.carrier)
      (m.isLocalDiffeomorph _)).comp (K := 𝓡 3) (P := M.carrier)
      (H'.isFlow.isLocalDiffeomorph_time c _)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (lt_add_one z.2))] with y (hy : y.2 < c)
    change D.twistCollar hΦ hΦ' h0 hK hfix hcentre y = H'.flow c (m.collar (y.1, y.2 - c))
    rw [← D.twistCollar_of_nonpos hΦ hΦ' h0 hK hfix hcentre (z := (y.1, y.2 - c))
      (by simp only; linarith), flow_twistCollar, add_sub_cancel]

/-- The new collar is injective. -/
theorem injective_twistCollar : Injective (D.twistCollar hΦ hΦ' h0 hK hfix hcentre) := by
  rintro ⟨p, s⟩ ⟨p', s'⟩ e
  have h := congrArg ((D.twistFlow hΦ hΦ' h0 hK hfix hcentre).flow (-(|s| + |s'|))) e
  rw [flow_twistCollar, flow_twistCollar,
    twistCollar_of_nonpos D hΦ hΦ' h0 hK hfix hcentre
      (by simp only; linarith [le_abs_self s, abs_nonneg s']),
    twistCollar_of_nonpos D hΦ hΦ' h0 hK hfix hcentre
      (by simp only; linarith [le_abs_self s', abs_nonneg s])] at h
  simpa using m.injective h

/-- The new collar fills the complement of the new graphs. -/
theorem range_twistCollar : range (D.twistCollar hΦ hΦ' h0 hK hfix hcentre) =
    ((D.twistFlow hΦ hΦ' h0 hK hfix hcentre).lowGraph ∪
      (D.twistFlow hΦ hΦ' h0 hK hfix hcentre).highGraph)ᶜ := by
  set H' := D.twistFlow hΦ hΦ' h0 hK hfix hcentre
  have hz : H'.zeros = H.zeros := D.twistFlow_zeros hΦ hΦ' h0 hK hfix hcentre
  have hl : H'.lowGraph = H.lowGraph := D.twistFlow_lowGraph hΦ hΦ' h0 hK hfix hcentre
  ext x
  constructor
  · rintro ⟨⟨p, s⟩, rfl⟩
    rintro (h | h)
    · rw [← H'.toLinearZeroFlow.flow_mem_lowGraph_iff (-(|s|)), flow_twistCollar,
        twistCollar_of_nonpos D hΦ hΦ' h0 hK hfix hcentre
          (by simp only; linarith [le_abs_self s]), hl] at h
      exact (m.mem_range_iff.1 (mem_range_self _)).1 h
    · rw [← H'.toLinearZeroFlow.flow_mem_highGraph_iff (-(|s|)), flow_twistCollar,
        twistCollar_of_nonpos D hΦ hΦ' h0 hK hfix hcentre
          (by simp only; linarith [le_abs_self s])] at h
      set p₀ : m.surface.carrier × ℝ := (p, -|s| + s)
      have hp₀ : m.collar p₀ ∉ m.upperHalf := by
        rintro (h' | ⟨y, hy, e⟩)
        · exact (m.mem_range_iff.1 (mem_range_self _)).2 h'
        · rw [m.injective e] at hy
          exact lt_irrefl (0 : ℝ) (lt_of_lt_of_le hy.2 (by simp [p₀]; linarith [le_abs_self s]))
      have hflow : ∀ t ≤ 0, H'.flow t (m.collar p₀) = H.flow t (m.collar p₀) := fun t ht =>
        D.twistFlow_of_nonpos hΦ hΦ' h0 hK hfix hcentre hp₀ ht
      rcases h with h | ⟨a, ha, hlim⟩
      · refine (m.mem_range_iff.1 (mem_range_self p₀)).2 (.inl ?_)
        rwa [hz] at h
      · refine (m.mem_range_iff.1 (mem_range_self p₀)).2 (.inr ⟨a, hz ▸ ha, hlim.congr' ?_⟩)
        filter_upwards [eventually_le_atBot 0] with t ht using hflow t ht
  · intro hx
    rw [mem_compl_iff, mem_union, not_or] at hx
    obtain ⟨a, ha, hlim⟩ := H'.exists_tendsto_atBot x
    obtain ⟨i, hi⟩ := H'.exists_mem_zeros a ha
    have h3 := H'.toLinearZeroFlow.le_three_of_mem_zeros hi
    have hal : a ∈ H.lowGraph := by
      interval_cases i
      · exact .inl (hz ▸ hi)
      · exact .inr ⟨a, hz ▸ hi, LinearZeroFlow.tendsto_atTop_self (hz ▸ hi)⟩
      · exact absurd (Or.inr ⟨a, hi, hlim⟩) hx.2
      · exact absurd (Or.inl (LinearZeroFlow.eq_of_tendsto_atBot_of_mem_zeros_three hi hlim ▸ hi))
          hx.2
    obtain ⟨t, ht⟩ := (hlim.eventually ((m.eventually_lt_of_mem_lowGraph hal 0).and
      (m.isTame.isClosed_highGraph.isOpen_compl.eventually_mem
        (disjoint_left.1 m.isTame.disjoint hal)))).exists
    obtain ⟨⟨p, s⟩, e⟩ : H'.flow t x ∈ range m.collar :=
      m.mem_range_iff.2 ⟨fun h => hx.1 ((H'.toLinearZeroFlow.flow_mem_lowGraph_iff t).1
        (hl.symm ▸ h)), ht.2⟩
    refine ⟨(p, -t + s), ?_⟩
    rw [← flow_twistCollar, twistCollar_of_nonpos D hΦ hΦ' h0 hK hfix hcentre
      (z := (p, s)) (ht.1 p s e).le, e, H'.isFlow.neg_apply]

/-- The new collar preserves orientations. -/
theorem preservesOrientation_twistCollar (z : m.surface.carrier × ℝ) :
    PreservesOrientation
      (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
        (D.twistCollar hΦ hΦ' h0 hK hfix hcentre) z).toLinearMap
      (prodOrientation (m.surface.orientation.orient z.1) realOrientation)
      (M.orientation.orient (D.twistCollar hΦ hΦ' h0 hK hfix hcentre z)) := by
  have := m.connectedSpace
  have hd := D.isLocalDiffeomorph_twistCollar hΦ hΦ' h0 hK hfix hcentre
  set z₀ : m.surface.carrier × ℝ := (z.1, -1)
  have h₀ : PreservesOrientationAt (m.surface.orientation.prod ManifoldOrientation.real)
      M.orientation m.collar z₀ := m.preservesOrientation z₀
  have he : D.twistCollar hΦ hΦ' h0 hK hfix hcentre =ᶠ[𝓝 z₀] m.collar := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show z₀.2 < 0 by simp [z₀]))] with y (hy : y.2 < 0)
    exact D.twistCollar_of_nonpos hΦ hΦ' h0 hK hfix hcentre hy.le
  exact PreservesOrientationAt.of_isPreconnected (o := m.surface.orientation.prod
      ManifoldOrientation.real) (o' := M.orientation) isPreconnected_univ
    (fun y _ => (hd.contMDiff.of_le (by simp)).contMDiffAt)
    (fun y _ => bijective_differential (hd y) (by simp)) (mem_univ z₀)
    (h₀.congr he) (mem_univ z)

/-- The middle surface of the twisted flow: the same surface. -/
def twistSurface : (D.twistFlow hΦ hΦ' h0 hK hfix hcentre).MiddleSurface where
  surface := m.surface
  collar := D.twistCollar hΦ hΦ' h0 hK hfix hcentre
  connectedSpace := m.connectedSpace
  isLocalDiffeomorph := D.isLocalDiffeomorph_twistCollar hΦ hΦ' h0 hK hfix hcentre
  injective := D.injective_twistCollar hΦ hΦ' h0 hK hfix hcentre
  range_eq := D.range_twistCollar hΦ hΦ' h0 hK hfix hcentre
  flow_collar := D.flow_twistCollar hΦ hΦ' h0 hK hfix hcentre
  preservesOrientation := D.preservesOrientation_twistCollar hΦ hΦ' h0 hK hfix hcentre

/-- The lower curves stay. -/
theorem comingFrom_twistSurface (a : M.carrier) :
    (D.twistSurface hΦ hΦ' h0 hK hfix hcentre).comingFrom a = m.comingFrom a := by
  ext p
  refine tendsto_congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  exact D.twistCollar_of_nonpos hΦ hΦ' h0 hK hfix hcentre (z := (p, t)) ht

/-- The orbits over points outside the side are kept. -/
theorem twistSurface_collar_of_notMem {p : m.surface.carrier} (hp : p ∉ D.side) (t : ℝ) :
    (D.twistSurface hΦ hΦ' h0 hK hfix hcentre).collar (p, t) = m.collar (p, t) := by
  change (D.twistFlow hΦ hΦ' h0 hK hfix hcentre).flow t (m.collar (p, 0)) = _
  rw [D.twistFlow_of_notMem hΦ hΦ' h0 hK hfix hcentre (mt D.collar_mem_range_param_iff.1 hp),
    m.flow_collar, add_zero]

/-- The upper curves: unchanged outside the side, carried by the end of the isotopy inside. -/
theorem comingFrom_reverse_twistSurface {a : M.carrier} (ha : a ∈ H.zeros 2) :
    (D.twistSurface hΦ hΦ' h0 hK hfix hcentre).reverse.comingFrom a =
      (m.reverse.comingFrom a \ D.side) ∪
        D.foot '' {w | w ≠ 0 ∧ (Φ 1).symm w ≠ 0 ∧
          D.foot ((Φ 1).symm w) ∈ m.reverse.comingFrom a} := by
  set H' := D.twistFlow hΦ hΦ' h0 hK hfix hcentre
  have hmem : ∀ p, p ∈ (D.twistSurface hΦ hΦ' h0 hK hfix hcentre).reverse.comingFrom a ↔
      Tendsto (fun t => H'.flow t (m.collar (p, 0))) atTop (𝓝 a) := fun p => by
    refine (mem_reverse_comingFrom_iff _).trans ?_
    simp [twistSurface, twistCollar, H'.isFlow.map_zero, H']
  have hin : ∀ w, w ≠ 0 →
      (D.foot w ∈ (D.twistSurface hΦ hΦ' h0 hK hfix hcentre).reverse.comingFrom a
      ↔ (Φ 1).symm w ≠ 0 ∧ D.foot ((Φ 1).symm w) ∈ m.reverse.comingFrom a) := fun w hw => by
    have hneg : -D.height w ≤ 0 := by linarith [D.height_pos hw]
    have key : Tendsto (fun t => H'.flow t (m.collar (D.foot w, 0))) atTop (𝓝 a) ↔
        Tendsto (fun t => H.flow t (D.param ((Φ 1).symm w, -D.height w))) atTop (𝓝 a) := by
      refine tendsto_congr' ?_
      filter_upwards [eventually_ge_atTop (1 + D.height w)] with t ht
      rw [D.collar_foot_zero hw, ← collarTwistMap_of_nonpos (hΦ := hΦ) (hΦ' := hΦ') h0
        (z := (w, -D.height w)) hneg, D.twistFlow_param hΦ hΦ' h0 hK hfix hcentre,
        collarTwistMap_of_one_le (by linarith : (1 : ℝ) ≤ t + -D.height w), D.flow_param]
    refine (hmem _).trans (key.trans ?_)
    by_cases hw' : (Φ 1).symm w = 0
    · refine iff_of_false (fun h => ?_) fun h => h.1 hw'
      rw [hw'] at h
      obtain ⟨b, hb, hb'⟩ := D.tendsto_centre_atTop (-D.height w)
      have h23 := tendsto_nhds_unique h hb'
      refine LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one (H := H.toLinearZeroFlow.reverse)
        (p := a) ?_ ?_
      · rwa [LinearZeroFlow.reverse_zeros _ (by omega)]
      · rw [LinearZeroFlow.reverse_zeros _ (by omega), h23]
        exact hb
    · rw [and_iff_right hw', mem_reverse_comingFrom_iff, D.collar_foot_zero hw',
        ← H.toLinearZeroFlow.tendsto_atTop_flow_iff
          (D.height w - D.height ((Φ 1).symm w)) (x := D.param ((Φ 1).symm w, _)),
        D.flow_param]
      ring_nf
  ext p
  by_cases hp : p ∈ D.side
  · obtain ⟨w, hw, rfl⟩ := hp
    refine (hin w hw).trans ⟨fun h => .inr ⟨w, ⟨hw, h⟩, rfl⟩, ?_⟩
    rintro (⟨-, h⟩ | ⟨w', ⟨hw', h⟩, e⟩)
    · exact absurd ⟨w, hw, rfl⟩ h
    · rwa [D.injOn_foot hw' hw e] at h
  · refine (hmem p).trans ?_
    have : Tendsto (fun t => H'.flow t (m.collar (p, 0))) atTop (𝓝 a) ↔
        Tendsto (fun t => H.flow t (m.collar (p, 0))) atTop (𝓝 a) := tendsto_congr fun t =>
      D.twistFlow_of_notMem hΦ hΦ' h0 hK hfix hcentre (mt D.collar_mem_range_param_iff.1 hp) t
    refine this.trans (m.mem_reverse_comingFrom_iff.symm.trans ⟨fun h => .inl ⟨h, hp⟩, ?_⟩)
    rintro (h | ⟨w, ⟨hw, -⟩, e⟩)
    · exact h.1
    · exact absurd ⟨w, hw, e⟩ hp

end BranchDisc

end Canon.HeegaardFlow.MiddleSurface
