/-
The gluing cut out of a sum at two balls.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.EndCut
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.GermMeridian
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.SumBand

/-!
# The gluing of a sum at two balls

The complement of the new link of a sum at two balls is glued linearly from the complement of the
old link and a connected band piece, the image of the solid tori of the two points less their
cores and the balls.  The meridians of the old link go to meridians of the new one: on a component
through one of the points, as the map carries the component along a component of the new link
near a point off the balls.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_thinTube`: tubes thin enough to be kept.
* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_gluing`: the gluing.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {L' : Link (𝓡 3) Y m} {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M}
  {oY : Manifold.Orientation (𝓡 3) Y}

namespace BallSum

variable (S : BallSum T o L' oY)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y] in
/-- A point of a solid torus outside the unit tube is outside the balls. -/
theorem mem_outside_of_one_le (i : Fin n) (a : ℝ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    T i (a, w) ∈ S.outside := by
  by_contra h
  obtain ⟨k, ⟨b, v⟩, hv, e⟩ := mem_iUnion.1 (S.compl_outside_subset h)
  exact absurd hw (not_le.2 ((T.injective e).2.1 ▸ hv))

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y] in
/-- The components which miss the two points miss the balls. -/
theorem apply_mem_outside {i : Fin n} (hi : ∀ k, S.comp k ≠ i) (t : ℝ) : L₀ i t ∈ S.outside := by
  by_contra h
  obtain ⟨k, ⟨b, v⟩, -, e⟩ := mem_iUnion.1 (S.compl_outside_subset h)
  rw [← T.core i t] at e
  exact hi k (T.injective e).1

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y] in
/-- The disc over a point of a component off the balls is off the balls. -/
theorem slice_mem_outside {i : Fin n} {t : ℝ} (h : L₀ i t ∈ S.outside) (w : ℂ) :
    T i (t, w) ∈ S.outside := by
  intro hmem
  obtain ⟨k, X, hX, e⟩ := mem_iUnion.1 hmem
  obtain ⟨hi, -, z, hz⟩ := T.injective e
  refine h (mem_iUnion.2 ⟨k, (X.1, 0), ?_, ?_⟩)
  · have hX' : X.1 ^ 2 + ‖X.2‖ ^ 2 ≤ 1 := hX
    show X.1 ^ 2 + ‖(0 : ℂ)‖ ^ 2 ≤ 1
    rw [norm_zero]
    nlinarith [sq_nonneg ‖X.2‖]
  · rw [← T.core i t]
    exact T.apply_eq_iff.2 ⟨hi, smul_zero _, z, hz⟩

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y] in
theorem injOn_outside : InjOn S.toFun S.outside :=
  S.injOn.mono S.outside_subset_domain

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y] in
theorem notMem_halfBalls_of_mem_outside {x : M} (hx : x ∈ S.outside) :
    x ∉ ⋃ k, ballChart T (S.comp k) (S.base k) S.size '' {X | sizeSq X ≤ 1 / 4} :=
  S.notMem_halfBalls fun h => hx <| iUnion_mono
    (fun _ => image_mono fun X (hX : sizeSq X < 1) => (show sizeSq X ≤ 1 from hX.le)) h

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y] in
/-- The two components, listed without repetition. -/
theorem exists_slot : ∃ (r : ℕ) (slot : Fin r ↪ Fin n), range slot = range S.comp := by
  classical
  exact ⟨_, ((Finset.univ.image S.comp).orderEmbOfFin rfl).toEmbedding, by simp⟩

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y] in
private theorem iUnion_slot {r : ℕ} {slot : Fin r ↪ Fin n} (h : range slot = range S.comp)
    (A : Fin n → Set M) : ⋃ j, A (slot j) = ⋃ k, A (S.comp k) := by
  rw [← biUnion_range, h, biUnion_range]

/-- The components of the balls and their kept partners, for a listing. -/
private def keptEmb {r : ℕ} {slot : Fin r ↪ Fin n} (h : range slot = range S.comp)
    (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m) : {i // i ∉ range slot} ↪ Fin m where
  toFun i := kept ⟨i.1, fun k hk => i.2 (h.ge ⟨k, hk⟩)⟩
  inj' _ _ e := Subtype.ext (congrArg Subtype.val (kept.injective e) :)

omit [SecondCountableTopology Y] [CompactSpace Y] [SecondCountableTopology M] in
/-- **Tubes thin enough to be kept** by `BallSum.exists_gluing`. -/
theorem exists_thinTube (T' : Tube L') (hT' : T'.PreservesOrientation oY)
    (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t) :
    ∃ T₁ : Tube L', T₁.PreservesOrientation oY ∧ (∀ i, range (T₁ i) ⊆ range (T' i)) ∧
      (∀ i, range (T₁ (kept i)) ⊆ S.toFun '' (S.outside ∩ range (T i.1))) ∧
      ∀ j ∉ range kept, range (T₁ j) ⊆
        (S.toFun '' (⋃ k, T (S.comp k) '' {p | ‖p.2‖ < 1})ᶜ)ᶜ := by
  obtain ⟨r, slot, hslot⟩ := S.exists_slot
  have hi : ∀ i : {i // i ∉ range slot}, ∀ k, S.comp k ≠ i.1 := fun i k hk =>
    i.2 (hslot.ge ⟨k, hk⟩)
  obtain ⟨T₁, hT₁, hsub, hk, hf⟩ := exists_endTube S.isOpen_outside
    (fun x hx => S.isLocalDiffeomorphAt x (S.notMem_halfBalls_of_mem_outside hx)) T T' hT' slot
    (S.keptEmb hslot kept) (fun i t => ⟨S.apply_mem_outside (hi i) t, hkept ⟨i.1, hi i⟩ t⟩)
    (S.compl_outside_subset.trans (S.iUnion_slot hslot fun i => T i '' {p | ‖p.2‖ < 1}).ge)
    fun x hx => (S.mem_carrier_iff x (S.notMem_halfBalls_of_mem_outside hx)).1
  refine ⟨T₁, hT₁, hsub, fun i => hk ⟨i.1, fun h => ?_⟩, fun j hj => ?_⟩
  · rw [hslot] at h
    obtain ⟨k, hk'⟩ := h
    exact i.2 k hk'
  · rw [← S.iUnion_slot hslot fun i => T i '' {p | ‖p.2‖ < 1}]
    exact hf j fun ⟨i, e⟩ => hj ⟨_, e⟩

/-- **The gluing cut out of a sum at two balls.**  The tube of the new link is kept; the band
piece is connected; every meridian of the old link goes to one of the new. -/
theorem exists_gluing (hT : T.PreservesOrientation o) (T' : Tube L')
    (hT' : T'.PreservesOrientation oY) (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t)
    (hkeptT : ∀ i, range (T' (kept i)) ⊆ S.toFun '' (S.outside ∩ range (T i.1)))
    (hfreeT : ∀ j ∉ range kept, range (T' j) ⊆
      (S.toFun '' (⋃ k, T (S.comp k) '' {p | ‖p.2‖ < 1})ᶜ)ᶜ)
    (hdir : ∀ k, ∃ t₀ j θ r, 0 < r ∧ HasDerivAt θ r t₀ ∧ L₀ (S.comp k) t₀ ∈ S.outside ∧
      ∀ᶠ t in 𝓝 t₀, S.toFun (L₀ (S.comp k) t) = L' j (θ t)) :
    ∃ (T₀ : Tube L₀) (B : TorusManifold)
      (G : TorusGluing (linkPiece T₀ o) B (linkPiece T' oY)),
      T₀.PreservesOrientation o ∧ (∀ k, T₀ (S.comp k) = T (S.comp k)) ∧
      (∀ i p, T₀ i.1 p ∈ S.outside ∧ S.toFun (T₀ i.1 p) = T' (kept i) p) ∧
      G.IsLinear ∧ range G.slot₁ = range S.comp ∧
      (∀ k, G.seamMap k = Diffeomorph.refl _ _ _) ∧
      (∀ x : L₀.complement, (x : M) ∉ ⋃ k, range (T (S.comp k)) →
        ((G.incl₁ x).1 : Y) = S.toFun x) ∧
      (∃ f : C(ℝ, ℝ), ContDiff ℝ ∞ f ∧ (∀ s, 0 < deriv f s) ∧ (∀ s, f s < 0) ∧ ∀ k p,
        ((G.incl₁ (punctEnd T₀ (S.comp k) p)).1 : Y) =
          S.toFun (punctMap T (S.comp k) (p.1, f p.2))) ∧
      (∀ y : L'.complement, y ∈ range G.incl₂ ↔ (y : Y) ∈ S.toFun '' S.band) ∧
      ConnectedSpace B.carrier ∧
      ∀ i, ∃ j, G.inclH₁ (linkMeridian T₀ o i) = linkMeridian T' oY j := by
  obtain ⟨r, slot, hslot⟩ := S.exists_slot
  have hi : ∀ i : {i // i ∉ range slot}, ∀ k, S.comp k ≠ i.1 := fun i k hk =>
    i.2 (hslot.ge ⟨k, hk⟩)
  have htori := S.iUnion_slot hslot fun i => T i '' {p | ‖p.2‖ < 1}
  obtain ⟨T₀, K, hT₀, hslot₀, hkept₀, hKslot, hK⟩ := exists_endCut_of_thin S.isOpen_outside
    S.injOn_outside (fun x hx => S.isLocalDiffeomorphAt x (S.notMem_halfBalls_of_mem_outside hx))
    (fun x hx => S.preservesAt x (S.notMem_halfBalls_of_mem_outside hx)) T hT T' hT' slot
    (S.keptEmb hslot kept) (fun i t => ⟨S.apply_mem_outside (hi i) t, hkept ⟨i.1, hi i⟩ t⟩)
    (S.compl_outside_subset.trans htori.ge)
    (fun x hx => (S.mem_carrier_iff x (S.notMem_halfBalls_of_mem_outside hx)).1)
    (fun i => hkeptT ⟨i.1, hi i⟩) fun j hj => by
      rw [htori]
      exact hfreeT j fun ⟨i, e⟩ => hj ⟨⟨i.1, fun h => by
        rw [hslot] at h
        obtain ⟨k, hk⟩ := h
        exact i.2 k hk⟩, e⟩
  obtain ⟨B, G, hlin, hG₁, hseam, hoff, ⟨f, hfs, hfd, hf, hend⟩, hB⟩ := K.exists_gluing
  rw [hslot] at hKslot
  have hcomp : ∀ k, T₀ (S.comp k) = T (S.comp k) := fun k => by
    obtain ⟨j, hj⟩ : S.comp k ∈ range slot := hslot ▸ ⟨k, rfl⟩
    rw [← hj, hslot₀]
  have hout : ∀ i, (∀ k, S.comp k ≠ i) → i ∉ range slot := fun i h h' => by
    rw [hslot] at h'
    obtain ⟨k, hk⟩ := h'
    exact h k hk
  -- the ends of the two components
  have hends : ∀ x : L₀.complement,
      (x : M) ∈ ⋃ k, range (T (S.comp k)) ↔
        ∃ j, x ∈ range ((linkPiece T₀ o).torusEnd (K.slot j)) := fun x => by
    constructor
    · intro h
      obtain ⟨k, ⟨a, w⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨j, hj⟩ : S.comp k ∈ range K.slot := hKslot ▸ ⟨k, rfl⟩
      refine ⟨j, ?_⟩
      have hw : w ≠ 0 := fun hw => (Link.mem_complement L₀ _).1 x.2 (S.comp k) a
        (by rw [← T.core, ← hw, e])
      obtain ⟨p, -, hp⟩ : (x : M) ∈ punctMap T₀ (S.comp k) '' {_p | True} := by
        rw [image_punctMap T₀ (S.comp k) fun _ => True, hcomp]
        exact ⟨(a, w), ⟨hw, trivial⟩, e⟩
      rw [hj]
      exact ⟨p, Subtype.ext hp⟩
    · rintro ⟨j, p, rfl⟩
      obtain ⟨k, hk⟩ : K.slot j ∈ range S.comp := hKslot ▸ ⟨j, rfl⟩
      refine mem_iUnion.2 ⟨k, ?_⟩
      show punctMap T₀ (K.slot j) p ∈ _
      rw [← hk, punctMap, hcomp]
      exact ⟨_, rfl⟩
  have hincl : ∀ x : L₀.complement, (x : M) ∉ ⋃ k, range (T (S.comp k)) →
      ((G.incl₁ x).1 : Y) = S.toFun x := fun x hx => by
    rw [hoff x fun j hj => hx ((hends x).2 ⟨j, hj⟩)]
    exact hK x (S.compl_tori_subset_outside hx)
  have hinclEnd : ∀ k p, ((G.incl₁ (punctEnd T₀ (S.comp k) p)).1 : Y) =
      S.toFun (punctMap T (S.comp k) (p.1, f p.2)) := fun k p => by
    obtain ⟨j, hj⟩ : S.comp k ∈ range K.slot := hKslot ▸ ⟨k, rfl⟩
    have e : punctMap T₀ (S.comp k) (p.1, f p.2) = punctMap T (S.comp k) (p.1, f p.2) := by
      rw [punctMap, punctMap, hcomp]
    have h := hend j p
    rw [hj] at h
    refine (congrArg Subtype.val h).trans ((hK _ ?_).trans (congrArg S.toFun e))
    show punctMap T₀ (S.comp k) (p.1, f p.2) ∈ S.outside
    rw [e, punctMap]
    refine S.mem_outside_of_one_le _ _ ?_
    rw [norm_exp_smul]
    exact Real.one_le_exp (neg_nonneg.2 (hf _).le)
  -- the band
  have hrange : ∀ y : L'.complement,
      y ∈ range G.incl₂ ↔ (y : Y) ∈ S.toFun '' S.band := fun y => by
    rw [hB, S.mem_image_band_iff y]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : (x.1 : M) ∉ ⋃ k, range (T (S.comp k)) := fun h =>
        hx (mem_iUnion.2 ((hends x).1 h))
      exact ⟨x.1, hx', (hK x (S.compl_tori_subset_outside hx')).symm⟩
    · rintro ⟨a, ha, e⟩
      have hao := S.compl_tori_subset_outside ha
      have hac : a ∈ L₀.complement := (Link.mem_complement L₀ _).2 fun i t h =>
        absurd ((S.mem_carrier_iff a (S.notMem_halfBalls_of_mem_outside hao)).2
          (mem_iUnion.2 ⟨i, t, h⟩)) fun h' => by
            obtain ⟨j, s, hs⟩ := mem_iUnion.1 h'
            exact (Link.mem_complement L' _).1 y.2 j s (hs.trans e)
      refine ⟨⟨a, hac⟩, fun h => ha ((hends ⟨a, hac⟩).2 (mem_iUnion.1 h)), ?_⟩
      exact Subtype.ext ((hK ⟨a, hac⟩ hao).trans e)
  have hconn : ConnectedSpace B.carrier := by
    have hi₂ : Topology.IsInducing fun b => ((G.incl₂ b).1 : Y) :=
      Topology.IsInducing.subtypeVal.comp G.isOpenEmbedding_incl₂.isInducing
    have him : (fun b => ((G.incl₂ b).1 : Y)) '' univ = S.toFun '' S.band := by
      ext y
      constructor
      · rintro ⟨b, -, rfl⟩
        exact (hrange _).1 ⟨b, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨b, hb⟩ := (hrange ⟨_, S.apply_mem_complement_of_mem_band hx⟩).2 ⟨x, hx, rfl⟩
        exact ⟨b, mem_univ _, congrArg Subtype.val hb⟩
    have h := S.isConnected_image_band
    rw [← him] at h
    exact connectedSpace_iff_univ.2 ⟨h.1.of_image, hi₂.isPreconnected_image.1 h.2⟩
  refine ⟨T₀, B, G, hT₀, hcomp, fun i p => hkept₀ ⟨i.1, hout i.1 i.2⟩ p, hlin,
    hG₁.trans hKslot, hseam, hincl,
    ⟨f, hfs, hfd, hf, hinclEnd⟩, hrange, hconn, fun i => ?_⟩
  -- the meridians
  have hcurve : ∀ j, (G.incl₁.comp (((linkPiece T₀ o).torus i).comp meridianCurve)).Homotopic
      (((linkPiece T' oY).torus j).comp meridianCurve) →
      G.inclH₁ (linkMeridian T₀ o i) = linkMeridian T' oY j := fun j h => by
    unfold linkMeridian
    rw [TorusGluing.inclH₁, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply,
      ← integralH1.map_comp_apply, ← integralH1.map_comp_apply, ContinuousMap.comp_assoc,
      integralH1.map_eq_of_homotopic h]
  by_cases hik : ∀ k, S.comp k ≠ i
  · refine ⟨kept ⟨i, hik⟩, hcurve _ ?_⟩
    rw [show G.incl₁.comp (((linkPiece T₀ o).torus i).comp meridianCurve) =
      ((linkPiece T' oY).torus (kept ⟨i, hik⟩)).comp meridianCurve from ?_]
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    show ((G.incl₁ (punctEnd T₀ i (((1 : Circle), z), 0))).1 : Y) =
      punctMap T' (kept ⟨i, hik⟩) (((1 : Circle), z), 0)
    rw [hincl _ ?_]
    · exact (hkept₀ ⟨i, hout i hik⟩ _).2
    · intro h
      obtain ⟨k, q, hq⟩ := mem_iUnion.1 h
      rw [← hcomp k] at hq
      exact hik k (T₀.injective hq).1
  push Not at hik
  obtain ⟨k, rfl⟩ := hik
  obtain ⟨t₀, j, θ, ρ, hρ, hθ, ht₀, hax⟩ := hdir k
  refine ⟨j, hcurve j ?_⟩
  obtain ⟨ε, hε, hε0⟩ := ((eventually_homotopic_meridian T hT T' hT' hρ hθ
    (S.isLocalDiffeomorphAt _ (S.notMem_halfBalls_of_mem_outside ht₀))
    (S.preservesAt _ (S.notMem_halfBalls_of_mem_outside ht₀)) hax).and self_mem_nhdsWithin).exists
  replace hε0 : 0 < ε := hε0
  -- the loops in the disc over `t₀` and far from the core
  let V : Type := {p : ℝ × ℂ // p.2 ≠ 0 ∧ T (S.comp k) p ∈ S.outside}
  have hVc : Continuous fun p : V => S.toFun (T (S.comp k) p.1) :=
    continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (f := fun p : V => T (S.comp k) p.1)
      (S.isLocalDiffeomorphAt _
        (S.notMem_halfBalls_of_mem_outside p.2.2)).contMDiffAt.continuousAt
      ((T.continuous _).comp continuous_subtype_val).continuousAt
  have hVm : ∀ p : V, S.toFun (T (S.comp k) p.1) ∈ L'.complement := fun p =>
    (Link.mem_complement L' _).2 fun i' t e => by
      obtain ⟨i'', u, hu⟩ := mem_iUnion.1 ((S.mem_carrier_iff _
        (S.notMem_halfBalls_of_mem_outside p.2.2)).1 (mem_iUnion.2 ⟨i', t, e⟩))
      rw [← T.core i'' u] at hu
      exact p.2.1 (T.injective hu).2.1.symm
  let Q : C(V, L'.complement) := ⟨fun p => ⟨_, hVm p⟩, hVc.subtype_mk _⟩
  set R : ℝ := Real.exp (-f 0) with hR
  have hR1 : 1 ≤ R := Real.one_le_exp (neg_nonneg.2 (hf _).le)
  have hR0 : ∀ (z : Circle) (a : ℝ), T (S.comp k) (a, R • (z : ℂ)) ∈ S.outside := fun z a =>
    S.mem_outside_of_one_le _ _ (hR1.trans_eq (norm_exp_smul (f 0) z).symm)
  have hVl : Continuous fun p : I × Circle => ((p.1 : ℝ) * t₀, R • (p.2 : ℂ)) :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
      ((continuous_subtype_val.comp continuous_snd).const_smul R)
  let l : I → C(Circle, V) := fun u =>
    ⟨fun z => ⟨((u : ℝ) * t₀, R • (z : ℂ)),
      smul_ne_zero (Real.exp_ne_zero _) (Circle.coe_ne_zero z), hR0 z _⟩,
      (hVl.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have h01 : (l 0).Homotopic (l 1) := ⟨{
    toFun := fun p => l p.1 p.2
    continuous_toFun := hVl.subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩
  have hpos : ∀ u : I, 0 < (1 - (u : ℝ)) * R + u * ε := fun u => by
    rcases u.2.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 u.2.2) (zero_le_one.trans hR1)]
  have hVs : Continuous fun p : I × Circle =>
      (t₀, ((1 - (p.1 : ℝ)) * R + p.1 * ε) • (p.2 : ℂ)) := by fun_prop
  let d : I → C(Circle, V) := fun u =>
    ⟨fun z => ⟨(t₀, ((1 - (u : ℝ)) * R + u * ε) • (z : ℂ)),
      smul_ne_zero (hpos u).ne' (Circle.coe_ne_zero z), S.slice_mem_outside ht₀ _⟩,
      (hVs.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have h12 : (d 0).Homotopic (d 1) := ⟨{
    toFun := fun p => d p.1 p.2
    continuous_toFun := hVs.subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩
  have hmid : l 1 = d 0 := ContinuousMap.ext fun z => Subtype.ext (by simp [l, d])
  have hstart : G.incl₁.comp (((linkPiece T₀ o).torus (S.comp k)).comp meridianCurve) =
      Q.comp (l 0) := ContinuousMap.ext fun z => Subtype.ext <| by
    show ((G.incl₁ (punctEnd T₀ (S.comp k) (((1 : Circle), z), 0))).1 : Y) =
      S.toFun (T (S.comp k) (((0 : I) : ℝ) * t₀, R • (z : ℂ)))
    rw [hinclEnd]
    simp [punctMap, R]
  rw [hstart]
  exact (ContinuousMap.Homotopic.comp (.refl Q) (h01.trans (hmid ▸ h12))).trans
    (hε _ fun z => by simp [Q, d])

end BallSum

end SeibergWitten.TorsionSide.BallCut

end
