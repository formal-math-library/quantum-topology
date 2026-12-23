import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CancelIteration
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.EqualGenus
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSides
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ReversedRegluing
import Canon.Other.Proofs.Lemmas.Manifold.PointPush.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarSeparation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides

/-!
# The standard setting of layered links

A flow of genus `g` on the sphere with one source and one sink, turned so that the sink is the
pole, gives a collar of its middle surface in space, a lower system of curves bounding discs
below it and an upper one bounding discs above. A word of twists presents a middle surface when a
diffeomorphism carries the image of the lower system under the word to curves bounding below and
the upper system to curves bounding above.

## Main definitions

* `SignedBand.IsPositive o b`: the band preserves orientations;
* `HeegaardFlow.MiddleSurface.SaddleBands.cutVertex`: the cores as a maximal cut system;
* `StandardSetting g`: the flow on the sphere with its bands, collar and two systems;
* `StandardSetting.IsDual T`: the two systems are dual;
* `StandardSetting.PresentsMiddle T w m`: the word presents the middle surface.

## Main results

* `exists_standardSetting`: there is a standard setting of every genus.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

section Positive

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The band carries the orientation of the plane to that of the surface. -/
def SignedBand.IsPositive (o : ManifoldOrientation (𝓡 2) F) (b : SignedBand F) : Prop :=
  ∀ p, PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p).toLinearMap
    (prodOrientation realOrientation realOrientation) (o.orient (b.band p))

end Positive

namespace HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

variable {m}

/-- Besides the cores of all saddles there is room for no further curve. -/
theorem SaddleBands.not_isPreconnected_compl_core_sdiff (B : m.SaddleBands) {n : ℕ}
    (e : Fin n ≃ H.zeros 1) (γ : SimpleClosedCurve (𝓡 2) m.surface.carrier)
    (hγ : ∀ i, Disjoint (B.core (e i)).range γ.range) :
    ¬ IsPreconnected ((⋃ i, (B.core (e i)).range)ᶜ \ γ.range) := by
  intro hpre
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (H.card_zeros_zero.symm ▸ Nat.one_pos)
  obtain ⟨g, hg, hfin⟩ := m.exists_isEmbedding_sphere hp
  have hU : (⋃ i, (B.core (e i)).range)ᶜ = m.comingFrom p := by
    rw [← B.compl_iUnion_core hp]
    exact congrArg compl (iUnion_congr_of_surjective e e.surjective fun _ => rfl)
  rw [hU] at hpre
  obtain ⟨f, hf, hfi, hfr⟩ := γ.exists_circleMap
  have hmem : ∀ z, f z ∈ m.comingFrom p := fun z => by
    rw [← hU]
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun i hi => disjoint_left.1 (hγ i) hi (hfr ▸ mem_range_self z)
  refine not_isConnected_compl_range_of_planar hg hfin
    (f := fun z => (⟨f z, hmem z⟩ : m.comingFrom p))
    (hf.subtype_mk _) (fun z z' h => hfi (congrArg Subtype.val h)) ?_
  have himg : Subtype.val '' (range fun z => (⟨f z, hmem z⟩ : m.comingFrom p))ᶜ =
      m.comingFrom p \ γ.range := by
    ext w
    constructor
    · rintro ⟨⟨w, hw⟩, hne, rfl⟩
      exact ⟨hw, fun h => hne (by rw [← hfr] at h; obtain ⟨z, rfl⟩ := h; exact ⟨z, rfl⟩)⟩
    · rintro ⟨hw, hne⟩
      exact ⟨⟨w, hw⟩, fun ⟨z, hz⟩ => hne (hfr ▸ ⟨z, congrArg Subtype.val hz⟩), rfl⟩
  refine ⟨?_, ?_⟩
  · -- the planar part is not swallowed by the curve
    have hopen : IsOpen (m.comingFrom p) := by
      rw [← hU]
      refine (isClosed_iUnion_of_finite fun i => ?_).isOpen_compl
      obtain ⟨c, hc, -, hcr⟩ := (B.core (e i)).exists_circleMap
      exact hcr ▸ (isCompact_range hc).isClosed
    obtain ⟨z, hz⟩ := (hU ▸ (B.isCutSystem_core e e.injective).2.nonempty :
      (m.comingFrom p).Nonempty)
    have hint : interior γ.range = ∅ :=
      interior_eq_empty_of_subset_curves (I := 𝓡 2) (ι := Unit) (γ := fun _ => γ.toFun)
        (s := fun _ => univ) (by simp)
        (fun _ t _ => (γ.contMDiff_toFun t).of_le (by simp))
        (by simp [SimpleClosedCurve.range, image_univ, iUnion_const])
    rw [nonempty_compl]
    intro h
    have hsub : m.comingFrom p ⊆ γ.range := fun w hw => by
      obtain ⟨u, hu⟩ := h.ge (mem_univ (⟨w, hw⟩ : m.comingFrom p))
      exact hfr ▸ ⟨u, congrArg Subtype.val hu⟩
    exact (eq_empty_iff_forall_notMem.1 hint z) (interior_maximal hsub hopen hz)
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact hpre

/-- The cores of all saddles of index one, as a maximal cut system. -/
def SaddleBands.cutVertex (B : m.SaddleBands) {n : ℕ} (e : Fin n ≃ H.zeros 1) :
    CutVertex n m.surface.carrier where
  curve i := B.core (e i)
  isCutSystem := B.isCutSystem_core e e.injective
  maximal := B.not_isPreconnected_compl_core_sdiff e

end HeegaardFlow.MiddleSurface

/-- On a connected manifold an orientation-preserving diffeomorphism carries any point to any
other. -/
theorem exists_orientationPreserving_apply_eq {M : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] (a b : M.carrier) :
    ∃ R : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving M.orientation M.orientation R ∧ R a = b := by
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨Φ, hΦ, h0, -, q, hq, -⟩ :=
    PointPush.isCarried (E := EuclideanSpace ℝ (Fin 3)) (PathConnectedSpace.somePath a b)
  refine ⟨Φ 1, fun w => ?_, by simpa using (hq 1).symm.trans q.target⟩
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  refine preservesOrientation_family (f := fun z : ℝ × M.carrier => Φ z.1 z.2)
    (fun t => (hΦ.of_le (by simp)).contMDiffAt) (fun t => ?_) _ M.orientation ?_
  · exact bijective_differential_of_leftInverse ((Φ t).contMDiff.mdifferentiableAt (by simp))
      ((Φ t).symm.contMDiff.mdifferentiableAt (by simp)) (Φ t).symm_apply_apply
  · rw [show (fun v => Φ 0 v) = id from funext h0, h0]
    exact isOrientationPreserving_id M.orientation w

/-- The standard setting of genus `g`: a flow on the sphere with `g` saddles of either index and
one source and one sink, its middle surface with bands about the feet of the saddles, and an
orientation-preserving diffeomorphism carrying the sink to the pole. -/
structure StandardSetting (g : ℕ) where
  /-- The flow. -/
  flow : HeegaardFlow orientedSphereThree
  /-- Its middle surface. -/
  middle : flow.MiddleSurface
  /-- The bands of the saddles of index one. -/
  lowBands : middle.SaddleBands
  /-- The bands of the saddles of index two. -/
  highBands : middle.reverse.SaddleBands
  /-- The numbering of the saddles of index one. -/
  lowIndex : Fin g ≃ flow.zeros 1
  /-- The numbering of the saddles of index two. -/
  highIndex : Fin g ≃ flow.reverse.zeros 1
  /-- The map carrying the sink to the pole. -/
  turn : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree
  turn_oriented :
    IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) turn
  turn_sink : ∀ p ∈ flow.zeros 3, turn p = SphereThree.northPole

namespace StandardSetting

variable {g : ℕ} (T : StandardSetting g)

/-- The surface. -/
abbrev Surface : Type := T.middle.surface.carrier

/-- Its orientation. -/
abbrev orientation : ManifoldOrientation (𝓡 2) T.Surface := T.middle.surface.orientation

/-- No point of the collar goes to the pole. -/
theorem turn_collar_ne_northPole (z : T.Surface × ℝ) :
    T.turn (T.middle.collar z) ≠ SphereThree.northPole := fun h => by
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (T.flow.card_zeros_three.symm ▸ Nat.one_pos)
  have he : T.middle.collar z = p := T.turn.injective (h.trans (T.turn_sink p hp).symm)
  exact (T.middle.range_eq ▸ mem_range_self z :
    T.middle.collar z ∈ (T.flow.lowGraph ∪ T.flow.highGraph)ᶜ) (.inr (.inl (he ▸ hp)))

/-- The collar in space. -/
def layerCollar : LayerCollar T.Surface where
  toFun z := ofSphereThree (T.turn (T.middle.collar z))
  isLocalDiffeomorph z := by
    have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
        fun y => ofSphereThree (T.turn (T.middle.collar y)) :=
      contMDiffOn_ofSphereThree.comp_contMDiff
        (T.turn.contMDiff.comp T.middle.isLocalDiffeomorph.contMDiff)
        fun y => T.turn_collar_ne_northPole y
    refine (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _).of_comp hc.continuous.continuousAt ?_
    rw [show toSphereThree ∘ (fun y => ofSphereThree (T.turn (T.middle.collar y))) =
      T.turn ∘ T.middle.collar from
      funext fun y => toSphereThree_ofSphereThree (T.turn_collar_ne_northPole y)]
    exact (T.middle.isLocalDiffeomorph z).comp _ _ (T.turn.isLocalDiffeomorph _)
  injective a b h := T.middle.injective (T.turn.injective (by
    have h' := congrArg toSphereThree h
    rwa [toSphereThree_ofSphereThree (T.turn_collar_ne_northPole a),
      toSphereThree_ofSphereThree (T.turn_collar_ne_northPole b)] at h'))

/-- The lower system: the cores of the saddles of index one. -/
def lowVertex : CutVertex g T.Surface := T.lowBands.cutVertex T.lowIndex

/-- The upper system: the cores of the saddles of index two. -/
def highVertex : CutVertex g T.Surface := T.highBands.cutVertex T.highIndex

/-- The two systems are dual: each lower curve meets the upper curve of the same number once,
transversally, and misses the other upper curves. -/
def IsDual : Prop :=
  (∀ i, (T.lowVertex.curve i).MeetsOnce (T.highVertex.curve i)) ∧
    ∀ i j, i ≠ j → Disjoint (T.lowVertex.curve i).range (T.highVertex.curve j).range

/-- A diffeomorphism of the surfaces carries the image of the lower system under the word to
curves bounding discs below, and the upper system to curves bounding discs above. -/
def PresentsMiddle (w : List (SignedBand T.Surface)) {M : ClosedOrientedManifold 3}
    {H : HeegaardFlow M} (m : H.MiddleSurface) : Prop :=
  ∃ f : T.Surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier,
    IsOrientationPreserving T.orientation m.surface.orientation f ∧
      BoundDisjointDiscsIn m.lowSide (fun i => (fun p => m.collar (f p, 0)) ''
          (TwistWord.toDiffeomorph w '' (T.lowVertex.curve i).range)) ∧
        BoundDisjointDiscsIn m.highSide
          fun i => (fun p => m.collar (f p, 0)) '' (T.highVertex.curve i).range

/-- A word presenting a middle surface presents the side below it. -/
theorem PresentsMiddle.presentsSplitting {w : List (SignedBand T.Surface)}
    {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}
    (h : T.PresentsMiddle w m) :
    PresentsSplitting T.orientation (fun i => T.lowVertex.curve i)
      (fun i => T.highVertex.curve i) w M.orientation m.lowSide := by
  obtain ⟨f, hf, hd₁, hd₂⟩ := h
  set P := f.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  refine ⟨m.collar ∘ P, ⟨fun z => (P.isLocalDiffeomorph z).comp _ _ (m.isLocalDiffeomorph _),
    m.injective.comp P.injective, fun p t => ?_, m.isOpen_lowSide, ?_⟩, fun z => ?_, hd₁,
    m.closure_lowSide.2.symm ▸ hd₂⟩
  · change m.collar (f p, t) ∈ m.lowSide ↔ _
    refine ⟨fun h' => ?_, fun ht => .inr ⟨(f p, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
    rcases h' with h' | ⟨⟨q, s⟩, ⟨-, hs⟩, e⟩
    · exact absurd (Or.inl h') (m.range_eq ▸ mem_range_self (f p, t) :
        m.collar (f p, t) ∈ (H.lowGraph ∪ H.highGraph)ᶜ)
    · have e' : s = t := congrArg Prod.snd (m.injective e)
      exact e' ▸ hs
  · rw [m.closure_lowSide.1, image_comp]
    congr 1
    ext ⟨q, s⟩
    exact ⟨fun hs => ⟨(f.symm q, s), ⟨mem_univ _, hs.2⟩, Prod.ext (f.apply_symm_apply q) rfl⟩,
      fun ⟨z, hz, e⟩ => ⟨mem_univ _, e ▸ hz.2⟩⟩
  · exact PreservesOrientationAt.comp (g := m.collar)
      (o' := m.surface.orientation.prod ManifoldOrientation.real) (m.preservesOrientation _)
      (IsOrientationPreserving.prodMap hf (fun t => preservesOrientationAt_id t)
        (f.mdifferentiable (by simp)) mdifferentiable_id z)
      (m.isLocalDiffeomorph.mdifferentiable (by simp) _) (P.mdifferentiable (by simp) _)

end StandardSetting

/-- There is a standard setting of every genus. -/
theorem exists_standardSetting (g : ℕ) : Nonempty (StandardSetting g) := by
  have : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨S, hS⟩ := exists_heegaardFlow_sphere g
  obtain ⟨s⟩ := S.nonempty_middleSurface
  have := s.connectedSpace
  obtain ⟨B⟩ := s.nonempty_saddleBands
  obtain ⟨B'⟩ := s.reverse.nonempty_saddleBands
  have h1 : (S.zeros 1).card = g := by
    simp only [LinearZeroFlow.genus, S.card_zeros_zero] at hS
    omega
  have h2 : (S.reverse.zeros 1).card = g := by
    rw [show S.reverse.zeros 1 = S.zeros 2 from S.toLinearZeroFlow.reverse_zeros (by norm_num),
      s.card_zeros_two_eq fun n x y hx hy => ?_, h1]
    obtain ⟨T, hTg, h⟩ := exists_isTwistGenerated_image_eq s.surface.orientation hx hy
    exact ⟨T, hTg.contMDiff.continuous, hTg.bijective, h⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 S.card_zeros_three
  obtain ⟨R, hR, hRp⟩ := exists_orientationPreserving_apply_eq (M := orientedSphereThree) p
    SphereThree.northPole
  exact ⟨⟨S, s, B, B', (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h1)).symm,
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h2)).symm, R, hR,
    fun q hq => by
      rw [hp, Finset.mem_singleton] at hq
      exact hq ▸ hRp⟩⟩

end Canon
