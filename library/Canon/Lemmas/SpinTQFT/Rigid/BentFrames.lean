/-
Bent frames of a cylinder and the spin structure of the opposite surface.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.SpinTQFT.Rigid.SliceFrames
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.Manifold.FrameRotation
import Canon.Lemmas.Manifold.SpinReverse

/-!
# Bent frames

A frame of the surface with the opposite orientation, one vector negated, gives adapted frames of
the cylinder; half a turn in the plane of the segment and that vector carries them to the bent
frames, which have the segment backwards first and then the vectors of the frame.  These are the
frames of the ends of the bent cylinder.  A product spin structure may be marked so that the
turns have transport `1`; then it restricts on the bent frames to the spin structure of the
opposite surface.

## Main definitions

* `BordismB.reverseFrame M`, `BordismB.reverseSpin σ`: the opposite surface.
* `BordismB.bentFrame M`, `BordismB.turnValue q z`: the bent frames and the transports to them.
* `BordismB.IsBentProduct σ q`: a product structure with the turns marked trivially.

## Main results

* `BordismB.exists_isBentProduct`
* `BordismB.IsBentProduct.comap_bentTimeFrame`
* `BordismB.IsEndFrame.halfTurn`, `BordismB.IsSpinRestriction.elimCollar`
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB

/-- The index of the vector along a collar. -/
abbrev collarIndex : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1)))) :=
  Fin.cast finrank_euclideanSpace_fin.symm 0

/-- The index of the first vector along an end. -/
abbrev firstSliceIndex : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1)))) :=
  Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 2).succ

theorem collarIndex_ne : collarIndex ≠ firstSliceIndex := fun h =>
  (Fin.succ_ne_zero _).symm (Fin.cast_injective _ h)

variable (M : ClosedOrientedManifold 2)

/-- The frames of the opposite surface as frames of the surface, the first vector negated. -/
def reverseFrame : C(Manifold.OrientedFrameBundle M.reverse.orientation,
    Manifold.OrientedFrameBundle M.orientation) :=
  negSingle (fun x => (neg_neg (M.orientation.toFun x)).symm)
    (Fin.cast finrank_euclideanSpace_fin.symm 0)

theorem reverseFrame_injective : Injective (reverseFrame M) := fun p p' h => by
  have e : ∀ q, negSingle (o := M.orientation) (o' := M.reverse.orientation) (fun _ => rfl)
      (Fin.cast finrank_euclideanSpace_fin.symm 0) (reverseFrame M q) = q := fun q =>
    negSingle_negSingle _ (fun _ => rfl) _ q
  rw [← e p, h, e p']

variable {M}

theorem reverseFrame_entry_zero (p : Manifold.OrientedFrameBundle M.reverse.orientation) :
    (reverseFrame M p).1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0) =
      ⟨p.1.1, -vec p (Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 2))⟩ := by
  refine ((negSingle_entry _ _ p _).trans (if_pos rfl)).trans ?_
  rw [← totalSpaceMk_vec p]
  rfl

theorem reverseFrame_entry_one (p : Manifold.OrientedFrameBundle M.reverse.orientation) :
    (reverseFrame M p).1.2 (Fin.cast finrank_euclideanSpace_fin.symm 1) =
      p.1.2 (Fin.cast finrank_euclideanSpace_fin.symm (1 : Fin 2)) :=
  (negSingle_entry _ _ p _).trans
    (if_neg fun e => absurd (congrArg Fin.val e) (by simp))

/-- The spin structure of the opposite surface. -/
def reverseSpin (σ : Manifold.RigidSpinStructure M.orientation) :
    Manifold.RigidSpinStructure M.reverse.orientation :=
  .ofTransport (σ.transport.comap (reverseFrame M)) fun p i j hij => by
    obtain ⟨a, b, hab, e⟩ := exists_negSingle_comp_rotationLoop (o := M.reverse.orientation)
      (o' := M.orientation) (fun x => (neg_neg (M.orientation.toFun x)).symm)
      (Fin.cast finrank_euclideanSpace_fin.symm 0) p hij
    exact (σ.transport.toFun_congr _ (FundamentalGroup.circleLoop (rotationLoop
      (reverseFrame M p) a b hab)) fun t => DFunLike.congr_fun e _).trans
        (σ.map_rotationLoop _ _ _ _)

theorem transport_reverseSpin (σ : Manifold.RigidSpinStructure M.orientation) :
    (reverseSpin σ).transport = σ.transport.comap (reverseFrame M) :=
  rfl

variable (M)

/-- The turns from the adapted frames of the negated frames to the bent ones. -/
def turnMap : C(unitInterval × (Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle M.reverse.orientation),
    Manifold.OrientedFrameBundle (cylinder M).orientation) :=
  (rotateMap collarIndex firstSliceIndex collarIndex_ne).comp
    ⟨fun w => (cylinderFrame M (w.2.1, reverseFrame M w.2.2), Circle.exp (Real.pi * w.1)),
      ((cylinderFrame M).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((reverseFrame M).continuous.comp (continuous_snd.comp continuous_snd)))).prodMk
        (Circle.exp.continuous.comp
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))⟩

/-- The bent frames of the cylinder. -/
def bentFrame : C(Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle M.reverse.orientation,
    Manifold.OrientedFrameBundle (cylinder M).orientation) :=
  (turnMap M).comp ((ContinuousMap.const _ (1 : unitInterval)).prodMk (ContinuousMap.id _))

/-- The bent frames at one time. -/
def bentTimeFrame (t : Icc (0 : ℝ) 1) : C(Manifold.OrientedFrameBundle M.reverse.orientation,
    Manifold.OrientedFrameBundle (cylinder M).orientation) :=
  (bentFrame M).comp ((ContinuousMap.const _ t).prodMk (ContinuousMap.id _))

variable {M}

theorem bentFrame_apply
    (z : Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle M.reverse.orientation) :
    bentFrame M z = rotationLoop (cylinderFrame M (z.1, reverseFrame M z.2)) collarIndex
      firstSliceIndex collarIndex_ne (-1) := by
  show rotationLoop (cylinderFrame M (z.1, reverseFrame M z.2)) collarIndex firstSliceIndex
    collarIndex_ne (Circle.exp (Real.pi * ((1 : unitInterval) : ℝ))) = _
  rw [Set.Icc.coe_one, mul_one, Circle.exp_pi_eq_neg_one]

theorem bentFrame_injective : Injective (bentFrame M) := by
  intro z z' h
  rw [bentFrame_apply, bentFrame_apply] at h
  have e := congrArg
    (fun a => rotationLoop a collarIndex firstSliceIndex collarIndex_ne (-1)) h
  simp only [rotationLoop_halfTurn_halfTurn] at e
  have e' := cylinderFrame_injective M e
  exact Prod.ext (congrArg Prod.fst e' :) (reverseFrame_injective M (congrArg Prod.snd e' :))

/-- Bent frames are not adapted. -/
theorem bentFrame_ne_cylinderFrame
    (z : Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle M.reverse.orientation)
    (w : Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle M.orientation) :
    bentFrame M z ≠ cylinderFrame M w := by
  intro h
  rw [bentFrame_apply] at h
  have hw := (isAdapted_cylinderFrame w.1 w.2).2.1
  have hz := (isAdapted_cylinderFrame z.1 (reverseFrame M z.2)).2.1
  rw [← totalSpaceMk_vec] at hz
  rw [← h, ← totalSpaceMk_vec, vec_rotationLoop_neg_one_left] at hw
  have key : ∀ {x : (cylinder M).carrier} (v : TangentSpace (𝓡∂ (2 + 1)) x),
      (tangentMap (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ))
        (⟨x, -v⟩ : TangentBundle (𝓡∂ (2 + 1)) (cylinder M).carrier)).2 =
      -((tangentMap (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ))
        (⟨x, v⟩ : TangentBundle (𝓡∂ (2 + 1)) (cylinder M).carrier)).2 : ℝ) := fun v =>
    map_neg (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ)) _) v
  have h2 : (1 : ℝ) = -1 := hw.symm.trans ((key _).trans (congrArg Neg.neg hz))
  norm_num at h2

variable (M) in
/-- The turns at one time, as a homotopy. -/
def turnHomotopy (t : Icc (0 : ℝ) 1) :
    ((timeFrame M t).comp (reverseFrame M)).Homotopy (bentTimeFrame M t) where
  toContinuousMap := (turnMap M).comp
    ((ContinuousMap.fst).prodMk ((ContinuousMap.const _ t).prodMk ContinuousMap.snd))
  map_zero_left p := by
    show rotationLoop (cylinderFrame M (t, reverseFrame M p)) collarIndex firstSliceIndex
      collarIndex_ne (Circle.exp (Real.pi * ((0 : unitInterval) : ℝ))) = _
    rw [Set.Icc.coe_zero, mul_zero, Circle.exp_zero, rotationLoop_one]
    rfl
  map_one_left p := rfl

/-- The transport along a turn. -/
def turnValue (q : Manifold.RigidSpinStructure (cylinder M).orientation)
    (z : Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle M.reverse.orientation) : ℤˣ :=
  q.transport.toFun ((turnHomotopy M z.1).evalAt z.2)

/-- A product spin structure whose marks make the turns trivial. -/
def IsBentProduct (σ : Manifold.RigidSpinStructure M.orientation)
    (q : Manifold.RigidSpinStructure (cylinder M).orientation) : Prop :=
  IsProductSpin σ q ∧ ∀ z, turnValue q z = 1

/-- Marks changed off the adapted frames keep a product a product. -/
theorem IsProductSpin.gauge {σ : Manifold.RigidSpinStructure M.orientation}
    {q : Manifold.RigidSpinStructure (cylinder M).orientation} (h : IsProductSpin σ q)
    {u : Manifold.OrientedFrameBundle (cylinder M).orientation → ℤˣ}
    (hu : ∀ z, u (cylinderFrame M z) = 1) : IsProductSpin σ (q.gauge u) := by
  intro a b γ' p₁ p₂ γ hA
  have ha : u a = 1 := by
    rw [show a = γ' 0 from γ'.source.symm, eq_cylinderFrame (hA 0)]
    exact hu _
  have hb : u b = 1 := by
    rw [show b = γ' 1 from γ'.target.symm, eq_cylinderFrame (hA 1)]
    exact hu _
  show (u a)⁻¹ * q.toFun γ' * u b = σ.toFun γ
  rw [ha, hb, inv_one, one_mul, mul_one]
  exact h a b γ' p₁ p₂ γ hA

/-- **A product with trivial turns exists.** -/
theorem exists_isBentProduct (σ : Manifold.RigidSpinStructure M.orientation) :
    ∃ q, IsBentProduct σ q := by
  obtain ⟨q₀, hq₀⟩ := exists_isProductSpin σ
  let u := Function.extend (bentFrame M) (turnValue q₀) fun _ => 1
  have hu : ∀ w, u (cylinderFrame M w) = 1 := fun w =>
    Function.extend_apply' _ _ _ fun ⟨z, e⟩ => bentFrame_ne_cylinderFrame z w e
  refine ⟨q₀.gauge u, hq₀.gauge hu, fun z => ?_⟩
  have h0 : u ((timeFrame M z.1).comp (reverseFrame M) z.2) = 1 := hu _
  have h1 : u (bentTimeFrame M z.1 z.2) = turnValue q₀ z :=
    bentFrame_injective.extend_apply _ _ z
  show (u _)⁻¹ * q₀.transport.toFun ((turnHomotopy M z.1).evalAt z.2) * u _ = 1
  rw [h0, h1, inv_one, one_mul]
  exact Int.units_mul_self _

namespace IsBentProduct

variable {σ : Manifold.RigidSpinStructure M.orientation}
  {q : Manifold.RigidSpinStructure (cylinder M).orientation}

/-- A product restricts to the surface on the adapted frames of one time. -/
theorem _root_.BordismB.IsProductSpin.comap_timeFrame (h : IsProductSpin σ q)
    (t : Icc (0 : ℝ) 1) : q.transport.comap (timeFrame M t) = σ.transport :=
  PathTransport.ext' fun γ => (q.transport.toFun_congr _
    (((Path.refl t).prod γ).map (cylinderFrame M).continuous) fun _ => rfl).trans
      (h.toFun_cylinderFrame γ (Path.refl t))

/-- On the bent frames of one time it is the structure of the opposite surface. -/
theorem comap_bentTimeFrame (h : IsBentProduct σ q) (t : Icc (0 : ℝ) 1) :
    q.transport.comap (bentTimeFrame M t) = (reverseSpin σ).transport := by
  rw [q.transport.comap_eq_gauge_of_homotopy (turnHomotopy M t),
    PathTransport.comap_comp, h.1.comap_timeFrame, transport_reverseSpin,
    show (fun y => q.transport.toFun ((turnHomotopy M t).evalAt y)) = fun _ => 1 from
      funext fun p => h.2 (t, p), PathTransport.gauge_one]

end IsBentProduct

section Ends

variable {A B P : ClosedOrientedManifold 2} {W : BordismB A B}
  {c : EuclideanHalfSpace 1 × P.carrier → W.carrier} {s : ℝ}

/-- Half a turn of an end frame of a negated frame is an end frame of the frame, with the other
sign. -/
theorem IsEndFrame.halfTurn {p : Manifold.OrientedFrameBundle P.reverse.orientation}
    {a : Manifold.OrientedFrameBundle W.orientation}
    (h : W.IsEndFrame c s (reverseFrame P p) a) :
    W.IsEndFrame (P := P.reverse) c (-s) p
      (rotationLoop a collarIndex firstSliceIndex collarIndex_ne (-1)) := by
  obtain ⟨g0, g1, g2⟩ := h
  have hneg : ∀ (F : EuclideanHalfSpace 1 → W.carrier) (v : EuclideanSpace ℝ (Fin 1)),
      tangentMap (𝓡∂ 1) (𝓡∂ (2 + 1)) F ⟨Manifold.halfLineMk 0, -v⟩ =
        ⟨F (Manifold.halfLineMk 0), -(tangentMap (𝓡∂ 1) (𝓡∂ (2 + 1)) F
          ⟨Manifold.halfLineMk 0, v⟩).2⟩ := fun F v =>
    congrArg (Bundle.TotalSpace.mk _) (map_neg (mfderiv (𝓡∂ 1) (𝓡∂ (2 + 1)) F _) v)
  refine ⟨g0, ?_, fun i => ?_⟩
  · refine ((totalSpaceMk_vec _ _).symm.trans ?_)
    rw [vec_rotationLoop_neg_one_left, neg_smul, hneg]
    refine Bundle.TotalSpace.ext g0 (heq_of_eq ?_)
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => -v)
      (congrArg (fun u : TangentBundle (𝓡∂ (2 + 1)) W.carrier =>
        (show EuclideanSpace ℝ (Fin (2 + 1)) from u.2)) g1)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have e := g2 0
      rw [reverseFrame_entry_zero] at e
      refine ((totalSpaceMk_vec _ _).symm.trans ?_)
      rw [vec_rotationLoop_neg_one_right, ← totalSpaceMk_vec p]
      refine Bundle.TotalSpace.ext g0 (heq_of_eq ?_)
      have e' := congrArg (fun u : TangentBundle (𝓡∂ (2 + 1)) W.carrier =>
        (show EuclideanSpace ℝ (Fin (2 + 1)) from u.2)) e
      refine (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => -v) e').trans ?_
      refine (congrArg Neg.neg (map_neg (mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun x => c (Manifold.halfLineMk 0, x)) _) _)).trans (neg_neg _)
    · have e := g2 1
      rw [reverseFrame_entry_one] at e
      refine Eq.trans ?_ e
      refine ((totalSpaceMk_vec _ _).symm.trans (Eq.trans ?_ (totalSpaceMk_vec a _)))
      rw [vec_rotationLoop_neg_one_of_ne _ collarIndex_ne
        (fun e => absurd (Fin.cast_injective _ e) (Fin.succ_ne_zero _))
        (fun e => absurd (Fin.cast_injective _ e) (by decide))]
      rfl

/-- The bent frames at the time one are frames of the outgoing end turned inward. -/
theorem isEndFrame_bentTimeFrame_one
    (p : Manifold.OrientedFrameBundle A.reverse.orientation) :
    (cylinder A).IsEndFrame (P := A.reverse) (cylinder A).outCollar 1 p
      (bentTimeFrame A ⟨1, by simp⟩ p) := by
  have h := (isEndFrame_cylinderFrame_one (reverseFrame A p)).halfTurn
  rw [neg_neg, ← bentFrame_apply (⟨1, by simp⟩, p)] at h
  exact h

/-- The bent frames at the time zero are frames of the incoming end turned outward. -/
theorem isEndFrame_bentTimeFrame_zero
    (p : Manifold.OrientedFrameBundle A.reverse.orientation) :
    (cylinder A).IsEndFrame (P := A.reverse) (cylinder A).inCollar (-1) p
      (bentTimeFrame A ⟨0, by simp⟩ p) := by
  have h := (isEndFrame_cylinderFrame_zero (reverseFrame A p)).halfTurn
  rw [← bentFrame_apply (⟨0, by simp⟩, p)] at h
  exact h

variable {P' : ClosedOrientedManifold 2}
  {c' : EuclideanHalfSpace 1 × P'.carrier → W.carrier}

/-- Frames of the first part of a doubled end. -/
theorem IsEndFrame.elimCollar_inl {p : Manifold.OrientedFrameBundle P.orientation}
    {a : Manifold.OrientedFrameBundle W.orientation} (h : W.IsEndFrame c s p a)
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (Manifold.elimCollar c c')) :
    W.IsEndFrame (P := P.sum P') (Manifold.elimCollar c c') s
      (Manifold.OrientedFrameBundle.push
        (Manifold.Orientation.preserves_inl P.orientation P'.orientation) ContMDiff.inl p)
      a := by
  obtain ⟨g0, g1, g2⟩ := h
  refine ⟨g0, g1, fun i => (g2 i).trans ?_⟩
  exact tangentMap_comp_at (f := Sum.inl)
    (g := fun y => Manifold.elimCollar c c' (Manifold.halfLineMk 0, y)) _
    ((hc.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero _)
    ((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero _)

/-- Frames of the second part of a doubled end. -/
theorem IsEndFrame.elimCollar_inr {p : Manifold.OrientedFrameBundle P'.orientation}
    {a : Manifold.OrientedFrameBundle W.orientation} (h : W.IsEndFrame c' s p a)
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (Manifold.elimCollar c c')) :
    W.IsEndFrame (P := P.sum P') (Manifold.elimCollar c c') s
      (Manifold.OrientedFrameBundle.push
        (Manifold.Orientation.preserves_inr P.orientation P'.orientation) ContMDiff.inr p)
      a := by
  obtain ⟨g0, g1, g2⟩ := h
  refine ⟨g0, g1, fun i => (g2 i).trans ?_⟩
  exact tangentMap_comp_at (f := Sum.inr)
    (g := fun y => Manifold.elimCollar c c' (Manifold.halfLineMk 0, y)) _
    ((hc.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero _)
    ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero _)

/-- Restrictions on the two parts of a doubled end give the restriction on their union. -/
theorem IsSpinRestriction.elimCollar
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (Manifold.elimCollar c c'))
    {q : Manifold.RigidSpinStructure W.orientation}
    {τ : Manifold.RigidSpinStructure P.orientation}
    {τ' : Manifold.RigidSpinStructure P'.orientation}
    {ρ : Manifold.RigidSpinStructure (P.sum P').orientation}
    (hl : ρ.transport.comap (push (Manifold.Orientation.preserves_inl P.orientation P'.orientation)
      ContMDiff.inl) = τ.transport)
    (hr : ρ.transport.comap (push (Manifold.Orientation.preserves_inr P.orientation P'.orientation)
      ContMDiff.inr) = τ'.transport)
    (h : W.IsSpinRestriction c s q τ) (h' : W.IsSpinRestriction c' s q τ') :
    W.IsSpinRestriction (P := P.sum P') (Manifold.elimCollar c c') s q ρ := by
  intro p₁ p₂ γ
  have aux : ∀ {Q : ClosedOrientedManifold 2} {d : EuclideanHalfSpace 1 × Q.carrier → W.carrier}
      {υ : Manifold.RigidSpinStructure Q.orientation}
      (g : C(Manifold.OrientedFrameBundle Q.orientation,
        Manifold.OrientedFrameBundle (P.sum P').orientation)), Topology.IsEmbedding g →
      IsClopen (range g) → p₁ ∈ range g → ρ.transport.comap g = υ.transport →
      W.IsSpinRestriction d s q υ →
      (∀ p a, W.IsEndFrame d s p a →
        W.IsEndFrame (P := P.sum P') (Manifold.elimCollar c c') s (g p) a) →
      ∃ p₁' p₂', ∃ γ' : Path p₁' p₂',
        (∀ t, W.IsEndFrame (P := P.sum P') (Manifold.elimCollar c c') s (γ t) (γ' t)) ∧
          q.toFun γ' = ρ.toFun γ := by
    intro Q d υ g hg hcl hx e hd hE
    have hmem : ∀ t, γ t ∈ range g := fun t =>
      ((hcl.preimage γ.continuous).eq_univ
        ⟨0, show γ 0 ∈ range g from γ.source.symm ▸ hx⟩).symm.subset (mem_univ t)
    let l := γ.toContinuousMap.liftOfEmbedding hg hmem
    have hl : ∀ t, g (l t) = γ t := fun t => ContinuousMap.apply_liftOfEmbedding hg _ _ t
    let δ : Path (l 0) (l 1) := ⟨l, rfl, rfl⟩
    obtain ⟨a, b, γ', hγ', hv⟩ := hd (l 0) (l 1) δ
    refine ⟨a, b, γ', fun t => hl t ▸ hE _ _ (hγ' t), hv.trans ?_⟩
    rw [← υ.transport_toFun, ← e, ← ρ.transport_toFun]
    exact ρ.transport.toFun_congr (δ.map g.continuous) γ hl
  rcases PathTransport.exists_frame_sum (o := P.orientation) (o' := P'.orientation) p₁ with
    ⟨a, ha⟩ | ⟨a, ha⟩
  · refine aux _ (isEmbedding_push _ _ Topology.IsEmbedding.inl) ?_ ⟨a, ha⟩ hl h
      fun _ _ e => e.elimCollar_inl hc
    exact (congrArg IsClopen (range_push _ _)).mpr
      (isClopen_range_inl.preimage (proj (o := P.orientation.sum P'.orientation)).continuous)
  · refine aux _ (isEmbedding_push _ _ Topology.IsEmbedding.inr) ?_ ⟨a, ha⟩ hr h'
      fun _ _ e => e.elimCollar_inr hc
    exact (congrArg IsClopen (range_push _ _)).mpr
      (isClopen_range_inr.preimage (proj (o := P.orientation.sum P'.orientation)).continuous)

end Ends

namespace IsBentProduct

variable {σ : Manifold.RigidSpinStructure M.orientation}
  {q : Manifold.RigidSpinStructure (cylinder M).orientation}

/-- Turned inward at the time one it restricts to the opposite surface. -/
theorem isSpinRestriction_outCollar (h : IsBentProduct σ q) :
    (cylinder M).IsSpinRestriction (P := M.reverse) (cylinder M).outCollar 1 q (reverseSpin σ) :=
  fun _ _ γ => ⟨_, _, γ.map (bentTimeFrame M ⟨1, by simp⟩).continuous,
    fun t => isEndFrame_bentTimeFrame_one (γ t),
    congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun γ) (h.comap_bentTimeFrame _)⟩

/-- Turned outward at the time zero it restricts to the opposite surface. -/
theorem isSpinRestriction_inCollar (h : IsBentProduct σ q) :
    (cylinder M).IsSpinRestriction (P := M.reverse) (cylinder M).inCollar (-1) q (reverseSpin σ) :=
  fun _ _ γ => ⟨_, _, γ.map (bentTimeFrame M ⟨0, by simp⟩).continuous,
    fun t => isEndFrame_bentTimeFrame_zero (γ t),
    congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun γ) (h.comap_bentTimeFrame _)⟩

end IsBentProduct

end BordismB

end
