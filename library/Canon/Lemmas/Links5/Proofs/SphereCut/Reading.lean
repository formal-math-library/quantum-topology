/-
The ribbons and coupons of a reading of a decorated cobordism.
-/
import Canon.Bridge.Proofs.CGP.Exists.Lift
import Canon.Bridge.Proofs.CGP.State.Followed
import Canon.Lemmas.CGP.GraphMeridian
import Canon.Lemmas.CGP.Union.Figure
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed

/-!
# Ribbons and coupons of a reading

The proofs read a decorated cobordism `W` as a cobordism `M` of their own, through a diffeomorphism
`J` of the manifolds (`CGP.DecoratedCobordism.IsReading`). A point of a ribbon of `M` carries a
vector across the ribbon, where the figure of `W` has a framing vector, normal to the ribbon. This
file compares the ribbons and the coupons of `M` with the figure of `W`, and says what a map between
two cobordisms does to the figures when it corresponds to a map between the readings that keeps
ribbons and coupons.

## Main definitions and results

* `Links5.SphereCut.exists_of_mem_ribbons`, `Links5.SphereCut.exists_mem_ribbons`: the ribbons of a
  reading inside the manifold are those of the figure.
* `Links5.SphereCut.IsSquareOf`: a coupon of a reading is a square of the figure.
* `Links5.SphereCut.exists_of_map_eq`: ribbons with the same image in the readings have the same
  image in the figures, with framings that can be deformed into each other.
-/

open CGP Function QuantumGroup.UnrolledSl2 RibbonGraphB Set
open Canon (collarModel)
open Canon.Skein (RibbonPicture IsPositiveEmbedding)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.SphereCut

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

attribute [local instance] Bridge.weightRibbon

/-- A change of parameter along horizontal lines does not change a coupon. -/
theorem isSameCoupon_levelChange {X : Type*} (w : unitSquare → X) {ρ : ℝ × ℝ → ℝ × ℝ}
    (h : IsLevelChange ρ) :
    ∃ hm : MapsTo ρ unitSquare unitSquare, IsSameCoupon w (w ∘ hm.restrict ρ _ _) := by
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  have hb : BijOn ρ unitSquare unitSquare := hsq ▸ h.bijOn
  have : CompactSpace unitSquare := isCompact_iff_compactSpace.1 (hsq ▸ isCompact_Icc)
  have hc : Continuous (hb.mapsTo.restrict ρ unitSquare unitSquare) :=
    h.contDiff.continuous.restrict hb.mapsTo
  refine ⟨hb.mapsTo, hc.homeoOfEquivCompactToT2 (f := hb.equiv), fun _ => rfl, fun q => ?_,
    fun ⟨⟨a, c⟩, hq⟩ ⟨⟨a', c'⟩, hq'⟩ he _ hle => ?_⟩
  · change ((ρ q).2 = 0 ↔ _) ∧ ((ρ q).2 = 1 ↔ _)
    rw [h.level q (hsq.subset q.2)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · obtain rfl : c = c' := he
    exact (h.strictMonoOn hq.2).monotoneOn hq.1 hq'.1 hle

/-- A vector represents a normal exactly when the normal represents the vector for the opposite
velocity. -/
theorem bandAt_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    {o : Manifold.Orientation I X} {x : X} {T v ν : E} (h : BandAt o x T v ν) :
    BandAt o x (-T) ν v := by
  obtain ⟨φ, q, T₀, v₀, ν₀, hq, hφ, hφo, rfl, rfl, rfl, hc⟩ := h
  refine ⟨φ, q, -T₀, ν₀, v₀, hq, hφ, hφo, map_neg _ _, rfl, rfl, ?_⟩
  rcases hc with hc | ⟨b, hb, c, rfl⟩
  · refine Or.inl (hc.trans_eq ?_)
    simp only [RibbonGraphB.det3, Prod.fst_neg, Prod.snd_neg]
    ring
  · refine Or.inr ⟨b⁻¹, inv_pos.2 hb, c / b, ?_⟩
    match_scalars <;> field_simp
    ring

variable {r : ℕ} [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {W W' : DecoratedCobordism S S'} {M M' : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ M.Carrier}
  {J' : W'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ M'.Carrier}

/-- A reading preserves the orientation. -/
theorem preserves_reading (hW : W.IsPlainReading M J) :
    W.toBordismB.orientation.Preserves (.ofOther M.bordism.orientation) J := fun x => by
  have h1 : W.toBordismB.orientation.Preserves (.ofOther W.toBordismB.toOther.orientation)
      W.toBordismB.toOtherDiffeomorph :=
    Manifold.ModelChange.preserves_equiv _ _ W.toBordismB.orientation
  have h2 := (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hW.preserves
  have h3 := (h2 _).comp (h1 x)
    ((W.toBordismB.toOtherDiffeomorph.symm.trans J).mdifferentiable (by simp) _)
    (W.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) x)
  have e : (W.toBordismB.toOtherDiffeomorph.symm.trans J) ∘ W.toBordismB.toOtherDiffeomorph = J :=
    funext fun y => congrArg J (W.toBordismB.toOtherDiffeomorph.symm_apply_apply y)
  exact e ▸ h3

/-- The points of a chart of space are inside. -/
theorem isInteriorPoint {φ : E3 → M.Carrier} (hφ : IsPositiveEmbedding M.bordism.orientation φ)
    (v : E3) : (collarModel 2).IsInteriorPoint (φ v) :=
  (hφ.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (hφ.bijective_mfderiv v).2 BoundarylessManifold.isInteriorPoint

/-- A chart of space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_chart {φ : E3 → M.Carrier}
    (hφ : IsPositiveEmbedding M.bordism.orientation φ) :
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ φ := fun v =>
  Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
    BoundarylessManifold.isInteriorPoint (isInteriorPoint hφ v) Filter.univ_mem
    hφ.2.1.contMDiffOn (hφ.bijective_mfderiv v)

/-- Positive multiples of a direction of a ribbon are directions of the ribbon. -/
theorem smul_mem_figure {B : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') B) {z} (hz : z ∈ T.figure.1) {a : ℝ} (ha : 0 < a) :
    ⟨z.1, a • z.2.1, z.2.2⟩ ∈ T.figure.1 := by
  obtain ⟨h, w, ⟨ρ, s, hs, a', ha', b, hb, c, rfl⟩, hw, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
  refine (T.mem_figure_fst_iff _).2
    ⟨h, _, ⟨ρ, s, hs, a * a', mul_pos ha ha', b, hb, c, rfl⟩, hw, ?_⟩
  let D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
  exact congrArg (fun v => (⟨_, v, _⟩ : Σ x : B.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
    TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r))
      ((congrArg D (by rw [mul_assoc, mul_smul])).trans (map_smul D a _))

/-- The points of the figure of a graph lie inside. -/
theorem isInteriorPoint_of_mem_figure {B : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') B) {z} (hz : z ∈ T.figure.1) :
    (𝓡∂ (2 + 1)).IsInteriorPoint z.1 := by
  obtain ⟨h, ρ, s, -, a, -, b, -, c, hN, rfl⟩ := T.exists_of_mem_figure_fst hz
  exact T.isInteriorPoint_chart h hN

/-- The point of a ribbon of a reading over the point `z` of a figure, with the image of `w` as the
vector across the ribbon. -/
def ribbonAt (J : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ M.Carrier)
    (z : Σ x : W.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r) (w : EuclideanSpace ℝ (Fin (2 + 1))) :
    Canon.Skein.RibbonPoint (Canon.UnrolledWeightModule r) (collarModel 2) M.Carrier :=
  (⟨J z.1, mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J z.1 w⟩,
    ⟨J z.1, mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J z.1 z.2.1⟩, Bridge.toOtherObj z.2.2.2)

/-- The ribbons of a reading inside are those of the figure. -/
theorem exists_of_mem_ribbons (hW : W.IsReading M J)
    {d : Canon.Skein.RibbonPoint (Canon.UnrolledWeightModule r) (collarModel 2) M.Carrier}
    (hd : d ∈ (RibbonPicture.ofGraph M.graph).ribbons)
    (hi : (collarModel 2).IsInteriorPoint d.framed.proj) :
    ∃ z ∈ W.graph.figure.1, ∃ w : EuclideanSpace ℝ (Fin (2 + 1)),
      d = ribbonAt J z w ∧
      BandAt W.toBordismB.orientation z.1 z.2.1 w z.2.2.1 := by
  obtain ⟨e, t, ht, ρ, hρ, rfl⟩ := hd
  rcases hW.strand e t ht with ⟨i, b, k, rfl, rfl, hk⟩ | ⟨z, hz, w, a, ha, hc, hcol, hv, hb, hB⟩
  · refine absurd hi ?_
    rw [(collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint, not_not]
    have h := M.isMarkedEnd i b k hk
    rcases he : M.endEquiv k with p | p <;> rw [he] at h
    · exact h.1.2.1 ▸ M.bordism.inFace_mem_boundary _
    · exact h.1.2.1 ▸ M.bordism.outFace_mem_boundary _
  · refine ⟨_, smul_mem_figure W.graph hz (mul_pos hρ ha), w, ?_, ?_⟩
    · let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
        mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J z.1
      have key : ∀ v, ρ • a • D v = D ((ρ * a) • v) := fun v => by rw [map_smul, smul_smul]
      exact Prod.ext (Bundle.TotalSpace.ext hc (heq_of_eq hb)) (Prod.ext
        (Bundle.TotalSpace.ext hc (heq_of_eq ((congrArg (ρ • ·) hv).trans (key _)))) hcol)
    · have h := hB.change (mul_pos hρ ha) one_pos 0
      rwa [one_smul, zero_smul, add_zero] at h

/-- The ribbons of the figure are ribbons of a reading. -/
theorem exists_mem_ribbons (hW : W.IsReading M J) {z} (hz : z ∈ W.graph.figure.1) :
    ∃ w : EuclideanSpace ℝ (Fin (2 + 1)),
      ribbonAt J z w ∈ (RibbonPicture.ofGraph M.graph).ribbons ∧
      BandAt W.toBordismB.orientation z.1 z.2.1 w z.2.2.1 := by
  obtain ⟨e, t, ht, hc⟩ := hW.strand_surj z hz
  have hd : ((M.graph.band e t, ⟨M.graph.curve e t, (1 : ℝ) • M.graph.velocity e t⟩,
      M.graph.strandColour e) : Canon.Skein.RibbonPoint (Canon.UnrolledWeightModule r)
        (collarModel 2) M.Carrier) ∈ (RibbonPicture.ofGraph M.graph).ribbons :=
    ⟨e, t, ht, 1, one_pos, rfl⟩
  obtain ⟨⟨x, T, ν, C⟩, hz', w, h, hB⟩ := exists_of_mem_ribbons hW hd (show
    (collarModel 2).IsInteriorPoint (M.graph.curve e t) from hc ▸ ((J.isLocalDiffeomorph
      z.1).isInteriorPoint_iff (by simp)).1 (isInteriorPoint_of_mem_figure _ hz))
  obtain ⟨y, T₀, ν₀, C₀⟩ := z
  obtain rfl : x = y := J.injective ((congrArg (fun d => d.1.proj) h).symm.trans hc)
  obtain ⟨hC, a, b, c, ha, hb, hT, hν⟩ := W.graph.figure_fst_eq hz' hz rfl
  simp only at hC hT hν
  subst hC hT hν
  refine ⟨w, ?_, hB.change ha hb c⟩
  have := M.graph.smul_direction_mem hd ha
  rw [h] at this
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J x
  exact (congrArg (fun v => ((⟨J x, D w⟩, ⟨J x, v⟩, Bridge.toOtherObj C₀) : Canon.Skein.RibbonPoint
    (Canon.UnrolledWeightModule r) (collarModel 2) M.Carrier) ∈
      (RibbonPicture.ofGraph M.graph).ribbons) (map_smul D a T)).mpr this

/-- Along a ribbon in the direction `T`, the framing vector `ν` can be deformed into `ν'`: the
segment between them avoids the line through `T`. -/
def IsDeformable (T ν ν' : EuclideanSpace ℝ (Fin (2 + 1))) : Prop :=
  ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![T, (1 - u) • ν + u • ν']

/-- Deformations of framing vectors can be reversed. -/
theorem IsDeformable.symm {T ν ν' : EuclideanSpace ℝ (Fin (2 + 1))} (h : IsDeformable T ν ν') :
    IsDeformable T ν' ν := fun u hu => by
  rw [add_comm ((1 - u) • ν')]
  simpa using h (1 - u) ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩

/-- Let the readings turn the map `f` of the manifolds into `e`. If `e` takes a point of a ribbon of
one reading to a point of a ribbon of the other, then `f` does so with the points `z'` and `z` of
the figures, up to a deformation of the framing vector. -/
theorem exists_of_map_eq {f : W'.toBordismB.carrier → W.toBordismB.carrier}
    {e : M'.Carrier → M.Carrier} {z z'} {w w' : EuclideanSpace ℝ (Fin (2 + 1))}
    (hz : z ∈ W.graph.figure.1)
    (hf : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f z'.1)
    (ho : W'.toBordismB.orientation.PreservesAt W.toBordismB.orientation f z'.1)
    (he : MDifferentiableAt (collarModel 2) (collarModel 2) e (J' z'.1))
    (hJ : J ∘ f =ᶠ[𝓝 z'.1] e ∘ J')
    (hB : BandAt W.toBordismB.orientation z.1 z.2.1 w z.2.2.1)
    (hB' : BandAt W'.toBordismB.orientation z'.1 z'.2.1 w' z'.2.2.1)
    (h : (tangentMap (collarModel 2) (collarModel 2) e (ribbonAt J' z' w').framed,
      tangentMap (collarModel 2) (collarModel 2) e (ribbonAt J' z' w').direction,
      (ribbonAt J' z' w').colour) = ribbonAt J z w) :
    ∃ ν : EuclideanSpace ℝ (Fin (2 + 1)),
      z = ⟨f z'.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f z'.1 z'.2.1, ν, z'.2.2.2⟩ ∧
      IsDeformable (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f z'.1 z'.2.1)
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f z'.1 z'.2.2.1) ν := by
  have hi := W.graph.linearIndependent_of_mem_figure hz
  obtain ⟨x, T, ν, C⟩ := z
  obtain ⟨x', T', ν', C'⟩ := z'
  simp only at hf ho he hJ hB hB' hi ⊢
  obtain rfl : x = f x' :=
    J.injective ((congrArg (fun d => d.1.proj) h).symm.trans hJ.self_of_nhds.symm)
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f x'
  let K : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J (f x')
  have hK : Injective K := (J.mfderivToContinuousLinearEquiv (by simp) (f x')).injective
  have hd : ∀ v, K (D v) = mfderiv (collarModel 2) (collarModel 2) e (J' x')
      (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J' x' v) := fun v =>
    (DFunLike.congr_fun (mfderiv_comp x' (J.mdifferentiable (by simp) (f x')) hf) v).symm.trans
      ((DFunLike.congr_fun hJ.mfderiv_eq v).trans
        (DFunLike.congr_fun (mfderiv_comp x' he (J'.mdifferentiable (by simp) x')) v))
  obtain rfl : T = D T' := hK ((congrArg (fun d => (show EuclideanSpace ℝ (Fin 2) ×
    EuclideanSpace ℝ (Fin 1) from d.2.1.2)) h).symm.trans (hd _).symm)
  obtain rfl : w = D w' := hK ((congrArg (fun d => (show EuclideanSpace ℝ (Fin 2) ×
    EuclideanSpace ℝ (Fin 1) from d.1.2)) h).symm.trans (hd _).symm)
  obtain rfl : C = C' := (Bridge.moduleEquiv r).injective (congrArg (fun d => d.2.2) h).symm
  refine ⟨ν, rfl, fun u hu => ?_⟩
  have h1 := hB.linearIndependent_segment hB hi (left_mem_Icc.2 zero_le_one)
  rw [sub_zero, one_smul, zero_smul, add_zero] at h1
  exact LinearIndependent.pair_neg_left_iff.1 ((bandAt_symm
    (hB'.image hf ho)).linearIndependent_segment (bandAt_symm hB)
      (LinearIndependent.pair_neg_left_iff.2 h1) hu)

/-- The coupon `c` of a reading is the square `u` of a figure, with its colour. -/
def IsSquareOf (J : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ M.Carrier)
    (u : (unitSquare → W.toBordismB.carrier) × CategoryTheory.Arrow (WeightModuleB r))
    (c : Fin M.graph.numCoupons) : Prop :=
  IsSameCoupon (J ∘ u.1) (fun q : unitSquare => M.graph.coupon c q) ∧
    ∃ (s t : List (Canon.TangleEnd (WeightModuleB r)))
      (hX : u.2.left = tensorList (s.map (Canon.endObject id)))
      (hY : u.2.right = tensorList (t.map (Canon.endObject id))),
      M.graph.label c = (Bridge.transfer r).boxLabel s t hX hY u.2.hom

/-- Each coupon of a reading is a square of the figure. -/
theorem exists_square (hW : W.IsReading M J) (c : Fin M.graph.numCoupons) :
    ∃ u ∈ W.graph.figure.2, IsSquareOf J u c := by
  obtain ⟨u, hu, ⟨ρ, hρ, he⟩, hl⟩ := hW.coupon c
  obtain ⟨hm, hs⟩ := isSameCoupon_levelChange (J ∘ u.1) hρ
  refine ⟨u, hu, ?_, hl⟩
  convert hs using 1
  exact funext fun q => he q ((Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2) (hm q.2)

/-- Each square of the figure is a coupon of a reading. -/
theorem exists_coupon (hW : W.IsReading M J) {u} (hu : u ∈ W.graph.figure.2) :
    ∃ c, IsSquareOf J u c := by
  obtain ⟨c, hc⟩ := hW.coupon_surj u hu
  obtain ⟨u', hu', h⟩ := exists_square hW c
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  obtain ⟨q, hq⟩ : J (u'.1 ⟨0, hsq.superset (left_mem_Icc.2 zero_le_one)⟩) ∈
      range fun q : unitSquare => M.graph.coupon c q := h.1.range_eq ▸ mem_range_self _
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hc.subset ⟨q, hsq.subset q.2, hq⟩
  exact ⟨c, W.graph.figure_snd_eq hu hu' (J.injective hp) ▸ h⟩

/-- Let the map `f` of the manifolds take a coupon of one reading to a coupon of the other with the
same colour. Then it takes the square of one figure to the square of the other. -/
theorem isSameCoupon_of_squares {f : W'.toBordismB.carrier → W.toBordismB.carrier}
    {u u'} {c : Fin M.graph.numCoupons} {c' : Fin M'.graph.numCoupons} (hu : IsSquareOf J u c)
    (hu' : IsSquareOf J' u' c') (hl : M'.graph.label c' = M.graph.label c)
    (hf : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, M.graph.coupon c q = J (f (J'.symm (M'.graph.coupon c' q)))) :
    u.2 = u'.2 ∧ IsSameCoupon (f ∘ u'.1) u.1 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨-, s, t, hX, hY, h⟩ := hu
    obtain ⟨-, s', t', hX', hY', h'⟩ := hu'
    exact (Bridge.transfer r).arrow_eq_of_boxLabel_eq (Bridge.moduleEquiv r).bijective
      (h.symm.trans (hl.symm.trans h'))
  · have h1 := hu'.1.comp_left (f ∘ J'.symm)
    have h2 := hu.1.symm.comp_left J.symm
    have h3 : (f ∘ J'.symm) ∘ (fun q : unitSquare => M'.graph.coupon c' q) =
        J.symm ∘ fun q : unitSquare => M.graph.coupon c q := funext fun q => by
      rw [comp_apply, comp_apply, comp_apply, hf q ((Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2),
        J.symm_apply_apply]
    have h4 : (f ∘ J'.symm) ∘ J' ∘ u'.1 = f ∘ u'.1 := funext fun q =>
      congrArg f (J'.symm_apply_apply _)
    have h5 : J.symm ∘ J ∘ u.1 = u.1 := funext fun q => J.symm_apply_apply _
    exact h5 ▸ h4 ▸ h1.trans (h3 ▸ h2)

/-- A reading takes the incoming end to the incoming face. -/
theorem apply_inEnd (hW : W.IsPlainReading M J) (y : S.surface.carrier) :
    J (W.toBordismB.inEnd y) = M.bordism.inFace y :=
  (congrArg J (toOtherDiffeomorph_symm_inFace _ y)).symm.trans (hW.inFace y)

/-- A reading takes the outgoing end to the outgoing face. -/
theorem apply_outEnd (hW : W.IsPlainReading M J) (y : S'.surface.carrier) :
    J (W.toBordismB.outEnd y) = M.bordism.outFace y :=
  (congrArg J (toOtherDiffeomorph_symm_outFace _ y)).symm.trans (hW.outFace y)

end Links5.SphereCut
