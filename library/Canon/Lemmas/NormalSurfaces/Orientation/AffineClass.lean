/-
Classes of affine simplices in charts that differ by an affine change of coordinates, and the
orientations of a manifold without boundary.
-/
import Canon.Lemmas.Manifold.Orientation.SimplexClass
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.TopManifold.Closed

/-!
# Affine changes of charts and local classes

A chart and its composite with an affine map have the same affine simplices, so the same classes,
with the orientations of the frames carried along.  On a connected chart a locally consistent
family of generators is the class of one of the two orientations of the frames.

## Main results

* `NormalSurfaces.hasSimplexClass_comp`: the change of coordinates.
* `NormalSurfaces.exists_sign_hasSimplexClass`: the sign of a family on a connected chart.
* `NormalSurfaces.nonempty_orientation_iff`: orientations of a closed manifold as families of
  generators.
* `NormalSurfaces.exists_isLocallyConsistent_of_subsingleton_homology`: vanishing first homology
  gives such a family.
-/

open Set Metric Module AlgebraicTopology Filter Topology
open scoped Topology

noncomputable section

namespace NormalSurfaces

variable {X : Type} [TopologicalSpace X] {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {D : Set F} {D' : Set F'} {g : F → X} {g' : F' → X}
  {n : ℕ}

/-- If the chart `g'` is the chart `g` after the affine map `v ↦ L v + b`, then the simplices of
`g'` with frames of the orientation `ω` have the class of the simplices of `g` with frames of the
orientation `L ω`. -/
theorem hasSimplexClass_comp {hg : ContinuousOn g D} {hg' : ContinuousOn g' D'}
    (L : F' ≃ₗ[ℝ] F) (b : F) (hmaps : ∀ v ∈ D', L v + b ∈ D)
    (hcomp : ∀ v ∈ D', g' v = g (L v + b)) {x : X} {ω : Orientation ℝ F' (Fin n)}
    {κ : homologyAlong ℤ ({x} : Set X) n} (h : HasSimplexClass hg' x ω κ) :
    HasSimplexClass hg x (Orientation.map (Fin n) L ω) κ := by
  obtain ⟨a, ha, t₀, w, ht₀, hx, hw, hω, hκ⟩ := h
  have haff : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine (fun i => L (a i) + b) t = L (SingularSimplex.affine a t) + b := by
    intro t
    simp only [SingularSimplex.affine_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      map_sum, map_smul, stdSimplex.sum_eq_one, one_smul]
  have ha' : ∀ t, SingularSimplex.affine (fun i => L (a i) + b) t ∈ D := fun t =>
    (haff t).symm ▸ hmaps _ (ha t)
  have he : affineSimplexOn hg (fun i => L (a i) + b) ha' = affineSimplexOn hg' a ha := by
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
    show g _ = g' _
    rw [haff t, ← hcomp _ (ha t)]
  refine ⟨fun i => L (a i) + b, ha', t₀, w.map L, ht₀, ?_, fun i => ?_, ?_, ?_⟩
  · rw [haff t₀, ← hcomp _ (ha t₀), hx]
  · simp [hw i]
  · rw [Basis.orientation_map, hω]
  · rw [he]; exact hκ

/-- A linear automorphism carries an orientation to itself or to the other one according to the
sign of its determinant. -/
theorem orientation_map_eq [FiniteDimensional ℝ F] (hF : finrank ℝ F = n) (L : F ≃ₗ[ℝ] F)
    (ω : Orientation ℝ F (Fin n)) : Orientation.map (Fin n) L ω =
      if 0 < LinearMap.det (L : F →ₗ[ℝ] F) then ω else -ω := by
  have h : Fintype.card (Fin n) = finrank ℝ F := by rw [Fintype.card_fin, hF]
  split_ifs with hd
  · exact (Orientation.map_eq_iff_det_pos ω L h).2 hd
  · exact (Orientation.map_eq_neg_iff_det_neg ω L h).2
      ((not_lt.1 hd).lt_of_ne (LinearEquiv.isUnit_det' L).ne_zero)

/-- In a manifold a generator of the local homology differs from its negative. -/
theorem ne_neg_of_span_eq_top [T2Space X]
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {x : X} {κ : homologyAlong ℤ ({x} : Set X) n} (hκ : Submodule.span ℤ {κ} = ⊤) : κ ≠ -κ := by
  obtain ⟨e, he⟩ := hchart x
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
    finrank_euclideanSpace_fin
  intro h
  obtain ⟨a, ha⟩ := (span_singleton_eq_top_iff_exists_units_smul hμ κ).1 hκ
  have h3 := hμ.1 (a₁ := (a : ℤ)) (a₂ := -(a : ℤ)) (by
    beta_reduce
    rw [neg_smul, ← ha]
    exact h)
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp at h3

section Sign

variable [T2Space X] [FiniteDimensional ℝ F]

/-- **On a connected chart a locally consistent family of generators has one sign.**  It is the
class of the simplices with frames of one orientation at all points of the chart. -/
theorem exists_sign_hasSimplexClass [NeZero n] (hF : finrank ℝ F = n) {hg : ContinuousOn g D}
    (hD : IsOpen D) (hconn : IsPreconnected D) (hinj : InjOn g D)
    (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U))
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {μ : ∀ x : X, homologyAlong ℤ ({x} : Set X) n} (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤)
    (hμ : IsLocallyConsistent ℤ n μ) (ω : Orientation ℝ F (Fin n)) :
    (∀ u ∈ D, HasSimplexClass hg (g u) ω (μ (g u))) ∨
      ∀ u ∈ D, HasSimplexClass hg (g u) (-ω) (μ (g u)) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hne : ∀ u ∈ D, ¬(HasSimplexClass hg (g u) ω (μ (g u)) ∧
      HasSimplexClass hg (g u) (-ω) (μ (g u))) := fun u hu ⟨h1, h2⟩ => by
    have h3 := h1.neg hF hn hD hinj
    exact ne_neg_of_span_eq_top hchart (hgen (g u)) (h2.unique h3 hD hinj)
  have hor : ∀ u ∈ D, HasSimplexClass hg (g u) ω (μ (g u)) ∨
      HasSimplexClass hg (g u) (-ω) (μ (g u)) := fun u hu => by
    obtain ⟨κ, hκ, hcl⟩ := exists_hasSimplexClass (hg := hg) hF hn hD hinj hopen hu ω
    obtain ⟨e, he⟩ := hchart (g u)
    obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
      finrank_euclideanSpace_fin
    obtain ⟨a, ha⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ (μ (g u))).1 (hgen _)
    obtain ⟨b, hb⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ κ).1 hκ
    have key : μ (g u) = κ ∨ μ (g u) = -κ := by
      rcases Int.units_eq_one_or a with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;> simp [ha, hb]
    rcases key with h | h
    · exact Or.inl (h ▸ hcl)
    · exact Or.inr (h ▸ hcl.neg hF hn hD hinj)
  -- each of the two sets of points is open
  have hop : ∀ ω' : Orientation ℝ F (Fin n),
      ∀ u ∈ D, HasSimplexClass hg (g u) ω' (μ (g u)) →
        ∀ᶠ v in 𝓝 u, v ∈ D ∧ HasSimplexClass hg (g v) ω' (μ (g v)) := by
    intro ω' u hu h
    obtain ⟨U, hU, huU, ζ, hζ⟩ := h.exists_nhds hinj hopen
    obtain ⟨V, hV, huV, z, hz⟩ := hμ (g u)
    obtain ⟨e, he⟩ := hchart (g u)
    have hev := homologyAlong.eventually_restrict_eq_iff ℤ e he (hU.mem_nhds huU)
      (hV.mem_nhds huV) ζ z
    have heq := (hζ (g u) huU).unique h hD hinj
    have htend : Tendsto g (𝓝 u) (𝓝 (g u)) := hg.continuousAt (hD.mem_nhds hu)
    filter_upwards [htend.eventually hev, htend.eventually (hU.mem_nhds huU),
      htend.eventually (hV.mem_nhds huV), hD.mem_nhds hu] with v hv hvU hvV hvD
    refine ⟨hvD, ?_⟩
    have := (hv hvU hvV).2 (heq.trans (hz (g u) huV).symm)
    rw [← hz (g v) hvV, ← this]
    exact hζ (g v) hvU
  by_contra! hcon
  obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := hcon
  obtain ⟨w, hw, hw1, hw2⟩ := hconn {w | w ∈ D ∧ HasSimplexClass hg (g w) ω (μ (g w))}
    {w | w ∈ D ∧ HasSimplexClass hg (g w) (-ω) (μ (g w))}
    (isOpen_iff_mem_nhds.2 fun w hw => hop ω w hw.1 hw.2)
    (isOpen_iff_mem_nhds.2 fun w hw => hop (-ω) w hw.1 hw.2)
    (fun w hw => (hor w hw).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩)
    ⟨v, hv, hv, (hor v hv).resolve_right hv'⟩ ⟨u, hu, hu, (hor u hu).resolve_left hu'⟩
  exact hne w hw ⟨hw1.2, hw2.2⟩

end Sign

section Closed

variable {M : Type} [TopologicalSpace M]

/-- The orientations of a manifold without boundary are its locally consistent families of
generators. -/
theorem nonempty_orientation_iff [NeZero n] (hM : TopManifold.IsClosedManifold n M) :
    Nonempty (TopManifold.Orientation n M) ↔
      ∃ μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) n,
        (∀ x, Submodule.span ℤ {μ x} = ⊤) ∧ IsLocallyConsistent ℤ n μ := by
  have := hM.chartedSpace
  have := hM.t2Space
  have hi : ∀ x, x ∈ TopManifold.manifoldInterior n M := fun x {_} hx => by
    simp [TopManifold.boundary_eq_empty_of_chartedSpace] at hx
  let e : ↥(TopManifold.manifoldInterior n M) ≃ₜ M :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hi x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have := hM.compactSpace
  have := e.symm.compactSpace
  constructor
  · rintro ⟨o⟩
    have hcons : IsLocallyConsistent ℤ n fun x => (o.toFun x).val := fun x => by
      obtain ⟨Φ, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
      exact ⟨Φ.symm '' ball (Φ x) r,
        Φ.isOpen_image_symm_of_subset_target isOpen_ball (het ▸ subset_univ _),
        ⟨Φ x, mem_ball_self hr, Φ.left_inv hx⟩, μB, hμB⟩
    obtain ⟨μ, hμ⟩ := homologyAlong.exists_map_eq (R := ℤ) _ e.symm.isOpenEmbedding
      fun x => (o.toFun x).val
    refine ⟨μ, fun x => ?_, hcons.of_map_eq _ e.symm.isOpenEmbedding hμ⟩
    exact (TopManifold.span_singleton_apply_eq_top_iff _
      (homologyAlong.bijective_map ℤ _ e.symm.isOpenEmbedding x n) _).1
        (by rw [hμ x]; exact (o.toFun _).span_eq_top)
  · rintro ⟨μ, hgen, hμ⟩
    obtain ⟨ν, hν⟩ := homologyAlong.exists_map_eq (R := ℤ) _ e.isOpenEmbedding μ
    have hνgen : ∀ w, Submodule.span ℤ {ν w} = ⊤ := fun w =>
      (TopManifold.span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map ℤ _ e.isOpenEmbedding w n) _).1
          (by rw [hν w]; exact hgen _)
    have hνc : IsLocallyConsistent ℤ n ν := hμ.of_map_eq _ e.isOpenEmbedding hν
    refine ⟨⟨fun x => ⟨ν x, hνgen x⟩, fun x => ?_⟩⟩
    obtain ⟨Φ, hx, het⟩ := exists_chart_target_eq_univ
      (e.transOpenPartialHomeomorph (chartAt (EuclideanSpace ℝ (Fin n)) (e x))) (x := x) (by simp)
    obtain ⟨r, hr, μB, hB, hμB⟩ :=
      homologyAlong.exists_ball_of_isLocallyConsistent ℤ hνc hνgen Φ hx
    exact ⟨Φ, hx, het, r, hr, μB, hB, hμB⟩

/-- A connected manifold without boundary with trivial first homology has a locally consistent
family of generators. -/
theorem exists_isLocallyConsistent_of_subsingleton_homology [NeZero n] [ConnectedSpace M]
    (hM : TopManifold.IsClosedManifold n M)
    (h1 : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) :
    ∃ μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) n,
      (∀ x, Submodule.span ℤ {μ x} = ⊤) ∧ IsLocallyConsistent ℤ n μ := by
  have := hM.chartedSpace
  have := hM.t2Space
  have := hM.compactSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ := (ConnectedSpace.toNonempty : Nonempty M)
  obtain ⟨Φ, hx, het⟩ := exists_chart_target_eq_univ (chartAt (EuclideanSpace ℝ (Fin n)) x)
    (mem_chart_source _ x)
  have hι : IsOpenEmbedding Φ.symm := Φ.symm.isOpenEmbedding (by simp [het])
  let ι : C(EuclideanSpace ℝ (Fin n), M) := ⟨Φ.symm, hι.continuous⟩
  obtain ⟨ν, hb, hν⟩ := homologyAlong.exists_isLocallyConsistent_euclideanSpace ℤ n
  exact exists_isLocallyConsistent_of_surjective_homology
    (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) ι hι
    (fun c => ⟨0, Subsingleton.elim _ _⟩)
    (fun w => (span_singleton_eq_top_iff_bijective_smul (hb w) _).2 (hb w)) hν

end Closed

end NormalSurfaces
