/-
Embedded arcs parallel to a marked point are corner curves.
-/
import Canon.Bridge.Proofs.Export.Skein.VerticalLift
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.CornerArcs
import Canon.Bridge.Proofs.MullerBasisProof.Reduction.Monogon
import Canon.Bridge.Proofs.Surface.IdealTriangulationExceptional
import Canon.Lemmas.Links5.Proofs.MullerBasis.CornerChart
import Canon.Lemmas.Links5.Proofs.MullerBasis.CuspSlide
import Canon.Lemmas.Links5.Proofs.MullerBasis.Punctured
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.SimpleDiagram
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph
import Canon.Lemmas.Surface.PuncturedBorderedClopen
import Canon.Lemmas.Surface.PuncturedBorderedComponents
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Homotopic

/-!
# Embedded arcs parallel to a marked point

An arc of a marked surface that is homotopic, its ends moving in the boundary edges, to the half
circle about a marked point slides to a corner curve. The component that holds it is a glued space
of ideal triangles, the half-plane or the half-plane without the origin, and in each of them such an
arc, when it is embedded, is a corner curve or a trivial arc.

## Main results

* `Links5.SlidesToCorner.exists_isCornerCurveAt_or_isTrivialArc`: in a punctured bordered surface an
  embedded arc that slides to a corner curve is a corner curve or a trivial arc.
* `Links5.exists_slidesToCorner`: an embedded arc parallel to a marked point slides to a corner
  curve.
* `Links5.exists_isCornerCurveAt`: so it is a corner curve or a trivial arc.
-/

noncomputable section

open Set Skein Skein.PuncturedHalfPlane Topology
open scoped Manifold ContDiff unitInterval

namespace Links5

/-! ### The half-plane with and without the origin -/

/-- Every embedded arc of the half-plane is trivial. -/
theorem isTrivialArc_halfPlane {g : C(I, EuclideanHalfSpace 2)} (hi : Function.Injective g)
    (hb : ∀ t, g t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1) :
    IsTrivialArc (𝓡∂ 2) (range g) := by
  have := MullerBigon.t2Space_halfPlane
  by_contra hn
  refine (range_nonempty g).ne_empty (ReducedStatedSkein.eq_empty_of_isSimpleDiagram_halfPlane
    ⟨⟨0, 1, Fin.elim0, fun _ => g, fun i => i.elim0,
      fun _ => ⟨(g.continuous.isClosedEmbedding hi).isEmbedding, hb⟩, fun i => i.elim0,
      fun i j h => absurd (Subsingleton.elim i j) h, fun i => i.elim0, ?_, ?_⟩, fun x hx => ?_⟩)
  · rw [iUnion_of_empty, empty_union, iUnion_const]
  · ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      exact ⟨0, ((hb t).1 ht).imp (fun h => by rw [h]) fun h => by rw [h]⟩
    · rintro ⟨-, rfl | rfl⟩
      exacts [⟨mem_range_self _, (hb 0).2 (.inl rfl)⟩, ⟨mem_range_self _, (hb 1).2 (.inr rfl)⟩]
  · by_cases hxg : x ∈ range g
    · exact hn ((isPreconnected_range g.continuous).connectedComponentIn hxg ▸ hx)
    · rw [connectedComponentIn_eq_empty hxg] at hx
      obtain ⟨ψ, -, -, -, hψ⟩ := hx
      exact hψ.subset (mem_image_of_mem ψ (show bd 1 ∈ cornerCurve by simp [bd]))

/-- An embedded arc of the half-plane without the origin is a corner curve or a trivial arc. -/
theorem exists_isCornerCurveAt_or_isTrivialArc_puncturedHalfPlane {g : C(I, puncturedHalfPlane)}
    (hi : Function.Injective g)
    (hb : ∀ t, g t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1) :
    (∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (range g)) ∨ IsTrivialArc (𝓡∂ 2) (range g) := by
  have hc := (g.continuous.comp (continuous_projIcc (h := zero_le_one (α := ℝ)))).continuousOn
    (s := Icc 0 1)
  have hi' := hi.comp_injOn (strictMonoOn_projIcc (zero_le_one (α := ℝ))).injOn
  have hb' : ∀ t ∈ Icc (0 : ℝ) 1, (g ∘ projIcc 0 1 zero_le_one) t ∈
      (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1 := fun t ht => by
    rw [Function.comp_apply, projIcc_of_mem _ ht, hb]
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  rw [← image_projIcc g]
  by_cases h : (MullerBigon.coord ((g ∘ projIcc 0 1 zero_le_one) 0)).re < 0 ↔
      (MullerBigon.coord ((g ∘ projIcc 0 1 zero_le_one) 1)).re < 0
  · exact .inr (MullerBigon.isTrivialArc_of_re_neg_iff hc hi' hb' h)
  · exact .inl ⟨_, MullerBigon.isCornerCurveAt_incl hc hi' hb' h⟩

/-! ### Components -/

section Summand

/-- A map of a connected space that meets a summand lifts to it. -/
theorem exists_continuousMap_lift {M F X : Type*} [TopologicalSpace M] [TopologicalSpace F]
    [TopologicalSpace X] [PreconnectedSpace X] {j : M → F} (hj : IsEmbedding j)
    (hcl : IsClopen (range j)) (f : C(X, F)) {x : X} (hx : f x ∈ range j) :
    ∃ f' : C(X, M), ∀ x, j (f' x) = f x := by
  choose f' hf' using forall_mem_of_isClopen f.continuous hcl hx
  exact ⟨⟨f', hj.isInducing.continuous_iff.2 (f.continuous.congr fun x => (hf' x).symm)⟩, hf'⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {j : M → F}

/-- An embedded arc that slides to a corner curve and meets a summand does so in the summand. -/
theorem SlidesToCorner.exists_lift (hj : IsEmbedding j) (hcl : IsClopen (range j))
    (hb : ∀ x, j x ∈ (𝓡∂ 2).boundary F ↔ x ∈ (𝓡∂ 2).boundary M) {g : C(I, F)}
    (hg : SlidesToCorner g) (hmem : g 0 ∈ range j) :
    ∃ g' : C(I, M), SlidesToCorner g' ∧ ∀ t, j (g' t) = g t := by
  obtain ⟨hi, hgb, ψ, c, hψ, hc, ⟨H⟩⟩ := hg
  obtain ⟨H', hH'⟩ := exists_continuousMap_lift hj hcl H.toContinuousMap (x := (1, 0))
    (by simpa using hmem)
  have hc' : ∀ t, j (H' (0, t)) = ψ (arch (fun t => 2 * t - 1) t) := fun t =>
    (hH' _).trans ((H.apply_zero t).trans (hc t))
  have hg' : ∀ t, j (H' (1, t)) = g t := fun t => (hH' _).trans (H.apply_one t)
  obtain ⟨φ, hφ, he⟩ := exists_isCornerChart_lift hj hcl hb hψ (arch_ne_zero _) ⟨_, hc' 0⟩
  refine ⟨⟨fun t => H' (1, t), by fun_prop⟩, ⟨fun s t e => hi ?_, fun t => ?_, φ,
    ⟨fun t => H' (0, t), by fun_prop⟩, hφ, fun t => hj.injective ((hc' t).trans
      (he (arch_ne_zero _)).symm), ⟨⟨⟨H', fun _ => rfl, fun _ => rfl⟩, fun u => ⟨?_, ?_⟩⟩⟩⟩, hg'⟩
  · rw [← hg', ← hg']
    exact congrArg j e
  · rw [← hgb, ← hg']
    exact (hb _).symm
  · exact (hb _).1 (hH' _ ▸ (H.prop' u).1)
  · exact (hb _).1 (hH' _ ▸ (H.prop' u).2)

end Summand

/-- **In a punctured bordered surface an embedded arc that slides to a corner curve is a corner
curve or a trivial arc.** -/
theorem SlidesToCorner.exists_isCornerCurveAt_or_isTrivialArc {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {o : Manifold.Orientation (𝓡∂ 2) F} (hF : Surface.IsPuncturedBordered o) {g : C(I, F)}
    (hg : SlidesToCorner g) :
    (∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (range g)) ∨ IsTrivialArc (𝓡∂ 2) (range g) := by
  have hbd : g 0 ∈ (𝓡∂ 2).boundary F := (hg.2.1 0).2 (.inl rfl)
  -- the component of the arc
  have hcl := Surface.isClopen_connectedComponent (g 0)
  let C : TopologicalSpace.Opens F := ⟨connectedComponent (g 0), hcl.isOpen⟩
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have key : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
      [IsManifold (𝓡∂ 2) ∞ M] (_ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ C), (∀ g' : C(I, M), SlidesToCorner g' →
        (∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (range g')) ∨ IsTrivialArc (𝓡∂ 2) (range g')) →
      (∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (range g)) ∨ IsTrivialArc (𝓡∂ 2) (range g) := by
    intro M _ _ _ Θ h
    let j : M → F := fun x => (Θ x : F)
    have hj : IsEmbedding j := .comp .subtypeVal Θ.toHomeomorph.isEmbedding
    have hjr : range j = connectedComponent (g 0) := by
      rw [show j = Subtype.val ∘ Θ from rfl, range_comp,
        show range Θ = univ from Θ.surjective.range_eq, image_univ]
      exact Subtype.range_coe
    have hjd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j := fun x =>
      (Θ.isLocalDiffeomorph x).comp (𝓡∂ 2) F (Manifold.isLocalDiffeomorph_subtype_val C (Θ x))
    have hjb : ∀ x, j x ∈ (𝓡∂ 2).boundary F ↔ x ∈ (𝓡∂ 2).boundary M := fun x => by
      rw [← hjd.preimage_boundary (by simp)]
      rfl
    have hjc : IsClopen (range j) := hjr ▸ hcl
    obtain ⟨g', hg', e⟩ := hg.exists_lift hj hjc hjb (hjr ▸ mem_connectedComponent)
    have hr : range g = j '' range g' := by
      rw [← range_comp]
      exact congrArg range (funext fun t => (e t).symm)
    rw [hr, exists_isCornerCurveAt_image_iff hj hjc hjb, isTrivialArc_image_iff hj hjc hjb]
    exact h g' hg'
  rcases (hF.restrictOpens_of_isClosed C hcl.isClosed ⟨_, mem_connectedComponent, hbd⟩
    ).exists_idealTriangulation_isSmooth_or_halfPlane
    (⟨⟨g 0, mem_connectedComponent⟩, by rwa [ModelWithCorners.boundary_open]⟩)
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) with
    ⟨F, E, lam, hlam⟩ | ⟨Φ, -⟩ | ⟨V, Φ, hV, -⟩
  · have : Fact (Surface.SideLeTwo lam.side) := ⟨lam.sideLeTwo⟩
    have := lam.finite_faces
    obtain ⟨Θ, -⟩ := hlam.exists_diffeomorph_idealRealization_faceMap
    have : Nonempty F := ⟨(Quot.exists_rep (Θ.symm ⟨g 0, mem_connectedComponent⟩)).choose.1⟩
    exact key Θ fun g' hg' => .inl (hg'.exists_isCornerCurveAt lam.side_surjective)
  · exact key Φ.symm fun g' hg' => .inr (isTrivialArc_halfPlane hg'.1 hg'.2.1)
  · obtain rfl : V = puncturedHalfPlane := SetLike.coe_injective hV
    exact key Φ.symm fun g' hg' =>
      exists_isCornerCurveAt_or_isTrivialArc_puncturedHalfPlane hg'.1 hg'.2.1

/-! ### Marked surfaces -/

variable {S : Canon.MarkedSurface}

/-- The half circle about a marked point slides to the standard curve of the chart. -/
theorem exists_homotopicWith_halfCircle {p : S.carrier} {χ : EuclideanHalfSpace 2 → S.carrier}
    (hχ : Canon.Skein.IsCornerChart S p χ) {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : IsCornerChart (𝓡∂ 2) ψ) (he : ∀ x ≠ 0, (ψ x : S.carrier) = χ x)
    {δ : C(I, S.punctured)} (hδ : ∀ t : I, δ t = hχ.wedgePoint (1 - t) (-Real.log 2)) :
    ∃ c : C(I, S.punctured), (∀ t : I, c t = ψ (arch (fun t => 2 * t - 1) t)) ∧
      c.HomotopicWith δ fun f =>
        f 0 ∈ (𝓡∂ 2).boundary S.punctured ∧ f 1 ∈ (𝓡∂ 2).boundary S.punctured := by
  set X : I → ℝ := fun t => Canon.Skein.wedgeX (1 - t) (-Real.log 2) with hX
  set Y : I → ℝ := fun t => Canon.Skein.wedgeY (1 - t) (-Real.log 2) with hY
  have hσ : ∀ t : I, 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t => (unitInterval.symm t).2
  have hX0 : ∀ t, 0 ≤ X t := fun t => Canon.Skein.wedgeX_nonneg (hσ t) _
  have hA : ∀ t : I, 0 ≤ (t : ℝ) * (1 - t) := fun t => mul_nonneg t.2.1 (hσ t).1
  have hnn : ∀ x : I × I, 0 ≤ (1 - (x.1 : ℝ)) * (x.2 * (1 - x.2)) + x.1 * X x.2 := fun x =>
    add_nonneg (mul_nonneg (hσ x.1).1 (hA _)) (mul_nonneg x.1.2.1 (hX0 _))
  let W : I × I → EuclideanHalfSpace 2 := fun x =>
    pt _ ((1 - (x.1 : ℝ)) * (2 * x.2 - 1) + x.1 * Y x.2) (hnn x)
  have hWc : Continuous W := by
    refine TwoPunctures.continuous_pt ?_ ?_ _
    · simp only [hX, Canon.Skein.wedgeX]
      fun_prop
    · simp only [hY, Canon.Skein.wedgeY]
      fun_prop
  have hW : ∀ x, W x ≠ 0 := by
    rintro ⟨u, t⟩
    by_cases h0 : (t : ℝ) = 0
    · refine ne_zero_of_val (.inr (ne_of_lt ?_))
      simp only [W, hY, pt_val_one, h0, Canon.Skein.wedgeY, sub_zero, mul_one, Real.cos_pi]
      exact convex_Iio (0 : ℝ) (show 2 * 0 - 1 < (0 : ℝ) by norm_num)
        (show Real.exp (-Real.log 2) * -1 < 0 by linarith [Real.exp_pos (-Real.log 2)])
        (hσ u).1 u.2.1 (by ring)
    by_cases h1 : (t : ℝ) = 1
    · refine ne_zero_of_val (.inr (ne_of_gt ?_))
      simp only [W, hY, pt_val_one, h1, Canon.Skein.wedgeY, sub_self, mul_zero, Real.cos_zero]
      exact convex_Ioi (0 : ℝ) (show 0 < 2 * 1 - (1 : ℝ) by norm_num)
        (show 0 < Real.exp (-Real.log 2) * 1 by linarith [Real.exp_pos (-Real.log 2)])
        (hσ u).1 u.2.1 (by ring)
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h1
    refine ne_zero_of_val (.inl (ne_of_gt ?_))
    simp only [W, pt_val_zero]
    exact convex_Ioi (0 : ℝ) (mul_pos ht0 (sub_pos.2 ht1))
      (Canon.Skein.wedgeX_pos ⟨sub_pos.2 ht1, by linarith⟩ _) (hσ u).1 u.2.1 (by ring)
  let G : C(I × I, S.punctured) := ⟨fun x => ψ (W x), hψ.1.comp_continuous hWc hW⟩
  refine ⟨⟨fun t => G (0, t), by fun_prop⟩, fun t => congrArg ψ (ext_val ?_ ?_),
    ⟨⟨⟨G, fun t => rfl, fun t => Subtype.ext ?_⟩, fun u => ⟨?_, ?_⟩⟩⟩⟩
  · simp [W, arch_val_zero, hA]
  · simp [W, arch_val_one]
  · refine (he _ (hW _)).trans ?_
    rw [hδ, hχ.val_wedgePoint (hσ t)]
    refine congrArg χ (ext_val ?_ ?_)
    · exact (show _ = X t by simp [W]).trans (Canon.Skein.planeCoords_zero (hX0 t)).symm
    · exact (show _ = Y t by simp [W]).trans (Canon.Skein.planeCoords_one (hX0 t)).symm
  · exact (hψ.2.2 _ (hW _)).2 (by simp [W, hX, Canon.Skein.wedgeX])
  · exact (hψ.2.2 _ (hW _)).2 (by simp [W, hX, Canon.Skein.wedgeX])

/-- An embedded arc parallel to a marked point slides to a corner curve. -/
theorem exists_slidesToCorner {T : Canon.Skein.Tangle S.punctured} (hT : T.IsEmbeddedDiagram)
    {i : Fin T.numArcs} {p : S.carrier} (h : T.IsParallelToCorner i p) :
    ∃ g : C(I, S.punctured), SlidesToCorner g ∧ range g = Export.arcShadow T i '' Icc 0 1 := by
  obtain ⟨ε, ε', β, k, hβ, hk⟩ := h
  obtain ⟨χ, hχ⟩ : ∃ χ, Canon.Skein.IsCornerChart S p χ := by
    obtain ⟨hp, χ, hc, h0, hm, -⟩ := id hβ
    exact ⟨χ, hp, hc, h0, hm⟩
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ :=
    (hk.trans (hβ.areHomotopicArcs (hχ.isCornerArc ε ε') k (0 : Fin 1))).symm
  obtain ⟨ψ, hψ, he⟩ := exists_isCornerChart hχ
  let K : C(I × I, S.punctured) :=
    ⟨fun x => H (x.1, x.2), hH.comp_continuous (by fun_prop) fun x => ⟨x.1.2, x.2.2⟩⟩
  let g : C(I, S.punctured) := ⟨fun t => K (1, t), by fun_prop⟩
  let δ : C(I, S.punctured) := ⟨fun t => K (0, t), by fun_prop⟩
  obtain ⟨c, hc, hcδ⟩ := exists_homotopicWith_halfCircle hχ hψ he (δ := δ) fun t =>
    (h₀ t t.2).trans (hχ.proj_cornerArc ε ε' t.2)
  let τ : I → I := fun t => if r then unitInterval.symm t else t
  have hτ : Function.Bijective τ := by
    cases r
    · exact Function.bijective_id
    · exact unitInterval.symm_bijective
  have hg : ∀ t : I, g t = Export.arcShadow T i (τ t) := fun t =>
    (h₁ t t.2).trans (by cases r <;> rfl)
  have hsys := Export.isLoopArcSystem_shadow hT
  refine ⟨g, ⟨fun s t e => hτ.1 (Subtype.ext ?_), fun t => ?_, ψ, c, hψ, hc, hcδ.trans
    ⟨⟨⟨K, fun _ => rfl, fun _ => rfl⟩, fun u => ⟨hb false u u.2, hb true u u.2⟩⟩⟩⟩, ?_⟩
  · exact (hsys.eq_imp i i _ (τ s).2 _ (τ t).2 (by rw [← hg, ← hg, e])).2
  · rw [hg, hsys.mem_boundary_iff i _ (τ t).2]
    cases r
    · simp [τ]
    · rw [or_comm]
      simp [τ, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  · rw [show (g : I → S.punctured) = (fun t : I => Export.arcShadow T i t) ∘ τ from funext hg,
      hτ.2.range_comp, image_eq_range]

/-- **An embedded arc of a marked surface that is parallel to a marked point is a corner curve or a
trivial arc.** -/
theorem exists_isCornerCurveAt (hS : S.IsPuncturedBordered) {T : Canon.Skein.Tangle S.punctured}
    (hT : T.IsEmbeddedDiagram) {i : Fin T.numArcs} {p : S.carrier}
    (h : T.IsParallelToCorner i p) :
    (∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (Export.arcShadow T i '' Icc 0 1)) ∨
      IsTrivialArc (𝓡∂ 2) (Export.arcShadow T i '' Icc 0 1) := by
  obtain ⟨g, hg, e⟩ := exists_slidesToCorner hT h
  exact e ▸ hg.exists_isCornerCurveAt_or_isTrivialArc (isPuncturedBordered_punctured hS)

end Links5
