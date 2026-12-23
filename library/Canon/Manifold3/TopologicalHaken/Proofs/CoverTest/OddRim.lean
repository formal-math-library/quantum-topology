/-
Discs with odd rim, and the patterns they leave.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.CoverExists
import Canon.Other.Proofs.Lemmas.Manifold.ProjectiveLine
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscPattern
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# Discs with odd rim

A disc of a polyhedral three-manifold has odd rim off a set when the rim misses the set and a
zero-free function of the boundary has no square root on it.  Such discs go along piecewise linear
homeomorphisms and lift to double covers, as a disc has two disjoint lifts.  In a triangulated
manifold one leaves an acyclic pattern of odd
count: the direction of the function, read on the line of the projective plane, is null-homotopic
on a set exactly when a root exists there, one implication by lifting the homotopy to the sphere.

## Main definitions and results

* `NormalSurfaces.Haken.HasOddRim`.
* `NormalSurfaces.Haken.HasOddRim.image`, `HasOddRim.doubleCover`.
* `NormalSurfaces.Haken.exists_oddPattern`.
-/

open Set Topology Geometry Canon

noncomputable section

namespace NormalSurfaces.Haken

/-- A properly embedded disc with rim off `A` (the empty set if not given) on whose rim some
zero-free function of the boundary has no root. -/
def HasOddRim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Set E) (A : Set E := ∅) :
    Prop :=
  ∃ (θ : E → ℂ) (j : (Fin 2 → ℝ) → E), ContinuousOn θ (plBoundary 3 X) ∧ (∀ x, θ x ≠ 0) ∧
    IsPLDiscIn X (plBoundary 3 X) j ∧ (∀ x ∈ j '' plSphere 1, x ∉ A) ∧
    ¬ ∃ h, ContinuousOn h (j '' plSphere 1) ∧ ∀ x ∈ j '' plSphere 1, h x ^ 2 = θ x

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A disc with odd rim goes along a piecewise linear homeomorphism. -/
theorem HasOddRim.image {X : Set E} {g : E → F} (hX : IsPLManifoldSet 3 X) (hXc : IsCompact X)
    (hY : IsPLManifoldSet 3 (g '' X)) (hg : IsPiecewiseAffineOn g X) (hgi : InjOn g X) {A : Set E}
    {A' : Set F} (hA : ∀ x ∈ X, g x ∈ A' → x ∈ A) (h : HasOddRim X A) :
    HasOddRim (g '' X) A' := by
  classical
  obtain ⟨θ, j, hθ, h0, hj, hjA, hroot⟩ := h
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXc
  let e : X ≃ₜ (g '' X : Set F) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn g X hgi) (hg.1.domRestrict.subtype_mk _)
  have hbd : ∀ x : X, g x ∈ plBoundary 3 (g '' X) ↔ (x : E) ∈ plBoundary 3 X := fun x => by
    rw [mem_plBoundary_iff_mem_manifoldBoundary hX x,
      show g x = (e x : F) from rfl, mem_plBoundary_iff_mem_manifoldBoundary hY (e x)]
    exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff e.toOpenPartialHomeomorph
      (mem_univ x)).symm
  have hes : ∀ x (hx : x ∈ X), (e.symm ⟨g x, mem_image_of_mem g hx⟩ : E) = x := fun x hx =>
    congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  let θ' : F → ℂ := fun y => if h : y ∈ g '' X then θ (e.symm ⟨y, h⟩) else 1
  have hθ'g : ∀ x ∈ X, θ' (g x) = θ x := fun x hx => by
    simp only [θ', dif_pos (mem_image_of_mem g hx), hes x hx]
  refine ⟨θ', g ∘ j, ?_, fun y => ?_, ⟨hg.comp hj.isPiecewiseAffineOn hj.mapsTo,
    hgi.comp hj.injOn hj.mapsTo, (mapsTo_image g X).comp hj.mapsTo, ?_, ?_⟩, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hm : ∀ y : plBoundary 3 (g '' X), (e.symm ⟨y, y.2.1⟩ : E) ∈ plBoundary 3 X := fun y =>
      (hbd _).1 (by
        rw [show g (e.symm ⟨y, y.2.1⟩ : E) = y from
          congrArg Subtype.val (e.apply_symm_apply _)]
        exact y.2)
    refine ((continuousOn_iff_continuous_domRestrict.1 hθ).comp (Continuous.subtype_mk
      (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun y : plBoundary 3 (g '' X) => y.2.1))) hm)).congr
      fun y => ?_
    simp only [θ', Set.domRestrict, Function.comp_apply, dif_pos y.2.1]
  · simp only [θ']
    split_ifs
    exacts [h0 _, one_ne_zero]
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      obtain ⟨x', hx', hxe⟩ := hj.inter_plBoundary.subset
        ⟨mem_image_of_mem j hx, (hbd ⟨_, hj.mapsTo hx⟩).1 hy⟩
      exact ⟨x', hx', congrArg g hxe⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ (plSphere_subset_plBall 1 hx),
        (hbd ⟨_, hj.mapsTo (plSphere_subset_plBall 1 hx)⟩).2
          (hj.rim_subset (mem_image_of_mem j hx))⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hbd ⟨_, hj.mapsTo (plSphere_subset_plBall 1 hx)⟩).2
      (hj.rim_subset (mem_image_of_mem j hx))
  · rintro _ ⟨x, hx, rfl⟩ hxA
    exact hjA _ (mem_image_of_mem j hx)
      (hA _ (hj.mapsTo (plSphere_subset_plBall 1 hx)) hxA)
  · rintro ⟨h, hh, hsq⟩
    have hsub : j '' plSphere 1 ⊆ X := fun x hx => (hj.rim_subset hx).1
    refine hroot ⟨h ∘ g, hh.comp (hg.1.mono hsub) fun z hz => ?_, fun z hz => ?_⟩
    · rw [image_comp]
      exact mem_image_of_mem g hz
    · exact (hsq _ (by rw [image_comp]; exact mem_image_of_mem g hz)).trans (hθ'g z (hsub hz))

/-- A disc with odd rim lifts to every double cover. -/
theorem HasOddRim.doubleCover [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {c : E → E → ZMod 2} {V : Finset E}
    (hc : IsEdgeCocycle K c) (hV : ∀ s ∈ K.faces, s ⊆ V) (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) {A : Set E} {A' : Set (E × (V × ZMod 2 → ℝ))}
    (hA : ∀ y ∈ (DoubleCover.complex V hc hV).space, y ∈ A' → y.1 ∈ A) (h : HasOddRim K.space A) :
    HasOddRim (DoubleCover.complex V hc hV).space A' := by
  classical
  obtain ⟨θ, j, hθ, h0, hj, hjA, hroot⟩ := h
  let o : Fin 2 → ℝ := 0
  have ho : o ∈ plBall 2 := by simp [o, plBall]
  obtain ⟨e₀, he₀, hea⟩ := (DoubleCover.image_fst hc hV).symm.subset (hj.mapsTo ho)
  obtain ⟨J, hJ, hJm, hJf, -⟩ := DoubleCover.exists_lift hc hV hK (convex_plBall 2)
    hj.isPiecewiseAffineOn hj.mapsTo ho he₀ hea
  obtain ⟨-, hbd⟩ := DoubleCover.isPLManifoldSet_and_plBoundary hc hV hK hX
  refine ⟨θ ∘ Prod.fst, J, hθ.comp continuous_fst.continuousOn fun z hz => (hbd.subset hz).2,
    fun z => h0 z.1, ⟨hJ, fun x hx x' hx' e => hj.injOn hx hx' (by
      rw [← hJf x hx, ← hJf x' hx', e]), hJm, ?_, ?_⟩, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have hy' := (hbd.subset hy).2
      rw [mem_preimage, hJf x hx] at hy'
      obtain ⟨x', hx', hxe⟩ := hj.inter_plBoundary.subset ⟨mem_image_of_mem j hx, hy'⟩
      exact ⟨x', hx', by rw [hj.injOn (plSphere_subset_plBall 1 hx') hx hxe]⟩
    · rintro ⟨x, hx, rfl⟩
      have hxb := plSphere_subset_plBall 1 hx
      refine ⟨mem_image_of_mem _ hxb, hbd.symm.subset ⟨hJm hxb, ?_⟩⟩
      rw [mem_preimage, hJf x hxb]
      exact hj.rim_subset (mem_image_of_mem j hx)
  · rintro _ ⟨x, hx, rfl⟩
    have hxb := plSphere_subset_plBall 1 hx
    refine hbd.symm.subset ⟨hJm hxb, ?_⟩
    rw [mem_preimage, hJf x hxb]
    exact hj.rim_subset (mem_image_of_mem j hx)
  · rintro _ ⟨x, hx, rfl⟩ hxA
    have := hA _ (hJm (plSphere_subset_plBall 1 hx)) hxA
    rw [hJf x (plSphere_subset_plBall 1 hx)] at this
    exact hjA _ (mem_image_of_mem j hx) this
  · rintro ⟨h, hh, hsq⟩
    have : CompactSpace (plBall 2) := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
    let ej : plBall 2 ≃ₜ (j '' plBall 2 : Set E) := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn j (plBall 2) hj.injOn)
      (hj.isPiecewiseAffineOn.1.domRestrict.subtype_mk _)
    let sec : E → E × (V × ZMod 2 → ℝ) := fun y => J (Function.invFunOn j (plBall 2) y)
    have hsecJ : ∀ x ∈ plBall 2, sec (j x) = J x := fun x hx =>
      congrArg J (hj.injOn.leftInvOn_invFunOn hx)
    have hsecc : ContinuousOn sec (j '' plBall 2) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((continuousOn_iff_continuous_domRestrict.1 hJ.1).comp ej.symm.continuous).congr
        fun y => ?_
      obtain ⟨x, rfl⟩ := ej.surjective y
      rw [Function.comp_apply, ej.symm_apply_apply]
      exact (hsecJ x x.2).symm
    refine hroot ⟨h ∘ sec, hh.comp (hsecc.mono (image_mono (plSphere_subset_plBall 1))) ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hsecJ x (plSphere_subset_plBall 1 hx)).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hxb := plSphere_subset_plBall 1 hx
      rw [Function.comp_apply, hsecJ x hxb, hsq _ (mem_image_of_mem J hx), Function.comp_apply,
        hJf x hxb]

end Transfer

/-- A zero-free function whose direction is null-homotopic in the projective plane has a root. -/
theorem exists_root_of_nullhomotopic {E : Type*} [TopologicalSpace E] {S : Set E} {θ : E → ℂ}
    (u : C(S, Circle)) (hθ : ContinuousOn θ S) (hu : ∀ x : S, θ x = ‖θ x‖ * (u x : ℂ))
    (hn : (RealProjectivePlane.line.comp u).Nullhomotopic) :
    ∃ h, ContinuousOn h S ∧ ∀ x ∈ S, h x ^ 2 = θ x := by
  classical
  obtain ⟨y, hy⟩ := hn
  obtain ⟨H⟩ := hy.symm
  obtain ⟨p, rfl⟩ := RealProjectivePlane.surjective_mk y
  let G := RealProjectivePlane.isCoveringMap_mk.liftHomotopy H.toContinuousMap
    (ContinuousMap.const S p) (fun z => by simp)
  let r : S → ℂ := fun x =>
    (((G (1, x) : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ) +
      (((G (1, x) : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ) * Complex.I
  have hr : ∀ x : S, r x ^ 2 = (u x : ℂ) := fun x => by
    obtain ⟨z, hz⟩ := RealProjectivePlane.isQuotientMap_circle_sq.surjective (u x)
    have hm : RealProjectivePlane.mk (G (1, x)) =
        RealProjectivePlane.mk (RealProjectivePlane.equator z) := by
      have h1 := congr_fun (RealProjectivePlane.isCoveringMap_mk.liftHomotopy_lifts
        H.toContinuousMap (ContinuousMap.const S p) (fun z => by simp)) (1, x)
      rw [← RealProjectivePlane.line_mul_self]
      simpa [G, ← hz] using h1
    rcases RealProjectivePlane.mk_eq_mk_iff.1 hm with e | e
    · simp [r, e, RealProjectivePlane.equator, ← hz, pow_two]
    · simp [r, e, RealProjectivePlane.equator, ← hz, pow_two]
      rw [← neg_add, neg_mul_neg, Complex.re_add_im]
  refine ⟨fun x => if hx : x ∈ S then (Real.sqrt ‖θ x‖ : ℂ) * r ⟨x, hx⟩ else 0, ?_,
    fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hrc : Continuous r := by fun_prop
    refine ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_norm.comp (continuousOn_iff_continuous_domRestrict.1 hθ)))).mul hrc).congr
        fun x => ?_
    simp [Set.domRestrict]
  · simp only [dif_pos hx]
    rw [mul_pow, hr, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
    exact (hu ⟨x, hx⟩).symm

/-- **A disc with odd rim leaves a pattern of odd count**, for some boundary cocycle, without
points on edges of the boundary in the avoided set. -/
theorem exists_oddPattern {M : Type*} [TopologicalSpace M] {T : Triangulation M}
    (hM : IsTopologicalManifoldWithBoundary 3 M) {A : Set (Fin T.numVertices → ℝ)}
    (hA : IsClosed A) {Z : Finset (Finset (Fin T.numVertices))}
    (hZ : ∀ e ∈ Z, e ∈ T.tetraComplex.edges →
      closedSimplex e ⊆ A ∩ plBoundary 3 T.geometricComplex.space)
    (h : HasOddRim T.geometricComplex.space A) :
    ∃ w : Fin T.numVertices → Fin T.numVertices → ZMod 2,
      (∀ F, T.tetraComplex.IsBoundaryTriangle F →
        ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, w a b + w b e = w a e) ∧
      ∃ P : T.tetraComplex.Pattern, P.IsOddSpanning (T.tetraComplex.capEdges w) ∧
        ∀ e ∈ Z, P.count e = 0 := by
  classical
  obtain ⟨θ, j, hθ, h0, hj, hjA, hroot⟩ := h
  have hX := T.isPLManifoldSet_geometricComplex hM
  set B := plBoundary 3 T.geometricComplex.space
  have hsub : ∀ F, T.tetraComplex.IsBoundaryTriangle F → closedSimplex F ⊆ B := fun F hF =>
    Triangulation.closedSimplex_subset_plBoundary hX hF
  obtain ⟨w, hw⟩ := Triangulation.exists_isRootCocycle (fun F hF => hθ.mono (hsub F hF))
    fun F _ x _ => h0 x
  set R := B ∩ Aᶜ
  have hjR : j '' plSphere 1 ⊆ R := fun x hx => ⟨hj.rim_subset hx, hjA x hx⟩
  have hne : ∀ x, ((‖θ x‖ : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))
  have hθR : ContinuousOn θ R := hθ.mono inter_subset_left
  let u : C(R, Circle) :=
    ⟨fun x => ⟨θ x / ‖θ x‖, mem_sphere_zero_iff_norm.2 (by simp [h0])⟩,
      ((continuousOn_iff_continuous_domRestrict.1 hθR).div (Complex.continuous_ofReal.comp
        (continuous_norm.comp (continuousOn_iff_continuous_domRestrict.1 hθR)))
          fun x => hne x).subtype_mk _⟩
  have hess : IsEssential R (RealProjectivePlane.line.comp u) (j '' plSphere 1) :=
    ⟨hjR, fun hn => hroot (exists_root_of_nullhomotopic (θ := θ) (u.comp
      ⟨inclusion hjR, continuous_inclusion _⟩) (hθ.mono hj.rim_subset)
      (fun x => (mul_div_cancel₀ _ (hne x)).symm) hn)⟩
  obtain ⟨K', h', j', hK', hsub', hne', hj', hess', U, hU, hD⟩ := exists_disc_eq_zero_set
    T.finite_faces_geometricComplex hX ⟨Aᶜ, hA.isOpen_compl, rfl⟩ _
    ⟨hj.isPiecewiseAffineOn, hj.injOn, hj.mapsTo, hj.inter_plBoundary, hjR⟩ hess
  set D := j' '' plBall 2 with hDdef
  have C : T.IsDiscCut K' h' D := ⟨hX, hsub', hK', hne',
    (isCompact_plBall 2).image_of_continuousOn hj'.isPiecewiseAffineOn.1, U, hU,
    by rw [hsub'.space_eq]; exact hD⟩
  have hconv := convex_plBall 2
  have : CompactSpace (plBall 2) := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
  have : ContractibleSpace (plBall 2) := hconv.contractibleSpace ⟨0, by simp [plBall]⟩
  have : LocallyPathConnectedSpace (plBall 2) := hconv.locallyPathConnectedSpace
  let e : plBall 2 ≃ₜ D := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn j' (plBall 2) hj'.injOn)
    ((continuousOn_iff_continuous_domRestrict.1 hj'.isPiecewiseAffineOn.1).subtype_mk _)
  have : ContractibleSpace D := e.symm.contractibleSpace
  have : LocallyPathConnectedSpace D := e.symm.isOpenEmbedding.locallyPathConnectedSpace
  refine ⟨w, fun F hF a ha b hb e he => ?_, C.pattern,
    ⟨C.isAcyclic_pattern, C.countOn_capEdges_eq_one hw hθ (fun x _ => h0 x) ?_ ?_⟩,
    fun f hf => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx hxf => ?_)⟩
  · obtain ⟨r, hr⟩ := hw
    obtain ⟨g, φ, -, -, -, hwφ⟩ := hr F hF
    rw [hwφ a ha b hb, hwφ b hb e he, hwφ a ha e he]
    linear_combination CharTwo.add_self_eq_zero (φ b)
  · rw [hDdef, hj'.inter_plBoundary]
    obtain ⟨e₂, -, he₂⟩ := exists_homeomorph_disc_plBall
    rw [← he₂]
    refine (((isConnected_sphere ?_ 0 zero_le_one).image e₂ e₂.continuous.continuousOn).image
      j' ?_)
    · rw [← Module.finrank_eq_rank]
      simp
    · rw [he₂]
      exact hj'.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1)
  · rw [hDdef, hj'.inter_plBoundary]
    rintro ⟨g, hg, hsq⟩
    obtain ⟨hS, hnS⟩ := hess'
    have hgne : ∀ x : j' '' plSphere 1, g x ≠ 0 := fun x e => h0 x (by
      rw [← hsq x x.2, e]
      simp)
    let r : C(j' '' plSphere 1, Circle) :=
      ⟨fun x => ⟨g x / ‖g x‖, mem_sphere_zero_iff_norm.2 (by simp [hgne x])⟩,
        ((continuousOn_iff_continuous_domRestrict.1 hg).div (Complex.continuous_ofReal.comp
          (continuous_norm.comp (continuousOn_iff_continuous_domRestrict.1 hg)))
            fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hgne x))).subtype_mk _⟩
    refine hnS ?_
    convert RealProjectivePlane.nullhomotopic_line_comp_sq r using 1
    refine ContinuousMap.ext fun x => congrArg RealProjectivePlane.line (Subtype.ext ?_)
    show θ x / ‖θ x‖ = g x / ‖g x‖ * (g x / ‖g x‖)
    rw [← hsq x x.2, norm_pow, Complex.ofReal_pow, pow_two, pow_two, div_mul_div_comm]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨haP, ha₂, hae⟩ := Finset.mem_filter.1 ha
    have hp : zeroPoint K' h' a ∈ D :=
      (C.piece.mem_faces.1 haP).2.2 (C.zeroPoint_spec haP).2.1
    have hfA := hZ f hf (hxf ▸ C.pattern.mem_edges _ hx)
    have hpf : zeroPoint K' h' a ∈ closedSimplex f := hxf ▸
      C.convexHull_subset (C.piece.mem_faces.1 haP).1
        (openFace_subset_convexHull a (C.zeroPoint_spec haP).1)
    have hrim : zeroPoint K' h' a ∈ j' '' plSphere 1 :=
      hj'.inter_plBoundary.subset ⟨hp, (hfA hpf).2⟩
    exact (hj'.rim_subset hrim).2 (hfA hpf).1

end NormalSurfaces.Haken

end
