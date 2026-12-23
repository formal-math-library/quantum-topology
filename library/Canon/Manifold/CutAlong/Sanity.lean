/-
Tests for manifolds cut along hypersurfaces.
-/
import Canon.Manifold.CutAlong
import Canon.Manifold.OrientedBoundary
import Canon.Lemmas.Bordism.CylinderTorus
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.HalfSpaceInverse
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SpinHalfPlane
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.LocalAtTarget
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tests for cutting along a hypersurface

* The line cut at the origin is two closed half-lines, glued by `y ↦ y` and `y ↦ -y`.
* One half-line is not the line cut at the origin, and the line is not cut at the origin by its
  identity.
* Two lines folded onto one are not the line cut along the empty set, nor is one of two lines the
  two lines cut along it, nor the line with the map `t ↦ t³` the line.
* The line is not cut along an empty hypersurface of dimension two, nor the plane along an empty
  submanifold of dimension zero.
* Over every point of the hypersurface lie exactly its two copies.
* The hypersurface is closed, and off it the gluing map is a diffeomorphism, boundary included.
* A closed interval cut at an inner point is two intervals: a manifold with boundary, whose ends
  stay boundary points of the cut.
* The product of a cut with a manifold without boundary is a cut, so the cylinder cut along a
  circle is two half-cylinders, and a band cut along its middle circle is two bands.
* The plane is not cut along a line that is parametrised with vanishing speed.
* A closed manifold cut along a hypersurface is compact, the hypersurface is compact, and the
  boundary of the cut consists of the two copies.
* The two copies lie on opposite sides: what points inward at one copy maps to what points outward
  at the other, so orientations of the hypersurface that make both copies the oriented boundary
  of the cut are opposite.
* The torus cut along a circle is the cylinder, glued by an orientation-preserving map, and its
  oriented boundary is the circle and the reversed circle.
-/

namespace Manifold.CutAlongSanity

open Set Function Topology Module
open scoped Manifold ContDiff

noncomputable section

section General

variable {E H E' H' EY HY : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y X X' : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H' X']
  {e : Y → X} {π : X' → X} {jp jm : Y → X'}

/-- The preimages of a point of the hypersurface are its two copies, which differ. -/
theorem preimage_singleton (h : IsCutAlong I I' J e π jp jm) (y : Y) :
    π ⁻¹' {e y} = {jp y, jm y} ∧ jp y ≠ jm y := by
  obtain ⟨-, ⟨-, he, -⟩, -, -, hd, -, ⟨hp, hm, hpre, -⟩, -⟩ := h
  refine ⟨Set.ext fun x => ⟨fun hx => ?_, ?_⟩, fun h => Set.disjoint_left.1 hd ⟨y, rfl⟩ ⟨y, h.symm⟩⟩
  · have hx' : x ∈ π ⁻¹' range e := ⟨y, hx.symm⟩
    rw [hpre] at hx'
    rcases hx' with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hz : π (jp z) = e z := congrFun hp z
      exact Or.inl (congrArg jp (he.injective (hz.symm.trans hx)))
    · have hz : π (jm z) = e z := congrFun hm z
      exact Or.inr (congrArg jm (he.injective (hz.symm.trans hx)))
  · rintro (rfl | rfl)
    · exact congrFun hp y
    · exact congrFun hm y

/-- The two copies lie on the boundary, although the hypersurface lies in the interior. -/
theorem isBoundaryPoint_copy (h : IsCutAlong I I' J e π jp jm) (y : Y) :
    I'.IsBoundaryPoint (jp y) ∧ I'.IsBoundaryPoint (jm y) ∧ I.IsInteriorPoint (e y) := by
  obtain ⟨-, ⟨-, -, -, he⟩, -, -, -, -, -, hb⟩ := h
  refine ⟨?_, ?_, he ⟨y, rfl⟩⟩ <;> show _ ∈ I'.boundary X' <;> rw [hb]
  · exact Or.inr (Or.inl ⟨y, rfl⟩)
  · exact Or.inr (Or.inr ⟨y, rfl⟩)

/-- The hypersurface is closed, as in the source: a point outside it has a neighbourhood over
which the gluing map is one to one, while every point of it has two preimages. -/
theorem isClosed_range [FiniteDimensional ℝ E'] (h : IsCutAlong I I' J e π jp jm) :
    IsClosed (range e) := by
  obtain ⟨-, -, -, -, hd, ⟨hs, hp, hsur, hbij⟩, ⟨hpp, hpm, hpre, hinj⟩, -⟩ := h
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨p, rfl⟩ := hsur x
  obtain ⟨U, hU, hUinj⟩ := exists_mem_nhds_injOn_of_injective_mfderiv
    ((hs p).of_le (by simp)) (hbij p).1
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
  refine mem_nhds_iff.2 ⟨(π '' Vᶜ)ᶜ, ?_, (hp.isClosedMap _ hV.isClosed_compl).isOpen_compl, ?_⟩
  · rintro z hz ⟨y, rfl⟩
    have h1 : jp y ∈ V := by
      by_contra hc
      exact hz ⟨jp y, hc, congrFun hpp y⟩
    have h2 : jm y ∈ V := by
      by_contra hc
      exact hz ⟨jm y, hc, congrFun hpm y⟩
    have h3 := hUinj (hVU h1) (hVU h2) ((congrFun hpp y).trans (congrFun hpm y).symm)
    exact Set.disjoint_left.1 hd ⟨y, rfl⟩ ⟨y, h3.symm⟩
  · rintro ⟨q, hq, hqp⟩
    have hqp' : q ∉ π ⁻¹' range e := fun hm => hx (by rwa [mem_preimage, hqp] at hm)
    exact hq (by rwa [hinj hqp' hx hqp])

/-- Off the hypersurface the gluing map is a diffeomorphism, as in the source, also at the
boundary of the manifold that is cut. -/
theorem exists_diffeomorph_off [FiniteDimensional ℝ E'] [CompleteSpace E]
    [IsManifold I ∞ X] [IsManifold I' ∞ X'] (h : IsCutAlong I I' J e π jp jm) :
    ∃ (U : TopologicalSpace.Opens X') (V : TopologicalSpace.Opens X)
      (φ : U ≃ₘ^∞⟮I', I⟯ V),
      (U : Set X') = (range jp ∪ range jm)ᶜ ∧ (V : Set X) = (range e)ᶜ ∧
        ∀ u : U, (φ u : X) = π u := by
  have hcl := isClosed_range h
  obtain ⟨-, -, -, -, -, ⟨hs, hp, hsur, hbij⟩, ⟨-, -, hpre, hinj⟩, -⟩ := h
  let V : TopologicalSpace.Opens X := ⟨(range e)ᶜ, hcl.isOpen_compl⟩
  let U : TopologicalSpace.Opens X' := ⟨π ⁻¹' V, V.2.preimage hs.continuous⟩
  let f : U → V := fun u => ⟨π u, u.2⟩
  have hf : ContMDiff I' I ∞ f :=
    (ContMDiff.iff_comp_isImmersion (IsSmoothEmbedding.of_opens V).isImmersion).2
      ⟨(hs.continuous.comp continuous_subtype_val).subtype_mk _, hs.comp contMDiff_subtype_val⟩
  have hb : Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)), fun v => ?_⟩
    obtain ⟨p, hpv⟩ := hsur v
    exact ⟨⟨p, show π p ∈ (V : Set X) from hpv ▸ v.2⟩, Subtype.ext hpv⟩
  have hc : IsClosedMap f := IsClosedMap.restrictPreimage hp.isClosedMap (range e)ᶜ
  have hd : ∀ u, Bijective (mfderiv I' I f u) := by
    intro u
    have h1 : mfderiv I' I (Subtype.val ∘ f) u =
        (mfderiv I I (Subtype.val : V → X) (f u)).comp (mfderiv I' I f u) :=
      mfderiv_comp u (contMDiff_subtype_val.mdifferentiable (n := (∞ : ℕ∞ω)) (by simp) _)
        (hf.mdifferentiable (by simp) u)
    have h2 : mfderiv I' I (π ∘ Subtype.val) u =
        (mfderiv I' I π u).comp (mfderiv I' I' (Subtype.val : U → X') u) :=
      mfderiv_comp u (hs.mdifferentiable (by simp) _)
        (contMDiff_subtype_val.mdifferentiable (n := (∞ : ℕ∞ω)) (by simp) _)
    rw [Manifold.mfderiv_opens_subtype_val] at h1 h2
    have h3 : mfderiv I' I f u = mfderiv I' I π u := by
      exact (h1.symm.trans h2)
    rw [h3]
    exact hbij u
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_eq_of_isClosedMap hf hb hc hd
  refine ⟨U, V, φ, ?_, rfl, fun u => by rw [hφ]⟩
  change (π ⁻¹' (range e)ᶜ) = _
  rw [preimage_compl, hpre]

/-- A closed manifold cut along a hypersurface is compact with compact hypersurface, and its
boundary is the two copies, as for the source's closed manifolds. -/
theorem closed_case [CompactSpace X] [BoundarylessManifold I X] [FiniteDimensional ℝ E']
    (h : IsCutAlong I I' J e π jp jm) :
    CompactSpace X' ∧ CompactSpace Y ∧ I'.boundary X' = range jp ∪ range jm := by
  have hcl := isClosed_range h
  obtain ⟨-, ⟨-, he, -⟩, -, -, -, ⟨-, hp, -⟩, -, hb⟩ := h
  refine ⟨⟨by simpa using hp.isCompact_preimage isCompact_univ⟩, ⟨?_⟩, ?_⟩
  · rw [he.isInducing.isCompact_iff, image_univ]
    exact hcl.isCompact
  · rw [hb, ModelWithCorners.Boundaryless.boundary_eq_empty (I := I), preimage_empty, empty_union]

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ EY] [FiniteDimensional ℝ E] [TopologicalSpace G]
  {K : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold K ∞ N] [BoundarylessManifold K N]

omit [IsManifold K ∞ N] in
/-- The product of a cut with a manifold without boundary is the product cut along the product
of the hypersurface with that manifold. -/
theorem isCutAlong_prod (h : IsCutAlong I I' J e π jp jm) :
    IsCutAlong (I.prod K) (I'.prod K) (J.prod K) (Prod.map e (id : N → N))
      (Prod.map π (id : N → N)) (Prod.map jp id) (Prod.map jm id) := by
  obtain ⟨hd, ⟨hes, hee, hei, hin⟩, ⟨hps, hpe, hpi⟩, ⟨hms, hme, hmi⟩, hdisj,
    ⟨hs, hp, hsur, hbij⟩, ⟨hgp, hgm, hpre, hinj⟩, hb⟩ := h
  refine ⟨?_, ⟨hes.prodMap contMDiff_id, hee.prodMap .id, fun z => ?_, ?_⟩,
    ⟨hps.prodMap contMDiff_id, hpe.prodMap .id, fun z => ?_⟩,
    ⟨hms.prodMap contMDiff_id, hme.prodMap .id, fun z => ?_⟩, ?_,
    ⟨hs.prodMap contMDiff_id, hp.prodMap (Homeomorph.refl N).isProperMap, ?_, fun z => ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_prod]
    omega
  · rw [mfderiv_prodMap (hes.mdifferentiable (by simp) _) mdifferentiableAt_id, mfderiv_id]
    exact (hei _).prodMap injective_id
  · rintro _ ⟨z, rfl⟩
    rw [ModelWithCorners.interior_prod]
    exact ⟨hin ⟨z.1, rfl⟩, BoundarylessManifold.isInteriorPoint⟩
  · rw [mfderiv_prodMap (hps.mdifferentiable (by simp) _) mdifferentiableAt_id, mfderiv_id]
    exact (hpi _).prodMap injective_id
  · rw [mfderiv_prodMap (hms.mdifferentiable (by simp) _) mdifferentiableAt_id, mfderiv_id]
    exact (hmi _).prodMap injective_id
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb'⟩
    exact Set.disjoint_left.1 hdisj ⟨a.1, rfl⟩ ⟨b.1, congrArg Prod.fst hb'⟩
  · exact hsur.prodMap surjective_id
  · rw [mfderiv_prodMap (hs.mdifferentiable (by simp) _) mdifferentiableAt_id, mfderiv_id]
    exact (hbij _).prodMap bijective_id
  · rw [Prod.map_comp_map, hgp]; rfl
  · rw [Prod.map_comp_map, hgm]; rfl
  · rw [range_prodMap, range_prodMap, range_prodMap, range_id, preimage_prod_map_prod, hpre,
      preimage_id, union_prod]
  · rw [range_prodMap, range_id, preimage_prod_map_prod, preimage_id]
    intro a ha b hb' hab
    simp only [mem_compl_iff, mem_prod, mem_univ, and_true] at ha hb'
    exact Prod.ext (hinj ha hb' (congrArg Prod.fst hab)) (congrArg Prod.snd hab :)
  · rw [ModelWithCorners.boundary_of_boundaryless_right,
      ModelWithCorners.boundary_of_boundaryless_right, hb, range_prodMap, range_prodMap, range_id]
    ext z
    simp [Set.prod]

end General

/-- The line. -/
abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- The point. -/
abbrev Point := EuclideanSpace ℝ (Fin 0)

/-- The gluing map of the two half-lines. -/
abbrev fold : EuclideanHalfSpace 1 ⊕ EuclideanHalfSpace 1 → Line :=
  Sum.elim (fun y => y.1) fun y => -y.1

/-- The differential of the inclusion of the half-line is the identity. -/
theorem hasMFDerivAt_val (y : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) (𝓡 1) (fun y : EuclideanHalfSpace 1 => y.1) y
      (ContinuousLinearMap.id ℝ Line) :=
  (𝓡∂ 1).hasMFDerivAt

/-- The line cut at the origin is two closed half-lines: an example. -/
theorem isCutAlong_line :
    IsCutAlong (𝓡 1) (𝓡∂ 1) (𝓡 0) (fun _ : Point => (0 : Line)) fold
      (fun _ => Sum.inl 0) (fun _ => Sum.inr 0) := by
  have hcl : IsClosedEmbedding fun y : EuclideanHalfSpace 1 => y.1 :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).isClosedEmbedding_subtypeVal
  have hneg : IsClosedEmbedding fun y : EuclideanHalfSpace 1 => -y.1 :=
    (Homeomorph.neg Line).isClosedEmbedding.comp hcl
  have hsmooth : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ fun y : EuclideanHalfSpace 1 => y.1 :=
    (𝓡∂ 1).contMDiff
  have hd : ∀ x, Bijective (mfderiv (𝓡∂ 1) (𝓡 1) fold x) := by
    rintro (y | y)
    · rw [← mfderiv_comp_inl fold y, Sum.elim_comp_inl, (hasMFDerivAt_val y).mfderiv]
      exact bijective_id
    · rw [← mfderiv_comp_inr fold y, Sum.elim_comp_inr]
      show Bijective (mfderiv (𝓡∂ 1) (𝓡 1) (-fun y : EuclideanHalfSpace 1 => y.1) y)
      rw [((hasMFDerivAt_val y).neg).mfderiv]
      exact (Equiv.neg Line).bijective
  have hzero : ∀ y : EuclideanHalfSpace 1, y.1 = 0 ↔ y = 0 := fun y =>
    ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  refine ⟨by simp, ⟨contMDiff_const, IsEmbedding.of_subsingleton _,
    fun _ a b _ => Subsingleton.elim (α := Point) a b, ?_⟩,
    ⟨contMDiff_const, IsEmbedding.of_subsingleton _,
      fun _ a b _ => Subsingleton.elim (α := Point) a b⟩,
    ⟨contMDiff_const, IsEmbedding.of_subsingleton _,
      fun _ a b _ => Subsingleton.elim (α := Point) a b⟩,
    by simp, ⟨hsmooth.sumElim (ContMDiff.comp (I' := 𝓡 1) (contDiff_neg.contMDiff) hsmooth), ?_, ?_, hd⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x _ => BoundarylessManifold.isInteriorPoint
  · refine (isProperMap_iff_isClosedMap_and_compact_fibers).2
      ⟨continuous_subtype_val.sumElim (continuous_subtype_val.neg),
        isClosedMap_sumElim.2 ⟨hcl.isClosedMap, hneg.isClosedMap⟩, fun z => ?_⟩
    rw [Set.preimage_sumElim]
    exact ((hcl.isProperMap.isCompact_preimage isCompact_singleton).image continuous_inl).union
      ((hneg.isProperMap.isCompact_preimage isCompact_singleton).image continuous_inr)
  · intro z
    rcases le_total 0 (z 0) with h | h
    · exact ⟨Sum.inl ⟨z, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨-z, by simpa using h⟩, neg_neg z⟩
  · funext y; rfl
  · funext y; exact neg_zero
  · rw [range_const, range_const, range_const]
    ext (y | y) <;> simp [hzero]
  · rintro (a | a) ha (b | b) hb hab
    · exact congrArg _ (Subtype.ext hab)
    · exfalso
      have h0 : (a.1 : Line) 0 = -(b.1 0) := by simpa using congrArg (fun v : Line => v 0) hab
      exact ha ⟨0, (congrArg (fun v => v) (PiLp.ext fun i => by
        rw [Subsingleton.elim i 0]; simp; linarith [a.2, b.2] : a.1 = 0)).symm⟩
    · exfalso
      have h0 : -(a.1 0) = (b.1 : Line) 0 := by simpa using congrArg (fun v : Line => v 0) hab
      exact hb ⟨0, (PiLp.ext fun i => by
        rw [Subsingleton.elim i 0]; simp; linarith [a.2, b.2] : b.1 = 0).symm⟩
    · exact congrArg _ (Subtype.ext (neg_injective hab))
  · rw [ModelWithCorners.boundary_disjointUnion,
      ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 1), preimage_empty, empty_union,
      range_const, range_const]
    have hb : ∀ y : EuclideanHalfSpace 1, (𝓡∂ 1).IsBoundaryPoint y ↔ y = 0 := fun y => by
      rw [EuclideanHalfSpace.isBoundaryPoint_iff, ← hzero]
      exact ⟨fun h => PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h,
        fun h => by rw [h]; rfl⟩
    ext (y | y) <;> simp [ModelWithCorners.boundary, hb]

/-- The line with its identity is not the line cut at the origin: the copies would coincide. -/
theorem not_isCutAlong_id (jp jm : Point → Line) :
    ¬ IsCutAlong (𝓡 1) (𝓡 1) (𝓡 0) (fun _ : Point => (0 : Line)) id jp jm := fun h =>
  (preimage_singleton h 0).2 <| by
    have hp := congrFun h.2.2.2.2.2.2.1.1 0
    have hm := congrFun h.2.2.2.2.2.2.1.2.1 0
    exact hp.trans hm.symm

/-- One half-line is not the line cut at the origin: it does not cover the line. -/
theorem not_isCutAlong_halfLine (jp jm : Point → EuclideanHalfSpace 1) :
    ¬ IsCutAlong (𝓡 1) (𝓡∂ 1) (𝓡 0) (fun _ : Point => (0 : Line))
      (fun y : EuclideanHalfSpace 1 => y.1) jp jm := fun h => by
  obtain ⟨y, hy⟩ := h.2.2.2.2.2.1.2.2.1 (EuclideanSpace.single 0 (-1))
  have := y.2
  change y.1 = _ at hy
  rw [hy] at this
  simp at this
  linarith

/-- No point, as a manifold of dimension zero. -/
abbrev NoPoint := (⊥ : TopologicalSpace.Opens Point)

/-- Two lines folded onto one are not the line cut along the empty set: away from the
hypersurface the gluing map must be one to one. -/
theorem not_isCutAlong_twoSheets (e : NoPoint → Line) (jp jm : NoPoint → Line ⊕ Line) :
    ¬ IsCutAlong (𝓡 1) (𝓡 1) (𝓡 0) e (Sum.elim id id) jp jm := fun h => by
  have : IsEmpty NoPoint := ⟨fun y => y.2⟩
  have hinj := h.2.2.2.2.2.2.1.2.2.2
  rw [range_eq_empty e, preimage_empty, compl_empty] at hinj
  exact absurd (hinj (mem_univ (Sum.inl (0 : Line))) (mem_univ (Sum.inr (0 : Line))) rfl)
    Sum.inl_ne_inr

/-- One of two disjoint lines is not the two lines cut along the empty set: the gluing map must
reach every component. -/
theorem not_isCutAlong_oneComponent (e : NoPoint → Line ⊕ Line) (jp jm : NoPoint → Line) :
    ¬ IsCutAlong (𝓡 1) (𝓡 1) (𝓡 0) e (Sum.inl : Line → Line ⊕ Line) jp jm := fun h => by
  obtain ⟨t, ht⟩ := h.2.2.2.2.2.1.2.2.1 (Sum.inr 0)
  exact Sum.inl_ne_inr ht

/-- An empty plane has codimension `-1` in the line: the line with its identity is not the line cut
along it. -/
theorem not_isCutAlong_plane
    (e jp jm : (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) → Line) :
    ¬ IsCutAlong (𝓡 1) (𝓡 1) (𝓡 2) e id jp jm := fun h => by
  have h1 := h.1
  simp at h1

/-- An empty set of dimension zero has codimension two in the plane: the plane with its identity is
not the plane cut along it. -/
theorem not_isCutAlong_plane_point (e jp jm : NoPoint → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsCutAlong (𝓡 2) (𝓡 2) (𝓡 0) e id jp jm := fun h => by
  simpa using h.1

section Interval

variable {a b c d : ℝ} [Fact (a < b)] [Fact (c < d)]

/-- The inclusion of a closed interval into a larger one. -/
abbrev widen (h : Icc a b ⊆ Icc c d) (t : Icc a b) : Icc c d := ⟨t, h t.2⟩

theorem contMDiff_widen (h : Icc a b ⊆ Icc c d) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (widen h) :=
  contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨continuous_subtype_val.subtype_mk _, contMDiff_subtypeVal_Icc⟩

theorem bijective_mfderiv_widen (h : Icc a b ⊆ Icc c d) (t : Icc a b) :
    Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (widen h) t) := by
  have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val ∘ widen h) t =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc c d → ℝ) (widen h t)).comp
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) (widen h) t) :=
    mfderiv_comp t ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero _)
      ((contMDiff_widen h).mdifferentiable (by simp) t)
  have hinj : Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (widen h) t) := by
    intro v w hvw
    refine injective_mfderiv_subtypeVal_Icc t ?_
    change mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val ∘ widen h) t v = _
    rw [h1]
    change mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val (widen h t) _ = _
    exact (congrArg _ hvw).trans (congrArg (fun L => L w) h1).symm
  let L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (mfderiv (𝓡∂ 1) (𝓡∂ 1) (widen h) t).toLinearMap
  exact ⟨hinj, LinearMap.surjective_of_injective (f := L) hinj⟩

end Interval

/-- The interval from `a` to `b` cut at `c` between them is two intervals: an example with a
boundary, whose ends stay on the boundary of the cut beside the two new ends. -/
theorem isCutAlong_interval (a c b : ℝ) [hac : Fact (a < c)] [hcb : Fact (c < b)]
    [Fact (a < b)] :
    IsCutAlong (𝓡∂ 1) (𝓡∂ 1) (𝓡 0)
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⟨c, hac.out.le, hcb.out.le⟩ : Icc a b))
      (Sum.elim (fun t : Icc a c => (⟨t, t.2.1, t.2.2.trans hcb.out.le⟩ : Icc a b))
        fun t : Icc c b => ⟨t, hac.out.le.trans t.2.1, t.2.2⟩)
      (fun _ => Sum.inl ⟨c, hac.out.le, le_rfl⟩) (fun _ => Sum.inr ⟨c, le_rfl, hcb.out.le⟩) := by
  have hl : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb.out.le
  have hr : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.out.le
  refine ⟨by simp, ⟨contMDiff_const, IsEmbedding.of_subsingleton _,
      fun _ x y _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) x y, ?_⟩,
    ⟨contMDiff_const, IsEmbedding.of_subsingleton _,
      fun _ x y _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) x y⟩,
    ⟨contMDiff_const, IsEmbedding.of_subsingleton _,
      fun _ x y _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) x y⟩,
    by simp, ⟨(contMDiff_widen hl).sumElim (contMDiff_widen hr), ?_, ?_, ?_⟩,
    ⟨funext fun _ => rfl, funext fun _ => rfl, ?_, ?_⟩, ?_⟩
  · rintro x ⟨-, rfl⟩
    exact (mem_interior_Icc_iff _).2 ⟨hac.out, hcb.out⟩
  · exact ((contMDiff_widen hl).sumElim (contMDiff_widen hr)).continuous.isProperMap
  · intro x
    rcases le_total (x : ℝ) c with h | h
    · exact ⟨Sum.inl ⟨x, x.2.1, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, h, x.2.2⟩, rfl⟩
  · rintro (t | t)
    · rw [← mfderiv_comp_inl _ t, Sum.elim_comp_inl]
      exact bijective_mfderiv_widen hl t
    · rw [← mfderiv_comp_inr _ t, Sum.elim_comp_inr]
      exact bijective_mfderiv_widen hr t
  · rw [range_const, range_const, range_const]
    ext (t | t) <;> simp [Subtype.ext_iff]
  · rintro (s | s) hs (t | t) ht hst
    · exact congrArg _ (Subtype.ext (congrArg Subtype.val hst :))
    · exfalso
      have he : (s : ℝ) = t := congrArg Subtype.val hst
      exact hs ⟨0, Subtype.ext (le_antisymm (he ▸ t.2.1) s.2.2)⟩
    · exfalso
      have he : (s : ℝ) = t := congrArg Subtype.val hst
      exact hs ⟨0, Subtype.ext (le_antisymm s.2.1 (he ▸ t.2.2))⟩
    · exact congrArg _ (Subtype.ext (congrArg Subtype.val hst :))
  · rw [ModelWithCorners.boundary_disjointUnion, boundary_Icc, boundary_Icc, boundary_Icc,
      range_const, range_const]
    have := hac.out
    have := hcb.out
    ext (t | t) <;> simp [Subtype.ext_iff]
    all_goals constructor
    all_goals intro h
    all_goals rcases t with ⟨t, ht⟩
    all_goals simp at h ⊢
    all_goals grind

/-- The cylinder cut along a circle is two half-cylinders: an example whose hypersurface has
positive dimension. -/
theorem isCutAlong_cylinder :
    IsCutAlong ((𝓡 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 0).prod (𝓡 1))
      (Prod.map (fun _ : Point => (0 : Line)) (id : Circle → Circle)) (Prod.map fold id)
      (Prod.map (fun _ => Sum.inl 0) id) (Prod.map (fun _ => Sum.inr 0) id) :=
  isCutAlong_prod isCutAlong_line

/-- A band cut along its middle circle is two bands: an example with boundary whose hypersurface
has positive dimension. -/
theorem isCutAlong_band (a c b : ℝ) [hac : Fact (a < c)] [hcb : Fact (c < b)] [Fact (a < b)] :
    IsCutAlong ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 0).prod (𝓡 1))
      (Prod.map (fun _ : EuclideanSpace ℝ (Fin 0) => (⟨c, hac.out.le, hcb.out.le⟩ : Icc a b))
        (id : Circle → Circle))
      (Prod.map (Sum.elim (fun t : Icc a c => (⟨t, t.2.1, t.2.2.trans hcb.out.le⟩ : Icc a b))
        fun t : Icc c b => ⟨t, hac.out.le.trans t.2.1, t.2.2⟩) id)
      (Prod.map (fun _ => Sum.inl ⟨c, hac.out.le, le_rfl⟩) id)
      (Prod.map (fun _ => Sum.inr ⟨c, le_rfl, hcb.out.le⟩) id) :=
  isCutAlong_prod (isCutAlong_interval a c b)

/-- The cube of a number stops at zero. -/
theorem hasDerivAt_cube_zero : HasDerivAt (fun t : ℝ => t ^ 3) 0 0 := by
  simpa using hasDerivAt_pow 3 (0 : ℝ)

/-- The line with the map `t ↦ t³` is not the line cut along the empty set: this homeomorphism stops
at zero, while a gluing map is a diffeomorphism away from the hypersurface. -/
theorem not_isCutAlong_cubeMap (e jp jm : NoPoint → ℝ) :
    ¬ IsCutAlong 𝓘(ℝ) 𝓘(ℝ) (𝓡 0) e (fun t : ℝ => t ^ 3) jp jm := fun h => by
  have hi := (h.2.2.2.2.2.1.2.2.2 0).1
  rw [hasDerivAt_cube_zero.hasFDerivAt.hasMFDerivAt.mfderiv] at hi
  have h1 : (1 : ℝ) = 0 := hi <| by
    show (1 : ℝ) • (0 : ℝ) = (0 : ℝ) • (0 : ℝ)
    simp
  exact one_ne_zero h1

/-- The plane is not cut along a line whose parametrisation stops at a point. -/
theorem not_isCutAlong_cube (π : (EuclideanHalfSpace 1 ⊕ EuclideanHalfSpace 1) × ℝ → Line × ℝ)
    (jp jm : Point × ℝ → (EuclideanHalfSpace 1 ⊕ EuclideanHalfSpace 1) × ℝ) :
    ¬ IsCutAlong ((𝓡 1).prod 𝓘(ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ)) ((𝓡 0).prod 𝓘(ℝ))
      (Prod.map (fun _ : Point => (0 : Line)) fun t : ℝ => t ^ 3) π jp jm := fun h => by
  have hi := h.2.1.2.2.1 (0, 0)
  have hm := hasDerivAt_cube_zero.hasFDerivAt.hasMFDerivAt
  rw [mfderiv_prodMap mdifferentiableAt_const hm.mdifferentiableAt, hm.mfderiv] at hi
  have h1 := hi (a₁ := ((0 : Point), (1 : ℝ))) (a₂ := ((0 : Point), (0 : ℝ))) (Prod.ext rfl (by simp; rfl))
  exact one_ne_zero (congrArg Prod.snd h1)

section Sides

variable {n : ℕ} [NeZero n] {E H EY HY : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} {Y X X' : Type*} [TopologicalSpace Y]
  [ChartedSpace HY Y] [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace n) X'] [IsManifold (𝓡∂ n) ∞ X']
  {e : Y → X} {π : X' → X} {jp jm : Y → X'}

open Filter in
/-- The image of a manifold with boundary under a map with bijective differential at a boundary
point contains, in a chart, the short segments at the image point in the inward directions. -/
theorem eventually_mem_image_of_inward {f : X' → X} {x : X'} (hf : ContMDiff (𝓡∂ n) I ∞ f)
    (hd : Bijective (mfderiv (𝓡∂ n) I f x)) (hx : (𝓡∂ n).IsBoundaryPoint x)
    (v : EuclideanSpace ℝ (Fin n)) (hv : 0 < v 0) {U : Set X'} (hU : U ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ z ∈ U, (𝓡∂ n).IsInteriorPoint z ∧
      f z = (extChartAt I (f x)).symm
        (extChartAt I (f x) (f x) + t • @id E (mfderiv (𝓡∂ n) I f x v)) := by
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n) with hℓ
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hℓe₀ : ℓ e₀ = 1 := by simp [hℓ, e₀]
  have hrange : range (𝓡∂ n) = {u | 0 ≤ ℓ u} := range_modelWithCornersEuclideanHalfSpace n
  set φ : EuclideanSpace ℝ (Fin n) → E := writtenInExtChartAt (𝓡∂ n) I x f with hφ
  set u₀ := extChartAt (𝓡∂ n) x x with hu₀
  have hu₀0 : ℓ u₀ = 0 := by
    have h := (𝓡∂ n).isBoundaryPoint_iff.1 hx
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have hφu₀ : φ u₀ = extChartAt I (f x) (f x) := by
    simp only [hφ, hu₀, writtenInExtChartAt, comp_apply, extChartAt_to_inv]
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective
      (show EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E from (mfderiv (𝓡∂ n) I f x).toLinearMap)
      hd).toContinuousLinearEquiv
  have hdφ : HasFDerivWithinAt φ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] E) {u | 0 ≤ ℓ u} u₀ := by
    rw [← hrange]
    exact ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hc : ContDiffWithinAt ℝ 1 φ {u | 0 ≤ ℓ u} u₀ := by
    rw [← hrange]
    exact ((contMDiffAt_iff.1 (hf x)).2).of_le (by simp)
  obtain ⟨ψ, hψ, hψφ, -⟩ := HalfSpace.exists_hasStrictFDerivAt_eqOn ℓ hℓe₀ hu₀0.ge hc hdφ
  have : CompleteSpace E := (have := A.toLinearEquiv.finiteDimensional; FiniteDimensional.complete ℝ E)
  set g := hψ.localInverse ψ A u₀ with hg
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => g (ψ u₀ + t • A v) with hγ
  have hline : HasDerivAt (fun t : ℝ => ψ u₀ + t • A v) (A v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A v)).const_add (ψ u₀)
  have hγd : HasDerivAt γ v 0 := by
    have h : HasFDerivAt g (A.symm : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (ψ u₀ + (0 : ℝ) • A v) := by
      simpa using hψ.to_localInverse.hasFDerivAt
    exact (show (A.symm : E →L[ℝ] _) (A v) = v from A.symm_apply_apply v) ▸ h.comp_hasDerivAt (0 : ℝ) hline
  have hγ0 : γ 0 = u₀ := by simp [hγ, hg]
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ℓ (γ t) := by
    have hs : Tendsto (slope (fun t => ℓ (γ t)) 0) (𝓝[>] 0) (𝓝 (ℓ v)) :=
      (hasDerivAt_iff_tendsto_slope.1 (ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd)).mono_left
        (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
    filter_upwards [hs.eventually_const_lt (show 0 < ℓ v from hv), self_mem_nhdsWithin] with t h ht
    have ht' : (0 : ℝ) < t := ht
    rw [slope_def_field, hγ0, hu₀0, sub_zero, sub_zero] at h
    exact (div_pos_iff_of_pos_right ht').1 h
  have hright : ∀ᶠ t in 𝓝 (0 : ℝ), ψ (γ t) = ψ u₀ + t • A v := by
    have h0 : Tendsto (fun t : ℝ => ψ u₀ + t • A v) (𝓝 0) (𝓝 (ψ u₀)) := by
      simpa using hline.continuousAt.tendsto
    exact h0.eventually hψ.eventually_right_inverse
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ (extChartAt (𝓡∂ n) x).symm ⁻¹'
      (U ∩ f ⁻¹' (extChartAt I (f x)).source ∩ (chartAt (EuclideanHalfSpace n) x).source) ∩
      (𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target := by
    refine hγd.continuousAt.preimage_mem_nhds ?_
    rw [hγ0]
    refine inter_mem ?_ ?_
    · refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact inter_mem (inter_mem hU
        ((hf x).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))))
        ((chartAt _ x).open_source.mem_nhds (mem_chart_source _ x))
    · refine ((chartAt (EuclideanHalfSpace n) x).open_target.preimage
        (𝓡∂ n).continuous_symm).mem_nhds ?_
      have h := mem_extChartAt_target (I := 𝓡∂ n) x
      rw [extChartAt_target] at h
      exact h.1
  filter_upwards [hpos, hright.filter_mono nhdsWithin_le_nhds,
    hnear.filter_mono nhdsWithin_le_nhds] with t ht heq hmem
  obtain ⟨⟨⟨huU, hufs⟩, husrc⟩, hutgt⟩ := hmem
  have hr : γ t ∈ range (𝓡∂ n) := by rw [hrange]; exact ht.le
  refine ⟨(extChartAt (𝓡∂ n) x).symm (γ t), huU, ?_, ?_⟩
  · refine ((𝓡∂ n).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace n) x) husrc).2 ?_
    refine mem_interior.2 ⟨_, ?_, ((chartAt (EuclideanHalfSpace n) x).open_target.preimage
      (𝓡∂ n).continuous_symm).inter (isOpen_interior (s := range (𝓡∂ n))), ?_⟩
    · rw [OpenPartialHomeomorph.extend_target]
      exact inter_subset_inter_right _ interior_subset
    · change extChartAt (𝓡∂ n) x ((extChartAt (𝓡∂ n) x).symm (γ t)) ∈ _
      rw [(extChartAt (𝓡∂ n) x).right_inv (by rw [extChartAt_target]; exact ⟨hutgt, hr⟩)]
      refine ⟨hutgt, ?_⟩
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact ht
  · rw [hψφ _ ht.le, hψφ _ hu₀0.ge, hφu₀] at heq
    exact ((extChartAt I (f x)).left_inv hufs).symm.trans
      (congrArg (extChartAt I (f x)).symm heq)

variable [T2Space X']

/-- No direction of the tangent space at the hypersurface comes from inward vectors at both
copies. -/
theorem not_both_inward (h : IsCutAlong I (𝓡∂ n) J e π jp jm) (y : Y)
    (v w : EuclideanSpace ℝ (Fin n)) (hv : 0 < v 0) (hw : 0 < w 0) :
    @id E (mfderiv (𝓡∂ n) I π (jp y) v) ≠ @id E (mfderiv (𝓡∂ n) I π (jm y) w) := fun heq => by
  have hb := isBoundaryPoint_copy h y
  have hne := (preimage_singleton h y).2
  obtain ⟨-, -, -, -, -, ⟨hs, -, -, hbij⟩, ⟨hgp, hgm, hpre, hinj⟩, hbd⟩ := h
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  have h1 := eventually_mem_image_of_inward hs (hbij _) hb.1 v hv (hU.mem_nhds hxU)
  have h2 := eventually_mem_image_of_inward hs (hbij _) hb.2.1 w hw (hV.mem_nhds hyV)
  obtain ⟨t, ⟨a, haU, hai, ha⟩, ⟨b, hbV, hbi, hb'⟩⟩ := (h1.and h2).exists
  have hpt : π (jm y) = π (jp y) := (congrFun hgm y).trans (congrFun hgp y).symm
  have hab : π a = π b := by
    rw [ha, hb', hpt]
    exact congrArg (fun q : E => (extChartAt I (π (jp y))).symm
      (extChartAt I (π (jp y)) (π (jp y)) + t • q)) heq
  have hoff : ∀ z, (𝓡∂ n).IsInteriorPoint z → z ∈ (π ⁻¹' range e)ᶜ := fun z hz hmem => by
    refine Set.disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := X')) hz ?_
    rw [hbd]
    exact Or.inr (hpre.le hmem)
  exact Set.disjoint_left.1 hUV haU (hinj (hoff a hai) (hoff b hbi) hab ▸ hbV)

/-- The two copies lie on opposite sides of the hypersurface: if two vectors at the copies have
one image, one is inward exactly when the other is outward. -/
theorem copies_opposite_sides (h : IsCutAlong I (𝓡∂ n) J e π jp jm) (y : Y)
    {v w : EuclideanSpace ℝ (Fin n)}
    (hvw : @id E (mfderiv (𝓡∂ n) I π (jp y) v) = @id E (mfderiv (𝓡∂ n) I π (jm y) w)) :
    (0 < v 0 ↔ w 0 < 0) := by
  obtain ⟨-, -, -, -, -, ⟨-, -, -, hbij⟩, -⟩ := id h
  let A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := LinearEquiv.ofBijective
    (show EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E from (mfderiv (𝓡∂ n) I π (jp y)).toLinearMap) (hbij _)
  let B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := LinearEquiv.ofBijective
    (show EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E from (mfderiv (𝓡∂ n) I π (jm y)).toLinearMap) (hbij _)
  let C : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A.trans B.symm
  have key : ∀ a : EuclideanSpace ℝ (Fin n), 0 < a 0 → C a 0 < 0 := by
    intro a ha
    have hnp : ∀ b : EuclideanSpace ℝ (Fin n), 0 < b 0 → ¬ 0 < C b 0 := fun b hb hc =>
      not_both_inward h y b (C b) hb hc (B.apply_symm_apply (A b)).symm
    refine lt_of_le_of_ne (not_lt.1 (hnp a ha)) fun h0 => ?_
    have hE : 0 < (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 := by simp
    set a' := C.symm (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    obtain ⟨s, hs, hsa⟩ : ∃ s : ℝ, 0 < s ∧ 0 < a 0 + s * a' 0 := by
      have hev : ∀ᶠ s : ℝ in 𝓝 0, 0 < a 0 + s * a' 0 :=
        ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).eventually_const_lt
          (by simpa using ha)
      exact ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists.imp
        fun s hs => ⟨(hs.2 : (0 : ℝ) < s), hs.1⟩
    refine hnp (a + s • a') (by simpa using hsa) ?_
    rw [map_add, map_smul, LinearEquiv.apply_symm_apply]
    simp [h0, hs]
  have hw : C v = w := B.injective ((B.apply_symm_apply (A v)).trans hvw)
  subst hw
  refine ⟨key v, fun hneg => ?_⟩
  by_contra hv
  rcases lt_or_eq_of_le (not_lt.1 hv) with hv' | hv'
  · have := key (-v) (by simpa using hv')
    simp only [map_neg, PiLp.neg_apply] at this
    linarith
  · set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ) with he₀
    obtain ⟨s, hs, hsc⟩ : ∃ s : ℝ, 0 < s ∧ 0 < -C v 0 + s * C e₀ 0 := by
      have hev : ∀ᶠ s : ℝ in 𝓝 0, 0 < -C v 0 + s * C e₀ 0 :=
        ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).eventually_const_lt
          (by simpa using hneg)
      exact ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists.imp
        fun s hs => ⟨(hs.2 : (0 : ℝ) < s), hs.1⟩
    have := key (-v + s • e₀) (by simp [he₀, hv', hs])
    simp at this
    linarith

variable [IsManifold I 1 X] [IsManifold J 1 Y] [BoundarylessManifold J Y] [FiniteDimensional ℝ EY]

/-- With a map that preserves orientation, orientations of the hypersurface that make the two
copies the oriented boundary of the cut are opposite. -/
theorem orientations_opposite [IsManifold (𝓡∂ n) 1 X'] (h : IsCutAlong I (𝓡∂ n) J e π jp jm)
    {oX : Orientation I X} {oX' : Orientation (𝓡∂ n) X'} (ho : oX'.Preserves oX π)
    {oY oY' : Orientation J Y}
    (hbd : (oY.sum oY').IsBoundary (Sum.elim jp jm) oX') : oY' = -oY := by
  have hsides := copies_opposite_sides h
  have hbp := isBoundaryPoint_copy h
  obtain ⟨-, -, ⟨hps, -, hpi⟩, ⟨hms, -, hmi⟩, -, ⟨hs, -, -, hbij⟩, ⟨hgp, hgm, -, -⟩, -⟩ := id h
  obtain ⟨-, -, -, -, hdim, hor⟩ := hbd
  ext y : 1
  have hdp := (hps.mdifferentiable (by simp)) y
  have hdm := (hms.mdifferentiable (by simp)) y
  let b : Basis (Fin (finrank ℝ EY)) ℝ (TangentSpace J y) :=
    (Module.finBasis ℝ EY : Basis (Fin (finrank ℝ EY)) ℝ EY)
  obtain ⟨c, hc0, hci⟩ := exists_basis_isOutwardPointing hdp
    BoundarylessManifold.isInteriorPoint (hbp y).1 (hpi y) hdim b
  obtain ⟨c', hc'0, hc'i⟩ := exists_basis_isOutwardPointing hdm
    BoundarylessManifold.isInteriorPoint (hbp y).2.1 (hmi y) hdim b
  have hp : b.orientation = oY.toFun y ↔ c.orientation = oX'.toFun (jp y) :=
    hor (Sum.inl y) b c hc0 fun i => by
      rw [← mfderiv_comp_inl (Sum.elim jp jm) y, Sum.elim_comp_inl]
      exact hci i
  have hm : b.orientation = oY'.toFun y ↔ c'.orientation = oX'.toFun (jm y) :=
    hor (Sum.inr y) b c' hc'0 fun i => by
      rw [← mfderiv_comp_inr (Sum.elim jp jm) y, Sum.elim_comp_inr]
      exact hc'i i
  obtain ⟨A, hA, hAo⟩ := ho (jp y)
  obtain ⟨B, hB, hBo⟩ := ho (jm y)
  have hpt : π (jm y) = π (jp y) := (congrFun hgm y).trans (congrFun hgp y).symm
  let A' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := A
  let B' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := B
  let C : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := B'.trans A'.symm
  have h1 : (oX.toFun (π (jm y)) : _root_.Orientation ℝ E (Fin (finrank ℝ E))) =
      oX.toFun (π (jp y)) := by rw [hpt]
  have h2 : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) B'
      (oX'.toFun (jm y)) = _root_.Orientation.map _ A' (oX'.toFun (jp y)) :=
    (_root_.Orientation.reindex ℝ E (finCongr A'.finrank_eq)).injective
      ((hBo.trans h1).trans hAo.symm)
  have hCo : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) C
      (oX'.toFun (jm y)) = oX'.toFun (jp y) := by
    refine Eq.trans ?_ ((congrArg (_root_.Orientation.map _ A').symm h2).trans
      ((_root_.Orientation.map _ A').symm_apply_apply _))
    induction (oX'.toFun (jm y)) using Module.Ray.ind with
    | h v hv => rfl
  let d : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (c' : Basis _ ℝ (EuclideanSpace ℝ (Fin n))).map C
  have hdi : ∀ i, i ≠ Fin.cast hdim 0 → d i = c i := fun i hi => by
    obtain ⟨k, rfl⟩ : ∃ k : Fin (finrank ℝ EY), Fin.cast hdim k.succ = i := by
      obtain ⟨m, rfl⟩ : ∃ m, Fin.cast hdim m = i := ⟨Fin.cast hdim.symm i, by simp⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 fun hm0 : m = 0 => hi (hm0 ▸ rfl)
      exact ⟨k, rfl⟩
    have hcomp : ∀ (j : Y → X') (hj : MDifferentiableAt J (𝓡∂ n) j y), π ∘ j = e →
        ∀ u, mfderiv (𝓡∂ n) I π (j y) (mfderiv J (𝓡∂ n) j y u) = mfderiv J I e y u :=
      fun j hj hje u => by
        rw [← hje, mfderiv_comp y (hs.mdifferentiable (by simp) _) hj]
        rfl
    show C (c' _) = c _
    apply A'.injective
    refine (LinearEquiv.apply_symm_apply _ _).trans ?_
    refine (hB _).trans (Eq.trans ?_ (hA _).symm)
    rw [hci k, hc'i k]
    exact (hcomp jm hdm hgm (b k)).trans (hcomp jp hdp hgp (b k)).symm
  have hopp : d.orientation = -(c : Basis _ ℝ (EuclideanSpace ℝ (Fin n))).orientation := by
    set k := Fin.cast hdim 0
    let c₁ := (c : Basis _ ℝ (EuclideanSpace ℝ (Fin n))).unitsSMul (Function.update 1 k (-1 : ℝˣ))
    have hc₁ : ∀ i, i ≠ k → c₁ i = c i := fun i hi => by
      simp [c₁, Basis.unitsSMul_apply, Function.update_of_ne hi]
    have hk : c₁ k = -(c k) := by simp [c₁, Basis.unitsSMul_apply]
    have h0 : @id (EuclideanSpace ℝ (Fin n)) (c k) 0 < 0 :=
      ((isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2
    have h0' : @id (EuclideanSpace ℝ (Fin n)) (c' k) 0 < 0 :=
      ((isOutwardPointing_iff_apply_zero_neg _ _).1 hc'0).2
    have hCk : 0 < d k 0 :=
      (hsides y (v := d k) (w := c' k) (by
        show @id E (mfderiv (𝓡∂ n) I π (jp y) (C (c' k))) = _
        exact (hA _).symm.trans ((A'.apply_symm_apply _).trans (hB _)))).2 h0'
    rw [← Basis.orientation_neg_single (c : Basis _ ℝ (EuclideanSpace ℝ (Fin n))) k]
    refine Module.Basis.orientation_eq_of_forall_ne d c₁ k
      (fun i hi => (hdi i hi).trans (hc₁ i hi).symm)
      (-(EuclideanSpace.proj (0 : Fin n)).toLinearMap) (fun i hi => ?_) ?_ ?_
    · obtain ⟨m, rfl⟩ : ∃ m, Fin.cast hdim m = i := ⟨Fin.cast hdim.symm i, by simp⟩
      obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.2 fun hm0 : m = 0 => hi (hm0 ▸ rfl)
      have e₁ : c₁ (Fin.cast hdim q.succ) =
          @id (EuclideanSpace ℝ (Fin n)) (mfderiv J (𝓡∂ n) jp y (b q)) :=
        (hc₁ _ hi).trans (hci q)
      refine (congrArg (fun u : EuclideanSpace ℝ (Fin n) => -(u 0)) e₁).trans ?_
      exact neg_eq_zero.2
        (mfderiv_apply_zero_eq_zero hdp BoundarylessManifold.isInteriorPoint (hbp y).1 _)
    · show -(d k 0) < 0
      linarith
    · refine lt_of_eq_of_lt (congrArg (fun u : EuclideanSpace ℝ (Fin n) => -(u 0)) hk) ?_
      show -(-(@id (EuclideanSpace ℝ (Fin n)) (c k) 0)) < 0
      linarith
  have hmap : d.orientation = _root_.Orientation.map _ C c'.orientation :=
    Basis.orientation_map _ _
  have hiff : c'.orientation = oX'.toFun (jm y) ↔ ¬ c.orientation = oX'.toFun (jp y) := by
    have e₁ : c'.orientation = oX'.toFun (jm y) ↔ d.orientation = oX'.toFun (jp y) :=
      ⟨fun h' => hmap.trans ((congrArg (_root_.Orientation.map _ C) h').trans hCo),
        fun h' => (_root_.Orientation.map _ C).injective ((hmap.symm.trans h').trans hCo.symm)⟩
    refine e₁.trans ?_
    rw [hopp]
    constructor
    · intro h1 h2
      exact Module.Ray.ne_neg_self _ (h2.trans h1.symm)
    · exact fun h1 => ((Basis.orientation_ne_iff_eq_neg _ _).1 (Ne.symm h1)).symm
  rw [← hp] at hiff
  rw [← hm] at hiff
  show oY'.toFun y = -oY.toFun y
  by_cases hb : b.orientation = oY.toFun y
  · rw [(Basis.orientation_ne_iff_eq_neg b _).1 (Ne.symm fun h' => hiff.1 h' hb), hb]
  · rw [← hiff.2 hb, (Basis.orientation_ne_iff_eq_neg b _).1 (Ne.symm hb)]
    exact (neg_neg b.orientation).symm

end Sides

open BordismB in
/-- The torus cut along a circle is the cylinder: the gluing map preserves orientation and the
oriented boundary of the cut is the circle and the reversed circle. -/
theorem isCutAlong_torus :
    IsCutAlong ((𝓡 1).prod (𝓡 1)) (𝓡∂ 2) (𝓡 1) CylinderTorus.embedding CylinderTorus.glue
        (CylinderTorus.cylinderBend.outEnd ∘ Sum.inl) (CylinderTorus.cylinderBend.outEnd ∘ Sum.inr) ∧
      CylinderTorus.cylinderBend.orientation.Preserves
        (Surface.circleOrientation.prod Surface.circleOrientation) CylinderTorus.glue ∧
      (BordismB.circle.orientation.sum (-BordismB.circle.orientation)).IsBoundary
        CylinderTorus.cylinderBend.outEnd CylinderTorus.cylinderBend.orientation :=
  ⟨CylinderTorus.isCutAlong_glue, CylinderTorus.preserves_glue,
    isBoundary_outEnd CylinderTorus.cylinderBend⟩

end

end Manifold.CutAlongSanity
