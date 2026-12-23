/-
Smooth relative multicurves: isotopy relative to the boundary is an equivalence relation,
diffeomorphisms of the surface preserve the notions, end points, and isotopy classes.
-/
import Canon.Surface.SmoothRelMulticurve
import Canon.Lemmas.Surface.SmoothMulticurve

/-!
# Smooth relative multicurves: first properties

First properties of the notions of `Canon.Surface.SmoothRelMulticurve`.

## Main results

* `Surface.smoothIsotopicRelBoundary_equivalence`: smooth isotopy relative to the boundary is an
  equivalence relation on the subsets of the surface.
* `Surface.SmoothIsotopicRelBoundary.exists_diffeomorph`: subsets that are smoothly isotopic
  relative to the boundary differ by a diffeomorphism of the surface that fixes every boundary
  point.
* `Surface.isSmoothRelMulticurve_empty_iff`: without end points, the smooth relative multicurves
  are the smooth multicurves.
* `Surface.IsSmoothRelMulticurve.inter_boundary_eq`, `Surface.IsSmoothRelMulticurve.even_ncard`:
  the end points of a smooth relative multicurve are its points on the boundary, and their
  number is even.
* `Surface.IsSmoothRelMulticurve.image`: a diffeomorphism of the surface carries smooth relative
  multicurves to smooth relative multicurves.
* `Surface.IsSmoothRelMulticurve.union`: the union of two disjoint smooth relative multicurves
  is a smooth relative multicurve.
* `Surface.SmoothRelMulticurveClass.mk_eq_mk_iff`: two smooth relative multicurves with the same
  end points have the same class exactly if they are smoothly isotopic relative to the boundary.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

open Skein Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Smooth isotopy relative to the boundary -/

/-- Every subset is smoothly isotopic to itself relative to the boundary. -/
theorem SmoothIsotopicRelBoundary.refl (C : Set F) : SmoothIsotopicRelBoundary C C :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, by
    show (fun p : F => p) '' C = C
    exact image_id' C⟩

/-- Smooth isotopy relative to the boundary is symmetric: the inverse isotopy. -/
theorem SmoothIsotopicRelBoundary.symm {C D : Set F} (h : SmoothIsotopicRelBoundary C D) :
    SmoothIsotopicRelBoundary D C := by
  obtain ⟨Φ, h1, h0, hb, him⟩ := h
  have h1' := fst_symm_apply_of_fst Φ h1
  refine ⟨Φ.symm, h1', fun p => ?_, fun t p hp => ?_, ?_⟩
  · rw [← h0 p, Φ.symm_apply_apply, h0]
  · rw [← hb t p hp, Φ.symm_apply_apply, hb t p hp]
  · rw [← him, image_image]
    have hΦ : ∀ p, Φ (1, p) = (1, (Φ (1, p)).2) := fun p => Prod.ext (h1 _) rfl
    have hid : ∀ p : F, (Φ.symm (1, (Φ (1, p)).2)).2 = p := fun p => by
      rw [← hΦ p, Φ.symm_apply_apply]
    simp only [hid]
    exact image_id' C

/-- Smooth isotopy relative to the boundary is transitive: the composite isotopy. -/
theorem SmoothIsotopicRelBoundary.trans {C D D' : Set F} (h : SmoothIsotopicRelBoundary C D)
    (h' : SmoothIsotopicRelBoundary D D') : SmoothIsotopicRelBoundary C D' := by
  obtain ⟨Φ, h1, h0, hb, him⟩ := h
  obtain ⟨Ψ, k1, k0, kb, kim⟩ := h'
  refine ⟨Φ.trans Ψ, fun x => ?_, fun p => ?_, fun t p hp => ?_, ?_⟩
  · simp [k1, h1]
  · simp [k0, h0]
  · simp [kb t p hp, hb t p hp]
  · have hΦ : ∀ p, Φ (1, p) = (1, (Φ (1, p)).2) := fun p => Prod.ext (h1 _) rfl
    have hfun : (fun p => ((Φ.trans Ψ) (1, p)).2) =
        (fun p => (Ψ (1, p)).2) ∘ fun p => (Φ (1, p)).2 := by
      ext p
      simp only [Function.comp_apply]
      rw [← hΦ]
      rfl
    rw [hfun, image_comp, him, kim]

/-- Smooth isotopy relative to the boundary is an equivalence relation on the subsets of the
surface. -/
theorem smoothIsotopicRelBoundary_equivalence :
    Equivalence (SmoothIsotopicRelBoundary (F := F)) :=
  ⟨SmoothIsotopicRelBoundary.refl, SmoothIsotopicRelBoundary.symm,
    SmoothIsotopicRelBoundary.trans⟩

/-- Subsets that are smoothly isotopic relative to the boundary are smoothly isotopic. -/
theorem SmoothIsotopicRelBoundary.smoothIsotopic {C D : Set F}
    (h : SmoothIsotopicRelBoundary C D) : SmoothIsotopic C D := by
  obtain ⟨Φ, h1, h0, -, him⟩ := h
  exact ⟨Φ, h1, h0, him⟩

/-- On a surface without boundary points, smooth isotopy relative to the boundary is smooth
isotopy. -/
theorem smoothIsotopicRelBoundary_iff_smoothIsotopic (hF : (𝓡∂ 2).boundary F = ∅) {C D : Set F} :
    SmoothIsotopicRelBoundary C D ↔ SmoothIsotopic C D := by
  refine ⟨fun h => h.smoothIsotopic, ?_⟩
  rintro ⟨Φ, h1, h0, him⟩
  exact ⟨Φ, h1, h0, fun t p hp => absurd (hF ▸ hp) (notMem_empty p), him⟩

/-- Subsets that are smoothly isotopic relative to the boundary differ by a diffeomorphism of
the surface that fixes every boundary point, the time-one map of the isotopy. -/
theorem SmoothIsotopicRelBoundary.exists_diffeomorph {C D : Set F}
    (h : SmoothIsotopicRelBoundary C D) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, (∀ p ∈ (𝓡∂ 2).boundary F, φ p = p) ∧ φ '' C = D := by
  obtain ⟨Φ, h1, -, hb, him⟩ := h
  refine ⟨timeDiffeo Φ h1 1, fun p hp => ?_, him⟩
  rw [timeDiffeo_apply, hb 1 p hp]

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A diffeomorphism of the surface that fixes every boundary point carries a subset to a subset
with the same points on the boundary. -/
theorem image_inter_boundary_eq (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F)
    (hφ : ∀ p ∈ (𝓡∂ 2).boundary F, φ p = p) (C : Set F) :
    φ '' C ∩ (𝓡∂ 2).boundary F = C ∩ (𝓡∂ 2).boundary F := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    have hpb : p ∈ (𝓡∂ 2).boundary F := (isBoundaryPoint_homeomorph_iff φ.toHomeomorph p).1 hx
    rw [hφ p hpb]
    exact ⟨hp, hpb⟩
  · rintro ⟨hx, hxb⟩
    exact ⟨⟨x, hx, hφ x hxb⟩, hxb⟩

/-- Subsets that are smoothly isotopic relative to the boundary have the same points on the
boundary. -/
theorem SmoothIsotopicRelBoundary.inter_boundary_eq {C D : Set F}
    (h : SmoothIsotopicRelBoundary C D) :
    C ∩ (𝓡∂ 2).boundary F = D ∩ (𝓡∂ 2).boundary F := by
  obtain ⟨φ, hφ, rfl⟩ := h.exists_diffeomorph
  exact (image_inter_boundary_eq φ hφ C).symm

/-- Only the empty set is smoothly isotopic to the empty set relative to the boundary. -/
theorem smoothIsotopicRelBoundary_empty_left_iff {D : Set F} :
    SmoothIsotopicRelBoundary ∅ D ↔ D = ∅ := by
  constructor
  · rintro ⟨Φ, -, -, -, him⟩
    rw [← him, image_empty]
  · rintro rfl
    exact SmoothIsotopicRelBoundary.refl _

/-! ### The tangent space of the boundary under a diffeomorphism -/

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a diffeomorphism of the surface carries the vectors tangent to the
boundary at a point to vectors tangent to the boundary at the image point.  The image point is
given as `y` with a proof that it is the image of `x`. -/
theorem mfderiv_mem_boundaryTangentSpace (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) {x y : F} (hxy : φ x = y)
    {v : TangentSpace (𝓡∂ 2) x} (hv : v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v : EuclideanSpace ℝ (Fin 2)) ∈
      Manifold.boundaryTangentSpace (𝓡∂ 2) y := by
  subst hxy
  have hle : Manifold.boundaryTangentSpace (𝓡∂ 2) x ≤
      (Manifold.boundaryTangentSpace (𝓡∂ 2) (φ x)).comap
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨ε, hε, p, hp, hpb, hp0, rfl⟩
    subst hp0
    refine Submodule.subset_span ⟨ε, hε, fun t => φ (p t), φ.contMDiff.comp_contMDiffOn hp,
      fun t ht => ?_, rfl, ?_⟩
    · exact (isBoundaryPoint_homeomorph_iff φ.toHomeomorph (p t)).2 (hpb t ht)
    · have hpd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) p 0 :=
        ((hp 0 ⟨by linarith, hε⟩).contMDiffAt (Ioo_mem_nhds (by linarith) hε)).mdifferentiableAt
          (by simp)
      have hφd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ (p 0) :=
        φ.contMDiff.mdifferentiableAt (by simp)
      have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => φ (p t)) 0 =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (p 0)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) p 0) :=
        mfderiv_comp 0 hφd hpd
      rw [hcomp]
      rfl
  exact hle hv

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a diffeomorphism of the surface carries the vectors tangent to the
boundary, and no others, to vectors tangent to the boundary. -/
theorem mfderiv_mem_boundaryTangentSpace_iff (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) {x : F}
    {v : TangentSpace (𝓡∂ 2) x} :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (φ x) ↔
      v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x := by
  refine ⟨fun h => ?_, fun h => mfderiv_mem_boundaryTangentSpace φ rfl h⟩
  have h' := mfderiv_mem_boundaryTangentSpace φ.symm (φ.symm_apply_apply x) h
  have hφd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ x := φ.contMDiff.mdifferentiableAt (by simp)
  have hφsd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ.symm (φ x) :=
    φ.symm.contMDiff.mdifferentiableAt (by simp)
  have h3 : mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun y => φ.symm (φ y)) x =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ.symm (φ x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x) :=
    mfderiv_comp x hφsd hφd
  have h4 : (fun y => φ.symm (φ y)) = id := funext φ.symm_apply_apply
  rw [h4, mfderiv_id] at h3
  have key : mfderiv (𝓡∂ 2) (𝓡∂ 2) φ.symm (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v) = v :=
    (DFunLike.congr_fun h3 v).symm
  rw [key] at h'
  exact h'

/-! ### Smooth relative multicurves -/

/-- Without end points, the smooth relative multicurves are the smooth multicurves. -/
theorem isSmoothRelMulticurve_empty_iff {C : Set F} :
    IsSmoothRelMulticurve ∅ C ↔ IsSmoothMulticurve C := by
  constructor
  · rintro ⟨n, m, c, γ, hc, -, hcdis, -, -, rfl, hP⟩
    have hm : IsEmpty (Fin m) := ⟨fun j => by
      have : γ j 0 ∈ ({x | ∃ j, γ j 0 = x ∨ γ j 1 = x} : Set F) := ⟨j, Or.inl rfl⟩
      rw [← hP] at this
      exact this⟩
    refine ⟨n, c, hc, hcdis, ?_⟩
    rw [iUnion_of_empty fun j => γ j '' Icc 0 1, union_empty]
  · rintro ⟨n, c, hc, hcdis, rfl⟩
    exact ⟨n, 0, c, Fin.elim0, hc, fun j => j.elim0, hcdis, fun j => j.elim0,
      fun _ j => j.elim0, by simp, by ext; simp⟩

/-- The empty set is a smooth relative multicurve without end points. -/
theorem isSmoothRelMulticurve_empty : IsSmoothRelMulticurve (∅ : Set F) ∅ :=
  isSmoothRelMulticurve_empty_iff.2 isSmoothMulticurve_empty

/-- The end points of a smooth relative multicurve are its points on the boundary of the
surface. -/
theorem IsSmoothRelMulticurve.inter_boundary_eq {P C : Set F} (h : IsSmoothRelMulticurve P C) :
    C ∩ (𝓡∂ 2).boundary F = P := by
  obtain ⟨n, m, c, γ, hc, hγ, -, -, -, rfl, rfl⟩ := h
  ext x
  constructor
  · rintro ⟨hx | hx, hb⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact absurd hb
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1
          ((hc i).1.isInteriorPoint hi))
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      rcases ((hγ j).2.2.2.1 t ht).1 hb with rfl | rfl
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨Or.inr (mem_iUnion.2 ⟨j, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩),
        ((hγ j).2.2.2.1 0 ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl)⟩
    · exact ⟨Or.inr (mem_iUnion.2 ⟨j, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩),
        ((hγ j).2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).2 (Or.inr rfl)⟩

/-- The end points of a smooth relative multicurve lie on the boundary of the surface. -/
theorem IsSmoothRelMulticurve.subset_boundary {P C : Set F} (h : IsSmoothRelMulticurve P C) :
    P ⊆ (𝓡∂ 2).boundary F := by
  rw [← h.inter_boundary_eq]
  exact inter_subset_right

/-- The end points of a smooth relative multicurve are points of it. -/
theorem IsSmoothRelMulticurve.subset {P C : Set F} (h : IsSmoothRelMulticurve P C) : P ⊆ C := by
  rw [← h.inter_boundary_eq]
  exact inter_subset_left

/-- A smooth relative multicurve has finitely many end points, and their number is even: the
arcs are pairwise disjoint and each has two distinct ends. -/
theorem IsSmoothRelMulticurve.even_ncard {P C : Set F} (h : IsSmoothRelMulticurve P C) :
    P.Finite ∧ Even P.ncard := by
  obtain ⟨n, m, c, γ, -, hγ, -, hγdis, -, rfl, rfl⟩ := h
  have h01 : ∀ e : Bool, (if e then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro e
    cases e
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hP : {x | ∃ j, γ j 0 = x ∨ γ j 1 = x} =
      range fun q : Fin m × Bool => γ q.1 (if q.2 then 1 else 0) := by
    ext x
    constructor
    · rintro ⟨j, h | h⟩
      · exact ⟨(j, false), h⟩
      · exact ⟨(j, true), h⟩
    · rintro ⟨⟨j, e⟩, h⟩
      cases e
      · exact ⟨j, Or.inl h⟩
      · exact ⟨j, Or.inr h⟩
  have hinj : Function.Injective fun q : Fin m × Bool => γ q.1 (if q.2 then 1 else 0) := by
    rintro ⟨j, e⟩ ⟨j', e'⟩ hq
    have hjj : j = j' := by
      by_contra hne
      exact disjoint_left.1 (hγdis hne) ⟨_, h01 e, rfl⟩ ⟨_, h01 e', hq.symm⟩
    subst hjj
    have he := (hγ j).2.2.1 (h01 e) (h01 e') hq
    cases e <;> cases e' <;> simp at he <;> rfl
  rw [hP]
  refine ⟨finite_range _, ?_⟩
  rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool]
  exact even_two.mul_left _

/-- A subset whose points on the boundary are finite and odd in number is not a smooth relative
multicurve, whatever the end points. -/
theorem not_isSmoothRelMulticurve_of_not_even {P C : Set F}
    (hodd : ¬ Even (C ∩ (𝓡∂ 2).boundary F).ncard) : ¬ IsSmoothRelMulticurve P C := fun h =>
  hodd (h.inter_boundary_eq ▸ h.even_ncard.2)

/-- On a surface without boundary points a smooth relative multicurve has no end points. -/
theorem IsSmoothRelMulticurve.ends_eq_empty (hF : (𝓡∂ 2).boundary F = ∅) {P C : Set F}
    (h : IsSmoothRelMulticurve P C) : P = ∅ := by
  have := h.subset_boundary
  rwa [hF, subset_empty_iff] at this

/-- A smooth relative multicurve is compact. -/
theorem IsSmoothRelMulticurve.isCompact {P C : Set F} (h : IsSmoothRelMulticurve P C) :
    IsCompact C := by
  obtain ⟨n, m, c, γ, hc, hγ, -, -, -, rfl, -⟩ := h
  exact (isCompact_iUnion fun i => (hc i).1.isCompact).union
    (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (hγ j).1.continuousOn)

/-- The image of a smooth relative multicurve under a diffeomorphism of the surface is a smooth
relative multicurve, whose end points are the images of the end points. -/
theorem IsSmoothRelMulticurve.image {P C : Set F} (h : IsSmoothRelMulticurve P C)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) : IsSmoothRelMulticurve (φ '' P) (φ '' C) := by
  obtain ⟨n, m, c, γ, hc, hγ, hcdis, hγdis, hcγ, rfl, rfl⟩ := h
  have him : ∀ j, (fun t => φ (γ j t)) '' Icc (0 : ℝ) 1 = φ '' (γ j '' Icc 0 1) := fun j =>
    (image_image φ (γ j) (Icc 0 1)).symm
  refine ⟨n, m, fun i => φ '' c i, fun j t => φ (γ j t),
    fun i => ⟨(hc i).1.image φ, fun h' => (hc i).2 ((boundsSmoothDisk_image_iff φ _).1 h')⟩,
    fun j => ?_, fun i i' hii => (disjoint_image_iff φ.injective).2 (hcdis hii), ?_, ?_, ?_, ?_⟩
  · obtain ⟨hsm, hder, hinj, hbd, htr⟩ := hγ j
    have hφd : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ x := fun x =>
      φ.contMDiff.mdifferentiableAt (by simp)
    have hφsd : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ.symm x := fun x =>
      φ.symm.contMDiff.mdifferentiableAt (by simp)
    have hcomp : ∀ t ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => φ (γ j t)) (Icc 0 1) t =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (γ j t)).comp
            (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t) := fun t ht =>
      mfderiv_comp_mfderivWithin (x := t) (hφd _) (hsm.mdifferentiableOn (by simp) t ht)
        (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    refine ⟨φ.contMDiff.comp_contMDiffOn hsm, fun t ht h0 => hder t ht ?_,
      fun t ht t' ht' e => hinj ht ht' (φ.injective e), fun t ht => ?_, fun e he h' => ?_⟩
    · rw [hcomp t ht] at h0
      refine ContinuousLinearMap.ext fun w => ?_
      have hw := DFunLike.congr_fun h0 w
      exact Skein.injective_mfderiv_of_leftInverse (hφd _) (hφsd _) φ.symm_apply_apply
        (hw.trans (map_zero _).symm)
    · exact (isBoundaryPoint_homeomorph_iff φ.toHomeomorph (γ j t)).trans (hbd t ht)
    · have he' : e ∈ Icc (0 : ℝ) 1 := by
        rcases he with rfl | rfl
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩
      rw [hcomp e he'] at h'
      exact htr e he ((mfderiv_mem_boundaryTangentSpace_iff φ).1 h')
  · intro j j' hjj
    show Disjoint ((fun t => φ (γ j t)) '' Icc (0 : ℝ) 1) ((fun t => φ (γ j' t)) '' Icc (0 : ℝ) 1)
    rw [him, him]
    exact (disjoint_image_iff φ.injective).2 (hγdis hjj)
  · intro i j
    rw [him]
    exact (disjoint_image_iff φ.injective).2 (hcγ i j)
  · simp only [image_union, image_iUnion, him]
  · ext x
    constructor
    · rintro ⟨_, ⟨j, rfl | rfl⟩, rfl⟩
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl⟩
    · rintro ⟨j, rfl | rfl⟩
      · exact ⟨_, ⟨j, Or.inl rfl⟩, rfl⟩
      · exact ⟨_, ⟨j, Or.inr rfl⟩, rfl⟩

/-! ### Unions -/

omit [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] in
/-- The union of a family of sets indexed by `Fin (n + m)` that is made of two families is the
union of the unions of the two families. -/
theorem iUnion_append_eq_union {n m : ℕ} (c : Fin n → Set F) (d : Fin m → Set F) :
    (⋃ i, Fin.append c d i) = (⋃ i, c i) ∪ ⋃ i, d i := by
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left] at hi; exact Or.inl ⟨i, hi⟩
    | right j => rw [Fin.append_right] at hi; exact Or.inr ⟨j, hi⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd m i, by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd n j, by rwa [Fin.append_right]⟩

omit [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] in
/-- Two families of pairwise disjoint sets, each set of the first being disjoint from each set
of the second, make one family of pairwise disjoint sets. -/
theorem pairwise_disjoint_append_sets {n m : ℕ} {c : Fin n → Set F} {d : Fin m → Set F}
    (hc : Pairwise (Function.onFun Disjoint c)) (hd : Pairwise (Function.onFun Disjoint d))
    (hcd : ∀ i j, Disjoint (c i) (d j)) :
    Pairwise (Function.onFun Disjoint (Fin.append c d)) := by
  intro i j hij
  show Disjoint (Fin.append c d i) (Fin.append c d j)
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left]
      exact hc fun h' => hij (by rw [h'])
    | right j =>
      rw [Fin.append_left, Fin.append_right]
      exact hcd i j
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_right, Fin.append_left]
      exact (hcd j i).symm
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      exact hd fun h' => hij (by rw [h'])

/-- The union of two disjoint smooth relative multicurves is a smooth relative multicurve; its
end points are the end points of the two. -/
theorem IsSmoothRelMulticurve.union {P Q C D : Set F} (hC : IsSmoothRelMulticurve P C)
    (hD : IsSmoothRelMulticurve Q D) (h : Disjoint C D) :
    IsSmoothRelMulticurve (P ∪ Q) (C ∪ D) := by
  obtain ⟨n, m, c, γ, hc, hγ, hcdis, hγdis, hcγ, rfl, rfl⟩ := hC
  obtain ⟨n', m', c', γ', hc', hγ', hcdis', hγdis', hcγ', rfl, rfl⟩ := hD
  have hcC : ∀ i, c i ⊆ (⋃ i, c i) ∪ ⋃ j, γ j '' Icc 0 1 := fun i =>
    (subset_iUnion c i).trans subset_union_left
  have hγC : ∀ j, γ j '' Icc 0 1 ⊆ (⋃ i, c i) ∪ ⋃ j, γ j '' Icc 0 1 := fun j =>
    (subset_iUnion (fun j => γ j '' Icc 0 1) j).trans subset_union_right
  have hcD : ∀ i, c' i ⊆ (⋃ i, c' i) ∪ ⋃ j, γ' j '' Icc 0 1 := fun i =>
    (subset_iUnion c' i).trans subset_union_left
  have hγD : ∀ j, γ' j '' Icc 0 1 ⊆ (⋃ i, c' i) ∪ ⋃ j, γ' j '' Icc 0 1 := fun j =>
    (subset_iUnion (fun j => γ' j '' Icc 0 1) j).trans subset_union_right
  have himg : (fun j => Fin.append γ γ' j '' Icc (0 : ℝ) 1) =
      Fin.append (fun j => γ j '' Icc (0 : ℝ) 1) (fun j => γ' j '' Icc (0 : ℝ) 1) := by
    funext j
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left, Fin.append_left]
    | right j => rw [Fin.append_right, Fin.append_right]
  refine ⟨n + n', m + m', Fin.append c c', Fin.append γ γ', fun i => ?_, fun j => ?_,
    pairwise_disjoint_append_sets hcdis hcdis' fun i j => h.mono (hcC i) (hcD j), ?_,
    fun i j => ?_, ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hc i
    | right i => rw [Fin.append_right]; exact hc' i
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hγ j
    | right j => rw [Fin.append_right]; exact hγ' j
  · show Pairwise (Function.onFun Disjoint fun j => Fin.append γ γ' j '' Icc (0 : ℝ) 1)
    rw [himg]
    exact pairwise_disjoint_append_sets hγdis hγdis' fun i j => h.mono (hγC i) (hγD j)
  · have e : Fin.append γ γ' j '' Icc (0 : ℝ) 1 =
        Fin.append (fun j => γ j '' Icc (0 : ℝ) 1) (fun j => γ' j '' Icc (0 : ℝ) 1) j :=
      congrFun himg j
    rw [e]
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, Fin.append_left]; exact hcγ i j
      | right j => rw [Fin.append_left, Fin.append_right]; exact h.mono (hcC i) (hγD j)
    | right i =>
      induction j using Fin.addCases with
      | left j => rw [Fin.append_right, Fin.append_left]; exact (h.mono (hγC j) (hcD i)).symm
      | right j => rw [Fin.append_right, Fin.append_right]; exact hcγ' i j
  · rw [himg, iUnion_append_eq_union, iUnion_append_eq_union]
    ac_rfl
  · ext x
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd m' j, by rwa [Fin.append_left]⟩
      · exact ⟨Fin.natAdd m j, by rwa [Fin.append_right]⟩
    · rintro ⟨j, hj⟩
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left] at hj; exact Or.inl ⟨j, hj⟩
      | right j => rw [Fin.append_right] at hj; exact Or.inr ⟨j, hj⟩

/-- A diffeomorphism of the surface that fixes every boundary point carries a smooth relative
multicurve to a smooth relative multicurve with the same end points. -/
theorem IsSmoothRelMulticurve.image_of_fix {P C : Set F} (h : IsSmoothRelMulticurve P C)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (hφ : ∀ p ∈ (𝓡∂ 2).boundary F, φ p = p) :
    IsSmoothRelMulticurve P (φ '' C) := by
  have h' := h.image φ
  have hP : φ '' P = P := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rwa [hφ p (h.subset_boundary hp)]
    · intro hx
      exact ⟨x, hx, hφ x (h.subset_boundary hx)⟩
  rwa [hP] at h'

/-- Smooth isotopy relative to the boundary preserves the smooth relative multicurves and their
end points. -/
theorem SmoothIsotopicRelBoundary.isSmoothRelMulticurve {P C D : Set F}
    (h : SmoothIsotopicRelBoundary C D) (hC : IsSmoothRelMulticurve P C) :
    IsSmoothRelMulticurve P D := by
  obtain ⟨φ, hφ, rfl⟩ := h.exists_diffeomorph
  exact hC.image_of_fix φ hφ

/-! ### Isotopy classes -/

/-- Two smooth relative multicurves with the same end points have the same class exactly if
they are smoothly isotopic relative to the boundary. -/
theorem SmoothRelMulticurveClass.mk_eq_mk_iff {P C C' : Set F} (hC : IsSmoothRelMulticurve P C)
    (hC' : IsSmoothRelMulticurve P C') :
    SmoothRelMulticurveClass.mk C hC = SmoothRelMulticurveClass.mk C' hC' ↔
      SmoothIsotopicRelBoundary C C' := by
  have heq : Equivalence fun C D : {C : Set F // IsSmoothRelMulticurve P C} =>
      SmoothIsotopicRelBoundary (C : Set F) D :=
    ⟨fun C => SmoothIsotopicRelBoundary.refl _, fun h => h.symm, fun h h' => h.trans h'⟩
  constructor
  · intro h
    exact heq.eqvGen_iff.1 (Quot.eqvGen_exact h)
  · intro h
    exact Quot.sound h

/-- Every class is the class of a smooth relative multicurve. -/
theorem SmoothRelMulticurveClass.exists_mk_eq {P : Set F} (c : SmoothRelMulticurveClass P) :
    ∃ (C : Set F) (h : IsSmoothRelMulticurve P C), SmoothRelMulticurveClass.mk C h = c := by
  obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
  exact ⟨C, hC, rfl⟩

/-- A subset is a member of the class of a smooth relative multicurve `D` exactly if it is
smoothly isotopic to `D` relative to the boundary. -/
theorem SmoothRelMulticurveClass.mem_mk_iff {P C D : Set F} (hD : IsSmoothRelMulticurve P D) :
    C ∈ SmoothRelMulticurveClass.mk D hD ↔ SmoothIsotopicRelBoundary C D := by
  constructor
  · rintro ⟨h, e⟩
    exact (SmoothRelMulticurveClass.mk_eq_mk_iff h hD).1 e
  · intro e
    have h := e.symm.isSmoothRelMulticurve hD
    exact ⟨h, (SmoothRelMulticurveClass.mk_eq_mk_iff h hD).2 e⟩

/-- Every class has a member. -/
theorem SmoothRelMulticurveClass.exists_mem {P : Set F} (c : SmoothRelMulticurveClass P) :
    ∃ C : Set F, C ∈ c := by
  obtain ⟨C, h, rfl⟩ := c.exists_mk_eq
  exact ⟨C, h, rfl⟩

/-- A subset is a member of at most one class. -/
theorem SmoothRelMulticurveClass.eq_of_mem {P : Set F} {c c' : SmoothRelMulticurveClass P}
    {C : Set F} (h : C ∈ c) (h' : C ∈ c') : c = c' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- The members of a class are smooth relative multicurves with the given end points. -/
theorem SmoothRelMulticurveClass.isSmoothRelMulticurve_of_mem {P : Set F}
    {c : SmoothRelMulticurveClass P} {C : Set F} (h : C ∈ c) : IsSmoothRelMulticurve P C :=
  h.1

/-- There is no class of smooth relative multicurves with an odd number of end points. -/
theorem SmoothRelMulticurveClass.isEmpty_of_not_even {P : Set F} (hP : ¬ Even P.ncard) :
    IsEmpty (SmoothRelMulticurveClass P) :=
  ⟨fun c => by
    obtain ⟨C, h, -⟩ := c.exists_mk_eq
    exact hP h.even_ncard.2⟩

/-- Without end points, a class of smooth relative multicurves determines an isotopy class of
smooth multicurves: all its members are smooth multicurves of that class. -/
theorem SmoothRelMulticurveClass.exists_smoothMulticurveClass
    (c : SmoothRelMulticurveClass (∅ : Set F)) :
    ∃ c' : SmoothMulticurveClass F, ∀ C ∈ c, C ∈ c' := by
  obtain ⟨C₀, h₀, rfl⟩ := c.exists_mk_eq
  have hm := isSmoothRelMulticurve_empty_iff.1 h₀
  refine ⟨SmoothMulticurveClass.mk C₀ hm, fun C hC => ?_⟩
  have hiso := (SmoothRelMulticurveClass.mem_mk_iff h₀).1 hC
  exact (SmoothMulticurveClass.mem_mk_iff hm).2
    ⟨isSmoothRelMulticurve_empty_iff.1 hC.1, hiso.smoothIsotopic⟩

/-- The class of the empty smooth relative multicurve contains the empty set alone. -/
theorem SmoothRelMulticurveClass.mem_mk_empty_iff {C : Set F}
    (h : IsSmoothRelMulticurve (∅ : Set F) ∅) :
    C ∈ SmoothRelMulticurveClass.mk ∅ h ↔ C = ∅ := by
  rw [SmoothRelMulticurveClass.mem_mk_iff]
  exact ⟨fun e => smoothIsotopicRelBoundary_empty_left_iff.1 e.symm,
    fun e => e ▸ SmoothIsotopicRelBoundary.refl _⟩

/-- The members of a class are the subsets that are smoothly isotopic to a given member relative
to the boundary. -/
theorem SmoothRelMulticurveClass.mem_iff_of_mem {P : Set F} {c : SmoothRelMulticurveClass P}
    {C D : Set F} (h : C ∈ c) : D ∈ c ↔ SmoothIsotopicRelBoundary C D := by
  obtain ⟨hC, rfl⟩ := h
  rw [SmoothRelMulticurveClass.mem_mk_iff]
  exact ⟨fun e => e.symm, fun e => e.symm⟩

end Surface
