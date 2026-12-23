/-
Smooth multicurves: isotopy is an equivalence relation, diffeomorphisms of the surface preserve
the notions, compactness and components.
-/
import Canon.Surface.SmoothMulticurve
import Canon.Lemmas.SurfaceDiagram.SmoothDisc
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Lemmas.SurfaceDiagram.Components
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# Smooth multicurves: first properties

First properties of the notions of `Canon.Surface.SmoothMulticurve`.

## Main results

* `Surface.smoothIsotopic_equivalence`: smooth isotopy of subsets is an equivalence relation.
* `Surface.SmoothIsotopic.exists_diffeomorph`: smoothly isotopic subsets differ by a
  diffeomorphism of the surface.
* `Surface.isSmoothSimpleClosedCurve_image_iff`, `Surface.isSmoothMulticurve_image_iff`:
  diffeomorphisms of the surface preserve smooth simple closed curves and smooth multicurves.
* `Surface.IsSmoothSimpleClosedCurve.isCompact`, `Surface.IsSmoothSimpleClosedCurve.isConnected`:
  a smooth simple closed curve is compact and connected.
* `Surface.IsSmoothMulticurve.connectedComponentIn`: the connected components of a smooth
  multicurve are smooth simple closed curves that do not bound a smooth disc.
* `Surface.SmoothMulticurveClass.mk_eq_mk_iff`: two smooth multicurves have the same class
  exactly if they are smoothly isotopic.
* `Surface.isotopic_iff_smoothIsotopic`: link diagrams without crossings are isotopic exactly if
  their underlying subsets are smoothly isotopic.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

open Skein Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Smooth isotopy is an equivalence relation -/

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The inverse of a time-preserving diffeomorphism of `ℝ × F` preserves the time. -/
theorem fst_symm_apply_of_fst
    (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (h1 : ∀ x, (Φ x).1 = x.1) (x : ℝ × F) : (Φ.symm x).1 = x.1 := by
  have h := h1 (Φ.symm x)
  rw [Φ.apply_symm_apply] at h
  exact h.symm

/-- Every subset is smoothly isotopic to itself. -/
theorem SmoothIsotopic.refl (C : Set F) : SmoothIsotopic C C :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, by
    show (fun p : F => p) '' C = C
    exact Set.image_id' C⟩

/-- Smooth isotopy of subsets is symmetric: the inverse isotopy. -/
theorem SmoothIsotopic.symm {C D : Set F} (h : SmoothIsotopic C D) : SmoothIsotopic D C := by
  obtain ⟨Φ, h1, h0, him⟩ := h
  have h1' := fst_symm_apply_of_fst Φ h1
  refine ⟨Φ.symm, h1', fun p => ?_, ?_⟩
  · rw [← h0 p, Φ.symm_apply_apply, h0]
  · rw [← him, Set.image_image]
    have hΦ : ∀ p, Φ (1, p) = (1, (Φ (1, p)).2) := fun p => Prod.ext (h1 _) rfl
    have hid : ∀ p : F, (Φ.symm (1, (Φ (1, p)).2)).2 = p := fun p => by
      rw [← hΦ p, Φ.symm_apply_apply]
    simp only [hid]
    exact Set.image_id' C

/-- Smooth isotopy of subsets is transitive: the composite isotopy. -/
theorem SmoothIsotopic.trans {C D D' : Set F} (h : SmoothIsotopic C D)
    (h' : SmoothIsotopic D D') : SmoothIsotopic C D' := by
  obtain ⟨Φ, h1, h0, him⟩ := h
  obtain ⟨Ψ, k1, k0, kim⟩ := h'
  refine ⟨Φ.trans Ψ, fun x => ?_, fun p => ?_, ?_⟩
  · simp [k1, h1]
  · simp [k0, h0]
  · have hΦ : ∀ p, Φ (1, p) = (1, (Φ (1, p)).2) := fun p => Prod.ext (h1 _) rfl
    have hfun : (fun p => ((Φ.trans Ψ) (1, p)).2) =
        (fun p => (Ψ (1, p)).2) ∘ fun p => (Φ (1, p)).2 := by
      ext p
      simp only [Function.comp_apply]
      rw [← hΦ]
      rfl
    rw [hfun, Set.image_comp, him, kim]

/-- Smooth isotopy of subsets is an equivalence relation. -/
theorem smoothIsotopic_equivalence : Equivalence (SmoothIsotopic (F := F)) :=
  ⟨SmoothIsotopic.refl, SmoothIsotopic.symm, SmoothIsotopic.trans⟩

/-- Smoothly isotopic subsets differ by a diffeomorphism of the surface, the time-one map of the
isotopy. -/
theorem SmoothIsotopic.exists_diffeomorph {C D : Set F} (h : SmoothIsotopic C D) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, φ '' C = D := by
  obtain ⟨Φ, h1, -, him⟩ := h
  exact ⟨timeDiffeo Φ h1 1, him⟩

/-! ### Curves that bound a smooth disc -/

/-- Smooth isotopy preserves the curves that bound a smooth disc. -/
theorem SmoothIsotopic.boundsSmoothDisk {C D : Set F} (h : SmoothIsotopic C D)
    (hC : BoundsSmoothDisk C) : BoundsSmoothDisk D := by
  obtain ⟨φ, rfl⟩ := h.exists_diffeomorph
  exact hC.image φ

/-! ### Smooth simple closed curves -/

/-- The image of a smooth simple closed curve under a diffeomorphism of the surface is a smooth
simple closed curve. -/
theorem IsSmoothSimpleClosedCurve.image {C : Set F} (h : IsSmoothSimpleClosedCurve C)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) : IsSmoothSimpleClosedCurve (φ '' C) := by
  obtain ⟨γ, hγ, hper, hder, hinj, hint, rfl⟩ := h
  refine ⟨fun t => φ (γ t), φ.contMDiff.comp hγ, fun t => congrArg φ (hper t), fun t => ?_,
    fun t t' htt => hinj t t' (φ.injective htt), fun t => ?_, ?_⟩
  · have hφd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ (γ t) :=
      φ.contMDiff.mdifferentiableAt (by simp)
    have hφsd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ.symm (φ (γ t)) :=
      φ.symm.contMDiff.mdifferentiableAt (by simp)
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t := hγ.mdifferentiableAt (by simp)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => φ (γ t)) t =
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) :=
      mfderiv_comp t hφd hγd
    rw [hcomp]
    exact (Skein.injective_mfderiv_of_leftInverse hφd hφsd φ.symm_apply_apply).comp (hder t)
  · show (𝓡∂ 2).IsInteriorPoint (φ.toHomeomorph (γ t))
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_homeomorph_iff,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hint t
  · exact Set.range_comp φ γ

/-- A diffeomorphism of the surface preserves the smooth simple closed curves. -/
theorem isSmoothSimpleClosedCurve_image_iff (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (C : Set F) :
    IsSmoothSimpleClosedCurve (φ '' C) ↔ IsSmoothSimpleClosedCurve C := by
  refine ⟨fun h => ?_, fun h => h.image φ⟩
  have h' := h.image φ.symm
  rwa [Set.image_image, show (fun x => φ.symm (φ x)) = id from funext φ.symm_apply_apply,
    Set.image_id] at h'

/-- A smooth simple closed curve is the image of the unit interval under a continuous map, so it
is compact. -/
theorem IsSmoothSimpleClosedCurve.isCompact {C : Set F} (hC : IsSmoothSimpleClosedCurve C) :
    IsCompact C := by
  obtain ⟨γ, hγ, hper, -, -, -, rfl⟩ := hC
  have hper' : ∀ (t : ℝ) (k : ℤ), γ (t + k) = γ t := by
    intro t k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      push_cast
      rw [← add_assoc, hper]
    | pred k ih =>
      rw [← ih, ← hper (t + ((-(k : ℤ) - 1 : ℤ) : ℝ))]
      push_cast
      congr 1
      ring
  have h : Set.range γ = γ '' Set.Icc (0 : ℝ) 1 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      have := hper' (Int.fract t) ⌊t⌋
      rw [Int.fract_add_floor] at this
      exact this.symm
    · exact Set.image_subset_range _ _
  rw [h]
  exact isCompact_Icc.image hγ.continuous

/-- A smooth simple closed curve is the image of the line under a continuous map, so it is
connected. -/
theorem IsSmoothSimpleClosedCurve.isConnected {C : Set F} (hC : IsSmoothSimpleClosedCurve C) :
    IsConnected C := by
  obtain ⟨γ, hγ, -, -, -, -, rfl⟩ := hC
  exact isConnected_range hγ.continuous

/-- A smooth simple closed curve is preconnected. -/
theorem IsSmoothSimpleClosedCurve.isPreconnected {C : Set F} (hC : IsSmoothSimpleClosedCurve C) :
    IsPreconnected C :=
  hC.isConnected.isPreconnected

/-- A smooth simple closed curve lies in the interior of the surface. -/
theorem IsSmoothSimpleClosedCurve.isInteriorPoint {C : Set F} (hC : IsSmoothSimpleClosedCurve C)
    {p : F} (hp : p ∈ C) : (𝓡∂ 2).IsInteriorPoint p := by
  obtain ⟨γ, -, -, -, -, hint, rfl⟩ := hC
  obtain ⟨t, rfl⟩ := hp
  exact hint t

/-- A smooth simple closed curve is not empty. -/
theorem IsSmoothSimpleClosedCurve.nonempty {C : Set F} (hC : IsSmoothSimpleClosedCurve C) :
    C.Nonempty :=
  hC.isConnected.nonempty

/-- The empty set is not a smooth simple closed curve. -/
theorem not_isSmoothSimpleClosedCurve_empty : ¬ IsSmoothSimpleClosedCurve (∅ : Set F) :=
  fun h => Set.not_nonempty_empty h.nonempty

/-- A point is not a smooth simple closed curve: a constant curve has velocity zero. -/
theorem not_isSmoothSimpleClosedCurve_singleton (x : F) :
    ¬ IsSmoothSimpleClosedCurve ({x} : Set F) := by
  rintro ⟨γ, -, -, hder, -, -, hrange⟩
  have hγ : γ = fun _ => x := by
    funext t
    have ht : γ t ∈ Set.range γ := Set.mem_range_self t
    rw [hrange] at ht
    exact ht
  subst hγ
  have h0 := hder 0
  rw [mfderiv_const] at h0
  have h1 : (0 : ℝ) = 1 := h0 (a₁ := (0 : ℝ)) (a₂ := (1 : ℝ)) rfl
  exact zero_ne_one h1

/-- A curve that bounds a smooth disc is connected: it is the image of the unit circle. -/
theorem BoundsSmoothDisk.isConnected {C : Set F} (h : BoundsSmoothDisk C) : IsConnected C := by
  obtain ⟨e, -, -, hball, rfl⟩ := h
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  refine (isConnected_sphere hrank 0 zero_le_one).image _ (e.continuousOn_symm.mono ?_)
  exact Metric.sphere_subset_closedBall.trans hball

/-- The empty set does not bound a smooth disc. -/
theorem not_boundsSmoothDisk_empty : ¬ BoundsSmoothDisk (∅ : Set F) :=
  fun h => Set.not_nonempty_empty h.isConnected.nonempty

/-! ### Smooth multicurves -/

/-- The empty set is a smooth multicurve. -/
theorem isSmoothMulticurve_empty : IsSmoothMulticurve (∅ : Set F) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- A smooth simple closed curve that does not bound a smooth disc is a smooth multicurve. -/
theorem IsSmoothSimpleClosedCurve.isSmoothMulticurve {C : Set F}
    (h : IsSmoothSimpleClosedCurve C) (h' : ¬ BoundsSmoothDisk C) : IsSmoothMulticurve C :=
  ⟨1, fun _ => C, fun _ => ⟨h, h'⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
    (Set.iUnion_const C).symm⟩

/-- The image of a smooth multicurve under a diffeomorphism of the surface is a smooth
multicurve. -/
theorem IsSmoothMulticurve.image {C : Set F} (h : IsSmoothMulticurve C)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) : IsSmoothMulticurve (φ '' C) := by
  obtain ⟨n, c, hc, hdis, rfl⟩ := h
  refine ⟨n, fun i => φ '' c i, fun i => ⟨(hc i).1.image φ, fun h' => (hc i).2 ?_⟩, ?_, ?_⟩
  · exact (boundsSmoothDisk_image_iff φ _).1 h'
  · intro i j hij
    exact (Set.disjoint_image_iff φ.injective).2 (hdis hij)
  · exact Set.image_iUnion

/-- A diffeomorphism of the surface preserves the smooth multicurves. -/
theorem isSmoothMulticurve_image_iff (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (C : Set F) :
    IsSmoothMulticurve (φ '' C) ↔ IsSmoothMulticurve C := by
  refine ⟨fun h => ?_, fun h => h.image φ⟩
  have h' := h.image φ.symm
  rwa [Set.image_image, show (fun x => φ.symm (φ x)) = id from funext φ.symm_apply_apply,
    Set.image_id] at h'

/-- Smooth isotopy preserves the smooth multicurves. -/
theorem SmoothIsotopic.isSmoothMulticurve {C D : Set F} (h : SmoothIsotopic C D)
    (hC : IsSmoothMulticurve C) : IsSmoothMulticurve D := by
  obtain ⟨φ, rfl⟩ := h.exists_diffeomorph
  exact hC.image φ

omit [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [TopologicalSpace F] in
/-- In the union of a finite family of pairwise disjoint closed connected sets, the connected
component of a point of one of the sets is that set. -/
theorem connectedComponentIn_iUnion_of_mem {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {c : ι → Set X} (hcon : ∀ i, IsPreconnected (c i)) (hcl : ∀ i, IsClosed (c i))
    (hdis : Pairwise (Function.onFun Disjoint c)) {i : ι} {p : X} (hp : p ∈ c i) :
    connectedComponentIn (⋃ j, c j) p = c i := by
  have hU : (⋃ j, c j) = c i ∪ ⋃ j ∈ ({i}ᶜ : Set ι), c j := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr ⟨j, hji, hj⟩
    · rintro (h | ⟨j, -, hj⟩)
      exacts [⟨i, h⟩, ⟨j, hj⟩]
  rw [hU]
  refine connectedComponentIn_union_left (hcon i) (hcl i) ?_ ?_ hp
  · exact (Set.toFinite _).isClosed_biUnion fun j _ => hcl j
  · refine Set.disjoint_left.2 fun x hxi hx => ?_
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
    exact Set.disjoint_left.1 (hdis (Ne.symm hj)) hxi hxj

/-- The connected components of a finite disjoint union of smooth simple closed curves are the
curves. -/
theorem connectedComponentIn_iUnion_eq {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hdis : Pairwise (Function.onFun Disjoint c))
    {i : Fin n} {p : F} (hp : p ∈ c i) : connectedComponentIn (⋃ j, c j) p = c i :=
  connectedComponentIn_iUnion_of_mem (fun j => (hc j).isConnected.isPreconnected)
    (fun j => (hc j).isCompact.isClosed) hdis hp

/-- Each connected component of a smooth multicurve is a smooth simple closed curve that does not
bound a smooth disc. -/
theorem IsSmoothMulticurve.connectedComponentIn {C : Set F} (h : IsSmoothMulticurve C) {p : F}
    (hp : p ∈ C) : IsSmoothSimpleClosedCurve (connectedComponentIn C p) ∧
      ¬ BoundsSmoothDisk (connectedComponentIn C p) := by
  obtain ⟨n, c, hc, hdis, rfl⟩ := h
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.1 hp
  rw [connectedComponentIn_iUnion_eq (fun j => (hc j).1) hdis hpi]
  exact hc i

/-- A connected smooth multicurve is a single smooth simple closed curve that does not bound a
smooth disc. -/
theorem IsSmoothMulticurve.of_isConnected {C : Set F} (h : IsSmoothMulticurve C)
    (hconn : IsConnected C) : IsSmoothSimpleClosedCurve C ∧ ¬ BoundsSmoothDisk C := by
  obtain ⟨p, hp⟩ := hconn.nonempty
  have h1 := h.connectedComponentIn hp
  rwa [hconn.isPreconnected.connectedComponentIn hp] at h1

/-- A curve that bounds a smooth disc is not a smooth multicurve. -/
theorem BoundsSmoothDisk.not_isSmoothMulticurve {C : Set F} (h : BoundsSmoothDisk C) :
    ¬ IsSmoothMulticurve C :=
  fun h' => (h'.of_isConnected h.isConnected).2 h

/-- A smooth multicurve is compact. -/
theorem IsSmoothMulticurve.isCompact {C : Set F} (h : IsSmoothMulticurve C) : IsCompact C := by
  obtain ⟨n, c, hc, -, rfl⟩ := h
  exact isCompact_iUnion fun i => (hc i).1.isCompact

/-- The union of two disjoint smooth multicurves is a smooth multicurve. -/
theorem IsSmoothMulticurve.union {C D : Set F} (hC : IsSmoothMulticurve C)
    (hD : IsSmoothMulticurve D) (h : Disjoint C D) : IsSmoothMulticurve (C ∪ D) := by
  obtain ⟨n, c, hc, hcdis, rfl⟩ := hC
  obtain ⟨m, d, hd, hddis, rfl⟩ := hD
  refine ⟨n + m, Fin.append c d, fun i => ?_, fun i j hij => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hc i
    | right j => rw [Fin.append_right]; exact hd j
  · show Disjoint (Fin.append c d i) (Fin.append c d j)
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left]
        exact hcdis fun h' => hij (by rw [h'])
      | right j =>
        rw [Fin.append_left, Fin.append_right]
        exact h.mono (Set.subset_iUnion c i) (Set.subset_iUnion d j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_right, Fin.append_left]
        exact (h.mono (Set.subset_iUnion c j) (Set.subset_iUnion d i)).symm
      | right j =>
        rw [Fin.append_right, Fin.append_right]
        exact hddis fun h' => hij (by rw [h'])
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd m i, by rwa [Fin.append_left]⟩
      · exact ⟨Fin.natAdd n j, by rwa [Fin.append_right]⟩
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left] at hi; exact Or.inl ⟨i, hi⟩
      | right j => rw [Fin.append_right] at hi; exact Or.inr ⟨j, hi⟩

/-- Only the empty set is smoothly isotopic to the empty set. -/
theorem smoothIsotopic_empty_left_iff {D : Set F} : SmoothIsotopic ∅ D ↔ D = ∅ := by
  constructor
  · rintro ⟨Φ, -, -, him⟩
    rw [← him, Set.image_empty]
  · rintro rfl
    exact SmoothIsotopic.refl _

/-- The empty set is smoothly isotopic to the empty set only. -/
theorem smoothIsotopic_empty_right_iff {C : Set F} : SmoothIsotopic C ∅ ↔ C = ∅ :=
  ⟨fun h => smoothIsotopic_empty_left_iff.1 h.symm, fun h => h ▸ SmoothIsotopic.refl _⟩

/-! ### Isotopy classes -/

/-- Two smooth multicurves have the same class exactly if they are smoothly isotopic. -/
theorem SmoothMulticurveClass.mk_eq_mk_iff {C C' : Set F} (hC : IsSmoothMulticurve C)
    (hC' : IsSmoothMulticurve C') :
    SmoothMulticurveClass.mk C hC = SmoothMulticurveClass.mk C' hC' ↔ SmoothIsotopic C C' := by
  have heq : Equivalence fun C D : {C : Set F // IsSmoothMulticurve C} =>
      SmoothIsotopic (C : Set F) D :=
    ⟨fun C => SmoothIsotopic.refl _, fun h => h.symm, fun h h' => h.trans h'⟩
  constructor
  · intro h
    exact heq.eqvGen_iff.1 (Quot.eqvGen_exact h)
  · intro h
    exact Quot.sound h

/-- Every class is the class of a smooth multicurve. -/
theorem SmoothMulticurveClass.exists_mk_eq (c : SmoothMulticurveClass F) :
    ∃ (C : Set F) (h : IsSmoothMulticurve C), SmoothMulticurveClass.mk C h = c := by
  obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
  exact ⟨C, hC, rfl⟩

/-- A subset is a member of the class of a smooth multicurve `D` exactly if it is a smooth
multicurve that is smoothly isotopic to `D`. -/
theorem SmoothMulticurveClass.mem_mk_iff {C D : Set F} (hD : IsSmoothMulticurve D) :
    C ∈ SmoothMulticurveClass.mk D hD ↔ IsSmoothMulticurve C ∧ SmoothIsotopic C D :=
  ⟨fun ⟨h, e⟩ => ⟨h, (SmoothMulticurveClass.mk_eq_mk_iff h hD).1 e⟩,
    fun ⟨h, e⟩ => ⟨h, (SmoothMulticurveClass.mk_eq_mk_iff h hD).2 e⟩⟩

/-- Every class has a member. -/
theorem SmoothMulticurveClass.exists_mem (c : SmoothMulticurveClass F) : ∃ C : Set F, C ∈ c := by
  obtain ⟨C, h, rfl⟩ := c.exists_mk_eq
  exact ⟨C, h, rfl⟩

/-- A subset is a member of at most one class. -/
theorem SmoothMulticurveClass.eq_of_mem {c c' : SmoothMulticurveClass F} {C : Set F} (h : C ∈ c)
    (h' : C ∈ c') : c = c' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- The members of a class are smooth multicurves. -/
theorem SmoothMulticurveClass.isSmoothMulticurve_of_mem {c : SmoothMulticurveClass F} {C : Set F}
    (h : C ∈ c) : IsSmoothMulticurve C :=
  h.1

/-- Two members of a class are smoothly isotopic. -/
theorem SmoothMulticurveClass.smoothIsotopic_of_mem {c : SmoothMulticurveClass F} {C D : Set F}
    (h : C ∈ c) (h' : D ∈ c) : SmoothIsotopic C D := by
  obtain ⟨hC, rfl⟩ := h
  obtain ⟨hD, e⟩ := h'
  exact (SmoothMulticurveClass.mk_eq_mk_iff hC hD).1 e.symm

/-- The class of the empty smooth multicurve contains the empty set alone. -/
theorem SmoothMulticurveClass.mk_empty_eq_mk_iff {C : Set F}
    (h : IsSmoothMulticurve (∅ : Set F)) (hC : IsSmoothMulticurve C) :
    SmoothMulticurveClass.mk ∅ h = SmoothMulticurveClass.mk C hC ↔ C = ∅ := by
  rw [SmoothMulticurveClass.mk_eq_mk_iff, smoothIsotopic_empty_left_iff]

/-! ### Link diagrams without crossings -/

/-- Link diagrams without crossings are isotopic exactly if their underlying subsets are
smoothly isotopic. -/
theorem isotopic_iff_smoothIsotopic {D D' : SurfaceDiagram (∅ : Set F)} (h : D.crossings = ∅)
    (h' : D'.crossings = ∅) : D.IsotopicB D' ↔ SmoothIsotopic D.carrier D'.carrier := by
  constructor
  · rintro ⟨Φ, h1, h0, -, him, -⟩
    exact ⟨Φ, h1, h0, him⟩
  · rintro ⟨Φ, h1, h0, him⟩
    refine ⟨Φ, h1, h0, fun t b hb => absurd hb (Set.notMem_empty b), him, fun p N hN => ?_⟩
    have hD : D.mark p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
      D.mark_eq_false_of_notMem (by rw [h]; exact Set.notMem_empty p)
    have hD' : D'.mark (Φ (1, p)).2 =
        ((fun _ => False : F → Prop) : Filter.Germ (𝓝 (Φ (1, p)).2) Prop) :=
      D'.mark_eq_false_of_notMem (by rw [h']; exact Set.notMem_empty _)
    rw [hD'] at hN
    rw [hD]
    rw [germ_eq_iff] at hN ⊢
    have hc : Filter.Tendsto (fun q : F => (Φ (1, q)).2) (𝓝 p) (𝓝 (Φ (1, p)).2) :=
      (timeMap Φ.toHomeomorph h1 1).continuous.continuousAt
    exact hc.eventually hN

end Surface
