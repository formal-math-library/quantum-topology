/-
The ends of a decomposed cylinder, labelled by the triangles of a triangulation.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Labelled
import Canon.Lemmas.EulerStructure.Vect.Carrier
import Canon.Lemmas.TuraevViro.CylinderCells.Carried

/-!
# Cylinders with labelled ends

The darts on the ends of a decomposed cylinder are labelled by the triangles of a triangulation in
which their 2-cells lie.  When another cylinder consists of the simplices of the triangulation, the
two have the same triangle at every side, and their paths differ in their speed alone.

## Main definitions

* `TuraevViro.DecomposedCylinder.IsEndLabelling`

## Main results

* `TuraevViro.IsCylinderTriangulation.source_eq`, `TuraevViro.IsCylinderTriangulation.target_eq`
-/

universe s

namespace TuraevViro.DecomposedCylinder

open BordismPresentation.StringNet BordismPresentation.StringNets Set
open scoped Manifold

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {T : TriangulationB (S × Icc (0 : ℝ) 1)} {X : DecomposedCylinder σ}

/-- The darts on the ends of the cylinder `X` are labelled by the ordered triangles of `T` in which
their 2-cells lie. -/
structure IsEndLabelling (X : DecomposedCylinder σ) (T : TriangulationB (S × Icc (0 : ℝ) 1))
    (ℓ : X.D ⊕ X.D' → Fin T.numVertices × Fin T.numVertices × Fin T.numVertices) : Prop where
  ne : ∀ x, (ℓ x).1 ≠ (ℓ x).2.1
  next_apply : ∀ x, ℓ (Sum.map (X.M.mirror.rot⁻¹ * X.M.mirror.flip) (X.M'.rot⁻¹ * X.M'.flip) x) =
    ((ℓ x).2.2, (ℓ x).1, (ℓ x).2.1)
  flip_fst : ∀ x, (ℓ (Sum.map X.M.flip X.M'.flip x)).1 = (ℓ x).2.1
  flip_ne : ∀ x, (ℓ (Sum.map X.M.flip X.M'.flip x)).2.2 ≠ (ℓ x).2.2
  isCarried : X.IsCarried T (fun i => {i}) ℓ

variable {ℓ : X.D ⊕ X.D' → Fin T.numVertices × Fin T.numVertices × Fin T.numVertices}

namespace IsEndLabelling

variable (h : X.IsEndLabelling T ℓ)
include h

theorem flip_snd (x : X.D ⊕ X.D') : (ℓ (Sum.map X.M.flip X.M'.flip x)).2.1 = (ℓ x).1 := by
  rw [← h.flip_fst, Sum.map_map]
  cases x
  · simp [X.M.flip_flip]
  · simp [X.M'.flip_flip]

/-- The labels of the darts at the height `1`. -/
theorem isLabelled_target :
    IsLabelled X.target (fun t => {x | (x, (1 : Icc (0 : ℝ) 1)) ∈ T.simplex t})
      fun x => ((ℓ (.inr x)).2.1, (ℓ (.inr x)).1, (ℓ (.inr x)).2.2) where
  ne x := (h.ne _).symm
  next_apply x := by
    have := h.next_apply (.inr x)
    rw [Sum.map_inr] at this
    rw [this]
  flip_fst x := h.flip_snd (.inr x)
  flip_ne x := h.flip_ne (.inr x)
  cell_subset x := by
    rintro _ ⟨z, hz, rfl⟩
    change (X.target.cell (X.M'.face x) z, 1) ∈ T.simplex _
    convert h.isCarried.target_cell x ⟨z, hz, rfl⟩ using 2
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto

/-- The labels of the darts at the height `0`. -/
theorem isLabelled_source :
    IsLabelled X.source (fun t => {x | (x, (0 : Icc (0 : ℝ) 1)) ∈ T.simplex t})
      fun x => ℓ (.inl (X.M.flip x)) where
  ne x := h.ne _
  next_apply x := by
    have e : (X.M.mirror.rot⁻¹ * X.M.mirror.flip) (X.M.flip ((X.M.rot⁻¹ * X.M.flip) x)) =
        X.M.flip x := by
      change X.M.rot (X.M.flip (X.M.flip (X.M.rot.symm (X.M.flip x)))) = X.M.flip x
      rw [X.M.flip_flip, Equiv.apply_symm_apply]
    have := h.next_apply (.inl (X.M.flip ((X.M.rot⁻¹ * X.M.flip) x)))
    rw [Sum.map_inl, e] at this
    rw [this]
  flip_fst x := h.flip_fst (.inl (X.M.flip x))
  flip_ne x := h.flip_ne (.inl (X.M.flip x))
  cell_subset x := by
    rintro _ ⟨z, hz, rfl⟩
    change (X.source.cell (X.M.face x) z, 0) ∈ T.simplex _
    convert h.isCarried.source_cell (X.M.flip x) ⟨z, hz, rfl⟩ using 2
    · ext
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      tauto
    · rw [X.M.flip_flip]

end IsEndLabelling

end TuraevViro.DecomposedCylinder

namespace TuraevViro

open BordismPresentation.StringNet BordismPresentation.StringNets DecomposedCylinder Set
open scoped Manifold

/-- Darts that run in the same direction along one edge have the same ends. -/
theorem CombinatorialThreeManifold.IsTriangulation.eq_of_eqvGen {M : CombinatorialThreeManifold}
    {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {v : (Σ p, M.Dart p) → Fin 4 → Fin T.numVertices} (h : M.IsTriangulation T v)
    {d d' : Σ p, M.Dart p} (hd : Relation.EqvGen M.toCellGluing.SameDirection d d') :
    v d 0 = v d' 0 ∧ v d 1 = v d' 1 := by
  induction hd with
  | rel d d' hd =>
    obtain ⟨hd, rfl⟩ := hd
    obtain ⟨h0, h1, -⟩ := (h.glue_eq_iff d _ hd.symm).1 rfl
    rw [h.flip_apply]
    exact ⟨h1.symm, h0.symm⟩
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {T : TriangulationB (S × Icc (0 : ℝ) 1)} {X Y : DecomposedCylinder σ}
  {v : (Σ p, Y.cobordism.manifold.Dart p) → Fin 4 → Fin T.numVertices}

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Simplices at one height meet in simplices. -/
theorem inter_simplex_subset (c : Icc (0 : ℝ) 1) (t t' : Finset (Fin T.numVertices)) :
    {x : S | (x, c) ∈ T.simplex t} ∩ {x | (x, c) ∈ T.simplex t'} ⊆
      {x | (x, c) ∈ T.simplex (t ∩ t')} := by
  intro x
  simp only [mem_inter_iff, mem_ofPred_eq, EulerVect.mem_simplex_iff_carrier_subset]
  exact fun h => Finset.subset_inter h.1 h.2

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem simplex_empty (c : Icc (0 : ℝ) 1) : {x : S | (x, c) ∈ T.simplex ∅} = ∅ :=
  eq_empty_of_forall_notMem fun x hx => (EulerVect.carrier_nonempty (x, c)).ne_empty
    (Finset.subset_empty.1 (EulerVect.mem_simplex_iff_carrier_subset.1 hx))

namespace IsCylinderTriangulation

variable (h : IsCylinderTriangulation Y.source Y.target Y.cobordism T v)
include h

/-- The triangles on the ends of a triangulated cylinder. -/
theorem isEndLabelling : Y.IsEndLabelling T fun y => (v (Y.cobordism.side y).1 1,
    v (Y.cobordism.side y).1 0, v (Y.cobordism.side y).1 2) := by
  have hflip : ∀ y, v (Y.cobordism.side (Sum.map Y.M.flip Y.M'.flip y)).1 0 =
      v (Y.cobordism.side y).1 1 ∧ v (Y.cobordism.side (Sum.map Y.M.flip Y.M'.flip y)).1 1 =
        v (Y.cobordism.side y).1 0 := fun y => by
    obtain ⟨h0, h1⟩ := h.isTriangulation.eq_of_eqvGen (Y.cobordism.flip_class y)
    rw [h0, h1, h.isTriangulation.flip_apply]
    exact ⟨rfl, rfl⟩
  refine ⟨fun y => (h.isTriangulation.injective_apply _).ne (by decide), fun y => ?_,
    fun y => (hflip y).2, fun y e => ?_, fun y => ?_, fun y => ?_⟩
  · have e : (Y.cobordism.side (Sum.map (Y.M.mirror.rot⁻¹ * Y.M.mirror.flip)
        (Y.M'.rot⁻¹ * Y.M'.flip) y)).1 = Y.cobordism.manifold.toCellGluing.step
          (Y.cobordism.side y).1 := by
      cases y
      exacts [Y.cobordism.step_inl _, Y.cobordism.step_inr _]
    rw [e, h.isTriangulation.step_apply]
    rfl
  · have hne : (Y.cobordism.side y).1 ≠
        (Y.cobordism.side (Sum.map Y.M.flip Y.M'.flip y)).1 := fun e => by
      have e := Y.cobordism.side.injective (Subtype.ext e)
      cases y
      · exact Y.M.flip_ne _ (Sum.inl_injective e.symm)
      · exact Y.M'.flip_ne _ (Sum.inr_injective e.symm)
    refine (Y.cobordism.side y).2 fun e' => hne (e'.symm.trans ?_)
    exact (h.isTriangulation.glue_eq_iff _ _ hne).2 ⟨(hflip y).1, (hflip y).2, e⟩
  · rw [← h.source_cell y]
    refine (congrArg T.simplex ?_).subset
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  · rw [← h.target_cell y]
    refine (congrArg T.simplex ?_).subset
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto

variable [T2Space S]
  {ℓ : X.D ⊕ X.D' → Fin T.numVertices × Fin T.numVertices × Fin T.numVertices}
  (hX : X.IsEndLabelling T ℓ)
include hX

/-- The 2-cells at the height `1` are the same, and the paths differ in their speed alone. -/
theorem target_eq (he : ∀ x : X.D', ∃ y : Y.D', (ℓ (.inr x)).1 = v (Y.cobordism.side (.inr y)).1 1 ∧
      (ℓ (.inr x)).2.1 = v (Y.cobordism.side (.inr y)).1 0) {x : X.D'} {y : Y.D'}
    (h₁ : (ℓ (.inr x)).1 = v (Y.cobordism.side (.inr y)).1 1)
    (h₂ : (ℓ (.inr x)).2.1 = v (Y.cobordism.side (.inr y)).1 0) :
    (ℓ (.inr x)).2.2 = v (Y.cobordism.side (.inr y)).1 2 ∧
      ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
        MapsTo φ (Icc 0 1) (Icc 0 1) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, Y.target.arc y (φ t) = X.target.arc x t := by
  have hY : IsLabelled Y.target (fun t => {x | (x, (1 : Icc (0 : ℝ) 1)) ∈ T.simplex t}) fun y =>
      (v (Y.cobordism.side (.inr y)).1 0, v (Y.cobordism.side (.inr y)).1 1,
        v (Y.cobordism.side (.inr y)).1 2) := h.isEndLabelling.isLabelled_target
  have hp (y) : {z | (z, (1 : Icc (0 : ℝ) 1)) ∈
      T.simplex {v (Y.cobordism.side (.inr y)).1 0}}.Subsingleton := by
    rw [h.target_point]
    exact fun a ha b hb => congrArg Prod.fst (ha.trans hb.symm)
  have ha (y) : {z | (z, (1 : Icc (0 : ℝ) 1)) ∈ T.simplex {v (Y.cobordism.side (.inr y)).1 0,
      v (Y.cobordism.side (.inr y)).1 1}} ⊆ Y.target.arc y '' Icc 0 1 := by
    rw [h.target_arc]
    rintro _ ⟨t, ht, e⟩
    exact ⟨t, ht, congrArg Prod.fst e⟩
  have hs := inter_simplex_subset (T := T) 1
  have h₀ := simplex_empty (T := T) 1
  have hX' := hX.isLabelled_target
  exact ⟨hY.snd_snd_eq hs h₀ hp ha hX' (fun x => (he x).imp fun _ => And.symm) h₂ h₁,
    hY.exists_param hs h₀ hp ha hX' h₂ h₁⟩

/-- The 2-cells at the height `0` are the same, and the paths differ in their speed alone. -/
theorem source_eq (he : ∀ x : X.D, ∃ y : Y.D, (ℓ (.inl x)).1 = v (Y.cobordism.side (.inl y)).1 1 ∧
      (ℓ (.inl x)).2.1 = v (Y.cobordism.side (.inl y)).1 0) {x : X.D} {y : Y.D}
    (h₁ : (ℓ (.inl x)).1 = v (Y.cobordism.side (.inl y)).1 1)
    (h₂ : (ℓ (.inl x)).2.1 = v (Y.cobordism.side (.inl y)).1 0) :
    (ℓ (.inl x)).2.2 = v (Y.cobordism.side (.inl y)).1 2 ∧
      ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
        MapsTo φ (Icc 0 1) (Icc 0 1) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, Y.source.arc y (φ t) = X.source.arc x t := by
  have hY : IsLabelled Y.source (fun t => {x | (x, (0 : Icc (0 : ℝ) 1)) ∈ T.simplex t}) fun y =>
      (v (Y.cobordism.side (.inl (Y.M.flip y))).1 1, v (Y.cobordism.side (.inl (Y.M.flip y))).1 0,
        v (Y.cobordism.side (.inl (Y.M.flip y))).1 2) := h.isEndLabelling.isLabelled_source
  have hf (y) : v (Y.cobordism.side (.inl (Y.M.flip y))).1 1 = v (Y.cobordism.side (.inl y)).1 0 :=
    h.isEndLabelling.flip_fst (.inl y)
  have hf' (y) : v (Y.cobordism.side (.inl (Y.M.flip y))).1 0 = v (Y.cobordism.side (.inl y)).1 1 :=
    h.isEndLabelling.flip_snd (.inl y)
  have hp (y) : {z | (z, (0 : Icc (0 : ℝ) 1)) ∈
      T.simplex {v (Y.cobordism.side (.inl (Y.M.flip y))).1 1}}.Subsingleton := by
    rw [hf, h.source_point]
    exact fun a ha b hb => congrArg Prod.fst (ha.trans hb.symm)
  have ha (y) : {z | (z, (0 : Icc (0 : ℝ) 1)) ∈
      T.simplex {v (Y.cobordism.side (.inl (Y.M.flip y))).1 1,
        v (Y.cobordism.side (.inl (Y.M.flip y))).1 0}} ⊆ Y.source.arc y '' Icc 0 1 := by
    rw [hf, hf', h.source_arc]
    rintro _ ⟨t, ht, e⟩
    exact ⟨t, ht, congrArg Prod.fst e⟩
  have hs := inter_simplex_subset (T := T) 0
  have h₀ := simplex_empty (T := T) 0
  have hX' := hX.isLabelled_source
  have h₃ := hY.exists_param hs h₀ hp ha hX' (x := y) (x' := x) (by
    rw [hf, ← h₂]
    exact hX.flip_fst (.inl x)) (by
    rw [hf', ← h₁]
    exact hX.flip_snd (.inl x))
  have h₄ := hY.snd_snd_eq hs h₀ hp ha hX' (x := Y.M.flip y) (x' := X.M.flip x) (fun x => ?_)
    (by rwa [X.M.flip_flip, Y.M.flip_flip]) (by rwa [X.M.flip_flip, Y.M.flip_flip])
  · rw [X.M.flip_flip, Y.M.flip_flip] at h₄
    exact ⟨h₄, h₃⟩
  obtain ⟨y, h₁, h₂⟩ := he (X.M.flip x)
  exact ⟨Y.M.flip y, by rwa [Y.M.flip_flip], by rwa [Y.M.flip_flip]⟩

end IsCylinderTriangulation

end TuraevViro
