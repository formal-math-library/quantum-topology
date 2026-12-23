/-
The triangulations of a cylinder are piecewise linearly homeomorphic to a prism.
-/
import Canon.Bridge.Proofs.PL.Basic
import Canon.Bridge.Proofs.Stellar.PLHomeomorph
import Canon.Lemmas.DefectTQFT.Gray.PLPush
import Canon.Lemmas.PL.SelectionInverse
import Canon.Lemmas.Triangulation.PrismTriangulation
import Canon.Lemmas.Triangulation.Subspace
import Canon.Lemmas.TuraevViro.CylinderCells.PolytopeDecomposition
import Canon.PL.Map.Witnesses.HalfSpace

/-!
# The prism over the end of a triangulated cylinder

Two piecewise linear triangulations of a cylinder `S × [0, 1]` are piecewise linearly homeomorphic.
In particular every one is so to the prism over its end at the height `0`.

## Main results

* `TriangulationB.exists_plHomeomorph`: two triangulations of a cylinder.
* `TuraevViro.IsCylinderTriangulation.exists_prism`: the end of a triangulation and its prism.
-/

open Set Topology
open scoped Manifold

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [HasGroupoid S (PL.plGroupoid I)]

/-- The change between two piecewise linear triangulations of a cylinder is a selection among affine
maps. -/
theorem isAffineSelectionAt_change {T T' : TriangulationB (S × Icc (0 : ℝ) 1)}
    (h₁ : PL.IsPLMap I fun x => (T.toHomeomorph x).1)
    (h₂ : PL.IsPLMap 𝓘(ℝ) fun x => ((T.toHomeomorph x).2 : ℝ))
    (h₁' : PL.IsPLMap I fun x => (T'.toHomeomorph x).1)
    (h₂' : PL.IsPLMap 𝓘(ℝ) fun x => ((T'.toHomeomorph x).2 : ℝ)) (x : T.complex.stdRealization) :
    PL.IsAffineSelectionAt Subtype.val
      (fun x => (T'.toHomeomorph.symm (T.toHomeomorph x) : Fin T'.numVertices → ℝ)) x := by
  let e := chartAt H (T.toHomeomorph x).1
  have he : e ∈ (PL.plGroupoid I).maximalAtlas S := StructureGroupoid.chart_mem_maximalAtlas _ _
  have hx : (T.toHomeomorph x).1 ∈ e.source := mem_chart_source _ _
  let f (y : T'.complex.stdRealization) : E × ℝ :=
    (I (e (T'.toHomeomorph y).1), ((T'.toHomeomorph y).2 : ℝ))
  let g (x : T.complex.stdRealization) := T'.toHomeomorph.symm (T.toHomeomorph x)
  have hg (x) : T'.toHomeomorph (g x) = T.toHomeomorph x := T'.toHomeomorph.apply_symm_apply _
  have hgc : Continuous g := T'.toHomeomorph.symm.continuous.comp T.toHomeomorph.continuous
  have hgx : (T'.toHomeomorph (g x)).1 ∈ e.source := hg x ▸ hx
  have hu : {y | (T'.toHomeomorph y).1 ∈ e.source} ∈ 𝓝 (g x) :=
    (continuous_fst.comp T'.toHomeomorph.continuous).continuousAt (e.open_source.mem_nhds hgx)
  have key : PL.IsAffineSelectionAt f Subtype.val (g x) := by
    refine PL.IsAffineSelectionAt.inverse (κ := T'.faces)
      (fun s => AbstractSimplicialComplex.convex_closedFace s.1) (by rw [iUnion_coe_set])
      (DefectTQFT.isAffineSelectionAt_prodMk (h₁'.2 e he _ hgx) ((PL.isPLMap_model_iff.1 h₂').2 _))
      hu ?_ ?_
    · refine ContinuousOn.prodMk ?_ ?_
      · exact (I.continuous.comp_continuousOn e.continuousOn).comp
          (continuous_fst.comp T'.toHomeomorph.continuous).continuousOn fun y hy => hy
      · exact (continuous_subtype_val.comp
          (continuous_snd.comp T'.toHomeomorph.continuous)).continuousOn
    · intro y hy z hz h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact T'.toHomeomorph.injective
        (Prod.ext (e.injOn hy hz (I.injective h1)) (Subtype.ext h2))
  refine key.comp (f' := g) ((DefectTQFT.isAffineSelectionAt_prodMk (h₁.2 e he _ hx)
    ((PL.isPLMap_model_iff.1 h₂).2 _)).congr_of_eventuallyEq (.of_forall fun y => ?_))
    hgc.continuousAt
  simp only [f, Function.comp_apply, hg]
  rfl

/-- **Two piecewise linear triangulations of a cylinder** are piecewise linearly homeomorphic, and
every point of the cylinder stays where it is. -/
theorem exists_plHomeomorph {T T' : TriangulationB (S × Icc (0 : ℝ) 1)}
    (h₁ : PL.IsPLMap I fun x => (T.toHomeomorph x).1)
    (h₂ : PL.IsPLMap 𝓘(ℝ) fun x => ((T.toHomeomorph x).2 : ℝ))
    (h₁' : PL.IsPLMap I fun x => (T'.toHomeomorph x).1)
    (h₂' : PL.IsPLMap 𝓘(ℝ) fun x => ((T'.toHomeomorph x).2 : ℝ)) :
    ∃ g : Canon.PLHomeomorph T.complex T'.complex,
      ∀ x, T'.toHomeomorph ⟨g.toFun x.1, g.mapsTo x.2⟩ = T.toHomeomorph x := by
  classical
  have key (T T' : TriangulationB (S × Icc (0 : ℝ) 1))
      (h₁ : PL.IsPLMap I fun x => (T.toHomeomorph x).1)
      (h₂ : PL.IsPLMap 𝓘(ℝ) fun x => ((T.toHomeomorph x).2 : ℝ))
      (h₁' : PL.IsPLMap I fun x => (T'.toHomeomorph x).1)
      (h₂' : PL.IsPLMap 𝓘(ℝ) fun x => ((T'.toHomeomorph x).2 : ℝ)) :
      ∃ f : (Fin T.numVertices → ℝ) → Fin T'.numVertices → ℝ,
        (∀ x : T.complex.stdRealization,
          f x = (T'.toHomeomorph.symm (T.toHomeomorph x) : Fin T'.numVertices → ℝ)) ∧
        Canon.IsPiecewiseAffineOn f T.complex.stdRealization := by
    let f (x : Fin T.numVertices → ℝ) : Fin T'.numVertices → ℝ :=
      if h : x ∈ T.complex.stdRealization then (T'.toHomeomorph.symm (T.toHomeomorph ⟨x, h⟩)).1
      else 0
    have hf (x : T.complex.stdRealization) :
        f x = (T'.toHomeomorph.symm (T.toHomeomorph x) : Fin T'.numVertices → ℝ) := dif_pos x.2
    refine ⟨f, hf, (PL.isPiecewiseAffineOn_iff_forall_isAffineSelectionAt f).2 ⟨?_, fun x => ?_⟩⟩
    · exact continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
        (T'.toHomeomorph.symm.continuous.comp T.toHomeomorph.continuous)).congr
          fun x => (hf x).symm)
    · exact (isAffineSelectionAt_change h₁ h₂ h₁' h₂' x).congr_of_eventuallyEq (.of_forall hf)
  obtain ⟨f, hf, hfa⟩ := key T T' h₁ h₂ h₁' h₂'
  obtain ⟨g, hg, hga⟩ := key T' T h₁' h₂' h₁ h₂
  have hf' (x) (hx : x ∈ T.complex.stdRealization) :
      f x = (T'.toHomeomorph.symm (T.toHomeomorph ⟨x, hx⟩)).1 := hf ⟨x, hx⟩
  have hg' (x) (hx : x ∈ T'.complex.stdRealization) :
      g x = (T.toHomeomorph.symm (T'.toHomeomorph ⟨x, hx⟩)).1 := hg ⟨x, hx⟩
  refine ⟨⟨f, g, fun x hx => hf' x hx ▸ Subtype.property _,
    fun x hx => hg' x hx ▸ Subtype.property _, fun x hx => ?_, fun x hx => ?_, hfa, hga⟩,
    fun x => ?_⟩
  · rw [hf' x hx, hg]
    simp
  · rw [hg' x hx, hf]
    simp
  · exact (congrArg T'.toHomeomorph (Subtype.ext (hf x))).trans (T'.toHomeomorph.apply_symm_apply _)

omit [FiniteDimensional ℝ E] in
/-- The prism over a piecewise linear triangulation is piecewise linear. -/
theorem isPLMap_prismTriangulation {Q : TriangulationB S} (hQ : PL.IsPLMap I Q.toHomeomorph) :
    PL.IsPLMap I (fun z => (Q.prismTriangulation.toHomeomorph z).1) ∧
      PL.IsPLMap 𝓘(ℝ) fun z => ((Q.prismTriangulation.toHomeomorph z).2 : ℝ) := by
  let b : (Fin (Q.numVertices + Q.numVertices) → ℝ) →ₗ[ℝ] Fin Q.numVertices → ℝ :=
    LinearMap.funLeft ℝ ℝ (Fin.castAdd _) + LinearMap.funLeft ℝ ℝ (Fin.natAdd _)
  let t : (Fin (Q.numVertices + Q.numVertices) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := prismHeight
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => (Finset.mul_sum _ _ _).symm }
  refine ⟨PL.isPLMap_comp_affine hQ b.toAffineMap b.continuous_of_finiteDimensional
    fun z hz => (Q.prismMap ⟨z, hz⟩).1.2, PL.isPLMap_model_iff.2 ⟨continuous_subtype_val.comp
    (continuous_snd.comp Q.prismTriangulation.toHomeomorph.continuous), fun z =>
      PL.isAffineSelectionAt_of_eventually_eq_affine t.toAffineMap (.of_forall fun _ => rfl)⟩⟩

end TriangulationB

namespace TuraevViro.IsCylinderTriangulation

open BordismPresentation.StringNet

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ' : CellDecomposition σ M' base'} {W : CombinatorialCobordism M M'}
  {T : TriangulationB (S × Icc (0 : ℝ) 1)}
  {v : (Σ p, W.manifold.Dart p) → Fin 4 → Fin T.numVertices}

/-- The end at the height `0` is a union of simplices, and so is the end at the height `1`. -/
theorem exists_mem_simplex (h : IsCylinderTriangulation Δ Δ' W T v) {i : Icc (0 : ℝ) 1}
    (hi : i = 0 ∨ i = 1) (y : S) :
    ∃ s ∈ T.faces, (y, i) ∈ T.simplex s ∧ T.simplex s ⊆ range fun y : S => (y, i) := by
  have key {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}
      {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
      (τ : D → Σ p, W.manifold.Dart p)
      (hp : ∀ x, T.simplex {v (τ x) 0} = {(Δ.point (M.vert x), i)})
      (ha : ∀ x, T.simplex {v (τ x) 0, v (τ x) 1} = (fun t => (Δ.arc x t, i)) '' Icc 0 1)
      (hc : ∀ f, ∃ x, T.simplex {v (τ x) 0, v (τ x) 1, v (τ x) 2} =
        (fun z => (Δ.cell f z, i)) '' unitSquare) :
      ∃ s ∈ T.faces, (y, i) ∈ T.simplex s ∧ T.simplex s ⊆ range fun y : S => (y, i) := by
    have hf (x : D) {s : Finset (Fin T.numVertices)} (hs : s.Nonempty)
        (hsv : s ⊆ Finset.univ.image (v (τ x))) : s ∈ T.faces :=
      T.down_closed _ (h.isTriangulation.mem_faces _) _ hsv hs
    have hv (x : D) (i) : v (τ x) i ∈ Finset.univ.image (v (τ x)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Δ.cover y with (⟨p, rfl⟩ | hy) | hy
    · obtain ⟨x, rfl⟩ := M.vert_surjective p
      refine ⟨_, hf x (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.2 (hv x 0)), ?_,
        ?_⟩ <;> rw [hp]
      · rfl
      · rintro _ rfl
        exact ⟨_, rfl⟩
    · obtain ⟨x, t, ht, rfl⟩ := mem_iUnion.1 hy
      refine ⟨_, hf x (Finset.insert_nonempty _ _) (Finset.insert_subset (hv x 0)
        (Finset.singleton_subset_iff.2 (hv x 1))), ?_, ?_⟩ <;> rw [ha]
      · exact ⟨t, ht, rfl⟩
      · rintro _ ⟨t, -, rfl⟩
        exact ⟨_, rfl⟩
    · obtain ⟨f, z, hz, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨x, hx⟩ := hc f
      refine ⟨_, hf x (Finset.insert_nonempty _ _) (Finset.insert_subset (hv _ 0)
        (Finset.insert_subset (hv _ 1) (Finset.singleton_subset_iff.2 (hv _ 2)))), ?_, ?_⟩
        <;> rw [hx]
      · exact ⟨z, ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, rfl⟩
      · rintro _ ⟨t, -, rfl⟩
        exact ⟨_, rfl⟩
  rcases hi with rfl | rfl
  · refine key Δ (fun x => (W.side (.inl x)).1) h.source_point h.source_arc fun f => ?_
    obtain ⟨x, rfl⟩ := M.face_surjective f
    exact ⟨M.flip x, by rw [h.source_cell, M.flip_flip]⟩
  · refine key Δ' (fun x => (W.side (.inr x)).1) h.target_point h.target_arc fun f => ?_
    obtain ⟨x, rfl⟩ := M'.face_surjective f
    exact ⟨x, h.target_cell x⟩

/-- **The end of a triangulated cylinder and its prism.**  The simplices of the triangulation `T` at
the height `0` are a piecewise linear triangulation `Q` of the surface, and the prism over `Q` is
piecewise linearly homeomorphic to `T`.  All points stay where they are. -/
theorem exists_prism (h : IsCylinderTriangulation Δ Δ' W T v) :
    ∃ (Q : TriangulationB S) (ι : Fin Q.numVertices ↪o Fin T.numVertices)
      (g : Canon.PLHomeomorph Q.prismComplex T.complex), PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph ∧
      (∀ s, s ∈ Q.faces ↔ s.map ι.toEmbedding ∈ T.faces ∧
        T.simplex (s.map ι.toEmbedding) ⊆ range fun y => (y, 0)) ∧
      (∀ x : Q.complex.stdRealization,
        ∃ hx : Function.extend ι x.1 0 ∈ T.complex.stdRealization,
          T.toHomeomorph ⟨_, hx⟩ = (Q.toHomeomorph x, 0)) ∧
      ∀ z : Q.prismComplex.stdRealization,
        T.toHomeomorph ⟨g.toFun z, g.mapsTo z.2⟩ = Q.prismTriangulation.toHomeomorph z := by
  obtain ⟨Q, ι, hf, hQ⟩ := T.exists_triangulation_of_isEmbedding
    (isEmbedding_prodMkLeft (0 : Icc (0 : ℝ) 1)) (h.exists_mem_simplex (.inl rfl))
  have hx (x : Q.complex.stdRealization) := (hQ x).choose_spec
  have hQP : PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph := by
    have := PL.isPLMap_comp_affine h.isPLMap_fst
      (Function.ExtendByZero.linearMap ℝ ι).toAffineMap
      (LinearMap.continuous_of_finiteDimensional _) fun x hx => (hQ ⟨x, hx⟩).choose
    convert this using 1
    exact funext fun x => (congrArg Prod.fst (hx x)).symm
  obtain ⟨h₁, h₂⟩ := TriangulationB.isPLMap_prismTriangulation hQP
  obtain ⟨g, hg⟩ := TriangulationB.exists_plHomeomorph h₁ h₂ h.isPLMap_fst h.isPLMap_snd
  exact ⟨Q, ι, g, hQP, hf, hQ, hg⟩

end TuraevViro.IsCylinderTriangulation
