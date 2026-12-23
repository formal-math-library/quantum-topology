/-
A triangulated surface as a cell decomposition drawn on it.
-/
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Decomposition
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Simplicial
import Canon.Lemmas.Triangulation.OrdTriangle
import Canon.TuraevViro.Extended.DiscClosure

/-!
# Triangulated surfaces are drawn on themselves

The simplices of a piecewise linear triangulation of a closed oriented surface are the cells of a
decomposition drawn on the surface, with the combinatorial map of the triangulated surface.

## Main results

* `TuraevViro.exists_isSimplicial`
-/

namespace TuraevViro

open BordismPresentation.StringNet BordismPresentation.StringNets PreAbstractSimplicialComplex Set
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {σ : SurfaceOrientation S}

section Map

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Q : TriangulationB S}
  {Δ : CellDecomposition σ M base}

/-- The combinatorial map of a simplicial decomposition is that of the triangulated surface. -/
theorem exists_discClosure_of_isSimplicial (h : IsSimplicial Q Δ) {ι : Type} [IsEmpty ι]
    (w : ι → Fin Q.numVertices) : ∃ (P : Set (Fin 3 → Fin Q.numVertices))
      (C : DiscClosure Q.complex.toPreAbstractSimplicialComplex P w)
      (δ : Q.complex.toPreAbstractSimplicialComplex.Dart → D), M.IsRenaming C.toMap δ ∧
        ∀ x, h.vertex (δ x) = x.1.1 := by
  classical
  let K := Q.complex.toPreAbstractSimplicialComplex
  choose δ hδ hδ' using fun x : K.Dart => h.exists_dart x.2.1 x.2.2
  have hδe {x : K.Dart} {d : D} (h₀ : x.1.1 = h.vertex d) (h₁ : x.1.2 = h.vertex (M.flip d)) :
      δ x = d :=
    h.eq_of_vertex_eq ((hδ x).trans h₀) ((hδ' x).trans h₁)
  have hδb : Function.Bijective δ := by
    refine ⟨fun x y e => Subtype.ext (Prod.ext ?_ ?_), fun d => ?_⟩
    · rw [← hδ, ← hδ, e]
    · rw [← hδ', ← hδ', e]
    · obtain ⟨h₁, h₂, -⟩ := h.arc_image_eq d
      exact ⟨⟨(h.vertex d, h.vertex (M.flip d)), h₁, h₂⟩, hδe rfl rfl⟩
  let e := Equiv.ofBijective δ hδb
  have hflip (x) : δ (Dart.flip K x) = M.flip (δ x) :=
    hδe (hδ' x).symm (by rw [M.flip_flip, hδ]; rfl)
  let rot : Equiv.Perm K.Dart := e.trans (M.rot.trans e.symm)
  have hrot (x) : δ (rot x) = M.rot (δ x) := e.apply_symm_apply _
  have hnext (x) : δ ((rot⁻¹ * Dart.flip K) x) = nextDart M (δ x) := by
    rw [nextDart, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq, ← hrot,
      ← hflip]
    exact congrArg δ (rot.apply_symm_apply _)
  let P : Set (Fin 3 → Fin Q.numVertices) := {p | ∃ d, h.vertex d = p 0 ∧
    h.vertex (M.flip d) = p 1 ∧ h.vertex (M.flip (nextDart M d)) = p 2}
  have hside (t : K.OrdTriangle) : ∃ d,
      (∀ i : Fin 3, δ (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) =
        (nextDart M)^[i] d) ∧ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin Q.numVertices)) =
        {h.vertex d, h.vertex (M.flip d), h.vertex (M.flip (nextDart M d))} := by
    by_cases hP : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P
    · obtain ⟨d, h₀, h₁, h₂⟩ := id hP
      rw [decide_eq_true hP]
      refine ⟨d, fun i => ?_, by rw [h₀, h₁, h₂]; rfl⟩
      fin_cases i
      · exact hδe h₀.symm h₁.symm
      · exact hδe (h₁.symm.trans (h.vertex_next d).symm) h₂.symm
      · exact hδe (h₂.symm.trans (h.vertex_next _).symm)
          (h₀.symm.trans (h.vertex_flip_next_next d).symm)
    · obtain ⟨d, h₀, h₁, h₂⟩ := (h.exists_walk ⟨t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne,
        t.2.2.2⟩).resolve_left hP
      rw [decide_eq_false hP]
      refine ⟨d, fun i => ?_, ?_⟩
      · fin_cases i
        · exact hδe h₀.symm h₁.symm
        · exact hδe (h₁.symm.trans (h.vertex_next d).symm) h₂.symm
        · exact hδe (h₂.symm.trans (h.vertex_next _).symm)
            (h₀.symm.trans (h.vertex_flip_next_next d).symm)
      · rw [h₀, h₁, h₂]
        ext i
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
  -- the triangle to the left of a dart
  let tri (d : D) : K.OrdTriangle := Q.ordTriangleEquiv.symm
    ⟨{h.vertex d, h.vertex (M.flip d), h.vertex (M.flip (nextDart M d))}, (h.cell_image_eq d).1.mem,
      Finset.card_eq_three.2 ⟨_, _, _, (h.cell_image_eq d).1.ne_ab, (h.cell_image_eq d).1.ne_ac,
        (h.cell_image_eq d).1.ne_bc, rfl⟩⟩
  have htri {d : D} {t : K.OrdTriangle} : tri d = t ↔
      ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin Q.numVertices)) =
        {h.vertex d, h.vertex (M.flip d), h.vertex (M.flip (nextDart M d))} := by
    rw [Equiv.symm_apply_eq, eq_comm]
    exact Subtype.ext_iff
  have hface (d d' : D) : tri d = tri d' ↔ M.face d = M.face d' := by
    rw [h.face_eq_iff, Equiv.symm_apply_eq, Equiv.apply_symm_apply]
    exact Subtype.ext_iff
  have hcycle {f : Equiv.Perm K.Dart} {g : Equiv.Perm D} (hfg : ∀ x, δ (f x) = g (δ x)) (x y) :
      f.SameCycle x y ↔ g.SameCycle (δ x) (δ y) :=
    CombinatorialMapB.sameCycle_iff_of_firstReturn g f δ hδb.1
      (fun x => ⟨0, hfg x, fun m hm => absurd hm m.not_lt_zero⟩) x y
  refine ⟨P, {
    rot := rot
    face := fun x => .inl (tri (δ x))
    discBase := isEmptyElim
    vert_surjective := fun i => by
      obtain ⟨j, hij, hj⟩ := TriangulationB.exists_pair_mem_faces i
      exact ⟨⟨(i, j), hij, hj⟩, rfl⟩
    card_le_three := fun s hs => TriangulationB.card_le_three hs
    vert_eq_iff := fun x y => by
      rw [hcycle hrot, ← M.vert_eq_iff, ← h.vertex_eq_iff, hδ, hδ]
    face_eq_iff := fun x y => by
      rw [hcycle hnext]
      exact Sum.inl_injective.eq_iff.trans ((hface _ _).trans (M.face_eq_iff _ _))
    face_side := fun t => by
      obtain ⟨d, hd, ht⟩ := hside t
      exact congrArg Sum.inl (htri.2 (ht.trans (by rw [hd 0]; rfl)))
    next_side := fun t i => hδb.1 (by
      obtain ⟨d, hd, -⟩ := hside t
      rw [hnext, hd, hd]
      fin_cases i
      exacts [rfl, rfl, h.next_next_next d])
    face_discBase := isEmptyElim
    vert_discBase := isEmptyElim
    disc_vertex_inj := fun _ _ => isEmptyElim
    disc_opposite := fun _ => isEmptyElim }, δ, ⟨hδb, hflip, hrot⟩, hδ⟩

end Map

/-- **A triangulated surface is drawn on itself**: the simplices of a piecewise linear triangulation
of a closed oriented surface are the cells of a decomposition with the combinatorial map of the
triangulated surface. -/
theorem exists_isSimplicial (σ : SurfaceOrientation S) {Q : TriangulationB S}
    (hQ : PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph) {ι : Type} [IsEmpty ι]
    (w : ι → Fin Q.numVertices) : ∃ (P : Set (Fin 3 → Fin Q.numVertices))
      (C : DiscClosure Q.complex.toPreAbstractSimplicialComplex P w)
      (Δ : CellDecomposition σ C.toMap C.base) (h : IsSimplicial Q Δ), ∀ x, h.vertex x = x.1.1 := by
  obtain ⟨D, _, M, base, Δ, hp, ha, hc⟩ :=
    (TriangulationB.isPLCWDecomposition hQ).exists_cellDecomposition σ
  have h : IsSimplicial Q Δ := by
    refine ⟨hQ, fun v => ?_, fun d => ?_, fun f => ?_⟩
    · exact mem_iUnion.1 (hp v ▸ v.2)
    · obtain ⟨s, hs, e⟩ := (M.edge d).2
      exact ⟨s, hs.1, hs.2, (ha d).trans e.symm⟩
    · obtain ⟨s, hs, e⟩ := f.2
      exact ⟨s, hs.1, hs.2, (hc f).trans e.symm⟩
  obtain ⟨P, C, δ, hδ, hv⟩ := exists_discClosure_of_isSimplicial h w
  obtain ⟨Δ', harc, hpt, hcell⟩ := exists_decomposition_of_isRenaming Δ hδ C.base
  have h' : IsSimplicial Q Δ' := by
    refine ⟨hQ, fun v => ?_, fun d => ?_, fun f => ?_⟩
    · obtain ⟨x, rfl⟩ := C.toMap.vert_surjective v
      exact hpt x ▸ h.exists_vertex _
    · rw [image_congr fun t ht => harc d t (Ioo_subset_Icc_self ht)]
      exact h.exists_edge _
    · obtain ⟨x, rfl⟩ := C.toMap.face_surjective f
      exact hcell x ▸ h.exists_triangle _
  exact ⟨P, C, Δ', h', fun x => (h'.vertex_eq (hpt x ▸ h.point_mem_inside (δ x))).trans (hv x)⟩

end TuraevViro
