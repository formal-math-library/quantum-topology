/-
Patterned complexes whose darts correspond.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cap
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags

/-!
# Relabellings of patterned complexes

A bijection between the darts of two complexes that commutes with the rotation, the flip and the
gluing and keeps kinds and marks is a relabelling.  Whether a group of cells is a cap does not
depend on how its darts are numbered.

## Main definitions

* `PatternedComplex.IsRelabelling`: the bijections that are relabellings.

## Main results

* `PatternedComplex.IsRelabelling.isCap`: caps are carried to caps.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C C' : PatternedComplex}

/-- A bijection of darts that commutes with the maps of two complexes and keeps kinds and marks. -/
structure IsRelabelling (e : Fin C.size ≃ Fin C'.size) : Prop where
  /-- The rotations correspond. -/
  rot : ∀ d, C'.rot (e d) = e (C.rot d)
  /-- The flips correspond. -/
  flip : ∀ d, C'.flip (e d) = e (C.flip d)
  /-- The gluings correspond. -/
  glue : ∀ d, C'.glue (e d) = e (C.glue d)
  /-- The kinds are kept. -/
  kind : ∀ d, C'.kind (e d) = C.kind d
  /-- The marks are kept. -/
  mark : ∀ d, C'.mark (e d) = C.mark d

namespace IsRelabelling

variable {e : Fin C.size ≃ Fin C'.size} (h : IsRelabelling e)
include h

/-- The inverse is a relabelling. -/
theorem symm : IsRelabelling e.symm := by
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_⟩ <;>
    obtain ⟨d, rfl⟩ := e.surjective d
  · simp [h.rot]
  · simp [h.flip]
  · simp [h.glue]
  · simp [h.kind]
  · simp [h.mark]

/-- The maps along rims correspond. -/
theorem next (d : Fin C.size) : C'.next (e d) = e (C.next d) := by
  rw [next_apply, next_apply, h.flip, h.rot]

/-- The maps against rims correspond. -/
theorem next_symm (d : Fin C.size) : C'.next.symm (e d) = e (C.next.symm d) := by
  rw [Equiv.symm_apply_eq, h.next, Equiv.apply_symm_apply]

/-- Related darts at an edge go to related darts. -/
theorem circleSetoid_map {d d' : Fin C.size} (hd : circleSetoid C.flip C.glue d d') :
    circleSetoid C'.flip C'.glue (e d) (e d') :=
  circleSetoid_le (r := Setoid.comap e (circleSetoid C'.flip C'.glue))
    (fun x => show circleSetoid C'.flip C'.glue (e x) (e (C.flip x)) from
      h.flip x ▸ circleSetoid_left _ _ _)
    (fun x => show circleSetoid C'.flip C'.glue (e x) (e (C.glue x)) from
      h.glue x ▸ circleSetoid_right _ _ _) hd

/-- The other darts in the boundary correspond. -/
theorem boundaryMate (d : Fin C.size) : C'.boundaryMate (e d) = e (C.boundaryMate d) := by
  by_cases hd : C.kind d = .glued
  · rw [boundaryMate_of_glued hd, boundaryMate_of_glued ((h.kind d).trans hd)]
  · refine ((eq_or_eq_boundaryMate (by rwa [h.kind]) ?_
      (h.circleSetoid_map (circleSetoid_boundaryMate d))).resolve_left ?_).symm
    · rw [h.kind]
      exact kind_boundaryMate_ne hd
    · exact fun he => boundaryMate_ne hd (e.injective he)

/-- Darts of one vertex go to darts of one vertex. -/
theorem vertexSetoid_map {d d' : Fin C.size} (hd : C.vertexSetoid d d') :
    C'.vertexSetoid (e d) (e d') :=
  Setoid.eqvGen_le (s := Setoid.comap e C'.vertexSetoid) (fun x y hxy => by
    refine Relation.EqvGen.rel _ _ ?_
    rcases hxy with rfl | ⟨hk, rfl⟩
    · exact .inl (h.rot x).symm
    · exact .inr ⟨(h.kind x).trans hk, by rw [h.glue, h.next]⟩) hd

/-- Vertices correspond. -/
theorem vertexSetoid_iff {d d' : Fin C.size} :
    C'.vertexSetoid (e d) (e d') ↔ C.vertexSetoid d d' :=
  ⟨fun hd => by simpa using h.symm.vertexSetoid_map hd, h.vertexSetoid_map⟩

/-- Darts of one face go to darts of one face. -/
theorem faceSetoid_map {d d' : Fin C.size} (hd : C.faceSetoid d d') :
    C'.faceSetoid (e d) (e d') :=
  Setoid.eqvGen_le (s := Setoid.comap e C'.faceSetoid) (fun x y ⟨hx, hy, hxy⟩ => by
    refine Relation.EqvGen.rel _ _ ⟨(h.kind x).trans hx, (h.kind y).trans hy, ?_⟩
    rcases hxy with rfl | ⟨hm, rfl⟩
    · exact .inl (h.next x).symm
    · exact .inr ⟨(h.mark x).trans hm, (h.boundaryMate x).symm⟩) hd

/-- Faces correspond. -/
theorem faceSetoid_iff {d d' : Fin C.size} :
    C'.faceSetoid (e d) (e d') ↔ C.faceSetoid d d' :=
  ⟨fun hd => by simpa using h.symm.faceSetoid_map hd, h.faceSetoid_map⟩

/-- The slit Euler characteristics agree. -/
theorem slitEuler : C'.slitEuler = C.slitEuler := by
  let Φ : C.LakeFlag ≃ C'.LakeFlag :=
    (e.subtypeEquiv fun d => by rw [h.kind]).prodCongr (Equiv.refl Bool)
  have hend : ∀ φ, C'.lakeEndPerm (Φ φ) = Φ (C.lakeEndPerm φ) := fun φ => rfl
  have hcorner : ∀ φ, C'.lakeCornerPerm (Φ φ) = Φ (C.lakeCornerPerm φ) := by
    rintro ⟨⟨d, hd⟩, _ | _⟩
    · exact Prod.ext (Subtype.ext (h.next_symm d)) rfl
    · exact Prod.ext (Subtype.ext (h.next d)) rfl
  have hmate : ∀ φ, C'.slitMatePerm (Φ φ) = Φ (C.slitMatePerm φ) := by
    rintro ⟨⟨d, hd⟩, b⟩
    by_cases hc : C.mark d = false ∧ C.kind (C.boundaryMate d) = .lake
    · have hc' : C'.mark (e d) = false ∧ C'.kind (C'.boundaryMate (e d)) = .lake := by
        rwa [h.mark, h.boundaryMate, h.kind]
      rw [show C.slitMatePerm (⟨d, hd⟩, b) = (⟨C.boundaryMate d, hc.2⟩, !b) from dif_pos hc]
      exact (dif_pos hc').trans (Prod.ext (Subtype.ext (h.boundaryMate d)) rfl)
    · have hc' : ¬(C'.mark (e d) = false ∧ C'.kind (C'.boundaryMate (e d)) = .lake) := by
        rwa [h.mark, h.boundaryMate, h.kind]
      rw [show C.slitMatePerm (⟨d, hd⟩, b) = (⟨d, hd⟩, b) from dif_neg hc]
      exact dif_neg hc'
  rw [PatternedComplex.slitEuler, PatternedComplex.slitEuler,
    ← numCircles_congr Φ (fun φ => (hcorner φ).symm) (fun φ => (hmate φ).symm),
    ← numCircles_congr Φ (fun φ => (hend φ).symm) (fun φ => (hmate φ).symm),
    ← numCircles_congr Φ (fun φ => (hend φ).symm) (fun φ => (hcorner φ).symm)]

/-- Vertices keep their numbers of ends of marks. -/
theorem markDegree (d : Fin C.size) : C'.markDegree (e d) = C.markDegree d := by
  rw [PatternedComplex.markDegree, PatternedComplex.markDegree,
    ← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  simp [h.kind, h.mark, h.vertexSetoid_iff]

/-- The named faces correspond. -/
theorem capFaces (a z : Fin C.size) (lakes : Fin 3) :
    C'.capFaces (e a) (e z) lakes = (C.capFaces a z lakes).map e := by
  fin_cases lakes <;> simp [PatternedComplex.capFaces, h.next, h.boundaryMate, -next_apply]

/-- Outer chains are carried to outer chains. -/
theorem isOuterChain {out : List (Fin C.size)} {closed : Bool} (ho : C.IsOuterChain out closed) :
    C'.IsOuterChain (out.map e) closed where
  ne_nil := by simpa using ho.ne_nil
  nodup := by
    have := ho.nodup.map e.injective
    simpa [List.flatMap_map, List.map_flatMap, h.next, -next_apply] using this
  kind := List.forall_mem_map.2 fun o hx => by rw [h.kind, ho.kind o hx]
  rim := List.forall_mem_map.2 fun o hx => by
    rw [h.next, h.next, h.next, h.next, ho.rim o hx]
  mark_ends := List.forall_mem_map.2 fun o hx => by
    rw [h.next, h.next, h.mark, h.mark]
    exact ho.mark_ends o hx
  follows := by
    rw [← List.map_tail, List.zip_map]
    refine List.forall_mem_map.2 fun p hp => ?_
    simp only [Prod.map_fst, Prod.map_snd]
    rw [h.next, h.next, h.next, h.next, h.mark, h.boundaryMate]
    exact (ho.follows p hp).imp_right (congrArg e)
  ends := by
    simp only [List.head?_map, List.getLast?_map, Option.mem_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨z, hz, rfl⟩
    have := ho.ends a ha z hz
    simp only [h.next, h.mark, h.boundaryMate, e.injective.eq_iff]
    exact this

/-- **Caps are carried to caps.** -/
theorem isCap {out : List (Fin C.size)} {lakes : Fin 3} (hc : C.IsCap out lakes) :
    C'.IsCap (out.map e) lakes where
  chain := h.isOuterChain hc.chain
  mate_lake d hd := by
    obtain ⟨d, rfl⟩ := e.surjective d
    rw [h.boundaryMate, h.kind]
    exact hc.mate_lake d (by rwa [h.kind] at hd)
  ends := by
    simp only [List.head?_map, Option.mem_map]
    rintro _ ⟨a, ha, rfl⟩ o' ho
    obtain ⟨o, ho', rfl⟩ := List.mem_map.1 ho
    simp only [h.next, h.boundaryMate, h.faceSetoid_iff]
    exact hc.ends a ha o ho'
  faces := by
    simp only [List.head?_map, List.getLast?_map, Option.mem_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨z, hz, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hc.faces a ha z hz
    rw [h.capFaces]
    refine ⟨List.pairwise_map.2 (h₁.imp fun hxy => mt h.faceSetoid_iff.1 hxy), fun d hd => ?_,
      fun hl => ?_⟩
    · obtain ⟨d, rfl⟩ := e.surjective d
      obtain ⟨x, hx, hxd⟩ := h₂ d (by rwa [h.kind] at hd)
      exact ⟨e x, List.mem_map_of_mem hx, h.faceSetoid_iff.2 hxd⟩
    · simp only [h.next, h.boundaryMate, h.faceSetoid_iff]
      exact h₃ hl
  apart := by
    simp only [List.head?_map, Option.mem_map]
    rintro _ ⟨a, ha, rfl⟩ d hd hf
    obtain ⟨d, rfl⟩ := e.surjective d
    rw [h.mark] at hd
    simp only [h.next, h.boundaryMate, h.faceSetoid_iff] at hf ⊢
    exact hc.apart a ha d hd hf
  euler := h.slitEuler.trans hc.euler
  degree d hd := by
    obtain ⟨d, rfl⟩ := e.surjective d
    rw [h.markDegree]
    exact hc.degree d (by rwa [h.kind] at hd)
  branches := by
    rw [← hc.branches, ← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    simp [h.kind, h.mark, h.markDegree]

end IsRelabelling

end NormalSurfaces.Knottedness.PatternedComplex
