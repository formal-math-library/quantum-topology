/-
Caps among the cells of a larger complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CapFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.CapTable
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.LakeCount

/-!
# Caps read in a part

Faces, vertices and the degrees of marks correspond along a part map. So a part is a cap when in
the larger complex the faces of a plate cover its lakes, the far end is beside the chain and the
sides only, and the marks branch as on the plate.

## Main results

* `IsPartMap.hasSeparateCaps`, `IsPartMap.hasRegularVertices`: a part keeps these.
* `IsPartMap.isCap_of_beside`: a cap from data in the larger complex.
* `IsPartMap.isCap_of_covered`: the same, with the far end beside the chain and the sides only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsPartMap

open Equiv StateCircles

variable {X U : PatternedComplex} {f : Fin X.size → Fin U.size} (h : IsPartMap f)
include h

/-- In a part no lake meets a cap. -/
theorem hasSeparateCaps (hsep : U.HasSeparateCaps) : X.HasSeparateCaps := fun d hd => by
  rw [← h.kind, ← h.boundaryMate]
  exact hsep _ ((h.kind d).trans hd)

/-- In a part every vertex holds one point of the boundary surface. -/
theorem hasRegularVertices (hreg : U.HasRegularVertices) : X.HasRegularVertices := by
  intro φ ψ hv
  let j : X.BoundaryFlag → U.BoundaryFlag :=
    fun χ => (⟨f χ.1.1, by rw [h.kind]; exact χ.1.2⟩, χ.2)
  have hj : Function.Injective j := fun χ ω e => by
    simp only [j, Prod.ext_iff, Subtype.ext_iff] at e
    exact Prod.ext (Subtype.ext (h.injective e.1)) e.2
  have hcorner : ∀ χ, U.cornerPerm (j χ) = j (X.cornerPerm χ) := by
    rintro ⟨d, _ | _⟩
    · simp only [j, cornerPerm_tail]
      refine Prod.ext (Subtype.ext (U.next.injective ?_)) rfl
      rw [Equiv.apply_symm_apply, h.next, Equiv.apply_symm_apply]
    · simp only [j, cornerPerm_head]
      exact Prod.ext (Subtype.ext (h.next _)) rfl
  have htail : ∀ χ, U.tailDart (j χ) = f (X.tailDart χ) := by
    rintro ⟨d, _ | _⟩ <;> simp [j, tailDart, h.next, -next_apply]
  have hmate : ∀ χ, U.matePerm (j χ) = j (X.matePerm χ) := fun χ =>
    Prod.ext (Subtype.ext (h.boundaryMate _)) rfl
  refine (circleSetoid_iff_of_injective hj hcorner hmate φ ψ).2 (hreg _ _ ?_)
  rw [htail, htail, h.vertexSetoid_iff]
  exact hv

/-- Faces correspond along a part map. -/
theorem faceSetoid_iff (i j : Fin X.size) :
    U.faceSetoid (f i) (f j) ↔ X.faceSetoid i j := by
  refine eqvGen_iff_of_saturated f h.injective ?_ ?_ ?_ i j
  · rintro a b ⟨ha, hb, e⟩
    refine ⟨(h.kind a).trans ha, (h.kind b).trans hb, e.imp ?_ fun ⟨hm, e⟩ => ?_⟩
    · rintro rfl
      exact (h.next a).symm
    · exact ⟨(h.mark a).trans hm, e ▸ (h.boundaryMate a).symm⟩
  · rintro a v ⟨ha, hv, rfl | ⟨hm, rfl⟩⟩
    · exact ⟨_, (h.next a).symm, (h.kind a).symm.trans ha,
        by rwa [← h.kind, ← h.next], Or.inl rfl⟩
    · exact ⟨_, (h.boundaryMate a).symm, (h.kind a).symm.trans ha,
        by rwa [← h.kind, ← h.boundaryMate], Or.inr ⟨(h.mark a).symm.trans hm, rfl⟩⟩
  · rintro u b ⟨hu, hb, e | ⟨hm, e⟩⟩
    · obtain rfl : f (X.next.symm b) = u := by
        apply U.next.injective
        rw [h.next, Equiv.apply_symm_apply, e]
      exact ⟨_, rfl, (h.kind _).symm.trans hu, (h.kind b).symm.trans hb,
        Or.inl (X.next.apply_symm_apply b).symm⟩
    · obtain rfl : f (X.boundaryMate b) = u := by
        rw [← h.boundaryMate, e, boundaryMate_boundaryMate]
      exact ⟨_, rfl, (h.kind _).symm.trans hu, (h.kind b).symm.trans hb,
        Or.inr ⟨(h.mark _).symm.trans hm, (boundaryMate_boundaryMate b).symm⟩⟩

/-- The vertex of a dart of the part holds darts of the part only. -/
theorem exists_eq_of_vertexSetoid {i : Fin X.size} {e : Fin U.size}
    (hv : U.vertexSetoid (f i) e) : ∃ j, f j = e := by
  have key : ∀ (g : Perm (Fin U.size)) (g' : Perm (Fin X.size)), (∀ x, g (f x) = f (g' x)) →
      ∀ v, (∃ j, f j = v) ↔ ∃ j, f j = g v := by
    refine fun g g' hg v => ⟨fun ⟨j, hj⟩ => ⟨g' j, hj ▸ (hg j).symm⟩, fun ⟨j, hj⟩ =>
      ⟨g'.symm j, g.injective ?_⟩⟩
    rw [hg, Equiv.apply_symm_apply, hj]
  suffices ∀ a b, U.vertexSetoid a b → ((∃ j, f j = a) ↔ ∃ j, f j = b) from
    (this _ _ hv).1 ⟨i, rfl⟩
  intro a b hab
  induction hab with
  | rel a b hab =>
    rcases hab with rfl | ⟨-, rfl⟩
    · exact key _ _ h.rot a
    · exact (key _ _ h.glue a).trans (key _ _ h.next _)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The degrees of the marks correspond along a part map. -/
theorem markDegree_eq (i : Fin X.size) : U.markDegree (f i) = X.markDegree i := by
  rw [PatternedComplex.markDegree, PatternedComplex.markDegree,
    ← Set.ncard_image_of_injective _ h.injective]
  congr 1
  ext e
  constructor
  · rintro ⟨hk, hm, hv⟩
    obtain ⟨j, rfl⟩ := h.exists_eq_of_vertexSetoid hv
    exact ⟨j, ⟨(h.kind j).symm.trans hk, (h.mark j).symm.trans hm,
      (h.vertexSetoid_iff i j).1 hv⟩, rfl⟩
  · rintro ⟨j, ⟨hk, hm, hv⟩, rfl⟩
    exact ⟨(h.kind j).trans hk, (h.mark j).trans hm, (h.vertexSetoid_iff i j).2 hv⟩

/-- **A cap read in a larger complex**: the chain, the covered faces, what is beside a mark
between the two ends and the branches of the marks are given in it, the Euler characteristic of
the lakes in the part. -/
theorem isCap_of_beside (hsep : U.HasSeparateCaps) (hreg : U.HasRegularVertices)
    {out : List (Fin X.size)} {lakes : Fin 3}
    (hch : U.IsOuterChain (out.map f) (decide (lakes = 0)))
    (hends : ∀ a ∈ (out.map f).head?, ∀ o ∈ out.map f,
      U.faceSetoid (U.boundaryMate a) (U.boundaryMate o) ∧
        U.faceSetoid (U.boundaryMate (U.next (U.next a))) (U.boundaryMate (U.next (U.next o))))
    (hcover : ∀ a ∈ (out.map f).head?, ∀ z ∈ (out.map f).getLast?, ∀ d ∈ Set.range f,
      U.kind d = .lake → ∃ x ∈ U.capFaces a z lakes, U.faceSetoid x d)
    (hone : lakes = 1 → ∀ a ∈ (out.map f).head?, ∀ z ∈ (out.map f).getLast?,
      U.faceSetoid (U.boundaryMate (U.next a)) (U.boundaryMate (U.next (U.next (U.next z)))))
    (hbeside : ∀ a ∈ (out.map f).head?, ∀ z ∈ (out.map f).getLast?, ∀ d, U.mark d = true →
      U.faceSetoid (U.boundaryMate a) d →
      U.faceSetoid (U.boundaryMate (U.next (U.next a))) (U.boundaryMate d) →
        ∃ x, (x = d ∨ x = U.boundaryMate d) ∧ (U.faceSetoid a x ∨
          (lakes ≠ 0 ∧ (U.faceSetoid (U.boundaryMate (U.next a)) x ∨
            U.faceSetoid (U.boundaryMate (U.next (U.next (U.next z)))) x))))
    (hsphere : X.lakeEuler = 2)
    (hdeg : ∀ d ∈ Set.range f, U.kind d = .lake → U.markDegree d ∈ ({0, 2, 3} : Finset ℕ))
    (hbranch :
      {d | d ∈ Set.range f ∧ U.kind d = .lake ∧ U.mark d = true ∧ U.markDegree d = 3}.ncard =
        (![0, 12, 18] : Fin 3 → ℕ) lakes) :
    X.IsCap out lakes := by
  have hhead : ∀ a ∈ out.head?, f a ∈ (out.map f).head? := fun a ha => by
    simp [Option.mem_def.1 ha]
  have hlast : ∀ z ∈ out.getLast?, f z ∈ (out.map f).getLast? := fun z hz => by
    simp [Option.mem_def.1 hz]
  have hfaces : ∀ a z, U.capFaces (f a) (f z) lakes = (X.capFaces a z lakes).map f := fun a z => by
    fin_cases lakes <;> simp [capFaces, h.next, h.boundaryMate, -next_apply]
  refine PatternedComplex.isCap_of_covered (h.hasSeparateCaps hsep) (h.hasRegularVertices hreg)
    (h.isOuterChain hch) (fun a ha o ho => ?_) (fun a ha z hz d hd => ?_)
    (fun e a ha z hz => ?_) (fun a ha z hz d hm hn hf => ?_) hsphere (fun d hd => ?_) ?_
  · have := hends (f a) (hhead a ha) (f o) (List.mem_map_of_mem ho)
    simpa only [h.next, h.boundaryMate, h.faceSetoid_iff] using this
  · obtain ⟨x, hx, hxd⟩ := hcover _ (hhead a ha) _ (hlast z hz) (f d) ⟨d, rfl⟩
      ((h.kind d).trans hd)
    rw [hfaces, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, (h.faceSetoid_iff y d).1 hxd⟩
  · have := hone e _ (hhead a ha) _ (hlast z hz)
    simpa only [h.next, h.boundaryMate, h.faceSetoid_iff] using this
  · obtain ⟨x, hx, he⟩ := hbeside _ (hhead a ha) _ (hlast z hz) (f d) ((h.mark d).trans hm)
      (by simpa only [h.boundaryMate, h.faceSetoid_iff] using hn)
      (by simpa only [h.next, h.boundaryMate, h.faceSetoid_iff] using hf)
    rcases hx with rfl | rfl
    · exact ⟨d, Or.inl rfl, by simpa only [h.next, h.boundaryMate, h.faceSetoid_iff] using he⟩
    · exact ⟨_, Or.inr rfl, by simpa only [h.next, h.boundaryMate, h.faceSetoid_iff] using he⟩
  · rw [← h.markDegree_eq]
    exact hdeg _ ⟨d, rfl⟩ ((h.kind d).trans hd)
  · rw [← hbranch, ← Set.ncard_image_of_injective _ h.injective]
    congr 1
    ext e
    constructor
    · rintro ⟨j, ⟨hk, hm, h3⟩, rfl⟩
      exact ⟨⟨j, rfl⟩, (h.kind j).trans hk, (h.mark j).trans hm, (h.markDegree_eq j).trans h3⟩
    · rintro ⟨⟨j, rfl⟩, hk, hm, h3⟩
      exact ⟨j, ⟨(h.kind j).symm.trans hk, (h.mark j).symm.trans hm,
        (h.markDegree_eq j).symm.trans h3⟩, rfl⟩

/-- **A cap read from the far end**: it is enough that this end is beside the chain and the sides
only. -/
theorem isCap_of_covered (hsep : U.HasSeparateCaps) (hreg : U.HasRegularVertices)
    {out : List (Fin X.size)} {lakes : Fin 3}
    (hch : U.IsOuterChain (out.map f) (decide (lakes = 0)))
    (hends : ∀ a ∈ (out.map f).head?, ∀ o ∈ out.map f,
      U.faceSetoid (U.boundaryMate a) (U.boundaryMate o) ∧
        U.faceSetoid (U.boundaryMate (U.next (U.next a))) (U.boundaryMate (U.next (U.next o))))
    (hcover : ∀ a ∈ (out.map f).head?, ∀ z ∈ (out.map f).getLast?, ∀ d ∈ Set.range f,
      U.kind d = .lake → ∃ x ∈ U.capFaces a z lakes, U.faceSetoid x d)
    (hone : lakes = 1 → ∀ a ∈ (out.map f).head?, ∀ z ∈ (out.map f).getLast?,
      U.faceSetoid (U.boundaryMate (U.next a)) (U.boundaryMate (U.next (U.next (U.next z)))))
    (hfar : ∀ a ∈ (out.map f).head?, ∀ z ∈ (out.map f).getLast?, ∀ d, U.mark d = true →
      U.faceSetoid (U.boundaryMate (U.next (U.next a))) d → U.faceSetoid a (U.boundaryMate d) ∨
        (lakes ≠ 0 ∧ (U.faceSetoid (U.boundaryMate (U.next a)) (U.boundaryMate d) ∨
          U.faceSetoid (U.boundaryMate (U.next (U.next (U.next z)))) (U.boundaryMate d))))
    (hsphere : X.lakeEuler = 2)
    (hdeg : ∀ d ∈ Set.range f, U.kind d = .lake → U.markDegree d ∈ ({0, 2, 3} : Finset ℕ))
    (hbranch :
      {d | d ∈ Set.range f ∧ U.kind d = .lake ∧ U.mark d = true ∧ U.markDegree d = 3}.ncard =
        (![0, 12, 18] : Fin 3 → ℕ) lakes) :
    X.IsCap out lakes :=
  h.isCap_of_beside hsep hreg hch hends hcover hone
    (fun a ha z hz d hm _ hf => ⟨d, Or.inl rfl, by
      have := hfar a ha z hz (U.boundaryMate d) ((U.mark_boundaryMate d).trans hm) hf
      rwa [boundaryMate_boundaryMate] at this⟩)
    hsphere hdeg hbranch

end NormalSurfaces.Knottedness.PatternedComplex.IsPartMap
