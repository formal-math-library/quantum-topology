/-
Homeomorphisms of intervals act on cylinders and collars with boundary conditions.
-/
import Canon.Lemmas.StatementNotions.OneBall.Ends
import Canon.StatementNotions.PLBoundaryConditions

/-!
# Homeomorphisms of intervals and boundary conditions

An increasing homeomorphism of intervals gives homeomorphisms of the cylinders and of the manifolds
with collars over them.  They preserve the pieces of the boundaries, and thus the boundary
conditions.

## Main results

* `PLBlob.Manifold.map_mem_boundaryConditions`, `PLBlob.BoundaryPart.map_rightHomeo_mem`,
  `PLBlob.BoundaryPart.map_leftHomeo_mem`.
-/

open CategoryTheory Set

noncomputable section

namespace PLBlob

variable {k n : ℕ} {J J' : OneBall} (f : J ⟶ J')

namespace OneBall

theorem eq_fst_iff (r : J.carrier) : r.1 = J.1.fst ↔ (f.1 r).1 = J'.1.fst := by
  have h : f.1 J.first = J'.first := map_first f
  exact (Subtype.ext_iff (a2 := J.first)).symm.trans
    ((EquivLike.injective f.1).eq_iff.symm.trans (h ▸ Subtype.ext_iff))

theorem eq_snd_iff (r : J.carrier) : r.1 = J.1.snd ↔ (f.1 r).1 = J'.1.snd := by
  have h : f.1 J.last = J'.last := map_last f
  exact (Subtype.ext_iff (a2 := J.last)).symm.trans
    ((EquivLike.injective f.1).eq_iff.symm.trans (h ▸ Subtype.ext_iff))

end OneBall

theorem heightHomeo_cons {N : ℕ} {I I' : Set ℝ} (f : PLHomeo I I') {t : I} {t' : I'} (h : f t = t')
    (x : Fin N → ℝ) : (heightHomeo N f ⟨Fin.cons t.1 x, t.2⟩).1 = Fin.cons t'.1 x := by
  subst h
  rfl

namespace Manifold

variable (Y : Manifold k)

theorem cylinderHomeo_id (J : OneBall) (q : Y.cylinder J) : Y.cylinderHomeo (𝟙 J) q = q :=
  Subtype.ext (Fin.cons_self_tail q.1)

theorem cylinderHomeo_comp_start : Y.cylinderHomeo f ∘ Y.cylinderStart J = Y.cylinderStart J' :=
  funext fun _ => Subtype.ext (heightHomeo_cons f.1 (OneBall.map_first f) _)

theorem cylinderHomeo_comp_end : Y.cylinderHomeo f ∘ Y.cylinderEnd J = Y.cylinderEnd J' :=
  funext fun _ => Subtype.ext (heightHomeo_cons f.1 (OneBall.map_last f) _)

theorem map_mem_boundaryConditions {S : SystemOfFields n} {b a : S.Field Y} {d : S.Field Y.bdry}
    {c} (hc : c ∈ S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J) (Y.cylinderSide J)
      b a d) :
    S.map (Y.cylinderHomeo f).boundary c ∈ S.boundaryConditions J' (Y.cylinderStart J')
      (Y.cylinderEnd J') (Y.cylinderSide J') b a d := by
  rw [← Y.cylinderHomeo_comp_start f, ← Y.cylinderHomeo_comp_end f]
  exact SystemOfFields.map_mem_boundaryConditions f (Y.cylinderHomeo f) rfl hc

end Manifold

namespace BoundaryPart

variable {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)

/-- The homeomorphism of manifolds with collars at the right. -/
def rightHomeo : (p.collar J J.1.fst (.inl rfl)).Homeo (p.collar J' J'.1.fst (.inl rfl)) :=
  p.collarHomeo f (.inl rfl) (.inl rfl) (OneBall.eq_fst_iff f)

/-- The homeomorphism of manifolds with collars at the left. -/
def leftHomeo : (p.collar J J.1.snd (.inr rfl)).Homeo (p.collar J' J'.1.snd (.inr rfl)) :=
  p.collarHomeo f (.inr rfl) (.inr rfl) (OneBall.eq_snd_iff f)

theorem rightHomeo_id (J : OneBall) (q) : p.rightHomeo (𝟙 J) q = q :=
  Subtype.ext (Fin.cons_self_tail q.1)

theorem leftHomeo_id (J : OneBall) (q) : p.leftHomeo (𝟙 J) q = q :=
  Subtype.ext (Fin.cons_self_tail q.1)

theorem rightHomeo_comp_rest :
    p.rightHomeo f ∘ p.collarRest J (.inl rfl) = p.collarRest J' (.inl rfl) :=
  funext fun _ => Subtype.ext (heightHomeo_cons f.1 (OneBall.map_first f) _)

theorem leftHomeo_comp_rest :
    p.leftHomeo f ∘ p.collarRest J (.inr rfl) = p.collarRest J' (.inr rfl) :=
  funext fun _ => Subtype.ext (heightHomeo_cons f.1 (OneBall.map_last f) _)

variable {S : SystemOfFields n} {r : S.Field p.rest} {a : S.Field Y} {d : S.Field Y.bdry}

theorem map_rightHomeo_mem {c} (hc : c ∈ S.boundaryConditions J (p.collarRest J (.inl rfl))
    (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J)
    (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) r a d) :
    S.map (p.rightHomeo f).boundary c ∈ S.boundaryConditions J' (p.collarRest J' (.inl rfl))
      (p.collarCylinder J' (.inl rfl) ∘ Y.cylinderEnd J')
      (p.collarCylinder J' (.inl rfl) ∘ Y.cylinderSide J') r a d := by
  rw [← p.rightHomeo_comp_rest f, ← Y.cylinderHomeo_comp_end f]
  exact SystemOfFields.map_mem_boundaryConditions f (p.rightHomeo f) rfl hc

theorem map_leftHomeo_mem {c} (hc : c ∈ S.boundaryConditions J (p.collarRest J (.inr rfl))
    (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J)
    (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) r a d) :
    S.map (p.leftHomeo f).boundary c ∈ S.boundaryConditions J' (p.collarRest J' (.inr rfl))
      (p.collarCylinder J' (.inr rfl) ∘ Y.cylinderStart J')
      (p.collarCylinder J' (.inr rfl) ∘ Y.cylinderSide J') r a d := by
  rw [← p.leftHomeo_comp_rest f, ← Y.cylinderHomeo_comp_start f]
  exact SystemOfFields.map_mem_boundaryConditions f (p.leftHomeo f) rfl hc

end BoundaryPart

end PLBlob

end
