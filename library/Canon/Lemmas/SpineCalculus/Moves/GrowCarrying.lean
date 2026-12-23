/-
Growing patches along carrying homeomorphisms.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Transport
import Canon.Lemmas.SpineCalculus.Moves.GrowStar

/-!
# Growing patches along carrying homeomorphisms

A carrying homeomorphism carries the star of a point to the star of its image, hence growing
patches to growing patches and the tetrahedra outside one star to those outside the other. The two
apexes of a growing patch are different points, so it can be flipped.

## Main results

* `SpineCalculus.IsGrowPatch.apex_ne`: the apexes differ.
* `SpineCalculus.LinkedTriangulation.Carrying.mem_vertexStar_iff`: stars are carried.
* `SpineCalculus.IsGrowPatch.mapPatch`: growing patches are carried.
-/

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.Flip QuantumHyperbolic

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- The apexes of a growing patch are different points. -/
theorem IsGrowPatch.apex_ne {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {v : M}
    {X : Patch T poles} (h : IsGrowPatch hT v X) (p p' : ↥poles) (hne : p ≠ p') :
    corner T hT.1 (X.tet p) (place p (X.order p) p') ≠
      corner T hT.1 (X.tet p') (place p' (X.order p') p) := by
  obtain rfl | rfl := eq_nearPole_or_farPole p <;> obtain rfl | rfl := eq_nearPole_or_farPole p'
  · exact absurd rfl hne
  · exact fun e => h.cornerPoint_ne _ (e.symm.trans h.cornerPoint_eq)
  · exact fun e => h.cornerPoint_ne _ (e.trans h.cornerPoint_eq)
  · exact absurd rfl hne

namespace LinkedTriangulation.Carrying

variable {f : M ≃ₜ M} {X Y : LinkedTriangulation M}

/-- A tetrahedron is in a star exactly when the carried one is in the star of the image. -/
theorem mem_vertexStar_iff (C : Carrying f X Y) (t : X.tri.Tet) (v : M) :
    C.tet t ∈ vertexStar Y.quasiRegular (f v) ↔ t ∈ vertexStar X.quasiRegular v := by
  rw [mem_vertexStar, mem_vertexStar, (C.vertex t).surjective.exists]
  exact exists_congr fun a => by rw [← C.apply_cornerPoint, f.injective.eq_iff]

/-- As many tetrahedra are outside a star as outside the star of the image. -/
theorem card_notMem_vertexStar (C : Carrying f X Y) (v : M) :
    Nat.card {t // t ∉ vertexStar Y.quasiRegular (f v)} =
      Nat.card {t // t ∉ vertexStar X.quasiRegular v} :=
  (Nat.card_congr (C.tet.subtypeEquiv fun t => (C.mem_vertexStar_iff t v).not.symm)).symm

/-- A growing patch is carried to a growing patch at the image. -/
theorem _root_.SpineCalculus.IsGrowPatch.mapPatch (C : Carrying f X Y) {v : M}
    {S : Patch X.tri poles} (h : IsGrowPatch X.quasiRegular v S) :
    IsGrowPatch Y.quasiRegular (f v) (C.mapPatch S) :=
  ⟨(C.mem_vertexStar_iff _ v).2 h.1, fun h' => h.2 ((C.mem_vertexStar_iff _ v).1 h')⟩

end LinkedTriangulation.Carrying

end SpineCalculus
