/-
The small vertices of faces that are not folded.
-/
import Canon.Lemmas.QuantumTrace.SLn.CornerMatrix
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces

/-!
# Small vertices of embedded faces

A face whose sides lie on three edges carries its small vertices injectively; when no two sides
are glued the small vertices of all faces are different
(`Surface.IdealTriangulation.smallVertex_eq_iff_of_injective`).
-/

noncomputable section

namespace Surface

variable {n : ℕ}

/-- A small vertex is determined by its point. -/
theorem SmallVertex.point_injective : Function.Injective (SmallVertex.point (n := n)) := by
  intro b c h
  refine Subtype.ext (funext fun k => Fin.ext ?_)
  have hn : (n : ℝ) ≠ 0 := by
    have := (b.1 k).2
    exact_mod_cast (by omega : n ≠ 0)
  have := congrFun (congrArg Subtype.val h) k
  simp only [SmallVertex.point, div_left_inj' hn] at this
  exact_mod_cast this

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- An unfolded face carries its small vertices injectively. -/
theorem smallVertex_injective {f : F} (h : Function.Injective (T.side f)) :
    Function.Injective (T.smallVertex (n := n) f) := fun _ _ hbc =>
  SmallVertex.point_injective ((T.faceMap_injective_iff f).2 h (congrArg Subtype.val hbc))

/-- When no two sides are glued, different faces have different small vertices. -/
theorem smallVertex_eq_iff_of_injective
    (hinj : Function.Injective fun p : F × Fin 3 => T.side p.1 p.2) {f g : F}
    {b c : SmallVertex n} : T.smallVertex f b = T.smallVertex g c ↔ f = g ∧ b = c := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  obtain ⟨hf, hx⟩ := (faceMap_eq_faceMap_iff_of_injective hinj).1 (congrArg Subtype.val h)
  exact ⟨hf, SmallVertex.point_injective hx⟩

end IdealTriangulation

end Surface
