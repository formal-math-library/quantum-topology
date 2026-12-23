import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LocalMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleMaps.IsMap

/-!
# Maps of cobordisms of tangle diagrams up to homotopy and sign

A map placed into a bigger link diagram sees it up to homotopy and sign only, so being a map of a
cobordism of tangle diagrams depends on the map up to homotopy and sign only.

## Main results

* `Canon.DrawnTangle.Insertion.toKobUpToSign_map_congr`, `Canon.TangleCobordism.IsMap.congr`.
-/

noncomputable section

open CategoryTheory

namespace Canon

open BarNatan

variable {X Y X₀ Y₀ : DrawnDiagram} {c c' : ℝ × ℝ} {r r' : ℝ} {b : ℕ} {W W' : DrawnTangle b}

/-- Maps homotopic up to sign are placed to maps equal up to homotopy and sign. -/
theorem DrawnTangle.Insertion.toKobUpToSign_map_congr {Z Z' : DrawnTangle 0}
    (I : DrawnTangle.Insertion X Y c c' r r' W W' Z Z') {f g : W.MapTo W'}
    (h : Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g))) :
    (toKobUpToSign ℤ).map (I.map f) = (toKobUpToSign ℤ).map (I.map g) :=
  I.cut.toKobUpToSign_map_congr I.cut' _ _ fun i => by
    refine Fin.cases ?_ (fun x => ?_) i
    · exact h
    · exact .inl ⟨Homotopy.refl _⟩

/-- A map homotopic up to sign to a map of a cobordism is one of it. -/
theorem TangleCobordism.IsMap.congr {C : TangleCobordism X₀ Y₀ c r W W'} {f g : W.MapTo W'}
    (hf : C.IsMap f) (h : Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g))) : C.IsMap g :=
  fun X Y S hS hmem hframe c' r' I hin S' hS' J φ hφ =>
    (I.toKobUpToSign_map_congr h).symm.trans
      (hf X Y S hS hmem hframe c' r' I hin S' hS' J φ hφ)

end Canon

end
