/-
Band families along a diffeotopy, in the vocabulary of the marked Reidemeister theorem.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Framed
import Canon.Lemmas.Skein.IsotopyExtension.Main
import Canon.Lemmas.Skein.IsotopyExtension.Stages

/-!
# Band families along a diffeotopy

The converse of the isotopy extension theorems of
`Canon/Lemmas/Skein/IsotopyExtension/Main.lean`, stated for the families of core systems of
period `2π` used in the proof of `Diagram.MarkedDiagram.ambientIsotopic_isRealization_iff`.

* `Diagram.MarkedDiagram.strips_eq`: the strips of the bands, written with an absolute value.
* `Diagram.MarkedDiagram.exists_isCoreFamily_of_diffeotopy`: the image of a family of bands
  under a diffeotopy is a family of bands, and the cores move through a family of core systems.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace MarkedDiagram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n : ℕ}

omit [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] in
/-- The strips of the bands are the parameters whose second coordinate has absolute value at
most one. -/
theorem strips_eq (n : ℕ) : strips n = {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1} :=
  Set.ext fun _ => abs_le.symm

/-- **Bands along a diffeotopy.**  The image of a family of bands under the time-one map of a
diffeotopy is a family of bands, and the cores move through a family of core systems. -/
theorem exists_isCoreFamily_of_diffeotopy {b : Fin n → ℝ × ℝ → M}
    (hb : Skein.IsTwistedBandFamily I b)
    (Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)) (h1 : ∀ q, (Φ q).1 = q.1) :
    Skein.IsTwistedBandFamily I (fun i q => (Φ (1, b i q)).2) ∧
      IsCoreFamily2π I fun u i s => (Φ (u, b i (s, 0))).2 :=
  ⟨hb.stage Φ h1 1, hb.isCoreFamily_stage Φ h1⟩

end MarkedDiagram

end Diagram
