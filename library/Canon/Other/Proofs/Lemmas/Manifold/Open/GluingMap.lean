import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing

/-!
# Maps out of glued manifolds

Two maps out of the pieces that agree along the gluing map give a map out of the glued manifold,
smooth if they are. The glued manifold is second countable if the pieces are.

## Main definitions

* `Canon.OpenGluing.desc`: the map out of the glued manifold.
-/

noncomputable section

open Function Set Topology
open scoped Manifold ContDiff

namespace Canon.OpenGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {Φ : PartialDiffeomorph I I B A ∞} {P : Type*} {f : A → P} {g : B → P}

variable (Φ) in
/-- The map out of the glued manifold given by maps out of the pieces. -/
def desc (f : A → P) (g : B → P) : OpenGluing Φ → P := Sum.elim f fun b => g b.1

/-- The descended map extends the one out of the first piece. -/
@[simp] theorem desc_left (f : A → P) (g : B → P) (a : A) : desc Φ f g (left Φ a) = f a := rfl

/-- The descended map extends the one out of the second piece when the two agree along the gluing
map. -/
theorem desc_right (h : ∀ b ∈ Φ.source, g b = f (Φ b)) (b : B) :
    desc Φ f g (right Φ b) = g b := by
  by_cases hb : b ∈ Φ.source
  · rw [right_of_mem hb, desc_left, h b hb]
  · rw [right_of_notMem hb]
    rfl

variable [IsManifold I ∞ A] [IsManifold I ∞ B]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]

/-- The descended map is smooth if the two maps are. -/
theorem contMDiff_desc (h : ∀ b ∈ Φ.source, g b = f (Φ b)) (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff I J ∞ g) : ContMDiff I J ∞ (desc Φ f g) := fun x => by
  obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := exists_left_or_right x
  · exact (isLocalDiffeomorph_left a).contMDiffAt_comp_iff_o.1 (hf a)
  · refine (isLocalDiffeomorph_right b).contMDiffAt_comp_iff_o.1 ?_
    rw [show desc Φ f g ∘ right Φ = g from funext (desc_right h)]
    exact hg b

omit [IsManifold I ∞ A] [IsManifold I ∞ B] in
/-- The glued space is second countable if the pieces are. -/
theorem secondCountableTopology [SecondCountableTopology A] [SecondCountableTopology B] :
    SecondCountableTopology (OpenGluing Φ) :=
  ((IsOpenQuotientMap.mk surjective_proj continuous_coinduced_rng isOpenMap_proj).isQuotientMap
    ).secondCountableTopology isOpenMap_proj

end Canon.OpenGluing

end
