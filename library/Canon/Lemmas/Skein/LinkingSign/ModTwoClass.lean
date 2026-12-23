/-
The class modulo 2 of a framed link.
-/
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.LinkingSign.CharacterValues

/-!
# The class modulo 2 of a framed link

Let `M` be a connected Hausdorff manifold with base point `x`.  The values of the characters
modulo 2 on a framed link and the class modulo 2 of a framed link are defined in
`Canon.Lemmas.Skein.LinkingSign.CharacterValues`.  Here we show that every class modulo 2 is its
own inverse, and that the values and the class are multiplicative for disjoint unions.

## Main results

* `Skein.ModTwoClass.mul_self`: every class modulo 2 is its own inverse.
* `Skein.FramedLink.characterValue_union`: the value of a character on a disjoint union is the
  product of its values on the two links.
* `Skein.FramedLink.modTwoClass_union`: the class modulo 2 of a disjoint union is the product of
  the classes of the two links.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Every class modulo 2 is its own inverse. -/
theorem ModTwoClass.mul_self {x : M} (v : ModTwoClass M x) : v * v = 1 := by
  apply Subtype.ext
  funext α
  exact Int.units_mul_self _

namespace FramedLink

variable [T2Space M] [ConnectedSpace M]

/-- The value of a character modulo 2 on the union of two disjoint framed links is the product
of its values on the two links. -/
theorem characterValue_union {L L' L'' : FramedLink I M} (hd : Disjoint (L : Set M) L')
    (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M)) (x : M)
    (α : FundamentalGroup M x →* ℤˣ) :
    L''.characterValue x α = L.characterValue x α * L'.characterValue x α := by
  obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop x
  obtain ⟨n', c', γ', hc', hγ'⟩ := L'.exists_hasCores_forall_representsLoop x
  have hγ'' : ∀ i, FundamentalGroup.RepresentsLoop (Fin.append γ γ' i) (Fin.append c c' i) := by
    intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]; exact hγ i
    | right j => rw [Fin.append_right, Fin.append_right]; exact hγ' j
  rw [(hc.append hc' hd hu).characterValue_eq hγ'' α, hc.characterValue_eq hγ α,
    hc'.characterValue_eq hγ' α, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The class modulo 2 of the union of two disjoint framed links is the product of their
classes. -/
theorem modTwoClass_union {L L' L'' : FramedLink I M} (hd : Disjoint (L : Set M) L')
    (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M)) (x : M) :
    L''.modTwoClass x = L.modTwoClass x * L'.modTwoClass x :=
  Subtype.ext (funext fun α => characterValue_union hd hu x α)

end FramedLink

end Skein
