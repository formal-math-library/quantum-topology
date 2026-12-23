/-
Properties of the core curves shared by the links of every skein triple, in terms of the class
modulo 2.
-/
import Canon.Lemmas.Skein.LinkingSign.Engine
import Canon.Lemmas.Skein.LinkingSign.CharacterValues
import Canon.Lemmas.Skein.LinkingSign.CoreEngine

/-!
# Shared properties and the class modulo 2

A property of framed links in a connected oriented three-manifold which does not depend on the
framing, is invariant under isotopy, is shared by the three links of every skein triple and is not
affected by a trivial component depends only on the class of the link modulo 2
(`Skein.FramedLink.iff_of_modTwoClass_eq`).  If moreover the empty link has the property, then so
has every framed link of class `1`, every link which is null-homologous modulo 2
(`Skein.FramedLink.of_modTwoClass_eq_one`).

This is `Skein.FramedLink.iff_of_forall_isFraming` with the hypothesis on the core classes
expressed through `Skein.FramedLink.modTwoClass`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace FramedLink

/-- **A property shared by the links of every skein triple depends only on the class modulo
two.**  Let `M` be a connected oriented three-manifold and `P` a property of framed links in `M`
such that isotopic links both have `P` or both fail it, and likewise two framings of the same
curves, the three links of a skein triple, and a link and its union with a trivial framed knot.  Then
two framed links with the same class modulo 2 both have `P` or both fail it. -/
theorem iff_of_modTwoClass_eq [T2Space M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (x : M)
    (P : FramedLink I M → Prop)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → (P L ↔ P L'))
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      (P Lp ↔ P L0) ∧ (P Lp ↔ P Li))
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → (P L ↔ P L'))
    (hframe : ∀ {n : ℕ} {c : Fin n → ℝ → M} {L L' : FramedLink I M}, Homotopy.IsFraming I L c →
      Homotopy.IsFraming I L' c → (P L ↔ P L'))
    {L L' : FramedLink I M} (h : L.modTwoClass x = L'.modTwoClass x) : P L ↔ P L' := by
  obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop x
  obtain ⟨n', c', γ', hc', hγ'⟩ := L'.exists_hasCores_forall_representsLoop x
  refine iff_of_forall_isFraming o hE x P hiso hskein htriv hframe (hc.hasCoreClasses hγ)
    (hc'.hasCoreClasses hγ') fun α => ?_
  have key : ∀ {k : ℕ} (δ : Fin k → FundamentalGroup M x),
      ((Finset.univ.val.map δ).map α).prod = ∏ i, α (δ i) := fun δ => by
    rw [Multiset.map_map]
    rfl
  rw [key, key, ← hc.characterValue_eq hγ α, ← hc'.characterValue_eq hγ' α]
  exact modTwoClass_eq_iff.1 h α

/-- **A shared property of the empty link holds for every link which is null-homologous modulo
two.**  Let `M` be a connected oriented three-manifold and `P` a property of framed links in `M`
which does not depend on the framing, is invariant under isotopy, shared by the three links of every
skein triple and by a link and its union with a trivial framed knot.  If the empty link has `P`, then
every framed link of class `1` modulo 2 has `P`. -/
theorem of_modTwoClass_eq_one [T2Space M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (x : M)
    (P : FramedLink I M → Prop)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → (P L ↔ P L'))
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      (P Lp ↔ P L0) ∧ (P Lp ↔ P Li))
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → (P L ↔ P L'))
    (hframe : ∀ {n : ℕ} {c : Fin n → ℝ → M} {L L' : FramedLink I M}, Homotopy.IsFraming I L c →
      Homotopy.IsFraming I L' c → (P L ↔ P L'))
    (hempty : P ∅) {L : FramedLink I M} (h : L.modTwoClass x = 1) : P L :=
  (iff_of_modTwoClass_eq o hE x P hiso hskein htriv hframe
    (h.trans (modTwoClass_empty x).symm)).2 hempty

end FramedLink

end Skein
