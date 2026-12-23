import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.NonNull
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Induced
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.UpToFactor

/-!
# Maps over a window's disc that differ by a factor

Two equivalences of a replacement whose first inside has a generator to itself differ by a
non-zero factor up to null maps, and so do two maps that are not null of the degree of a generator
between its two insides. Maps that do so induce one class up to non-zero factors.

## Main results

* `InnerTangle.exists_smul_sub_of_equivalences`;
* `InnerTangle.exists_smul_sub_of_not_null`;
* `DiagramMatching.Induces.upToFactor_eq`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {n : ℕ} {p : ZMod 2} {q : ℤ}
  {f f' : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

namespace DiagramMatching

/-- Chain maps that differ by a non-zero factor up to null maps induce one class. -/
theorem Induces.upToFactor_eq {φ φ' : GradedMap n D D'} (hφ : L.Induces n q f φ)
    (hφ' : L.Induces n q f' φ') (hf : L.IsChainMap n p q f) (hf' : L.IsChainMap n p q f')
    (hp : resolutionParity D + p = resolutionParity D') {r : ℚ} (hr : r ≠ 0)
    (h : L.IsNullHomotopic n p q (f' - r • f)) : φ.upToFactor = φ'.upToFactor :=
  GradedMap.upToFactor_eq_iff.2
    ⟨r, hr, (hφ'.congr hf' (hf.smul r) h hp).eq (hφ.smul r) (hf.smul r) hp⟩

end DiagramMatching

namespace InnerTangle

variable {b : ℕ} {T T' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'}
  (I : InnerTangle L ν ν') [IsEmpty ν.MarklessCircle]

include I in
/-- Two equivalences of a replacement whose first inside has a generator to itself differ by a
non-zero factor up to null maps. -/
theorem exists_smul_sub_of_equivalences (hG : HasGenerator n T T 0)
    (hf : L.IsHomotopyEquivalence n p f) (hf' : L.IsHomotopyEquivalence n p f') :
    ∃ r : ℚ, r ≠ 0 ∧ L.IsNullHomotopic n p 0 (f' - r • f) := by
  obtain ⟨g, hg, -⟩ := hf.exists_symm
  let φ : L.marking'.Chain →ₗ[ℚ] L.marking.Chain := g
  have hp : p + p = ((0 : ℤ) : ZMod 2) + T.numCrossings + T.numCrossings := by
    rw [CharTwo.add_self_eq_zero, Int.cast_zero, zero_add, CharTwo.add_self_eq_zero]
  have hq : (1 - (n : ℤ)) * 0 = 0 := mul_zero _
  -- both composites with the inverse are equivalences of the inside with itself
  have hs : L.source.IsHomotopyEquivalence n (p + p) (φ ∘ₗ f) := hg.comp (L := L) rfl hf
  have hs' : L.source.IsHomotopyEquivalence n (p + p) (φ ∘ₗ f') := hg.comp (L := L) rfl hf'
  have hn := I.self.not_isNullHomotopic_of_isHomotopyEquivalence hG hs
  have hn' := I.self.not_isNullHomotopic_of_isHomotopyEquivalence hG hs'
  obtain ⟨r, hr⟩ := I.self.exists_smul_sub_isNullHomotopic hG
    (f := φ ∘ₗ f) (f' := φ ∘ₗ f') (by rw [← hp, hq]; exact hs.1) (by rw [← hp, hq]; exact hn)
    (by rw [← hp, hq]; exact hs'.1)
  rw [← hp, hq] at hr
  have hr0 : r ≠ 0 := fun h => hn' <| by
    have e : φ ∘ₗ f' - r • φ ∘ₗ f = φ ∘ₗ f' :=
      LinearMap.ext fun v => by simp [h]
    exact Eq.mp (congrArg (L.source.IsNullHomotopic n (p + p) 0) e) hr
  refine ⟨r, hr0, ?_⟩
  have hcm : L.IsChainMap n p 0 (f' - r • f) := by
    rw [show f' - r • f = f' + (-r) • f by module]
    exact hf'.1.add (hf.1.smul _)
  have hne : ∀ {α β : Type} (σ : α ≃. β) x y, y ∈ σ x → σ.symm y ≠ none := fun σ x y h => by
    rw [(PEquiv.mem_iff_mem σ).2 h]
    exact Option.some_ne_none _
  refine DiagramMatching.IsNullHomotopic.of_equivalence_comp (L' := L.symm) rfl
    (hne L.crossings) (hne L.marks) (hne L.arcs)
    hg hcm ?_
  have e : φ ∘ₗ (f' - r • f) = φ ∘ₗ f' - r • (φ ∘ₗ f) := by
    rw [LinearMap.comp_sub, LinearMap.comp_smul]
  exact Eq.mp (congrArg (L.source.IsNullHomotopic n (p + p) 0) e.symm) hr

include I in
/-- Two maps that are not null, of the degree of a generator between the insides, differ by a
non-zero factor up to null maps. -/
theorem exists_smul_sub_of_not_null [IsEmpty ν'.MarklessCircle] {χ : ℤ}
    (hG : HasGenerator n T T' χ) (hp : p = (χ : ZMod 2) + T.numCrossings + T'.numCrossings)
    (hq : q = (1 - n) * χ) (hf : L.IsChainMap n p q f) (hn : ¬ L.IsNullHomotopic n p q f)
    (hf' : L.IsChainMap n p q f') (hn' : ¬ L.IsNullHomotopic n p q f') :
    ∃ r : ℚ, r ≠ 0 ∧ L.IsNullHomotopic n p q (f' - r • f) := by
  subst hp hq
  obtain ⟨r, hr⟩ := I.exists_smul_sub_isNullHomotopic hG hf hn hf'
  refine ⟨r, fun h => hn' ?_, hr⟩
  rwa [show f' - r • f = f' from LinearMap.ext fun v => by simp [h]] at hr

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
