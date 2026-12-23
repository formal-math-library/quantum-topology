/-
The zigzags of the splitting and the inclusions into the stable spectrum.
-/
import Canon.Lemmas.SymmetryType.StableSpanInclusion

/-!
# The zigzags of the splitting factor the inclusions

In the Borel homotopy category the zigzag `Ω^σ (Σ^{n+k-1} MTH_{n+k-1}[1]) ← B → Σ^{n+k} MTH_{n+k}^β`
of the splitting is a map, and `MTH^β` is equivalent to `Ω^σ (MTH[1])`. One equivalence turns all
the maps, followed by the maps to `MTH^β`, into the inclusions `Σ^{n+k-1} MTH_{n+k-1} → MTH`: this
is the sequence (8.1) of Freed–Hopkins in every dimension.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.exists_iso_span_comp`.
-/

open CategoryTheory

noncomputable section

/-- A zigzag followed by the inverse of a second zigzag is the map that joins them. -/
private theorem CategoryTheory.Functor.zigzag_comp_eq {C C' : Type*} [Category C] [Category C']
    (Q : C ⥤ C') {b b' x x' y y' : C} {f : b ⟶ x} {g : b ⟶ y} {f' : b' ⟶ x'} {g' : b' ⟶ y'}
    {u : x ⟶ x'} {c : b ⟶ b'} {v : y ⟶ y'} (h₁ : f ≫ u = c ≫ f') (h₂ : c ≫ g' = g ≫ v)
    (p : Q.obj b ≅ Q.obj y) (i : Q.obj b' ≅ Q.obj x') (hp : p.hom = Q.map g)
    (hi : i.hom = Q.map f') :
    p.inv ≫ Q.map f ≫ Q.map u ≫ i.inv ≫ Q.map g' = Q.map v := by
  rw [Iso.inv_comp_eq, hp, ← Q.map_comp, ← h₂, ← Q.map_comp_assoc, h₁, Q.map_comp_assoc, ← hi,
    Iso.hom_inv_id_assoc, Q.map_comp]

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

open GSpectrum (toBorelHomotopyCategory)

/-- **The spans are the first maps of the stabilization sequences.** The right leg of each span is
invertible up to homotopy, and `MTH^β` is equivalent to `Ω^σ (MTH[1])` in such a way that the span
of each dimension, followed by the map to `MTH^β`, is the inclusion `Σ^{n+k-1} MTH_{n+k-1} → MTH`
under `Ω^σ` and the shift. -/
theorem exists_iso_span_comp :
    ∃ (e : (toBorelHomotopyCategory ℤˣ).obj T.equivariantMadsenTillmann ≅
          (toBorelHomotopyCategory ℤˣ).obj
            (GSpectrum.signLoopFunctor.obj T.madsenTillmann.shiftOne))
      (p : ∀ k, (toBorelHomotopyCategory ℤˣ).obj (L.span k).boundary ≅
        (toBorelHomotopyCategory ℤˣ).obj
          (GSpectrum.signLoopFunctor.obj (T.lowerSpectrum k).shiftOne)),
      ∀ k, (p k).hom = (toBorelHomotopyCategory ℤˣ).map (L.span k).proj ∧
        (p k).inv ≫ (toBorelHomotopyCategory ℤˣ).map (L.span k).incl ≫
            (toBorelHomotopyCategory ℤˣ).map (T.toEquivariantMadsenTillmann k) ≫ e.hom =
          (toBorelHomotopyCategory ℤˣ).map (GSpectrum.signLoopFunctor.map
            (SequentialSpectrum.shiftOneMap (T.lowerToStable k))) := by
  let i := Localization.Construction.wIso _ L.borelWeakEquivalences_stableSpan_incl
  let s := Localization.Construction.wIso _ L.borelWeakEquivalences_stableSpan_proj
  let p k := Localization.Construction.wIso _ (L.borelWeakEquivalences_span_proj k)
  let c k := GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) k
  have h₁ k : (L.span k).incl ≫ T.toEquivariantMadsenTillmann k = c k ≫ L.stableSpan.incl :=
    GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun _ _ => rfl)
  have h₂ k : c k ≫ L.stableSpan.proj = (L.span k).proj ≫ GSpectrum.signLoopFunctor.map
      (SequentialSpectrum.shiftOneMap (T.lowerToStable k)) :=
    GSpectrum.colimitIncl_desc _ _ _ L.spanMap_proj_lowerToStable k
  exact ⟨i.symm ≪≫ s, p, fun k => ⟨rfl,
    (toBorelHomotopyCategory ℤˣ).zigzag_comp_eq (h₁ k) (h₂ k) (p k) i rfl rfl⟩⟩

end SymmetryType.Stabilization.ReflectionLift
