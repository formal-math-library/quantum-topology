/-
Generators of the stalks from orientations of the nonempty pieces.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorSystem

/-!
# Generators from oriented pieces

Only the nonempty pieces need to be clean and oriented: on an empty piece nothing is asked of the
degree, so it may be read with no common tangents and the zero form.

## Main results

* `FarTopology.SkeinFloer.nonempty_stalkGenerators_of_nonempty_pieces`.
-/

open CategoryTheory TopologicalSpace Opposite TopCat.Sheaf.Microlocal Set

noncomputable section

namespace FarTopology.SkeinFloer

variable (K : Type) [Field K] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {L : PairData V} {ι : Type} {Z : ι → Opens L.intersection}

/-- **Clean oriented nonempty pieces give a natural system of generators.** -/
theorem nonempty_stalkGenerators_of_nonempty_pieces
    (hd : Pairwise fun a b => Disjoint (Z a) (Z b)) {kk : ι → ℕ}
    (hclean : ∀ i, ∀ x ∈ Z i, IsCleanAt L (kk i) x.1)
    (hν : ∀ i, (Z i : Set L.intersection).Nonempty → ∃ (m : ℕ)
      (e : Fin L.halfDim ≃ Fin m ⊕ Fin (kk i)) (ν : V → V [⋀^Fin (kk i)]→ₗ[ℂ] ℂ),
      IsOrientingForm L e (Subtype.val '' (Z i : Set L.intersection)) ν)
    (hpull : ∀ (m k : ℕ) (e : Fin L.halfDim ≃ Fin m ⊕ Fin k) (ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ)
      (c' c : ChartFamily L) (g : ChartFamily.Hom c' c) (z : c'.crit)
      (D : OrientedDatum c e ν (g.critMap z)),
      stalkHomologyMap (g.vanishingCyclesPullback K) z (-(k : ℤ)) (D.element K) =
        (D.pullback g).element K) :
    Nonempty (StalkGenerators L K Z fun i => -(kk i : ℤ)) := by
  classical
  let kk' : ι → ℕ := fun i => if (Z i : Set L.intersection).Nonempty then kk i else 0
  have hkk : ∀ {x : L.intersection} {i : ι}, x ∈ Z i → kk' i = kk i := fun hx => if_pos ⟨_, hx⟩
  have hall : ∀ i, ∃ (m : ℕ) (e : Fin L.halfDim ≃ Fin m ⊕ Fin (kk' i))
      (ν : V → V [⋀^Fin (kk' i)]→ₗ[ℂ] ℂ),
      IsOrientingForm L e (Subtype.val '' (Z i : Set L.intersection)) ν := by
    intro i
    by_cases hne : (Z i : Set L.intersection).Nonempty
    · rw [show kk' i = kk i from if_pos hne]
      exact hν i hne
    · rw [show kk' i = 0 from if_neg hne, not_nonempty_iff_eq_empty.1 hne, image_empty]
      exact ⟨L.halfDim, (Equiv.sumEmpty _ _).symm, fun _ => 0,
        ⟨by simp [empty_prod], fun x hx => hx.elim⟩⟩
  choose m e ν hνall using hall
  obtain ⟨G⟩ := nonempty_stalkGenerators_of_pullback K hd
    (fun i x hx => by rw [hkk hx]; exact hclean i x hx) e ν hνall
    (fun c' c g i z D => hpull _ _ _ _ c' c g z D)
  have hd' : ∀ {c : ChartFamily L} {z : c.crit} {i : ι}, c.toIntersection z ∈ Z i →
      -(kk' i : ℤ) = -(kk i : ℤ) := fun hx => by rw [hkk hx]
  exact ⟨⟨G.gen, fun c z i j hi hj => G.isZero c z i j hi fun h => hj (h.trans (hd' hi)),
    fun c z i hi => hd' hi ▸ G.bijective c z i hi,
    fun c z i hi => hd' hi ▸ G.exists_section c z i hi,
    fun c' c g z i hi => hd' hi ▸ G.natural c' c g z i hi⟩⟩

end FarTopology.SkeinFloer

end
