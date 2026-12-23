/-
The values of links at one point of decorated space.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcModel
import Canon.Lemmas.Skein.RogerYang.Classical.BandProduct
import Canon.Lemmas.Skein.RogerYang.Classical.KnotInvariance
import Canon.Lemmas.Skein.RogerYang.Classical.UnionRelations
import Canon.Skein.RogerYang.Simple

/-!
# The values of links at one point

With a spin group and models of the ends, the product of the values of knots and arcs over the
bands of a link is invariant under isotopy, multiplicative on stacks, satisfies the four relations
and has the generalized traces as values of crossingless links, as soon as the values of arcs are
invariant, the crossing and puncture relations hold for products over bands, and single
crossingless bands have the generalized traces.

## Main results

* `Skein.RogerYang.Classical.exists_linkValue_of_models`.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Teichmuller Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {g n : ℕ}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

/-- **The values of links at one point of decorated space.**  A link of one band has the value
of that band, with crossings or without. -/
theorem exists_linkValue_of_models (x : DecoratedSpace ι)
    (hι : Surface.IsPuncturedSurface ι g n) (hιe : Topology.IsEmbedding ι)
    (hpA : IsFiniteAreaUniformization p)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hΓ : IsSpinGroup ι j N p Γ)
    (E : ∀ v, EndModel ι j N p Γ v (x.horocycleLength v : ℝ))
    (hare : ∀ β β' Ψ, IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β) →
      IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β') → IsRectReparam Ψ →
      (∀ q ∈ bandRect, β' (Ψ q) = β q) → arcBandValue E β = arcBandValue E β')
    (haiso : ∀ B : ℝ → ℝ × ℝ → Sbar × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => B q.1 q.2)
        (univ ×ˢ bandRect) →
      (∀ r ∈ Icc (0 : ℝ) 1, IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => B r)) →
      arcBandValue E (B 0) = arcBandValue E (B 1))
    (hcross : ∀ W : Link (range ι)ᶜ → ℂ,
      (∀ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
        (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam (range ι)ᶜ c a → L.1 = bandSystemSet c a →
          W L = (∏ i, knotValue ι j N p Γ (c i)) * ∏ k, arcBandValue E (a k)) →
      ∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB)
    (hpunct : ∀ W : Link (range ι)ᶜ → ℂ,
      (∀ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
        (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam (range ι)ᶜ c a → L.1 = bandSystemSet c a →
          W L = (∏ i, knotValue ι j N p Γ (c i)) * ∏ k, arcBandValue E (a k)) →
      ∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr)
    (hkval : ∀ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → ∀ i,
        knotValue ι j N p Γ (c i) = loopValue x fun s => (c i (s, 0)).1)
    (haval : ∀ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → ∀ k,
        arcBandValue E (a k) = arcValue x fun t => (a k (t, 0)).1) :
    ∃ W : Link (range ι)ᶜ → ℂ,
      (∀ L L', L.IsotopicB L' → W L = W L') ∧
      (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
      (∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) ∧
      (∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L) ∧
      (∀ (v : ↥(range ι)ᶜ) L L', IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) ∧
      (∀ α β, W (α.stack β) = W α * W β) ∧ W (Link.empty _) = 1 ∧
      (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → W L = classicalValue x c a) ∧
      ∀ (L : Link (range ι)ᶜ) (β : ℝ × ℝ → Sbar × ℝ),
        IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β) →
          L.1 = bandSystemSet Fin.elim0 (fun _ : Fin 1 => β) → W L = arcBandValue E β := by
  obtain ⟨W, hW, hiso, hstack, hempty⟩ := exists_linkValue_of_bandValue (V := (range ι)ᶜ)
    (knotValue ι j N p Γ) (arcBandValue E) (knotValue_eq_of_reparam hΓ hιe hτ) hare
    (knotValue_eq_of_family hΓ hιe hτ) haiso
  refine ⟨W, hiso, hcross W hW, hpunct W hW,
    fun L L' h => linkValue_trivialLoopUnion hW hΓ hιe hτ h,
    fun v L L' h => linkValue_punctureLoopUnion hW hΓ hι hpA hτ h, hstack, hempty,
    fun L q₁ q₂ c a h => ?_, fun L β hβ hL => by simp [hW L 0 1 _ _ hβ hL]⟩
  rw [hW L q₁ q₂ c a h.1 h.2.1, classicalValue]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => hkval L q₁ q₂ c a h i
  · exact Finset.prod_congr rfl fun k _ => haval L q₁ q₂ c a h k

end Skein.RogerYang.Classical
