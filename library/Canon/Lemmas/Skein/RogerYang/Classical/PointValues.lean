/-
The values of links at every point of decorated space.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcFamily
import Canon.Lemmas.Skein.RogerYang.Classical.ArcLiftMagnitude
import Canon.Lemmas.Skein.RogerYang.Classical.ArcMagnitude
import Canon.Lemmas.Skein.RogerYang.Classical.ArcPositive
import Canon.Lemmas.Skein.RogerYang.Classical.ArcReparam
import Canon.Lemmas.Skein.RogerYang.Classical.CrossingTriple
import Canon.Lemmas.Skein.RogerYang.Classical.KnotCrossingless
import Canon.Lemmas.Skein.RogerYang.Classical.PointModels
import Canon.Lemmas.Skein.RogerYang.Classical.PunctureValue
import Canon.Lemmas.Skein.RogerYang.Classical.Values

/-!
# The values of links at every point

At every point of decorated space the product of the values of knots and arcs over the bands of a
link, read in the models at that point with the gauge in which crossingless arcs are nonnegative,
is invariant under isotopy, satisfies the four relations, is multiplicative on stacks and has the
generalized traces as values of crossingless links.  On a link of one band, crossings allowed, it
has the determinant of the horocycle vectors at the ends of a lift.

## Main results

* `Skein.RogerYang.Classical.exists_linkValue`: the values.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Filter Teichmuller Skein.FrameSign
open scoped Topology

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {g n : ℕ}

/-- **The values of links at every point of decorated space.**

Route: models at the point, the gauge of positive arcs, the relations of products over bands. -/
theorem exists_linkValue (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n) (x : DecoratedSpace ι) :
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
      ∃ (p : ℍ → S) (hpA : IsFiniteAreaUniformization p), FiniteAreaSpace.mk p hpA = x.forget ∧
        ∀ (L : Link (range ι)ᶜ) (β : ℝ × ℝ → Sbar × ℝ),
          IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β) →
          L.1 = bandSystemSet Fin.elim0 (fun _ : Fin 1 => β) →
          ∀ (σ : ℝ → ℝ), Continuous σ → (∀ t, σ t ∈ Ioo (0 : ℝ) 1) →
            Tendsto σ atBot (𝓝[>] 0) → Tendsto σ atTop (𝓝[<] 1) →
          ∀ (l : C(ℝ, ℍ)), (∀ t, ι (p (l t)) = (β (σ t, 0)).1) →
          ∀ (q q' : Puncture ι) (g g' : SL(2, ℝ)), IsCuspCoordinate ι p q g →
            IsCuspCoordinate ι p q' g' → Tendsto (fun t => g⁻¹ • l t) atBot atImInfty →
            Tendsto (fun t => g'⁻¹ • l t) atTop atImInfty →
            ‖W L‖ = |vecDet (cuspVec g (x.horocycleLength q : ℝ))
              (cuspVec g' (x.horocycleLength q' : ℝ))| := by
  obtain ⟨p, hpA, j, N, D, Ψ, hx, hj, hN, hinj, htr, hτ, hpos, hD, hΨ, hΓ, ⟨E₀⟩⟩ :=
    exists_pointModels o hS hn x
  have hιe : Topology.IsEmbedding ι := hS.2.1.isEmbedding
  obtain ⟨E, hE⟩ := exists_areSigned hιe hS.2.2.1 hj hN hinj htr hD hΨ hΓ E₀
  have : T2Space S := hιe.t2Space
  obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hband⟩ :=
    exists_linkValue_of_models x hS hιe hpA hτ hΓ E
    (arcBandValue_eq_of_reparam hιe hS.2.2.1 hΓ hinj htr hτ)
    (arcBandValue_eq_of_family hιe hS.2.2.1 hΓ hinj htr hτ)
    (fun _ hW _ _ _ h => linkValue_crossingTriple hS hτ hΓ E hW h)
    (fun _ hW v _ _ _ h => linkValue_puncture hιe hS.2.2.1 hΓ hinj htr hτ
      (fun v => (x.horocycleLength v).2) hW v h)
    (fun L n m c a hL i => knotValue_eq_loopValue hΓ hιe hτ hN hx hL i)
    fun L n m c a hL k => arcBandValue_eq_arcValue_of_nonneg hS hΓ hx hinj htr hL k
      (hE.nonneg_of_isCrossingless hιe hS.2.2.1 hΓ hinj htr hL k)
  refine ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, p, hpA, hx, fun L β hβ hL σ hσ hσI hσ₀
    hσ₁ l hl q q' a b ha hb hla hlb => ?_⟩
  rw [hband L β hβ hL, norm_arcBandValue_eq_of_lift hS hΓ hinj htr hβ hσ hσI hσ₀ hσ₁ hl ha hb
    hla hlb]

end Skein.RogerYang.Classical
