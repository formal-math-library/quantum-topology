/-
The signed discs that avoid the basepoint persist at nearby paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.Proofs.LocalSigns
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.RegularDisc
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.AvoidingDiscs

/-!
# Signed discs that avoid the basepoint at nearby paths

On a diagram with one basepoint let the classes between the generators of a closed set have an
antichain of domains, and let the discs of low index of a path between these generators be regular.
Then eventually nearby paths have the same signed numbers of discs in every class of index one that
avoids the basepoint, for all coherent orientations at once.

## Main results

* `RefinedNotions.SignedNaturality.eventually_finsum_diskSign_eq_of_avoiding`: the signed numbers.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration
  FurtherTheory.FloerNaturality
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type*}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace D.Surface D.d)} {ι : Type*} {τ : ι → E}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a₀ : E}
  {l : Filter ι} [l.IsCountablyGenerated]

/-- **Signed numbers of discs persist.**  For all tamed paths near one whose discs of low index are
regular, the signed numbers of discs in the classes of index one that avoid the basepoint are those
of the limit path, for all classes and all coherent orientations at once. -/
theorem eventually_finsum_diskSign_eq_of_avoiding (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hreg : IsLowRegular p S J₀) (m : Fin D.k) (hanti : FlavourLevels.HasDomainAntichain D S)
    (hJ : ∀ᶠ i in l, IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (J i)) :
    ∀ᶠ i in l, ∀ x ∈ S, ∀ (y : D.Generator) (φ : Cls D.lower D.upper x y),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ 0 →
      (Orbits D.lower D.upper (J i) φ).Finite ∧
      ((Orbits D.lower D.upper (J i) φ).Nonempty → (Orbits D.lower D.upper J₀ φ).Nonempty) ∧
      ∀ o : CoherentOrientation {K | IsTamedPath (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
        ∑ᶠ O ∈ Orbits D.lower D.upper (J i) φ, o.diskSign (J i) φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, o.diskSign J₀ φ O := by
  have := D.finite_generator
  suffices h : ∀ (x : S) (y : D.Generator), ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x.1 y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ 0 →
      (Orbits D.lower D.upper (J i) φ).Finite ∧
      ((Orbits D.lower D.upper (J i) φ).Nonempty → (Orbits D.lower D.upper J₀ φ).Nonempty) ∧
      ∀ o : CoherentOrientation {K | IsTamedPath (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
        ∑ᶠ O ∈ Orbits D.lower D.upper (J i) φ, o.diskSign (J i) φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, o.diskSign J₀ φ O from
    (eventually_all.2 fun x => eventually_all.2 (h x)).mono fun i hi x hx => hi ⟨x, hx⟩
  rintro ⟨x, hx⟩ y
  refine eventually_forall_of_avoiding H hF hWV hJ₀ hk hp hp' hS hreg m hanti hx
    (fun φ hμ _ => ?_) fun i φ h h₀ => ?_
  · have h₁ := eventually_finite_and_ncard_eq H hF hWV hJ₀ hk hp hp' hS hreg hx hμ
    rcases l.eq_or_neBot with rfl | _
    · exact eventually_bot
    have hdisc : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, TR.IsRegularDisc 4 J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 u := fun u hu => by
      have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩)).1 hu
      have hne := CPT.not_forall_eq_of_isMaslovIndex_one
        (fun ν hν => (TR.existsUnique_isMaslovIndex φ).unique hν hμ) hu.2.choose
          hu.2.choose_spec.1
      exact (Published2.Links.RegularDisc.isRegularDisc_iff_isRegular A Orientation.two_lt_four
        Orientation.four_ne_top ⟨J₀, hJ₀⟩ hd.1).2
        ((Published2.Links.RegularDisc.isRegularDisc_iff_isRegular A hp hp' ⟨J₀, hJ₀⟩ hd.1).1
          (hreg x hx y (hS x hx y ⟨φ⟩) φ 1 hμ le_rfl u hu hne))
    filter_upwards [h₁, FarFloer.Signs.eventually_forall_finsum_diskSign_eq_of_isPath A hJ₀ hμ hJ
      H.tendsto_path (H.isSmooth.mono fun i hi => hi x y φ) hdisc h₁.exists.choose_spec.1
      (h₁.mono fun i hi => hi.2.2)] with i hi hi'
    exact ⟨hi.2.1, fun h => nonempty_of_ncard_ne_zero (hi.2.2 ▸ ((ncard_pos hi.2.1).2 h).ne'),
      hi' hi.2.1⟩
  · rw [h, h₀]
    simp

end RefinedNotions.SignedNaturality
