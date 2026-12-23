/-
Discs from the top point of a band pair in the two lenses of one band.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandPairBigons
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts

/-!
# Discs in the lenses of one band

Two circle systems in common bands, cores and graphs of a sine, bound two lenses in each band.  From
the point with all first corners to the point in which one corner is exchanged, the discs that avoid
the basepoint run in the two lenses of that band.  For generic paths of almost complex structures
there are oddly many of them in each of the two.

## Main results

* `RefinedNotions.SignedNaturality.holdsForGenericPath_odd_lenses`: the discs in the two lenses.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.Degeneration (Disc Cls)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The discs in the lenses of one band**: from the top of a band pair to the point with the other
corner in one band run discs in two lenses, oddly many in each for generic paths. -/
theorem holdsForGenericPath_odd_lenses (h : IsBandPair D G) (hk : D.k = 1) (m : Fin D.k)
    (A : AnalyticData D) {θ : D.Generator} (hθ : θ.1 = SymmetricProductSpace.mk fun i => G i (0, 0))
    (i : Fin D.d) : A.HoldsForGenericPath fun J => A.IsPath J → ∃ y : D.Generator,
      (∀ t : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0, ∃ s : Bool,
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1.1
          ((bandLenses (G i) s).indicator 1)) ∧
      ∀ s : Bool, (∃ ψ : Cls D.lower D.upper θ y, FloerAnalysis.IsDomain (range ∘ D.lower)
        (range ∘ D.upper) ψ ((bandLenses (G i) s).indicator 1)) ∧
        Odd (Nat.card {t : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0 //
          FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1.1
            ((bandLenses (G i) s).indicator 1)}) := by
  classical
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have h' : FarFloer.Based.Isotopy.IsBandPair (FarFloer.Signs.toBasedDiagram D) G :=
    ⟨h.bands, h.positive, h.lower, h.upper⟩
  obtain ⟨R, hR⟩ := h'.exists_pairRealisation
  obtain rfl : θ = R.generator fun _ => true := Subtype.ext (hθ.trans
    (congrArg SymmetricProductSpace.mk (funext fun k => (hR (k, true)).1.symm)))
  obtain ⟨R₀, -⟩ := h.exists_pairRealisation
  obtain ⟨U, hU, hd, hUJ⟩ := counts_in_nice_diagrams_polygonDomain D A R₀.isNiceDiagram
  refine ⟨U, hU, hd, fun J hJ hp => ⟨R.generator (update (fun _ => true) i false), fun t => ?_,
    fun s => ?_⟩⟩
  · obtain ⟨⟨⟨φ, hμ⟩, O, u, hu, hO⟩, ht⟩ := t
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨⟨j, s⟩, hj, hs⟩ := FarFloer.Based.Isotopy.IsBandPair.exists_eq_lens
      (D := FarFloer.Signs.toBasedDiagram D) (R := R) hf hμ
      (fun j => Subsingleton.elim m j ▸ ((hf _ (D.w_notMem m) 0).1 ht).symm)
      fun q hq => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hp hu hq
        ((hf q hq _).2 rfl)
    obtain rfl : i = j := by
      by_contra hij
      have := congrFun (R.bijective_generator.injective hj) i
      simp [hij] at this
    exact ⟨s, (hR (i, s)).2 ▸ hs⟩
  · obtain ⟨-, ⟨ψ, hψ, hμ⟩, hpoly⟩ := h'.exists_bigon hR (i, s)
    rw [(hR (i, s)).2] at hψ hpoly
    have hw : ∀ j, (bandLenses (G i) s).indicator (1 : D.Surface → ℤ) (D.w j) = 0 := fun j =>
      indicator_of_notMem (fun hj => by
        have hb : ∀ p ∈ lensModel, ∀ q : ℝ, G i (q, p.2) ≠ D.w j ∧ G i (q, -p.2) ≠ D.w j :=
          fun p hp q => by
            have h1 := (abs_snd_lt_of_mem_lensModel hp).trans (by norm_num : (1 / 2 : ℝ) < 1)
            exact ⟨fun e => h.bands.notMem i (q, p.2) h1 ⟨j, e.symm⟩,
              fun e => h.bands.notMem i (q, -p.2) (by simpa using h1) ⟨j, e.symm⟩⟩
        cases s
        · obtain ⟨p, hp, e⟩ := hj
          exact (hb p hp _).2 e
        · obtain ⟨p, hp, e⟩ := hj
          exact (hb p hp _).1 e) _
    refine ⟨⟨ψ, hψ⟩, ?_⟩
    convert ((hUJ J hJ _ _ ψ ((IsDomain.isWFree_iff hψ D.w_notMem).2 hw) hμ).1 _ hψ
      (.inl hpoly)).2 using 1
    rw [← Nat.card_coe_set_eq]
    have hm : ∀ {φ : Cls D.lower D.upper (R.generator fun _ => true)
        (R.generator (update (fun _ => true) i false))}, FloerAnalysis.IsDomain (range ∘ D.lower)
        (range ∘ D.upper) φ ((bandLenses (G i) s).indicator 1) →
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := fun {φ} hφ => by
      obtain ⟨μ, hμ', -⟩ := TR.existsUnique_isMaslovIndex φ
      have h1 := (D.maslovIndex_eq_measures _ _ hμ hψ).trans
        (D.maslovIndex_eq_measures _ _ hμ' hφ).symm
      rwa [show μ = (1 : ℤ) by exact_mod_cast h1.symm] at hμ'
    refine Nat.card_congr (Equiv.ofBijective
      (fun t => ⟨t.1.1.2.1, mem_iUnion₂.2 ⟨_, t.2, t.1.1.2.2⟩⟩) ⟨?_, ?_⟩)
    · rintro ⟨⟨⟨⟨φ, hφ⟩, O⟩, ht⟩, hd⟩ ⟨⟨⟨⟨φ', hφ'⟩, O'⟩, ht'⟩, hd'⟩ he
      have hOO : O.1 = O'.1 := congrArg Subtype.val he
      obtain rfl : φ = φ' := eq_of_mem_unparametrizedModuli O.2 (hOO ▸ O'.2)
      obtain rfl : O = O' := Subtype.ext hOO
      rfl
    · rintro ⟨O, hO⟩
      obtain ⟨φ, hφ, hOφ⟩ := mem_iUnion₂.1 hO
      exact ⟨⟨⟨⟨⟨φ, hm hφ⟩, ⟨O, hOφ⟩⟩, (hφ _ (D.w_notMem m) 0).2 (hw m).symm⟩, hφ⟩, rfl⟩

end RefinedNotions.SignedNaturality
