/-
A disc near the rectangle of a flat pair has the sign of its translate.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.PushedDisc
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.ShiftedFrames
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.SlideTori

/-!
# Shifted discs

The translation of the rectangle of a flat pair carries the framed tori at the end of the turn to
themselves.  So a holomorphic disc near the right half of the rectangle and its translate have the
same sign.

## Main results

* `RefinedNotions.SignedNaturality.IsShift.exists_disc`: the translate and its sign.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.IndexBridge FarFloer.Signs
open FarFloer.Sutured SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- A class with its disc and domain for the first circles in another order. -/
theorem exists_class_comp_perm {a b : Fin d → Set S} (r : Equiv.Perm (Fin d))
    {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) {f : S → ℤ}
    (hf : IsDomain a b φ f) : ∃ φ' : WhitneyClass (torus (a ∘ r)) (torus b) x y,
      u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (a ∘ r)) (torus b) x y φ' ∧
        IsDomain (a ∘ r) b φ' f := by
  obtain ⟨hJ, hW, rfl, hol⟩ := hu
  have hW' : IsWhitneyDisk (torus (a ∘ r)) (torus b) x y u := by rwa [torus_comp_perm]
  refine ⟨Quot.mk _ ⟨u, hW'⟩, ⟨hJ, hW', rfl, hol⟩, fun z hz n => ?_⟩
  have hz' : z ∈ offCurves a b := by
    simpa only [offCurves, curveUnion, Function.comp_apply, r.surjective.iUnion_comp a] using hz
  have h1 : ∀ k, z ∉ a k := fun k hk => hz' (.inl (mem_iUnion.2 ⟨k, hk⟩))
  have h2 : ∀ k, z ∉ b k := fun k hk => hz' (.inr (mem_iUnion.2 ⟨k, hk⟩))
  exact ((CLS.hasClassMultiplicity_iff_hasWindingAt (fun k => h1 (r k)) h2 hW').trans
    (CLS.hasClassMultiplicity_iff_hasWindingAt h1 h2 hW).symm).trans (hf z hz' n)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  {a b : Fin d → Circle → S} {κ ς : Fin d} {δ ρ : ℝ} {χ : OpenPartialHomeomorph S ℂ}
  {e : OpenPartialHomeomorph S S} {T : SlideTurns a b κ ς}

/-- **A disc and its translate have the same sign** for the frames of the full turn. -/
theorem IsShift.exists_disc (he : IsShift a b κ ς ρ χ e) (h : IsFlatPair a b κ ς δ χ) (hρ : 0 < ρ)
    (hρδ : ρ ≤ δ) (hρ' : ρ ≤ 1 / 2) (hT : T.IsFlat ρ χ) (ha : IsSmoothFamily a)
    (hb : IsSmoothFamily b) (hab : Crosses a b) {A : Fin d → Set S} (hA : range ∘ a = A)
    (hI : IsTamedPath (torus A) (torus (range ∘ b)) (complexPath d (SymmetricProductSpace S d)))
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} (hsys : IsSignSystem sgn)
    (hins : IsNormalised sgn) {x y x' y' : ↥(torus A ∩ torus (range ∘ b))}
    (hx : points x'.1 = (points x.1).map e) (hy : points y'.1 = (points y.1).map e)
    {φ : WhitneyClass (torus A) (torus (range ∘ b)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexPath d _) (torus A) (torus (range ∘ b))
      x.1 y.1 φ) (hue : ∀ z, ∀ p ∈ points (u z), p ∈ e.source) {f : S → ℤ}
    (hf : IsDomain A (range ∘ b) φ f) :
    ∃ (φ' : WhitneyClass (torus A) (torus (range ∘ b)) x'.1 y'.1)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexPath d _) (torus A) (torus (range ∘ b))
        x'.1 y'.1 φ' ∧
      (∀ F, IsDomain A (range ∘ b) φ' F →
        EqOn F (e.target.indicator (f ∘ e.symm)) (offCurves A (range ∘ b))) ∧
      ∀ ε, (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb hab hA 1)
          fun _ h => h).HasDiskSign (x := x) (y := y)
            (𝒥 := {J | IsTamedPath (torus A) (torus (range ∘ b)) J})
            (complexPath d _) φ {v | IsTranslate u v} ε →
        (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb hab hA 1)
          fun _ h => h).HasDiskSign (x := x') (y := y')
            (𝒥 := {J | IsTamedPath (torus A) (torus (range ∘ b)) J})
            (complexPath d _) φ' {w | IsTranslate v w} ε := by
  subst hA
  obtain ⟨φ₀, hu₀, hf₀⟩ := exists_class_comp_perm (Equiv.swap κ ς) hu hf
  have hmapa (k : Fin d) (p : S) (hp : p ∈ (range ∘ a) (Equiv.swap κ ς k)) (hpe : p ∈ e.source) :
      e p ∈ (range ∘ a) k := by
    by_cases h1 : k = κ
    · rw [h1, Equiv.swap_apply_left] at hp
      obtain ⟨s, rfl⟩ := hp
      obtain ⟨-, -, -, t, -, ht⟩ := he.exists_old h hρ hρδ hρ' hpe
      exact h1 ▸ ⟨t, ht.symm⟩
    · by_cases h2 : k = ς
      · rw [h2, Equiv.swap_apply_right] at hp
        obtain ⟨s, rfl⟩ := hp
        obtain ⟨-, -, -, t, -, ht⟩ := he.exists_kept h hρ hρδ hρ' hpe
        exact h2 ▸ ⟨t, ht.symm⟩
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hp
        rwa [he.apply_other h hρδ h1 h2 (.inl hp)]
  have hmapb (k : Fin d) (p : S) (hp : p ∈ (range ∘ b) k) (hpe : p ∈ e.source) :
      e p ∈ (range ∘ b) k := by
    by_cases h1 : k = κ ∨ k = ς
    · obtain ⟨s, rfl⟩ := hp
      obtain ⟨v, hv⟩ : ∃ v : ℝ, k = κ ∧ v = 0 ∨ k = ς ∧ v = 1 :=
        h1.elim (fun h1 => ⟨0, .inl ⟨h1, rfl⟩⟩) fun h1 => ⟨1, .inr ⟨h1, rfl⟩⟩
      obtain ⟨-, -, -, t, -, ht⟩ := he.exists_above h hρ hρδ hρ' hv hpe
      exact ⟨t, ht.symm⟩
    · rwa [he.apply_other h hρδ (fun h2 => h1 (.inl h2)) (fun h2 => h1 (.inr h2)) (.inr hp)]
  obtain ⟨v, φ', hv, hvu, hF⟩ := exists_pushed_disc he.contMDiffOn he.contMDiffOn_symm hmapa hmapb
    hx hy hu₀ hue hf₀
  refine ⟨φ', v, hv, hF, fun ε hε => ?_⟩
  refine hasDiskSign_push (he.carriesTori h hρ hρδ hρ' hT ha hb hab) hI hI
    ((T.frames ha hb hab).extendsLocally_tori ha hb 1)
    ((T.frames ha hb hab).extendsLocally_tori ha hb 1) hsys.isModelSign hI _ _
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (SymmetricProductSpace.ext (hx.trans (points_map e _).symm))
    (SymmetricProductSpace.ext (hy.trans (points_map e _).symm)) hue
    (fun z => SymmetricProductSpace.ext ((hvu z).trans (points_map e _).symm)) hv hε

end RefinedNotions.SignedNaturality

end
