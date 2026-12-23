/-
Vanishing cycles of collisions of two eigenvalues for a potential.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Critical
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.SmoothFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Flattening
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.PotentialCycles
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic
import Canon.Lemmas.SymplecticKhovanov.Potential.SphereBundle
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.VanishingCycle

/-!
# Vanishing cycles of collisions for a potential

When two eigenvalues collide along a straight line, the relative vanishing cycles, for the Kähler
form of a potential, of compact submanifolds of the singular locus are bundles of spheres over them.
They move through exact submanifolds of the fibres as the eigenvalues, the potential and the
submanifold move.

## Main results

* `FurtherTheory.SymplecticKhovanov.IsCollisionFamily.exists_potentialCycles`
* `FurtherTheory.SymplecticKhovanov.IsCollisionFamily.exists_isPotentialPath`
* `KahlerPotential.exists_isRelativeVanishingCycle`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Metric Set SymplecticKhovanov
open SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FurtherProofs.SeidelSmith.IsFold

variable {P P' E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {g : P × E → W} {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E} {ρ : P → ℝ} {κ : P × E → E}
  {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K : Set (P × E)} (h : IsFold g B o ρ κ N K)
include h

/-- Folds may be pulled back along a map of their parameters. -/
theorem comp {π : P' → P} (hπ : ContDiff ℝ ∞ π) {K' : Set (P' × E)} (hK : IsCompact K')
    (hK' : ∀ z ∈ K', (π z.1, z.2) ∈ K) :
    IsFold (fun z => g (π z.1, z.2)) (fun p => B (π p)) (fun p => o (π p)) (fun p => ρ (π p))
      (fun z => κ (π z.1, z.2)) (fun z => N (π z.1, z.2)) K' := by
  have hπ' : ContDiff ℝ ∞ fun z : P' × E => (π z.1, z.2) :=
    (hπ.comp contDiff_fst).prodMk contDiff_snd
  obtain ⟨C, hC⟩ := h.exists_lift
  exact {
    contDiff := h.contDiff.comp hπ'
    differentiable := fun p => h.differentiable (π p)
    contDiff_form := h.contDiff_form.comp hπ
    symm := fun p => h.symm (π p)
    contDiff_centre := h.contDiff_centre.comp hπ
    contDiff_radius := h.contDiff_radius.comp hπ
    contDiff_retract := h.contDiff_retract.comp hπ'
    form_retract := fun z => h.form_retract (π z.1, z.2)
    contDiff_coord := h.contDiff_coord.comp hπ'
    isCompact := hK
    radius_ne_zero := fun z hz => h.radius_ne_zero _ (hK' z hz)
    map_eq_zero := fun z hz => h.map_eq_zero _ (hK' z hz)
    retract_eq := fun z hz => h.retract_eq _ (hK' z hz)
    surjective := fun z hz => h.surjective _ (hK' z hz)
    form_eq := fun z hz => h.form_eq _ (hK' z hz)
    exists_coord := fun z hz => h.exists_coord _ (hK' z hz)
    form_eq_zero := fun z hz => h.form_eq_zero _ (hK' z hz)
    coord_eq_zero := fun z hz => h.coord_eq_zero _ (hK' z hz)
    exists_lift := ⟨C, fun z hz => hC _ (hK' z hz)⟩ }

end FurtherProofs.SeidelSmith.IsFold

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ} {F F' : ℝ → Set E}

/-- Transport lines depend on the members of the family at their times. -/
theorem isTransportLine_congr {I : Set ℝ} (h : ∀ s ∈ I, F s = F' s) (σ : ℝ) (u : ℝ → E) :
    IsTransportLine Φ F σ u I ↔ IsTransportLine Φ F' σ u I :=
  forall₂_congr fun s hs => by rw [h s hs]

/-- Vanishing cycles depend on the members of the family at later times. -/
theorem vanishingSet_congr {s₀ : ℝ} (h : ∀ s ∈ Ico s₀ 1, F s = F' s) (K : Set E) :
    vanishingSet Φ F K s₀ = vanishingSet Φ F' K s₀ := by
  simp only [vanishingSet, isTransportLine_congr h]

end KahlerPotential

namespace FurtherTheory.SymplecticKhovanov.IsCollisionFamily

open FurtherProofs.SeidelSmith

variable {n : ℕ} {e : ℝ} {b : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ} {p : ℝ → ℂ × ℂ × (Fin (2 * n) → ℂ)}
  (h : IsCollisionFamily e b p)
include h

/-- **The vanishing cycles for potentials** at late times are sphere bundles, and no line to the
critical points is lost. -/
theorem exists_potentialCycles {Φ : ℝ → Slice (n + 1) → ℝ} (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    {K : Set (ℝ × Slice (n + 1))} (hK : IsCompact K)
    (hK' : ∀ z ∈ K, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ doubleLocus n (p z.1).1 (p z.1).2.2)
    (hpos : ∀ z ∈ K, ∀ v ≠ 0, 0 < levi (Φ z.1) z.2 v) :
    ∃ s₀ ∈ Ico e 1, ∀ s₁ ∈ Ico s₀ 1,
      ∃ (Ξ : (ℝ × Slice (n + 1)) × EuclideanSpace ℝ (Fin 3) → Slice (n + 1))
        (m : (ℝ × Slice (n + 1)) × EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ ∞ Ξ ∧ ContDiff ℝ ∞ m ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ A, (∀ k ∈ A, (r, k) ∈ K) →
        KahlerPotential.vanishingSet (Φ r) (fun s => fibre (n + 1) (b (r, s))) A s₁ =
          (fun x : Slice (n + 1) × EuclideanSpace ℝ (Fin 3) => Ξ ((r, x.1), x.2)) ''
            (A ×ˢ sphere 0 1) ∧
        InjOn (fun x : Slice (n + 1) × EuclideanSpace ℝ (Fin 3) => Ξ ((r, x.1), x.2))
          (A ×ˢ sphere 0 1) ∧
        (∀ y ∈ KahlerPotential.vanishingSet (Φ r) (fun s => fibre (n + 1) (b (r, s))) A s₁,
          ∃ u : ℝ → Slice (n + 1), u s₁ = y ∧ KahlerPotential.IsTransportLine (Φ r)
            (fun s => fibre (n + 1) (b (r, s))) 0 u (Ico s₀ 1)) ∧
        ∀ k ∈ A, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ k' ∈ tangent A k, ∀ v',
          inner ℝ v v' = 0 →
            (fderiv ℝ Ξ ((r, k), v) ((0, k'), v') = 0 → k' = 0 ∧ v' = 0) ∧
            potentialForm (Φ r) (Ξ ((r, k), v)) (fderiv ℝ Ξ ((r, k), v) ((0, k'), v')) =
              potentialForm (Φ r) k k' + fderiv ℝ m ((r, k), v) ((0, k'), v') := by
  have hc := fun r hr => h.isCollision r hr
  have hF : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s, foldFibre (P := ℝ) (E := Slice (n + 1))
      (W := Fin (2 * n) → ℂ) (fun z => collisionEquation (p z.1) z.2) (fun r => collisionForm (p r))
      (fun r => collisionCentre (p r)) (fun r => collisionRadius (p r)) r s =
        fibre (n + 1) (collisionPoints (p r) s) := fun r hr s =>
    foldFibre_collision (hc r hr).sum_eq_zero (hc r hr).outerValue_ne_zero
      (hc r hr).radius_ne_zero s
  have hfold := (isFold_collision (K := (fun z : ℝ × Slice (n + 1) => (p z.1, z.2)) '' K)
    (hK.image ((h.contDiff_data.continuous.comp continuous_fst).prodMk continuous_snd)) (by
      rintro _ ⟨z, hz, rfl⟩
      have hz' := hc _ (hK' z hz).1
      exact ⟨hz'.sum_eq_zero, hz'.radius_ne_zero, hz'.injective_others, hz'.ne,
        (hK' z hz).2⟩)).comp h.contDiff_data hK fun z hz => mem_image_of_mem _ hz
  obtain ⟨s₀, hs₀, hcyc⟩ := hfold.exists_potentialCycles hΦ hpos (e := e)
    (fun z hz s hs y hy v hv hv' => by
      rw [hF _ (hK' z hz).1 s] at hy ⊢
      exact (hc _ (hK' z hz).1).mem_tangent hs hy hv hv')
    (hc 0 (left_mem_Icc.2 zero_le_one)).lt_one
  refine ⟨s₀, hs₀, fun s₁ hs₁ => ?_⟩
  obtain ⟨Ξ, m, hΞ, hm, hV⟩ := hcyc s₁ hs₁
  refine ⟨Ξ, m, hΞ, hm, fun r hr A hA => ?_⟩
  have hb : ∀ s ∈ Ico s₀ 1, foldFibre _ _ _ _ r s = fibre (n + 1) (b (r, s)) := fun s hs =>
    (hF r hr s).trans (h.fibre_eq r hr s ⟨hs₀.1.trans hs.1, hs.2⟩).symm
  have h1 := hV r A hA
  rw [KahlerPotential.vanishingSet_congr fun s hs => hb s ⟨hs₁.1.trans hs.1, hs.2⟩] at h1
  simpa only [KahlerPotential.isTransportLine_congr hb] using h1

/-- **The vanishing cycles of a path of submanifolds** of the double loci that are exact for the
potentials are such a path in the fibres at each late time. -/
theorem exists_isPotentialPath {Φ : ℝ → Slice (n + 1) → ℝ} (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    {K : Set (Slice (n + 1))} {f : ℝ → Slice (n + 1) → Slice (n + 1)}
    (hf : IsPotentialPath (2 * n) (fun r => doubleLocus n (p r).1 (p r).2.2) Φ K f)
    (hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ∀ v ≠ 0, 0 < levi (Φ r) (f r y) v) :
    ∃ s₀ ∈ Ico e 1, ∀ s₁ ∈ Ico s₀ 1,
      (∃ g, IsPotentialPath (2 * (n + 1)) (fun r => fibre (n + 1) (b (r, s₁))) Φ
          (KahlerPotential.vanishingSet (Φ 0) (fun s => fibre (n + 1) (b (0, s))) K s₁) g ∧
        ∀ r ∈ Icc (0 : ℝ) 1, g r '' KahlerPotential.vanishingSet (Φ 0)
          (fun s => fibre (n + 1) (b (0, s))) K s₁ =
            KahlerPotential.vanishingSet (Φ r) (fun s => fibre (n + 1) (b (r, s))) (f r '' K) s₁) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ KahlerPotential.vanishingSet (Φ r)
        (fun s => fibre (n + 1) (b (r, s))) (f r '' K) s₁, ∃ u : ℝ → Slice (n + 1), u s₁ = y ∧
          KahlerPotential.IsTransportLine (Φ r) (fun s => fibre (n + 1) (b (r, s))) 0 u
            (Ico s₀ 1) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨s₀, hs₀, hcyc⟩ := h.exists_potentialCycles hΦ
    (K := (fun z : ℝ × Slice (n + 1) => (z.1, f z.1 z.2)) '' Icc 0 1 ×ˢ K)
    ((isCompact_Icc.prod hf.isCompact).image (continuous_fst.prodMk hf.contDiff.continuous))
    (by
      rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
      exact ⟨hr, hf.mapsTo r hr hy⟩)
    (by
      rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
      exact hpos r hr y hy)
  refine ⟨s₀, hs₀, fun s₁ hs₁ => ?_⟩
  obtain ⟨Ξ, m, hΞ, hm, hV⟩ := hcyc s₁ hs₁
  replace hV := fun r hr => hV r hr (f r '' K) (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(r, y), ⟨hr, hy⟩, rfl⟩)
  refine ⟨?_, fun r hr => (hV r hr).2.2.1⟩
  obtain ⟨g, hg, hg'⟩ := hf.exists_sphereBundle hΞ hm
    (F' := fun r => fibre (n + 1) (b (r, s₁))) (Φ' := Φ) (fun r hr z hz => by
      obtain ⟨u, hu, hu', -⟩ := (hV r hr).1.superset (mem_image_of_mem _ hz)
      have h1 := (hu' s₁ ⟨le_rfl, hs₁.2⟩).1
      rwa [hu] at h1) (fun r hr => (hV r hr).2.1)
    fun r hr => (hV r hr).2.2.2
  have h0 := (hV 0 hz).1
  rw [(image_congr hf.zero).trans (image_id' K)] at h0
  rw [h0]
  exact ⟨g, hg, fun r hr => (hg' r).trans (hV r hr).1.symm⟩

end FurtherTheory.SymplecticKhovanov.IsCollisionFamily

namespace KahlerPotential

open FurtherProofs.SeidelSmith (fibreEquation)

variable {n : ℕ} {δ : Fin (n + 1) → ℝ → ℂ} {K : Set (Slice (n + 1))} {ψ : Slice (n + 1) → ℝ}

/-- **Relative vanishing cycles exist** for the compact submanifolds of the last locus of a matching
that are exact for a Kähler potential, and they are exact. -/
theorem exists_isRelativeVanishingCycle (hψ : IsKahlerPotential ψ) (hδ : IsCrossinglessMatching δ)
    (hK : IsPotentialPath (2 * n) (fun _ => lociPath δ 1) (fun _ => ψ) K fun _ => id) :
    ∃ s₀ ∈ Ico (0 : ℝ) 1, ∃ V,
      IsRelativeVanishingCycle ψ (fun s => fibre (n + 1) (collision δ s)) K s₀ V ∧
      IsPotentialPath (2 * (n + 1)) (fun _ => fibre (n + 1) (collision δ s₀)) (fun _ => ψ) V
        fun _ => id := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily hδ
  obtain ⟨s₀, hs₀, hV⟩ := hε.isCollisionFamily.exists_isPotentialPath (Φ := fun _ => ψ)
    (hψ.contDiff.comp contDiff_snd) hK fun r _ y _ v hv => by
      rw [← kahlerForm_self_smul_I (contDiff_infty.1 hψ.contDiff 2)]
      exact hψ.pos _ v hv
  have hs₀' : (0 : ℝ) ≤ s₀ := (le_max_left _ _).trans hs₀.1
  obtain ⟨⟨g, hg, -⟩, -⟩ := hV s₀ ⟨le_rfl, hs₀.2⟩
  have h1 := hg.member hz
  rw [(image_congr hg.zero).trans (image_id' _)] at h1
  have hn := Nat.le_add_left 1 n
  have hT := isTameFamily_fibreEquation hn
  have hβ : ContDiff ℝ ∞ (collision δ) := hε.contDiff_collision.comp (contDiff_prodMk_right 0)
  have hO : ∀ s ∈ Ico s₀ 1, Injective (collision δ s) := fun s hs =>
    injective_collision hδ ⟨hs₀'.trans hs.1, hs.2⟩
  have hl : (fun s => level (fibreEquation (n + 1)) (collision δ s)) =
      fun s => fibre (n + 1) (collision δ s) := funext fun s => level_fibreEquation hn _
  refine ⟨s₀, ⟨hs₀', hs₀.2⟩, _, ⟨hψ, hs₀.2, fun s hs y hy => ?_, hK.isCompact, fun y hy => ?_,
    fun s hs y hy => ?_, rfl⟩, h1⟩
  · rw [← hl]
    exact hT.isSmoothFamilyAt hβ (hO s hs) ((level_fibreEquation hn _).ge hy) _
  · have hy' : y ∈ lociPath δ 1 := hK.mapsTo 0 hz hy
    rw [← hl]
    exact hT.isCriticalAt hβ hO ((level_fibreEquation hn _).ge (mem_fibre_collision_one hδ hy'))
      (not_surjective_slope_collision hy')
  · exact (hV s hs).2 0 hz y (by rwa [image_id])

end KahlerPotential

end
