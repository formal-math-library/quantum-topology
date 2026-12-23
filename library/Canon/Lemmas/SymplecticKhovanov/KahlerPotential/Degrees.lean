/-
Degrees of graded Lagrangian submanifolds for the form of a Kähler potential.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Unique
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.PotentialTaming
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.FloerData

/-!
# Degrees for a Kähler potential

At a common point two transverse graded Lagrangian submanifolds of a closed complex submanifold with
the form of a Kähler potential have exactly one Maslov degree.  The holomorphic discs of a regular
path of almost complex structures have the differences of the degrees as indices.

## Main results

* `KahlerPotential.IsKahlerPotential.exists_hasMaslovDegree`
* `KahlerPotential.hasMaslovDegree_unique`
* `KahlerPotential.IsKahlerPotential.hasIndices`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov FloerAnalysis HeegaardFloer Module SeidelSmith
open Set
open scoped ContDiff Manifold

noncomputable section

namespace KahlerPotential

/-- Two transverse planes on which the imaginary part of a Hermitian form vanishes have angles. -/
theorem exists_angles_of_core {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (c : InnerProductSpace.Core ℂ V) {T : Submodule ℂ V} [FiniteDimensional ℂ T]
    (hT : finrank ℂ T = d) {Λ₀ Λ₁ : Submodule ℝ V} (h₀ : Λ₀ ≤ T.restrictScalars ℝ)
    (h₁ : Λ₁ ≤ T.restrictScalars ℝ) (hd₀ : finrank ℝ Λ₀ = d) (hd₁ : finrank ℝ Λ₁ = d)
    (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, (c.inner v w).im = 0)
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, (c.inner v w).im = 0) (h : Λ₀ ⊓ Λ₁ = ⊥) :
    ∃ (e : Fin d → V) (α : Fin d → ℝ), LinearIndependent ℂ e ∧ Submodule.span ℂ (range e) = T ∧
      (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧ Submodule.span ℝ (range e) = Λ₀ ∧
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) = Λ₁ := by
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := .ofCore c.toCore
  obtain ⟨e, α, he, h⟩ := exists_angles hT h₀ h₁ hd₀ hd₁ hω₀ hω₁ h
  exact ⟨e, α, he.linearIndependent, h⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Φ : E → ℝ}

section Planes

variable {Y : Set E} {y : E} {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k k' : ℤ}

theorem kahlerForm_add_right (hΦ : ContDiff ℝ 2 Φ) (v w w' : E) :
    kahlerForm Φ y v (w + w') = kahlerForm Φ y v w + kahlerForm Φ y v w' := by
  simp only [kahlerForm_eq hΦ, map_add, smul_add, add_apply]
  ring

theorem kahlerForm_smul_right (hΦ : ContDiff ℝ 2 Φ) (r : ℝ) (v w : E) :
    kahlerForm Φ y v (r • w) = r * kahlerForm Φ y v w := by
  simp only [kahlerForm_eq hΦ, smul_comm Complex.I r, map_smul, smul_apply, smul_eq_mul]
  ring

/-- The Levi form of a Kähler potential is positive. -/
theorem IsKahlerPotential.levi_pos (hΦ : IsKahlerPotential Φ) (y : E) {v : E} (hv : v ≠ 0) :
    0 < levi Φ y v :=
  kahlerForm_self_smul_I (contDiff_infty.1 hΦ.contDiff 2) ▸ hΦ.pos y v hv

/-- **The Kähler metric.**  At a point a Kähler potential has a Hermitian metric whose imaginary
part is the form of the potential. -/
theorem IsKahlerPotential.exists_core (hΦ : IsKahlerPotential Φ) (y : E) :
    ∃ c : InnerProductSpace.Core ℂ E, ∀ v w, c.inner v w =
      kahlerForm Φ y v (Complex.I • w) + kahlerForm Φ y v w * Complex.I := by
  have h2 := contDiff_infty.1 hΦ.contDiff 2
  have hI : ∀ v w, kahlerForm Φ y (Complex.I • v) w = -kahlerForm Φ y v (Complex.I • w) :=
    fun v w => by
      rw [← kahlerForm_smul_I h2, smul_smul, Complex.I_mul_I, neg_one_smul, ← neg_one_smul ℝ v,
        kahlerForm_swap, kahlerForm_smul_right h2, kahlerForm_swap]
      ring
  have hadd : ∀ v v' w, kahlerForm Φ y (v + v') w = kahlerForm Φ y v w + kahlerForm Φ y v' w :=
    fun v v' w => by
      rw [kahlerForm_swap, kahlerForm_add_right h2, kahlerForm_swap, kahlerForm_swap (v := w)]
      ring
  have hsmul : ∀ (r : ℝ) v w, kahlerForm Φ y (r • v) w = r * kahlerForm Φ y v w := fun r v w => by
    rw [kahlerForm_swap, kahlerForm_smul_right h2, kahlerForm_swap]
    ring
  exact ⟨{
    inner v w := kahlerForm Φ y v (Complex.I • w) + kahlerForm Φ y v w * Complex.I
    conj_inner_symm v w := by
      rw [kahlerForm_swap (v := w), hI, kahlerForm_swap (v := w)]
      simp
    re_inner_nonneg v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp [kahlerForm]
      · simpa using (hΦ.pos y v hv).le
    add_left v v' w := by
      simp only [hadd]
      push_cast
      ring
    smul_left v w r := by
      have h3 : r • v = r.re • v + r.im • Complex.I • v := by
        conv_lhs => rw [← Complex.re_add_im r, add_smul, mul_smul, Complex.coe_smul,
          Complex.coe_smul]
      rw [h3, hadd, hadd, hsmul, hsmul, hsmul, hsmul, hI, hI, smul_smul, Complex.I_mul_I,
        neg_one_smul, ← neg_one_smul ℝ w, kahlerForm_smul_right h2]
      refine Complex.ext ?_ ?_ <;> simp
    definite v h := by
      by_contra hv
      have h3 := congrArg Complex.re h
      simp at h3
      exact (hΦ.pos y v hv).ne' h3 }, fun _ _ => rfl⟩

/-- The sum of the angles between two planes does not depend on the basis. -/
theorem sum_angles_eq {e e' : Fin d → E} {α α' : Fin d → ℝ} (he : LinearIndependent ℂ e)
    (he' : LinearIndependent ℂ e') (hα : ∀ j, α j ∈ Ioo (0 : ℝ) 1) (hα' : ∀ j, α' j ∈ Ioo (0 : ℝ) 1)
    (h₀ : Submodule.span ℝ (range e) = Submodule.span ℝ (range e'))
    (h₁ : Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) =
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α' j) : ℂ) • e' j)) :
    ∑ j, α j = ∑ j, α' j := by
  have hm : Finset.univ.val.map α = Finset.univ.val.map α' := by
    refine Multiset.ext' fun t => ?_
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have h2 := finrank_turned_inf he hα ht
      rw [h₀, h₁, finrank_turned_inf he' hα' ht, Fintype.card_subtype, Fintype.card_subtype] at h2
      simp only [Multiset.count_map, eq_comm (a := t)]
      exact h2.symm
    · rw [Multiset.count_eq_zero.2, Multiset.count_eq_zero.2] <;>
        rw [Multiset.mem_map] <;> rintro ⟨j, -, rfl⟩
      exacts [ht (hα' j), ht (hα j)]
  exact congrArg Multiset.sum hm

/-- **The degree of a pair of graded Lagrangian planes is unique.** -/
theorem hasMaslovDegree_unique (h : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k)
    (h' : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k') : k = k' := by
  obtain ⟨d, e, α, he, hs, hα, rfl, rfl, hk⟩ := h
  obtain ⟨d', e', α', he', hs', hα', h0, h1, hk'⟩ := h'
  have hspan := Submodule.restrictScalars_injective ℝ ℂ E (hs.trans hs'.symm)
  obtain rfl : d = d' := by
    have h2 := finrank_span_eq_card he
    rw [hspan, finrank_span_eq_card he'] at h2
    simpa using h2.symm
  exact_mod_cast hk.trans (sum_angles_eq he he' hα hα' h0 h1 ▸ hk'.symm)

/-- Two transverse Lagrangian planes in the tangent space of `Y`, a complex space of dimension `d`,
with lifts of their squared phases have a degree. -/
theorem IsKahlerPotential.exists_hasMaslovDegree (hΦ : IsKahlerPotential Φ) {T : Submodule ℂ E}
    [FiniteDimensional ℂ T] (hT : finrank ℂ T = d) (hY : T.restrictScalars ℝ = tangent Y y)
    (hΛ₀ : Λ₀ ≤ tangent Y y) (hΛ₁ : Λ₁ ≤ tangent Y y)
    (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, kahlerForm Φ y v w = 0)
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, kahlerForm Φ y v w = 0) (h : Λ₀ ⊓ Λ₁ = ⊥)
    {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} (h₀ : HasSquaredPhase η Λ₀ (Circle.exp (2 * Real.pi * a₀)))
    (h₁ : HasSquaredPhase η Λ₁ (Circle.exp (2 * Real.pi * a₁))) :
    ∃ k : ℤ, HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k := by
  have hd : ∀ {Λ : Submodule ℝ E} {z : Circle}, HasSquaredPhase η Λ z → finrank ℝ Λ = d :=
    fun ⟨b, _⟩ => by rw [finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨c, hc⟩ := hΦ.exists_core y
  obtain ⟨e, α, he, hs, hα, rfl, rfl⟩ := exists_angles_of_core c hT (hY ▸ hΛ₀) (hY ▸ hΛ₁) (hd h₀)
    (hd h₁) (fun v hv w hw => by simp [hc, hω₀ v hv w hw])
    (fun v hv w hw => by simp [hc, hω₁ v hv w hw]) h
  obtain ⟨m, hm⟩ := phase_rotated he h₀ h₁
  refine ⟨m + d, d, e, α, he, hs ▸ hY, hα, rfl, rfl, ?_⟩
  push_cast
  linarith

end Planes

variable [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {L₀ L₁ : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {θ₀ θ₁ : E → ℝ} (hΦ : IsKahlerPotential Φ)
include hΦ

/-- **The degrees of the common points.**  Two transverse graded Lagrangian submanifolds have Maslov
degrees at their common points. -/
theorem IsKahlerPotential.exists_maslovDegree (hι : IsKahlerEmbedding (d := d) ι)
    (hL₀ : L₀ ⊆ range ι) (hL₁ : L₁ ⊆ range ι)
    (hω₀ : ∀ y ∈ L₀, ∀ v ∈ tangent L₀ y, ∀ w ∈ tangent L₀ y, kahlerForm Φ y v w = 0)
    (hω₁ : ∀ y ∈ L₁, ∀ v ∈ tangent L₁ y, ∀ w ∈ tangent L₁ y, kahlerForm Φ y v w = 0)
    (hθ₀ : IsGrading η L₀ θ₀) (hθ₁ : IsGrading η L₁ θ₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) :
    ∃ deg : M → ℤ, ∀ z ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, HasMaslovDegree (range ι) (ι z)
      (tangent L₀ (ι z)) (θ₀ (ι z)) (tangent L₁ (ι z)) (θ₁ (ι z)) (deg z) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have h : ∀ z ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, ∃ k : ℤ, HasMaslovDegree (range ι) (ι z)
      (tangent L₀ (ι z)) (θ₀ (ι z)) (tangent L₁ (ι z)) (θ₁ (ι z)) k := fun z hz => by
    refine hΦ.exists_hasMaslovDegree (T := LinearMap.range (complexDifferential hι z)) (d := d)
      ?_ ?_ (Submodule.span_mono (tangentConeAt_mono hL₀))
      (Submodule.span_mono (tangentConeAt_mono hL₁)) (hω₀ _ hz.1) (hω₁ _ hz.2) (ht _ hz)
      (hθ₀.2 _ hz.1) (hθ₁.2 _ hz.2)
    · rw [LinearMap.finrank_range_of_inj (f := complexDifferential hι z)
        (injective_mfderiv_of_isKahlerEmbedding hι z)]
      simp
    · ext w
      exact (mem_tangent_range_iff hι).symm
  choose! deg hdeg using h
  exact ⟨deg, hdeg⟩

/-- **Admissible paths are tamed by the form of the potential.** -/
theorem IsKahlerPotential.isTamedPath {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    (hJ : IsFloerPath Φ ι J)
    (h₀ : ∀ y ∈ L₀, ∀ v ∈ tangent L₀ y, ∀ w ∈ tangent L₀ y, kahlerForm Φ y v w = 0)
    (h₁ : ∀ y ∈ L₁, ∀ v ∈ tangent L₁ y, ∀ w ∈ tangent L₁ y, kahlerForm Φ y v w = 0) :
    Orientation.IsTamedPath (ι ⁻¹' L₀) (ι ⁻¹' L₁) J := by
  have hι := hJ.2.2.2
  have h2 := contDiff_infty.1 hΦ.contDiff 2
  have h : ∀ (x : M) (v w : Fin d → ℂ), potentialKahlerForm ι Φ x v w = inducedForm Φ ι x v w :=
    fun x v w => (potentialKahlerForm_apply hΦ.contDiff x v w).trans (kahlerForm_eq h2).symm
  refine ⟨hJ.1, fun x => ⟨_, isTamingForm_potentialKahlerForm hι hΦ.contDiff
    (fun y _ v _ hv => hΦ.levi_pos y hv) x, fun s hs v hv => ?_, fun hx v hv w hw => ?_,
    fun hx v hv w hw => ?_⟩⟩ <;> rw [h]
  · exact (hJ.2.1 s hs x v v).2 hv
  · exact h₀ _ hx _ (differentialAt_mem_tangent hι hv) _ (differentialAt_mem_tangent hι hw)
  · exact h₁ _ hx _ (differentialAt_mem_tangent hι hv) _ (differentialAt_mem_tangent hι hw)

/-- **The indices of a regular path.**  The holomorphic discs of a regular path between two graded
Lagrangian submanifolds have the differences of the Maslov degrees as indices. -/
theorem IsKahlerPotential.hasIndices {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    (hJ : IsRegularPath Φ ι J L₀ L₁) (hη : IsVolumeFormOn (range ι) η) (hL₀ : L₀ ⊆ range ι)
    (hL₁ : L₁ ⊆ range ι) (hs₀ : HigherBord.IsSubmanifold d L₀)
    (hs₁ : HigherBord.IsSubmanifold d L₁)
    (hω₀ : ∀ y ∈ L₀, ∀ v ∈ tangent L₀ y, ∀ w ∈ tangent L₀ y, kahlerForm Φ y v w = 0)
    (hω₁ : ∀ y ∈ L₁, ∀ v ∈ tangent L₁ y, ∀ w ∈ tangent L₁ y, kahlerForm Φ y v w = 0)
    (hθ₀ : IsGrading η L₀ θ₀) (hθ₁ : IsGrading η L₁ θ₁) {deg : M → ℤ}
    (hdeg : ∀ z ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, HasMaslovDegree (range ι) (ι z)
      (tangent L₀ (ι z)) (θ₀ (ι z)) (tangent L₁ (ι z)) (θ₁ (ι z)) (deg z)) :
    HasIndices J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hι := hJ.1.2.2.2
  refine (isStraightPair_preimage hι hs₀ hs₁ hL₀ hL₁ hJ.2.1).hasIndices
    (hΦ.isTamedPath hJ.1 hω₀ hω₁) (isAlmostComplexPath_complexStructurePath hι)
    (isPhasedPair_pullbackVolume hι hη hθ₀ hθ₁) (fun z hz => ?_) hJ.2.2
  obtain ⟨d', e, α, he, hs, hα, h0, h1, hk⟩ := hdeg z hz
  exact exists_isEndBasis_of_angles hι hs₀ hs₁ hL₀ hL₁ hz he hs hα h0 h1 hk

end KahlerPotential
