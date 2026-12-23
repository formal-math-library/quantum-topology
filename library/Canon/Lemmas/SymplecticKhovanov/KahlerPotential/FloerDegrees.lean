/-
The degrees of the generators of a Floer complex for a Kähler potential.
-/
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.ModTwoReduction
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.SquareZero
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Flattening
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Degrees
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.HamiltonianPath

/-!
# Degrees in the Floer complex of a potential

Every generator has one degree, a rigid strip leads from a generator to one whose degree is smaller
by one, and so the differential raises the degree by one, over every commutative ring.

## Main results

* `KahlerPotential.FloerData.exists_isGrading`: the second submanifold after the isotopy.
* `KahlerPotential.FloerData.existsUnique_hasDegree`
* `KahlerPotential.FloerData.map_differentialOver_le`
-/

open EmbeddedKahler Function HeegaardFloer SeidelSmith Set

namespace SeidelSmith

/-- The members of a path of submanifolds that are exact for potentials are exact. -/
theorem IsPotentialPath.isExactFor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} {F : ℝ → Set E} {Φ : ℝ → E → ℝ} {L : Set E} {f : ℝ → E → E}
    (hf : IsPotentialPath d F Φ L f) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsExactFor (Φ r) (f r '' L) := by
  obtain ⟨k, hk, he⟩ := (hf.member hr).exact
  refine ⟨k r, hk.comp (contDiff_prodMk_right r), fun y hy v hv => ?_⟩
  simpa using he r hr y hy v hv

end SeidelSmith

namespace KahlerPotential

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Φ : E → ℝ}
  {Y L L₀ L₁ : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ θ₀ θ₁ : E → ℝ}

/-- A graded compact exact Lagrangian is a submanifold of the dimension of the volume forms. -/
theorem IsCompactExactLagrangian.isSubmanifold_of_isGrading (h : IsCompactExactLagrangian Φ Y L)
    (hθ : IsGrading η L θ) : HigherBord.IsSubmanifold d L := by
  have := h.isSymplecticSubmanifold.finiteDimensional
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨e, he, -⟩ := h.exists_isSubmanifold
  rcases L.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact fun y hy => hy.elim
  · obtain ⟨b, -⟩ := hθ.2 y hy
    have h1 := Module.finrank_eq_card_basis b
    rw [finrank_tangent_of_isSubmanifold he hy, Fintype.card_fin] at h1
    exact h1 ▸ he

/-- A compact exact Lagrangian submanifold is exact for the potential. -/
theorem IsCompactExactLagrangian.isExactFor (h : IsCompactExactLagrangian Φ Y L) :
    IsExactFor Φ L :=
  let ⟨k, hk, hL⟩ := h.exists_primitive
  ⟨k, hk, fun y hy v hv => (hL y hy v hv).symm⟩

namespace FloerData

variable (D : FloerData Φ Y η L₀ θ₀ L₁ θ₁)

/-- **The second submanifold after the isotopy** is compact, exact and graded. -/
theorem exists_isGrading :
    IsCompact (D.flow 1 '' L₁) ∧ D.flow 1 '' L₁ ⊆ Y ∧ HigherBord.IsSubmanifold d (D.flow 1 '' L₁) ∧
      IsExactFor Φ (D.flow 1 '' L₁) ∧ ∃ θ, IsGrading η (D.flow 1 '' L₁) θ ∧
        ∀ y ∈ L₁, θ (D.flow 1 y) = D.grading y 1 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hL := D.isCompactExactLagrangian_snd
  have hΘ := D.isHamiltonianFlow.1
  have := hL.isSymplecticSubmanifold.finiteDimensional
  obtain ⟨f, hf, hfΘ⟩ := hΘ.exists_isPotentialPath hL.isCompact hL.subset
    (hL.isSubmanifold_of_isGrading D.isGrading_snd) hL.isExactFor
  have hm := hf.member h1
  have he := hf.isExactFor h1
  rw [image_congr fun y hy => hfΘ y hy 1 h1] at hm he
  obtain ⟨Θ, hΘs, hΘ0, hΘt, hΘf⟩ := hΘ.exists_eqOn_flow hL.isCompact hL.subset
  have hi : ∀ y ∈ L₁, Θ 1 0 (D.flow 1 y) = y := fun y hy => by
    rw [hΘf y hy 1 h1, hΘt, hΘ0]
  have hc : Continuous (Θ 1 0) := hΘs.continuous.comp (by fun_prop : Continuous fun y : E =>
    ((1 : ℝ), (0 : ℝ), y))
  refine ⟨hm.isCompact, fun y hy => hm.mapsTo 1 h1 hy, hm.isSubmanifold, he,
    fun z => D.grading (Θ 1 0 z) 1, ⟨D.continuousOn_grading.comp
      (hc.prodMk continuous_const).continuousOn ?_, ?_⟩, fun y hy => by simp only [hi y hy]⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨by simpa only [hi y hy], h1⟩
  · rintro _ ⟨y, hy, rfl⟩
    simpa only [hi y hy] using D.hasSquaredPhase y hy 1 h1

/-- The degrees of the generators are the values of a function, whose differences are the indices of
the discs. -/
theorem exists_degree : ∃ deg : D.M → ℤ,
    (∀ (x : D.Generator) (k : ℤ), D.HasDegree x k ↔ deg x.1 = k) ∧
      HasIndices D.J D.firstSet D.secondSet deg := by
  have hL := D.isCompactExactLagrangian_fst
  have := hL.isSymplecticSubmanifold.finiteDimensional
  have hΦ := D.isKahlerPotential
  obtain ⟨hc, hY, hs, he, θ, hθ, hg⟩ := D.exists_isGrading
  have hω : ∀ {K : Set E}, HigherBord.IsSubmanifold d K → IsExactFor Φ K →
      ∀ y ∈ K, ∀ v ∈ tangent K y, ∀ w ∈ tangent K y, kahlerForm Φ y v w = 0 :=
    fun hK he y hy v hv w hw => (kahlerForm_eq (contDiff_infty.1 hΦ.contDiff 2)).trans
      (he.kahlerFormOf_eq_zero hK hΦ.contDiff hy hv hw)
  have hs₀ := hL.isSubmanifold_of_isGrading D.isGrading_fst
  have hη := D.isVolumeFormOn
  rw [← D.range_eq] at hη
  replace hY := hY.trans_eq D.range_eq.symm
  have hY₀ := hL.subset.trans_eq D.range_eq.symm
  obtain ⟨deg, hdeg⟩ := hΦ.exists_maslovDegree D.isRegularPath.1.2.2.2 hY₀ hY hL.kahlerForm_eq_zero
    (hω hs he) D.isGrading_fst hθ D.isRegularPath.2.1
  refine ⟨deg, fun x k => ?_, hΦ.hasIndices D.isRegularPath hη hY₀ hY hs₀ hs hL.kahlerForm_eq_zero
    (hω hs he) D.isGrading_fst hθ hdeg⟩
  have hx := hdeg x.1 x.2
  rw [D.range_eq] at hx
  constructor
  · rintro ⟨y, hy, hyx, h⟩
    rw [← hg y hy, hyx] at h
    exact hasMaslovDegree_unique hx h
  · rintro rfl
    obtain ⟨y, hy, hyx⟩ := x.2.2
    refine ⟨y, hy, hyx, ?_⟩
    rw [← hg y hy, hyx]
    exact hx

/-- **Every generator has exactly one degree.** -/
theorem existsUnique_hasDegree (x : D.Generator) : ∃! k, D.HasDegree x k := by
  obtain ⟨deg, h, -⟩ := D.exists_degree
  exact ⟨deg x.1, (h x _).2 rfl, fun k hk => ((h x k).1 hk).symm⟩

/-- **The generators are finite in number.** -/
theorem finite_generator : Finite D.Generator := by
  have hL := D.isCompactExactLagrangian_fst
  have := hL.isSymplecticSubmanifold.finiteDimensional
  obtain ⟨hc, -, hs, -⟩ := D.exists_isGrading
  exact ((finite_inter_of_transverse (hL.isSubmanifold_of_isGrading D.isGrading_fst) hs
    hL.isCompact hc D.isRegularPath.2.1).preimage
      D.isRegularPath.1.2.2.2.1.isEmbedding.injective.injOn).to_subtype

variable {D} in
/-- **A rigid strip lowers the degree by one** from its end at `-∞` to the one at `+∞`. -/
theorem hasDegree_add_one {x y : D.Generator} {k : ℤ} (hk : D.HasDegree y k)
    (h : (rigidStrips D.J D.firstSet D.secondSet x.1 y.1).Nonempty) : D.HasDegree x (k + 1) := by
  obtain ⟨deg, hdeg, hi⟩ := D.exists_degree
  obtain ⟨O, hO⟩ := h
  rw [hi.rigidStrips_eq D.isRegularPath.1.1 x.2 y.2] at hO
  have h1 := (hdeg y k).1 hk
  have h2 := hO.1
  exact (hdeg x _).2 (by omega)

/-- **The differential over a ring raises the degree by one.** -/
theorem map_differentialOver_le (R : Type) [CommRing R]
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet) (k : ℤ) :
    (Finsupp.supported R R {x | D.HasDegree x k}).map (D.differentialOver R o) ≤
      Finsupp.supported R R {x | D.HasDegree x (k + 1)} := by
  rw [Submodule.map_le_iff_le_comap, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have := D.finite_generator
  rw [SetLike.mem_coe, Submodule.mem_comap, differentialOver, Finsupp.linearCombination_single,
    one_smul, finsum_eq_sum_of_support_subset _
      (s := (toFinite _ : (univ : Set D.Generator).Finite).toFinset) (by simp)]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases h : o.signedCount D.J x y (fun _ => True) = 0
  · simp [h]
  refine Finsupp.single_mem_supported _ _ (hasDegree_add_one hy
    (nonempty_iff_ne_empty.2 fun he => h ?_))
  refine finsum_eq_zero_of_forall_eq_zero fun φ => (if_pos trivial).trans
    (finsum_mem_eq_zero_of_forall_eq_zero fun O _ =>
      KhovanovStudies.SymplecticKhovanov.diskSign_eq_zero o (he ▸ notMem_empty O))

end FloerData

end KahlerPotential
