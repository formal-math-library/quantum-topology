/-
The corrected number of irreducible meetings of two families of maps of representation spaces.
-/
import Canon.Lemmas.Walker.Exchange.CleanNumber
import Canon.Lemmas.Walker.Exchange.Families
import Canon.Lemmas.Walker.Exchange.Middle
import Canon.Lemmas.Walker.Exchange.StratifiedFamily
import Canon.Lemmas.Walker.WallCrossing.AngleSign
import Canon.Lemmas.Walker.WallCrossing.CommonCharacters

/-!
# The exchange for two families of maps

Let `f t` and `h t` be smooth families of maps from the representations of two free groups of rank
`g` to those of a surface group, which commute with conjugation and have smooth left inverses.  For
the times `t` in an interval they have finitely many abelian representations in common, and the
velocities of diagonal representations are transverse there, with the right orientation.  Then the
number of common irreducible classes, corrected by the arguments of the normal vectors, does not
depend on the time, nor on twists along a list of curves, as long as the two maps meet cleanly.

## Main result

* `ComparisonTheorems.Walker.compactIntersectionNumber_sub_sum_argument_eq`
-/

open Matrix SU2Rep Topology Filter Set Function WittenVolume Casson.HeegaardSign
  Casson.IsCassonOrientation
open scoped Manifold ContDiff Real

namespace ComparisonTheorems.Walker

variable {g m : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]
  {a b : Fin g → F} {p : F →* Γ} [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
  [HasTraceCharts Γ (6 * g - 6)]

/-- **The exchange for two families of maps.**  At any two positions `q` and `q'`, each with a time
and the times of the twists, at which the maps meet cleanly, the number of common irreducible
classes minus half of the sum of the indices of the common abelian representations is the same. -/
theorem compactIntersectionNumber_sub_sum_argument_eq {B : FreeGroupBasis (Fin g ⊕ Fin g) F}
    (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i)) (hp : Surjective p)
    (hab : IsStandardGenerators (p ∘ a) (p ∘ b)) {T : Fin m → HandleCurve Γ g}
    (hT : ∀ j, (T j).IsPositive (p ∘ a) (p ∘ b)) (hTd : IsDetecting T)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation (p ∘ a) (p ∘ b) oS)
    {f : ℝ → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {h : ℝ → (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t σ, E (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t τ, E (t, fun i p q => (τ (δ i)).1 p q) = fun p q => (h t τ γ).1 p q)
    (hfc : ∀ t k σ, f t (SU2Rep.conj k σ) = SU2Rep.conj k (f t σ))
    (hhc : ∀ t k τ, h t (SU2Rep.conj k τ) = SU2Rep.conj k (h t τ))
    (hfl : ∀ t i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ σ, L (fun l p q => (f t σ (δ l)).1 p q) = fun p q => (σ (x₁ i)).1 p q)
    (hhl : ∀ t i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ τ, L (fun l p q => (h t τ (δ l)).1 p q) = fun p q => (τ (x₂ i)).1 p q)
    {J : Set ℝ} (hJ : J.OrdConnected) {κ : Type*} [Fintype κ] {χ : κ → J → Γ →* Circle}
    {α : κ → J → G₁ →* Circle} {β : κ → J → G₂ →* Circle}
    (hα : ∀ k (t : J), f t (abelianRep (α k t)) = abelianRep (χ k t))
    (hβ : ∀ k (t : J), h t (abelianRep (β k t)) = abelianRep (χ k t))
    (hinj : ∀ t, Injective fun k => χ k t)
    (hall : ∀ t : J, ∀ χ', abelianRep χ' ∈ range (f t) → abelianRep χ' ∈ range (h t) →
      ∃ k, χ k t = χ')
    (hD : ∀ k (t : J), ∃ D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ,
      HasAngleMatrix (standardTuple (p ∘ a) (p ∘ b)) (f t) x₁ (abelianRep (α k t))
        (of fun p j => D p (sides g (Sum.inl j))) ∧
      HasAngleMatrix (standardTuple (p ∘ a) (p ∘ b)) (h t) x₂ (abelianRep (β k t))
        (of fun p j => -D p (sides g (Sum.inr j))) ∧ 0 < (-1) ^ g * D.det)
    (hcentral : ∀ k, (∀ t γ, (χ k t γ : ℂ) ^ 2 = 1) ∨ ∀ t, ∃ γ, (χ k t γ : ℂ) ^ 2 ≠ 1)
    (h₀ : ∀ k (t : J), (∀ γ, (χ k t γ : ℂ) ^ 2 = 1) →
      MeetCleanly (range (f t)) (range (h t)) (χ k t))
    {v : κ → J → Additive F →+ ℝ} (hχ : ∀ k t, (χ k t).comp p = character (v k t))
    (hv : ∀ k γ, Continuous fun t => v k t γ)
    {V : κ → C(J × (Fin m → ℝ), unitaryGroup (Fin g) ℂ)} {W : κ → C(J, unitaryGroup (Fin g) ℂ)}
    (hV : ∀ k q, HasMatrix a b (v k q.1) (V k q).1
      (normalVectors ((fun ρ => ρ.comp p) '' (twistProd T q.2 '' range (f q.1)))
        (character (v k q.1))))
    (hW : ∀ k t, HasMatrix a b (v k t) (W k t).1
      (normalVectors ((fun ρ => ρ.comp p) '' range (h t)) (character (v k t))))
    {A : κ → C(J × (Fin m → ℝ), ℝ)} {D : κ → C(J, ℝ)}
    (hA : ∀ k q, unitaryDet (V k q) = Circle.exp (2 * π * A k q))
    (hD' : ∀ k t, unitaryDet (W k t) = Circle.exp (2 * π * D k t))
    {q q' : J × (Fin m → ℝ)}
    (hq : ∀ k, MeetCleanly (twistProd T q.2 '' range (f q.1)) (range (h q.1)) (χ k q.1))
    (hq' : ∀ k, MeetCleanly (twistProd T q'.2 '' range (f q'.1)) (range (h q'.1)) (χ k q'.1))
    {R R' : irreducibleLocus G₁ → irreducibleLocus Γ}
    {S S' : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hR : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (R ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (twistProd T q.2 (f q.1 σ)))
    (hR' : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (R' ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (twistProd T q'.2 (f q'.1 σ)))
    (hS : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (S ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (h q.1 τ))
    (hS' : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (S' ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (h q'.1 τ)) :
    (compactIntersectionNumber o₁ o₂ oS R S : ℝ) -
        (∑ k, (A k q - D k q.1 - phase (1 - ((W k q.1)⁻¹ * V k q).1) / π)) / 2 =
      compactIntersectionNumber o₁ o₂ oS R' S' -
        (∑ k, (A k q' - D k q'.1 - phase (1 - ((W k q'.1)⁻¹ * V k q').1) / π)) / 2 := by
  have : PreconnectedSpace J := Subtype.preconnectedSpace hJ.isPreconnected
  have hft := fun t : ℝ => exists_contDiff_of_family hf t
  have hht := fun t : ℝ => exists_contDiff_of_family hh t
  have hfi : ∀ t, Injective (f t) := fun t => injective_of_leftInverse (hfl t)
  have hhi : ∀ t, Injective (h t) := fun t => injective_of_leftInverse (hhl t)
  -- the twisted maps
  have hΦ : ∀ s : Fin m → ℝ, IsStratifiedIsotopy fun t => twistProd T fun j => t * s j :=
    isStratifiedIsotopy_twistProd T
  have hΦ1 : ∀ s : Fin m → ℝ, (twistProd T fun j => 1 * s j) = twistProd T s := fun s => by
    simp only [one_mul]
  have hTs : ∀ s : Fin m → ℝ, IsSmoothFamily fun _ ρ => twistProd T s ρ := fun s => by
    have h1 := ((hΦ s).isStratifiedFamily.reparam (τ := fun _ : ℝ => (1 : ℝ)) contDiff_const).smooth
    simp only [one_mul] at h1
    exact h1
  have hTc : ∀ s k ρ, twistProd T s (SU2Rep.conj k ρ) = SU2Rep.conj k (twistProd T s ρ) :=
    fun s k ρ => by simpa only [hΦ1] using (hΦ s).map_conj 1 k ρ
  have hTr : ∀ s χ', twistProd T s (abelianRep χ') = abelianRep χ' := fun s χ' => by
    simpa only [hΦ1] using (hΦ s).map_reducible 1 (not_isIrreducible_abelianRep χ')
  have hTi : ∀ s ρ, SU2Rep.IsIrreducible ρ → SU2Rep.IsIrreducible (twistProd T s ρ) :=
    fun s ρ hρ => by simpa only [hΦ1] using ((hΦ s).isIrreducible_iff 1).2 hρ
  -- the maps of classes
  have hfir : ∀ t σ, SU2Rep.IsIrreducible σ → SU2Rep.IsIrreducible (f t σ) := fun t σ hσ =>
    isIrreducible_of_eq (ψ := id) (hfc t) (fun _ _ => rfl) (hfi t) rfl hσ
  have hhir : ∀ t τ, SU2Rep.IsIrreducible τ → SU2Rep.IsIrreducible (h t τ) := fun t τ hτ =>
    isIrreducible_of_eq (ψ := id) (hhc t) (fun _ _ => rfl) (hhi t) rfl hτ
  choose P hP using fun s => exists_classFamily (f := fun t σ => twistProd T s (f t σ))
    (fun t k σ => by rw [hfc, hTc]) fun t σ hσ => hTi _ _ (hfir t σ hσ)
  obtain ⟨H, hH⟩ := exists_classFamily (f := h) hhc hhir
  have hPR : (fun a => P q.2 (q.1, a)) = R := by
    funext ⟨a, σ, ha, hσ⟩
    subst ha
    exact Subtype.ext ((hP _ _ σ _).trans (hR σ _).symm)
  have hPR' : (fun a => P q'.2 (q'.1, a)) = R' := by
    funext ⟨a, σ, ha, hσ⟩
    subst ha
    exact Subtype.ext ((hP _ _ σ _).trans (hR' σ _).symm)
  have hHS : (fun b => H (q.1, b)) = S := by
    funext ⟨b, τ, hb, hτ⟩
    subst hb
    exact Subtype.ext ((hH _ τ _).trans (hS τ _).symm)
  have hHS' : (fun b => H (q'.1, b)) = S' := by
    funext ⟨b, τ, hb, hτ⟩
    subst hb
    exact Subtype.ext ((hH _ τ _).trans (hS' τ _).symm)
  have h₁ : ∀ k (t : J), IsRegularAt (range (f t)) (χ k t) := fun k t =>
    isRegularAt_range_of_leftInverse (hft t) (hfc t) x₁ (hfl t) (hα k t)
  have h₂ : ∀ k (t : J), IsRegularAt (range (h t)) (χ k t) := fun k t =>
    isRegularAt_range_of_leftInverse (hht t) (hhc t) x₂ (hhl t) (hβ k t)
  have key := sub_sum_argument_eq ha hb hp (T := T)
    (fun j χ z w hz hw => hermitianForm_eq_of_foxSum_eq (hT j) hz hw)
    (Q₁ := fun t : J => range (f t)) (Q₂ := fun t : J => range (h t)) hχ hv h₁ h₂ hcentral hV hW hA
    hD'
    (N := fun q => (compactIntersectionNumber o₁ o₂ oS (fun a => P q.2 (q.1, a))
      fun b => H (q.1, b) : ℝ)) (w := fun _ => 1 / 2) ?_ ?_ ?_ hq hq'
  · simpa only [hPR, hPR', hHS, hHS', one_div, ← div_eq_inv_mul, ← Finset.sum_div] using key
  · -- the number is constant while the positions are clean
    intro t s hts
    obtain ⟨ε, hε, hts⟩ := Metric.eventually_nhds_iff.1 hts
    refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t' ht' => ?_⟩
    refine congrArg (Int.cast : ℤ → ℝ) (compactIntersectionNumber_eq_of_isCleanPair
      ((hTs s).comp_smoothFamily hf) hh (fun t k σ => by rw [hfc, hTc]) hhc
      (fun t => (twistProd T s).injective.comp (hfi t)) hhi (F := P s) (H := H) (hP s) hH
      (surjective_lift_standardTuple hab) x₁ x₂ fun u hu σ τ hm hσ => ?_)
    have huJ : u ∈ J := hJ.uIcc_subset t'.2 t.2 hu
    have hut : dist (⟨u, huJ⟩ : J) t < ε := by
      refine lt_of_le_of_lt ?_ ht'
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_sub_comm (t' : ℝ)]
      exact abs_sub_right_of_mem_uIcc hu
    have h3 := isCleanPair_isotopy_of_meetCleanly (hΦ s) (t := 1) (hft u) (hht u) (hfc u) (hhc u)
      (hfl u) (hhl u) (fun k => hα k ⟨u, huJ⟩) (fun k => hβ k ⟨u, huJ⟩) (hall ⟨u, huJ⟩)
      (y := standardTuple (p ∘ a) (p ∘ b)) (fun k => ?_) (by simpa only [hΦ1] using hts hut)
      (ρ := σ) (ψ := τ) (by simpa only [hΦ1] using hm) hσ
    · simpa only [hΦ1] using h3
    · obtain ⟨D, hD₁, hD₂, hD₀⟩ := hD k ⟨u, huJ⟩
      exact ⟨D, hD₁, hD₂, fun h4 => by simp [h4] at hD₀⟩
  · intro t s i r₁ r₂ h12 hc₁ hc₂
    have h3 := compactIntersectionNumber_twistProd T s i x₁ x₂ (hft t) (hht t) (hfc t) (hhc t)
      (hfl t) (hhl t) (F := fun z => P (update s i z.1) (t, z.2)) (H := fun b => H (t, b))
      (fun r => hP (update s i r) t) (hH t) ho₁ ho₂
      (isSymplecticOrientation_of_foxSum_eq (T i).isStandardGenerators
        (fun f => (hT i f).symm) hoS) (hinj t) (fun k => hα k t) (fun k => hβ k t) (hall t)
      (fun k => (hT i).exists_angleMatrix hab
        (fun γ => by rw [hα]; simp [abelianRep, Gauge.coe_torusSU2])
        (fun γ => by rw [hβ]; simp [abelianRep, Gauge.coe_torusSU2]) (hD k t)) h12 hc₁ hc₂
    refine h3.trans ?_
    rw [← Finset.mul_sum, one_div, ← div_eq_inv_mul]
    push_cast
    rfl
  · intro t
    obtain ⟨s, -, hs⟩ := hTd.exists_meetCleanly (fun k => h₁ k t) (fun k => h₂ k t)
      (fun k => h₀ k t) (S := fun _ => univ) fun _ => infinite_univ
    exact ⟨s, hs⟩

end ComparisonTheorems.Walker
