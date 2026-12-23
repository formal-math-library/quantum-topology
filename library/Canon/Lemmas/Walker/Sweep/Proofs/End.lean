/-
The end of the sweep, for the intersection numbers of a moved handlebody.
-/
import Canon.Lemmas.Walker.Sweep.Classes
import Canon.Lemmas.Walker.Sweep.CompactPieces
import Canon.Lemmas.Walker.Sweep.Corner
import Canon.Lemmas.Walker.Sweep.Proofs.CornerAvoidance

/-!
# The intersection number at the end of the sweep

Let `Γ` be the group of a Heegaard surface with standard generators `a`, `b`.  A stratified isotopy
moves the representations that extend to one handlebody.  At the end of the sweep the other
handlebody is bent into the pairs `(A, e)` and `(-e, A⁻¹)` on one handle, where `e` is `1` or `-1`,
and into pairs near the corner `(-e, e)`.  If it is bent far enough, the intersection number is the
sum of those with the handlebodies of the two slopes.

## Main results

* `ComparisonTheorems.Walker.Sweep.exists_forall_not_isNearCorner`: the moved representations stay away
  from the corner.
* `ComparisonTheorems.Walker.Sweep.exists_forall_compactIntersectionNumber_bend_eq_add`: the intersection
  number is a sum.
-/

open Function Matrix Set SU2Rep
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {e : ℝ}

/-- Sliding the inverse gives the inverse. -/
theorem slide_inv (t : ℝ) (A : specialUnitaryGroup (Fin 2) ℂ) : slide t A⁻¹ = (slide t A)⁻¹ := by
  have hd : slideDet t A⁻¹ = slideDet t A := by rw [slideDet, halfTrace_inv, slideDet]
  by_cases h : slideDet t A = 0
  · rcases eq_one_or_of_slideDet_eq_zero h with rfl | rfl
    · simp
    · exact (inv_slide_eq_slide (by simp) A A⁻¹).symm
  · refine Subtype.ext ?_
    rw [coe_slide (hd ▸ h), hd, halfTrace_inv, coe_inv, coe_inv, coe_slide h, star_add, star_smul,
      star_smul, star_one]
    simp

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} {a b : Fin g → Γ} {i : Fin g}
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {j : Γ →* G}

/-- **Distance from the corner**, for both signs. -/
theorem exists_forall_not_isNearCorner (he : |e| = 1) (hΦ : IsStratifiedIsotopy Φ) (t₀ : ℝ)
    (hj : Surjective j) (x : FreeGroupBasis (Fin g) G)
    (hb : ∀ w : G →* Multiplicative ℝ, (∀ k, w (j (b k)) = 1) → w = 1)
    (h₁ : ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ, SU2Rep.IsIrreducible σ →
      Φ t₀ (σ.comp j) (a i) = slide (-e) 1 → Φ t₀ (σ.comp j) (b i) = slide e 1 →
        ∃ k ≠ i, Φ t₀ (σ.comp j) (b k) ≠ 1)
    (h₂ : ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
      (∃ γ, (χ γ : ℂ) ^ 2 ≠ 1) → (χ (a i) : ℂ) = -e → (χ (b i) : ℂ) = e →
      (∀ k, k ≠ i → (χ (b k) : ℂ) = 1) →
      ∀ z ∈ normalVectors
        (Φ t₀ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) χ,
        (∀ k, k ≠ i → z (b k) = 0) → 0 ≤ (z (a i) * conj (z (b i))).re →
          ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1)) :
    ∃ ε > 0, ∀ ε' < ε, ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ,
      SU2Rep.IsIrreducible (Φ t₀ (σ.comp j)) →
        ¬IsNearCorner a b i e ε' (Φ t₀ (σ.comp j)) := by
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
  · obtain ⟨ε, hε, h⟩ := exists_corner_bound hΦ t₀ hj x hb i (u := a i) (v := b i)
      (by simpa using h₁) (by simpa using h₂)
    refine ⟨ε, hε, fun ε' hε' σ hσ ⟨hbk, A, s, hs, t, ht, hA, hB, h1, h2⟩ => ?_⟩
    rw [one_mul] at hA hB h1 h2
    rcases h σ hσ hbk A s hs t ht hA hB with h3 | h3 <;> linarith
  · obtain ⟨ε, hε, h⟩ := exists_corner_bound hΦ t₀ hj x hb i (u := b i) (v := a i)
      (fun σ hσ h3 h4 => h₁ σ hσ (by simpa using h4) (by simpa using h3))
      fun χ hχ hχ2 h3 h4 h5 z hz hz0 h6 => h₂ χ hχ hχ2 (by simpa using h4) (by simpa using h3) h5 z
        hz hz0 (by rwa [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm])
    refine ⟨ε, hε, fun ε' hε' σ hσ ⟨hbk, A, s, hs, t, ht, hA, hB, h1, h2⟩ => ?_⟩
    rw [neg_one_mul, neg_neg] at hA
    rw [neg_one_mul, ← slide_inv] at hB
    rcases h σ hσ hbk A⁻¹ t ht s hs hB (by rw [slide_inv, inv_inv, hA]) with h3 | h3 <;> linarith

variable {G₂ : Type*} [Group G₂] {v₁ v₂ : irreducibleLocus G₂ → irreducibleLocus Γ}

/-- The first of the two slopes covers the corner. -/
theorem corner_subset_range_fst (hab : IsStandardGenerators a b) (x₂ : FreeGroupBasis (Fin g) G₂)
    (hv₁ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₂), (v₁ ⟨RepSpace.mk σ, hσ⟩).1 =
      RepSpace.mk (sideRep hab i id (slide e) (σ ∘ x₂))) (he : |e| = 1)
    (u : specialUnitaryGroup (Fin 2) ℂ) : corner a b i u (slide e 1) ⊆ range v₁ := by
  rintro ⟨_, hρ⟩ ⟨ρ, rfl, -, hbi, hbk⟩
  let σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ := x₂.lift fun k => ρ (a k)
  have hσ : ∀ k, σ (x₂ k) = ρ (a k) := fun k => by simp [σ]
  have e1 : sideRep hab i id (slide e) (σ ∘ x₂) = ρ := by
    refine hab.hom_ext_tuple ?_
    rw [sideRep_comp hab (commute_slide (Commute.refl _) e)]
    funext ⟨k, l⟩
    rcases eq_or_ne k i with rfl | hk <;> fin_cases l <;>
      simp [sideTuple, slide_eq_slide he (ρ (a _)) 1, *]
  have hirr : SU2Rep.IsIrreducible σ := by
    refine isIrreducible_of_commute (surjective_lift_standardTuple hab) ?_
      (mk_mem_irreducibleLocus_iff.1 hρ)
    rintro B hB ⟨k, l⟩
    fin_cases l
    · exact hσ k ▸ hB (x₂ k)
    · change Commute B (ρ (b k))
      rcases eq_or_ne k i with rfl | hk
      · rw [hbi, slide_eq_slide he 1 B]
        exact commute_slide (Commute.refl B) e
      · rw [hbk k hk]
        exact Commute.one_right B
  exact ⟨⟨_, σ, rfl, hirr⟩, Subtype.ext ((hv₁ σ _).trans (congrArg RepSpace.mk e1))⟩

/-- **The end of the sweep.**  Let `r` be the map of classes of the handlebody that moves, and `v₁`,
`v₂` those of the handlebodies of two slopes, one of them moved by a central character.  If their
meetings with `r` form compact sets, the intersection number of `r` with a bent side is the sum of
those with `v₁` and `v₂`, if it is bent far enough. -/
theorem exists_forall_compactIntersectionNumber_bend_eq_add [HasTraceCharts G (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)] (hab : IsStandardGenerators a b)
    (he : |e| = 1) (hΦ : IsStratifiedIsotopy Φ) (hj : Surjective j) (x : FreeGroupBasis (Fin g) G)
    (x₂ : FreeGroupBasis (Fin g) G₂)
    (hb : ∀ w : G →* Multiplicative ℝ, (∀ k, w (j (b k)) = 1) → w = 1)
    (h : ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
      (∃ γ, (χ γ : ℂ) ^ 2 ≠ 1) → (χ (a i) : ℂ) = -e → (χ (b i) : ℂ) = e →
      (∀ k, k ≠ i → (χ (b k) : ℂ) = 1) →
      ∀ z ∈ normalVectors
        (Φ 1 '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) χ,
        (∀ k, k ≠ i → z (b k) = 0) → 0 ≤ (z (a i) * conj (z (b i))).re →
          ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1))
    {r : irreducibleLocus G → irreducibleLocus Γ} (hr : IsMovedRestriction j (Φ 1) r)
    (hv₁ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₂), (v₁ ⟨RepSpace.mk σ, hσ⟩).1 =
      RepSpace.mk (sideRep hab i id (slide e) (σ ∘ x₂)))
    (hv₂ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₂), (v₂ ⟨RepSpace.mk σ, hσ⟩).1 =
      RepSpace.mk (sideRep hab i (slide (-e)) (fun A => A⁻¹) (σ ∘ x₂)))
    (hc₁ : IsCompact {p : irreducibleLocus G × irreducibleLocus G₂ | r p.1 = v₁ p.2})
    (hc₂ : IsCompact {p : irreducibleLocus G × irreducibleLocus G₂ | r p.1 = v₂ p.2})
    (o : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G))
    (o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂))
    (oΓ : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ v : irreducibleLocus G₂ → irreducibleLocus Γ,
      (∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₂), (v ⟨RepSpace.mk σ, hσ⟩).1 =
        RepSpace.mk (sideRep hab i (bendBy δ e 1) (fun A => (bendBy δ (-e) 1 A)⁻¹) (σ ∘ x₂))) →
      compactIntersectionNumber o o₂ oΓ r v =
        compactIntersectionNumber o o₂ oΓ r v₁ + compactIntersectionNumber o o₂ oΓ r v₂ := by
  have := t2Space_repSpace (Γ := Γ)
  have := t2Space_repSpace (Γ := G)
  have := t2Space_repSpace (Γ := G₂)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) +
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (6 * g - 6))) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  have hcentral : ∀ {e : ℝ}, |e| = 1 → slide e 1 = 1 ∨ slide e 1 = negOne := fun he => by
    rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
    · exact Or.inl (slide_one 1)
    · exact Or.inr (slide_neg_one 1)
  have hG₂ := hasTangentCharts_of_freeGroupBasis x₂
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  obtain ⟨hs₁, hp₁⟩ := contMDiff_and_isProperMap_fst (n := 6 * g - 6) hG₂ hab he hv₁
  obtain ⟨hs₂, hp₂⟩ := contMDiff_and_isProperMap_snd (n := 6 * g - 6) hG₂ hab he' hv₂
  -- a further isotopy moves the handlebody out of the corner
  obtain ⟨Ψ, ψ, hΨ, hfix, hψ, hr', ht, hcorner⟩ :=
    exists_isStratifiedIsotopy_forall_not_corner hab x hj hΦ hr i
      (hcentral he') (hcentral he) (ι := Bool) (n := fun _ => 3 * g - 3)
      (B := fun _ => irreducibleLocus G₂) (k := fun l => cond l v₁ v₂)
      (Bool.forall_bool.2 ⟨hs₂, hs₁⟩) (Bool.forall_bool.2 ⟨hp₂, hp₁⟩)
      (Bool.forall_bool.2 ⟨hc₂, hc₁⟩) (l₀ := true) (corner_subset_range_fst hab x₂ hv₁ he _)
  have himage : ∀ φ : Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ),
      movedRestrictions (MonoidHom.id Γ) j φ =
        φ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j := fun φ => by
    rw [← range_comp]
    rfl
  have hnormal := hfix.normalVectors_mul (Φ := Φ) (j := j) (p := MonoidHom.id Γ) surjective_id 1
  rw [himage, himage] at hnormal
  rw [← hnormal] at h
  -- so it keeps a distance from the corner
  obtain ⟨ε, hε, hnear⟩ := exists_forall_not_isNearCorner he (hΨ.mul hΦ) 1 hj x hb hcorner h
  refine ⟨min 1 (ε / 2), lt_min one_pos (half_pos hε), fun δ hδ hδ' v hv => ?_⟩
  obtain ⟨hδ1, hδε⟩ := lt_min_iff.1 hδ'
  have hfar : ∀ z ρ, ((ψ 1 ∘ r) z).1 = RepSpace.mk ρ → ¬IsNearCorner a b i e (2 * δ ^ 2) ρ := by
    rintro ⟨-, σ, rfl, hσ⟩ ρ hρ
    obtain ⟨k, hk⟩ := Quotient.exact ((hr' σ _).symm.trans hρ)
    have hk' : (Ψ 1 * Φ 1) ((SU2Rep.conj k σ).comp j) = ρ :=
      ((hΨ.mul hΦ).map_conj 1 k (σ.comp j)).trans hk
    rw [← hk']
    refine hnear _ (by nlinarith) _ ?_
    rw [hk', ← mk_mem_irreducibleLocus_iff, ← hρ]
    exact Subtype.property _
  obtain ⟨φ₁, φ₂, U₁, U₂, hφ₁, hφ₂, hU₁, hU₂, hU, h₁, h₂, hk, hg₁, hg₂⟩ :=
    exists_bend_pieces hG₂ hab x₂ hδ hδ1.le he hv hv₁ hv₂ hfar o₂
  obtain ⟨hvs, hvp⟩ := contMDiff_and_isProperMap_bend (n := 6 * g - 6) hG₂ hab hδ hδ1.le he hv
  have hrs := hr.contMDiff_and_isProperMap (m := 3 * g - 3) (n := 6 * g - 6) hΦ hj
    (hasTangentCharts_of_freeGroupBasis x)
  exact compactIntersectionNumber_eq_add_of_pieces hdim hrs.1 hvs hs₁ hs₂ hrs.2 hvp hp₁ hp₂ hc₁ hc₂
    hψ (ht true) (ht false) hφ₁ hφ₂ hU₁ hU₂ hU h₁ h₂ hk hg₁ hg₂

end ComparisonTheorems.Walker.Sweep
