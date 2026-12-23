/-
The moved handlebody meets the bent one cleanly at the end of the sweep.
-/
import Canon.Lemmas.Walker.Frames.Normal
import Canon.Lemmas.Walker.Perturbation.CentralMoved
import Canon.Lemmas.Walker.Sweep.CleanBend

/-!
# Clean meetings at the end of the sweep

Let a stratified isotopy move the representations of one handlebody such that they meet those of the
handlebodies of two slopes cleanly, and such that general position holds at the corner of the sweep.
If the bent handlebody is bent far enough, the moved representations meet it cleanly as well:
otherwise there are bad common characters that converge to the corner, and in the limit the normal
space there contains a vector that general position excludes.

## Main result

* `ComparisonTheorems.Walker.Sweep.exists_forall_meetCleanly_bend`
-/

open Filter Function Matrix Set SU2Rep Topology
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

/-- Two sequences of linearly independent vectors have linearly independent limits, along an
ultrafilter, after scaling and after multiples of the first have been taken from the second. -/
theorem exists_tendsto_smul_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (F : Ultrafilter ℕ) {w y : ℕ → E} (hw : ∀ n, w n ≠ 0)
    (hy : ∀ n (a : ℂ), a • w n ≠ y n) :
    ∃ (r c : ℕ → ℂ) (s : ℕ → ℝ) (w' y' : E), Tendsto (fun n => r n • w n) F (𝓝 w') ∧
      Tendsto (fun n => (s n : ℂ) • (y n - c n • w n)) F (𝓝 y') ∧ w' ≠ 0 ∧
        ∀ a : ℂ, a • w' ≠ y' := by
  have := FiniteDimensional.proper ℂ E
  have key : ∀ {v : ℕ → E}, (∀ n, v n ≠ 0) → ∃ v' : E, ‖v'‖ = 1 ∧
      Tendsto (fun n => ((‖v n‖⁻¹ : ℝ) : ℂ) • v n) F (𝓝 v') := by
    intro v hv
    obtain ⟨v', hv', h⟩ := (isCompact_sphere (0 : E) 1).ultrafilter_le_nhds'
      (F.map fun n => ((‖v n‖⁻¹ : ℝ) : ℂ) • v n) (Filter.Eventually.of_forall (f := (F : Filter ℕ))
        fun n => by
          rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv n))])
    exact ⟨v', by simpa using hv', h⟩
  let c : ℕ → ℂ := fun n => ⟪w n, y n⟫_ℂ / ⟪w n, w n⟫_ℂ
  obtain ⟨w', hw', h1⟩ := key hw
  obtain ⟨y', hy', h2⟩ := key (v := fun n => y n - c n • w n) fun n h =>
    hy n (c n) (sub_eq_zero.1 h).symm
  have h0 : ⟪w', y'⟫_ℂ = 0 := by
    refine tendsto_nhds_unique (h1.inner h2) (tendsto_const_nhds.congr fun n => ?_)
    have h3 : ⟪w n, w n⟫_ℂ ≠ 0 := inner_self_ne_zero.2 (hw n)
    rw [inner_smul_left, inner_smul_right, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ h3,
      sub_self, mul_zero, mul_zero]
  have hw0 : w' ≠ 0 := norm_ne_zero_iff.1 (by rw [hw']; exact one_ne_zero)
  refine ⟨_, c, _, w', y', h1, h2, hw0, fun a ha => ?_⟩
  rw [← ha, inner_smul_right, mul_eq_zero, inner_self_eq_zero] at h0
  rw [← ha, h0.resolve_right hw0, zero_smul, norm_zero] at hy'
  exact zero_ne_one hy'

/-- The values of a character depend continuously on its values on a basis. -/
theorem continuous_lift_circle_apply {ι G : Type*} [Group G] (x : FreeGroupBasis ι G) (γ : G) :
    Continuous fun u : ι → Circle => x.lift u γ := by
  obtain ⟨w, rfl⟩ := surjective_lift_basis x γ
  induction w using FreeGroup.induction_on with
  | C1 => simpa using continuous_const
  | of k => simpa using continuous_apply k
  | inv_of k ih =>
    simp only [map_inv]
    exact ih.inv
  | mul v w hv hw =>
    simp only [map_mul]
    exact hv.mul hw

variable {δ e : ℝ}

/-- A bent element is not `-e` if `Re (e A) > -1 / 2`. -/
theorem one_add_halfTrace_bendBy_ne (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ)
    {A : specialUnitaryGroup (Fin 2) ℂ} (h : -1 / 2 < e * halfTrace A) :
    1 + e * halfTrace (bendBy δ e s A) ≠ 0 := by
  have he2 : e ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
  set τ := bendTime δ s (e * halfTrace A) with hτ
  have h1 : τ < 1 := bendTime_lt_one hδ hδ' s h
  have h2 : |(-(e * τ))| < 1 := by
    rwa [abs_neg, abs_mul, he, one_mul, abs_of_nonneg (bendTime_nonneg hδ.le hδ' s _)]
  have h3 := (slideDet_pos h2 A).ne'
  intro h4
  rw [bendBy, halfTrace_slide h3, ← mul_div_assoc, one_add_div h3, div_eq_zero_iff, or_iff_left h3,
    slideDet] at h4
  have h5 : (1 - τ) ^ 2 * (1 + e * halfTrace A) = 0 := by
    linear_combination h4 + (τ * 2 - τ ^ 2 - τ ^ 2 * e * halfTrace A) * he2
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact h1.ne (by linarith [pow_eq_zero_iff two_ne_zero |>.1 h6])
  · linarith

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} {a b : Fin g → Γ} {i : Fin g}
  {χ : Γ →* Circle}

/-- Half the trace of an abelian representation. -/
theorem halfTrace_abelianRep (χ : Γ →* Circle) (γ : Γ) :
    halfTrace (abelianRep χ γ) = (χ γ : ℂ).re := by
  simp [halfTrace, abelianRep, Gauge.coe_torusSU2]

/-- The bent side does not contain the corner, so its characters near the corner are not
central. -/
theorem exists_sq_ne_one_of_mem_bend (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ < 1)
    (he : |e| = 1)
    (hχ : abelianRep χ ∈ range (sideRep hab i (bendBy δ e 1) fun A => (bendBy δ (-e) 1 A)⁻¹))
    (h₁ : 1 + e * halfTrace (abelianRep χ (a i)) ≤ 2 * δ ^ 2)
    (h₂ : 1 - e * halfTrace (abelianRep χ (b i)) ≤ 2 * δ ^ 2) : ∃ γ, (χ γ : ℂ) ^ 2 ≠ 1 := by
  by_contra! h
  have hδ2 : 2 * δ ^ 2 < 2 := by nlinarith
  have key : ∀ γ, e * halfTrace (abelianRep χ γ) = 1 ∨ e * halfTrace (abelianRep χ γ) = -1 := by
    intro γ
    have he2 : e ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
    rw [halfTrace_abelianRep, ← mul_self_eq_one_iff, ← sq, mul_pow, he2, one_mul]
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans (h γ)) with h3 | h3 <;> simp [h3]
  obtain ⟨y, hy⟩ := hχ
  have hc := (isCommutingPair_bendBy hδ hδ'.le he 1).commute (y i)
  have h3 := sideRep_fst (P := bendBy δ e 1) (Q := fun A => (bendBy δ (-e) 1 A)⁻¹) hab hc i
  have h4 := sideRep_snd (P := bendBy δ e 1) (Q := fun A => (bendBy δ (-e) 1 A)⁻¹) hab hc i
  rw [update_self, hy] at h3 h4
  rcases lt_or_ge (-1 / 2) (e * halfTrace (y i)) with h5 | h5
  · refine one_add_halfTrace_bendBy_ne hδ hδ'.le he 1 h5 ?_
    rw [← h3]
    rcases key (a i) with h6 | h6 <;> linarith
  · refine one_add_halfTrace_bendBy_ne hδ hδ'.le (e := -e) (by rwa [abs_neg]) 1 (A := y i)
      (by linarith) ?_
    rw [← halfTrace_inv, ← h4]
    rcases key (b i) with h6 | h6 <;> linarith

/-- All representations of the bent side have opposed values on the handle `i`. -/
theorem isNearCorner_two_of_mem_bend (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : |e| = 1) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ρ ∈ range (sideRep hab i (bendBy δ e 1) fun A => (bendBy δ (-e) 1 A)⁻¹)) :
    IsNearCorner a b i e 2 ρ := by
  obtain ⟨y, rfl⟩ := hρ
  have h : ∀ A, |e * halfTrace A| ≤ 1 := fun A => by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 ⟨neg_one_le_halfTrace A, halfTrace_le_one A⟩
  have ht : ∀ c, bendTime δ 1 c ∈ Icc (0 : ℝ) 1 := fun c =>
    ⟨bendTime_nonneg hδ.le hδ' 1 c, bendTime_le_one hδ.le hδ' 1 c⟩
  refine isNearCorner_sideRep hab (A := y i) (ht (e * halfTrace (y i)))
    (ht (-e * halfTrace (y i))) rfl ?_ ?_ ?_
  · rw [bendBy, neg_mul e (bendTime _ _ _), neg_neg]
  · linarith [(abs_le.1 (h (slide (-(e * bendTime δ 1 (e * halfTrace (y i)))) (y i)))).2]
  · linarith [(abs_le.1 (h (slide (e * bendTime δ 1 (-e * halfTrace (y i))) (y i)))).1]

/-- Only `-e` has the real part `-e` on the unit circle. -/
theorem circle_eq_neg_of_le (he : |e| = 1) {z : Circle} (hz : 1 + e * (z : ℂ).re ≤ 0) :
    (z : ℂ) = -e := by
  have he2 : e ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
  have h1 := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h1
  have h2 : ((z : ℂ).re + e) ^ 2 + (z : ℂ).im ^ 2 ≤ 0 := by nlinarith
  have h3 := sq_nonneg ((z : ℂ).re + e)
  have h4 := sq_nonneg (z : ℂ).im
  have h5 : (z : ℂ).re + e = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have h6 : (z : ℂ).im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  apply Complex.ext
  · simpa using eq_neg_of_add_eq_zero_left h5
  · simpa using h6

/-- **Clean meetings at the end of the sweep.**  Let the moved representations of a handlebody meet
those of the handlebodies of the two slopes cleanly at all common characters, and let no normal
vector at the corner lie in the closed quadrant but the velocities of conjugation.  Then they meet
the bent handlebody cleanly at all common characters, if it is bent far enough. -/
theorem exists_forall_meetCleanly_bend {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    {j : Γ →* G} (hab : IsStandardGenerators a b) (he : |e| = 1) (hΦ : IsStratifiedIsotopy Φ)
    (t₀ : ℝ) (hj : Surjective j) (x : FreeGroupBasis (Fin g) G)
    (hb : ∀ w : G →* Multiplicative ℝ, (∀ k, w (j (b k)) = 1) → w = 1)
    (h : ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
      (∃ γ, (χ γ : ℂ) ^ 2 ≠ 1) → (χ (a i) : ℂ) = -e → (χ (b i) : ℂ) = e →
      (∀ k, k ≠ i → (χ (b k) : ℂ) = 1) →
      ∀ z ∈ normalVectors
        (Φ t₀ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) χ,
        (∀ k, k ≠ i → z (b k) = 0) → 0 ≤ (z (a i) * conj (z (b i))).re →
          ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1))
    (h₁ : ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
      abelianRep χ ∈ range (sideRep hab i id (slide e)) →
        MeetCleanly (Φ t₀ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
          (range (sideRep hab i id (slide e))) χ)
    (h₂ : ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
      abelianRep χ ∈ range (sideRep hab i (slide (-e)) fun A => A⁻¹) →
        MeetCleanly (Φ t₀ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
          (range (sideRep hab i (slide (-e)) fun A => A⁻¹)) χ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
      abelianRep χ ∈ range (sideRep hab i (bendBy δ e 1) fun A => (bendBy δ (-e) 1 A)⁻¹) →
        MeetCleanly (Φ t₀ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
          (range (sideRep hab i (bendBy δ e 1) fun A => (bendBy δ (-e) 1 A)⁻¹)) χ := by
  by_contra! hne
  choose δ hδ hδ' χ hχ hχV hnot using fun n : ℕ => hne (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hδ1 : ∀ n, δ n < 1 := fun n => (hδ' n).trans_le <| by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set X := Φ t₀ '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j with hX
  have hreg : ∀ n, IsRegularAt X (χ n) := fun n => isRegularAt_image_range x hj hΦ t₀ (hχ n)
  -- the bad characters are near the corner
  have hnear : ∀ n, 1 + e * halfTrace (abelianRep (χ n) (a i)) ≤ 2 * δ n ^ 2 ∧
      1 - e * halfTrace (abelianRep (χ n) (b i)) ≤ 2 * δ n ^ 2 := fun n => by
    by_contra hcon
    rw [not_and_or, not_le, not_le] at hcon
    exact hnot n (meetCleanly_bend_of_lt hab (hδ n) (hδ1 n).le he (hreg n).coboundary_mem
      (h₁ _ (hχ n)) (h₂ _ (hχ n)) (hχV n) hcon)
  have hsq := fun n => exists_sq_ne_one_of_mem_bend hab (hδ n) (hδ1 n) he (hχV n) (hnear n).1
    (hnear n).2
  -- the normal vectors of the moved handlebody
  choose η hη using fun n => exists_comp_eq_of_abelianRep_mem (p := MonoidHom.id Γ) surjective_id hj
    (hχ n)
  obtain ⟨N, hNi, hN, hNc⟩ := exists_normalMap hΦ (p := MonoidHom.id Γ) surjective_id hj x
  have himage : movedRestrictions (MonoidHom.id Γ) j (Φ t₀) = X := by
    rw [hX, ← range_comp]
    rfl
  simp only [MonoidHom.comp_id] at hη hN
  let M : (Fin g → Circle) → EuclideanSpace ℂ (Fin g) →ₗ[ℂ] Γ → ℂ := fun θ =>
    N t₀ (x.lift θ) ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin g → ℂ)).toLinearMap
  have hM : ∀ θ, normalVectors X ((x.lift θ).comp j) = range (M θ) := fun θ => by
    rw [← himage, hN]
    exact ((WithLp.linearEquiv 2 ℂ (Fin g → ℂ)).surjective.range_comp _).symm
  have hMi : ∀ θ, Injective (M θ) := fun θ =>
    (hNi t₀ _).comp (WithLp.linearEquiv 2 ℂ (Fin g → ℂ)).injective
  have hMc : ∀ γ, Continuous fun q : (Fin g → Circle) × EuclideanSpace ℂ (Fin g) =>
      M q.1 q.2 γ := fun γ => by
    have h3 : ∀ q : (Fin g → Circle) × EuclideanSpace ℂ (Fin g),
        M q.1 q.2 γ = ∑ k, q.2 k * N t₀ (x.lift q.1) (Pi.single k 1) γ := fun q => by
      change N t₀ (x.lift q.1) (fun k => q.2 k) γ = _
      conv_lhs => rw [← Finset.univ_sum_single (fun k => q.2 k), map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_eq_mul, ← Pi.smul_apply, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [h3]
    exact continuous_finsetSum _ fun k _ => ((PiLp.continuous_apply 2 _ k).comp
      continuous_snd).mul ((hNc (Pi.single k 1) γ).comp (continuous_const.prodMk continuous_fst))
  let θ : ℕ → Fin g → Circle := fun n k => η n (x k)
  have hθ : ∀ n, χ n = (x.lift (θ n)).comp j := fun n => by
    rw [hη n, show x.lift (θ n) = η n from x.ext_hom _ _ fun k => by simp [θ]]
  have hMχ : ∀ n, normalVectors X (χ n) = range (M (θ n)) := fun n => by rw [hθ n, hM]
  -- the velocities of conjugation, and normal vectors that are in common besides
  have hw : ∀ n, ∃ w, M (θ n) w = fun γ => (χ n γ : ℂ) ^ 2 - 1 := fun n =>
    (hMχ n).subset (by simpa using (hreg n).coboundary_mem 1)
  choose w hw using hw
  have hy : ∀ n, ∃ y, M (θ n) y ∈ normalVectors
      (range (sideRep hab i (bendBy (δ n) e 1) fun A => (bendBy (δ n) (-e) 1 A)⁻¹)) (χ n) ∧
        ∀ c : ℂ, c • w n ≠ y := fun n => by
    by_contra! hcon
    refine hnot n (Subset.antisymm ?_ ?_)
    · rintro z ⟨hzX, hzV⟩
      obtain ⟨y, rfl⟩ := (hMχ n).subset hzX
      obtain ⟨c, rfl⟩ := hcon y hzV
      exact ⟨c, by rw [map_smul, hw n]; rfl⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨(hreg n).coboundary_mem c, coboundary_mem_normalVectors (conj_mem_range_sideRep hab
        (isCommutingPair_bendBy (hδ n) (hδ1 n).le he 1)) (hχV n) c⟩
  choose y hyV hwy using hy
  have hw0 : ∀ n, w n ≠ 0 := fun n h0 => by
    obtain ⟨γ, hγ⟩ := hsq n
    have h3 := congrFun (hw n) γ
    rw [h0, map_zero] at h3
    exact hγ (sub_eq_zero.1 h3.symm)
  -- the limit
  let F : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨r, c, s, w', y', hw', hy', hw0', hwy'⟩ := exists_tendsto_smul_ne F hw0 hwy
  obtain ⟨θ', hθ'⟩ : ∃ θ', Tendsto θ F (𝓝 θ') := ⟨_, (F.map θ).le_nhds_lim⟩
  set ψ : Γ →* Circle := (x.lift θ').comp j with hψ
  have hψ' : ∀ γ, Tendsto (fun n => (χ n γ : ℂ)) F (𝓝 (ψ γ)) := fun γ => by
    simp only [hθ]
    exact ((continuous_subtype_val.comp (continuous_lift_circle_apply x (j γ))).tendsto θ').comp hθ'
  have hδ0 : Tendsto (fun n => 2 * δ n ^ 2) F (𝓝 0) := by
    have h3 : Tendsto δ atTop (𝓝 0) := squeeze_zero (fun n => (hδ n).le) (fun n => (hδ' n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h4 := (h3.pow 2).const_mul 2
    rw [zero_pow two_ne_zero, mul_zero] at h4
    exact h4.mono_left Nat.hyperfilter_le_atTop
  have hW : ∀ γ, Tendsto (fun n => r n * ((χ n γ : ℂ) ^ 2 - 1)) F (𝓝 (M θ' w' γ)) := fun γ => by
    refine (((hMc γ).tendsto (θ', w')).comp (hθ'.prodMk_nhds hw')).congr fun n => ?_
    simp only [Function.comp_apply, map_smul, hw]
    rfl
  have hzV : ∀ n, M (θ n) (y n - c n • w n) ∈ normalVectors
      (range (sideRep hab i (bendBy (δ n) e 1) fun A => (bendBy (δ n) (-e) 1 A)⁻¹)) (χ n) :=
    fun n => by
      have h3 := add_coboundary_mem_normalVectors (conj_mem_range_sideRep hab
        (isCommutingPair_bendBy (hδ n) (hδ1 n).le he 1)) (hyV n) (-c n)
      convert h3 using 1
      rw [map_sub, map_smul, hw]
      funext γ
      simp [sub_eq_add_neg]
  have hZ : ∀ γ, Tendsto (fun n => s n * M (θ n) (y n - c n • w n) γ) F (𝓝 (M θ' y' γ)) :=
    fun γ => by
      refine (((hMc γ).tendsto (θ', y')).comp (hθ'.prodMk_nhds hy')).congr fun n => ?_
      simp only [Function.comp_apply, map_smul]
      rfl
  -- the limit is at the corner
  have hre : ∀ γ, Tendsto (fun n => e * halfTrace (abelianRep (χ n) γ)) F (𝓝 (e * (ψ γ : ℂ).re)) :=
    fun γ => by
      simp only [halfTrace_abelianRep]
      exact ((Complex.continuous_re.tendsto _).comp (hψ' γ)).const_mul e
  have hψa : (ψ (a i) : ℂ) = -e := circle_eq_neg_of_le he
    (le_of_tendsto_of_tendsto' ((hre (a i)).const_add 1) hδ0 fun n => (hnear n).1)
  have hψb : (ψ (b i) : ℂ) = e := by
    have h3 := le_of_tendsto_of_tendsto' ((hre (b i)).const_sub 1) hδ0 fun n => (hnear n).2
    have h4 := circle_eq_neg_of_le (e := -e) (z := ψ (b i)) (by rwa [abs_neg]) (by linarith)
    simpa using h4
  have hχb : ∀ n k, k ≠ i → (χ n (b k) : ℂ) = 1 := fun n k hk => by
    have h3 := (isNearCorner_two_of_mem_bend hab (hδ n) (hδ1 n).le he (hχV n)).1 k hk
    have h4 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 0) h3
    simpa [abelianRep, Gauge.coe_torusSU2] using h4
  have hψk : ∀ k, k ≠ i → (ψ (b k) : ℂ) = 1 := fun k hk => by
    have h3 := hψ' (b k)
    simp only [hχb _ k hk] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds
  -- the limits of the normal vectors
  have hWk : ∀ k, k ≠ i → M θ' w' (b k) = 0 := fun k hk => by
    have h3 := hW (b k)
    simp only [hχb _ k hk, one_pow, sub_self, mul_zero] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds
  have hzn := fun n => re_mul_conj_nonpos_of_isNearCorner he
    (fun ρ hρ => isNearCorner_two_of_mem_bend hab (hδ n) (hδ1 n).le he hρ) (hzV n)
  have hZk : ∀ k, k ≠ i → M θ' y' (b k) = 0 := fun k hk => by
    have h3 := hZ (b k)
    simp only [(hzn _).1 k hk, mul_zero] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds
  have hZi : 0 ≤ (M θ' y' (a i) * conj (M θ' y' (b i))).re := by
    have h3 : ∀ γ, Tendsto (fun n => s n * M (θ n) (y n - c n • w n) γ * conj (χ n γ : ℂ)) F
        (𝓝 (M θ' y' γ * conj (ψ γ : ℂ))) := fun γ =>
      (hZ γ).mul ((Complex.continuous_conj.tendsto _).comp (hψ' γ))
    have h4 := (Complex.continuous_re.tendsto _).comp
      ((h3 (a i)).mul ((Complex.continuous_conj.tendsto _).comp (h3 (b i))))
    have h5 : M θ' y' (a i) * conj (ψ (a i) : ℂ) * conj (M θ' y' (b i) * conj (ψ (b i) : ℂ)) =
        -(M θ' y' (a i) * conj (M θ' y' (b i))) := by
      have he2 : (e : ℂ) ^ 2 = 1 := by rw [← Complex.ofReal_pow, ← sq_abs, he]; simp
      rw [hψa, hψb, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]
      linear_combination -(M θ' y' (a i) * conj (M θ' y' (b i))) * he2
    rw [h5, Complex.neg_re] at h4
    refine neg_nonpos.1 (le_of_tendsto' h4 fun n => ?_)
    have h6 : s n * M (θ n) (y n - c n • w n) (a i) * conj (χ n (a i) : ℂ) *
        conj (s n * M (θ n) (y n - c n • w n) (b i) * conj (χ n (b i) : ℂ)) =
          ((s n ^ 2 : ℝ) : ℂ) * (M (θ n) (y n - c n • w n) (a i) * conj (χ n (a i) : ℂ) *
            conj (M (θ n) (y n - c n • w n) (b i) * conj (χ n (b i) : ℂ))) := by
      simp only [map_mul, Complex.conj_ofReal]
      push_cast
      ring
    change (s n * M (θ n) (y n - c n • w n) (a i) * conj (χ n (a i) : ℂ) *
      conj (s n * M (θ n) (y n - c n • w n) (b i) * conj (χ n (b i) : ℂ))).re ≤ 0
    rw [h6, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hzn n).2
  have hψX : abelianRep ψ ∈ range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j :=
    ⟨abelianRep (x.lift θ'), rfl⟩
  have hWX : M θ' w' ∈ normalVectors X ψ := (hM θ').superset ⟨w', rfl⟩
  have hZX : M θ' y' ∈ normalVectors X ψ := (hM θ').superset ⟨y', rfl⟩
  by_cases hsqψ : ∃ γ, (ψ γ : ℂ) ^ 2 ≠ 1
  · -- both limits are velocities of conjugation
    obtain ⟨c', hc'⟩ := h ψ hψX hsqψ hψa hψb hψk _ hZX hZk hZi
    obtain ⟨γ₀, hγ₀⟩ := hsqψ
    have h3 : ∀ γ, M θ' w' γ * ((ψ γ₀ : ℂ) ^ 2 - 1) = M θ' w' γ₀ * ((ψ γ : ℂ) ^ 2 - 1) := fun γ =>
      tendsto_nhds_unique ((hW γ).mul (((hψ' γ₀).pow 2).sub_const 1))
        (((hW γ₀).mul (((hψ' γ).pow 2).sub_const 1)).congr fun n => by ring)
    have h4 : M θ' w' γ₀ ≠ 0 := fun h4 => hw0' <| hMi θ' <| funext fun γ => by
      have h5 := h3 γ
      rw [h4, zero_mul, mul_eq_zero, or_iff_left (sub_ne_zero.2 hγ₀)] at h5
      rw [h5, map_zero, Pi.zero_apply]
    refine hwy' (c' * ((ψ γ₀ : ℂ) ^ 2 - 1) / M θ' w' γ₀) (hMi θ' (funext fun γ => ?_))
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hc', div_mul_eq_mul_div, div_eq_iff h4]
    linear_combination c' * h3 γ
  · -- both limits are homomorphisms that vanish on all but one `b k`
    push Not at hsqψ
    have h3 : ∀ v, (∀ k, M θ' v (b k) = 0) → v = 0 := fun v hv => by
      have h4 : M θ' v ∈ normalVectors X ψ := (hM θ').superset ⟨v, rfl⟩
      rw [hX, normalVectors_image_of_sq_eq_one hΦ t₀ hsqψ] at h4
      obtain ⟨f, hf⟩ := exists_addMonoidHom_of_mem_normalVectors hj hsqψ hψX h4
      have h5 : ∀ p : ℂ →+ ℝ, ∀ γ, p (f (Additive.ofMul γ)) = 0 := fun p γ => by
        have h6 := hb (AddMonoidHom.toMultiplicativeRight (p.comp f)) fun k => by
          change Multiplicative.ofAdd (p (f (Additive.ofMul (j (b k))))) = 1
          rw [hf, hv, map_zero, ofAdd_zero]
        exact ofAdd_eq_one.1 (DFunLike.congr_fun h6 γ)
      refine hMi θ' (funext fun γ => ?_)
      rw [map_zero, Pi.zero_apply, ← hf]
      exact Complex.ext (h5 Complex.reAddGroupHom _) (h5 Complex.imAddGroupHom _)
    by_cases h4 : M θ' w' (b i) = 0
    · exact hw0' (h3 w' fun k => (eq_or_ne k i).elim (fun hk => hk ▸ h4) (hWk k))
    · refine hwy' (M θ' y' (b i) / M θ' w' (b i)) (sub_eq_zero.1 (h3 _ fun k => ?_))
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne k i with rfl | hk
      · rw [div_mul_cancel₀ _ h4, sub_self]
      · rw [hWk k hk, hZk k hk, mul_zero, sub_zero]

end ComparisonTheorems.Walker.Sweep
