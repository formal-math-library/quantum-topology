/-
Clean meetings at an abelian representation, for normal vectors and for curves.
-/
import Canon.Lemmas.Walker.Frames.Normal
import Canon.Lemmas.Walker.Perturbation.Clean
import Canon.Lemmas.Walker.Stability.Pairs

/-!
# Clean meetings of two maps of representations

Let `f` and `h` be smooth maps with smooth left inverses from the representations of two free groups
to those of a surface group, which commute with conjugation.  At a common abelian representation
their images meet cleanly in the normal directions if and only if the maps meet cleanly there,
provided that the velocities of diagonal representations are transverse.

## Main results

* `ComparisonTheorems.Walker.isRegularAt_range_of_leftInverse`: the normal vectors of the image are a
  complex subspace.
* `ComparisonTheorems.Walker.meetCleanly_iff_isCleanPair`
-/

open Matrix SU2Rep Set Function
open scoped ContDiff

namespace ComparisonTheorems.Walker

variable {ι ι₁ ι₂ Γ G G₁ G₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂] [Group Γ] [Group G]
  [Group G₁] [Group G₂]

/-- A map that does not depend on the time is a smooth family. -/
theorem smoothFamily_const {f : (G →* specialUnitaryGroup (Fin 2) ℂ) →
    Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q) (γ : Γ) :
    ∃ (k : ℕ) (δ : Fin k → G)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ (t : ℝ) σ, E (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q := by
  obtain ⟨k, δ, E, hE, h⟩ := hf γ
  exact ⟨k, δ, fun z => E z.2, hE.comp contDiff_snd, fun _ => h⟩

/-- Conjugation by a diagonal matrix, chosen once for all, changes the sign of exactly those
matrices of `su(2)` that have no diagonal part. -/
theorem exists_torusSU2_conj_eq_neg_iff : ∃ v : Circle, ∀ A ∈ su2,
    (Gauge.torusSU2 v).1 * A * (Gauge.torusSU2 v)⁻¹.1 = -A ↔ A 0 0 = 0 := by
  obtain ⟨v, hv⟩ := exists_circle_sq (Circle.exp Real.pi)
  have hv' : (v : ℂ) ^ 2 = -1 := by
    rw [← Circle.coe_pow, hv]
    simp
  refine ⟨v, fun A hA => ?_⟩
  have h1 : A 0 0 = (A 0 0).im * Complex.I := by
    conv_lhs => rw [eq_su2Mat_of_mem hA]
    simp [su2Mat, mul_comm]
  have h2 : -A = su2Mat (-(A 0 0).im) (-(A 0 1).re) (-(A 0 1).im) := by
    conv_lhs => rw [eq_su2Mat_of_mem hA, ← neg_one_smul ℝ, smul_su2Mat]
    simp
  have h3 : (Gauge.torusSU2 v).1 * A * (Gauge.torusSU2 v)⁻¹.1 =
      su2Mat (A 0 0).im (-(A 0 1).re) (-(A 0 1).im) := by
    have h4 := torusSU2_mul_su2Mat_mul_inv v (A 0 0).im (A 0 1)
    rwa [← eq_su2Mat_of_mem hA, hv', neg_one_mul, Complex.neg_re, Complex.neg_im] at h4
  rw [h2, h3]
  constructor
  · intro h
    rw [h1, self_eq_neg.1 (su2Mat_injective h).1]
    simp
  · intro h
    simp [h]

variable {f : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- If the velocity of a curve through an abelian representation has no diagonal part, neither has
that of its image. -/
theorem apply_zero_zero_eq_zero
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ)) (x : FreeGroupBasis ι G)
    {σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ} {α : G →* Circle} (h0 : σ 0 = abelianRep α)
    {Y : G → Matrix (Fin 2) (Fin 2) ℂ} {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hY : HasVelocity σ Y)
    (hX : HasVelocity (fun s => f (σ s)) X) (h : ∀ i, Y (x i) 0 0 = 0) (γ : Γ) : X γ 0 0 = 0 := by
  obtain ⟨M, hM, -⟩ := exists_velocityMap_basis (smoothFamily_const hf) x
  obtain ⟨v, hv⟩ := exists_torusSU2_conj_eq_neg_iff
  set k := Gauge.torusSU2 v with hk
  have h1 : SU2Rep.conj k (σ 0) = abelianRep α := by
    rw [h0]
    ext1 γ
    exact mul_inv_eq_iff_eq_mul.2 (mul_comm_of_apply_zero_one_eq_zero
      (by simp [hk, Gauge.coe_torusSU2]) (by simp [abelianRep, Gauge.coe_torusSU2]))
  have h2 := hM 0 α _ _ h1 (hY.conj k)
  have h3 : (fun i => k.1 * Y (x i) * k⁻¹.1) = -fun i => Y (x i) := funext fun i =>
    (hv _ (hY.mem_su2 (x i))).2 (h i)
  have h4 := hX.conj k
  simp only [← hfc] at h4
  have h5 := congrFun (h4.unique h2) γ
  rw [h3, map_neg, ← hX.unique (hM 0 α σ Y h0 hY)] at h5
  exact (hv _ (hX.mem_su2 γ)).1 h5

/-- The image of a smooth map with a smooth left inverse is regular at its abelian
representations. -/
theorem isRegularAt_range_of_leftInverse
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ)) (x : FreeGroupBasis ι G)
    (hl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ σ, L (fun l p q => (f σ (δ l)).1 p q) = fun p q => (σ (x i)).1 p q)
    {α : G →* Circle} {χ : Γ →* Circle} (h : f (abelianRep α) = abelianRep χ) :
    IsRegularAt (range f) χ where
  conj_mem := by
    rintro k _ ⟨σ, rfl⟩
    exact ⟨_, hfc k σ⟩
  mem := ⟨_, h⟩
  exists_eq := by
    obtain ⟨N, -, -, hN⟩ := exists_normalMap_of_family (smoothFamily_const hf) (fun _ => hfc) x
    exact ⟨LinearMap.range (N 0 α), by rw [(hN 0 hl α).2 χ h, LinearMap.coe_range]⟩

variable {f : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- **Clean meetings** at a common abelian representation are the same for the normal vectors of the
images and for curves, if the velocities of diagonal representations are transverse. -/
theorem meetCleanly_iff_isCleanPair
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (h τ γ).1 p q)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ))
    (hhc : ∀ k τ, h (SU2Rep.conj k τ) = SU2Rep.conj k (h τ))
    (x₁ : FreeGroupBasis ι₁ G₁) (x₂ : FreeGroupBasis ι₂ G₂)
    (hfl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ σ, L (fun l p q => (f σ (δ l)).1 p q) = fun p q => (σ (x₁ i)).1 p q)
    (hhl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ τ, L (fun l p q => (h τ (δ l)).1 p q) = fun p q => (τ (x₂ i)).1 p q)
    {α : G₁ →* Circle} {β : G₂ →* Circle} {χ : Γ →* Circle} (h₁ : f (abelianRep α) = abelianRep χ)
    (h₂ : h (abelianRep β) = abelianRep χ)
    (hd : ∀ σ τ Y₁ Y₂ X, σ 0 = abelianRep α → τ 0 = abelianRep β → HasVelocity σ Y₁ →
      HasVelocity τ Y₂ → HasVelocity (fun s => f (σ s)) X → HasVelocity (fun s => h (τ s)) X →
      (∀ i, Y₁ (x₁ i) 0 1 = 0) → (∀ i, Y₂ (x₂ i) 0 1 = 0) →
        (∀ i, Y₁ (x₁ i) = 0) ∧ ∀ i, Y₂ (x₂ i) = 0) :
    MeetCleanly (range f) (range h) χ ↔ IsCleanPair f h (abelianRep α) (abelianRep β) := by
  obtain ⟨M₁, hM₁, -⟩ := exists_velocityMap_basis (smoothFamily_const hf) x₁
  obtain ⟨M₂, hM₂, -⟩ := exists_velocityMap_basis (smoothFamily_const hh) x₂
  obtain ⟨N₁, hN₁, -, hN₁'⟩ := exists_normalMap_of_family (smoothFamily_const hf) (fun _ => hfc) x₁
  obtain ⟨N₂, hN₂, -, hN₂'⟩ := exists_normalMap_of_family (smoothFamily_const hh) (fun _ => hhc) x₂
  -- the velocities of conjugation
  have hC₁ : ∀ C ∈ su2, M₁ 0 α (fun i => coboundaryMap (abelianRep α) C (x₁ i)) =
      coboundaryMap (abelianRep χ) C := fun C hC => by
    have h3 := hM₁ 0 α _ _ (by ext1; simp [su2Curve_zero, SU2Rep.conj])
      (hasVelocity_conj (abelianRep α) hC)
    simp only [hfc, h₁] at h3
    exact h3.unique (hasVelocity_conj (abelianRep χ) hC)
  have hC₂ : ∀ C ∈ su2, M₂ 0 β (fun i => coboundaryMap (abelianRep β) C (x₂ i)) =
      coboundaryMap (abelianRep χ) C := fun C hC => by
    have h3 := hM₂ 0 β _ _ (by ext1; simp [su2Curve_zero, SU2Rep.conj])
      (hasVelocity_conj (abelianRep β) hC)
    simp only [hhc, h₂] at h3
    exact h3.unique (hasVelocity_conj (abelianRep χ) hC)
  have hC01 : ∀ C γ, coboundaryMap (abelianRep χ) C γ 0 1 = C 0 1 * ((χ γ : ℂ) ^ 2 - 1) :=
    fun C γ => by
      change ((abelianRep χ γ).1 * C * (abelianRep χ γ)⁻¹.1) 0 1 - C 0 1 = _
      rw [abelianRep_mul_mul_inv_apply]
      ring
  constructor
  · intro hc σ τ Y₁ Y₂ X hσ hτ hY₁ hY₂ hX₁ hX₂
    obtain ⟨c, hc⟩ : (fun γ => X γ 0 1) ∈ range fun (c : ℂ) γ => c * ((χ γ : ℂ) ^ 2 - 1) := by
      rw [← hc]
      exact ⟨⟨_, _, fun t => ⟨σ t, rfl⟩, by rw [hσ, h₁], hX₁, fun _ => rfl⟩,
        ⟨_, _, fun t => ⟨τ t, rfl⟩, by rw [hτ, h₂], hX₂, fun _ => rfl⟩⟩
    set C := su2Mat 0 c.re c.im with hCdef
    have hC : C ∈ su2 := su2Mat_mem _ _ _
    have hCc : C 0 1 = c := by simp [C, su2Mat, Complex.re_add_im]
    have hcob : ∀ γ, (X - coboundaryMap (abelianRep χ) C) γ 0 1 = 0 := fun γ => by
      rw [Pi.sub_apply, Matrix.sub_apply, hC01, hCc, sub_eq_zero]
      exact (congrFun hc γ).symm
    -- subtract the velocity of conjugation
    obtain ⟨σ', Y₁', hσ', hY₁', hZ₁⟩ := exists_hasVelocity_basis x₁ (abelianRep α)
      (Z := fun i => Y₁ (x₁ i) - coboundaryMap (abelianRep α) C (x₁ i)) fun i =>
        su2.sub_mem (hY₁.mem_su2 _) ((hasVelocity_conj (abelianRep α) hC).mem_su2 _)
    obtain ⟨τ', Y₂', hτ', hY₂', hZ₂⟩ := exists_hasVelocity_basis x₂ (abelianRep β)
      (Z := fun i => Y₂ (x₂ i) - coboundaryMap (abelianRep β) C (x₂ i)) fun i =>
        su2.sub_mem (hY₂.mem_su2 _) ((hasVelocity_conj (abelianRep β) hC).mem_su2 _)
    have hX₁' : HasVelocity (fun s => f (σ' s)) (X - coboundaryMap (abelianRep χ) C) := by
      have h3 := hM₁ 0 α σ' Y₁' hσ' hY₁'
      rw [funext hZ₁] at h3
      rw [hX₁.unique (hM₁ 0 α σ Y₁ hσ hY₁), ← hC₁ C hC, ← map_sub]
      exact h3
    have hX₂' : HasVelocity (fun s => h (τ' s)) (X - coboundaryMap (abelianRep χ) C) := by
      have h3 := hM₂ 0 β τ' Y₂' hτ' hY₂'
      rw [funext hZ₂] at h3
      rw [hX₂.unique (hM₂ 0 β τ Y₂ hτ hY₂), ← hC₂ C hC, ← map_sub]
      exact h3
    have hu₁ : (fun i => Y₁' (x₁ i) 0 1) = 0 := (hN₁' 0 hfl α).1 (funext fun γ => by
      rw [← hN₁ 0 α σ' Y₁' _ hσ' hY₁' hX₁', hcob, map_zero, Pi.zero_apply])
    have hu₂ : (fun i => Y₂' (x₂ i) 0 1) = 0 := (hN₂' 0 hhl β).1 (funext fun γ => by
      rw [← hN₂ 0 β τ' Y₂' _ hτ' hY₂' hX₂', hcob, map_zero, Pi.zero_apply])
    obtain ⟨h3, h4⟩ := hd σ' τ' Y₁' Y₂' _ hσ' hτ' hY₁' hY₂' hX₁' hX₂' (congrFun hu₁) (congrFun hu₂)
    refine ⟨C, hC, ?_, ?_⟩
    · rw [← hσ]
      exact hY₁.eq_coboundaryMap (surjective_lift_basis x₁) fun i => by
        rw [hσ, ← sub_eq_zero, ← hZ₁, h3]
    · rw [← hτ]
      exact hY₂.eq_coboundaryMap (surjective_lift_basis x₂) fun i => by
        rw [hτ, ← sub_eq_zero, ← hZ₂, h4]
  · intro hc
    refine Subset.antisymm ?_ ?_
    · rw [(hN₁' 0 hfl α).2 χ h₁, (hN₂' 0 hhl β).2 χ h₂]
      rintro z ⟨⟨u, hu⟩, w, hw⟩
      obtain ⟨σ, Y₁, hσ, hY₁, hZ₁⟩ := exists_hasVelocity_basis x₁ (abelianRep α)
        (Z := normalVelocity u) fun i => su2Mat_mem _ _ _
      obtain ⟨τ, Y₂, hτ, hY₂, hZ₂⟩ := exists_hasVelocity_basis x₂ (abelianRep β)
        (Z := normalVelocity w) fun i => su2Mat_mem _ _ _
      have hX₁ := hM₁ 0 α σ Y₁ hσ hY₁
      have hX₂ := hM₂ 0 β τ Y₂ hτ hY₂
      have hz₁ : ∀ γ, M₁ 0 α (fun i => Y₁ (x₁ i)) γ 0 1 = z γ := fun γ => by
        rw [hN₁ 0 α σ Y₁ _ hσ hY₁ hX₁, ← hu]
        refine congrArg (fun u => N₁ 0 α u γ) (funext fun i => ?_)
        simp [hZ₁, normalVelocity, su2Mat, Complex.re_add_im]
      have hz₂ : ∀ γ, M₂ 0 β (fun i => Y₂ (x₂ i)) γ 0 1 = z γ := fun γ => by
        rw [hN₂ 0 β τ Y₂ _ hτ hY₂ hX₂, ← hw]
        refine congrArg (fun u => N₂ 0 β u γ) (funext fun i => ?_)
        simp [hZ₂, normalVelocity, su2Mat, Complex.re_add_im]
      have h3 : M₂ 0 β (fun i => Y₂ (x₂ i)) = M₁ 0 α fun i => Y₁ (x₁ i) := funext fun γ => by
        rw [eq_su2Mat_of_mem (hX₁.mem_su2 γ), eq_su2Mat_of_mem (hX₂.mem_su2 γ), hz₁, hz₂,
          apply_zero_zero_eq_zero hf hfc x₁ hσ hY₁ hX₁ fun i => by
            simp [hZ₁, normalVelocity, su2Mat],
          apply_zero_zero_eq_zero hh hhc x₂ hτ hY₂ hX₂ fun i => by
            simp [hZ₂, normalVelocity, su2Mat]]
      obtain ⟨C, hC, h4, -⟩ := hc σ τ Y₁ Y₂ _ hσ hτ hY₁ hY₂ hX₁ (h3 ▸ hX₂)
      refine ⟨C 0 1, funext fun γ => ?_⟩
      rw [← hz₁, h4, hC₁ C hC, hC01]
    · rintro _ ⟨c, rfl⟩
      exact ⟨(isRegularAt_range_of_leftInverse hf hfc x₁ hfl h₁).coboundary_mem c,
        (isRegularAt_range_of_leftInverse hh hhc x₂ hhl h₂).coboundary_mem c⟩

end ComparisonTheorems.Walker
