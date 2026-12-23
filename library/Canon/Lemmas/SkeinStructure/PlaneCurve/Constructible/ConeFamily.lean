/-
Families of cones with their spaces of translations.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexFamily
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Weighted

/-!
# Families of cones

A family of cones without their vertices, stable under families of linear translations, is
counted at a vector by the functionals with value one on a member and on the vector that kill
the translations: the functionals that do not kill them cancel by a torus.

## Main results

* `SkeinStructure.Constructible.chi_coneFamily`.
-/

open Set Matrix

noncomputable section

namespace SkeinStructure.Constructible

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/-- **Cone families.**  The part of a cone family at `ξ₀` has the Euler characteristic of the
members with the functionals that are one on the member and on `ξ₀` and kill the translations. -/
theorem chi_coneFamily {X : Set (ι ⊕ κ → ℂ)} (hX : IsConstructible (complexCoord ⁻¹' X))
    (hcone : ∀ z ∈ X, ∀ t : ℂ, t ≠ 0 → Sum.elim (z ∘ Sum.inl) (t • (z ∘ Sum.inr)) ∈ X)
    (h0 : ∀ z ∈ X, z ∘ Sum.inr ≠ 0) (L : (ι → ℂ) → Matrix μ κ ℂ)
    (hL : ∀ i k, IsRationalOn (fun z => L (complexCoord z) i k) univ)
    (hadd : ∀ z ∈ X, ∀ l, L (z ∘ Sum.inl) *ᵥ l = 0 →
      Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr + l) ∈ X)
    (ξ₀ : κ → ℂ) :
    IsConstructible (complexCoord ⁻¹' {y : (ι ⊕ κ) ⊕ κ → ℂ | y ∘ Sum.inl ∈ X ∧
        (y ∘ Sum.inr) ⬝ᵥ ((y ∘ Sum.inl) ∘ Sum.inr) = 1 ∧ (y ∘ Sum.inr) ⬝ᵥ ξ₀ = 1 ∧
        ∀ l, L ((y ∘ Sum.inl) ∘ Sum.inl) *ᵥ l = 0 → (y ∘ Sum.inr) ⬝ᵥ l = 0}) ∧
      chi (complexCoord ⁻¹' {y : (ι ⊕ κ) ⊕ κ → ℂ | y ∘ Sum.inl ∈ X ∧
        (y ∘ Sum.inr) ⬝ᵥ ((y ∘ Sum.inl) ∘ Sum.inr) = 1 ∧ (y ∘ Sum.inr) ⬝ᵥ ξ₀ = 1 ∧
        ∀ l, L ((y ∘ Sum.inl) ∘ Sum.inl) *ᵥ l = 0 → (y ∘ Sum.inr) ⬝ᵥ l = 0}) =
      chi (complexCoord ⁻¹' {z ∈ X | z ∘ Sum.inr = ξ₀}) := by
  classical
  -- the functionals with values `c` on the member and `1` on `ξ₀`
  let M : (ι ⊕ κ → ℂ) → Matrix (Fin 2) κ ℂ := fun z => Matrix.of ![z ∘ Sum.inr, ξ₀]
  have hsys : ∀ (z : ι ⊕ κ → ℂ) u c, M z *ᵥ u = ![c, 1] ↔
      u ⬝ᵥ (z ∘ Sum.inr) = c ∧ u ⬝ᵥ ξ₀ = 1 := fun z u c => by
    rw [dotProduct_comm u, dotProduct_comm u, funext_iff, Fin.forall_fin_two]
    exact Iff.rfl
  let J : ℂ → Set ((ι ⊕ κ) ⊕ κ → ℂ) := fun c => {y | y ∘ Sum.inl ∈ X ∧
    (y ∘ Sum.inr) ⬝ᵥ ((y ∘ Sum.inl) ∘ Sum.inr) = c ∧ (y ∘ Sum.inr) ⬝ᵥ ξ₀ = 1}
  have hJeq : ∀ c, J c = {y | y ∘ Sum.inl ∈ X ∧ M (y ∘ Sum.inl) *ᵥ (y ∘ Sum.inr) = ![c, 1]} :=
    fun c => Set.ext fun y => and_congr_right fun _ => (hsys _ _ c).symm
  have hJfam := fun c => chi_affineFamily hX M (fun _ => ![c, 1])
    (fun i k => by
      fin_cases i
      · exact isRationalOn_complexCoord _ (Sum.inr k)
      · exact IsRationalOn.const _ _) fun i => IsRationalOn.const _ _
  have hJ : ∀ c, IsConstructible (complexCoord ⁻¹' J c) := fun c => by
    rw [hJeq]; exact (hJfam c).1
  -- the members with a translation on which the functional is one
  let M' : ((ι ⊕ κ) ⊕ κ → ℂ) → Matrix (μ ⊕ Unit) κ ℂ := fun y =>
    Matrix.of (Sum.elim (L ((y ∘ Sum.inl) ∘ Sum.inl)) fun _ => y ∘ Sum.inr)
  let b' : μ ⊕ Unit → ℂ := Sum.elim 0 1
  have hsys' : ∀ y l, M' y *ᵥ l = b' ↔
      L ((y ∘ Sum.inl) ∘ Sum.inl) *ᵥ l = 0 ∧ (y ∘ Sum.inr) ⬝ᵥ l = 1 := fun y l => by
    rw [funext_iff, Sum.forall, funext_iff]
    exact and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩
  let T : ℂ → Set (((ι ⊕ κ) ⊕ κ) ⊕ κ → ℂ) := fun c =>
    {z | z ∘ Sum.inl ∈ J c ∧ M' (z ∘ Sum.inl) *ᵥ (z ∘ Sum.inr) = b'}
  have hTfam := fun c => chi_affineFamily (hJ c) M' (fun _ => b')
    (fun i k => by
      rcases i with i | i
      · exact ((hL i k).comp_coordMap
          (fun q : ι × Bool => (Sum.inl (Sum.inl q.1), q.2)) fun z _ => mem_univ _)
      · exact isRationalOn_complexCoord _ (Sum.inr k)) fun i => IsRationalOn.const _ _
  let J₁ : Set ((ι ⊕ κ) ⊕ κ → ℂ) := {y ∈ J 1 | ∃ l, M' y *ᵥ l = b'}
  have hJ₁c : IsConstructible (complexCoord ⁻¹' J₁) := (hTfam 1).2.1
  have hJ₂ : {y : (ι ⊕ κ) ⊕ κ → ℂ | y ∘ Sum.inl ∈ X ∧
      (y ∘ Sum.inr) ⬝ᵥ ((y ∘ Sum.inl) ∘ Sum.inr) = 1 ∧ (y ∘ Sum.inr) ⬝ᵥ ξ₀ = 1 ∧
      ∀ l, L ((y ∘ Sum.inl) ∘ Sum.inl) *ᵥ l = 0 → (y ∘ Sum.inr) ⬝ᵥ l = 0} = J 1 \ J₁ := by
    ext y
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, h2, h3⟩, fun ⟨_, l, hl⟩ => ?_⟩
      obtain ⟨hl, hl'⟩ := (hsys' y l).1 hl
      exact one_ne_zero (hl'.symm.trans (h4 l hl))
    · rintro ⟨⟨h1, h2, h3⟩, hn⟩
      refine ⟨h1, h2, h3, fun l hl => by_contra fun hne => hn ⟨⟨h1, h2, h3⟩,
        ((y ∘ Sum.inr) ⬝ᵥ l)⁻¹ • l, (hsys' y _).2 ⟨?_, ?_⟩⟩⟩
      · rw [mulVec_smul, hl, smul_zero]
      · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  -- these cancel
  have hJ₁0 : chi (complexCoord ⁻¹' J₁) = 0 := by
    rw [← (hTfam 1).2.2]
    -- translate the member, then scale it
    let f : (((ι ⊕ κ) ⊕ κ) ⊕ κ → ℂ) → ((ι ⊕ κ) ⊕ κ) ⊕ κ → ℂ := fun z =>
      Sum.elim (Sum.elim (Sum.elim ((z ∘ Sum.inl ∘ Sum.inl) ∘ Sum.inl)
        ((z ∘ Sum.inl ∘ Sum.inl) ∘ Sum.inr - z ∘ Sum.inr)) (z ∘ Sum.inl ∘ Sum.inr)) (z ∘ Sum.inr)
    let g : (((ι ⊕ κ) ⊕ κ) ⊕ κ → ℂ) → ((ι ⊕ κ) ⊕ κ) ⊕ κ → ℂ := fun z =>
      Sum.elim (Sum.elim (Sum.elim ((z ∘ Sum.inl ∘ Sum.inl) ∘ Sum.inl)
        ((z ∘ Sum.inl ∘ Sum.inl) ∘ Sum.inr + z ∘ Sum.inr)) (z ∘ Sum.inl ∘ Sum.inr)) (z ∘ Sum.inr)
    have hT0 : chi (complexCoord ⁻¹' T 0) = 0 := by
      refine chi_eq_zero_of_scaling (hTfam 0).1
        (Sum.elim (Sum.elim (Sum.elim 0 1) 0) 0) (fun t ht z hz => ?_) fun z hz => ?_
      · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hz
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · convert hcone _ h1 t ht using 1
          funext i
          rcases i with i | i <;> simp
        · have : (fun i => t ^ (Sum.elim (Sum.elim (Sum.elim 0 1) 0) 0 i : ℤ) * z i) ∘
              Sum.inl ∘ Sum.inl ∘ Sum.inr = t • (z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr) := by
            funext i; simp
          simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.one_apply,
            zpow_zero, zpow_one, one_mul, dotProduct] at h2 ⊢
          rw [show ∑ i, z (Sum.inl (Sum.inr i)) * (t * z (Sum.inl (Sum.inl (Sum.inr i)))) =
            t * ∑ i, z (Sum.inl (Sum.inr i)) * z (Sum.inl (Sum.inl (Sum.inr i))) from by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, h2, mul_zero]
        · simpa [Function.comp_def] using h3
        · have e : M' (((fun i => t ^ (Sum.elim (Sum.elim (Sum.elim 0 1) 0) 0 i : ℤ) * z i)) ∘
              Sum.inl) = M' (z ∘ Sum.inl) := by
            simp [M', Function.comp_def]
          rw [e]
          simpa [Function.comp_def] using h4
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 _ hz.1.1)
        exact ⟨Sum.inl (Sum.inl (Sum.inr i)), by simp, hi⟩
    rw [← hT0]
    have hrat : ∀ (c : ℂ) (k : ((ι ⊕ κ) ⊕ κ) ⊕ κ), IsRationalOn (fun x => f (complexCoord x) k)
        (complexCoord ⁻¹' T c) ∧ IsRationalOn (fun x => g (complexCoord x) k)
        (complexCoord ⁻¹' T c) := fun c k => by
      rcases k with ((k | k) | k) | k
      · exact ⟨isRationalOn_complexCoord _ (Sum.inl (Sum.inl (Sum.inl k))),
          isRationalOn_complexCoord _ (Sum.inl (Sum.inl (Sum.inl k)))⟩
      · exact ⟨(isRationalOn_complexCoord _ (Sum.inl (Sum.inl (Sum.inr k)))).sub
            (isRationalOn_complexCoord _ (Sum.inr k)),
          (isRationalOn_complexCoord _ (Sum.inl (Sum.inl (Sum.inr k)))).add
            (isRationalOn_complexCoord _ (Sum.inr k))⟩
      · exact ⟨isRationalOn_complexCoord _ (Sum.inl (Sum.inr k)),
          isRationalOn_complexCoord _ (Sum.inl (Sum.inr k))⟩
      · exact ⟨isRationalOn_complexCoord _ (Sum.inr k), isRationalOn_complexCoord _ (Sum.inr k)⟩
    have hfg : ∀ z, f (g z) = z ∧ g (f z) = z := fun z => by
      constructor <;> funext i <;> rcases i with ((i | i) | i) | i <;> simp [f, g]
    have hmove : ∀ c d, ∀ z ∈ T c, ∀ sgn : ℂ, c + sgn = d →
        Sum.elim (Sum.elim (Sum.elim ((z ∘ Sum.inl ∘ Sum.inl) ∘ Sum.inl)
          ((z ∘ Sum.inl ∘ Sum.inl) ∘ Sum.inr + sgn • (z ∘ Sum.inr))) (z ∘ Sum.inl ∘ Sum.inr))
          (z ∘ Sum.inr) ∈ T d := by
      rintro c d z ⟨⟨h1, h2, h3⟩, h4⟩ sgn rfl
      obtain ⟨hl, hl'⟩ := (hsys' _ _).1 h4
      refine ⟨⟨?_, ?_, h3⟩, (hsys' _ _).2 ⟨hl, hl'⟩⟩
      · exact hadd _ h1 _ (by rw [mulVec_smul]; exact (smul_eq_zero_of_right sgn hl))
      · show (z ∘ Sum.inl ∘ Sum.inr) ⬝ᵥ
          ((z ∘ Sum.inl ∘ Sum.inl) ∘ Sum.inr + sgn • (z ∘ Sum.inr)) = c + sgn
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        exact congrArg₂ (· + ·) h2 ((congrArg (sgn * ·) hl').trans (mul_one sgn))
    refine chi_eq_of_rational_bijOn (hTfam 1).1 (hTfam 0).1 (fun k => (hrat 1 k).1)
      (fun k => (hrat 0 k).2) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => (hfg _).2)
      fun x _ => (hfg _).1
    · show complexCoord (realCoord _) ∈ T 0
      rw [complexCoord_realCoord]
      simpa [f, ← sub_eq_add_neg] using hmove 1 0 _ hx (-1) (by ring)
    · show complexCoord (realCoord _) ∈ T 1
      rw [complexCoord_realCoord]
      simpa [g] using hmove 0 1 _ hx 1 (by ring)
  -- the whole family counts the part at `ξ₀`
  have hX0 : IsConstructible (complexCoord ⁻¹' {z ∈ X | z ∘ Sum.inr = ξ₀}) := by
    convert hX.inter (((isAlgebraic_singleton (realCoord ξ₀)).isConstructible).preimage_coordMap
      (fun q : κ × Bool => ((Sum.inr q.1 : ι ⊕ κ), q.2))) using 1
    ext z
    refine and_congr_right fun _ => ?_
    show complexCoord z ∘ Sum.inr = ξ₀ ↔ (fun q : κ × Bool => z (Sum.inr q.1, q.2)) = realCoord ξ₀
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h]
      funext ⟨k, s⟩
      cases s <;> rfl
    · rw [← complexCoord_realCoord ξ₀, ← h]
      rfl
  have hJ1 : chi (complexCoord ⁻¹' J 1) =
      chi (complexCoord ⁻¹' {z ∈ X | z ∘ Sum.inr = ξ₀}) := by
    rw [hJeq, (hJfam 1).2.2]
    set S := {z ∈ X | ∃ u, M z *ᵥ u = ![1, 1]}
    by_cases hξ : ξ₀ = 0
    · subst hξ
      have e1 : S = ∅ := eq_empty_of_forall_notMem fun z ⟨_, u, hu⟩ => by
        simpa using ((hsys z u 1).1 hu).2
      have e2 : {z ∈ X | z ∘ Sum.inr = 0} = ∅ :=
        eq_empty_of_forall_notMem fun z ⟨hz, h⟩ => h0 z hz h
      rw [e1, e2]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hξ
    let u₀ : κ → ℂ := Pi.single j (ξ₀ j)⁻¹
    have hu₀ : u₀ ⬝ᵥ ξ₀ = 1 := by
      rw [single_dotProduct, inv_mul_cancel₀ hj]
    have hsub : {z ∈ X | z ∘ Sum.inr = ξ₀} ⊆ S := fun z ⟨hz, h⟩ =>
      ⟨hz, u₀, (hsys z u₀ 1).2 ⟨h.symm ▸ hu₀, hu₀⟩⟩
    have hrest : complexCoord ⁻¹' S \ complexCoord ⁻¹' {z ∈ X | z ∘ Sum.inr = ξ₀} =
        complexCoord ⁻¹' {z ∈ X | ∀ s : ℂ, z ∘ Sum.inr ≠ s • ξ₀} := by
      rw [← preimage_sdiff]
      congr 1
      ext z
      constructor
      · rintro ⟨⟨hz, u, hu⟩, hne⟩
        refine ⟨hz, fun s hs => hne ⟨hz, ?_⟩⟩
        obtain ⟨h1, h2⟩ := (hsys z u 1).1 hu
        rw [hs, dotProduct_smul, h2, smul_eq_mul, mul_one] at h1
        rw [hs, h1, one_smul]
      · rintro ⟨hz, hne⟩
        refine ⟨⟨hz, ?_⟩, fun h => hne 1 (by rw [one_smul]; exact h.2)⟩
        -- some functional kills `ξ₀` but not the member
        obtain ⟨k, hk⟩ : ∃ k, (z ∘ Sum.inr) k ≠ ((u₀ ⬝ᵥ (z ∘ Sum.inr)) • ξ₀) k :=
          Function.ne_iff.1 (hne _)
        let u₁ : κ → ℂ := Pi.single k 1 - ξ₀ k • u₀
        have h1 : u₁ ⬝ᵥ ξ₀ = 0 := by
          rw [sub_dotProduct, single_dotProduct, smul_dotProduct, hu₀]
          simp
        have h2 : u₁ ⬝ᵥ (z ∘ Sum.inr) ≠ 0 := by
          rw [sub_dotProduct, single_dotProduct, smul_dotProduct, one_mul, smul_eq_mul, sub_ne_zero]
          simpa [mul_comm] using hk
        refine ⟨u₀ + ((1 - u₀ ⬝ᵥ (z ∘ Sum.inr)) / (u₁ ⬝ᵥ (z ∘ Sum.inr))) • u₁,
          (hsys z _ 1).2 ⟨?_, ?_⟩⟩
        · rw [add_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ h2]
          ring
        · rw [add_dotProduct, smul_dotProduct, h1, hu₀]
          simp
    have hS : IsConstructible (complexCoord ⁻¹' S) := (hJfam 1).2.1
    have hI : chi (complexCoord ⁻¹' {z ∈ X | ∀ s : ℂ, z ∘ Sum.inr ≠ s • ξ₀}) = 0 := by
      refine chi_eq_zero_of_scaling (hrest ▸ hS.diff hX0) (Sum.elim 0 1) (fun t ht z hz => ?_)
        fun z hz => ?_
      · have e : (fun i => t ^ (Sum.elim 0 1 i : ℤ) * z i) =
            Sum.elim (z ∘ Sum.inl) (t • (z ∘ Sum.inr)) := by
          funext i; rcases i with i | i <;> simp
        rw [e]
        refine ⟨hcone z hz.1 t ht, fun s hs => hz.2 (t⁻¹ * s) ?_⟩
        rw [← smul_smul, ← hs, Sum.elim_comp_inr, smul_smul, inv_mul_cancel₀ ht, one_smul]
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 _ hz.1)
        exact ⟨Sum.inr i, by simp, hi⟩
    have := chi_diff hS hX0 (preimage_mono hsub)
    rw [hrest, hI] at this
    lia
  rw [hJ₂, preimage_sdiff]
  refine ⟨(hJ 1).diff hJ₁c, ?_⟩
  rw [chi_diff (hJ 1) hJ₁c (preimage_mono fun y hy => hy.1), hJ₁0, hJ1, sub_zero]

end SkeinStructure.Constructible

end
