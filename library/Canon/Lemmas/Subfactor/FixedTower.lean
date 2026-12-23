import Canon.Lemmas.Subfactor.JonesTower

/-!
# Fixed points of an algebraic Jones tower

Let `T 0 ⊆ T 1 ⊆ ⋯` be an algebraic Jones tower with projections `e` and trace `tr`, and `σ` a
family of star-endomorphisms that preserve the levels and the trace and fix the projections. The
fixed points of the family in the levels form an algebraic Jones tower with the same projections
and trace as soon as the first step has a basis of fixed points, that is, elements `u i`, `v i` of
`T 1` fixed by the family with `∑ i, u i * e 1 * v i = 1`.

This is how the tower of an inclusion `R ^ G ⊆ R ^ S` is obtained from a tower with an action of
`G`.

## Main results

* `Subfactor.FixedTower.level`: the fixed points in a level.
* `Subfactor.FixedTower.exists_basis`: every step has a basis of fixed points.
* `Subfactor.FixedTower.isAlgebraicJonesTower`: the fixed points form an algebraic Jones tower.
-/

namespace Subfactor

namespace FixedTower

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {ι : Type*}

/-- The elements of `S` that are fixed by all the endomorphisms `σ g`. -/
def level (σ : ι → B →⋆ₐ[ℂ] B) (S : StarSubalgebra ℂ B) : StarSubalgebra ℂ B :=
  S ⊓ ⨅ g, StarAlgHom.equalizer (σ g) (StarAlgHom.id ℂ B)

/-- Membership in the fixed points of a level. -/
theorem mem_level {σ : ι → B →⋆ₐ[ℂ] B} {S : StarSubalgebra ℂ B} {x : B} :
    x ∈ level σ S ↔ x ∈ S ∧ ∀ g, σ g x = x := by
  simp [level, StarSubalgebra.mem_inf, StarSubalgebra.mem_iInf, StarAlgHom.mem_equalizer]

/-- The fixed points in a level lie in it. -/
theorem level_le (σ : ι → B →⋆ₐ[ℂ] B) (S : StarSubalgebra ℂ B) : level σ S ≤ S :=
  fun _ hx => (mem_level.1 hx).1

/-- The fixed points are monotone in the level. -/
theorem level_mono (σ : ι → B →⋆ₐ[ℂ] B) {S S' : StarSubalgebra ℂ B} (h : S ≤ S') :
    level σ S ≤ level σ S' := fun _ hx =>
  mem_level.2 ⟨h (mem_level.1 hx).1, (mem_level.1 hx).2⟩

variable {σ : ι → B →⋆ₐ[ℂ] B}

/-- The conditional expectation of a fixed point of `T (k + 1)` onto `T k` is fixed. -/
theorem map_eq_of_e_mul_mul_e_eq (h : IsAlgebraicJonesTower T e tr)
    (hσT : ∀ g k, ∀ x ∈ T k, σ g x ∈ T k) (hσe : ∀ g k, σ g (e k) = e k) (g : ι) (k : ℕ)
    {x y : B} (hxg : σ g x = x) (hy : y ∈ T k)
    (hxy : e (k + 1) * x * e (k + 1) = y * e (k + 1)) : σ g y = y := by
  have h1 := congrArg (σ g) hxy
  rw [map_mul, map_mul, map_mul, hσe, hxg, hxy] at h1
  have h2 := h.eq_zero_of_mul_e k (sub_mem (h.mono k (hσT g k y hy)) (h.mono k hy))
    (by rw [sub_mul, ← h1, sub_self])
  exact sub_eq_zero.1 h2

/-- An element of `T (k + 2)` times `e (k + 1)` is pulled down to `T (k + 1)`. -/
theorem exists_mul_e_eq (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {z : B}
    (hz : z ∈ T (k + 2)) : ∃ y ∈ T (k + 1), z * e (k + 1) = y * e (k + 1) := by
  have hz' : z ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y} := by
    rw [h.span_eq k]; exact hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    obtain ⟨w, hw, -, hwe⟩ := h.e_mul_mul_e k y hy
    refine ⟨x * w, mul_mem hx (h.mono k hw), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_assoc (e (k + 1)), hwe, mul_assoc]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy, hye⟩ := ha
    obtain ⟨y', hy', hye'⟩ := hb
    exact ⟨y + y', add_mem hy hy', by rw [add_mul, add_mul, hye, hye']⟩
  | smul c a _ ha =>
    obtain ⟨y, hy, hye⟩ := ha
    exact ⟨c • y, SMulMemClass.smul_mem c hy, by rw [smul_mul_assoc, smul_mul_assoc, hye]⟩

/-- The Jones projection `e (k + 1)` is a fixed point of `T (k + 2)`. -/
theorem e_mem_level (h : IsAlgebraicJonesTower T e tr) (hσe : ∀ g k, σ g (e k) = e k) (k : ℕ) :
    e (k + 1) ∈ level σ (T (k + 2)) :=
  mem_level.2 ⟨h.e_mem k, fun g => hσe g _⟩

/-- If the first step has a basis of fixed points, so has every step: a basis `u`, `v` of the step
from `T k` to `T (k + 1)` gives the basis `τ⁻¹ • u i * e (k + 1)`, `e (k + 1) * v i` of the next. -/
theorem exists_basis (h : IsAlgebraicJonesTower T e tr) (hσe : ∀ g k, σ g (e k) = e k) {n : ℕ}
    {u v : Fin n → B} (hu : ∀ i, u i ∈ level σ (T 1)) (hv : ∀ i, v i ∈ level σ (T 1))
    (huv : ∑ i, u i * e 1 * v i = 1) (k : ℕ) :
    ∃ a b : Fin n → B, (∀ i, a i ∈ level σ (T (k + 1))) ∧ (∀ i, b i ∈ level σ (T (k + 1))) ∧
      ∑ i, a i * e (k + 1) * b i = 1 := by
  induction k with
  | zero => exact ⟨u, v, hu, hv, huv⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    refine ⟨fun i => (tr (e 1))⁻¹ • (a i * e (k + 1)), fun i => e (k + 1) * b i,
      fun i => SMulMemClass.smul_mem _
        (mul_mem (level_mono σ (h.mono (k + 1)) (ha i)) (e_mem_level h hσe k)),
      fun i => mul_mem (e_mem_level h hσe k) (level_mono σ (h.mono (k + 1)) (hb i)), ?_⟩
    have key : ∀ i, (tr (e 1))⁻¹ • (a i * e (k + 1)) * e (k + 1 + 1) * (e (k + 1) * b i) =
        a i * e (k + 1) * b i := by
      intro i
      calc (tr (e 1))⁻¹ • (a i * e (k + 1)) * e (k + 1 + 1) * (e (k + 1) * b i)
          = (tr (e 1))⁻¹ • (a i * (e (k + 1) * e (k + 2) * e (k + 1)) * b i) := by
            simp only [smul_mul_assoc, mul_assoc]
        _ = a i * e (k + 1) * b i := by
            rw [h.e_mul_e_succ_mul_e k, mul_smul_comm, smul_mul_assoc, smul_smul,
              inv_mul_cancel₀ h.tau_ne_zero, one_smul]
    simp only [key, hab]

/-- **Fixed points of an algebraic Jones tower.** The fixed points in the levels of a family of
star-endomorphisms that preserve levels and trace and fix the projections form an algebraic Jones
tower, provided that the first step has a basis of fixed points. -/
theorem isAlgebraicJonesTower (h : IsAlgebraicJonesTower T e tr)
    (hσT : ∀ g k, ∀ x ∈ T k, σ g x ∈ T k) (hσe : ∀ g k, σ g (e k) = e k) {n : ℕ}
    {u v : Fin n → B} (hu : ∀ i, u i ∈ level σ (T 1)) (hv : ∀ i, v i ∈ level σ (T 1))
    (huv : ∑ i, u i * e 1 * v i = 1) :
    IsAlgebraicJonesTower (fun k => level σ (T k)) e tr := by
  refine ⟨fun k => level_mono σ (h.mono k), h.tr_one,
    fun k x hx y hy => h.tr_mul_comm k x (level_le σ _ hx) y (level_le σ _ hy),
    fun k x hx => h.tr_star_mul_self_pos k x (level_le σ _ hx), h.e_zero, h.e_isStarProjection,
    fun k x hx => ?_, fun k => ?_, fun k x hx => h.markov k x (level_le σ _ hx)⟩
  · obtain ⟨hxT, hxg⟩ := mem_level.1 hx
    obtain ⟨y, hy, hyz, hye⟩ := h.e_mul_mul_e k x hxT
    exact ⟨y, mem_level.2 ⟨hy, fun g => map_eq_of_e_mul_mul_e_eq h hσT hσe g k (hxg g) hy hye⟩,
      fun z hz => hyz z (level_le σ _ hz), hye⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact (level σ (T (k + 2))).mul_mem ((level σ (T (k + 2))).mul_mem
        (level_mono σ (h.mono (k + 1)) hx) (e_mem_level h hσe k))
        (level_mono σ (h.mono (k + 1)) hy)
    · intro z hz
      obtain ⟨a, b, ha, hb, hab⟩ := exists_basis h hσe hu hv huv k
      obtain ⟨hzT, hzg⟩ := mem_level.1 (show z ∈ level σ (T (k + 2)) from hz)
      have hpull : ∀ i, ∃ y ∈ level σ (T (k + 1)), z * a i * e (k + 1) = y * e (k + 1) := by
        intro i
        obtain ⟨haT, hag⟩ := mem_level.1 (ha i)
        obtain ⟨y, hy, hye⟩ := exists_mul_e_eq h k (mul_mem hzT (h.mono (k + 1) haT))
        refine ⟨y, mem_level.2 ⟨hy, fun g => ?_⟩, hye⟩
        have h1 := congrArg (σ g) hye
        rw [map_mul, map_mul, map_mul, hσe, hzg g, hag g, hye] at h1
        exact sub_eq_zero.1 (h.eq_zero_of_mul_e k (sub_mem (hσT g (k + 1) y hy) hy)
          (by rw [sub_mul, ← h1, sub_self]))
      choose y hy hye using hpull
      have hzsum : z = ∑ i, y i * e (k + 1) * b i := by
        conv_lhs => rw [← mul_one z, ← hab, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, hye]
      rw [hzsum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.subset_span ⟨y i, hy i, b i, hb i, rfl⟩

end FixedTower

end Subfactor
