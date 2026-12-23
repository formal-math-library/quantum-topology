/-
The family of theories that a cohomological field theory gives over its vector space.
-/
import Canon.Lemmas.FurtherTheory.GiventalAction.TranslationAdd
import Canon.Lemmas.Supplements.UnitalCohFT.EulerDefect
import Canon.Lemmas.Supplements.UnitalCohFT.PushForward

/-!
# The family of a cohomological field theory

A cohomological field theory `Ω` on `V` gives the formal family of theories
`_uΩ(v) = ∑_m (-1)^m / m! π_*Ω(v, u, …, u)` over `V`.  If `Ω` is homogeneous for the vector `r`, then
so is `_uΩ`, wherever it converges, for the vector `r - u + μ u`.

## Main definitions

* `UnitalCohFT.insertion M w`: insert `w` at a new point and forget the point.
* `UnitalCohFT.IsFamilyValue F F' u`: the theory `F'` is the value at `u` of the family of `F`.

## Main results

* `UnitalCohFT.halfDegree_insertion_pow`: homogeneity of the terms of the family.
* `UnitalCohFT.IsFamilyValue.isHomogeneous`: homogeneity of the family.
* `UnitalCohFT.isHomogeneous_iff_family`: homogeneity is the law of the family.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass StableMappingClass.Recon FurtherTheory.Translation

noncomputable section

namespace UnitalCohFT

/-! ### Half the degree and push-forward -/

section HalfDegree

variable {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford) {g n : ℕ} (h : 2 < 2 * g + n)

include hM h

/-- The integral sees the degree of the fundamental class only. -/
theorem integral_halfDegree (x : ComplexCohomology (M.space g n)) :
    M.integral g n (ComplexCohomology.halfDegree (M.space g n) x) =
      (3 * g + n - 3) * M.integral g n x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  | of k a =>
    rw [← DirectSum.lof_eq_of ℂ]
    have e : ComplexCohomology.halfDegree (M.space g n) (ComplexCohomology.of k a) =
        ((k : ℂ) / 2) • ComplexCohomology.of k a := DirectSum.toModule_lof ℂ k a
    refine (congrArg _ e).trans ((map_smul _ _ _).trans ?_)
    by_cases hk : k = 2 * (3 * g + n - 3)
    · have : (k : ℂ) / 2 = 3 * g + n - 3 := by
        rw [hk, Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [this]
      rfl
    · have h0 := (integralFacts_of_isDeligneMumford hM).integral_of g n h k a hk
      exact (smul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm

/-- Half the degree may be moved to the other factor. -/
theorem integral_halfDegree_mul (x y : ComplexCohomology (M.space g n)) :
    M.integral g n (ComplexCohomology.halfDegree (M.space g n) x * y) =
      (3 * g + n - 3) * M.integral g n (x * y) -
        M.integral g n (x * ComplexCohomology.halfDegree (M.space g n) y) := by
  rw [← integral_halfDegree hM h, Supplements.CohFT.halfDegree_mul, map_add, add_sub_cancel_right]

/-- **The push-forward along a forgetful map lowers half the degree by one.** -/
theorem isPushforward_halfDegree {α : ComplexCohomology (M.space g (n + 1))}
    {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (ComplexCohomology.halfDegree _ α) (ComplexCohomology.halfDegree _ β + β) := by
  intro γ
  rw [add_mul, map_add, integral_halfDegree_mul hM h, integral_halfDegree_mul hM (by omega),
    FurtherTheory.CohFT.halfDegree_pullback, hβ, hβ]
  push_cast
  ring

/-- A sum with half the degree of its first class, under an integral. -/
theorem integral_sub_halfDegree_mul {ι : Type*} [Fintype ι] (c : ℂ)
    (x : ComplexCohomology (M.space g n)) (y : ι → ComplexCohomology (M.space g n))
    (γ : ComplexCohomology (M.space g n)) :
    M.integral g n ((c • x + ∑ i, y i - ComplexCohomology.halfDegree (M.space g n) x) * γ) =
      c * M.integral g n (x * γ) + ∑ i, M.integral g n (y i * γ) -
        ((3 * (g : ℂ) + n - 3) * M.integral g n (x * γ) -
          M.integral g n (x * ComplexCohomology.halfDegree (M.space g n) γ)) := by
  rw [← integral_halfDegree_mul hM h]
  obtain ⟨φ, hφ⟩ : ∃ φ : ComplexCohomology (M.space g n) →ₗ[ℂ] ℂ,
      ∀ x, M.integral g n (x * γ) = φ x :=
    ⟨(M.integral g n).comp (LinearMap.mulRight ℂ γ), fun _ => rfl⟩
  simp only [hφ, map_sub, map_add, map_smul, map_sum, smul_eq_mul]

end HalfDegree

/-! ### Insertions -/

variable {M : ModuliIntersectionData.{1}} {V : Type*}

/-- Exchanging the last two vectors. -/
theorem snoc_snoc_comp_swap {n : ℕ} (v : Fin n → V) (a b : V) :
    (Fin.snoc (Fin.snoc v a : Fin (n + 1) → V) b : Fin (n + 2) → V) ∘
      Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) =
      (Fin.snoc (Fin.snoc v b : Fin (n + 1) → V) a : Fin (n + 2) → V) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [Equiv.swap_apply_right]
  | cast i =>
    induction i using Fin.lastCases with
    | last => simp [Equiv.swap_apply_left]
    | cast i =>
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        ((Fin.castSucc_injective _).ne (Fin.castSucc_lt_last i).ne) (Fin.castSucc_lt_last _).ne]
      simp

variable [AddCommGroup V]

variable (M) in
/-- The **insertion** of `w`: the push-forward of `Θ(v, w)` along forgetting the last point. -/
def insertion (w : V) : M.ClassFamily V →ₗ[ℂ] M.ClassFamily V :=
  derivative M (Pi.single 0 w)

variable [Module ℂ V] (hM : M.IsDeligneMumford) {Θ : M.ClassFamily V}
  (hΘ : Θ ∈ M.naturalFamilies V)

include hM hΘ

/-- The defining property of the insertion. -/
theorem isPushforward_insertion (w : V) {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (Θ g (n + 1) (Fin.snoc v w)) (insertion M w Θ g n v) := by
  refine Eq.mp ?_ (isPushforward_derivative hM (Pi.single 0 w) Θ h le_rfl v)
  congr 1
  obtain ⟨m, hm⟩ : ∃ m, 3 * g + n - 1 = m + 1 := ⟨3 * g + n - 2, by omega⟩
  rw [hm, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => ?_]
  · simp
  · rw [Fin.val_succ, Pi.single_eq_of_ne (Nat.succ_ne_zero _),
      eq_zero_of_mem hΘ (by omega) _ ⟨Fin.last n, Fin.snoc_last _ _⟩, zero_mul]

/-- The insertion of a natural family is natural. -/
theorem insertion_mem (w : V) : insertion M w Θ ∈ M.naturalFamilies V :=
  derivative_mem hM _ hΘ

/-- So are the repeated insertions. -/
theorem insertion_pow_mem (u : V) (m : ℕ) : (insertion M u ^ m) Θ ∈ M.naturalFamilies V := by
  induction m generalizing Θ with
  | zero => exact hΘ
  | succ m ih => exact ih (insertion_mem hM hΘ u)

/-- **Insertions commute.** -/
theorem insertion_comm (a b : V) {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    insertion M a (insertion M b Θ) g n v = insertion M b (insertion M a Θ) g n v := by
  have h' : 2 < 2 * g + (n + 1) := by omega
  have key := fun a b => IsPushforward.comp (isPushforward_insertion hM hΘ b h' (Fin.snoc v a))
    (isPushforward_insertion hM (insertion_mem hM hΘ b) a h v)
  have h1 := isPushforward_swap hM h h' (key a b)
  rw [(hΘ g (n + 2) (by omega)).2, snoc_snoc_comp_swap] at h1
  exact IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM h) h1 (key b a)

/-- The insertion is linear in the vector. -/
theorem insertion_sub (a b : V) {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    insertion M (a - b) Θ g n v = insertion M a Θ g n v - insertion M b Θ g n v := by
  obtain ⟨W, hW⟩ := (hΘ g (n + 1) (by omega)).1
  refine IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM h)
    (isPushforward_insertion hM hΘ (a - b) h v) ?_
  rw [show Θ g (n + 1) (Fin.snoc v (a - b)) = Θ g (n + 1) (Fin.snoc v a) -
    Θ g (n + 1) (Fin.snoc v b) by rw [hW, hW, hW]; exact map_sub (W.curryRight v) a b]
  exact IsPushforward.sub (isPushforward_insertion hM hΘ a h v)
    (isPushforward_insertion hM hΘ b h v)

/-- The powers of an insertion are the push-forwards of `Θ(v, u, …, u)`. -/
theorem isPushforward_insertion_pow (u : V) {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) (m : ℕ) :
    IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
      (Θ g (n + m) (Fin.append v fun _ => u)) ((insertion M u ^ m) Θ g n v) := by
  induction m generalizing Θ with
  | zero =>
    intro γ
    have e : (Fin.append v fun _ : Fin 0 => u) = v := funext fun i => Fin.append_left v _ i
    simp [forgetMany, singularCohomologyRingMap_id, e]
  | succ m ih =>
    have h1 := isPushforward_insertion hM hΘ u (by omega : 2 < 2 * g + (n + m))
      (Fin.append v fun _ => u)
    rw [← Fin.append_snoc, show (Fin.snoc (fun _ : Fin m => u) u : Fin (m + 1) → V) = fun _ => u
      from funext fun i => by induction i using Fin.lastCases <;> simp] at h1
    exact IsPushforward.comp h1 (ih (insertion_mem hM hΘ u))

omit hM hΘ

/-! ### Homogeneity of the family -/

variable [FiniteDimensional ℂ V] (F : UnitalCohFT M V) {μ : Module.End ℂ V} {δ : ℂ} {r : V}

/-- The classes of a theory form a natural family. -/
theorem omega_mem : (fun g n v => F.omega g n v : M.ClassFamily V) ∈ M.naturalFamilies V :=
  fun g n h => ⟨⟨F.omega g n, fun _ => rfl⟩, F.omega_relabel h⟩

/-- **Homogeneity of the terms of the family**: the derivative along the linear part `u - μ u` of the
Euler field comes from the term before. -/
theorem halfDegree_insertion_pow (hF : F.IsHomogeneous μ δ r) (u : V) (m : ℕ) {g n : ℕ}
    (h : 2 < 2 * g + n) (v : Fin n → V) :
    let S := fun m => (insertion M u ^ m) fun g n v => F.omega g n v
    ComplexCohomology.halfDegree (M.space g n) (S m g n v) + insertion M r (S m) g n v +
        (m : ℂ) • insertion M (u - μ u) (S (m - 1)) g n v =
      (((g : ℂ) - 1) * δ) • S m g n v + ∑ i, S m g n (Function.update v i (μ (v i))) := by
  have hM := F.isDeligneMumford
  intro S
  have hS : ∀ m, S m ∈ M.naturalFamilies V := insertion_pow_mem hM F.omega_mem u
  have hs : ∀ m, insertion M u (S m) = S (m + 1) := fun m => by
    simp only [S, pow_succ', Module.End.mul_apply]
  induction m generalizing g n with
  | zero =>
    rw [Nat.cast_zero, zero_smul, add_zero]
    refine Eq.trans ?_ (hF g n h v)
    congr 1
    exact ((Supplements.forgetPush_eq_iff hM h).2
      (isPushforward_insertion hM F.omega_mem r h v)).symm
  | succ m ih =>
    have hu := fun v : Fin n → V => isPushforward_insertion hM (hS m) u h v
    have h1 := IsPushforward.add (IsPushforward.add (isPushforward_halfDegree hM h (hu v))
      (isPushforward_insertion hM (insertion_mem hM (hS m) r) u h v))
      (IsPushforward.smul (m : ℂ)
        (isPushforward_insertion hM (insertion_mem hM (hS (m - 1)) (u - μ u)) u h v))
    have h2 := IsPushforward.add (IsPushforward.smul (((g : ℂ) - 1) * δ) (hu v))
      (IsPushforward.add (IsPushforward.sum (s := Finset.univ) fun i _ =>
        hu (Function.update v i (μ (v i)))) (isPushforward_insertion hM (hS m) (μ u) h v))
    have e : ∑ i, S m g (n + 1) (Function.update (Fin.snoc v u : Fin (n + 1) → V) i
        (μ ((Fin.snoc v u : Fin (n + 1) → V) i))) =
        ∑ i, S m g (n + 1) (Fin.snoc (Function.update v i (μ (v i))) u) +
          S m g (n + 1) (Fin.snoc v (μ u)) := by
      rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.update_snoc_last]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.snoc_castSucc, Fin.snoc_update]
    have e' : (m : ℂ) • insertion M u (insertion M (u - μ u) (S (m - 1))) g n v =
        (m : ℂ) • insertion M (u - μ u) (S m) g n v := by
      rcases m with _ | m
      · simp
      · rw [insertion_comm hM (hS _) _ _ h, Nat.add_sub_cancel, hs]
    rw [ih (by omega) (Fin.snoc v u), e] at h1
    have h3 := IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM h) h1 h2
    have h4 := insertion_sub hM (hS m) u (μ u) h v
    rw [e', insertion_comm hM (hS m) u r h, hs] at h3
    rw [hs] at h4
    rw [Nat.add_sub_cancel, Nat.cast_succ, add_smul, one_smul]
    rw [← add_assoc] at h3
    rw [← sub_eq_iff_eq_add.2 h3, h4]
    abel

/-- The theory `F'` is **the value at `u` of the family** `_uΩ(v) = ∑_m (-1)^m / m! π_*Ω(v, u, …, u)`
of the theory `F`: the integrals against every class `γ` are the sums of those of the terms. -/
def IsFamilyValue (F' : UnitalCohFT M V) (u : V) : Prop :=
  ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V) (γ : ComplexCohomology (M.space g n)),
    HasSum (fun m : ℕ => (-1) ^ m / m.factorial * M.integral g (n + m)
      (F.omega g (n + m) (Fin.append v fun _ => u) *
        ComplexCohomology.pullback (M.forgetMany h m) γ))
      (M.integral g n (F'.omega g n v * γ))

namespace IsFamilyValue

variable {F} {F' : UnitalCohFT M V} {u : V} (hF' : F.IsFamilyValue F' u) {g n : ℕ}
  (h : 2 < 2 * g + n) (v : Fin n → V) (γ : ComplexCohomology (M.space g n))

include hF' h

/-- The terms of the family, pushed forward. -/
theorem hasSum : HasSum (fun m : ℕ => (-1) ^ m / m.factorial *
      M.integral g n ((insertion M u ^ m) (fun g n v => F.omega g n v) g n v * γ))
      (M.integral g n (F'.omega g n v * γ)) := by
  simpa only [← isPushforward_insertion_pow F.isDeligneMumford F.omega_mem u h v _ γ] using
    hF' _ _ h v γ

/-- The derivative of the family along `-w`. -/
theorem hasSum_insertion (w : V) : HasSum (fun m : ℕ => (-1) ^ m / m.factorial *
      M.integral g n (insertion M w ((insertion M u ^ m) fun g n v => F.omega g n v) g n v * γ))
      (M.integral g (n + 1) (F'.omega g (n + 1) (Fin.snoc v w) *
        ComplexCohomology.pullback (M.forget h) γ)) := by
  have h1 := hF'.hasSum (by omega) (Fin.snoc v w) (ComplexCohomology.pullback (M.forget h) γ)
  simpa only [← isPushforward_insertion F.isDeligneMumford
    (insertion_pow_mem F.isDeligneMumford F.omega_mem u _) w h v γ] using h1

/-- The same derivative, each term written with the one before. -/
theorem hasSum_insertion_pred (w : V) :
    HasSum (fun m : ℕ => (-1) ^ m / m.factorial * ((m : ℂ) * M.integral g n
      (insertion M w ((insertion M u ^ (m - 1)) fun g n v => F.omega g n v) g n v * γ)))
      (-M.integral g (n + 1) (F'.omega g (n + 1) (Fin.snoc v w) *
        ComplexCohomology.pullback (M.forget h) γ)) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  convert (hF'.hasSum_insertion h v γ w).neg using 2 with m
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  have : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  field_simp

omit h

/-- **Homogeneity of the family**: with `Ω`, its value at `u` is homogeneous, for the same
endomorphism and weight and for the vector `-ξ(u) = r - u + μ u`. -/
theorem isHomogeneous (hF : F.IsHomogeneous μ δ r) : F'.IsHomogeneous μ δ (r - u + μ u) := by
  rw [Supplements.isHomogeneous_iff_isPushforward]
  intro g n h v γ
  have hr := hF'.hasSum_insertion h v γ r
  have hw := hF'.hasSum_insertion_pred h v γ (u - μ u)
  have h1 := (hF'.hasSum h v γ).mul_left (((g : ℂ) - 1) * δ)
  have h2 := hasSum_sum (s := Finset.univ) fun i _ => hF'.hasSum h (Function.update v i (μ (v i))) γ
  have h3 := (hF'.hasSum h v γ).mul_left (3 * (g : ℂ) + n - 3)
  have h4 := hF'.hasSum h v (ComplexCohomology.halfDegree (M.space g n) γ)
  have e (x) : M.integral g (n + 1) (F'.omega g (n + 1) (Fin.snoc v (r - (u - μ u))) * x) =
      M.integral g (n + 1) (F'.omega g (n + 1) (Fin.snoc v r) * x) +
        -M.integral g (n + 1) (F'.omega g (n + 1) (Fin.snoc v (u - μ u)) * x) := by
    rw [← sub_eq_add_neg, ← map_sub, ← sub_mul]
    exact congrArg (fun y => M.integral g (n + 1) (y * x))
      (map_sub ((F'.omega g (n + 1)).curryRight v) r (u - μ u))
  rw [integral_sub_halfDegree_mul F.isDeligneMumford h, sub_add, e]
  refine ((h1.add h2).sub (h3.sub h4)).unique ((hr.add hw).congr_fun fun m => ?_)
  have h5 := integral_sub_halfDegree_mul F.isDeligneMumford h (((g : ℂ) - 1) * δ)
    ((insertion M u ^ m) (fun g n v => F.omega g n v) g n v)
    (fun i => (insertion M u ^ m) (fun g n v => F.omega g n v) g n (Function.update v i (μ (v i)))) γ
  rw [← F.halfDegree_insertion_pow hF u m h v, add_assoc, add_sub_cancel_left, add_mul, map_add,
    smul_mul_assoc, map_smul, smul_eq_mul] at h5
  rw [← Finset.mul_sum]
  linear_combination -(-1) ^ m / m.factorial * h5

end IsFamilyValue

/-- **Homogeneity is the law of the family.**  A theory is homogeneous for `μ`, `δ` and `r` exactly
if the family `_uΩ(v) = ∑_m (-1)^m / m! π_*Ω(v, u, …, u)`, wherever it converges to a theory `F'`, is
homogeneous for the same `μ` and `δ` and for the vector `-ξ(u) = r - u + μ u`, where `ξ` is the Euler
field. -/
theorem isHomogeneous_iff_family (μ : Module.End ℂ V) (δ : ℂ) (r : V) :
    F.IsHomogeneous μ δ r ↔ ∀ (u : V) (F' : UnitalCohFT M V),
      (∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V) (γ : ComplexCohomology (M.space g n)),
        HasSum (fun m : ℕ => (-1) ^ m / m.factorial * M.integral g (n + m)
          (F.omega g (n + m) (Fin.append v fun _ => u) *
            ComplexCohomology.pullback (M.forgetMany h m) γ))
          (M.integral g n (F'.omega g n v * γ))) →
      F'.IsHomogeneous μ δ (r - u + μ u) := by
  refine ⟨fun hF u F' hF' => IsFamilyValue.isHomogeneous hF' hF, fun hF => ?_⟩
  have h0 := hF 0 F fun g n h v γ => ?_
  · rwa [sub_zero, map_zero, add_zero] at h0
  · convert hasSum_single 0 fun m hm => ?_ using 1
    · have e : (Fin.append v fun _ : Fin 0 => (0 : V)) = v := funext fun i => Fin.append_left v _ i
      simp [forgetMany, singularCohomologyRingMap_id, e]
    · rw [(F.omega g (n + m)).map_coord_zero (Fin.natAdd n ⟨0, Nat.pos_of_ne_zero hm⟩)
        (Fin.append_right _ _ _), zero_mul, map_zero, mul_zero]

end UnitalCohFT

end
