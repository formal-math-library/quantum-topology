import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Squash

/-!
# Spreading the letters of words over the unit quaternions

For lists of letters in tuples of unit quaternions, the products of the letters are moved smoothly
to products in which the occurrence with angle `θ` differs from `1` only near the point
`-(cos θ + sin θ i)`, and is the identity translated there near that point.

## Main definitions

* `Canon.CassonHeegaard.squashedLetter`
* `Canon.CassonHeegaard.letterFamily`

## Main results

* `Canon.CassonHeegaard.letterFamily_zero`, `Canon.CassonHeegaard.contDiffAt_letterFamily`
* `Canon.CassonHeegaard.letterFamily_one_of_inactive`
-/

noncomputable section

open Quaternion
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

variable {ι : Type*} {δ : ℝ}

/-- The unit quaternion `cos θ + sin θ i`. -/
def rotation (θ : ℝ) : ℍ[ℝ] :=
  (Real.cos θ : ℍ[ℝ]) + Real.sin θ • imQuaternion (Pi.single 0 1)

theorem norm_rotation (θ : ℝ) : ‖rotation θ‖ = 1 :=
  norm_cos_add_sin (re_imQuaternion _) (by ext <;> simp) θ

theorem rotation_ne_zero (θ : ℝ) : rotation θ ≠ 0 := fun h => by
  simpa [h] using norm_rotation θ

theorem rotation_zero : rotation 0 = 1 := by simp [rotation]

theorem rotation_injOn : Set.InjOn rotation (Set.Icc 0 Real.pi) := fun a ha b hb h => by
  refine Real.injOn_cos ha hb ?_
  simpa [rotation] using congrArg QuaternionAlgebra.re h

theorem contDiff_rotation : ContDiff ℝ ∞ rotation := by
  have h : rotation = fun θ => Real.cos θ • (1 : ℍ[ℝ]) +
      Real.sin θ • imQuaternion (Pi.single 0 1) := funext fun θ => by ext <;> simp [rotation]
  rw [h]
  fun_prop

theorem rotation_neg_mul_cancel (θ : ℝ) : rotation θ * rotation (-θ) = 1 := by
  ext <;> simp [rotation] <;> nlinarith [Real.sin_sq_add_cos_sq θ]

theorem contDiff_star_quaternion : ContDiff ℝ ∞ (star : ℍ[ℝ] → ℍ[ℝ]) :=
  (LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun c q => by ext <;> simp }).contDiff

/-- A letter or its inverse, for unit quaternions. -/
def letterPow (b : Bool) (q : ℍ[ℝ]) : ℍ[ℝ] := bif b then q else star q

theorem letterPow_one (b : Bool) : letterPow b 1 = 1 := by cases b <;> simp [letterPow]

theorem norm_letterPow (b : Bool) {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : ‖letterPow b q‖ = 1 := by
  cases b <;> simp [letterPow, hq]

/-- The value at time `t` of a letter whose occurrence has angle `θ`. -/
def squashedLetter (δ θ t : ℝ) (z : ℍ[ℝ]) : ℍ[ℝ] :=
  squash δ t (rotation (-(t * θ)) * z)

theorem norm_squashedLetter (hδ : 0 < δ) (θ t : ℝ) {z : ℍ[ℝ]} (hz : z ≠ 0) :
    ‖squashedLetter δ θ t z‖ = 1 :=
  norm_squash hδ t (mul_ne_zero (rotation_ne_zero _) hz)

theorem squashedLetter_smul (θ t : ℝ) {r : ℝ} (hr : 0 < r) (z : ℍ[ℝ]) :
    squashedLetter δ θ t (r • z) = squashedLetter δ θ t z := by
  simp only [squashedLetter, squash, mul_smul_comm, unitize_smul hr]

theorem contDiffAt_squashedLetter (hδ : 0 < δ) (θ : ℝ) {p : ℝ × ℍ[ℝ]} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => squashedLetter δ θ q.1 q.2) p := by
  have hq : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => (q.1, rotation (-(q.1 * θ)) * q.2)) p :=
    contDiffAt_fst.prodMk ((contDiff_rotation.contDiffAt.comp p
      (contDiffAt_fst.mul contDiffAt_const).neg).mul contDiffAt_snd)
  exact (contDiffAt_squash hδ (p := (p.1, rotation (-(p.1 * θ)) * p.2))
    (mul_ne_zero (rotation_ne_zero _) hp)).comp
      (f := fun q : ℝ × ℍ[ℝ] => (q.1, rotation (-(q.1 * θ)) * q.2)) p hq

/-- The products of the letters of each list at time `t`. -/
def letterFamily (δ : ℝ) (L : ι → List (ι × Bool)) (θ : ∀ i, Fin (L i).length → ℝ) (t : ℝ)
    (x : ι → ℍ[ℝ]) (i : ι) : ℍ[ℝ] :=
  (List.ofFn fun k : Fin (L i).length =>
    letterPow (L i)[k].2 (squashedLetter δ (θ i k) t (x (L i)[k].1))).prod

theorem norm_prod_ofFn : ∀ {n : ℕ} (f : Fin n → ℍ[ℝ]), (∀ k, ‖f k‖ = 1) →
    ‖(List.ofFn f).prod‖ = 1
  | 0, f, _ => by simp
  | n + 1, f, h => by
    rw [List.ofFn_succ, List.prod_cons, norm_mul, h 0, one_mul,
      norm_prod_ofFn _ fun k => h k.succ]

theorem contDiffAt_prod_ofFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} :
    ∀ {n : ℕ} (f : Fin n → E → ℍ[ℝ]), (∀ k, ContDiffAt ℝ ∞ (f k) p) →
      ContDiffAt ℝ ∞ (fun q => (List.ofFn fun k => f k q).prod) p
  | 0, f, _ => by simpa using contDiffAt_const
  | n + 1, f, h => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul (contDiffAt_prod_ofFn (fun k => f k.succ) fun k => h k.succ)

theorem prod_ofFn_eq_of_forall_ne {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin n → M) (a : Fin n), (∀ k, k ≠ a → f k = 1) → (List.ofFn f).prod = f a
  | 0, _, a, _ => a.elim0
  | n + 1, f, a, h => by
    rw [List.ofFn_succ, List.prod_cons]
    cases a using Fin.cases with
    | zero =>
      rw [List.prod_eq_one fun x hx => ?_, mul_one]
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      exact h _ (Fin.succ_ne_zero k)
    | succ b =>
      rw [h 0 (Fin.succ_ne_zero b).symm, one_mul,
        prod_ofFn_eq_of_forall_ne (fun k => f k.succ) b fun k hk =>
          h _ fun e => hk (Fin.succ_injective _ e)]

variable {L : ι → List (ι × Bool)} {θ : ∀ i, Fin (L i).length → ℝ}

theorem norm_letterFamily (hδ : 0 < δ) (t : ℝ) {x : ι → ℍ[ℝ]} (hx : ∀ j, x j ≠ 0) (i : ι) :
    ‖letterFamily δ L θ t x i‖ = 1 :=
  norm_prod_ofFn _ fun _ => norm_letterPow _ (norm_squashedLetter hδ _ _ (hx _))

theorem letterFamily_zero {x : ι → ℍ[ℝ]} (hx : ∀ j, x j ≠ 0) (i : ι) :
    letterFamily δ L θ 0 x i = ((L i).map fun p => letterPow p.2 (unitize (x p.1))).prod := by
  rw [letterFamily, ← List.ofFn_getElem_eq_map]
  refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
  simp [squashedLetter, rotation_zero, squash_zero, hx]

theorem letterFamily_update_smul [DecidableEq ι] (t : ℝ) (x : ι → ℍ[ℝ]) (j : ι) {r : ℝ}
    (hr : 0 < r) : letterFamily δ L θ t (Function.update x j (r • x j)) =
      letterFamily δ L θ t x := funext fun i => by
  refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
  rcases eq_or_ne (L i)[k].1 j with h | h
  · rw [h, Function.update_self, squashedLetter_smul _ _ hr]
  · rw [Function.update_of_ne h]

theorem contDiffAt_letterFamily [Fintype ι] (hδ : 0 < δ) {p : ℝ × (ι → ℍ[ℝ])}
    (hp : ∀ j, p.2 j ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℍ[ℝ]) => letterFamily δ L θ q.1 q.2) p := by
  refine contDiffAt_pi.2 fun i => contDiffAt_prod_ofFn
    (fun (k : Fin (L i).length) (q : ℝ × (ι → ℍ[ℝ])) =>
      letterPow (L i)[k].2 (squashedLetter δ (θ i k) q.1 (q.2 (L i)[k].1))) fun k => ?_
  have h : ContDiffAt ℝ ∞
      (fun q : ℝ × (ι → ℍ[ℝ]) => squashedLetter δ (θ i k) q.1 (q.2 (L i)[k].1)) p :=
    (contDiffAt_squashedLetter hδ (θ i k) (p := (p.1, p.2 (L i)[k].1)) (hp _)).comp
      (f := fun q : ℝ × (ι → ℍ[ℝ]) => (q.1, q.2 (L i)[k].1)) p
      (contDiffAt_fst.prodMk
        ((contDiff_apply ℝ ℍ[ℝ] (L i)[k].1).contDiffAt.comp p contDiffAt_snd))
  cases (L i)[k].2
  · exact contDiff_star_quaternion.contDiffAt.comp p h
  · exact h

/-- The point of the unit quaternions near which a letter of angle `θ` is felt at time `1`. -/
def IsFeltAt (δ θ : ℝ) (z : ℍ[ℝ]) : Prop :=
  (unitize (rotation (-θ) * z)).re < -1 + δ

theorem squashedLetter_one_of_not_isFeltAt (hδ : 0 < δ) {θ : ℝ} {z : ℍ[ℝ]}
    (h : ¬IsFeltAt δ θ z) : squashedLetter δ θ 1 z = 1 := by
  rw [squashedLetter, one_mul, squash_one_of_le hδ (not_lt.1 h)]

/-- At time `1`, if a single occurrence of a list is felt, its value is that of this letter. -/
theorem letterFamily_one_of_inactive (hδ : 0 < δ) (x : ι → ℍ[ℝ]) (i : ι) (a : Fin (L i).length)
    (h : ∀ k, k ≠ a → ¬IsFeltAt δ (θ i k) (x (L i)[k].1)) :
    letterFamily δ L θ 1 x i = letterPow (L i)[a].2 (squashedLetter δ (θ i a) 1 (x (L i)[a].1)) :=
  prod_ofFn_eq_of_forall_ne _ a fun k hk => by
    rw [squashedLetter_one_of_not_isFeltAt hδ (h k hk), letterPow_one]

/-- Two felt occurrences at one point have nearby angles. -/
theorem IsFeltAt.norm_rotation_sub_lt {θ θ' : ℝ} {z : ℍ[ℝ]} (hz : ‖z‖ = 1)
    (h : IsFeltAt δ θ z) (h' : IsFeltAt δ θ' z) :
    ‖rotation θ - rotation θ'‖ ^ 2 < 8 * δ := by
  have key : ∀ φ, IsFeltAt δ φ z → ‖z + rotation φ‖ ^ 2 < 2 * δ := by
    intro φ hφ
    have hu : ‖rotation (-φ) * z‖ = 1 := by simp [hz, norm_rotation]
    rw [IsFeltAt, unitize_of_norm_eq_one hu] at hφ
    set u := rotation (-φ) * z with hudef
    have e : z + rotation φ = rotation φ * (u + 1) := by
      rw [mul_add, mul_one, hudef, ← mul_assoc, rotation_neg_mul_cancel, one_mul]
    rw [e, norm_mul, norm_rotation, one_mul, norm_add_sq_real, hu, norm_one,
      Quaternion.inner_def, star_one, mul_one]
    linarith
  have h1 := key θ h
  have h2 := key θ' h'
  have h3 : ‖rotation θ - rotation θ'‖ ≤ ‖z + rotation θ‖ + ‖z + rotation θ'‖ := by
    simpa using norm_sub_le (z + rotation θ) (z + rotation θ')
  nlinarith [norm_nonneg (rotation θ - rotation θ'), norm_nonneg (z + rotation θ),
    norm_nonneg (z + rotation θ'), sq_nonneg (‖z + rotation θ‖ - ‖z + rotation θ'‖)]

end Canon.CassonHeegaard

end
