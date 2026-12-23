/-
The anti-automorphisms σ, ρ and τ of the idempotented quantum group.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Star.Free
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.IdempotentedBarIntegral

/-!
# The anti-automorphisms `σ`, `ρ` and `τ` of the idempotented quantum group `U̇`

The quantum group has the linear anti-involutions `σ`, which fixes the generators `E_i`, `F_i`,
and `ρ`, with `ρ (E_i) = q_i K̃_i F_i` and `ρ (F_i) = q_i K̃_{-i} E_i`, and the antilinear
anti-automorphism `τ = ψ ρ`, where `ψ` is the bar involution.  They extend to the idempotented
quantum group `U̇` by `σ (1_λ) = 1_{-λ}`, `ρ (1_λ) = 1_λ`, `τ (1_λ) = 1_λ`, and preserve its
integral form `AU̇`.  On the generators of `U̇`,
`ρ (E_i 1_λ) = q_i ^ (1 + ⟨h_i, λ⟩) 1_λ F_i` and `ρ (F_i 1_λ) = q_i ^ (1 - ⟨h_i, λ⟩) 1_λ E_i`.

An anti-homomorphism cannot be defined on the quotient `U̇ 1_λ` of the free algebra by a left
ideal through a map of the free algebra alone, since the weight `1_μ` at which a word ends
depends on the word.  Instead the free algebra is made to act on the sum of all the spaces
`U̇ 1_μ` by right multiplications: the letter `s = (e, i)` sends the class of `a` in `U̇ 1_μ` to a
scalar multiple of the class of `a * (ε e, i)` in `U̇ 1_(μ - ε e α i)`, where `ε = 1` for `σ` and
`ε = -1` for `ρ` (`QuantumGroup.UdotOver.antiRep`).  This action reverses products, it kills the
relations of `U̇ 1_λ` on the class of `1` in `U̇ 1_(-λ)`, respectively `U̇ 1_λ`
(`kills_sigma`, `kills_rho`), and the image of the class of `1` under the action of an element
of `1_μ U̇ 1_λ` is its image under the anti-homomorphism (`antiHom`).  For `ρ` the scalars
`q_i ^ (e ⟨h_i, μ⟩ - 1)` commute with the right multiplications up to powers of `q`, and the
quantum Serre relations follow from those of the untwisted action (`qSerre_mul_mul`).

## Main definitions

* `QuantumGroup.UdotOver.sigma`, `QuantumGroup.UdotOver.rho`: the maps `σ` and `ρ` on the weight
  spaces of `U̇`, over any field.
* `QuantumGroup.Udot.tau`: the antilinear anti-automorphism `τ = ψ ρ` of `U̇` over `ℚ(q)`.

## Main results

* `QuantumGroup.UdotOver.sigma_divWord`: `σ (E_w 1_lam) = E_(w.reverse) 1_(-mu)`.
* `QuantumGroup.UdotOver.rho_one`, `rho_comp`, `rho_divWord_single`, `rho_rho`: `ρ (1_λ) = 1_λ`,
  `ρ (x y) = ρ (y) ρ (x)`, the values of `ρ` on the divided powers, and `ρ (ρ (x)) = x`.
* `QuantumGroup.AUdotOver.sigma_mem`, `QuantumGroup.AUdotOver.rho_mem`,
  `QuantumGroup.AUdot.tau_val_mem`: the three maps preserve the integral form.
* `QuantumGroup.AUdot.tau_val_one`, `tau_val_comp`, `tau_val_smul`, `tau_val_E`, `tau_val_F`:
  `τ (1_λ) = 1_λ`, `τ (x y) = τ (y) τ (x)`, `τ (c x) = c̄ τ (x)`,
  `τ (1_(λ + α i) E_i 1_λ) = q_i ^ (-1 - ⟨h_i, λ⟩) 1_λ F_i 1_(λ + α i)` and
  `τ (1_λ F_i 1_(λ + α i)) = q_i ^ (1 + ⟨h_i, λ⟩) 1_(λ + α i) E_i 1_λ`.
* `QuantumGroup.AUdot.tau_val_injective`, `tau_val_surjective`: `τ` is a bijection from
  `1_mu (AU̇) 1_lam` onto `1_lam (AU̇) 1_mu`.
-/

namespace QuantumGroup

section Gauge

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

theorem pow_mul_of_mul_eq_smul_mul {R D : A} {u : k} (hRD : R * D = u • (D * R)) (m : ℕ) :
    R ^ m * D = u ^ m • (D * R ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, hRD, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ']

theorem mul_pow_of_mul_eq_smul_mul {R D : A} {u : k} (hRD : R * D = u • (D * R)) (m : ℕ) :
    R * D ^ m = u ^ m • (D ^ m * R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hRD, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ]

theorem mul_pow_of_mul_eq_sq_smul {R D : A} {t : k} (hRD : R * D = (t * t) • (D * R)) (m : ℕ) :
    (D * R) ^ m = t ^ (m * (m - 1)) • (D ^ m * R ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : t ^ (m * (m - 1)) * (t * t) ^ m = t ^ ((m + 1) * (m + 1 - 1)) := by
      rw [← pow_two, ← pow_mul, ← pow_add]
      congr 1
      cases m with
      | zero => rfl
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc, ← mul_assoc (R ^ m) D R,
      pow_mul_of_mul_eq_smul_mul hRD m, smul_mul_assoc, mul_smul_comm, smul_smul, e, mul_assoc D,
      ← pow_succ, ← mul_assoc, ← pow_succ]

/-- Gauge invariance of the quantum Serre elements: if `R` and `S` commute with `D` and `D'` up
to the scalars `t * t` and `w`, the quantum Serre element of `D * R` and `D' * S` is a multiple
of `D ^ n * D'` times that of `R` and `S`. -/
theorem qSerre_mul_mul (v : kˣ) (n : ℕ) {D D' R S : A} {t w : k}
    (hRD : R * D = (t * t) • (D * R)) (hRD' : R * D' = w • (D' * R))
    (hSD : S * D = w • (D * S)) (hDD' : D * D' = D' * D) :
    qSerre k v n (D * R) (D' * S) =
      (t ^ (n * (n - 1)) * w ^ n) • (D ^ n * D' * qSerre k v n R S) := by
  unfold qSerre
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  obtain ⟨a, rfl⟩ : ∃ a, n = a + l := ⟨n - l, (Nat.sub_add_cancel hl').symm⟩
  rw [Nat.add_sub_cancel]
  have f1 : R ^ a * D' = w ^ a • (D' * R ^ a) := pow_mul_of_mul_eq_smul_mul hRD' a
  have f2 : S * D ^ l = w ^ l • (D ^ l * S) := mul_pow_of_mul_eq_smul_mul hSD l
  have f3 : R ^ a * D ^ l = (t * t) ^ (a * l) • (D ^ l * R ^ a) := by
    have := mul_pow_of_mul_eq_smul_mul (pow_mul_of_mul_eq_smul_mul hRD a) l
    rwa [← pow_mul] at this
  have f4 : D' * D ^ l = D ^ l * D' := ((Commute.pow_left (show Commute D D' from hDD') l).eq).symm
  have key : D ^ a * R ^ a * (D' * S) * (D ^ l * R ^ l) =
      (w ^ l * w ^ a * (t * t) ^ (a * l)) • (D ^ a * D ^ l * D' * (R ^ a * S * R ^ l)) := by
    calc D ^ a * R ^ a * (D' * S) * (D ^ l * R ^ l)
        = D ^ a * (R ^ a * D') * (S * D ^ l) * R ^ l := by simp only [mul_assoc]
      _ = D ^ a * (w ^ a • (D' * R ^ a)) * (w ^ l • (D ^ l * S)) * R ^ l := by rw [f1, f2]
      _ = (w ^ l * w ^ a) • (D ^ a * D' * (R ^ a * D ^ l) * S * R ^ l) := by
        simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (w ^ l * w ^ a) • (D ^ a * D' * ((t * t) ^ (a * l) • (D ^ l * R ^ a)) * S * R ^ l) := by
        rw [f3]
      _ = (w ^ l * w ^ a * (t * t) ^ (a * l)) • (D ^ a * (D' * D ^ l) * R ^ a * S * R ^ l) := by
        simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (w ^ l * w ^ a * (t * t) ^ (a * l)) • (D ^ a * (D ^ l * D') * R ^ a * S * R ^ l) := by
        rw [f4]
      _ = (w ^ l * w ^ a * (t * t) ^ (a * l)) • (D ^ a * D ^ l * D' * (R ^ a * S * R ^ l)) := by
        simp only [mul_assoc]
  have e : t ^ (a * (a - 1)) * t ^ (l * (l - 1)) * (w ^ l * w ^ a * (t * t) ^ (a * l)) =
      t ^ ((a + l) * (a + l - 1)) * w ^ (a + l) := by
    have e' : a * (a - 1) + l * (l - 1) + 2 * (a * l) = (a + l) * (a + l - 1) := by
      cases a with
      | zero => simp
      | succ a =>
        cases l with
        | zero => simp
        | succ l =>
          simp only [Nat.add_sub_cancel]
          rw [show a + 1 + (l + 1) - 1 = a + l + 1 by omega]
          ring
    rw [← pow_two, ← pow_mul, ← e', pow_add w, pow_add, pow_add]
    ring
  have main : (D * R) ^ a * (D' * S) * (D * R) ^ l =
      (t ^ ((a + l) * (a + l - 1)) * w ^ (a + l)) •
        (D ^ (a + l) * D' * (R ^ a * S * R ^ l)) := by
    rw [mul_pow_of_mul_eq_sq_smul hRD a, mul_pow_of_mul_eq_sq_smul hRD l, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_smul, key, smul_smul, e, pow_add D]
  rw [main, mul_smul_comm, smul_smul, smul_smul, mul_comm]

end Gauge

namespace UdotOver

open scoped DirectSum

open Udot (wtDiv)

open Classical

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

instance instSMulCommClassFrom (lam : X) :
    SMulCommClass (FreeAlgebra k (ℤˣ × I)) k (From C α h k q lam) :=
  inferInstanceAs (SMulCommClass (FreeAlgebra k (ℤˣ × I)) k
    (FreeAlgebra k (ℤˣ × I) ⧸ relIdeal C α h k q lam))

/-- The inclusion of the summand `U̇ 1_μ` in the sum of all the spaces `U̇ 1_μ`. -/
noncomputable abbrev inc (μ : X) :
    From C α h k q μ →ₗ[FreeAlgebra k (ℤˣ × I)] ⨁ μ : X, From C α h k q μ :=
  DirectSum.lof (FreeAlgebra k (ℤˣ × I)) X (fun μ => From C α h k q μ) μ

/-- Right multiplication by the letter `t` on the sum of the spaces `U̇ 1_μ`: it sends the class
of `a` in `U̇ 1_μ` to the class of `a * t` in `U̇ 1_(μ - wt t)`. -/
noncomputable def rmul (t : ℤˣ × I) :
    Module.End (FreeAlgebra k (ℤˣ × I)) (⨁ μ : X, From C α h k q μ) :=
  DirectSum.toModule (FreeAlgebra k (ℤˣ × I)) X _ fun μ =>
    (inc C α h k q (μ - ((t.1 : ℤˣ) : ℤ) • α t.2)).comp
      (mulFrom C α h k q (μ - ((t.1 : ℤˣ) : ℤ) • α t.2) μ
        (mkFrom C α h k q _ (FreeAlgebra.ι k t))
        (mkFrom_mem_of_mem_wtSpan C α h k q _ μ (ι_mem_wtSpan α k t) (sub_add_cancel _ _)))

/-- The operator on the sum of the spaces `U̇ 1_μ` that multiplies the summand `U̇ 1_μ` by the
scalar `c μ`. -/
noncomputable def diag (c : X → k) :
    Module.End (FreeAlgebra k (ℤˣ × I)) (⨁ μ : X, From C α h k q μ) :=
  DirectSum.toModule (FreeAlgebra k (ℤˣ × I)) X _ fun μ => c μ • inc C α h k q μ

theorem rmul_inc (t : ℤˣ × I) (μ : X) (z : From C α h k q μ) :
    rmul C α h k q t (inc C α h k q μ z) =
      inc C α h k q (μ - ((t.1 : ℤˣ) : ℤ) • α t.2)
        (mulFrom C α h k q (μ - ((t.1 : ℤˣ) : ℤ) • α t.2) μ
          (mkFrom C α h k q _ (FreeAlgebra.ι k t))
          (mkFrom_mem_of_mem_wtSpan C α h k q _ μ (ι_mem_wtSpan α k t) (sub_add_cancel _ _)) z) :=
  DirectSum.toModule_lof _ _ _

theorem diag_inc (c : X → k) (μ : X) (z : From C α h k q μ) :
    diag C α h k q c (inc C α h k q μ z) = c μ • inc C α h k q μ z :=
  DirectSum.toModule_lof _ _ _

theorem rmul_inc_mem (t : ℤˣ × I) (μ0 μ1 ξ : X) (hμ : μ1 + ((t.1 : ℤˣ) : ℤ) • α t.2 = μ0)
    {z : From C α h k q μ0} (hz : z ∈ homSubmodule C α h k q μ0 ξ) :
    ∃ z' ∈ homSubmodule C α h k q μ1 ξ,
      rmul C α h k q t (inc C α h k q μ0 z) = inc C α h k q μ1 z' := by
  obtain rfl : μ1 = μ0 - ((t.1 : ℤˣ) : ℤ) • α t.2 := eq_sub_of_add_eq hμ
  exact ⟨_, mulFrom_mem C α h k q _ μ0 ξ hz _, rmul_inc C α h k q t μ0 z⟩

theorem rmul_inc_mkFrom (t : ℤˣ × I) (μ0 μ1 : X) (hμ : μ1 + ((t.1 : ℤˣ) : ℤ) • α t.2 = μ0)
    (a : FreeAlgebra k (ℤˣ × I)) :
    rmul C α h k q t (inc C α h k q μ0 (mkFrom C α h k q μ0 a)) =
      inc C α h k q μ1 (mkFrom C α h k q μ1 (a * FreeAlgebra.ι k t)) := by
  obtain rfl : μ1 = μ0 - ((t.1 : ℤˣ) : ℤ) • α t.2 := eq_sub_of_add_eq hμ
  rw [rmul_inc, mulFrom_mkFrom, smul_mkFrom]

/-- Two endomorphisms of the sum of the spaces `U̇ 1_μ` that agree on the classes of the
elements of the free algebra in every summand are equal. -/
theorem end_ext {f g : Module.End (FreeAlgebra k (ℤˣ × I)) (⨁ μ : X, From C α h k q μ)}
    (hfg : ∀ (μ : X) (a : FreeAlgebra k (ℤˣ × I)),
      f (inc C α h k q μ (mkFrom C α h k q μ a)) = g (inc C α h k q μ (mkFrom C α h k q μ a))) :
    f = g := by
  refine DirectSum.linearMap_ext _ fun μ => LinearMap.ext fun z => ?_
  obtain ⟨a, rfl⟩ := mkFrom_surjective C α h k q μ z
  exact hfg μ a

/-- The anti-representation of the free algebra on the sum of the spaces `U̇ 1_μ` in which the
letter `s = (e, i)` acts as the right multiplication by the letter `(ε e, i)` followed by the
multiplication of the summand `U̇ 1_μ` by `c s μ`. -/
noncomputable def antiRep (ε : ℤˣ) (c : ℤˣ × I → X → k) :
    FreeAlgebra k (ℤˣ × I) →ₐ[k]
      Module.End (FreeAlgebra k (ℤˣ × I)) (⨁ μ : X, From C α h k q μ) :=
  FreeAlgebra.lift k fun s => diag C α h k q (c s) * rmul C α h k q (ε * s.1, s.2)

theorem antiRep_ι (ε : ℤˣ) (c : ℤˣ × I → X → k) (s : ℤˣ × I) :
    antiRep C α h k q ε c (FreeAlgebra.ι k s) =
      diag C α h k q (c s) * rmul C α h k q (ε * s.1, s.2) :=
  FreeAlgebra.lift_ι_apply _ _

theorem antiRep_word_inc_mem (ε : ℤˣ) (c : ℤˣ × I → X → k) (v : List (ℤˣ × I)) :
    ∀ (μ0 μ1 ξ : X), μ1 + ((ε : ℤˣ) : ℤ) • wt α v = μ0 → ∀ {z : From C α h k q μ0},
      z ∈ homSubmodule C α h k q μ0 ξ → ∃ z' ∈ homSubmodule C α h k q μ1 ξ,
        antiRep C α h k q ε c (word k v) (inc C α h k q μ0 z) = inc C α h k q μ1 z' := by
  induction v with
  | nil =>
    intro μ0 μ1 ξ hμ z hz
    obtain rfl : μ1 = μ0 := by simpa [wt] using hμ
    exact ⟨z, hz, by simp [word]⟩
  | cons s v ih =>
    intro μ0 μ1 ξ hμ z hz
    obtain ⟨z1, hz1, e1⟩ := ih μ0 (μ1 + ((ε * s.1 : ℤˣ) : ℤ) • α s.2) ξ (by
      rw [← hμ]
      simp only [wt, List.map_cons, List.sum_cons, Units.val_mul, smul_add, mul_smul]
      abel) hz
    obtain ⟨z2, hz2, e2⟩ := rmul_inc_mem C α h k q (ε * s.1, s.2) _ μ1 ξ rfl hz1
    refine ⟨c s μ1 • z2, Submodule.smul_mem _ _ hz2, ?_⟩
    have hw : word k (s :: v) = FreeAlgebra.ι k s * word k v := by simp [word]
    rw [hw, map_mul, Module.End.mul_apply, e1, antiRep_ι, Module.End.mul_apply, e2, diag_inc,
      ← algebraMap_smul (FreeAlgebra k (ℤˣ × I)) (c s μ1) z2, map_smul, algebraMap_smul]

theorem antiRep_inc_mem (ε : ℤˣ) (c : ℤˣ × I → X → k) {ν : X} {b : FreeAlgebra k (ℤˣ × I)}
    (hb : b ∈ wtSpan α k ν) (μ0 μ1 ξ : X) (hμ : μ1 + ((ε : ℤˣ) : ℤ) • ν = μ0)
    {z : From C α h k q μ0} (hz : z ∈ homSubmodule C α h k q μ0 ξ) :
    ∃ z' ∈ homSubmodule C α h k q μ1 ξ,
      antiRep C α h k q ε c b (inc C α h k q μ0 z) = inc C α h k q μ1 z' := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl, rfl⟩ := hx
    exact antiRep_word_inc_mem C α h k q ε c v μ0 μ1 ξ hμ hz
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z1, hz1, e1⟩ := hx
    obtain ⟨z2, hz2, e2⟩ := hy
    exact ⟨z1 + z2, Submodule.add_mem _ hz1 hz2, by
      rw [map_add, LinearMap.add_apply, e1, e2, map_add]⟩
  | smul a x _ hx =>
    obtain ⟨z1, hz1, e1⟩ := hx
    exact ⟨a • z1, Submodule.smul_mem _ _ hz1, by
      rw [map_smul, LinearMap.smul_apply, e1,
        ← algebraMap_smul (FreeAlgebra k (ℤˣ × I)) a z1, map_smul, algebraMap_smul]⟩

/-- The anti-representation `antiRep` kills the relations of `U̇ 1_lam` on the class of `1` in
`U̇ 1_lam0`. -/
def Kills (ε : ℤˣ) (c : ℤˣ × I → X → k) (lam lam0 : X) : Prop :=
  ∀ r ∈ relIdeal C α h k q lam,
    antiRep C α h k q ε c r (inc C α h k q lam0 (mkFrom C α h k q lam0 1)) = 0

/-- The map from `U̇ 1_lam` to the sum of the spaces `U̇ 1_μ` that sends the class of `b` to the
image of the class of `1` in `U̇ 1_lam0` under `antiRep b`. -/
noncomputable def antiFrom (ε : ℤˣ) (c : ℤˣ × I → X → k) (lam lam0 : X)
    (hk : Kills C α h k q ε c lam lam0) :
    From C α h k q lam →+ ⨁ μ : X, From C α h k q μ :=
  QuotientAddGroup.lift (relIdeal C α h k q lam).toAddSubgroup
    { toFun := fun b =>
        antiRep C α h k q ε c b (inc C α h k q lam0 (mkFrom C α h k q lam0 1))
      map_zero' := by simp
      map_add' := fun a b => by simp }
    hk

theorem antiFrom_mkFrom (ε : ℤˣ) (c : ℤˣ × I → X → k) (lam lam0 : X)
    (hk : Kills C α h k q ε c lam lam0) (b : FreeAlgebra k (ℤˣ × I)) :
    antiFrom C α h k q ε c lam lam0 hk (mkFrom C α h k q lam b) =
      antiRep C α h k q ε c b (inc C α h k q lam0 (mkFrom C α h k q lam0 1)) :=
  rfl

theorem antiFrom_smul (ε : ℤˣ) (c : ℤˣ × I → X → k) (lam lam0 : X)
    (hk : Kills C α h k q ε c lam lam0) (a : k) (x : From C α h k q lam) :
    antiFrom C α h k q ε c lam lam0 hk (a • x) = a • antiFrom C α h k q ε c lam lam0 hk x := by
  obtain ⟨b, rfl⟩ := mkFrom_surjective C α h k q lam x
  rw [← mkFrom_smul, antiFrom_mkFrom, antiFrom_mkFrom, map_smul, LinearMap.smul_apply]

theorem antiFrom_mem (ε : ℤˣ) (c : ℤˣ × I → X → k) (lam lam0 : X)
    (hk : Kills C α h k q ε c lam lam0) (mu mu0 : X)
    (hw : mu0 + ((ε : ℤˣ) : ℤ) • (mu - lam) = lam0) {x : From C α h k q lam}
    (hx : x ∈ homSubmodule C α h k q lam mu) :
    ∃ z' ∈ homSubmodule C α h k q mu0 lam0,
      antiFrom C α h k q ε c lam lam0 hk x = inc C α h k q mu0 z' := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [antiFrom_mkFrom]
    refine antiRep_word_inc_mem C α h k q ε c v lam0 mu0 lam0 ?_ (one_mem C α h k q lam0)
    rw [← hw, ← hv, add_sub_cancel_left]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z1, hz1, e1⟩ := hx
    obtain ⟨z2, hz2, e2⟩ := hy
    exact ⟨z1 + z2, Submodule.add_mem _ hz1 hz2, by rw [map_add, e1, e2, map_add]⟩
  | smul a x _ hx =>
    obtain ⟨z1, hz1, e1⟩ := hx
    exact ⟨a • z1, Submodule.smul_mem _ _ hz1, by
      rw [antiFrom_smul, e1, ← algebraMap_smul (FreeAlgebra k (ℤˣ × I)) a z1, map_smul,
        algebraMap_smul]⟩

theorem component_inc (μ : X) (z : From C α h k q μ) :
    DirectSum.component k X (fun μ => From C α h k q μ) μ (inc C α h k q μ z) = z :=
  DirectSum.component.lof_self k μ z

/-- The anti-homomorphism of `U̇` defined by the anti-representation `antiRep`, on the weight
space `1_mu U̇ 1_lam`, with values in `1_lam0 U̇ 1_mu0`. -/
noncomputable def antiHom (ε : ℤˣ) (c : ℤˣ × I → X → k) (lam mu lam0 mu0 : X)
    (hw : mu0 + ((ε : ℤˣ) : ℤ) • (mu - lam) = lam0) (hk : Kills C α h k q ε c lam lam0) :
    Hom C α h k q lam mu →ₗ[k] Hom C α h k q mu0 lam0 where
  toFun x := ⟨DirectSum.component k X (fun μ => From C α h k q μ) mu0
      (antiFrom C α h k q ε c lam lam0 hk x.1), by
    obtain ⟨z', hz', e⟩ := antiFrom_mem C α h k q ε c lam lam0 hk mu mu0 hw x.2
    rw [e, component_inc]
    exact hz'⟩
  map_add' x y := Subtype.ext (by
    change DirectSum.component k X _ mu0 (antiFrom C α h k q ε c lam lam0 hk (x.1 + y.1)) = _
    rw [map_add, map_add]; rfl)
  map_smul' a x := Subtype.ext (by
    change DirectSum.component k X _ mu0 (antiFrom C α h k q ε c lam lam0 hk (a • x.1)) = _
    rw [antiFrom_smul, map_smul]; rfl)

theorem inc_antiHom (ε : ℤˣ) (c : ℤˣ × I → X → k) (lam mu lam0 mu0 : X)
    (hw : mu0 + ((ε : ℤˣ) : ℤ) • (mu - lam) = lam0) (hk : Kills C α h k q ε c lam lam0)
    (x : Hom C α h k q lam mu) :
    inc C α h k q mu0 (antiHom C α h k q ε c lam mu lam0 mu0 hw hk x).1 =
      antiFrom C α h k q ε c lam lam0 hk x.1 := by
  obtain ⟨z', hz', e⟩ := antiFrom_mem C α h k q ε c lam lam0 hk mu mu0 hw x.2
  change inc C α h k q mu0 (DirectSum.component k X (fun μ => From C α h k q μ) mu0
    (antiFrom C α h k q ε c lam lam0 hk x.1)) = _
  rw [e, component_inc]

theorem antiHom_one (ε : ℤˣ) (c : ℤˣ × I → X → k) (lam lam0 : X)
    (hw : lam0 + ((ε : ℤˣ) : ℤ) • (lam - lam) = lam0) (hk : Kills C α h k q ε c lam lam0) :
    antiHom C α h k q ε c lam lam lam0 lam0 hw hk (one C α h k q lam) = one C α h k q lam0 := by
  apply Subtype.ext
  change DirectSum.component k X (fun μ => From C α h k q μ) lam0
    (antiFrom C α h k q ε c lam lam0 hk (mkFrom C α h k q lam 1)) = mkFrom C α h k q lam0 1
  rw [antiFrom_mkFrom, map_one, Module.End.one_apply, component_inc]

theorem antiHom_comp (ε : ℤˣ) (c : ℤˣ × I → X → k) (lam mu nu lam0 mu0 nu0 : X)
    (hw1 : mu0 + ((ε : ℤˣ) : ℤ) • (mu - lam) = lam0)
    (hw2 : nu0 + ((ε : ℤˣ) : ℤ) • (nu - mu) = mu0)
    (hw3 : nu0 + ((ε : ℤˣ) : ℤ) • (nu - lam) = lam0)
    (hk1 : Kills C α h k q ε c lam lam0) (hk2 : Kills C α h k q ε c mu mu0)
    (x : Hom C α h k q mu nu) (y : Hom C α h k q lam mu) :
    antiHom C α h k q ε c lam nu lam0 nu0 hw3 hk1 (comp C α h k q lam mu nu x y) =
      comp C α h k q nu0 mu0 lam0 (antiHom C α h k q ε c lam mu lam0 mu0 hw1 hk1 y)
        (antiHom C α h k q ε c mu nu mu0 nu0 hw2 hk2 x) := by
  obtain ⟨a, rfl⟩ := mk_surjective C α h k q mu nu (nu - mu) (by abel) x
  obtain ⟨b, rfl⟩ := mk_surjective C α h k q lam mu (mu - lam) (by abel) y
  have hx := inc_antiHom C α h k q ε c mu nu mu0 nu0 hw2 hk2
    (mk C α h k q mu nu (nu - mu) (by abel) a)
  have hy := inc_antiHom C α h k q ε c lam mu lam0 mu0 hw1 hk1
    (mk C α h k q lam mu (mu - lam) (by abel) b)
  rw [coe_mk, antiFrom_mkFrom] at hx hy
  obtain ⟨cy, hcy⟩ := mkFrom_surjective C α h k q mu0
    (antiHom C α h k q ε c lam mu lam0 mu0 hw1 hk1 (mk C α h k q lam mu (mu - lam) (by abel) b)).1
  rw [comp_mk]
  apply Subtype.ext
  rw [coe_comp]
  change DirectSum.component k X (fun μ => From C α h k q μ) nu0
    (antiFrom C α h k q ε c lam lam0 hk1 (mkFrom C α h k q lam (a.1 * b.1))) = _
  rw [antiFrom_mkFrom, map_mul, Module.End.mul_apply, ← hy, ← hcy, mulFrom_mkFrom,
    ← mul_one cy, ← smul_mkFrom, map_smul, map_smul, ← hx, ← map_smul, component_inc, mul_one]

/-- The anti-representation `antiRep` kills the relations of `U̇ 1_lam` as soon as it kills the
commutator relations at the weights that the words lead to, the commutators of `E_i` and `F_j`
for `i ≠ j`, and the quantum Serre elements. -/
theorem kills_of_relations (ε : ℤˣ) (c : ℤˣ × I → X → k) (lam lam0 : X)
    (h1 : ∀ (i : I) (v : List (ℤˣ × I)) (μ1 : X), μ1 + ((ε : ℤˣ) : ℤ) • wt α v = lam0 →
      ∀ z : From C α h k q μ1,
        antiRep C α h k q ε c (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
          FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i)) (inc C α h k q μ1 z) =
        qInt (q ^ C.d i) (h i (lam + wt α v)) • inc C α h k q μ1 z)
    (h2 : ∀ i j : I, i ≠ j →
      antiRep C α h k q ε c (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, j) -
        FreeAlgebra.ι k (-1, j) * FreeAlgebra.ι k (1, i)) = 0)
    (h3 : ∀ (e : ℤˣ) (i j : I), i ≠ j →
      antiRep C α h k q ε c (qSerre k (q ^ C.d i) (C.serreExp i j) (FreeAlgebra.ι k (e, i))
        (FreeAlgebra.ι k (e, j))) = 0) :
    Kills C α h k q ε c lam lam0 := by
  intro r hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ((⟨i, v, rfl⟩ | ⟨i, j, v, hij, rfl⟩) | ⟨e, i, j, v, hij, rfl⟩) | hx
    · obtain ⟨z', -, e1⟩ := antiRep_word_inc_mem C α h k q ε c v lam0
        (lam0 - ((ε : ℤˣ) : ℤ) • wt α v) lam0 (sub_add_cancel _ _) (one_mem C α h k q lam0)
      rw [map_mul, Module.End.mul_apply, e1, map_sub, LinearMap.sub_apply,
        h1 i v _ (sub_add_cancel _ _) z', AlgHom.commutes, Module.algebraMap_end_apply, sub_self]
    · rw [map_mul, h2 i j hij, zero_mul, LinearMap.zero_apply]
    · rw [map_mul, h3 e i j hij, zero_mul, LinearMap.zero_apply]
    · have h0 : mkFrom C α h k q lam0 1 = 0 :=
        (mkFrom_eq_zero_iff C α h k q lam0 1).2 (Submodule.subset_span (Or.inr hx))
      rw [h0, map_zero, map_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

section RightMul

theorem diag_one : diag C α h k q (fun _ => 1) = 1 :=
  end_ext C α h k q fun μ a => by rw [diag_inc, one_smul, Module.End.one_apply]

theorem antiRep_one_ι (s : ℤˣ × I) :
    antiRep C α h k q 1 (fun _ _ => 1) (FreeAlgebra.ι k s) = rmul C α h k q s := by
  rw [antiRep_ι, diag_one, one_mul, one_mul]

theorem star_smul_free (a : k) (x : FreeAlgebra k (ℤˣ × I)) : star (a • x) = a • star x := by
  rw [Algebra.smul_def, star_mul, FreeAlgebra.star_algebraMap, ← Algebra.commutes,
    ← Algebra.smul_def]

/-- For the anti-representation by right multiplications, an element `b` of weight `ν` sends the
class of `a` in `U̇ 1_μ0` to the class of `a * star b` in `U̇ 1_μ1`, where `μ1 + ν = μ0` and `star`
is the reversal of the words. -/
theorem antiRep_one_inc_mkFrom {ν : X} {b : FreeAlgebra k (ℤˣ × I)} (hb : b ∈ wtSpan α k ν)
    (μ0 μ1 : X) (hμ : μ1 + ν = μ0) (a : FreeAlgebra k (ℤˣ × I)) :
    antiRep C α h k q 1 (fun _ _ => 1) b (inc C α h k q μ0 (mkFrom C α h k q μ0 a)) =
      inc C α h k q μ1 (mkFrom C α h k q μ1 (a * star b)) := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl, rfl⟩ := hx
    induction v generalizing μ1 with
    | nil =>
      obtain rfl : μ1 = μ0 := by simpa [wt] using hμ
      simp [word]
    | cons s v ih =>
      have hw : word k (s :: v) = FreeAlgebra.ι k s * word k v := by simp [word]
      rw [hw, map_mul, Module.End.mul_apply, ih (μ1 + ((s.1 : ℤˣ) : ℤ) • α s.2) (by
          rw [← hμ]; simp only [wt, List.map_cons, List.sum_cons]; abel),
        antiRep_one_ι, rmul_inc_mkFrom C α h k q s _ μ1 rfl, star_mul, FreeAlgebra.star_ι,
        mul_assoc]
  | zero => rw [map_zero, LinearMap.zero_apply, star_zero, mul_zero, map_zero, map_zero]
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply, hx, hy, star_add, mul_add, map_add, map_add]
  | smul c x _ hx =>
    rw [map_smul, LinearMap.smul_apply, hx, star_smul_free, mul_smul_comm, mkFrom_smul,
      ← algebraMap_smul (FreeAlgebra k (ℤˣ × I)) c (mkFrom C α h k q μ1 (a * star x)), map_smul,
      algebraMap_smul]

/-- The anti-representation by right multiplications kills a homogeneous element whose reversal
lies in all the relation ideals. -/
theorem antiRep_one_eq_zero {ν : X} {b : FreeAlgebra k (ℤˣ × I)} (hb : b ∈ wtSpan α k ν)
    (hstar : ∀ μ, star b ∈ relIdeal C α h k q μ) :
    antiRep C α h k q 1 (fun _ _ => 1) b = 0 :=
  end_ext C α h k q fun μ a => by
    rw [antiRep_one_inc_mkFrom C α h k q hb μ (μ - ν) (sub_add_cancel _ _), ← smul_mkFrom,
      (mkFrom_eq_zero_iff C α h k q _ _).2 (hstar _), smul_zero, map_zero, LinearMap.zero_apply]

theorem commutator_mem_wtSpan (s t : ℤˣ × I) :
    FreeAlgebra.ι k s * FreeAlgebra.ι k t - FreeAlgebra.ι k t * FreeAlgebra.ι k s ∈
      wtSpan α k (((s.1 : ℤˣ) : ℤ) • α s.2 + ((t.1 : ℤˣ) : ℤ) • α t.2) := by
  refine Submodule.sub_mem _ (mul_mem_wtSpan α k (ι_mem_wtSpan α k s) (ι_mem_wtSpan α k t)) ?_
  rw [add_comm]
  exact mul_mem_wtSpan α k (ι_mem_wtSpan α k t) (ι_mem_wtSpan α k s)

/-- The anti-representation by right multiplications sends the commutator of `E_i` and `F_i` to
the multiplication of the summand `U̇ 1_μ` by `-[⟨h_i, μ⟩]`. -/
theorem antiRep_one_comm_inc (i : I) (μ : X) (z : From C α h k q μ) :
    antiRep C α h k q 1 (fun _ _ => 1) (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
        FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i)) (inc C α h k q μ z) =
      -(qInt (q ^ C.d i) (h i μ) • inc C α h k q μ z) := by
  obtain ⟨a, rfl⟩ := mkFrom_surjective C α h k q μ z
  have hrel : FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
      FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i) -
      algebraMap k (FreeAlgebra k (ℤˣ × I)) (qInt (q ^ C.d i) (h i μ)) ∈
        relIdeal C α h k q μ := by
    apply Submodule.subset_span
    refine Or.inl (Or.inl (Or.inl ⟨i, [], ?_⟩))
    rw [wt_nil, word_nil, add_zero, mul_one]
  have h0 := (mkFrom_eq_zero_iff C α h k q μ _).2 hrel
  rw [map_sub, sub_eq_zero] at h0
  rw [antiRep_one_inc_mkFrom C α h k q (commutator_mem_wtSpan α k (1, i) (-1, i)) μ μ
    (by simp)]
  have hs : star (FreeAlgebra.ι k ((1 : ℤˣ), i) * FreeAlgebra.ι k ((-1 : ℤˣ), i) -
      FreeAlgebra.ι k ((-1 : ℤˣ), i) * FreeAlgebra.ι k ((1 : ℤˣ), i)) =
      -(FreeAlgebra.ι k ((1 : ℤˣ), i) * FreeAlgebra.ι k ((-1 : ℤˣ), i) -
        FreeAlgebra.ι k ((-1 : ℤˣ), i) * FreeAlgebra.ι k ((1 : ℤˣ), i)) := by
    rw [star_sub, star_mul, star_mul, FreeAlgebra.star_ι, FreeAlgebra.star_ι, neg_sub]
  rw [hs, mul_neg, map_neg, map_neg, ← smul_mkFrom, h0, smul_mkFrom, ← Algebra.commutes,
    ← Algebra.smul_def, mkFrom_smul,
    ← algebraMap_smul (FreeAlgebra k (ℤˣ × I)) (qInt (q ^ C.d i) (h i μ))
      (mkFrom C α h k q μ a), map_smul, algebraMap_smul]

theorem qSerre_mem_wtSpan (v : kˣ) (n : ℕ) {x y : FreeAlgebra k (ℤˣ × I)} {νx νy : X}
    (hx : x ∈ wtSpan α k νx) (hy : y ∈ wtSpan α k νy) :
    qSerre k v n x y ∈ wtSpan α k ((n : ℤ) • νx + νy) := by
  refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h1 := mul_mem_wtSpan α k (mul_mem_wtSpan α k (pow_mem_wtSpan α k hx (n - l)) hy)
    (pow_mem_wtSpan α k hx l)
  have e : ((n - l : ℕ) : ℤ) • νx + νy + (l : ℤ) • νx = (n : ℤ) • νx + νy := by
    rw [Nat.cast_sub hl', sub_smul]; abel
  rwa [e] at h1

/-- The reversal of the words multiplies a quantum Serre element of two elements fixed by it by
the sign `(-1) ^ n`. -/
theorem star_qSerre (v : kˣ) (n : ℕ) (x y : FreeAlgebra k (ℤˣ × I)) (hx : star x = x)
    (hy : star y = y) : star (qSerre k v n x y) = (-1 : k) ^ n • qSerre k v n x y := by
  unfold qSerre
  rw [star_sum, Finset.smul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have e1 : n + 1 - 1 - l = n - l := by omega
  have e2 : n - (n - l) = l := by omega
  have e3 : (-1 : k) ^ n * ((-1) ^ l * qBinomial v n l) =
      (-1) ^ (n - l) * qBinomial v n l := by
    have e4 : (-1 : k) ^ n = (-1) ^ (n - l) * (-1) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hl']
    have e5 : (-1 : k) ^ l * (-1) ^ l = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [e4, mul_assoc, ← mul_assoc ((-1 : k) ^ l), e5, one_mul]
  rw [e1, e2, star_smul_free, star_mul, star_mul, star_pow, star_pow, hx, hy, smul_smul, e3,
    qBinomial_symm v hl', mul_assoc]

end RightMul

section Rho

/-- The scalar `q_i ^ (e ⟨h_i, μ⟩ - 1)` attached to the letter `s = (e, i)` and the weight `μ`,
where `q_i = q ^ d i`. -/
noncomputable def rhoCoeff (s : ℤˣ × I) (μ : X) : k :=
  (((q ^ C.d s.2) ^ (((s.1 : ℤˣ) : ℤ) * h s.2 μ - 1) : kˣ) : k)

theorem rmul_mul_diag (t : ℤˣ × I) (c : X → k) :
    rmul C α h k q t * diag C α h k q c =
      diag C α h k q (fun μ => c (μ + ((t.1 : ℤˣ) : ℤ) • α t.2)) * rmul C α h k q t :=
  end_ext C α h k q fun μ a => by
    rw [Module.End.mul_apply, Module.End.mul_apply, diag_inc, LinearMap.map_smul_of_tower,
      rmul_inc_mkFrom C α h k q t μ (μ - ((t.1 : ℤˣ) : ℤ) • α t.2) (sub_add_cancel _ _), diag_inc,
      sub_add_cancel]

theorem diag_mul_diag (c c' : X → k) :
    diag C α h k q c * diag C α h k q c' = diag C α h k q (fun μ => c μ * c' μ) :=
  end_ext C α h k q fun μ a => by
    rw [Module.End.mul_apply, diag_inc, LinearMap.map_smul_of_tower, diag_inc, diag_inc,
      smul_smul, mul_comm]

theorem diag_smul (u : k) (c : X → k) :
    diag C α h k q (fun μ => u * c μ) = u • diag C α h k q c :=
  end_ext C α h k q fun μ a => by
    rw [LinearMap.smul_apply, diag_inc, diag_inc, mul_smul]

theorem rhoCoeff_add (hroot : ∀ i j, h i (α j) = C.cartan i j) (s t : ℤˣ × I) (μ : X) :
    rhoCoeff C h k q s (μ + ((t.1 : ℤˣ) : ℤ) • α t.2) =
      (((q ^ C.d s.2) ^ (((s.1 : ℤˣ) : ℤ) * ((t.1 : ℤˣ) : ℤ) * C.cartan s.2 t.2) : kˣ) : k) *
        rhoCoeff C h k q s μ := by
  unfold rhoCoeff
  rw [← Units.val_mul, ← zpow_add, map_add, map_zsmul, hroot, smul_eq_mul]
  congr 2
  ring

theorem rmul_mul_diag_rhoCoeff (hroot : ∀ i j, h i (α j) = C.cartan i j) (s t : ℤˣ × I) :
    rmul C α h k q t * diag C α h k q (rhoCoeff C h k q s) =
      (((q ^ C.d s.2) ^ (((s.1 : ℤˣ) : ℤ) * ((t.1 : ℤˣ) : ℤ) * C.cartan s.2 t.2) : kˣ) : k) •
        (diag C α h k q (rhoCoeff C h k q s) * rmul C α h k q t) := by
  rw [rmul_mul_diag, ← smul_mul_assoc, ← diag_smul]
  congr 2
  funext μ
  exact rhoCoeff_add C α h k q hroot s t μ

theorem antiRep_neg_ι (c : ℤˣ × I → X → k) (e : ℤˣ) (i : I) :
    antiRep C α h k q (-1) c (FreeAlgebra.ι k (e, i)) =
      diag C α h k q (c (e, i)) * rmul C α h k q (-e, i) := by
  rw [antiRep_ι, neg_one_mul]

theorem zpow_symm (i j : I) (m : ℤ) :
    (q ^ C.d j) ^ (m * C.cartan j i) = (q ^ C.d i) ^ (m * C.cartan i j) := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
  congr 1
  linear_combination m * C.symm j i

theorem antiRep_rho_qSerre (hroot : ∀ i j, h i (α j) = C.cartan i j) (e : ℤˣ) {i j : I}
    (hij : i ≠ j) :
    antiRep C α h k q (-1) (rhoCoeff C h k q) (qSerre k (q ^ C.d i) (C.serreExp i j)
      (FreeAlgebra.ι k (e, i)) (FreeAlgebra.ι k (e, j))) = 0 := by
  have hee : ((e : ℤˣ) : ℤ) * ((-e : ℤˣ) : ℤ) = -1 := by
    rw [Units.val_neg, mul_neg, Int.units_coe_mul_self]
  have hRD : rmul C α h k q (-e, i) * diag C α h k q (rhoCoeff C h k q (e, i)) =
      ((((q ^ C.d i)⁻¹ : kˣ) : k) * (((q ^ C.d i)⁻¹ : kˣ) : k)) •
        (diag C α h k q (rhoCoeff C h k q (e, i)) * rmul C α h k q (-e, i)) := by
    rw [rmul_mul_diag_rhoCoeff C α h k q hroot, ← Units.val_mul (q ^ C.d i)⁻¹, hee,
      C.cartan_diag, ← zpow_neg_one, ← zpow_add]
    norm_num
  have hRD' : rmul C α h k q (-e, i) * diag C α h k q (rhoCoeff C h k q (e, j)) =
      (((q ^ C.d i) ^ (-1 * C.cartan i j) : kˣ) : k) •
        (diag C α h k q (rhoCoeff C h k q (e, j)) * rmul C α h k q (-e, i)) := by
    rw [rmul_mul_diag_rhoCoeff C α h k q hroot, hee, zpow_symm]
  have hSD : rmul C α h k q (-e, j) * diag C α h k q (rhoCoeff C h k q (e, i)) =
      (((q ^ C.d i) ^ (-1 * C.cartan i j) : kˣ) : k) •
        (diag C α h k q (rhoCoeff C h k q (e, i)) * rmul C α h k q (-e, j)) := by
    rw [rmul_mul_diag_rhoCoeff C α h k q hroot, hee]
  have hDD' : diag C α h k q (rhoCoeff C h k q (e, i)) * diag C α h k q (rhoCoeff C h k q (e, j)) =
      diag C α h k q (rhoCoeff C h k q (e, j)) * diag C α h k q (rhoCoeff C h k q (e, i)) := by
    rw [diag_mul_diag, diag_mul_diag]
    congr 1
    funext μ
    exact mul_comm _ _
  have h0 : qSerre k (q ^ C.d i) (C.serreExp i j) (rmul C α h k q (-e, i))
      (rmul C α h k q (-e, j)) = 0 := by
    rw [← antiRep_one_ι, ← antiRep_one_ι, ← map_qSerre]
    refine antiRep_one_eq_zero C α h k q
      (qSerre_mem_wtSpan α k _ _ (ι_mem_wtSpan α k (-e, i)) (ι_mem_wtSpan α k (-e, j)))
      fun μ => ?_
    rw [star_qSerre k _ _ _ _ (FreeAlgebra.star_ι _) (FreeAlgebra.star_ι _)]
    exact Submodule.smul_of_tower_mem _ _ (qSerre_mem_relIdeal C α h k q (-e) hij μ)
  rw [map_qSerre, antiRep_neg_ι, antiRep_neg_ι, qSerre_mul_mul _ _ hRD hRD' hSD hDD', h0,
    mul_zero, smul_zero]

theorem antiRep_rho_comm (hroot : ∀ i j, h i (α j) = C.cartan i j) (i j : I) :
    antiRep C α h k q (-1) (rhoCoeff C h k q) (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, j) -
        FreeAlgebra.ι k (-1, j) * FreeAlgebra.ι k (1, i)) =
      (((q ^ C.d i) ^ (C.cartan i j) : kˣ) : k) •
        (diag C α h k q (rhoCoeff C h k q (1, i)) * diag C α h k q (rhoCoeff C h k q (-1, j)) *
          antiRep C α h k q 1 (fun _ _ => 1) (FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, j) -
            FreeAlgebra.ι k (1, j) * FreeAlgebra.ι k (-1, i))) := by
  have h1 : rmul C α h k q (-1, i) * diag C α h k q (rhoCoeff C h k q (-1, j)) =
      (((q ^ C.d i) ^ (C.cartan i j) : kˣ) : k) •
        (diag C α h k q (rhoCoeff C h k q (-1, j)) * rmul C α h k q (-1, i)) := by
    have e := zpow_symm C k q i j 1
    rw [one_mul, one_mul] at e
    rw [rmul_mul_diag_rhoCoeff C α h k q hroot]
    dsimp only
    rw [Units.val_neg, Units.val_one, neg_mul_neg, one_mul, one_mul, e]
  have h2 : rmul C α h k q (1, j) * diag C α h k q (rhoCoeff C h k q (1, i)) =
      (((q ^ C.d i) ^ (C.cartan i j) : kˣ) : k) •
        (diag C α h k q (rhoCoeff C h k q (1, i)) * rmul C α h k q (1, j)) := by
    rw [rmul_mul_diag_rhoCoeff C α h k q hroot]
    dsimp only
    rw [Units.val_one, one_mul, one_mul]
  have h3 : diag C α h k q (rhoCoeff C h k q (-1, j)) * diag C α h k q (rhoCoeff C h k q (1, i)) =
      diag C α h k q (rhoCoeff C h k q (1, i)) * diag C α h k q (rhoCoeff C h k q (-1, j)) := by
    rw [diag_mul_diag, diag_mul_diag]
    congr 1
    funext μ
    exact mul_comm _ _
  rw [map_sub, map_mul, map_mul, antiRep_neg_ι, antiRep_neg_ι, neg_neg, map_sub, map_mul,
    map_mul, antiRep_one_ι, antiRep_one_ι, mul_sub, smul_sub]
  congr 1
  · rw [mul_assoc, ← mul_assoc (rmul C α h k q (-1, i)), h1, smul_mul_assoc, mul_smul_comm]
    simp only [mul_assoc]
  · rw [mul_assoc, ← mul_assoc (rmul C α h k q (1, j)), h2, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, ← mul_assoc, h3]
    simp only [mul_assoc]

theorem antiRep_rho_comm_inc (hroot : ∀ i j, h i (α j) = C.cartan i j) (i : I) (μ : X)
    (z : From C α h k q μ) :
    antiRep C α h k q (-1) (rhoCoeff C h k q) (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
        FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i)) (inc C α h k q μ z) =
      qInt (q ^ C.d i) (h i μ) • inc C α h k q μ z := by
  have e1 : antiRep C α h k q 1 (fun _ _ => 1) (FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i) -
      FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i)) (inc C α h k q μ z) =
      qInt (q ^ C.d i) (h i μ) • inc C α h k q μ z := by
    rw [← neg_sub, map_neg, LinearMap.neg_apply, antiRep_one_comm_inc, neg_neg]
  have e2 : (((q ^ C.d i) ^ (C.cartan i i) : kˣ) : k) *
      (rhoCoeff C h k q (-1, i) μ * rhoCoeff C h k q (1, i) μ) = 1 := by
    unfold rhoCoeff
    rw [← Units.val_mul ((q ^ C.d i) ^ _), ← Units.val_mul ((q ^ C.d i) ^ _), ← zpow_add,
      ← zpow_add]
    have e : C.cartan i i + (((-1 : ℤˣ) : ℤ) * h i μ - 1 + (((1 : ℤˣ) : ℤ) * h i μ - 1)) = 0 := by
      rw [C.cartan_diag, Units.val_neg, Units.val_one]; ring
    exact (congrArg (fun n : ℤ => (((q ^ C.d i) ^ n : kˣ) : k)) e).trans (by simp)
  rw [antiRep_rho_comm C α h k q hroot, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.mul_apply, e1]
  simp only [LinearMap.map_smul_of_tower, diag_inc, smul_smul]
  congr 1
  linear_combination qInt (q ^ C.d i) (h i μ) * e2

theorem from_eq_zero_of_not_root (hroot : ¬ ∀ i j, h i (α j) = C.cartan i j) (lam : X)
    (z : From C α h k q lam) : z = 0 := by
  obtain ⟨a, rfl⟩ := mkFrom_surjective C α h k q lam z
  exact (mkFrom_eq_zero_iff C α h k q lam a).2 (Submodule.subset_span (Or.inr hroot))

theorem kills_rho (lam : X) : Kills C α h k q (-1) (rhoCoeff C h k q) lam lam := by
  by_cases hroot : ∀ i j, h i (α j) = C.cartan i j
  · refine kills_of_relations C α h k q (-1) _ lam lam (fun i v μ1 hμ z => ?_)
      (fun i j hij => ?_) (fun e i j hij => antiRep_rho_qSerre C α h k q hroot e hij)
    · have e1 : μ1 = lam + wt α v := by
        rw [← hμ, Units.val_neg, Units.val_one, neg_smul, one_smul]; abel
      subst e1
      exact antiRep_rho_comm_inc C α h k q hroot i _ z
    · rw [antiRep_rho_comm C α h k q hroot, antiRep_one_eq_zero C α h k q
          (commutator_mem_wtSpan α k (-1, i) (1, j)) fun μ => ?_, mul_zero, smul_zero]
      rw [star_sub, star_mul, star_mul, FreeAlgebra.star_ι, FreeAlgebra.star_ι]
      apply Submodule.subset_span
      exact Or.inl (Or.inl (Or.inr ⟨j, i, [], hij.symm, by rw [word_nil, mul_one]⟩))
  · intro r _
    rw [from_eq_zero_of_not_root C α h k q hroot lam (mkFrom C α h k q lam 1), map_zero, map_zero]

theorem antiRep_rho_pow_inc (hroot : ∀ i j, h i (α j) = C.cartan i j) (e : ℤˣ) (i : I) (a : ℕ)
    (μ0 μ1 : X) (hμ : μ0 + ((a : ℤ) * ((e : ℤˣ) : ℤ)) • α i = μ1) (b : FreeAlgebra k (ℤˣ × I)) :
    antiRep C α h k q (-1) (rhoCoeff C h k q) (FreeAlgebra.ι k (e, i) ^ a)
        (inc C α h k q μ0 (mkFrom C α h k q μ0 b)) =
      (((q ^ C.d i) ^ ((a : ℤ) ^ 2 + a * (((e : ℤˣ) : ℤ) * h i μ0)) : kˣ) : k) •
        inc C α h k q μ1 (mkFrom C α h k q μ1 (b * FreeAlgebra.ι k (-e, i) ^ a)) := by
  induction a generalizing μ1 with
  | zero =>
    obtain rfl : μ0 = μ1 := by simpa using hμ
    simp
  | succ a ih =>
    have hee : ((e : ℤˣ) : ℤ) * ((e : ℤˣ) : ℤ) = 1 := Int.units_coe_mul_self e
    have h1 : h i μ1 = h i μ0 + ((a : ℤ) + 1) * ((e : ℤˣ) : ℤ) * 2 := by
      rw [← hμ, map_add, map_zsmul, hroot, C.cartan_diag, smul_eq_mul]
      push_cast
      ring
    have e2 : rhoCoeff C h k q (e, i) μ1 *
        (((q ^ C.d i) ^ ((a : ℤ) ^ 2 + a * (((e : ℤˣ) : ℤ) * h i μ0)) : kˣ) : k) =
        (((q ^ C.d i) ^ (((a + 1 : ℕ) : ℤ) ^ 2 + ((a + 1 : ℕ) : ℤ) * (((e : ℤˣ) : ℤ) * h i μ0)) :
          kˣ) : k) := by
      unfold rhoCoeff
      rw [← Units.val_mul ((q ^ C.d i) ^ _), ← zpow_add]
      dsimp only
      rw [h1]
      congr 2
      push_cast
      linear_combination (2 * (a : ℤ) + 2) * hee
    rw [pow_succ', map_mul, Module.End.mul_apply,
      ih (μ0 + ((a : ℤ) * ((e : ℤˣ) : ℤ)) • α i) rfl, LinearMap.map_smul_of_tower, antiRep_neg_ι,
      Module.End.mul_apply,
      rmul_inc_mkFrom C α h k q (-e, i) _ μ1 (by
        rw [← hμ, Units.val_neg]
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul, neg_smul]
        abel),
      diag_inc, smul_smul, mul_comm, e2, mul_assoc, ← pow_succ]

/-- The anti-involution `ρ` of the idempotented quantum group `U̇`, on the weight space
`1_mu U̇ 1_lam`: the linear map to `1_lam U̇ 1_mu` that reverses products, fixes the idempotents
and sends `E_i 1_lam` to `q_i ^ (1 + ⟨h_i, lam⟩) F_i 1_(lam + α i)` and `F_i 1_lam` to
`q_i ^ (1 - ⟨h_i, lam⟩) E_i 1_(lam - α i)`. -/
noncomputable def rho (lam mu : X) : Hom C α h k q lam mu →ₗ[k] Hom C α h k q mu lam :=
  antiHom C α h k q (-1) (rhoCoeff C h k q) lam mu lam mu
    (by rw [Units.val_neg, Units.val_one, neg_smul, one_smul]; abel) (kills_rho C α h k q lam)

theorem rho_one (lam : X) : rho C α h k q lam lam (one C α h k q lam) = one C α h k q lam :=
  antiHom_one C α h k q (-1) _ lam lam _ _

theorem rho_comp (lam mu nu : X) (x : Hom C α h k q mu nu) (y : Hom C α h k q lam mu) :
    rho C α h k q lam nu (comp C α h k q lam mu nu x y) =
      comp C α h k q nu mu lam (rho C α h k q lam mu y) (rho C α h k q mu nu x) :=
  antiHom_comp C α h k q (-1) _ lam mu nu lam mu nu _ _ _ _ _ x y

/-- The anti-involution `ρ` sends the divided power `E_i^(a) 1_lam` to
`q_i ^ (a ^ 2 + a ⟨h_i, lam⟩) F_i^(a) 1_(lam + a α i)` and `F_i^(a) 1_lam` to
`q_i ^ (a ^ 2 - a ⟨h_i, lam⟩) E_i^(a) 1_(lam - a α i)`. -/
theorem rho_divWord_single (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, a)] = mu) (hw' : mu + wtDiv α [(-e, i, a)] = lam) :
    rho C α h k q lam mu (divWord C α h k q [(e, i, a)] lam mu hw) =
      (((q ^ C.d i) ^ ((a : ℤ) ^ 2 + a * (((e : ℤˣ) : ℤ) * h i lam)) : kˣ) : k) •
        divWord C α h k q [(-e, i, a)] mu lam hw' := by
  apply Subtype.ext
  by_cases hroot : ∀ i j, h i (α j) = C.cartan i j
  · change DirectSum.component k X (fun μ => From C α h k q μ) mu
        (antiFrom C α h k q (-1) (rhoCoeff C h k q) lam lam (kills_rho C α h k q lam)
          (mkFrom C α h k q lam (divWordFree C k q [(e, i, a)]))) =
      (((q ^ C.d i) ^ ((a : ℤ) ^ 2 + a * (((e : ℤˣ) : ℤ) * h i lam)) : kˣ) : k) •
        mkFrom C α h k q mu (divWordFree C k q [(-e, i, a)])
    rw [antiFrom_mkFrom, divWordFree_singleton, divWordFree_singleton, dividedPowerB,
      dividedPowerB, map_smul, LinearMap.smul_apply,
      antiRep_rho_pow_inc C α h k q hroot e i a lam mu (by rw [← hw]; simp [wtDiv]) 1, one_mul,
      map_smul, map_smul, component_inc, mkFrom_smul, smul_comm]
  · exact (from_eq_zero_of_not_root C α h k q hroot mu _).trans
      (from_eq_zero_of_not_root C α h k q hroot mu _).symm

/-- The generators `E_i 1_lam` and `F_i 1_lam` are fixed by `ρ ∘ ρ`. -/
theorem rho_rho_divWord_single (e : ℤˣ) (i : I) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, 1)] = mu) :
    rho C α h k q mu lam (rho C α h k q lam mu (divWord C α h k q [(e, i, 1)] lam mu hw)) =
      divWord C α h k q [(e, i, 1)] lam mu hw := by
  by_cases hroot : ∀ i j, h i (α j) = C.cartan i j
  · have hw' : mu + wtDiv α [(-e, i, 1)] = lam := by rw [← hw]; simp [wtDiv]
    have hw'' : lam + wtDiv α [(- -e, i, 1)] = mu := by rw [neg_neg]; exact hw
    have e2 : divWord C α h k q [(- -e, i, 1)] lam mu hw'' =
        divWord C α h k q [(e, i, 1)] lam mu hw := by
      simp only [neg_neg]
    have hmu : h i mu = h i lam + ((e : ℤˣ) : ℤ) * 2 := by
      rw [← hw]
      simp [wtDiv, hroot, C.cartan_diag]
    have hee : ((e : ℤˣ) : ℤ) * ((e : ℤˣ) : ℤ) = 1 := Int.units_coe_mul_self e
    have e3 : ((1 : ℕ) : ℤ) ^ 2 + ((1 : ℕ) : ℤ) * (((e : ℤˣ) : ℤ) * h i lam) +
        (((1 : ℕ) : ℤ) ^ 2 + ((1 : ℕ) : ℤ) * (((-e : ℤˣ) : ℤ) * h i mu)) = 0 := by
      rw [hmu, Units.val_neg]
      push_cast
      linear_combination (-2 : ℤ) * hee
    rw [rho_divWord_single C α h k q e i 1 lam mu hw hw', map_smul,
      rho_divWord_single C α h k q (-e) i 1 mu lam hw' hw'', e2, smul_smul,
      ← Units.val_mul, ← zpow_add, e3, zpow_zero, Units.val_one, one_smul]
  · exact Subtype.ext ((from_eq_zero_of_not_root C α h k q hroot lam _).trans
      (from_eq_zero_of_not_root C α h k q hroot lam _).symm)

theorem rho_rho_mk_word (v : List (ℤˣ × I)) (lam mu ν : X) (hν : lam + ν = mu)
    (hv : word k v ∈ wtSpan α k ν) (hvν : wt α v = ν) :
    rho C α h k q mu lam (rho C α h k q lam mu (mk C α h k q lam mu ν hν ⟨word k v, hv⟩)) =
      mk C α h k q lam mu ν hν ⟨word k v, hv⟩ := by
  induction v generalizing mu ν with
  | nil =>
    obtain rfl : lam = mu := by rw [← hν, ← hvν, wt_nil, add_zero]
    have e1 : mk C α h k q lam lam ν hν ⟨word k [], hv⟩ = one C α h k q lam :=
      Subtype.ext (congrArg (mkFrom C α h k q lam) (word_nil k))
    rw [e1, rho_one, rho_one]
  | cons s v ih =>
    obtain ⟨e, i⟩ := s
    have hs : lam + wt α v + wtDiv α [(e, i, 1)] = mu := by
      rw [← hν, ← hvν]; simp [wt, wtDiv]; abel
    have h1 : word k [(e, i)] = divWordFree C k q [(e, i, 1)] := by
      rw [divWordFree_singleton, dividedPower_one]
      simp [word]
    have hv' : word k v ∈ wtSpan α k (wt α v) := Submodule.subset_span ⟨v, rfl, rfl⟩
    have e1 : mk C α h k q lam mu ν hν ⟨word k ((e, i) :: v), hv⟩ =
        comp C α h k q lam (lam + wt α v) mu
          (divWord C α h k q [(e, i, 1)] (lam + wt α v) mu hs)
          (mk C α h k q lam (lam + wt α v) (wt α v) rfl ⟨word k v, hv'⟩) := by
      rw [divWord_eq_mk, comp_mk]
      exact Subtype.ext (congrArg (mkFrom C α h k q lam)
        ((word_append k [(e, i)] v).trans (congrArg (· * word k v) h1)))
    rw [e1, rho_comp, rho_comp, ih (lam + wt α v) (wt α v) rfl hv' rfl, rho_rho_divWord_single]

/-- The anti-homomorphism `ρ` is an involution: `ρ (ρ x) = x`. -/
theorem rho_rho (lam mu : X) (x : Hom C α h k q lam mu) :
    rho C α h k q mu lam (rho C α h k q lam mu x) = x := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := mk_surjective C α h k q lam mu (mu - lam) (by abel) x
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨v, hv, rfl⟩ := ha
    exact rho_rho_mk_word C α h k q v lam mu _ _ _ hv
  | zero =>
    change rho C α h k q mu lam (rho C α h k q lam mu
      (mk C α h k q lam mu (mu - lam) (by abel) 0)) = mk C α h k q lam mu (mu - lam) (by abel) 0
    rw [map_zero, map_zero, map_zero]
  | add a b ha hb iha ihb =>
    change rho C α h k q mu lam (rho C α h k q lam mu
      (mk C α h k q lam mu (mu - lam) (by abel) (⟨a, ha⟩ + ⟨b, hb⟩))) =
        mk C α h k q lam mu (mu - lam) (by abel) (⟨a, ha⟩ + ⟨b, hb⟩)
    rw [map_add, map_add, map_add, iha, ihb]
  | smul c a ha iha =>
    change rho C α h k q mu lam (rho C α h k q lam mu
      (mk C α h k q lam mu (mu - lam) (by abel) (c • ⟨a, ha⟩))) =
        mk C α h k q lam mu (mu - lam) (by abel) (c • ⟨a, ha⟩)
    rw [map_smul, map_smul, map_smul, iha]

end Rho

section Sigma

theorem kills_sigma (lam : X) : Kills C α h k q 1 (fun _ _ => 1) lam (-lam) := by
  refine kills_of_relations C α h k q 1 _ lam (-lam) (fun i v μ1 hμ z => ?_)
    (fun i j hij => ?_) (fun e i j hij => ?_)
  · have e1 : h i μ1 = -h i (lam + wt α v) := by
      rw [Units.val_one, one_smul] at hμ
      rw [eq_sub_of_add_eq hμ, ← neg_add', map_neg]
    rw [antiRep_one_comm_inc, e1, qInt_neg, neg_smul, neg_neg]
  · refine antiRep_one_eq_zero C α h k q (commutator_mem_wtSpan α k (1, i) (-1, j)) fun μ => ?_
    rw [star_sub, star_mul, star_mul, FreeAlgebra.star_ι, FreeAlgebra.star_ι, ← neg_sub]
    refine Submodule.neg_mem _ (Submodule.subset_span ?_)
    exact Or.inl (Or.inl (Or.inr ⟨i, j, [], hij, by rw [word_nil, mul_one]⟩))
  · refine antiRep_one_eq_zero C α h k q
      (qSerre_mem_wtSpan α k _ _ (ι_mem_wtSpan α k (e, i)) (ι_mem_wtSpan α k (e, j))) fun μ => ?_
    rw [star_qSerre k _ _ _ _ (FreeAlgebra.star_ι _) (FreeAlgebra.star_ι _)]
    exact Submodule.smul_of_tower_mem _ _ (qSerre_mem_relIdeal C α h k q e hij μ)

/-- The map `σ` of the idempotented quantum group `U̇`, on the weight space `1_mu U̇ 1_lam`: the
linear map to `1_(-lam) U̇ 1_(-mu)` that reverses the order of the letters in the products of
the generators `E_i` and `F_i`, with `σ (1_lam) = 1_(-lam)`. -/
noncomputable def sigma (lam mu : X) : Hom C α h k q lam mu →ₗ[k] Hom C α h k q (-mu) (-lam) :=
  antiHom C α h k q 1 (fun _ _ => 1) lam mu (-lam) (-mu)
    (by rw [Units.val_one, one_smul]; abel) (kills_sigma C α h k q lam)

theorem star_word (v : List (ℤˣ × I)) : star (word k v) = word k v.reverse := by
  induction v with
  | nil => simp [word]
  | cons s v ih =>
    have hw : word k (s :: v) = FreeAlgebra.ι k s * word k v := by simp [word]
    rw [hw, star_mul, ih, FreeAlgebra.star_ι, List.reverse_cons, word_append]
    simp [word]

theorem wt_reverse (v : List (ℤˣ × I)) : wt α v.reverse = wt α v := by
  simp [wt, List.sum_reverse]

theorem star_mem_wtSpan {ν : X} {b : FreeAlgebra k (ℤˣ × I)} (hb : b ∈ wtSpan α k ν) :
    star b ∈ wtSpan α k ν := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl, rfl⟩ := hx
    exact Submodule.subset_span ⟨v.reverse, wt_reverse α v, star_word k v⟩
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [star_smul_free]; exact Submodule.smul_mem _ c hx

/-- The anti-involution `σ` sends the class of a combination `b` of words to the class of the
combination of the reversed words. -/
theorem sigma_mk (lam mu ν : X) (hν : lam + ν = mu) (b : wtSpan α k ν) :
    sigma C α h k q lam mu (mk C α h k q lam mu ν hν b) =
      mk C α h k q (-mu) (-lam) ν (by rw [← hν]; abel)
        ⟨star b.1, star_mem_wtSpan α k b.2⟩ := by
  apply Subtype.ext
  change DirectSum.component k X (fun μ => From C α h k q μ) (-mu)
    (antiFrom C α h k q 1 (fun _ _ => 1) lam (-lam) (kills_sigma C α h k q lam)
      (mkFrom C α h k q lam b.1)) = mkFrom C α h k q (-mu) (star b.1)
  rw [antiFrom_mkFrom, antiRep_one_inc_mkFrom C α h k q b.2 (-lam) (-mu) (by rw [← hν]; abel),
    one_mul, component_inc]

theorem star_dividedPower (v : kˣ) (s : ℤˣ × I) (a : ℕ) :
    star (dividedPowerB v (FreeAlgebra.ι k s) a) = dividedPowerB v (FreeAlgebra.ι k s) a := by
  rw [dividedPowerB, star_smul_free, star_pow, FreeAlgebra.star_ι]

theorem star_divWordFree (w : List (ℤˣ × I × ℕ)) :
    star (divWordFree C k q w) = divWordFree C k q w.reverse := by
  induction w with
  | nil => simp [divWordFree]
  | cons s w ih =>
    have h1 : divWordFree C k q (s :: w) =
        dividedPowerB (q ^ C.d s.2.1) (FreeAlgebra.ι k (s.1, s.2.1)) s.2.2 *
          divWordFree C k q w := by
      simp [divWordFree]
    rw [h1, star_mul, ih, star_dividedPower, List.reverse_cons, divWordFree_append]
    simp [divWordFree]

theorem wtDiv_reverse (w : List (ℤˣ × I × ℕ)) : wtDiv α w.reverse = wtDiv α w := by
  simp [wtDiv, List.sum_reverse]

/-- The anti-involution `σ` sends the product of divided powers `E_w 1_lam` in `1_mu U̇ 1_lam` to
the product `E_(w.reverse) 1_(-mu)` of the same divided powers in the reverse order. -/
theorem sigma_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu)
    (hw' : -mu + wtDiv α w.reverse = -lam) :
    sigma C α h k q lam mu (divWord C α h k q w lam mu hw) =
      divWord C α h k q w.reverse (-mu) (-lam) hw' := by
  rw [divWord_eq_mk, sigma_mk]
  apply Subtype.ext
  change mkFrom C α h k q (-mu) (star (divWordFree C k q w)) =
    mkFrom C α h k q (-mu) (divWordFree C k q w.reverse)
  rw [star_divWordFree]

end Sigma

end UdotOver

namespace AUdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- The anti-involution `σ` maps the integral form `AU̇` into itself. -/
theorem sigma_mem (lam mu : X) {x : UdotOver.Hom C α h k q lam mu}
    (hx : x ∈ homSubmodule C α h k q lam mu) :
    UdotOver.sigma C α h k q lam mu x ∈ homSubmodule C α h k q (-mu) (-lam) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [UdotOver.sigma_divWord C α h k q w lam mu hw
      (by rw [UdotOver.wtDiv_reverse, ← hw]; abel)]
    exact Submodule.subset_span ⟨w.reverse, _, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [laurent_smul_def, map_smul, ← laurent_smul_def]
    exact Submodule.smul_mem _ c hx

theorem rho_divWord_mem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α w = mu) :
    UdotOver.rho C α h k q lam mu (UdotOver.divWord C α h k q w lam mu hw) ∈
      homSubmodule C α h k q mu lam := by
  induction w generalizing mu with
  | nil =>
    obtain rfl : lam = mu := by simpa [Udot.wtDiv] using hw
    rw [UdotOver.divWord_nil, UdotOver.rho_one]
    exact one_mem C α h k q lam
  | cons s w ih =>
    obtain ⟨e, i, a⟩ := s
    have hs : lam + Udot.wtDiv α w + Udot.wtDiv α [(e, i, a)] = mu := by
      rw [← hw]; simp [Udot.wtDiv]; abel
    have hs' : mu + Udot.wtDiv α [(-e, i, a)] = lam + Udot.wtDiv α w := by
      rw [← hs]; simp [Udot.wtDiv]
    have h1 : UdotOver.comp C α h k q lam (lam + Udot.wtDiv α w) mu
        (UdotOver.divWord C α h k q [(e, i, a)] (lam + Udot.wtDiv α w) mu hs)
        (UdotOver.divWord C α h k q w lam (lam + Udot.wtDiv α w) rfl) =
        UdotOver.divWord C α h k q ((e, i, a) :: w) lam mu hw :=
      UdotOver.comp_divWord C α h k q lam (lam + Udot.wtDiv α w) mu [(e, i, a)] w hs rfl hw
    rw [← h1, UdotOver.rho_comp]
    refine comp_mem C α h k q mu (lam + Udot.wtDiv α w) lam (ih _ rfl) ?_
    rw [UdotOver.rho_divWord_single C α h k q e i a _ mu hs hs', ← zpow_natCast, ← zpow_mul,
      ← UdotOver.T_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[(-e, i, a)], hs', rfl⟩)

/-- The anti-involution `ρ` maps the integral form `AU̇` into itself. -/
theorem rho_mem (lam mu : X) {x : UdotOver.Hom C α h k q lam mu}
    (hx : x ∈ homSubmodule C α h k q lam mu) :
    UdotOver.rho C α h k q lam mu x ∈ homSubmodule C α h k q mu lam := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact rho_divWord_mem C α h k q w lam mu hw
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [laurent_smul_def, map_smul, ← laurent_smul_def]
    exact Submodule.smul_mem _ c hx

end AUdotOver

namespace Udot

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The anti-automorphism `τ = ψ ρ` of the idempotented quantum group `U̇`, on the weight space
`1_mu U̇ 1_lam`: the antilinear map to `1_lam U̇ 1_mu` obtained by applying the anti-involution
`ρ` and then the bar involution `ψ`. -/
noncomputable def tau (lam mu : X) : Hom C α h lam mu →ₛₗ[ratFuncBar] Hom C α h mu lam :=
  (bar C α h mu lam).comp (UdotOver.rho C α h (RatFunc ℚ) indeterminate lam mu)

end Udot

namespace AUdot

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The anti-automorphism `τ` of `U̇` maps the integral form `AU̇` into itself. -/
theorem tau_val_mem (lam mu : X) (x : Hom C α h lam mu) :
    Udot.tau C α h lam mu x.1 ∈
      AUdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate mu lam :=
  bar_mem_homSubmodule C α h mu lam
    (AUdotOver.rho_mem C α h (RatFunc ℚ) Udot.indeterminate lam mu x.2)

/-- `τ (1_lam) = 1_lam`. -/
theorem tau_val_one (lam : X) :
    Udot.tau C α h lam lam (one C α h lam).1 = (one C α h lam).1 := by
  change Udot.bar C α h lam lam (UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam lam
    (UdotOver.one C α h (RatFunc ℚ) Udot.indeterminate lam)) = _
  rw [UdotOver.rho_one]
  exact bar_val_one C α h lam

/-- `τ (x y) = τ (y) τ (x)`. -/
theorem tau_val_comp (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu) :
    Udot.tau C α h lam nu (comp C α h lam mu nu x y).1 =
      UdotOver.comp C α h (RatFunc ℚ) Udot.indeterminate nu mu lam
        (Udot.tau C α h lam mu y.1) (Udot.tau C α h mu nu x.1) := by
  change Udot.bar C α h nu lam (UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam nu
    (UdotOver.comp C α h (RatFunc ℚ) Udot.indeterminate lam mu nu x.1 y.1)) = _
  rw [UdotOver.rho_comp]
  exact bar_val_comp C α h nu mu lam
    ⟨_, AUdotOver.rho_mem C α h (RatFunc ℚ) Udot.indeterminate lam mu y.2⟩
    ⟨_, AUdotOver.rho_mem C α h (RatFunc ℚ) Udot.indeterminate mu nu x.2⟩

/-- `τ` is antilinear: `τ (c x) = c̄ τ (x)` for a Laurent polynomial `c`, where `c̄` is `c` with
`T⁻¹` substituted for `T`. -/
theorem tau_val_smul (lam mu : X) (c : LaurentPolynomial ℤ) (x : Hom C α h lam mu) :
    Udot.tau C α h lam mu (c • x).1 =
      LaurentPolynomial.invert c • Udot.tau C α h lam mu x.1 := by
  change Udot.bar C α h mu lam (UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam mu
    (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate c • x.1)) = _
  rw [map_smul]
  exact bar_laurent_smul C α h mu lam c _

/-- The value of `τ` on a divided power: `τ (E_i^(a) 1_lam)` is
`q_i ^ (-(a ^ 2 + a ⟨h_i, lam⟩)) F_i^(a) 1_(lam + a α i)`, and likewise for `F_i^(a) 1_lam` with
`-⟨h_i, lam⟩` in place of `⟨h_i, lam⟩`. -/
theorem tau_val_divWord_single (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, a)] = mu) (hw' : mu + Udot.wtDiv α [(-e, i, a)] = lam) :
    Udot.tau C α h lam mu (divWord C α h [(e, i, a)] lam mu hw).1 =
      (LaurentPolynomial.T (-((C.d i : ℤ) * ((a : ℤ) ^ 2 + a * (((e : ℤˣ) : ℤ) * h i lam)))) :
        LaurentPolynomial ℤ) • (divWord C α h [(-e, i, a)] mu lam hw').1 := by
  change Udot.bar C α h mu lam (UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam mu
    (UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate [(e, i, a)] lam mu hw)) = _
  rw [UdotOver.rho_divWord_single C α h _ _ e i a lam mu hw hw', ← zpow_natCast, ← zpow_mul,
    ← UdotOver.T_smul]
  refine (bar_laurent_smul C α h mu lam _ _).trans ?_
  rw [LaurentPolynomial.invert_T]
  congr 1
  exact bar_val_divWord C α h [(-e, i, a)] mu lam hw'

/-- `τ (1_(lam + α i) E_i 1_lam) = q_i ^ (-1 - ⟨h_i, lam⟩) 1_lam F_i 1_(lam + α i)`. -/
theorem tau_val_E (i : I) (lam mu : X) (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = mu)
    (hw' : mu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam) :
    Udot.tau C α h lam mu (divWord C α h [(1, i, 1)] lam mu hw).1 =
      (LaurentPolynomial.T ((C.d i : ℤ) * (-1 - h i lam)) : LaurentPolynomial ℤ) •
        (divWord C α h [(-1, i, 1)] mu lam hw').1 := by
  rw [tau_val_divWord_single C α h 1 i 1 lam mu hw hw']
  congr 2
  rw [Units.val_one]
  push_cast
  ring

/-- `τ (1_lam F_i 1_(lam + α i)) = q_i ^ (1 + ⟨h_i, lam⟩) 1_(lam + α i) E_i 1_lam`. -/
theorem tau_val_F (i : I) (lam mu : X) (hw : mu + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = lam)
    (hw' : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = mu) :
    Udot.tau C α h mu lam (divWord C α h [(-1, i, 1)] mu lam hw).1 =
      (LaurentPolynomial.T ((C.d i : ℤ) * (1 + h i lam)) : LaurentPolynomial ℤ) •
        (divWord C α h [(1, i, 1)] lam mu hw').1 := by
  by_cases hroot : ∀ i j, h i (α j) = C.cartan i j
  · have hmu : h i mu = h i lam + 2 := by
      rw [← hw']
      simp [Udot.wtDiv, hroot, C.cartan_diag]
    have key := tau_val_divWord_single C α h (-1) i 1 mu lam hw (by rw [neg_neg]; exact hw')
    simp only [neg_neg] at key
    rw [key]
    congr 2
    rw [hmu, Units.val_neg, Units.val_one]
    push_cast
    ring
  · exact Subtype.ext ((UdotOver.from_eq_zero_of_not_root C α h _ _ hroot lam _).trans
      (UdotOver.from_eq_zero_of_not_root C α h _ _ hroot lam _).symm)

/-- The anti-automorphism `τ` is injective on the integral form. -/
theorem tau_val_injective (lam mu : X) {x y : Hom C α h lam mu}
    (hxy : Udot.tau C α h lam mu x.1 = Udot.tau C α h lam mu y.1) : x = y := by
  have hx := bar_val_bar C α h mu lam
    ⟨_, AUdotOver.rho_mem C α h (RatFunc ℚ) Udot.indeterminate lam mu x.2⟩
  have hy := bar_val_bar C α h mu lam
    ⟨_, AUdotOver.rho_mem C α h (RatFunc ℚ) Udot.indeterminate lam mu y.2⟩
  have h1 : UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam mu x.1 =
      UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam mu y.1 :=
    hx.symm.trans ((congrArg (Udot.bar C α h mu lam) hxy).trans hy)
  have h2 := congrArg (UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate mu lam) h1
  rw [UdotOver.rho_rho, UdotOver.rho_rho] at h2
  exact Subtype.ext h2

/-- The anti-automorphism `τ` maps the integral form onto itself. -/
theorem tau_val_surjective (lam mu : X) (y : Hom C α h mu lam) :
    ∃ x : Hom C α h lam mu, Udot.tau C α h lam mu x.1 = y.1 := by
  refine ⟨⟨UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate mu lam (Udot.bar C α h mu lam y.1),
    AUdotOver.rho_mem C α h (RatFunc ℚ) Udot.indeterminate mu lam (bar_val_mem C α h mu lam y)⟩,
    ?_⟩
  change Udot.bar C α h mu lam (UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate lam mu
    (UdotOver.rho C α h (RatFunc ℚ) Udot.indeterminate mu lam (Udot.bar C α h mu lam y.1))) = y.1
  exact (congrArg (Udot.bar C α h mu lam) (UdotOver.rho_rho C α h (RatFunc ℚ) Udot.indeterminate
    mu lam (Udot.bar C α h mu lam y.1))).trans (bar_val_bar C α h mu lam y)

end AUdot

end QuantumGroup
