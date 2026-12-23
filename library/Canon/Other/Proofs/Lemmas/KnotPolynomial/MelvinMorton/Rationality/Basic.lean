import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Expansion

/-!
# The crossings of a variable colour in integral powers of `q` and `t`

After a gauge by a height function on the edges the entry of a crossing is a monomial in `Q = A⁴`
and `T = Z⁴` times a Gaussian binomial coefficient and a product of factors `T Q ^ (i - a) - 1`.
The sums of such weights over the labellings with a given label on the cut edge are taken
coefficientwise over growing boxes.

## Main definitions

* `Canon.MelvinMorton.normEntry`: the entry in `Q` and `T`.
* `Canon.MelvinMorton.IsHeight`: a function on the edges that changes by the strands' exchange.
* `Canon.MelvinMorton.SumsTo`: coefficientwise convergence of the sums over boxes.
* `Canon.MelvinMorton.laurentExpansion`: Laurent polynomials in `t` as series in `t - 1`.
-/

noncomputable section

open Finset

namespace Canon.MelvinMorton

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Gaussian binomial coefficient, the polynomial in `Q` with value `C(n, k)` at `Q = 1`. -/
def gaussian (Q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gaussian Q n k + Q ^ (k + 1) * gaussian Q n (k + 1)

/-- The Gaussian coefficient at `k = 0` is one. -/
theorem gaussian_zero_right (Q : R) (n : ℕ) : gaussian Q n 0 = 1 := by cases n <;> rfl

/-- The Gaussian coefficients vanish above the diagonal. -/
theorem gaussian_eq_zero_of_lt (Q : R) : ∀ {n k : ℕ}, n < k → gaussian Q n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [gaussian, gaussian_eq_zero_of_lt Q (by omega), gaussian_eq_zero_of_lt Q (by omega),
      mul_zero, add_zero]

/-- A ring map takes a Gaussian coefficient to the one at the image of `Q`. -/
theorem map_gaussian (φ : R →+* S) (Q : R) : ∀ n k : ℕ,
    φ (gaussian Q n k) = gaussian (φ Q) n k
  | _, 0 => by simp [gaussian_zero_right]
  | 0, _ + 1 => by simp [gaussian]
  | n + 1, k + 1 => by simp [gaussian, map_gaussian φ Q n k, map_gaussian φ Q n (k + 1)]

/-- The absorption identity of the Gaussian binomial coefficients. -/
theorem gaussian_succ_mul (Q : R) : ∀ n k : ℕ,
    gaussian Q n (k + 1) * (Q ^ (k + 1) - 1) = gaussian Q n k * (Q ^ (n - k) - 1)
  | 0, k => by simp [gaussian]
  | n + 1, 0 => by
    have h := gaussian_succ_mul Q n 0
    simp only [gaussian, gaussian_zero_right, Nat.sub_zero, zero_add, pow_one, one_mul] at h ⊢
    linear_combination Q * h
  | n + 1, k + 1 => by
    rcases lt_or_ge n (k + 1) with hn | hn
    · rw [gaussian_eq_zero_of_lt Q (show n + 1 < k + 1 + 1 by omega),
        show n + 1 - (k + 1) = 0 by omega]
      simp
    · have h₁ := gaussian_succ_mul Q n k
      have h₂ := gaussian_succ_mul Q n (k + 1)
      obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      rw [show k + 1 + d - k = d + 1 by omega] at h₁
      rw [show k + 1 + d - (k + 1) = d by omega] at h₂
      rw [gaussian, gaussian, show k + 1 + d + 1 - (k + 1) = d + 1 by omega]
      linear_combination h₁ + Q ^ (k + 1 + 1) * h₂

variable (Q T : Rˣ)

/-- The factor in front of each step down of the lower strand. -/
def stepUnit (pos : Bool) : Rˣ := if pos then T⁻¹ else -1

/-- The power of `Q` in the diagonal part of an entry. -/
def entryPower (pos : Bool) (a b k : ℕ) : ℤ :=
  if pos then b + a * b + ((k + 1).choose 2 : ℕ) else -(b + ((a : ℤ) - k) * (b + k))

/-- The entry from lower `a` and upper `b` to lower `a - k` and upper `b + k`, in `Q` and `T`. -/
def normEntry (pos : Bool) (a b k : ℕ) : R :=
  ((T ^ ((if pos then -1 else 1 : ℤ) * ((a : ℤ) - k)) * Q ^ entryPower pos a b k : Rˣ) : R) *
    gaussian (Q : R) a k *
    ∏ i ∈ range k, (stepUnit T pos : R) * (((T * Q ^ ((i : ℤ) - a) : Rˣ) : R) - 1)

/-- The weight of the labels before and after a crossing, in `Q` and `T`. -/
def normCrossing (pos : Bool) (u l u' l' : ℕ) : R :=
  if l' ≤ l ∧ l' + u' = l + u then normEntry Q T pos l u (l - l') else 0

/-- The weight of a labelling in `Q` and `T`, the cut edge unweighted. -/
def normStateWeight (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ)
    (v₀ : Fin D.numCrossings × Bool) (l : Fin D.numCrossings × Bool → ℕ) : R :=
  D.stateWeight (normCrossing Q T)
    (Function.update (fun v (a : ℕ) => ((Q ^ (s v * a) : Rˣ) : R)) v₀ 1) l

/-- The power of `T` with which the lower strand of a crossing passes on a label. -/
def lowerUnit (pos : Bool) : Rˣ := T ^ (if pos then -1 else 1 : ℤ)

/-- The matrix of the crossings at `Q = 1`: the upper visit passes `1` on, the lower one `t ^ ∓1`
to its successor and `1 - t ^ ∓1` to that of the upper one. -/
def normLeadingMatrix (D : LinkDiagram) :
    Matrix (Fin D.numCrossings × Bool) (Fin D.numCrossings × Bool) R :=
  crossingMatrix D.nextVisit (fun _ => 1) (fun c => (lowerUnit T (D.isPositive c) : R))
    fun c => (stepUnit T (D.isPositive c) : R) * ((T : R) - 1)

variable (D : LinkDiagram)

/-- The two edges leaving a crossing have the heights of those entering it exchanged, and the
heights of the entering ones differ by the sign. -/
def IsHeight (p : Fin D.numCrossings × Bool → ℤ) : Prop :=
  ∀ c, p (D.nextVisit (c, true)) = p (c, false) ∧ p (D.nextVisit (c, false)) = p (c, true) ∧
    p (c, true) - p (c, false) = D.sign c

variable {D}

variable (D) in
/-- The sums of `Φ` over the boxes with label zero on the cut edge tend coefficientwise to `g`. -/
def SumsTo (v₀ : Fin D.numCrossings × Bool)
    (Φ : (Fin D.numCrossings × Bool → ℕ) → PowerSeries R) (g : PowerSeries R) : Prop :=
  ∀ d, ∃ K₀, ∀ K, K₀ ≤ K →
    PowerSeries.coeff d (∑ l ∈ labelBox D v₀ 0 K, Φ l) = PowerSeries.coeff d g

variable {v₀ : Fin D.numCrossings × Bool}
  {Φ Ψ : (Fin D.numCrossings × Bool → ℕ) → PowerSeries R} {f g : PowerSeries R}

/-- The limit of the sums is unique. -/
theorem SumsTo.unique (hf : SumsTo D v₀ Φ f) (hg : SumsTo D v₀ Φ g) : f = g := by
  ext d
  obtain ⟨K₁, h₁⟩ := hf d
  obtain ⟨K₂, h₂⟩ := hg d
  exact (h₁ (max K₁ K₂) (le_max_left _ _)).symm.trans (h₂ (max K₁ K₂) (le_max_right _ _))

/-- The sums of zero tend to zero. -/
theorem sumsTo_zero : SumsTo D v₀ (fun _ => (0 : PowerSeries R)) 0 :=
  fun d => ⟨0, fun K _ => by simp⟩

/-- The limit of a sum is the sum of the limits. -/
theorem SumsTo.add (hf : SumsTo D v₀ Φ f) (hg : SumsTo D v₀ Ψ g) :
    SumsTo D v₀ (fun l => Φ l + Ψ l) (f + g) := fun d => by
  obtain ⟨K₁, h₁⟩ := hf d
  obtain ⟨K₂, h₂⟩ := hg d
  exact ⟨max K₁ K₂, fun K hK => by
    rw [sum_add_distrib, map_add, map_add, h₁ K (le_of_max_le_left hK),
      h₂ K (le_of_max_le_right hK)]⟩

/-- The limit of a finite sum is the sum of the limits. -/
theorem sumsTo_sum {ι : Type*} (t : Finset ι)
    {Φ : ι → (Fin D.numCrossings × Bool → ℕ) → PowerSeries R} {g : ι → PowerSeries R}
    (h : ∀ i ∈ t, SumsTo D v₀ (Φ i) (g i)) :
    SumsTo D v₀ (fun l => ∑ i ∈ t, Φ i l) (∑ i ∈ t, g i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using sumsTo_zero
  | cons i t hi ih =>
    simp only [sum_cons]
    exact (h i (mem_cons_self i t)).add (ih fun j hj => h j (mem_cons_of_mem hj))

/-- A constant factor may be taken out of the limit. -/
theorem SumsTo.const_mul (hf : SumsTo D v₀ Φ f) (c : PowerSeries R) :
    SumsTo D v₀ (fun l => c * Φ l) (c * f) := fun d => by
  choose K₀ h using hf
  refine ⟨(range (d + 1)).sup K₀, fun K hK => ?_⟩
  rw [← mul_sum, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [h p.2 K ((le_sup (f := K₀) (mem_range.2 ?_)).trans hK)]
  rw [mem_antidiagonal] at hp
  omega

/-- The limit depends only on the labellings with zero on the cut edge. -/
theorem SumsTo.congr (hf : SumsTo D v₀ Φ f) (h : ∀ l, l v₀ = 0 → Φ l = Ψ l) :
    SumsTo D v₀ Ψ f := fun d => by
  obtain ⟨K₀, h₀⟩ := hf d
  refine ⟨K₀, fun K hK => ?_⟩
  rw [← sum_congr rfl fun l hl => h l (mem_labelBox.1 hl).2]
  exact h₀ K hK

section Expansion

variable (R) in
/-- The unit `1 + X`. -/
def oneAddXUnit : (PowerSeries R)ˣ where
  val := 1 + PowerSeries.X
  inv := PowerSeries.invOfUnit (1 + PowerSeries.X) 1
  val_inv := PowerSeries.mul_invOfUnit _ _ (by simp)
  inv_val := by rw [mul_comm]; exact PowerSeries.mul_invOfUnit _ _ (by simp)

/-- The value of the unit is `1 + X`. -/
@[simp] theorem val_oneAddXUnit :
    (oneAddXUnit R : PowerSeries R) = 1 + PowerSeries.X := rfl

/-- A ring map keeps the unit `1 + X`. -/
theorem map_oneAddXUnit (φ : R →+* S) :
    Units.map (PowerSeries.map φ).toMonoidHom (oneAddXUnit R) = oneAddXUnit S :=
  Units.ext (by simp)

/-- Over the integers the unit is `oneAddX`. -/
theorem oneAddXUnit_int : oneAddXUnit ℤ = KnotPolynomial.oneAddX := Units.ext rfl

variable (R) in
/-- Laurent polynomials in `t`, expanded in powers of `t - 1`. -/
def laurentExpansion : LaurentPolynomial R →+* PowerSeries R :=
  LaurentPolynomial.eval₂ PowerSeries.C (oneAddXUnit R)

/-- A power of `t` expands to that power of `1 + X`. -/
theorem laurentExpansion_T (m : ℤ) :
    laurentExpansion R (LaurentPolynomial.T m) = ((oneAddXUnit R ^ m : (PowerSeries R)ˣ) :
      PowerSeries R) :=
  LaurentPolynomial.eval₂_T _ _ m

/-- Over the integers the expansion is `qSubOneExpansion`. -/
theorem laurentExpansion_int : laurentExpansion ℤ = KnotPolynomial.qSubOneExpansion := by
  rw [laurentExpansion, KnotPolynomial.qSubOneExpansion, oneAddXUnit_int]
  congr 1
  exact RingHom.ext_int _ _

/-- `1 + s` as a series in `s` and `h`, the outer variable being `h`. -/
def tUnit (R : Type*) [CommRing R] : (PowerSeries (PowerSeries R))ˣ :=
  Units.map (PowerSeries.C (R := PowerSeries R)).toMonoidHom (oneAddXUnit R)

/-- `1 + h` as a series in `s` and `h`, the outer variable being `h`. -/
def qUnit (R : Type*) [CommRing R] : (PowerSeries (PowerSeries R))ˣ :=
  oneAddXUnit (PowerSeries R)

/-- The ratio `r` of a crossing at `q = 1`: `1 - t⁻¹` if positive, `1 - t` if negative. -/
def entryRatio (R : Type*) [CommRing R] (pos : Bool) : PowerSeries R :=
  (stepUnit (oneAddXUnit R) pos : PowerSeries R) * PowerSeries.X

end Expansion

end Canon.MelvinMorton

end
