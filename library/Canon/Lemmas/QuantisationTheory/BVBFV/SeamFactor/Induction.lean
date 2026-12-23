/-
Cancelling the pairs at many entries of a contraction along a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LeafBound
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Strip

/-!
# Cancelling the pairs at many entries

Let `U P Q` be a family of functions of two lists, `U [] []` being a contraction, such that
cancelling the pairs at an entry `y` of the first side changes `U P Q` into multiples of `U` with
one more entry in `P` or `Q`, plus the product with a functional of one entry of the first side,
and likewise on the second side.  If `U P Q` vanishes at each order for long `P ++ Q`, then
cancelling the pairs at many entries gives zero at each order.

## Main definitions

* `QuantisationTheory.BVBFV.outerLeft`, `QuantisationTheory.BVBFV.outerRight`: the products.
* `QuantisationTheory.BVBFV.IsReached`: what cancelling can give, with the number of entries.

## Main results

* `QuantisationTheory.BVBFV.IsReached.coeff_eq_zero`
* `QuantisationTheory.BVBFV.coeff_strippedAll_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

universe v w

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {W₁ W₂ : GradedSpace.{v}} {R : Type w} [CommRing R]

section Products

/-- A functional of one entry has the parity `m`. -/
def IsLinearOfParity {V : GradedSpace.{v}} (m : ℤ) (φ : V.Point → R) : Prop :=
  ∀ b x, koszulSign R b (V.degree x.1) * φ x = koszulSign R b m * φ x

/-- The twist of such a functional. -/
theorem IsLinearOfParity.twist_linearPart {V : GradedSpace.{v}} {m : ℤ} {φ : V.Point → R}
    (h : IsLinearOfParity m φ) (b : ℤ) :
    twist b (linearPart φ) = koszulSign R b m • linearPart φ := by
  funext c
  rcases c with _ | ⟨z, _ | ⟨z', c⟩⟩
  · simp [twist, linearPart]
  · simpa [twist, linearPart, GradedSpace.listDegree] using h b z
  · simp [twist, linearPart]

/-- The product with a functional of one entry of the first side. -/
def outerLeft (φ : W₁.Point → R) (w : List W₁.Point → List W₂.Point → R) (a : List W₁.Point)
    (c : List W₂.Point) : R :=
  mul (linearPart φ) (fun a' => w a' c) a

/-- The product with a functional of parity `m` of one entry of the second side. -/
def outerRight (m : ℤ) (ψ : W₂.Point → R) (w : List W₁.Point → List W₂.Point → R)
    (a : List W₁.Point) (c : List W₂.Point) : R :=
  koszulSign R m (W₁.listDegree a) * mul (linearPart ψ) (w a) c

/-- Products on the two sides commute. -/
theorem mul_interchange (u : List W₁.Point → R) (v : List W₂.Point → R)
    (h : List W₁.Point → List W₂.Point → R) (a : List W₁.Point) (c : List W₂.Point) :
    mul v (fun c' => mul u (fun a' => h a' c') a) c = mul u (fun a' => mul v (h a') c) a := by
  simp only [mul]
  induction splits R c with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    ring

/-- Cancelling on the first side commutes with a product on the first side. -/
theorem strippedLeft_outerLeft {S : W₁.Point → W₂.Point → R} {y : W₁.Point} {m : ℤ}
    {φ : W₁.Point → R} (hφ : IsLinearOfParity m φ) (hy : φ y = 0)
    (w : List W₁.Point → List W₂.Point → R) :
    strippedLeft S y (outerLeft φ w) =
      koszulSign R (W₁.degree y.1) m • outerLeft φ (strippedLeft S y w) := by
  funext a c
  have hins : insertion y (linearPart φ) = 0 := funext fun l => by
    rcases l with _ | ⟨x, l⟩ <;> simp [insertion, linearPart, hy]
  have h2 : koszulSign R (W₁.degree y.1) (W₁.listDegree a) *
      mul (linearPart (S y)) (outerLeft φ w a) c = koszulSign R (W₁.degree y.1) m *
        mul (linearPart φ) (fun a' => koszulSign R (W₁.degree y.1) (W₁.listDegree a') *
          mul (linearPart (S y)) (w a') c) a := by
    unfold outerLeft
    rw [mul_interchange]
    have h := congrFun (twist_mul (W₁.degree y.1) (linearPart φ)
      fun a' => mul (linearPart (S y)) (w a') c) a
    rw [hφ.twist_linearPart, _root_.BVBFV.smul_mul'] at h
    exact h
  simp only [strippedLeft, Pi.smul_apply, smul_eq_mul]
  rw [h2, outerLeft, mul_cons, hins, zero_mul', Pi.zero_apply, zero_add, hφ.twist_linearPart,
    _root_.BVBFV.smul_mul', Pi.smul_apply, smul_eq_mul, ← mul_sub]
  refine congrArg _ ?_
  rw [outerLeft, show (fun a' => strippedLeft S y w a' c) =
      insertion y (fun a' => w a' c) + (-1 : R) • fun a' =>
        koszulSign R (W₁.degree y.1) (W₁.listDegree a') * mul (linearPart (S y)) (w a') c from
      funext fun a' => by simp [strippedLeft, insertion, sub_eq_add_neg],
    mul_add', mul_smul', Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul,
    sub_eq_add_neg]

/-- Cancelling on the second side commutes with a product on the first side. -/
theorem strippedRight_outerLeft {S : W₁.Point → W₂.Point → R} (hS : IsParityZero S)
    {z : W₂.Point} {m : ℤ} {φ : W₁.Point → R} (hφ : IsLinearOfParity m φ)
    (w : List W₁.Point → List W₂.Point → R) :
    strippedRight S z (outerLeft φ w) =
      koszulSign R (W₂.degree z.1) m • outerLeft φ (strippedRight S z w) := by
  funext a c
  set g := linearPart fun y => koszulSign R (W₂.degree z.1) (W₁.degree y.1) * S y z with hg
  have hgp : IsLinearOfParity (W₂.degree z.1)
      (fun y => koszulSign R (W₂.degree z.1) (W₁.degree y.1) * S y z) := fun b y => by
    rw [mul_left_comm, ← hS y z b, mul_left_comm]
  have h1 : koszulSign R (W₂.degree z.1) (W₁.listDegree a) * outerLeft φ w a (z :: c) =
      koszulSign R (W₂.degree z.1) m * mul (linearPart φ)
        (fun a' => koszulSign R (W₂.degree z.1) (W₁.listDegree a') * w a' (z :: c)) a := by
    have h := congrFun (twist_mul (W₂.degree z.1) (linearPart φ) fun a' => w a' (z :: c)) a
    rw [hφ.twist_linearPart, _root_.BVBFV.smul_mul'] at h
    exact h
  have h2 : mul g (fun a' => outerLeft φ w a' c) a = koszulSign R (W₂.degree z.1) m *
      mul (linearPart φ) (mul g fun a' => w a' c) a := by
    show mul g (mul (linearPart φ) fun a' => w a' c) a = _
    rw [← mul_assoc', mul_comm_of_twist (hgp.twist_linearPart), hφ.twist_linearPart,
      _root_.BVBFV.smul_mul', _root_.BVBFV.smul_mul', mul_assoc', Pi.smul_apply, smul_eq_mul]
  simp only [strippedRight, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2, ← mul_sub]
  refine congrArg _ ?_
  rw [outerLeft, show (fun a' => strippedRight S z w a' c) =
      (fun a' => koszulSign R (W₂.degree z.1) (W₁.listDegree a') * w a' (z :: c)) +
        (-1 : R) • mul g (fun a' => w a' c) from
      funext fun a' => by simp [strippedRight, hg, sub_eq_add_neg],
    mul_add', mul_smul', Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg]

/-- Cancelling on the first side commutes with a product on the second side. -/
theorem strippedLeft_outerRight {S : W₁.Point → W₂.Point → R} (hS : IsParityZero S)
    {y : W₁.Point} {m : ℤ} {ψ : W₂.Point → R} (hψ : IsLinearOfParity m ψ)
    (w : List W₁.Point → List W₂.Point → R) :
    strippedLeft S y (outerRight m ψ w) =
      koszulSign R (W₁.degree y.1) m • outerRight m ψ (strippedLeft S y w) := by
  funext a c
  have hcomm : mul (linearPart (S y)) (mul (linearPart ψ) (w a)) =
      koszulSign R (W₁.degree y.1) m • mul (linearPart ψ) (mul (linearPart (S y)) (w a)) := by
    rw [← mul_assoc', mul_comm_of_twist (twist_linearPart hS y), hψ.twist_linearPart,
      _root_.BVBFV.smul_mul', _root_.BVBFV.smul_mul', mul_assoc']
  simp only [strippedLeft, outerRight, Pi.smul_apply, smul_eq_mul]
  rw [show outerRight m ψ w a =
      koszulSign R m (W₁.listDegree a) • mul (linearPart ψ) (w a) from rfl,
    mul_smul', hcomm, listDegree_cons, koszulSign_add_right,
    koszulSign_comm m (W₁.degree y.1)]
  rw [show strippedLeft S y w a =
      w (y :: a) + (-(koszulSign R (W₁.degree y.1) (W₁.listDegree a))) •
        mul (linearPart (S y)) (w a) from
      funext fun c' => by simp [strippedLeft, sub_eq_add_neg],
    mul_add', mul_smul']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cancelling on the second side commutes with a product on the second side. -/
theorem strippedRight_outerRight {S : W₁.Point → W₂.Point → R} (hS : IsParityZero S)
    {z : W₂.Point} {m : ℤ} {ψ : W₂.Point → R} (hψ : IsLinearOfParity m ψ) (hz : ψ z = 0)
    (w : List W₁.Point → List W₂.Point → R) :
    strippedRight S z (outerRight m ψ w) =
      koszulSign R (W₂.degree z.1) m • outerRight m ψ (strippedRight S z w) := by
  funext a c
  set g := linearPart fun y => koszulSign R (W₂.degree z.1) (W₁.degree y.1) * S y z with hg
  have hgp : IsLinearOfParity (W₂.degree z.1)
      (fun y => koszulSign R (W₂.degree z.1) (W₁.degree y.1) * S y z) := fun b y => by
    rw [mul_left_comm, ← hS y z b, mul_left_comm]
  have hins : insertion z (linearPart ψ) = 0 := funext fun l => by
    rcases l with _ | ⟨x, l⟩ <;> simp [insertion, linearPart, hz]
  have h1 : mul (linearPart ψ) (w a) (z :: c) = koszulSign R (W₂.degree z.1) m *
      mul (linearPart ψ) (fun c' => w a (z :: c')) c := by
    rw [mul_cons, hins, zero_mul', Pi.zero_apply, zero_add, hψ.twist_linearPart,
      _root_.BVBFV.smul_mul', Pi.smul_apply, smul_eq_mul]
    rfl
  have h2 : mul g (fun a' => outerRight m ψ w a' c) a =
      koszulSign R (W₂.degree z.1) m * koszulSign R m (W₁.listDegree a) *
        mul (linearPart ψ) (fun c' => mul g (fun a' => w a' c') a) c := by
    have h := congrFun (twist_mul m g fun a' => mul (linearPart ψ) (w a') c) a
    rw [hgp.twist_linearPart, _root_.BVBFV.smul_mul', Pi.smul_apply, smul_eq_mul] at h
    change koszulSign R m (W₁.listDegree a) * mul g (fun a' => mul (linearPart ψ) (w a') c) a =
      koszulSign R m (W₂.degree z.1) * mul g (fun a' => outerRight m ψ w a' c) a at h
    rw [mul_interchange, koszulSign_comm (W₂.degree z.1) m, mul_assoc, h, ← mul_assoc,
      koszulSign_mul_self, one_mul]
  simp only [strippedRight, Pi.smul_apply, smul_eq_mul]
  rw [h2, outerRight, h1, outerRight,
    show strippedRight S z w a =
      koszulSign R (W₂.degree z.1) (W₁.listDegree a) • (fun c' => w a (z :: c')) +
        (-1 : R) • fun c' => mul g (fun a' => w a' c') a from
      funext fun c' => by simp [strippedRight, hg, sub_eq_add_neg],
    mul_add', mul_smul', mul_smul']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cancelling on the first side is linear. -/
theorem strippedLeft_add_smul (S : W₁.Point → W₂.Point → R) (y : W₁.Point) (r : R)
    (w w' : List W₁.Point → List W₂.Point → R) :
    strippedLeft S y (r • w + w') = r • strippedLeft S y w + strippedLeft S y w' := by
  funext a c
  simp only [strippedLeft, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add', mul_smul', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cancelling on the second side is linear. -/
theorem strippedRight_add_smul (S : W₁.Point → W₂.Point → R) (z : W₂.Point) (r : R)
    (w w' : List W₁.Point → List W₂.Point → R) :
    strippedRight S z (r • w + w') = r • strippedRight S z w + strippedRight S z w' := by
  funext a c
  simp only [strippedRight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (fun a' => r * w a' c + w' a' c) = r • (fun a' => w a' c) + fun a' => w' a' c from rfl,
    mul_add', mul_smul', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Products

variable (p₁ : W₁.Point → Prop) (p₂ : W₂.Point → Prop)
  (e₁ : W₁.Point → Prop) (e₂ : W₂.Point → Prop)

/-- What cancelling the pairs at `m` entries can make of a member of the family: multiples, sums
and products with functionals of one entry that vanish at the entries `e₁`, `e₂` to be
cancelled. -/
inductive IsReached
    (U : List W₁.Point → List W₂.Point → List W₁.Point → List W₂.Point → R) :
    ℕ → (List W₁.Point → List W₂.Point → R) → Prop
  | zero (m : ℕ) : IsReached U m 0
  | base {P : List W₁.Point} {Q : List W₂.Point} (hP : ∀ x ∈ P, p₁ x) (hQ : ∀ x ∈ Q, p₂ x) :
      IsReached U (P.length + Q.length) (U P Q)
  | add_smul {m : ℕ} (r : R) {w w' : List W₁.Point → List W₂.Point → R} :
      IsReached U m w → IsReached U m w' → IsReached U m (r • w + w')
  | left {m : ℕ} {d : ℤ} {φ : W₁.Point → R} (hd : IsLinearOfParity d φ) (h0 : ∀ y, e₁ y → φ y = 0)
      {w : List W₁.Point → List W₂.Point → R} :
      IsReached U m w → IsReached U (m + 1) (outerLeft φ w)
  | right {m : ℕ} {d : ℤ} {ψ : W₂.Point → R} (hd : IsLinearOfParity d ψ)
      (h0 : ∀ z, e₂ z → ψ z = 0) {w : List W₁.Point → List W₂.Point → R} :
      IsReached U m w → IsReached U (m + 1) (outerRight d ψ w)

variable {p₁ p₂ e₁ e₂}
  {U : List W₁.Point → List W₂.Point → List W₁.Point → List W₂.Point → R}
  {S : W₁.Point → W₂.Point → R}

/-- A multiple of what is reached is reached. -/
theorem IsReached.smul {m : ℕ} {w : List W₁.Point → List W₂.Point → R}
    (h : IsReached p₁ p₂ e₁ e₂ U m w) (r : R) : IsReached p₁ p₂ e₁ e₂ U m (r • w) := by
  simpa using IsReached.add_smul r h (IsReached.zero m)

/-- A sum of what is reached is reached. -/
theorem IsReached.add {m : ℕ} {w w' : List W₁.Point → List W₂.Point → R}
    (h : IsReached p₁ p₂ e₁ e₂ U m w) (h' : IsReached p₁ p₂ e₁ e₂ U m w') :
    IsReached p₁ p₂ e₁ e₂ U m (w + w') := by
  simpa using IsReached.add_smul 1 h h'

/-- **One entry more is cancelled**, given what cancelling does to the family. -/
theorem IsReached.stripped (hS : IsParityZero S)
    (hL : ∀ P Q y, (∀ x ∈ P, p₁ x) → (∀ x ∈ Q, p₂ x) → e₁ y →
      IsReached p₁ p₂ e₁ e₂ U (P.length + Q.length + 1) (strippedLeft S y (U P Q)))
    (hR : ∀ P Q z, (∀ x ∈ P, p₁ x) → (∀ x ∈ Q, p₂ x) → e₂ z →
      IsReached p₁ p₂ e₁ e₂ U (P.length + Q.length + 1) (strippedRight S z (U P Q)))
    {m : ℕ} {w : List W₁.Point → List W₂.Point → R} (h : IsReached p₁ p₂ e₁ e₂ U m w) :
    (∀ y, e₁ y → IsReached p₁ p₂ e₁ e₂ U (m + 1) (strippedLeft S y w)) ∧
      ∀ z, e₂ z → IsReached p₁ p₂ e₁ e₂ U (m + 1) (strippedRight S z w) := by
  induction h with
  | zero m =>
    refine ⟨fun y _ => ?_, fun z _ => ?_⟩
    · rw [show strippedLeft S y (0 : List W₁.Point → List W₂.Point → R) = 0 from by
        funext a c; simp [strippedLeft, mul_zero']]
      exact IsReached.zero _
    · rw [show strippedRight S z (0 : List W₁.Point → List W₂.Point → R) = 0 from by
        funext a c
        simp [strippedRight, show (fun _ : List W₁.Point => (0 : R)) = 0 from rfl, mul_zero']]
      exact IsReached.zero _
  | base hP hQ => exact ⟨fun y hy => hL _ _ y hP hQ hy, fun z hz => hR _ _ z hP hQ hz⟩
  | add_smul r _ _ ih ih' =>
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · rw [strippedLeft_add_smul]
      exact IsReached.add_smul r (ih.1 y hy) (ih'.1 y hy)
    · rw [strippedRight_add_smul]
      exact IsReached.add_smul r (ih.2 z hz) (ih'.2 z hz)
  | left hd h0 _ ih =>
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · rw [strippedLeft_outerLeft hd (h0 y hy)]
      exact (IsReached.left hd h0 (ih.1 y hy)).smul _
    · rw [strippedRight_outerLeft hS hd]
      exact (IsReached.left hd h0 (ih.2 z hz)).smul _
  | right hd h0 _ ih =>
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · rw [strippedLeft_outerRight hS hd]
      exact (IsReached.right hd h0 (ih.1 y hy)).smul _
    · rw [strippedRight_outerRight hS hd (h0 z hz)]
      exact (IsReached.right hd h0 (ih.2 z hz)).smul _

/-- Several entries are cancelled. -/
theorem IsReached.strippedAll (hS : IsParityZero S)
    (hL : ∀ P Q y, (∀ x ∈ P, p₁ x) → (∀ x ∈ Q, p₂ x) → e₁ y →
      IsReached p₁ p₂ e₁ e₂ U (P.length + Q.length + 1) (strippedLeft S y (U P Q)))
    (hR : ∀ P Q z, (∀ x ∈ P, p₁ x) → (∀ x ∈ Q, p₂ x) → e₂ z →
      IsReached p₁ p₂ e₁ e₂ U (P.length + Q.length + 1) (strippedRight S z (U P Q))) :
    ∀ (res : List (W₁.Point ⊕ W₂.Point)), (∀ x ∈ res, Sum.elim e₁ e₂ x) →
      ∀ {m : ℕ} {w : List W₁.Point → List W₂.Point → R}, IsReached p₁ p₂ e₁ e₂ U m w →
        IsReached p₁ p₂ e₁ e₂ U (m + res.length) (strippedAll S res w) := by
  intro res
  induction res with
  | nil => exact fun _ _ _ h => h
  | cons x res ih =>
    intro hres m w h
    have hx := hres x List.mem_cons_self
    have hrest := fun z hz => hres z (List.mem_cons_of_mem _ hz)
    rw [List.length_cons, ← add_assoc, add_right_comm]
    rcases x with y | z
    · exact ih hrest ((h.stripped hS hL hR).1 y hx)
    · exact ih hrest ((h.stripped hS hL hR).2 z hx)

section Vanishing

variable {A : Type w} [CommRing A] {C : ℕ} {f₁ : W₁.Point → ℕ} {f₂ : W₂.Point → ℕ}
  {U : List W₁.Point → List W₂.Point → List W₁.Point → List W₂.Point → PowerSeries A}

/-- A product with a functional of one entry lowers the bound by one. -/
theorem coeff_mul_linearPart_eq_zero {V : GradedSpace.{v}} (φ : V.Point → PowerSeries A)
    (g : List V.Point → PowerSeries A) (K m : ℕ) (l : List V.Point) (f : V.Point → ℕ) (e : ℕ)
    (hg : ∀ (K' : ℕ) (l' : List V.Point), K' ≤ K →
      C * K' + (l'.map f).sum + l'.length + e < m → PowerSeries.coeff K' (g l') = 0)
    (h : C * K + (l.map f).sum + l.length + e < m + 1) :
    PowerSeries.coeff K (mul (linearPart φ) g l) = 0 := by
  rw [mul]
  refine coeff_list_sum_eq_zero (splits (PowerSeries A) l) (fun s => s.2.2)
    (fun s => linearPart φ s.1 * g s.2.1) fun s hs K' hK => ?_
  rcases hs1 : s.1 with _ | ⟨z, _ | ⟨z', t⟩⟩
  · simp [linearPart]
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => mul_eq_zero_of_right _ ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have h1 := sum_map_of_mem_splits f hs
    have h2 := (length_and_degree_of_mem_splits hs).1
    have h3 : C * x.2 ≤ C * K := Nat.mul_le_mul_left _ (by omega)
    rw [hs1] at h1 h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at h1 h2
    exact hg x.2 s.2.1 (by omega) (by omega)
  · simp [linearPart]

/-- **What is reached in many steps vanishes at each order**, if the family does. -/
theorem IsReached.coeff_eq_zero
    (hU : ∀ P Q, (∀ x ∈ P, p₁ x) → (∀ x ∈ Q, p₂ x) → ∀ K a c,
      C * K + (a.map f₁).sum + (c.map f₂).sum < P.length + Q.length →
        PowerSeries.coeff K (U P Q a c) = 0)
    {m : ℕ} {w : List W₁.Point → List W₂.Point → PowerSeries A}
    (h : IsReached p₁ p₂ e₁ e₂ U m w) :
    ∀ K a c, C * K + (a.map f₁).sum + a.length + ((c.map f₂).sum + c.length) < m →
      PowerSeries.coeff K (w a c) = 0 := by
  induction h with
  | zero m => simp
  | base hP hQ => exact fun K a c hlt => hU _ _ hP hQ K a c (by omega)
  | add_smul r _ _ ih ih' =>
    intro K a c hlt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, PowerSeries.coeff_mul,
      ih' K a c hlt, add_zero]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hle : x.2 ≤ K := by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega
    have := Nat.mul_le_mul_left C hle
    rw [ih x.2 a c (by omega), mul_zero]
  | @left m d φ hd h0 w _ ih =>
    intro K a c hlt
    refine coeff_mul_linearPart_eq_zero (C := C) φ _ K m a f₁ ((c.map f₂).sum + c.length)
      (fun K' a' _ h' => ih K' a' c h') hlt
  | @right m d ψ hd h0 w _ ih =>
    intro K a c hlt
    simp only [outerRight, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => mul_eq_zero_of_right _ ?_
    have hle : x.2 ≤ K := by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega
    have := Nat.mul_le_mul_left C hle
    exact coeff_mul_linearPart_eq_zero (C := C) ψ _ x.2 m c f₂ ((a.map f₁).sum + a.length)
      (fun K' c' _ h' => ih K' a c' (by omega)) (by omega)

/-- **Cancelling the pairs at many entries gives zero at each order.** -/
theorem coeff_strippedAll_eq_zero {S : W₁.Point → W₂.Point → PowerSeries A} (hS : IsParityZero S)
    (hL : ∀ P Q y, (∀ x ∈ P, p₁ x) → (∀ x ∈ Q, p₂ x) → e₁ y →
      IsReached p₁ p₂ e₁ e₂ U (P.length + Q.length + 1) (strippedLeft S y (U P Q)))
    (hR : ∀ P Q z, (∀ x ∈ P, p₁ x) → (∀ x ∈ Q, p₂ x) → e₂ z →
      IsReached p₁ p₂ e₁ e₂ U (P.length + Q.length + 1) (strippedRight S z (U P Q)))
    (hU : ∀ P Q, (∀ x ∈ P, p₁ x) → (∀ x ∈ Q, p₂ x) → ∀ K a c,
      C * K + (a.map f₁).sum + (c.map f₂).sum < P.length + Q.length →
        PowerSeries.coeff K (U P Q a c) = 0)
    (res : List (W₁.Point ⊕ W₂.Point)) (hres : ∀ x ∈ res, Sum.elim e₁ e₂ x) (K : ℕ)
    (a : List W₁.Point) (c : List W₂.Point)
    (h : C * K + (a.map f₁).sum + a.length + ((c.map f₂).sum + c.length) < res.length) :
    PowerSeries.coeff K (strippedAll S res (U [] []) a c) = 0 :=
  (IsReached.strippedAll hS hL hR res hres
    (IsReached.base (P := []) (Q := []) (by simp) (by simp))).coeff_eq_zero hU K a c (by simpa using h)

end Vanishing

end QuantisationTheory.BVBFV
