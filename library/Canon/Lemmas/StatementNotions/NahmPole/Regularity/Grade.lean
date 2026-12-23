/-
Polynomials in covariant derivatives, graded by degree and order.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.FrameCalculus

/-!
# Graded expressions in the covariant derivatives

An expression of degree `d` and order `k` is a polynomial, with coefficients smooth up to `y = 0`,
in the `D_l Φ_b` with `|l| ≤ k`, where `D_l Φ_b` has degree `|l| + 1` and every monomial has degree
at most `d`.  Where `D_l Φ = O(y^(-|l|-1))` such an expression is `O(y^(-d))`.

## Main definitions

* `KapustinWitten.StatementNotions.Grade`: the expressions.
* `KapustinWitten.StatementNotions.IsInteriorSystem`: the commutators and the second order equation
  as graded expressions.

## Main results

* `KapustinWitten.StatementNotions.Grade.covDeriv`: a derivative raises degree and order by one.
* `KapustinWitten.StatementNotions.IsInteriorSystem.grade_laplace`: the rough Laplacian of an
  iterated derivative.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {Ω : Set Coord}
  {E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A Φ : Coord → Fin 4 → 𝔸}

/-- An expression of degree at most `d` and order at most `k` in the covariant derivatives of the
components of `Φ`, on the part `y > 0` of `Ω`, with coefficients smooth on `Ω`. -/
inductive Grade (Ω : Set Coord) (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ)
    (A Φ : Coord → Fin 4 → 𝔸) : ℕ → ℕ → (Coord → 𝔸) → Prop
  | field (l : List (Fin 4)) (b : Fin 4) {d k : ℕ} : l.length + 1 ≤ d → l.length ≤ k →
      Grade Ω E₀ A Φ d k (covIter E₀ A l fun z => Φ z b)
  | zero (d k : ℕ) : Grade Ω E₀ A Φ d k fun _ => 0
  | add {d k : ℕ} {f g : Coord → 𝔸} : Grade Ω E₀ A Φ d k f → Grade Ω E₀ A Φ d k g →
      Grade Ω E₀ A Φ d k fun z => f z + g z
  | smul {d k : ℕ} {c : Coord → ℝ} {f : Coord → 𝔸} : ContDiffOn ℝ ∞ c Ω →
      Grade Ω E₀ A Φ d k f → Grade Ω E₀ A Φ d k fun z => c z • f z
  | mul {d₁ d₂ d k : ℕ} {f g : Coord → 𝔸} : Grade Ω E₀ A Φ d₁ k f → Grade Ω E₀ A Φ d₂ k g →
      d₁ + d₂ ≤ d → Grade Ω E₀ A Φ d k fun z => f z * g z
  | congr {d k : ℕ} {f g : Coord → 𝔸} : Grade Ω E₀ A Φ d k f → EqOn f g (Ω ∩ upperPart) →
      Grade Ω E₀ A Φ d k g

/-- The sum of the second covariant derivatives along the frame. -/
def roughLaplace (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A : Coord → Fin 4 → 𝔸)
    (f : Coord → 𝔸) (z : Coord) : 𝔸 :=
  ∑ a, covDeriv E₀ A a (covDeriv E₀ A a f) z

/-- The data in which graded expressions are differentiable: a smooth frame on `Ω` and fields
smooth for `y > 0`. -/
structure IsFrameData (Ω : Set Coord) (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ)
    (A Φ : Coord → Fin 4 → 𝔸) : Prop where
  isOpen : IsOpen Ω
  frame : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) Ω
  connection : ∀ a, ContDiffOn ℝ ∞ (fun z => A z a) (Ω ∩ upperPart)
  higgs : ∀ b, ContDiffOn ℝ ∞ (fun z => Φ z b) (Ω ∩ upperPart)

/-- The data of interior estimates: commutators of covariant derivatives with a curvature of
degree two and order one, and a rough Laplacian of the fields of degree three and order one. -/
structure IsInteriorSystem (Ω : Set Coord) (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ)
    (A Φ : Coord → Fin 4 → 𝔸) : Prop extends IsFrameData Ω E₀ A Φ where
  commutator : ∀ a b, ∃ (C : Fin 4 → Coord → ℝ) (R : Coord → 𝔸),
    (∀ c, ContDiffOn ℝ ∞ (C c) Ω) ∧ Grade Ω E₀ A Φ 2 1 R ∧
    ∀ f : Coord → 𝔸, ContDiffOn ℝ ∞ f (Ω ∩ upperPart) → ∀ z ∈ Ω ∩ upperPart,
      covDeriv E₀ A a (covDeriv E₀ A b f) z = covDeriv E₀ A b (covDeriv E₀ A a f) z +
        (∑ c, C c z • covDeriv E₀ A c f z + (R z * f z - f z * R z))
  laplace : ∀ b, Grade Ω E₀ A Φ 3 1 (roughLaplace E₀ A fun z => Φ z b)

namespace Grade

/-- A larger degree and order. -/
theorem mono {d k : ℕ} {f : Coord → 𝔸} (h : Grade Ω E₀ A Φ d k f) :
    ∀ {d' k' : ℕ}, d ≤ d' → k ≤ k' → Grade Ω E₀ A Φ d' k' f := by
  induction h with
  | field l b h1 h2 => exact fun hd hk => .field l b (h1.trans hd) (h2.trans hk)
  | zero d k => exact fun _ _ => .zero _ _
  | add _ _ i1 i2 => exact fun hd hk => .add (i1 hd hk) (i2 hd hk)
  | smul hc _ ih => exact fun hd hk => .smul hc (ih hd hk)
  | mul _ _ h i1 i2 => exact fun hd hk => .mul (i1 le_rfl hk) (i2 le_rfl hk) (h.trans hd)
  | congr _ e ih => exact fun hd hk => (ih hd hk).congr e

/-- An expression of degree zero vanishes. -/
theorem eq_zero_of_degree {d k : ℕ} {f : Coord → 𝔸} (h : Grade Ω E₀ A Φ d k f) (hd : d = 0) :
    ∀ z ∈ Ω ∩ upperPart, f z = 0 := by
  induction h with
  | field l b h1 h2 => omega
  | zero d k => exact fun _ _ => rfl
  | add _ _ i1 i2 => exact fun z hz => by simp [i1 hd z hz, i2 hd z hz]
  | smul _ _ ih => exact fun z hz => by simp [ih hd z hz]
  | mul _ _ h i1 i2 =>
    subst hd
    exact fun z hz => by simp [i1 (by omega) z hz]
  | congr _ e ih => exact fun z hz => (e hz).symm.trans (ih hd z hz)

/-- A finite sum. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → Coord → 𝔸} {d k : ℕ}
    (h : ∀ i ∈ s, Grade Ω E₀ A Φ d k (f i)) : Grade Ω E₀ A Φ d k fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Grade.zero d k
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A constant multiple. -/
theorem constSmul {d k : ℕ} {f : Coord → 𝔸} (h : Grade Ω E₀ A Φ d k f) (r : ℝ) :
    Grade Ω E₀ A Φ d k fun z => r • f z :=
  h.smul contDiffOn_const

/-- A difference. -/
theorem sub {d k : ℕ} {f g : Coord → 𝔸} (h : Grade Ω E₀ A Φ d k f)
    (h' : Grade Ω E₀ A Φ d k g) : Grade Ω E₀ A Φ d k fun z => f z - g z :=
  (h.add (h'.constSmul (-1))).congr fun z _ => by simp [sub_eq_add_neg]

/-- The commutator of two expressions. -/
theorem bracket {d₁ d₂ d k₁ k₂ k : ℕ} {f g : Coord → 𝔸} (h : Grade Ω E₀ A Φ d₁ k₁ f)
    (h' : Grade Ω E₀ A Φ d₂ k₂ g) (hd : d₁ + d₂ ≤ d) (hk : k₁ ≤ k) (hk' : k₂ ≤ k) :
    Grade Ω E₀ A Φ d k fun z => f z * g z - g z * f z :=
  ((h.mono le_rfl hk).mul (h'.mono le_rfl hk') hd).sub
    ((h'.mono le_rfl hk').mul (h.mono le_rfl hk) (by omega))

variable (hs : IsFrameData Ω E₀ A Φ)
include hs

/-- The expressions are smooth for `y > 0`. -/
theorem contDiffOn {d k : ℕ} {f : Coord → 𝔸} (h : Grade Ω E₀ A Φ d k f) :
    ContDiffOn ℝ ∞ f (Ω ∩ upperPart) := by
  induction h with
  | field l b h1 h2 =>
    exact contDiffOn_covIter (hs.isOpen.inter isOpen_upperPart)
      (fun μ a => (hs.frame μ a).mono inter_subset_left) hs.connection (hs.higgs b) l
  | zero d k => exact contDiffOn_const
  | add _ _ i1 i2 => exact i1.add i2
  | smul hc _ ih => exact (hc.mono inter_subset_left).smul ih
  | mul _ _ _ i1 i2 => exact i1.mul i2
  | congr _ e ih => exact ih.congr fun z hz => (e hz).symm

/-- They are differentiable at the points with `y > 0`. -/
theorem differentiableAt {d k : ℕ} {f : Coord → 𝔸} (h : Grade Ω E₀ A Φ d k f) {z : Coord}
    (hz : z ∈ Ω ∩ upperPart) : DifferentiableAt ℝ f z :=
  ((h.contDiffOn hs).contDiffAt ((hs.isOpen.inter isOpen_upperPart).mem_nhds hz)).differentiableAt
    (by simp)

/-- **A covariant derivative raises degree and order by one.** -/
theorem covDeriv {d k : ℕ} {f : Coord → 𝔸} (h : Grade Ω E₀ A Φ d k f) (a : Fin 4) :
    Grade Ω E₀ A Φ (d + 1) (k + 1) (StatementNotions.covDeriv E₀ A a f) := by
  have hO := hs.isOpen.inter isOpen_upperPart
  induction h with
  | field l b h1 h2 => exact .field (a :: l) b (by simp; omega) (by simp; omega)
  | zero d k =>
    exact (Grade.zero _ _).congr fun z _ => by simp [StatementNotions.covDeriv, frameDeriv]
  | add hf hg i1 i2 =>
    exact (i1.add i2).congr fun z hz =>
      (covDeriv_add (hf.differentiableAt hs hz) (hg.differentiableAt hs hz) a).symm
  | @smul d k c f hc hf ih =>
    have hc' := contDiffOn_frameDeriv hs.isOpen hs.frame hc a
    refine (((hf.mono (Nat.le_succ d) (Nat.le_succ k)).smul hc').add (ih.smul hc)).congr
      fun z hz => ?_
    exact (covDeriv_smul ((hc.contDiffAt (hs.isOpen.mem_nhds hz.1)).differentiableAt (by simp))
      (hf.differentiableAt hs hz) a).symm
  | @mul d₁ d₂ d k f g hf hg h i1 i2 =>
    refine ((i1.mul (hg.mono le_rfl (Nat.le_succ k)) (by omega)).add
      ((hf.mono le_rfl (Nat.le_succ k)).mul i2 (by omega))).congr fun z hz => ?_
    exact (covDeriv_mul (hf.differentiableAt hs hz) (hg.differentiableAt hs hz) a).symm
  | congr _ e ih => exact ih.congr (covDeriv_congr hO e a)

end Grade

namespace IsInteriorSystem

variable (hs : IsInteriorSystem Ω E₀ A Φ)
include hs

/-- The rough Laplacian commutes with a derivative up to graded terms. -/
theorem grade_laplace_covDeriv {d k : ℕ} {f : Coord → 𝔸} (hf : Grade Ω E₀ A Φ d k f)
    (hL : Grade Ω E₀ A Φ (d + 2) (k + 1) (roughLaplace E₀ A f)) (c : Fin 4) :
    Grade Ω E₀ A Φ (d + 3) (k + 2) (roughLaplace E₀ A (covDeriv E₀ A c f)) := by
  have hO := hs.isOpen.inter isOpen_upperPart
  choose C R hC hR he using hs.commutator
  have hD : ∀ a, Grade Ω E₀ A Φ (d + 1) (k + 1) (covDeriv E₀ A a f) := fun a =>
    hf.covDeriv hs.toIsFrameData a
  have hDD : ∀ a b, Grade Ω E₀ A Φ (d + 2) (k + 2) (covDeriv E₀ A a (covDeriv E₀ A b f)) :=
    fun a b => (hD b).covDeriv hs.toIsFrameData a
  have inner : ∀ a, Grade Ω E₀ A Φ (d + 2) (k + 1)
      (fun z => ∑ e, C a c e z • covDeriv E₀ A e f z + (R a c z * f z - f z * R a c z)) := fun a =>
    (Grade.sum _ fun e _ => (((hD e).mono (by omega) le_rfl).smul (hC a c e))).add
      ((hR a c).bracket hf (by omega) (by omega) (by omega))
  have outer : ∀ a, Grade Ω E₀ A Φ (d + 3) (k + 2)
      (fun z => (∑ e, C a c e z • covDeriv E₀ A e (covDeriv E₀ A a f) z +
        (R a c z * covDeriv E₀ A a f z - covDeriv E₀ A a f z * R a c z)) +
        covDeriv E₀ A a
          (fun w => ∑ e, C a c e w • covDeriv E₀ A e f w + (R a c w * f w - f w * R a c w)) z) :=
    fun a => ((Grade.sum _ fun e _ =>
        (((hDD e a).mono (by omega) le_rfl).smul (hC a c e))).add
      ((hR a c).bracket (hD a) (by omega) (by omega) (by omega))).add
        ((inner a).covDeriv hs.toIsFrameData a)
  refine ((hL.covDeriv hs.toIsFrameData c).add
    (Grade.sum Finset.univ fun a _ => outer a)).congr fun z hz => ?_
  have hdiff : ∀ a, DifferentiableAt ℝ (covDeriv E₀ A a (covDeriv E₀ A a f)) z := fun a =>
    (hDD a a).differentiableAt hs.toIsFrameData hz
  show covDeriv E₀ A c (fun w => ∑ a, covDeriv E₀ A a (covDeriv E₀ A a f) w) z + _ =
    ∑ a, covDeriv E₀ A a (covDeriv E₀ A a (covDeriv E₀ A c f)) z
  rw [covDeriv_sum Finset.univ (fun a _ => hdiff a), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [covDeriv_congr hO (fun w hw => he a c f (hf.contDiffOn hs.toIsFrameData) w hw) a hz,
    covDeriv_add ((hDD c a).differentiableAt hs.toIsFrameData hz)
      ((inner a).differentiableAt hs.toIsFrameData hz),
    he a c _ ((hD a).contDiffOn hs.toIsFrameData) z hz]
  abel

/-- **The rough Laplacian of an iterated derivative.** -/
theorem grade_laplace (b : Fin 4) :
    ∀ l : List (Fin 4), Grade Ω E₀ A Φ (l.length + 3) (l.length + 1)
      (roughLaplace E₀ A (covIter E₀ A l fun z => Φ z b))
  | [] => hs.laplace b
  | c :: l => hs.grade_laplace_covDeriv (Grade.field l b le_rfl le_rfl) (grade_laplace b l) c

end IsInteriorSystem

end KapustinWitten.StatementNotions

end
