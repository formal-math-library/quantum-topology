/-
Transition matrices of the spinor bundles on a square-root double.
-/
import Canon.Lemmas.Manifold.SpincFour.Existence.DoubleClifford

/-!
# Transition matrices on a square-root double

Let integral cochains `n` and `n + 2 x` lift the sign of frame lifts over a region containing
`0 ≤ f`, and let `x` vanish where `f < c`.  Over `-δ < t` the double uses the transition matrices
of `n + 2 x`, over `t < -δ / 2` those of `n` with the two spinor bundles exchanged, and between
the two the multiplication with the unit gradient.

## Main results

* `Manifold.SpincStructureFour.Existence.FoldData.doublePlus_mul`,
  `Manifold.SpincStructureFour.Existence.FoldData.doubleMinus_mul`: the cocycle laws.
* `Manifold.SpincStructureFour.Existence.FoldData.doubleClifford_change`: compatibility.
-/

open Bundle Matrix Module Set Function
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour.Existence

open CechDeRham

variable {ι : Type}

/-- The cochain `n + 2 x`. -/
def twist (n x : ι → ι → ι → ℤ) (i j k : ι) : ℤ := n i j k + 2 * x i j k

/-- Products of matrices with smooth entries have smooth entries. -/
theorem contMDiffOn_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {S : Set X} {F G : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : ∀ a b, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => F x a b) S)
    (hG : ∀ a b, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => G x a b) S) (a b : Fin 2) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => (F x * G x) a b) S := by
  have hm : ∀ k, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => F x a k * G x k b) S := fun k =>
    ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff
      (n := ∞)).contMDiff.comp_contMDiffOn
      ((hF a k).prodMk_space (hG k b))
  exact ((hm 0).add (hm 1)).congr fun x _ => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡
    4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M => TangentSpace (𝓡 4)
      x)}
  {o : Orientation (𝓡 4) M} [Fintype ι] {L : FrameLifts g o ι} {ρ : ι → M → ℝ} {W : Set M}
  {n x : ι → ι → ι → ℤ} {f : M → ℝ} {c : ℝ}

section Agreement

variable (hn : IsLift L ρ W n)
  (hx : ∀ i j k p, p ∈ L.baseSet i → p ∈ L.baseSet j → p ∈ L.baseSet k → f p < c → x i j k = 0)
  {p : M} (hp : f p < c)
include hn hx hp

/-- Below the level the twist does not change the logarithms. -/
theorem logTransition_twist {i j : ι} (hi : p ∈ L.baseSet i) (hj : p ∈ L.baseSet j) :
    logTransition ρ (twist n x) i j p = logTransition ρ n i j p := by
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ρ l p = 0
  · simp [hl]
  · simp [twist, hx i j l p hi hj (hn.tsupport_subset l (subset_tsupport _ hl)) hp]

/-- Below the level the twist does not change the positive transition matrices. -/
theorem coordPlus_twist {i j : ι} (hi : p ∈ L.baseSet i) (hj : p ∈ L.baseSet j) :
    Existence.coordPlus L ρ (twist n x) i j p = Existence.coordPlus L ρ n i j p := by
  rw [Existence.coordPlus, Existence.coordPlus, phase, phase,
    logTransition_twist hn hx hp hi hj]

/-- Below the level the twist does not change the negative transition matrices. -/
theorem coordMinus_twist {i j : ι} (hi : p ∈ L.baseSet i) (hj : p ∈ L.baseSet j) :
    Existence.coordMinus L ρ (twist n x) i j p = Existence.coordMinus L ρ n i j p := by
  rw [Existence.coordMinus, Existence.coordMinus, phase, phase,
    logTransition_twist hn hx hp hi hj]

/-- Below the level the twist does not change the connection forms. -/
theorem theta_twist {i : ι} (hi : p ∈ L.baseSet i) :
    theta ρ (twist n x) i p = theta ρ n i p := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [show w = ![w 0] from funext fun k => by fin_cases k; rfl, theta_apply, theta_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : p ∈ tsupport (ρ l)
  · rw [logTransition_twist hn hx hp hi (hn.tsupport_subset l hl)]
  · rw [differential_eq_zero hl]
    simp

end Agreement

namespace FoldData

variable (D : FoldData g f c) (h : RegularZero 4 f) (L)

/-- The open sets: the band with the upper sheet, and the lower sheet. -/
def doubleBase : ι × Bool → Set h.Double
  | (i, false) => D.bandSet h L i
  | (i, true) => h.proj ⁻¹' L.baseSet i ∩ {y | h.height y < -(D.width / 2)}

/-- The Clifford multiplication. -/
def doubleClifford : ι × Bool → (y : h.Double) →
    TangentSpace (𝓡 4) y →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ
  | (i, false) => D.bandClifford h L i
  | (i, true) => mirrorClifford h L i

variable (ρ n x)

/-- The transition matrices of `S⁺`. -/
def doublePlus : ι × Bool → ι × Bool → h.Double → Matrix (Fin 2) (Fin 2) ℂ
  | (i, false), (j, false), y => Existence.coordPlus L ρ (twist n x) i j (h.proj y)
  | (i, false), (j, true), y =>
    Existence.coordPlus L ρ n i j (h.proj y) * (D.foldUnit h L j y)ᴴ
  | (i, true), (j, false), y =>
    D.foldUnit h L i y * Existence.coordPlus L ρ n i j (h.proj y)
  | (i, true), (j, true), y => Existence.coordMinus L ρ n i j (h.proj y)

/-- The transition matrices of `S⁻`. -/
def doubleMinus : ι × Bool → ι × Bool → h.Double → Matrix (Fin 2) (Fin 2) ℂ
  | (i, false), (j, false), y => Existence.coordMinus L ρ (twist n x) i j (h.proj y)
  | (i, false), (j, true), y =>
    -(Existence.coordMinus L ρ n i j (h.proj y) * D.foldUnit h L j y)
  | (i, true), (j, false), y =>
    -((D.foldUnit h L i y)ᴴ * Existence.coordMinus L ρ n i j (h.proj y))
  | (i, true), (j, true), y => Existence.coordPlus L ρ n i j (h.proj y)

/-- The comparison of a frame with that of the band, on the positive side. -/
def conjPlus : ι × Bool → h.Double → Matrix (Fin 2) (Fin 2) ℂ
  | (_, false), _ => 1
  | (i, true), y => D.foldUnit h L i y

/-- The comparison of a frame with that of the band, on the negative side. -/
def conjMinus : ι × Bool → h.Double → Matrix (Fin 2) (Fin 2) ℂ
  | (_, false), _ => 1
  | (i, true), y => -(D.foldUnit h L i y)ᴴ

variable {D h L ρ n x}

omit [Fintype ι] in
/-- The members lie over those of the cover. -/
theorem proj_mem {a : ι × Bool} {y : h.Double} (hy : y ∈ D.doubleBase L h a) :
    h.proj y ∈ L.baseSet a.1 := by
  rcases a with ⟨i, _ | _⟩ <;> exact hy.1

omit [Fintype ι] in
/-- The members are open. -/
theorem isOpen_doubleBase (a : ι × Bool) : IsOpen (D.doubleBase L h a) := by
  rcases a with ⟨i, _ | _⟩
  · exact D.isOpen_bandSet h L i
  · exact ((L.isOpen_baseSet i).preimage h.contMDiff_proj.continuous).inter
      (isOpen_lt h.contMDiff_height.continuous continuous_const)

omit [Fintype ι] in
/-- On two sorts of members one is in the band. -/
theorem abs_lt_of_mixed {a b : ι × Bool} {y : h.Double} (ha : y ∈ D.doubleBase L h a)
    (hb : y ∈ D.doubleBase L h b) (hab : a.2 ≠ b.2) : |h.height y| < D.width := by
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩
  · exact absurd rfl hab
  · have h₁ : -D.width < h.height y := ha.2
    have h₂ : h.height y < -(D.width / 2) := hb.2
    exact abs_lt.2 ⟨h₁, by linarith [D.width_pos]⟩
  · have h₁ : -D.width < h.height y := hb.2
    have h₂ : h.height y < -(D.width / 2) := ha.2
    exact abs_lt.2 ⟨h₁, by linarith [D.width_pos]⟩
  · exact absurd rfl hab

/-- The band lies below the level. -/
theorem lt_level {y : h.Double} (hy : |h.height y| < D.width) : f (h.proj y) < c := by
  rw [← h.height_sq y]
  exact lt_trans (sq_lt_sq' (abs_lt.1 hy).1 (abs_lt.1 hy).2) D.sq_width_lt

omit [IsManifold (𝓡 4) ∞ M] in
/-- The projection lies in the region. -/
theorem proj_nonneg (y : h.Double) : 0 ≤ f (h.proj y) := h.height_sq y ▸ sq_nonneg _

variable (hn : IsLift L ρ W n) (hn' : IsLift L ρ W (twist n x))
  (hW : ∀ p, 0 ≤ f p → p ∈ W)
  (hx : ∀ i j k p, p ∈ L.baseSet i → p ∈ L.baseSet j → p ∈ L.baseSet k → f p < c → x i j k = 0)

section

variable {y : h.Double} {a b : ι × Bool}

/-- The units intertwine the transition matrices. -/
theorem foldUnit_mul_coordPlus {i j : ι} (hij : h.proj y ∈ L.baseSet i ∩ L.baseSet j) :
    D.foldUnit h L i y * Existence.coordPlus L ρ n i j (h.proj y) =
      Existence.coordMinus L ρ n i j (h.proj y) * D.foldUnit h L j y := by
  rw [Existence.coordPlus, Existence.coordMinus, Matrix.mul_smul, Matrix.smul_mul,
    D.foldUnit_change h L hij]

include hn hx

/-- On the band the positive transition matrices are those of `n` between the comparisons. -/
theorem doublePlus_eq (ha : y ∈ D.doubleBase L h a) (hb : y ∈ D.doubleBase L h b)
    (hy : |h.height y| < D.width) :
    D.doublePlus L ρ n x h a b y = D.conjPlus L h a y *
      Existence.coordPlus L ρ n a.1 b.1 (h.proj y) * (D.conjPlus L h b y)ᴴ := by
  have hi := proj_mem ha
  have hj := proj_mem hb
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;>
    simp only [doublePlus, conjPlus, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · exact coordPlus_twist hn hx (lt_level hy) hi hj
  · rw [foldUnit_mul_coordPlus ⟨hi, hj⟩, Matrix.mul_assoc, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.1 (D.foldUnit_mem h L hj hy).1, Matrix.mul_one]

/-- On the band the negative transition matrices are those of `n` between the comparisons. -/
theorem doubleMinus_eq (ha : y ∈ D.doubleBase L h a) (hb : y ∈ D.doubleBase L h b)
    (hy : |h.height y| < D.width) :
    D.doubleMinus L ρ n x h a b y = D.conjMinus L h a y *
      Existence.coordMinus L ρ n a.1 b.1 (h.proj y) * (D.conjMinus L h b y)ᴴ := by
  have hi := proj_mem ha
  have hj := proj_mem hb
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;>
    simp only [doubleMinus, conjMinus, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      conjTranspose_neg, conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  · exact coordMinus_twist hn hx (lt_level hy) hi hj
  · rw [Matrix.mul_assoc, ← foldUnit_mul_coordPlus ⟨hi, hj⟩, ← Matrix.mul_assoc,
      ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.1 (D.foldUnit_mem h L hi hy).1,
      Matrix.one_mul]

omit [Fintype ι] hn hx in
/-- The comparisons are unitary. -/
theorem conj_mem (ha : y ∈ D.doubleBase L h a) (hy : |h.height y| < D.width) :
    D.conjPlus L h a y ∈ unitaryGroup (Fin 2) ℂ ∧
      D.conjMinus L h a y ∈ unitaryGroup (Fin 2) ℂ := by
  rcases a with ⟨i, _ | _⟩
  · exact ⟨one_mem _, one_mem _⟩
  · have hu := (D.foldUnit_mem h L (proj_mem ha) hy).1
    refine ⟨hu, ?_⟩
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [conjMinus, star_eq_conjTranspose, conjTranspose_neg, conjTranspose_conjTranspose,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact Matrix.mem_unitaryGroup_iff.1 hu

include hn'

/-- The positive transition matrices are unitary. -/
theorem doublePlus_mem (ha : y ∈ D.doubleBase L h a) (hb : y ∈ D.doubleBase L h b) :
    D.doublePlus L ρ n x h a b y ∈ unitaryGroup (Fin 2) ℂ := by
  have hi := proj_mem ha
  have hj := proj_mem hb
  by_cases hab : a.2 = b.2
  · rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩
    · exact hn'.coordPlus_mem ⟨hi, hj⟩
    · exact absurd hab (by simp)
    · exact absurd hab (by simp)
    · exact hn.coordMinus_mem ⟨hi, hj⟩
  · have hy := abs_lt_of_mixed ha hb hab
    rw [doublePlus_eq hn hx ha hb hy]
    exact mul_mem (mul_mem (conj_mem ha hy).1 (hn.coordPlus_mem ⟨hi, hj⟩))
      (by simpa [star_eq_conjTranspose] using Unitary.star_mem (conj_mem hb hy).1)

/-- The negative transition matrices are unitary. -/
theorem doubleMinus_mem (ha : y ∈ D.doubleBase L h a) (hb : y ∈ D.doubleBase L h b) :
    D.doubleMinus L ρ n x h a b y ∈ unitaryGroup (Fin 2) ℂ := by
  have hi := proj_mem ha
  have hj := proj_mem hb
  by_cases hab : a.2 = b.2
  · rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩
    · exact hn'.coordMinus_mem ⟨hi, hj⟩
    · exact absurd hab (by simp)
    · exact absurd hab (by simp)
    · exact hn.coordPlus_mem ⟨hi, hj⟩
  · have hy := abs_lt_of_mixed ha hb hab
    rw [doubleMinus_eq hn hx ha hb hy]
    exact mul_mem (mul_mem (conj_mem ha hy).2 (hn.coordMinus_mem ⟨hi, hj⟩))
      (by simpa [star_eq_conjTranspose] using Unitary.star_mem (conj_mem hb hy).2)

include hW

/-- **The cocycle law of `S⁺`.** -/
theorem doublePlus_mul {d : ι × Bool} (ha : y ∈ D.doubleBase L h a) (hb : y ∈ D.doubleBase L h b)
    (hd : y ∈ D.doubleBase L h d) :
    D.doublePlus L ρ n x h a b y * D.doublePlus L ρ n x h b d y =
      D.doublePlus L ρ n x h a d y := by
  have hw := hW _ (proj_nonneg y)
  have hi := proj_mem ha
  have hj := proj_mem hb
  have hk := proj_mem hd
  by_cases hall : a.2 = b.2 ∧ b.2 = d.2
  · rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;> rcases d with ⟨k, _ | _⟩
    · exact hn'.coordPlus_mul hw hi hj hk
    · exact absurd hall (by simp)
    · exact absurd hall (by simp)
    · exact absurd hall (by simp)
    · exact absurd hall (by simp)
    · exact absurd hall (by simp)
    · exact absurd hall (by simp)
    · exact hn.coordMinus_mul hw hi hj hk
  · have hy : |h.height y| < D.width := by
      by_cases hab : a.2 = b.2
      · exact abs_lt_of_mixed hb hd fun he => hall ⟨hab, he⟩
      · exact abs_lt_of_mixed ha hb hab
    have hu := Matrix.mem_unitaryGroup_iff'.1 (conj_mem hb hy).1
    rw [star_eq_conjTranspose] at hu
    rw [doublePlus_eq hn hx ha hb hy, doublePlus_eq hn hx hb hd hy, doublePlus_eq hn hx ha hd hy,
      ← hn.coordPlus_mul hw hi hj hk]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D.conjPlus L h b y)ᴴ (D.conjPlus L h b y), hu, Matrix.one_mul]

/-- **The cocycle law of `S⁻`.** -/
theorem doubleMinus_mul {d : ι × Bool} (ha : y ∈ D.doubleBase L h a)
    (hb : y ∈ D.doubleBase L h b) (hd : y ∈ D.doubleBase L h d) :
    D.doubleMinus L ρ n x h a b y * D.doubleMinus L ρ n x h b d y =
      D.doubleMinus L ρ n x h a d y := by
  have hw := hW _ (proj_nonneg y)
  have hi := proj_mem ha
  have hj := proj_mem hb
  have hk := proj_mem hd
  by_cases hall : a.2 = b.2 ∧ b.2 = d.2
  · rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;> rcases d with ⟨k, _ | _⟩
    · exact hn'.coordMinus_mul hw hi hj hk
    · exact absurd hall (by simp)
    · exact absurd hall (by simp)
    · exact absurd hall (by simp)
    · exact absurd hall (by simp)
    · exact absurd hall (by simp)
    · exact absurd hall (by simp)
    · exact hn.coordPlus_mul hw hi hj hk
  · have hy : |h.height y| < D.width := by
      by_cases hab : a.2 = b.2
      · exact abs_lt_of_mixed hb hd fun he => hall ⟨hab, he⟩
      · exact abs_lt_of_mixed ha hb hab
    have hu := Matrix.mem_unitaryGroup_iff'.1 (conj_mem hb hy).2
    rw [star_eq_conjTranspose] at hu
    rw [doubleMinus_eq hn hx ha hb hy, doubleMinus_eq hn hx hb hd hy,
      doubleMinus_eq hn hx ha hd hy, ← hn.coordMinus_mul hw hi hj hk]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D.conjMinus L h b y)ᴴ (D.conjMinus L h b y), hu, Matrix.one_mul]

omit hn' hW hx in
/-- **Clifford multiplication is compatible.** -/
theorem doubleClifford_change (ha : y ∈ D.doubleBase L h a) (hb : y ∈ D.doubleBase L h b)
    (v : TangentSpace (𝓡 4) y) :
    D.doubleClifford L h a y v * D.doublePlus L ρ n x h a b y =
      D.doubleMinus L ρ n x h a b y * D.doubleClifford L h b y v := by
  have hi := proj_mem ha
  have hj := proj_mem hb
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;>
    simp only [doubleClifford, doublePlus, doubleMinus]
  · exact IsLift.clifford_coordChange ⟨hi, hj⟩ _
  · have hy := abs_lt_of_mixed ha hb (by simp)
    have hb' : h.height y < -(D.width / 2) := hb.2
    have ha' : -D.width < h.height y := ha.2
    have hu := Matrix.mem_unitaryGroup_iff.1 (D.foldUnit_mem h L hj hy).1
    rw [star_eq_conjTranspose] at hu
    rw [← Matrix.mul_assoc,
      show D.bandClifford h L i y v * Existence.coordPlus L ρ n i j (h.proj y) =
        Existence.coordMinus L ρ n i j (h.proj y) * D.bandClifford h L j y v from
      IsLift.clifford_coordChange ⟨hi, hj⟩ _, D.bandClifford_eq h L hj hb'.le ha']
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hu, Matrix.mul_one]
  · have hy := abs_lt_of_mixed ha hb (by simp)
    have ha' : h.height y < -(D.width / 2) := ha.2
    have hb' : -D.width < h.height y := hb.2
    have hu := Matrix.mem_unitaryGroup_iff'.1 (D.foldUnit_mem h L hi hy).1
    rw [star_eq_conjTranspose] at hu
    rw [Matrix.neg_mul, Matrix.mul_assoc (D.foldUnit h L i y)ᴴ,
      show Existence.coordMinus L ρ n i j (h.proj y) * D.bandClifford h L j y v =
        D.bandClifford h L i y v * Existence.coordPlus L ρ n i j (h.proj y) from
      (IsLift.clifford_coordChange ⟨hi, hj⟩ _).symm, D.bandClifford_eq h L hi ha'.le hb']
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  · exact adjoint_intertwines (hn.coordPlus_mem ⟨hi, hj⟩) (hn.coordMinus_mem ⟨hi, hj⟩)
      (IsLift.clifford_coordChange ⟨hi, hj⟩ _)

end

section Smooth

omit [Fintype ι] in
/-- The units are smooth on overlaps of different sorts. -/
theorem contMDiffOn_foldUnit_mixed {d : ι} {a b : ι × Bool} (hd : d = a.1 ∨ d = b.1)
    (hab : a.2 ≠ b.2) (r s : Fin 2) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => D.foldUnit h L d y r s)
      (D.doubleBase L h a ∩ D.doubleBase L h b) := by
  refine (D.contMDiffOn_foldUnit h L d r s).mono fun y hy => ⟨?_, abs_lt_of_mixed hy.1 hy.2 hab⟩
  rcases hd with rfl | rfl
  exacts [proj_mem hy.1, proj_mem hy.2]

include hn hn' in
/-- The transition matrices are smooth. -/
theorem contMDiffOn_double (a b : ι × Bool) (r s : Fin 2) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => D.doublePlus L ρ n x h a b y r s)
        (D.doubleBase L h a ∩ D.doubleBase L h b) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => D.doubleMinus L ρ n x h a b y r s)
        (D.doubleBase L h a ∩ D.doubleBase L h b) := by
  set S := D.doubleBase L h a ∩ D.doubleBase L h b
  have hmap : MapsTo h.proj S (L.baseSet a.1 ∩ L.baseSet b.1) := fun y hy =>
    ⟨proj_mem hy.1, proj_mem hy.2⟩
  have hP : ∀ {m : ι → ι → ι → ℤ} (_ : IsLift L ρ W m) (r s : Fin 2),
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun y => Existence.coordPlus L ρ m a.1 b.1 (h.proj y) r s) S :=
    fun hm r s => (hm.contMDiffOn_coordPlus a.1 b.1 r s).comp h.contMDiff_proj.contMDiffOn hmap
  have hC : ∀ {m : ι → ι → ι → ℤ} (_ : IsLift L ρ W m) (r s : Fin 2),
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun y => Existence.coordMinus L ρ m a.1 b.1 (h.proj y) r s) S :=
    fun hm r s => (hm.contMDiffOn_coordMinus a.1 b.1 r s).comp h.contMDiff_proj.contMDiffOn hmap
  have hstar : ∀ {F : h.Double → Matrix (Fin 2) (Fin 2) ℂ},
      (∀ r s, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => F y r s) S) →
        ∀ r s, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => (F y)ᴴ r s) S := fun hF r s =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp_contMDiffOn (hF s r)
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩
  · exact ⟨hP hn' r s, hC hn' r s⟩
  · have hu := contMDiffOn_foldUnit_mixed (D := D) (h := h) (L := L) (d := j) (a := (i, false))
      (b := (j, true)) (Or.inr rfl) (by simp)
    exact ⟨contMDiffOn_mul_apply (hP hn) (hstar hu) r s,
      (contMDiffOn_mul_apply (hC hn) hu r s).neg⟩
  · have hu := contMDiffOn_foldUnit_mixed (D := D) (h := h) (L := L) (d := i) (a := (i, true))
      (b := (j, false)) (Or.inl rfl) (by simp)
    exact ⟨contMDiffOn_mul_apply hu (hP hn) r s,
      (contMDiffOn_mul_apply (hstar hu) (hC hn) r s).neg⟩
  · exact ⟨hC hn r s, hP hn r s⟩

end Smooth

end FoldData

end Manifold.SpincStructureFour.Existence
