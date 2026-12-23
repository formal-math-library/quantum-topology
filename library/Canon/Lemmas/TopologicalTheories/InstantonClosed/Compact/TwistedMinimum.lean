/-
The lowest eigenfunction of the Laplacian between two connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.Closed.HessianSymbol
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm

/-!
# The lowest eigenfunction between two connections

For connections `B` and `A` the twisted derivative of a function `g` with values in the
quaternions is `dg + B g - g A`; it vanishes when `g` carries `A` to `B`.  Its square mean has a
minimiser among the functions of square mean one: a minimising sequence is bounded in the first
order, so a subsequence converges, and the limit solves weakly a system of Dirac type for the
function and its derivative, so it is smooth and an eigenfunction of the twisted Laplacian.

* `FarTopology.InstantonClosed.intertwineDeriv`, `FarTopology.InstantonClosed.intertwineCoderiv`:
  the twisted derivative and its formal adjoint.
* `FarTopology.InstantonClosed.systemApply_firstJet`: the system of an eigenfunction.
* `FarTopology.InstantonClosed.exists_intertwine_minimiser`: the minimiser.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory Module InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- A sequence of unit vectors minimising `‖D v‖²` is critical in the limit, and its images are
Cauchy along any subsequence along which it is. -/
theorem exists_minimising_seq {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (D : V →ₗ[ℝ] W) {v : V} (hv : v ≠ 0) :
    ∃ (l : ℝ) (u : ℕ → V), 0 ≤ l ∧ l * ‖v‖ ^ 2 ≤ ‖D v‖ ^ 2 ∧ (∀ n, ‖u n‖ = 1) ∧
      (∀ n, ‖D (u n)‖ ≤ Real.sqrt (l + 1)) ∧
      (∀ w, Tendsto (fun n => ⟪D (u n), D w⟫ - l * ⟪u n, w⟫) atTop (𝓝 0)) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → CauchySeq (u ∘ φ) → CauchySeq fun n => D (u (φ n)) := by
  set S : Set ℝ := (fun w => ‖D w‖ ^ 2) '' {w | ‖w‖ = 1}
  have hbdd : BddBelow S := ⟨0, fun _ ⟨_, _, h⟩ => h ▸ sq_nonneg _⟩
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hne : S.Nonempty := ⟨_, ‖v‖⁻¹ • v, by simp [norm_smul, hv'], rfl⟩
  set l := sInf S
  have hl0 : 0 ≤ l := le_csInf hne fun _ ⟨_, _, h⟩ => h ▸ sq_nonneg _
  have hle : ∀ w, l * ‖w‖ ^ 2 ≤ ‖D w‖ ^ 2 := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hw' : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw
    have h : l ≤ ‖D (‖w‖⁻¹ • w)‖ ^ 2 := csInf_le hbdd ⟨_, by simp [norm_smul, hw'.ne'], rfl⟩
    rw [map_smul, norm_smul, norm_inv, norm_norm, mul_pow, inv_pow] at h
    have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg ‖w‖)
    rwa [mul_comm ((‖w‖ ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h2
  choose u hu1 hul using fun n : ℕ =>
    (show ∃ w, ‖w‖ = 1 ∧ ‖D w‖ ^ 2 < l + 1 / ((n : ℝ) + 1) from by
      obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne
        (lt_add_of_pos_right l (one_div_pos.2 (Nat.cast_add_one_pos n)))
      exact ⟨w, hw, h⟩)
  set Q : V → V → ℝ := fun w w' => ⟪D w, D w'⟫ - l * ⟪w, w'⟫
  have hQself : ∀ w, Q w w = ‖D w‖ ^ 2 - l * ‖w‖ ^ 2 := fun w => by
    simp [Q]
  have hQ0 : Tendsto (fun n => Q (u n) (u n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => by rw [hQself]; linarith [hle (u n)])
      (fun n => by rw [hQself, hu1, one_pow, mul_one]; linarith [hul n])
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hCS : ∀ w w', Q w w' ^ 2 ≤ Q w w * Q w' w' := fun w w' => by
    have h : ∀ t : ℝ, 0 ≤ Q w w * (t * t) + 2 * Q w w' * t + Q w' w' := fun t => by
      have h := hle (t • w + w')
      simp only [← real_inner_self_eq_norm_sq, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm w w',
        real_inner_comm (D w) (D w')] at h
      simp only [Q]
      linarith
    have := discrim_le_zero h
    rw [discrim] at this
    linarith
  refine ⟨l, u, hl0, hle v, hu1, fun n => Real.le_sqrt_of_sq_le ?_, fun w => ?_, fun φ hφ hc => ?_⟩
  · have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (Nat.cast_add_one_pos n)]; simp
    linarith [hul n]
  · refine squeeze_zero_norm (a := fun n => Real.sqrt (Q (u n) (u n) * Q w w))
      (fun n => Real.abs_le_sqrt (hCS (u n) w)) ?_
    simpa using (hQ0.mul_const (Q w w)).sqrt
  · refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc (ε / (2 * (Real.sqrt l + 1))) (by positivity)
    obtain ⟨N', hN'⟩ := eventually_atTop.1 ((hQ0.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds (show (0 : ℝ) < (ε / 4) ^ 2 by positivity)))
    refine ⟨max N N', fun i hi j hj => ?_⟩
    have hd := hN i (le_of_max_le_left hi) j (le_of_max_le_left hj)
    have h1 : Q (u (φ i)) (u (φ i)) < (ε / 4) ^ 2 := hN' i (le_of_max_le_right hi)
    have h2 : Q (u (φ j)) (u (φ j)) < (ε / 4) ^ 2 := hN' j (le_of_max_le_right hj)
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm] at hd
    rw [dist_eq_norm, ← map_sub]
    set d := u (φ i) - u (φ j) with hdd
    have hQd : Q d d ≤ 2 * Q (u (φ i)) (u (φ i)) + 2 * Q (u (φ j)) (u (φ j)) := by
      have h := hle (u (φ i) + u (φ j))
      simp only [Q, d, ← real_inner_self_eq_norm_sq, map_add, map_sub, inner_add_left,
        inner_add_right, inner_sub_left, inner_sub_right] at h ⊢
      linarith
    rw [hQself] at hQd
    have hsl : Real.sqrt l * ‖d‖ ≤ ε / 2 := by
      have hpos : 0 < 2 * (Real.sqrt l + 1) := by positivity
      rw [lt_div_iff₀ hpos] at hd
      nlinarith [norm_nonneg d]
    have hsq : ‖D d‖ ^ 2 < ε ^ 2 := by
      nlinarith [mul_self_le_mul_self (by positivity) hsl, Real.mul_self_sqrt hl0]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The derivative `dg + B g - g A` of a function between two connections. -/
def intertwineDeriv (B A : Form M) (g : M → ℍ[ℝ]) (a : Fin 3) (x : M) : ℍ[ℝ] :=
  e.deriv a g x + (B a x * g x - g x * A a x)

/-- The formal adjoint of the derivative between two connections. -/
def intertwineCoderiv (B A β : Form M) (x : M) : ℍ[ℝ] :=
  -∑ a, (e.deriv a (β a) x + Manifold.frameDivergence e.isFrame a x • β a x +
    (B a x * β a x - β a x * A a x))

/-- A function and its derivatives along the frame, as one vector. -/
def firstJet (g : M → ℍ[ℝ]) : M → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) :=
  pairVec (g, fun a => e.deriv a g)

/-- The coefficient `e_a A_a + div(e_a) A_a + c A_a A_a` of the twisted Laplacian. -/
def squareTerm (A : Form M) (c : ℝ) (a : Fin 3) (x : M) : ℍ[ℝ] :=
  e.deriv a (A a) x + Manifold.frameDivergence e.isFrame a x • A a x + c • (A a x * A a x)

/-- The part of order zero of the system solved by an eigenfunction of the twisted Laplacian and
its derivatives. -/
def eigenOrder (B A : Form M) (l : ℝ) (x : M) :
    PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2
        ![-(∑ a : Fin 3, (Manifold.frameDivergence e.isFrame a x • p a.succ +
            ((B a x * p a.succ - p a.succ * A a x) + (B a x * p a.succ - p a.succ * A a x)) +
            (squareTerm e B 1 a x * p 0 - p 0 * squareTerm e A (-1) a x) -
            (B a x * p 0 * A a x + B a x * p 0 * A a x))) - l • p 0,
          -(∑ k, Manifold.structureFunction e.isFrame (0 + 1) (0 + 2) k x • p k.succ) - p 1,
          -(∑ k, Manifold.structureFunction e.isFrame (1 + 1) (1 + 2) k x • p k.succ) - p 2,
          -(∑ k, Manifold.structureFunction e.isFrame (2 + 1) (2 + 2) k x • p k.succ) - p 3]
      map_add' := fun p q => by
        ext k : 1
        fin_cases k <;>
          · simp [Fin.sum_univ_three, mul_add, add_mul]
            abel
      map_smul' := fun c p => by
        ext k : 1
        fin_cases k <;>
          · simp [Fin.sum_univ_three]
            module }

variable {e} {A B : Form M}

/-- The twisted derivative of a smooth function is smooth. -/
theorem contMDiff_intertwineDeriv (hB : IsConnection B) (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (a : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (intertwineDeriv e B A g a) :=
  (e.contMDiff_deriv a hg).add
    ((Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hB a).1 hg).sub
      (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hg (hA a).1))

/-- The coefficient of the twisted Laplacian is smooth. -/
theorem contMDiff_squareTerm (hA : IsConnection A) (c : ℝ) (a : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (squareTerm e A c a) :=
  ((e.contMDiff_deriv a (hA a).1).add ((contMDiff_finsetSum fun j _ =>
    Manifold.contMDiff_structureFunction e.isFrame j a j).smul (hA a).1)).add
    ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul
      (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hA a).1 (hA a).1))

/-- The part of order zero of the system is smooth. -/
theorem contMDiff_eigenOrder (hB : IsConnection B) (hA : IsConnection A) (l : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞
      (eigenOrder e B A l) := by
  set b := Module.finBasis ℝ (PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]))
  have hsc : ∀ i j k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Manifold.structureFunction e.isFrame i j k) :=
    fun i j k => Manifold.contMDiff_structureFunction e.isFrame i j k
  have hdiv : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Manifold.frameDivergence e.isFrame i) :=
    fun i => contMDiff_finsetSum fun j _ => hsc j i j
  have hl : ∀ {f : M → ℍ[ℝ]} (q : ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f x * q := fun q hf =>
    Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf contMDiff_const
  have hr : ∀ {f : M → ℍ[ℝ]} (q : ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => q * f x := fun q hf =>
    Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) contMDiff_const hf
  have hrow : ∀ (i j : Fin 3) (p : PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) (q : ℍ[ℝ]),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x =>
        -(∑ k, Manifold.structureFunction e.isFrame i j k x • p k.succ) - q := fun i j p q =>
    ((contMDiff_finsetSum fun k _ => (hsc i j k).smul contMDiff_const).neg).sub contMDiff_const
  have hstep : ∀ (a : Fin 3) (p : PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => Manifold.frameDivergence e.isFrame a x • p a.succ +
        ((B a x * p a.succ - p a.succ * A a x) + (B a x * p a.succ - p a.succ * A a x)) +
        (squareTerm e B 1 a x * p 0 - p 0 * squareTerm e A (-1) a x) -
        (B a x * p 0 * A a x + B a x * p 0 * A a x) := fun a p => by
    have h1 := (hl (p a.succ) (hB a).1).sub (hr (p a.succ) (hA a).1)
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => B a x * p 0 * A a x :=
      Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hl (p 0) (hB a).1) (hA a).1
    exact ((((hdiv a).smul contMDiff_const).add (h1.add h1)).add
      ((hl (p 0) (contMDiff_squareTerm hB 1 a)).sub
        (hr (p 0) (contMDiff_squareTerm hA (-1) a)))).sub (h2.add h2)
  have htop : ∀ p : PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x =>
      -(∑ a : Fin 3, (Manifold.frameDivergence e.isFrame a x • p a.succ +
        ((B a x * p a.succ - p a.succ * A a x) + (B a x * p a.succ - p a.succ * A a x)) +
        (squareTerm e B 1 a x * p 0 - p 0 * squareTerm e A (-1) a x) -
        (B a x * p 0 * A a x + B a x * p 0 * A a x))) - l • p 0 := fun p =>
    ((contMDiff_finsetSum fun a _ => hstep a p).neg).sub contMDiff_const
  have hcol : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞
      fun x => eigenOrder e B A l x p := fun p => by
    refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
      (Fin 4 → ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])).contMDiff.comp
        (contMDiff_pi_space.2 fun k => ?_)
    fin_cases k
    · exact htop p
    · exact hrow _ _ p _
    · exact hrow _ _ p _
    · exact hrow _ _ p _
  have hY : ∀ x, eigenOrder e B A l x = ∑ k, (LinearMap.toContinuousLinearMap (b.coord k)).smulRight
      (eigenOrder e B A l x (b k)) := fun x => ContinuousLinearMap.ext fun p => by
    conv_lhs => rw [← b.sum_repr p, map_sum]
    simp only [map_smul, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  rw [funext hY]
  exact contMDiff_finsetSum fun k _ => ((ContinuousLinearMap.smulRightL ℝ _ _)
    (LinearMap.toContinuousLinearMap (b.coord k))).contMDiff.comp (hcol (b k))

/-- The first jet of a smooth function is smooth. -/
theorem contMDiff_firstJet {g : M → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞ (firstJet e g) :=
  contMDiff_pairVec (u := (g, fun a => e.deriv a g)) hg fun a => e.contMDiff_deriv a hg

/-- The twisted Laplacian, written out. -/
theorem intertwineCoderiv_intertwineDeriv (hB : IsConnection B) (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (x : M) :
    intertwineCoderiv e B A (intertwineDeriv e B A g) x =
      -∑ a, (e.deriv a (e.deriv a g) x +
        (Manifold.frameDivergence e.isFrame a x • e.deriv a g x +
          ((B a x * e.deriv a g x - e.deriv a g x * A a x) +
            (B a x * e.deriv a g x - e.deriv a g x * A a x)) +
          (squareTerm e B 1 a x * g x - g x * squareTerm e A (-1) a x) -
          (B a x * g x * A a x + B a x * g x * A a x))) := by
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x := hg.mdifferentiableAt (by simp)
  have hdiff : ∀ {F : Form M}, IsConnection F → ∀ a,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (F a) x := fun hF a =>
    (hF a).1.mdifferentiableAt (by simp)
  rw [intertwineCoderiv]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  have hBg := Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hB a).1 hg
  have hgA := Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hg (hA a).1
  simp only [ContinuousLinearMap.mul_apply'] at hBg hgA
  have h1 : e.deriv a (intertwineDeriv e B A g a) x = e.deriv a (e.deriv a g) x +
      e.deriv a (fun y => B a y * g y - g y * A a y) x :=
    e.deriv_fun_add a ((e.contMDiff_deriv a hg).mdifferentiableAt (by simp))
      ((hBg.sub hgA).mdifferentiableAt (by simp))
  have h2 : e.deriv a (fun y => B a y * g y - g y * A a y) x +
      e.deriv a (fun y => g y * A a y) x = e.deriv a (fun y => B a y * g y) x := by
    have h := e.deriv_fun_add a (x := x) ((hBg.sub hgA).mdifferentiableAt (by simp))
      (hgA.mdifferentiableAt (by simp))
    rw [funext fun y => sub_add_cancel (B a y * g y) (g y * A a y)] at h
    exact h.symm
  rw [h1, eq_sub_of_add_eq h2, e.deriv_fun_mul a (hdiff hB a) hgd,
    e.deriv_fun_mul a hgd (hdiff hA a), intertwineDeriv, squareTerm, squareTerm]
  simp only [smul_add, smul_sub, mul_add, add_mul, mul_sub, sub_mul, one_smul, neg_smul,
    smul_mul_assoc, mul_smul_comm, mul_assoc, mul_neg]
  abel

/-- **The system of the first jet**: it is the defect of the eigenfunction equation. -/
theorem systemApply_firstJet (hB : IsConnection B) (hA : IsConnection A) (l : ℝ) {g : M → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    systemApply hessianSymbol (eigenOrder e B A l) e.toFun (firstJet e g) =
      pairVec (fun x => intertwineCoderiv e B A (intertwineDeriv e B A g) x - l • g x, 0) := by
  funext x
  have hcomm : ∀ i j, e.deriv i (e.deriv j g) x - e.deriv j (e.deriv i g) x =
      ∑ k, Manifold.structureFunction e.isFrame i j k x • e.deriv k g x := fun i j =>
    Manifold.frameDeriv_frameDeriv_sub e.isFrame i j hg x
  simp only [systemApply, firstJet, frameDeriv_pairVec e (u := (g, fun a => e.deriv a g)) hg
    (fun a => e.contMDiff_deriv a hg)]
  ext k : 1
  fin_cases k
  · simp [eigenOrder, hessianSymbol, pairVec, intertwineCoderiv_intertwineDeriv hB hA hg x,
      Fin.sum_univ_three]
    abel
  all_goals
    simp [eigenOrder, hessianSymbol, pairVec, Fin.sum_univ_three]
  · have h := hcomm 1 2
    simp [Fin.sum_univ_three] at h
    linear_combination (norm := abel) h
  · have h := hcomm 2 0
    simp [Fin.sum_univ_three] at h
    linear_combination (norm := abel) h
  · have h := hcomm 0 1
    simp [Fin.sum_univ_three] at h
    linear_combination (norm := abel) h

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Multiplication by an imaginary quaternion from the left is skew. -/
theorem inner_mul_left_of_re {p : ℍ[ℝ]} (hp : p.re = 0) (q r : ℍ[ℝ]) :
    ⟪p * q, r⟫ = -⟪q, p * r⟫ := by
  simp [Quaternion.inner_def, hp]
  ring

/-- Multiplication by an imaginary quaternion from the right is skew. -/
theorem inner_mul_right_of_re {p : ℍ[ℝ]} (hp : p.re = 0) (q r : ℍ[ℝ]) :
    ⟪q * p, r⟫ = -⟪q, r * p⟫ := by
  simp [Quaternion.inner_def, hp]
  ring

/-- **Adjointness** of the twisted derivative and its formal adjoint. -/
theorem integral_inner_intertwineDeriv (hB : IsConnection B) (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) {β : Form M}
    (hβ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (β a)) :
    ∫ x, ∑ a, ⟪intertwineDeriv e B A g a x, β a x⟫ ∂Manifold.frameVolume e.toFun =
      ∫ x, ⟪g x, intertwineCoderiv e B A β x⟫ ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiv : ∀ i, Continuous (Manifold.frameDivergence e.isFrame i) := fun i =>
    (contMDiff_finsetSum fun j _ =>
      Manifold.contMDiff_structureFunction e.isFrame j i j).continuous (n := ∞)
  have hc1 : ∀ a, Continuous fun x => ⟪e.deriv a g x, β a x⟫ := fun a =>
    (e.contMDiff_deriv a hg).continuous.inner (hβ a).continuous
  have hc2 : ∀ a, Continuous fun x => ⟪B a x * g x - g x * A a x, β a x⟫ := fun a =>
    (((hB a).1.continuous.mul hg.continuous).sub
      (hg.continuous.mul (hA a).1.continuous)).inner (hβ a).continuous
  have hc3 : ∀ a, Continuous fun x =>
      ⟪g x, e.deriv a (β a) x + Manifold.frameDivergence e.isFrame a x • β a x⟫ := fun a =>
    hg.continuous.inner ((e.contMDiff_deriv a (hβ a)).continuous.add
      ((hdiv a).smul (hβ a).continuous))
  have hc4 : ∀ a, Continuous fun x => ⟪g x, B a x * β a x - β a x * A a x⟫ := fun a =>
    hg.continuous.inner (((hB a).1.continuous.mul (hβ a).continuous).sub
      ((hβ a).continuous.mul (hA a).1.continuous))
  have hp : ∀ a, ∫ x, ⟪e.deriv a g x, β a x⟫ ∂Manifold.frameVolume e.toFun =
      -∫ x, ⟪g x, e.deriv a (β a) x + Manifold.frameDivergence e.isFrame a x • β a x⟫
        ∂Manifold.frameVolume e.toFun := fun a =>
    Manifold.FrameDiracType.integral_inner_frameDeriv e.isFrame a hg (hβ a)
      (HasCompactSupport.of_compactSpace _)
  have hlhs : (fun x => ∑ a, ⟪intertwineDeriv e B A g a x, β a x⟫) =
      fun x => ∑ a, (⟪e.deriv a g x, β a x⟫ + ⟪B a x * g x - g x * A a x, β a x⟫) := by
    simp only [intertwineDeriv, inner_add_left]
  have hrhs : (fun x => ⟪g x, intertwineCoderiv e B A β x⟫) =
      fun x => ∑ a, (-⟪g x, e.deriv a (β a) x + Manifold.frameDivergence e.isFrame a x • β a x⟫ +
        -⟪g x, B a x * β a x - β a x * A a x⟫) := by
    funext x
    simp only [intertwineCoderiv, inner_neg_right, inner_sum, ← Finset.sum_neg_distrib,
      inner_add_right, neg_add]
  rw [hlhs, hrhs, integral_finsetSum _ fun a _ => hint ((hc1 a).fun_add (hc2 a)),
    integral_finsetSum _ fun a _ => hint ((hc3 a).fun_neg.fun_add (hc4 a).fun_neg)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_add (hint (hc1 a)) (hint (hc2 a)), integral_add (hint (hc3 a).fun_neg)
    (hint (hc4 a).fun_neg), hp a, integral_neg, integral_neg]
  rw [← integral_neg (fun x => ⟪g x, B a x * β a x - β a x * A a x⟫)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [inner_sub_left, inner_mul_left_of_re ((hB a).2 x), inner_mul_right_of_re ((hA a).2 x),
    inner_sub_right]
  ring

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The pointwise adjoint of a smooth field of linear maps is smooth. -/
theorem contMDiff_adjoint_comp {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] {Y : M → P →L[ℝ] P}
    (hY : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Y) :
    ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ fun x => ContinuousLinearMap.adjoint (Y x) := by
  let Aj : (P →L[ℝ] P) →ₗ[ℝ] (P →L[ℝ] P) :=
    { toFun := fun L => ContinuousLinearMap.adjoint L
      map_add' := fun L L' => map_add _ L L'
      map_smul' := fun c L => by simp }
  exact Aj.toContinuousLinearMap.contMDiff.comp hY

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A smooth multiple of a fixed vector is smooth. -/
theorem contMDiff_smul_vector {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (c : P)
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ fun x => f x • c :=
  hf.smul contMDiff_const

/-- The formal adjoint part of order zero of a system with the symbol of the Hessian. -/
def adjointOrder (e : OrientedFrame o)
    (Y : M → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) (x : M) :
    PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) :=
  ContinuousLinearMap.adjoint (Y x) +
    ∑ i, Manifold.frameDivergence e.isFrame i x • hessianSymbol i

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The adjoint part of order zero is smooth. -/
theorem contMDiff_adjointOrder
    {Y : M → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])}
    (hY : ContMDiff (𝓡 3)
      𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞ Y) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞
      (adjointOrder e Y) := by
  have h1 := contMDiff_adjoint_comp hY
  exact h1.add (contMDiff_finsetSum fun i _ => contMDiff_smul_vector (hessianSymbol i)
    (contMDiff_finsetSum fun j _ => Manifold.contMDiff_structureFunction e.isFrame j i j))

/-- The adjoint part of order zero gives the formal adjoint. -/
theorem integral_inner_systemApply_adjointOrder
    {Y : M → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])}
    (hY : ContMDiff (𝓡 3)
      𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞ Y)
    {p v : M → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])}
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞ p)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞ v) :
    ∫ x, ⟪p x, systemApply hessianSymbol (adjointOrder e Y) e.toFun v x⟫
        ∂Manifold.frameVolume e.toFun =
      ∫ x, ⟪systemApply hessianSymbol Y e.toFun p x, v x⟫ ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiv : ∀ i, Continuous (Manifold.frameDivergence e.isFrame i) := fun i =>
    (contMDiff_finsetSum fun j _ =>
      Manifold.contMDiff_structureFunction e.isFrame j i j).continuous (n := ∞)
  have hdp := fun i => (contMDiff_frameDeriv' e.isFrame i hp).continuous
  have hdv := fun i => (contMDiff_frameDeriv' e.isFrame i hv).continuous
  have hL : ∀ i, Continuous fun x => ⟪p x, hessianSymbol i (Manifold.frameDeriv e.toFun i v x +
      Manifold.frameDivergence e.isFrame i x • v x)⟫ := fun i => hp.continuous.inner
    ((hessianSymbol i).continuous.comp ((hdv i).add ((hdiv i).smul hv.continuous)))
  have hR : ∀ i, Continuous fun x => ⟪hessianSymbol i (Manifold.frameDeriv e.toFun i p x), v x⟫ :=
    fun i => ((hessianSymbol i).continuous.comp (hdp i)).inner hv.continuous
  have hY' : Continuous fun x => ⟪Y x (p x), v x⟫ :=
    (hY.continuous.clm_apply hp.continuous).inner hv.continuous
  have h1 : ∀ i, ∫ x, ⟪hessianSymbol i (Manifold.frameDeriv e.toFun i p x), v x⟫
      ∂Manifold.frameVolume e.toFun =
      ∫ x, ⟪p x, hessianSymbol i (Manifold.frameDeriv e.toFun i v x +
        Manifold.frameDivergence e.isFrame i x • v x)⟫ ∂Manifold.frameVolume e.toFun := fun i => by
    have hσv : ∀ x, Manifold.frameDeriv e.toFun i (fun y => hessianSymbol i (v y)) x =
        hessianSymbol i (Manifold.frameDeriv e.toFun i v x) := fun x =>
      Manifold.frameDeriv_clm_apply e.toFun i (hessianSymbol i) (hv.mdifferentiableAt (by simp))
    simp only [inner_hessianSymbol, integral_neg]
    rw [Manifold.FrameDiracType.integral_inner_frameDeriv (v := fun x => hessianSymbol i (v x))
      e.isFrame i hp ((hessianSymbol i).contMDiff.comp hv) (HasCompactSupport.of_compactSpace _),
      neg_neg]
    simp only [hσv, map_add, map_smul]
  have hlhs : ∀ x, ⟪p x, systemApply hessianSymbol (adjointOrder e Y) e.toFun v x⟫ =
      (∑ i, ⟪p x, hessianSymbol i (Manifold.frameDeriv e.toFun i v x +
        Manifold.frameDivergence e.isFrame i x • v x)⟫) + ⟪Y x (p x), v x⟫ := fun x => by
    simp only [systemApply, adjointOrder, add_apply, _root_.sum_apply,
      _root_.smul_apply, inner_add_right, inner_sum, map_add, map_smul,
      ContinuousLinearMap.adjoint_inner_right, Finset.sum_add_distrib]
    ring
  simp only [hlhs]
  simp only [systemApply, inner_add_left, sum_inner]
  rw [integral_add (hint (continuous_finsetSum _ fun i _ => hL i)) (hint hY'),
    integral_add (hint (continuous_finsetSum _ fun i _ => hR i)) (hint hY'),
    integral_finsetSum _ fun i _ => hint (hL i), integral_finsetSum _ fun i _ => hint (hR i)]
  simp only [h1]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The twisted derivative is additive. -/
theorem intertwineDeriv_add {g g' : M → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g') :
    intertwineDeriv e B A (g + g') = intertwineDeriv e B A g + intertwineDeriv e B A g' := by
  funext a x
  have h : e.deriv a (g + g') x = e.deriv a g x + e.deriv a g' x :=
    e.deriv_fun_add a (hg.mdifferentiableAt (by simp)) (hg'.mdifferentiableAt (by simp))
  simp only [intertwineDeriv, Pi.add_apply, h, mul_add, add_mul]
  abel

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The twisted derivative is homogeneous. -/
theorem intertwineDeriv_smul (c : ℝ) {g : M → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    intertwineDeriv e B A (c • g) = c • intertwineDeriv e B A g := by
  funext a x
  simp only [intertwineDeriv, Pi.smul_apply,
    e.deriv_const_smul a c (hg.mdifferentiableAt (x := x) (by simp)), mul_smul_comm,
    smul_mul_assoc, ← smul_sub, ← smul_add]

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The square of the norm of a product difference with bounded factors. -/
theorem norm_sq_mul_sub_mul_le {p q v : ℍ[ℝ]} {R : ℝ} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    ‖p * v - v * q‖ ^ 2 ≤ 4 * R ^ 2 * ‖v‖ ^ 2 := by
  have h : ‖p * v - v * q‖ ≤ 2 * R * ‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [norm_nonneg v]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The components of a first jet. -/
theorem firstJet_apply (g : M → ℍ[ℝ]) (x : M) :
    firstJet e g x 0 = g x ∧ ∀ a : Fin 3, firstJet e g x a.succ = e.deriv a g x :=
  ⟨by simp [firstJet, pairVec], fun a => by fin_cases a <;> simp [firstJet, pairVec]⟩

/-- The twisted derivative on the smooth fields. -/
def intertwineGradient (hB : IsConnection B) (hA : IsConnection A) :
    FrameFields e.isFrame ℍ[ℝ] →ₗ[ℝ] FrameFields e.isFrame (PiLp 2 (fun _ : Fin 3 => ℍ[ℝ])) where
  toFun u := FrameFields.mk e.isFrame (fun x => WithLp.toLp 2 fun a => intertwineDeriv e B A ⇑u a x)
    (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm :
      (Fin 3 → ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 3 => ℍ[ℝ])).contMDiff.comp
        (contMDiff_pi_space.2 fun a => contMDiff_intertwineDeriv hB hA u.contMDiff a))
  map_add' u v := FrameFields.ext' <| funext fun x => by
    ext a : 1
    exact congrFun (congrFun (intertwineDeriv_add u.contMDiff v.contMDiff) a) x
  map_smul' c u := FrameFields.ext' <| funext fun x => by
    ext a : 1
    exact congrFun (congrFun (intertwineDeriv_smul c u.contMDiff) a) x

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The values of the twisted derivative of a field. -/
@[simp]
theorem intertwineGradient_apply (hB : IsConnection B) (hA : IsConnection A)
    (u : FrameFields e.isFrame ℍ[ℝ]) (x : M) (a : Fin 3) :
    intertwineGradient hB hA u x a = intertwineDeriv e B A ⇑u a x := rfl

omit [T2Space M] in
/-- The inner product of two twisted derivatives. -/
theorem inner_intertwineGradient (hB : IsConnection B) (hA : IsConnection A)
    (u w : FrameFields e.isFrame ℍ[ℝ]) :
    ⟪intertwineGradient hB hA u, intertwineGradient hB hA w⟫ = ∫ x, ∑ a,
      ⟪intertwineDeriv e B A ⇑u a x, intertwineDeriv e B A ⇑w a x⟫
        ∂Manifold.frameVolume e.toFun := by
  simp [FrameFields.inner_def, PiLp.inner_apply]

/-- The first jets on the smooth fields. -/
def firstJetFields : FrameFields e.isFrame ℍ[ℝ] →ₗ[ℝ]
    FrameFields e.isFrame (PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) where
  toFun w := FrameFields.mk e.isFrame (firstJet e ⇑w) (contMDiff_firstJet w.contMDiff)
  map_add' w v := FrameFields.ext' <| funext fun x => by
    have hd : ∀ a, e.deriv a (⇑w + ⇑v) x = e.deriv a ⇑w x + e.deriv a ⇑v x := fun a =>
      e.deriv_fun_add a (w.contMDiff.mdifferentiableAt (by simp))
        (v.contMDiff.mdifferentiableAt (by simp))
    ext k : 1
    fin_cases k <;> simp [firstJet, pairVec, hd]
  map_smul' c w := FrameFields.ext' <| funext fun x => by
    have hd : ∀ a, e.deriv a (c • ⇑w) x = c • e.deriv a ⇑w x := fun a =>
      e.deriv_const_smul a c (w.contMDiff.mdifferentiableAt (by simp))
    ext k : 1
    fin_cases k <;> simp [firstJet, pairVec, hd]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The field of a first jet is the first jet. -/
@[simp]
theorem coe_firstJetFields (w : FrameFields e.isFrame ℍ[ℝ]) :
    ⇑(firstJetFields w) = firstJet e ⇑w := rfl

omit [T2Space M] in
/-- The first jet is bounded by the twisted derivative and the function. -/
theorem exists_norm_firstJetFields_le (hB : IsConnection B) (hA : IsConnection A) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : FrameFields e.isFrame ℍ[ℝ],
      ‖firstJetFields w‖ ^ 2 ≤ 2 * ‖intertwineGradient hB hA w‖ ^ 2 + K * ‖w‖ ^ 2 := by
  obtain ⟨RA, hRA, hAR⟩ := hA.exists_norm_le
  obtain ⟨RB, hRB, hBR⟩ := hB.exists_norm_le
  refine ⟨2 + 24 * (RA + RB) ^ 2, by positivity, fun w => ?_⟩
  set K : ℝ := 2 + 24 * (RA + RB) ^ 2
  simp only [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((FrameFields.integrable_inner _ _).const_mul 2)
      ((FrameFields.integrable_inner w w).const_mul K)]
  refine integral_mono (FrameFields.integrable_inner _ _)
    (((FrameFields.integrable_inner _ _).const_mul 2).add
      ((FrameFields.integrable_inner w w).const_mul K)) fun x => ?_
  simp only [real_inner_self_eq_norm_sq, intertwineGradient_apply, coe_firstJetFields,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3),
    (firstJet_apply (e := e) ⇑w x).1, (firstJet_apply (e := e) ⇑w x).2]
  have h : ∀ a, ‖e.deriv a ⇑w x‖ ^ 2 ≤ 2 * ‖intertwineDeriv e B A ⇑w a x‖ ^ 2 +
      8 * (RA + RB) ^ 2 * ‖w x‖ ^ 2 := fun a => by
    have h1 := norm_sq_mul_sub_mul_le (v := w x) ((hBR a x).trans (by linarith : RB ≤ RA + RB))
      ((hAR a x).trans (by linarith : RA ≤ RA + RB))
    have h2 : ‖e.deriv a ⇑w x‖ ≤
        ‖intertwineDeriv e B A ⇑w a x‖ + ‖B a x * w x - w x * A a x‖ :=
      le_trans (le_of_eq (by simp [intertwineDeriv])) (norm_sub_le _ _)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2, sq_nonneg
      (‖intertwineDeriv e B A ⇑w a x‖ - ‖B a x * w x - w x * A a x‖)]
  simp only [Fin.sum_univ_three, K]
  nlinarith [h 0, h 1, h 2, sq_nonneg ‖w x‖]

omit [T2Space M] in
/-- The first jet bounds the function and its first order. -/
theorem jetNorm_one_le_firstJetFields (w : FrameFields e.isFrame ℍ[ℝ]) :
    ‖w‖ ≤ ‖firstJetFields w‖ ∧ jetNorm e.toFun 1 ⇑w ≤ ‖w‖ + 3 * ‖firstJetFields w‖ := by
  have h : ∀ (f : M → ℍ[ℝ]) (k : Fin 4), (∀ x, f x = firstJet e ⇑w x k) →
      meanNorm e.toFun f ≤ ‖firstJetFields w‖ := fun f k hf => by
    rw [FrameFields.norm_eq, coe_firstJetFields, ← one_mul (meanNorm e.toFun (firstJet e ⇑w))]
    refine meanNorm_le_mul e.isFrame (contMDiff_firstJet w.contMDiff).continuous zero_le_one
      fun x => ?_
    rw [one_mul, hf]
    exact PiLp.norm_apply_le (firstJet e ⇑w x) k
  refine ⟨(FrameFields.norm_eq w).le.trans (h _ 0 fun x => ((firstJet_apply _ x).1).symm), ?_⟩
  show meanNorm e.toFun ⇑w + _ ≤ _
  refine add_le_add (FrameFields.norm_eq w).ge ((Finset.sum_le_sum fun a _ =>
    h (e.deriv a ⇑w) a.succ fun x => ((firstJet_apply _ x).2 a).symm).trans_eq (by simp))

/-- A system with the symbol of the Hessian on the fields. -/
def systemFields {Y : M → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])}
    (hY : ContMDiff (𝓡 3)
      𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞ Y) :
    Module.End ℝ (FrameFields e.isFrame (PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]))) where
  toFun w := FrameFields.mk e.isFrame (systemApply hessianSymbol Y e.toFun ⇑w)
    (contMDiff_systemApply e.isFrame hY w.contMDiff)
  map_add' w v := FrameFields.ext' <| funext fun x => by
    simp only [FrameFields.coe_mk, FrameFields.coe_add, systemApply, Pi.add_apply, map_add,
      frameDeriv_add' _ w.contMDiff v.contMDiff, Finset.sum_add_distrib]
    abel
  map_smul' c w := FrameFields.ext' <| funext fun x => by
    simp only [FrameFields.coe_mk, FrameFields.coe_smul, systemApply, RingHom.id_apply,
      Pi.smul_apply, map_smul, Finset.smul_sum, smul_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul]
    exact congrArg _ (Manifold.frameDeriv_clm_apply e.toFun i
      (c • ContinuousLinearMap.id ℝ _) (w.contMDiff.mdifferentiableAt (by simp)))

/-- The first component of a field of pairs. -/
def zeroField (v : FrameFields e.isFrame (PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]))) :
    FrameFields e.isFrame ℍ[ℝ] :=
  FrameFields.mk e.isFrame (fun x => v x 0)
    ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp v.contMDiff)

/-- The adjoint system tests the equation of an eigenfunction weakly. -/
theorem inner_firstJetFields_systemFields (hB : IsConnection B) (hA : IsConnection A) (l : ℝ)
    (w : FrameFields e.isFrame ℍ[ℝ])
    (v : FrameFields e.isFrame (PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]))) :
    ⟪firstJetFields w, systemFields
        (contMDiff_adjointOrder (e := e) (contMDiff_eigenOrder (e := e) hB hA l)) v⟫ =
      ⟪intertwineGradient hB hA w, intertwineGradient hB hA (zeroField v)⟫ -
        l * ⟪w, zeroField v⟫ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hY := contMDiff_eigenOrder (e := e) hB hA l
  have hv := (zeroField v).contMDiff
  have hw := w.contMDiff.continuous
  have hsys := systemApply_firstJet (e := e) hB hA l w.contMDiff
  have hco :
      Continuous fun x => intertwineCoderiv e B A (intertwineDeriv e B A ⇑w) x - l • w x := by
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).continuous.comp
      (contMDiff_systemApply e.isFrame (σ := hessianSymbol) hY
        (contMDiff_firstJet (e := e) w.contMDiff)).continuous
    rw [hsys] at h
    simpa [Function.comp_def, pairVec] using h
  have hco' : Continuous (intertwineCoderiv e B A (intertwineDeriv e B A ⇑w)) := by
    have h := hco.fun_add (hw.fun_const_smul l)
    simpa only [sub_add_cancel] using h
  rw [FrameFields.inner_def]
  simp only [systemFields, LinearMap.coe_mk, AddHom.coe_mk, FrameFields.coe_mk, coe_firstJetFields]
  rw [integral_inner_systemApply_adjointOrder hY (contMDiff_firstJet w.contMDiff) v.contMDiff,
    hsys]
  simp only [PiLp.inner_apply, Fin.sum_univ_four, pairVec]
  simp only [Matrix.cons_val, Pi.zero_apply, inner_zero_left, add_zero]
  simp only [inner_sub_left, real_inner_smul_left]
  simp only [show ∀ x, v x 0 = zeroField v x from fun _ => rfl]
  rw [integral_sub (hint (hco'.inner hv.continuous))
      ((hint (hw.inner hv.continuous)).const_mul l),
    integral_const_mul, FrameFields.inner_def w, inner_intertwineGradient]
  congr 1
  simp only [real_inner_comm (intertwineDeriv e B A ⇑(zeroField v) _ _)]
  rw [integral_inner_intertwineDeriv hB hA hv fun a =>
    contMDiff_intertwineDeriv hB hA w.contMDiff a]
  simp only [zeroField, real_inner_comm]

/-- A limit of first jets is a first jet. -/
theorem eq_firstJetFields_of_tendsto {u : ℕ → FrameFields e.isFrame ℍ[ℝ]}
    {p : FrameFields e.isFrame (PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]))}
    (hp : Tendsto (fun n => firstJetFields (u n)) atTop (𝓝 p)) :
    p = firstJetFields (zeroField p) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : ∀ (k : Fin 4) (q : FrameFields e.isFrame (PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]))),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => q x k := fun k q =>
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contMDiff.comp q.contMDiff
  refine FrameFields.ext' (funext fun x => ?_)
  ext k : 1
  refine Fin.cases ?_ (fun a => ?_) k
  · rw [coe_firstJetFields, (firstJet_apply _ x).1]
    rfl
  set g := zeroField p
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => p x a.succ - e.deriv a ⇑g x :=
    (hk a.succ p).sub (e.contMDiff_deriv a g.contMDiff)
  set ψ := fun x => p x a.succ - e.deriv a ⇑g x
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x => e.deriv a ψ x + Manifold.frameDivergence e.isFrame a x • ψ x :=
    (e.contMDiff_deriv a hψ).add ((contMDiff_finsetSum fun j _ =>
      Manifold.contMDiff_structureFunction e.isFrame j a j).smul hψ)
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞ fun x =>
      WithLp.toLp 2 (Fin.cons (e.deriv a ψ x + Manifold.frameDivergence e.isFrame a x • ψ x)
        (Pi.single a (ψ x)) : Fin 4 → ℍ[ℝ]) := by
    refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
      (Fin 4 → ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])).contMDiff.comp
        (contMDiff_pi_space.2 fun k => ?_)
    induction k using Fin.cases with
    | zero => simpa using hd
    | succ b =>
      rcases eq_or_ne b a with rfl | hb
      · simpa using hψ
      · simpa [hb] using contMDiff_const
  set V := FrameFields.mk e.isFrame _ hV
  have hlim : ∀ q : FrameFields e.isFrame (PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])),
      (∫ x, ⟪q x 0, e.deriv a ψ x + Manifold.frameDivergence e.isFrame a x • ψ x⟫
        ∂Manifold.frameVolume e.toFun) + ∫ x, ⟪q x a.succ, ψ x⟫ ∂Manifold.frameVolume e.toFun =
      ⟪q, V⟫ := fun q => by
    rw [← integral_add (hint ((hk 0 q).continuous.inner hd.continuous))
      (hint ((hk a.succ q).continuous.inner hψ.continuous)), FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [V, FrameFields.coe_mk, PiLp.inner_apply, Fin.sum_univ_succ (n := 3), Fin.cons_zero,
      Fin.cons_succ]
    congr 1
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
      Pi.single_eq_same]
  have hzero : ∀ w : FrameFields e.isFrame ℍ[ℝ],
      (∫ x, ⟪w x, e.deriv a ψ x + Manifold.frameDivergence e.isFrame a x • ψ x⟫
        ∂Manifold.frameVolume e.toFun) +
          ∫ x, ⟪e.deriv a ⇑w x, ψ x⟫ ∂Manifold.frameVolume e.toFun = 0 := fun w => by
    have h : ∫ x, ⟪e.deriv a ⇑w x, ψ x⟫ ∂Manifold.frameVolume e.toFun = _ :=
      Manifold.FrameDiracType.integral_inner_frameDeriv e.isFrame a w.contMDiff hψ
        (HasCompactSupport.of_compactSpace _)
    rw [h, ← sub_eq_add_neg]
    exact sub_self _
  have hJ : ∀ w, (∫ x, ⟪firstJetFields w x 0, e.deriv a ψ x +
      Manifold.frameDivergence e.isFrame a x • ψ x⟫ ∂Manifold.frameVolume e.toFun) +
        ∫ x, ⟪firstJetFields w x a.succ, ψ x⟫ ∂Manifold.frameVolume e.toFun = 0 := fun w => by
    refine Eq.trans (congrArg₂ (· + ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
      (integral_congr_ae (ae_of_all _ fun x => ?_))) (hzero w)
    · dsimp only
      rw [coe_firstJetFields, (firstJet_apply _ x).1]
    · dsimp only
      rw [coe_firstJetFields, (firstJet_apply _ x).2]
  have hp0 := tendsto_nhds_unique (hp.inner tendsto_const_nhds)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n =>
      ((hlim (firstJetFields (u n))).symm.trans (hJ (u n))).symm)
  have h1 := ((hlim p).trans hp0).trans (hzero g).symm
  simp only [show ∀ x, p x 0 = g x from fun _ => rfl] at h1
  have h2 : ∫ x, ⟪ψ x, ψ x⟫ ∂Manifold.frameVolume e.toFun = 0 := by
    simp only [show ∀ x, ⟪ψ x, ψ x⟫ = ⟪p x a.succ, ψ x⟫ - ⟪e.deriv a ⇑g x, ψ x⟫ from
      fun x => inner_sub_left _ _ _]
    rw [integral_sub (hint ((hk a.succ p).continuous.inner hψ.continuous))
      (hint ((e.contMDiff_deriv a g.contMDiff).continuous.inner hψ.continuous))]
    linarith [h1]
  have hW : FrameFields.mk e.isFrame ψ hψ = 0 :=
    inner_self_eq_zero (𝕜 := ℝ).1 ((FrameFields.inner_def _ _).trans h2)
  rw [coe_firstJetFields, (firstJet_apply _ x).2]
  exact sub_eq_zero.1 (congrFun (congrArg (fun w : FrameFields e.isFrame ℍ[ℝ] => ⇑w) hW) x)

/-- **The lowest eigenfunction**: the twisted Laplacian of two connections has a smooth
eigenfunction of square mean one whose eigenvalue is at most the square mean of their difference
over the volume. -/
theorem exists_intertwine_minimiser [Nonempty M] (hB : IsConnection B) (hA : IsConnection A) :
    ∃ (l : ℝ) (g : M → ℍ[ℝ]), 0 ≤ l ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧
      ∫ x, ‖g x‖ ^ 2 ∂Manifold.frameVolume e.toFun = 1 ∧
      l * ∫ _x : M, (1 : ℝ) ∂Manifold.frameVolume e.toFun ≤
        ∫ x, ∑ a, ‖B a x - A a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ∧
      ∀ x, intertwineCoderiv e B A (intertwineDeriv e B A g) x = l • g x := by
  set one : FrameFields e.isFrame ℍ[ℝ] := FrameFields.mk e.isFrame (fun _ => 1) contMDiff_const
  have hone : one ≠ 0 := fun h => one_ne_zero (α := ℍ[ℝ])
    (congrFun (congrArg (fun u : FrameFields e.isFrame ℍ[ℝ] => ⇑u) h) (Classical.arbitrary M))
  obtain ⟨l, u, hl0, hl, hu1, huD, hcrit, hcauchy⟩ :=
    exists_minimising_seq (intertwineGradient (e := e) hB hA) hone
  obtain ⟨K, hK, hJ⟩ := exists_norm_firstJetFields_le (e := e) hB hA
  have hbd : ∀ n, jetNorm e.toFun 1 ⇑(u n) ≤ 1 + 3 * Real.sqrt (2 * (l + 1) + K) := fun n => by
    refine (jetNorm_one_le_firstJetFields (u n)).2.trans ?_
    rw [hu1]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num))
    refine (hJ _).trans ?_
    rw [hu1, one_pow, mul_one]
    have := pow_le_pow_left₀ (norm_nonneg _) (huD n) 2
    rw [Real.sq_sqrt (by linarith)] at this
    linarith
  obtain ⟨φ, hφ, hC⟩ := exists_subseq_cauchy_meanNorm e.isFrame (fun n => (u n).contMDiff) hbd
  have hu : CauchySeq (u ∘ φ) := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := hC ε hε
    exact ⟨N, fun a ha b hb => by
      rw [Function.comp_apply, Function.comp_apply, dist_eq_norm, FrameFields.norm_eq]
      exact hN a ha b hb⟩
  have hJu : CauchySeq fun n => firstJetFields (u (φ n)) := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu (ε / (2 * Real.sqrt K)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp (hcauchy φ hφ hu) (ε / 4) (by positivity)
    refine ⟨max N₁ N₂, fun a ha b hb => ?_⟩
    have h1 := hN₁ a (le_of_max_le_left ha) b (le_of_max_le_left hb)
    have h2 := hN₂ a (le_of_max_le_right ha) b (le_of_max_le_right hb)
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm,
      lt_div_iff₀ (by positivity)] at h1
    rw [dist_eq_norm, ← map_sub] at h2 ⊢
    have h3 : K * ‖u (φ a) - u (φ b)‖ ^ 2 ≤ ε ^ 2 / 4 := by
      nlinarith [pow_le_pow_left₀ (by positivity) h1.le 2, Real.sq_sqrt hK.le]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ((hJ _).trans_lt ?_)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2.le 2]
  have hY := contMDiff_eigenOrder (e := e) hB hA l
  set E := systemFields (e := e) (contMDiff_adjointOrder hY)
  have hweak : ∀ v, Tendsto (fun n => ⟪firstJetFields (u (φ n)), E v⟫) atTop (𝓝 0) := fun v =>
    ((hcrit (zeroField v)).comp hφ.tendsto_atTop).congr fun n =>
      (inner_firstJetFields_systemFields hB hA l _ v).symm
  obtain ⟨p, hp⟩ := exists_tendsto_of_weak inner_hessianSymbol hessianSymbol_clifford
    (contMDiff_adjointOrder hY) (D := E) (fun _ => rfl) 0 0 _ hJu
    (fun v => by simpa using hweak v)
  set G := zeroField p
  have hpG : p = firstJetFields G := eq_firstJetFields_of_tendsto hp
  have hG1 : ‖G‖ = 1 := by
    have h0 : Tendsto (fun n => u (φ n)) atTop (𝓝 G) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hp)
      rw [hpG, ← map_sub]
      exact (jetNorm_one_le_firstJetFields _).1
    exact (tendsto_nhds_unique ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n =>
      (hu1 (φ n)).symm) h0.norm).symm
  refine ⟨l, ⇑G, hl0, G.contMDiff, ?_, ?_, fun x => ?_⟩
  · have h := real_inner_self_eq_norm_sq G
    rw [hG1, one_pow, FrameFields.inner_def] at h
    simpa only [real_inner_self_eq_norm_sq] using h
  · rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_intertwineGradient,
      FrameFields.inner_def] at hl
    have h1 : (1 : ℝ) = ⟪(1 : ℍ[ℝ]), (1 : ℍ[ℝ])⟫ := by simp
    rw [h1]
    refine hl.trans_eq (integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun a _ => ?_))
    simp [one, intertwineDeriv, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  · have hz : ∀ v, ⟪firstJetFields G, E v⟫ = 0 := fun v =>
      hpG ▸ tendsto_nhds_unique (hp.inner tendsto_const_nhds) (hweak v)
    have hsys := contMDiff_systemApply e.isFrame (σ := hessianSymbol) hY
      (contMDiff_firstJet (e := e) G.contMDiff)
    set S := FrameFields.mk e.isFrame _ hsys
    have hS : S = 0 := inner_self_eq_zero (𝕜 := ℝ).1 (by
      rw [← hz S, FrameFields.inner_def, FrameFields.inner_def]
      exact (integral_inner_systemApply_adjointOrder hY (contMDiff_firstJet G.contMDiff)
        S.contMDiff).symm)
    have h := congrFun (congrArg (fun w : FrameFields e.isFrame _ => ⇑w) hS) x
    simp only [S, FrameFields.coe_mk, FrameFields.coe_zero, Pi.zero_apply,
      systemApply_firstJet hB hA l G.contMDiff] at h
    exact sub_eq_zero.1 (by simpa [pairVec] using congrArg (fun q => q 0) h)

end FarTopology.InstantonClosed

end
