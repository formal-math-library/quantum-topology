/-
The turn of a path about a point.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Radial
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Turns

The turn of a path in the punctured plane is the change of a logarithm along it.  The turns of the
sides of a closed chain add to a multiple of a full turn, which is constant under homotopy.  The
sum is not zero for the image of the sides of a triangle under an embedding, about the image of a
point inside: otherwise a map of the plane that is fixed off a bounded set would miss that point.

## Main definitions and results

* `LowDimensionalTopology.Tower.surjective_of_eqOn_compl`: a map fixed off a bounded set is onto.
* `LowDimensionalTopology.Tower.turn`, `LowDimensionalTopology.Tower.sum_turn_eq_of_homotopy`.
* `LowDimensionalTopology.Tower.turn_triangle_ne_zero`.
-/

open Set Metric ContinuousLog

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A continuous map of a finite-dimensional space that is fixed off a bounded set is onto. -/
theorem surjective_of_eqOn_compl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : E → E} (hG : Continuous G) {S : Set E}
    (hS : Bornology.IsBounded S) (h : ∀ x ∉ S, G x = x) : Function.Surjective G := by
  intro p
  by_contra hp
  push Not at hp
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
    ((e.toContinuousLinearMap.lipschitz.isBounded_image hS))
  set R : ℝ := max M ‖e p‖ + 1
  have hR : 0 < R := lt_add_of_le_of_pos ((norm_nonneg _).trans (le_max_right _ _)) one_pos
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → EuclideanSpace ℝ (Fin _) := fun x =>
    -(‖e (G (e.symm (R • x))) - e p‖⁻¹ • (e (G (e.symm (R • x))) - e p))
  have hne : ∀ x, e (G (e.symm (R • x))) - e p ≠ 0 := fun x =>
    sub_ne_zero.2 (e.injective.ne (hp _))
  have hf : Continuous f := by
    have hw : Continuous fun x => e (G (e.symm (R • x))) - e p := by fun_prop
    exact ((hw.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul hw).neg
  have hf1 : ∀ x, ‖f x‖ = 1 := fun x => by
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))]
  obtain ⟨x, -, hx⟩ := Brouwer.exists_fixedPoint_closedBall hf.continuousOn
    fun x _ => mem_closedBall_zero_iff.2 (hf1 x).le
  have hx1 : ‖x‖ = 1 := hx ▸ hf1 x
  have hout : e.symm (R • x) ∉ S := fun hmem => by
    have := hM _ (mem_image_of_mem e hmem)
    simp only [ContinuousLinearEquiv.apply_symm_apply, norm_smul,
      Real.norm_of_nonneg hR.le, hx1, mul_one] at this
    linarith [le_max_left M ‖e p‖]
  simp only [f, h _ hout, ContinuousLinearEquiv.apply_symm_apply] at hx
  set d := ‖R • x - e p‖
  have hd : 0 < d := norm_pos_iff.2 (by
    have := hne x
    rwa [h _ hout, ContinuousLinearEquiv.apply_symm_apply] at this)
  have he : e p = (d + R) • x := by
    have h2 := congrArg (fun y => d • y) hx
    simp only [smul_neg, smul_smul, mul_inv_cancel₀ hd.ne', one_smul] at h2
    rw [add_smul, ← h2]
    abel
  have := congrArg norm he
  rw [norm_smul, hx1, mul_one, Real.norm_of_nonneg (by linarith)] at this
  linarith [le_max_right M ‖e p‖]

open Classical in
/-- The change of a logarithm along a path. -/
def turn (g : ℝ → ℂ) : ℂ :=
  if h : HasLogOn g (Icc 0 1) then h.choose 1 - h.choose 0 else 0

/-- Every logarithm shows the turn. -/
theorem turn_eq {g φ : ℝ → ℂ} (hφ : ContinuousOn φ (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, g s = Complex.exp (φ s)) : turn g = φ 1 - φ 0 := by
  have hg : HasLogOn g (Icc 0 1) := ⟨φ, hφ, h⟩
  obtain ⟨hc, he⟩ := hg.choose_spec
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq isPreconnected_Icc hc hφ
    (fun x hx => (he x hx).symm.trans (h x hx)) (left_mem_Icc.2 zero_le_one)
  rw [turn, dif_pos hg, hk _ (left_mem_Icc.2 zero_le_one), hk _ (right_mem_Icc.2 zero_le_one)]
  ring

/-- A path in the punctured plane has a logarithm. -/
theorem exists_turn_log {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0) :
    ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, g s = Complex.exp (φ s)) ∧
      turn g = φ 1 - φ 0 :=
  let ⟨φ, hφ, h⟩ := hasLogOn_of_isCompact_convex isCompact_Icc (convex_Icc 0 1) hg h0
  ⟨φ, hφ, h, turn_eq hφ h⟩

/-- The turn only sees the values on the interval. -/
theorem turn_congr {g g' : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0) (h : EqOn g' g (Icc 0 1)) : turn g' = turn g := by
  obtain ⟨φ, hφ, he, ht⟩ := exists_turn_log hg h0
  rw [ht, turn_eq hφ fun s hs => (h hs).trans (he s hs)]

/-- The turn of the reversed path is the negative. -/
theorem turn_reverse {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0) : turn (fun s => g (1 - s)) = -turn g := by
  obtain ⟨φ, hφ, he, ht⟩ := exists_turn_log hg h0
  have hm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [ht, turn_eq (hφ.comp (by fun_prop) hm) fun s hs => he _ (hm hs)]
  simp

/-- The turn gives the quotient of the ends. -/
theorem exp_turn {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0) : Complex.exp (turn g) = g 1 / g 0 := by
  obtain ⟨φ, -, he, ht⟩ := exists_turn_log hg h0
  rw [ht, Complex.exp_sub, he _ (left_mem_Icc.2 zero_le_one), he _ (right_mem_Icc.2 zero_le_one)]

variable {ι : Type*} [Fintype ι]

/-- The turns of a closed chain add to a multiple of a full turn. -/
theorem exp_sum_turn {g : ι → ℝ → ℂ} (σ : Equiv.Perm ι) (hg : ∀ i, ContinuousOn (g i) (Icc 0 1))
    (h0 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, g i s ≠ 0) (hσ : ∀ i, g i 1 = g (σ i) 0) :
    Complex.exp (∑ i, turn (g i)) = 1 := by
  rw [Complex.exp_sum, Finset.prod_congr rfl fun i _ => exp_turn (hg i) (h0 i),
    Finset.prod_div_distrib, Finset.prod_congr rfl fun i _ => hσ i,
    Equiv.prod_comp σ (fun i => g i 0), div_self]
  exact Finset.prod_ne_zero_iff.2 fun i _ => h0 i 0 (left_mem_Icc.2 zero_le_one)

/-- **Homotopy invariance** of the turn of a closed chain. -/
theorem sum_turn_eq_of_homotopy {H : ι → ℝ × ℝ → ℂ} (σ : Equiv.Perm ι)
    (hH : ∀ i, ContinuousOn (H i) (Icc 0 1 ×ˢ Icc 0 1))
    (h0 : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H i z ≠ 0)
    (hσ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H i (1, t) = H (σ i) (0, t)) :
    ∑ i, turn (fun s => H i (s, 0)) = ∑ i, turn (fun s => H i (s, 1)) := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  choose L hL hLe using fun i => hasLogOn_of_isCompact_convex (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) (hH i) (h0 i)
  have ht : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, turn (fun s => H i (s, t)) = L i (1, t) - L i (0, t) :=
    fun i t ht => turn_eq ((hL i).comp (f := fun s => (s, t)) (by fun_prop) fun s hs => ⟨hs, ht⟩)
      fun s hs => hLe i _ ⟨hs, ht⟩
  let F : ℝ → ℂ := fun t => ∑ i, (L i (1, t) - L i (0, t))
  have hF : ContinuousOn F (Icc 0 1) := continuousOn_finsetSum _ fun i _ =>
    ((hL i).comp (f := fun t => ((1 : ℝ), t)) (by fun_prop) fun t ht => ⟨hI1, ht⟩).sub
      ((hL i).comp (f := fun t => ((0 : ℝ), t)) (by fun_prop) fun t ht => ⟨hI0, ht⟩)
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq isPreconnected_Icc hF (continuousOn_const (c := (0 : ℂ)))
    (fun t htt => by
      rw [Complex.exp_zero, ← exp_sum_turn (g := fun i s => H i (s, t)) σ
        (fun i => (hH i).comp (f := fun s => (s, t)) (by fun_prop) fun s hs => ⟨hs, htt⟩)
        (fun i s hs => h0 i _ ⟨hs, htt⟩) (fun i => hσ i t htt)]
      simp only [F]
      rw [Finset.sum_congr rfl fun i _ => ht i t htt]) hI0
  rw [Finset.sum_congr rfl fun i _ => ht i 0 hI0, Finset.sum_congr rfl fun i _ => ht i 1 hI1]
  exact (hk 0 hI0).trans (hk 1 hI1).symm

/-- The standard triangle of the plane. -/
def planeTriangle : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

/-- The standard triangle is compact. -/
theorem isCompact_planeTriangle : IsCompact planeTriangle := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc.reProdIm isCompact_Icc) ?_
    fun z ⟨h1, h2, h3⟩ => show z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 from
      ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  exact ((isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const)))

/-- **The image of the sides turns about the image of a point inside.** -/
theorem turn_triangle_ne_zero {g : ℂ → ℂ} (hg : ContinuousOn g planeTriangle)
    (hinj : InjOn g planeTriangle) {q : ℂ} (hq : 0 < q.re ∧ 0 < q.im ∧ q.re + q.im < 1) :
    turn (fun s => g s - g q) + turn (fun s => g (((1 - s : ℝ) : ℂ) + s * Complex.I) - g q) +
      turn (fun s => g (((1 - s : ℝ) : ℂ) * Complex.I) - g q) ≠ 0 := by
  classical
  intro hzero
  set U : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}
  have hUopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have hUsub : U ⊆ planeTriangle := fun z ⟨a, b, c⟩ => ⟨a.le, b.le, c.le⟩
  have hgU : IsOpen (g '' U) :=
    Brouwer.isOpen_image_of_injOn hUopen (hg.mono hUsub) (hinj.mono hUsub)
  have hoff : ∀ {x}, x ∈ planeTriangle → x ∉ U → g x - g q ≠ 0 := fun hx hxU h =>
    hxU (hinj hx (hUsub hq) (sub_eq_zero.1 h) ▸ hq)
  have side : ∀ γ : ℝ → ℂ, Continuous γ → MapsTo γ (Icc 0 1) (planeTriangle \ U) →
      ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, g (γ s) - g q = Complex.exp (L s)) ∧
        turn (fun s => g (γ s) - g q) = L 1 - L 0 := fun γ hγ hm =>
    exists_turn_log ((hg.comp hγ.continuousOn fun s hs => (hm hs).1).sub continuousOn_const)
      fun s hs => hoff (hm hs).1 (hm hs).2
  obtain ⟨L₁, c₁, e₁, t₁⟩ := side (fun s => (s : ℂ)) (by fun_prop) fun s hs => by
    simp [planeTriangle, U, hs.1, hs.2]
  obtain ⟨L₂, c₂, e₂, t₂⟩ := side (fun s => ((1 - s : ℝ) : ℂ) + s * Complex.I) (by fun_prop)
    fun s hs => by simp [planeTriangle, U, hs.1, hs.2]
  obtain ⟨L₃, c₃, e₃, t₃⟩ := side (fun s => ((1 - s : ℝ) : ℂ) * Complex.I) (by fun_prop)
    fun s hs => by simp [planeTriangle, U, hs.1, hs.2]
  rw [t₁, t₂, t₃] at hzero
  set k₂ := L₁ 1 - L₂ 0 with hk₂
  set k₃ := L₂ 1 + k₂ - L₃ 0 with hk₃
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hexp₂ : Complex.exp k₂ = 1 := by
    rw [hk₂, Complex.exp_sub, ← e₁ 1 hI1, ← e₂ 0 hI0]
    simp only [sub_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero]
    exact div_self (hoff (by simp [planeTriangle]) (by simp [U]))
  have hexp₃ : Complex.exp k₃ = 1 := by
    rw [hk₃, Complex.exp_sub, Complex.exp_add, hexp₂, mul_one, ← e₂ 1 hI1, ← e₃ 0 hI0]
    simp only [sub_zero, sub_self, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_add]
    exact div_self (hoff (by simp [planeTriangle]) (by simp [U]))
  set B := planeTriangle \ U
  set B₁ := planeTriangle ∩ {z | z.im = 0}
  set B₂ := planeTriangle ∩ {z | z.re + z.im = 1}
  set B₃ := planeTriangle ∩ {z | z.re = 0}
  have hBsub : B ⊆ B₁ ∪ B₂ ∪ B₃ := fun z hz => by
    obtain ⟨⟨a, b, c⟩, hU⟩ := hz
    rcases a.eq_or_lt with a' | a'
    · exact .inr ⟨⟨a, b, c⟩, a'.symm⟩
    rcases b.eq_or_lt with b' | b'
    · exact .inl (.inl ⟨⟨a, b, c⟩, b'.symm⟩)
    rcases c.eq_or_lt with c' | c'
    · exact .inl (.inr ⟨⟨a, b, c⟩, c'⟩)
    exact absurd ⟨a', b', c'⟩ hU
  let ψ : ℂ → ℂ := fun z => if z.im = 0 then L₁ z.re else
    if z.re + z.im = 1 then L₂ z.im + k₂ else L₃ (1 - z.im) + k₃
  have ψ₁ : EqOn ψ (fun z => L₁ z.re) B₁ := fun z hz => if_pos hz.2
  have ψ₂ : EqOn ψ (fun z => L₂ z.im + k₂) B₂ := fun z hz => by
    simp only [ψ]
    split_ifs with h h'
    · have : z.re = 1 := by linarith [show z.re + z.im = 1 from hz.2]
      rw [h, this, hk₂]; ring
    · rfl
    · exact absurd hz.2 h'
  have ψ₃ : EqOn ψ (fun z => L₃ (1 - z.im) + k₃) B₃ := fun z hz => by
    have h0 : z.re = 0 := hz.2
    simp only [ψ]
    split_ifs with h h'
    · rw [h, h0, sub_zero, hk₃, hk₂]; linear_combination -hzero
    · rw [h0, zero_add] at h'
      rw [h', sub_self, hk₃]; ring
    · rfl
  have hmem : ∀ z ∈ planeTriangle, z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1 :=
    fun z ⟨a, b, c⟩ => ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩
  have cl : ∀ {f : ℂ → ℝ} {r : ℝ}, Continuous f → IsClosed (planeTriangle ∩ {z | f z = r}) :=
    fun hf => isCompact_planeTriangle.isClosed.inter (isClosed_eq hf continuous_const)
  have hψ : ContinuousOn ψ B := by
    refine (ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ ?_ ?_) ?_
      ((cl Complex.continuous_im).union (cl (Complex.continuous_re.add Complex.continuous_im)))
      (cl Complex.continuous_re)).mono hBsub
    · exact (c₁.comp Complex.continuous_re.continuousOn fun z hz => (hmem z hz.1).1).congr ψ₁
    · exact ((c₂.comp Complex.continuous_im.continuousOn fun z hz => (hmem z hz.1).2).add
        continuousOn_const).congr ψ₂
    · exact cl Complex.continuous_im
    · exact cl (Complex.continuous_re.add Complex.continuous_im)
    · exact ((c₃.comp (continuous_const.sub Complex.continuous_im).continuousOn fun z hz => by
        have := (hmem z hz.1).2
        simp only [Pi.sub_apply, mem_Icc]
        exact ⟨by linarith [this.2], by linarith [this.1]⟩).add continuousOn_const).congr ψ₃
  have hψexp : ∀ z ∈ B, Complex.exp (ψ z) = g z - g q := fun z hz => by
    obtain ⟨hre, him⟩ := hmem z hz.1
    rcases hBsub hz with (h | h) | h
    · rw [ψ₁ h, ← e₁ _ hre]
      congr 2
      exact Complex.ext (by simp) (by simp [h.2.symm])
    · rw [ψ₂ h, Complex.exp_add, hexp₂, mul_one, ← e₂ _ him]
      congr 2
      refine Complex.ext ?_ (by simp)
      have : z.re + z.im = 1 := h.2
      simp; linarith
    · rw [ψ₃ h, Complex.exp_add, hexp₃, mul_one, ← e₃ _ ⟨by linarith [him.2], by linarith [him.1]⟩]
      congr 2
      exact Complex.ext (by simp [show z.re = 0 from h.2]) (by simp)
  obtain ⟨Ψ, hΨ⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ)
    (isCompact_planeTriangle.isClosed.sdiff hUopen) ⟨B.domRestrict ψ, hψ.domRestrict⟩
  have hΨ' : ∀ z ∈ B, Ψ z = ψ z := fun z hz => DFunLike.congr_fun hΨ ⟨z, hz⟩
  set K := g '' planeTriangle
  have hK : IsCompact K := isCompact_planeTriangle.image_of_continuousOn hg
  let G : ℂ → ℂ := fun z =>
    if z ∈ K then g q + Complex.exp (Ψ (Function.invFunOn g planeTriangle z)) else z
  have hedge : EqOn G id (g '' U)ᶜ := fun z hz => by
    simp only [G, id]
    split_ifs with h
    · obtain ⟨x, hx, rfl⟩ := h
      have hxB : x ∈ B := ⟨hx, fun hU => hz ⟨x, hU, rfl⟩⟩
      rw [hinj.leftInvOn_invFunOn hx, hΨ' x hxB, hψexp x hxB, add_sub_cancel]
    · rfl
  have hGK : ContinuousOn G K := by
    refine ((continuousOn_const.add (Complex.continuous_exp.comp_continuousOn
      (Ψ.continuous.comp_continuousOn
        (continuousOn_image_of_comp isCompact_planeTriangle hg
          (continuousOn_id.congr (g := Function.invFunOn g planeTriangle ∘ g)
            fun x hx => hinj.leftInvOn_invFunOn hx)))))).congr fun z hz => if_pos hz
  have hGc : Continuous G := continuousOn_univ.1
    ((hGK.union_of_isClosed (continuousOn_id.congr hedge) hK.isClosed
      hgU.isClosed_compl).mono fun z _ => by
        rw [mem_union, mem_compl_iff]
        exact (em (z ∈ K)).imp id fun h hz => h (image_mono hUsub hz))
  obtain ⟨z, hz⟩ := surjective_of_eqOn_compl hGc hK.isBounded
    (fun z hz => show G z = z from if_neg hz) (g q)
  simp only [G] at hz
  split_ifs at hz with h
  · exact Complex.exp_ne_zero _ (add_eq_left.1 hz)
  · exact h ⟨q, hUsub hq, hz.symm⟩

end LowDimensionalTopology.Tower
