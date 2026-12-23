/-
Small nodal discs and Möbius transformations of the disc, for examples.
-/
import Canon.Geometry.Manifold.Symplectic.StableDisc
import Canon.Models.DiscSimplexModel
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Small nodal discs

A disc with spheres attached at interior points and two discs joined at boundary points, and the
Möbius transformations `w ↦ (w + a) / (1 + a w)` of the disc and `w ↦ r w` of the plane.
-/

noncomputable section

open Set Metric Matrix Filter
open scoped Topology
open Complex (ofReal_one ofReal_mul ofReal_neg continuous_ofReal)
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInv_zero sphereInv_coe_of_ne
  sphereInv_sphereInv continuous_sphereInv)

namespace Canon.Models.NodalDiscModel

open JHolomorphic

variable {M : Type*}

/-- A disc with spheres attached at the interior points `a j`. -/
abbrev discWithSpheres (u : ℂ → M) {s : ℕ} (v : Fin s → OnePoint ℂ → M) (a : Fin s → ℂ)
    (ha : ∀ j, ‖a j‖ < 1) (hinj : Function.Injective a) (b : Fin s → OnePoint ℂ)
    (hv : ∀ j, u (a j) = v j (b j)) : NodalDisc M where
  numDiscs := 1
  numSpheres := s
  disc _ := u
  sphere := v
  tree := SimpleGraph.starGraph (Sum.inl 0)
  isTree := SimpleGraph.isTree_starGraph _
  connected_discs := by
    have : Subsingleton (range (Sum.inl : Fin 1 → Fin 1 ⊕ Fin s)) := by
      constructor
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      simp [Subsingleton.elim i j]
    have : Nonempty (range (Sum.inl : Fin 1 → Fin 1 ⊕ Fin s)) := ⟨⟨_, 0, rfl⟩⟩
    exact SimpleGraph.IsTree.of_subsingleton.connected
  node α β := Sum.elim (fun _ => Sum.elim (fun _ => OnePoint.infty)
    (fun j => (a j : OnePoint ℂ)) β) b α
  node_disc_disc i j h := by
    simp [Subsingleton.elim i j] at h
  node_disc_sphere i j _ := ⟨a j, ha j, rfl⟩
  node_injOn α := by
    intro β hβ γ hγ h
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.starGraph_adj] at hβ hγ
    rcases α with i | j
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rcases β with i' | j' <;> rcases γ with i'' | j''
      · simp [Subsingleton.elim i' i'']
      · simp at h
      · simp at h
      · simp only [Sum.elim_inl, Sum.elim_inr, OnePoint.coe_eq_coe] at h
        rw [hinj h]
    · rcases hβ.2 with h1 | h1 <;> rcases hγ.2 with h2 | h2 <;> simp_all
  node_value α β h := by
    simp only [SimpleGraph.starGraph_adj] at h
    rcases α with i | j <;> rcases β with i' | j'
    · simp [Subsingleton.elim i i'] at h
    · exact hv j'
    · exact (hv j).symm
    · simp at h

/-- A disc with discs attached at the boundary points `c i` and spheres at the interior points
`a j`. -/
abbrev starAtDisc (u : ℂ → M) {d s : ℕ} (w : Fin d → ℂ → M) (c : Fin d → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (hcinj : Function.Injective c) (e : Fin d → ℂ) (he : ∀ i, ‖e i‖ = 1)
    (hw : ∀ i, u (c i) = w i (e i)) (v : Fin s → OnePoint ℂ → M) (a : Fin s → ℂ)
    (ha : ∀ j, ‖a j‖ < 1) (hinj : Function.Injective a) (b : Fin s → OnePoint ℂ)
    (hv : ∀ j, u (a j) = v j (b j)) : NodalDisc M where
  numDiscs := d + 1
  numSpheres := s
  disc := Fin.cons u w
  sphere := v
  tree := SimpleGraph.starGraph (Sum.inl 0)
  isTree := SimpleGraph.isTree_starGraph _
  connected_discs := by
    have h : SimpleGraph.IsUniversal
        ((SimpleGraph.starGraph (Sum.inl 0 : Fin (d + 1) ⊕ Fin s)).induce (range Sum.inl))
        ⟨Sum.inl 0, 0, rfl⟩ := ?_
    exact SimpleGraph.Connected.of_isUniversal h
    intro x hx
    simp only [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj]
    exact ⟨fun h => hx (Subtype.ext h), Or.inl trivial⟩
  node α β := Sum.elim
    (fun i => Fin.cases (motive := fun _ => OnePoint ℂ)
      (Sum.elim (fun i' => Fin.cases (motive := fun _ => OnePoint ℂ) OnePoint.infty
        (fun k => (c k : OnePoint ℂ)) i') (fun j => (a j : OnePoint ℂ)) β)
      (fun k => (e k : OnePoint ℂ)) i) b α
  node_disc_disc i j h := by
    simp only [SimpleGraph.starGraph_adj] at h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ k => exact ⟨c k, hc k, rfl⟩
    | succ k => exact ⟨e k, he k, rfl⟩
  node_disc_sphere i j h := by
    simp only [SimpleGraph.starGraph_adj] at h
    induction i using Fin.cases with
    | zero => exact ⟨a j, ha j, rfl⟩
    | succ k => simp [Fin.succ_ne_zero] at h
  node_injOn α := by
    intro β hβ γ hγ h
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.starGraph_adj] at hβ hγ
    rcases α with i | j
    · induction i using Fin.cases with
      | succ k =>
        have e1 := hβ.2.resolve_left (by simp [Fin.succ_ne_zero])
        have e2 := hγ.2.resolve_left (by simp [Fin.succ_ne_zero])
        exact e1.trans e2.symm
      | zero =>
        rcases β with i' | j' <;> rcases γ with i'' | j''
        · induction i' using Fin.cases with
          | zero => simp at hβ
          | succ k =>
            induction i'' using Fin.cases with
            | zero => simp at hγ
            | succ k' =>
              simp only [Sum.elim_inl, Fin.cases_zero, Fin.cases_succ, OnePoint.coe_eq_coe] at h
              rw [hcinj h]
        · induction i' using Fin.cases with
          | zero => simp at hβ
          | succ k =>
            simp only [Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ,
              OnePoint.coe_eq_coe] at h
            have := ha j''
            rw [← h, hc k] at this
            exact absurd this (lt_irrefl _)
        · induction i'' using Fin.cases with
          | zero => simp at hγ
          | succ k =>
            simp only [Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ,
              OnePoint.coe_eq_coe] at h
            have := ha j'
            rw [h, hc k] at this
            exact absurd this (lt_irrefl _)
        · simp only [Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, OnePoint.coe_eq_coe] at h
          rw [hinj h]
    · exact (hβ.2.resolve_left (by simp)).trans (hγ.2.resolve_left (by simp)).symm
  node_value α β h := by
    simp only [SimpleGraph.starGraph_adj] at h
    obtain ⟨hne, rfl | rfl⟩ := h
    · rcases β with i | j
      · induction i using Fin.cases with
        | zero => simp at hne
        | succ k => exact hw k
      · exact hv j
    · rcases α with i | j
      · induction i using Fin.cases with
        | zero => simp at hne
        | succ k => exact (hw k).symm
      · exact (hv j).symm

/-- A disc and spheres `v j` attached at the points `a j` of the sphere `g`. -/
abbrev starAtSphere (u : ℂ → M) (g : OnePoint ℂ → M) (z : ℂ) (hz : ‖z‖ < 1) (x : OnePoint ℂ)
    (hu : u z = g x) {s : ℕ} (v : Fin s → OnePoint ℂ → M) (a : Fin s → OnePoint ℂ)
    (hinj : Function.Injective a) (hax : ∀ j, a j ≠ x) (b : Fin s → OnePoint ℂ)
    (hv : ∀ j, g (a j) = v j (b j)) : NodalDisc M where
  numDiscs := 1
  numSpheres := s + 1
  disc _ := u
  sphere := Fin.cons g v
  tree := SimpleGraph.starGraph (Sum.inr 0)
  isTree := SimpleGraph.isTree_starGraph _
  connected_discs := by
    have : Subsingleton (range (Sum.inl : Fin 1 → Fin 1 ⊕ Fin (s + 1))) := by
      constructor
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      simp [Subsingleton.elim i j]
    have : Nonempty (range (Sum.inl : Fin 1 → Fin 1 ⊕ Fin (s + 1))) := ⟨⟨_, 0, rfl⟩⟩
    exact SimpleGraph.IsTree.of_subsingleton.connected
  node α β := Sum.elim (fun _ => (z : OnePoint ℂ))
    (fun j => Fin.cases (motive := fun _ => OnePoint ℂ)
      (Sum.elim (fun _ => x) (fun j' => Fin.cases (motive := fun _ => OnePoint ℂ) x a j') β) b j) α
  node_disc_disc i j h := by
    simp [SimpleGraph.starGraph_adj, Subsingleton.elim i j] at h
  node_disc_sphere _ _ _ := ⟨z, hz, rfl⟩
  node_injOn α := by
    intro β hβ γ hγ h
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.starGraph_adj] at hβ hγ
    rcases α with i | j
    · exact (hβ.2.resolve_left (by simp)).trans (hγ.2.resolve_left (by simp)).symm
    · induction j using Fin.cases with
      | succ k =>
        exact (hβ.2.resolve_left (by simp [Fin.succ_ne_zero])).trans
          (hγ.2.resolve_left (by simp [Fin.succ_ne_zero])).symm
      | zero =>
        rcases β with i' | j' <;> rcases γ with i'' | j''
        · rw [Subsingleton.elim i' i'']
        · induction j'' using Fin.cases with
          | zero => simp at hγ
          | succ k =>
            simp only [Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at h
            exact absurd h.symm (hax k)
        · induction j' using Fin.cases with
          | zero => simp at hβ
          | succ k =>
            simp only [Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at h
            exact absurd h (hax k)
        · induction j' using Fin.cases with
          | zero => simp at hβ
          | succ k =>
            induction j'' using Fin.cases with
            | zero => simp at hγ
            | succ k' =>
              simp only [Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at h
              rw [hinj h]
  node_value α β h := by
    simp only [SimpleGraph.starGraph_adj] at h
    obtain ⟨hne, rfl | rfl⟩ := h
    · rcases β with i | j
      · exact hu.symm
      · induction j using Fin.cases with
        | zero => simp at hne
        | succ k => exact hv k
    · rcases α with i | j
      · exact hu
      · induction j using Fin.cases with
        | zero => simp at hne
        | succ k => exact (hv k).symm

/-- A single disc. -/
abbrev single (u : ℂ → M) : NodalDisc M :=
  discWithSpheres u (s := 0) Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) Fin.elim0
    fun j => j.elim0

/-- The tree on two discs. -/
theorem connected_twoDiscs :
    ((SimpleGraph.starGraph (Sum.inl 0 : Fin 2 ⊕ Fin 0)).induce (range Sum.inl)).Connected := by
  have h : range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 0) = univ := by
    ext x
    rcases x with i | j
    · simp
    · exact j.elim0
  rw [h]
  exact (SimpleGraph.induceUnivIso _).connected_iff.2 (SimpleGraph.connected_starGraph _)

/-- Two discs joined at the boundary points `a` and `b`. -/
abbrev twoDiscs (A B : ℂ → M) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hv : A a = B b) :
    NodalDisc M where
  numDiscs := 2
  numSpheres := 0
  disc := ![A, B]
  sphere := Fin.elim0
  tree := SimpleGraph.starGraph (Sum.inl 0)
  isTree := SimpleGraph.isTree_starGraph _
  connected_discs := connected_twoDiscs
  node α _ := Sum.elim (fun i => ((![a, b] i : ℂ) : OnePoint ℂ)) (fun j => j.elim0) α
  node_disc_disc i j _ := ⟨![a, b] i, by fin_cases i <;> simpa, rfl⟩
  node_disc_sphere _ j := j.elim0
  node_injOn α := by
    intro β hβ γ hγ _
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.starGraph_adj] at hβ hγ
    rcases α with i | j
    · rcases β with i' | j' <;> rcases γ with i'' | j''
      · fin_cases i <;> fin_cases i' <;> fin_cases i'' <;> simp at hβ hγ ⊢
      all_goals first | exact j'.elim0 | exact j''.elim0
    · exact j.elim0
  node_value α β h := by
    simp only [SimpleGraph.starGraph_adj] at h
    rcases α with i | j
    · rcases β with i' | j'
      · fin_cases i <;> fin_cases i' <;> simp at h ⊢
        · exact hv
        · exact hv.symm
      · exact j'.elim0
    · exact j.elim0

/-- The Möbius transformation `w ↦ (w + a) / (1 + a w)`. -/
def shift (a : ℝ) (ha : a ^ 2 ≠ 1) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (a : ℂ); (a : ℂ), 1] (by
    rw [det_fin_two]
    simp
    intro h
    apply ha
    have h' : ((a ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; linear_combination -h
    exact_mod_cast h')

/-- The value of `shift` in the plane. -/
theorem shift_smul_coe {a : ℝ} (ha : a ^ 2 ≠ 1) {z : ℂ} (h : (a : ℂ) * z + 1 ≠ 0) :
    shift a ha • (z : OnePoint ℂ) = (((z + a) / (a * z + 1) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [shift, GeneralLinearGroup.mkOfDetNeZero, h]

/-- The denominator of `shift` does not vanish on the disc. -/
theorem shift_denom_ne {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : (a : ℂ) * z + 1 ≠ 0 := by
  intro h
  have h' : (a : ℂ) * z = -1 := eq_neg_of_add_eq_zero_left h
  have := congrArg norm h'
  simp at this
  nlinarith [abs_nonneg a, norm_nonneg z]

/-- `shift a` maps the disc into itself. -/
theorem norm_shift_le {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(z + a) / ((a : ℂ) * z + 1)‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.2 (shift_denom_ne ha hz))]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  have h1 : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h2 : a * a < 1 := by nlinarith [abs_mul_abs_self a, abs_nonneg a]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)]

/-- `shift (-a)` undoes `shift a` on the disc. -/
theorem shift_neg_smul {a : ℝ} (ha : |a| < 1) (h : a ^ 2 ≠ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    shift a h • (((z + (-a : ℝ)) / ((-a : ℝ) * z + 1) : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) := by
  have hn : |-a| < 1 := by rwa [abs_neg]
  have h0 := shift_denom_ne hn hz
  have h1 := shift_denom_ne ha (norm_shift_le hn hz)
  rw [shift_smul_coe h h1, OnePoint.coe_eq_coe, div_eq_iff h1]
  push_cast at h0 ⊢
  rw [← sub_eq_zero] at *
  generalize hd : (-(a : ℂ)) * z + 1 = d at *
  field_simp
  rw [← hd]
  ring

/-- `shift a` is an automorphism of the disc. -/
theorem isDiscAutomorphism_shift {a : ℝ} (ha : |a| < 1) (h : a ^ 2 ≠ 1) :
    IsDiscAutomorphism (shift a h) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    exact ⟨_, mem_closedBall_zero_iff.2 (norm_shift_le ha hz),
      (shift_smul_coe h (shift_denom_ne ha hz)).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    exact ⟨_, ⟨_, mem_closedBall_zero_iff.2
      (norm_shift_le (a := -a) (by rwa [abs_neg]) hz), rfl⟩, shift_neg_smul ha h hz⟩

/-- The identity is an automorphism of the disc. -/
theorem isDiscAutomorphism_one : IsDiscAutomorphism 1 := by
  simp [IsDiscAutomorphism]

/-- The inverse of `shift a` acts as `shift (-a)`. -/
theorem shift_inv_smul {a : ℝ} (ha : a ^ 2 ≠ 1) (x : OnePoint ℂ) :
    (shift a ha)⁻¹ • x = shift (-a) (by rwa [neg_sq]) • x := by
  rw [inv_smul_eq_iff, ← mul_smul]
  have hc : (1 : ℂ) - (a : ℂ) * a ≠ 0 := fun h => ha (by
    have h' : ((a ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; linear_combination -h
    exact_mod_cast h')
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite, if_pos]
    simp [shift, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]
  | coe z =>
    rw [OnePoint.smul_some_eq_ite]
    simp only [shift, GeneralLinearGroup.mkOfDetNeZero, Units.val_mul,
      GeneralLinearGroup.val_mk', Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ofReal_neg]
    ring_nf
    rw [if_neg (fun h => hc (by linear_combination h)), OnePoint.coe_eq_coe]
    have hc' : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by rwa [sq]
    field_simp
    ring

/-- The shift at a point of the sphere written in the coordinate `1 / z`. -/
theorem shift_smul_sphereInv {a : ℝ} (ha : a ^ 2 ≠ 1) {w : ℂ} (h : (a : ℂ) + w ≠ 0) :
    shift a ha • sphereInv (w : OnePoint ℂ) =
      (((1 + a * w) / (a + w) : ℂ) : OnePoint ℂ) := by
  by_cases hw : w = 0
  · subst hw
    rw [sphereInv_zero, OnePoint.smul_infty_eq_ite]
    rw [add_zero] at h
    simp [shift, GeneralLinearGroup.mkOfDetNeZero, h]
  · have h' : (a : ℂ) * w⁻¹ + 1 ≠ 0 := by
      rw [show (a : ℂ) * w⁻¹ + 1 = (a + w) / w by field_simp]
      exact div_ne_zero h hw
    rw [sphereInv_coe_of_ne hw, shift_smul_coe ha h', OnePoint.coe_eq_coe]
    field_simp

/-- Shifts by parameters tending to `s = ±1` tend to the constant `s` on compact parts of the
sphere less `-s`. -/
theorem tendsto_shift_smul {ι : Type*} {l : Filter ι} {t : ι → ℝ} {s : ℝ} (hs : s * s = 1)
    (ht : ∀ i, t i ^ 2 ≠ 1) (hlim : Tendsto t l (𝓝 s)) {x : OnePoint ℂ}
    (hx : x ≠ ((-s : ℂ) : OnePoint ℂ)) :
    Tendsto (fun q : ι × OnePoint ℂ => shift (t q.1) (ht q.1) • q.2) (l ×ˢ 𝓝 x)
      (𝓝 ((s : ℂ) : OnePoint ℂ)) := by
  have hss : (s : ℂ) * s = 1 := by rw [← ofReal_mul, hs, ofReal_one]
  have hs0 : (s : ℂ) ≠ 0 := fun h => by simp [h] at hss
  have hlim' : Tendsto (fun i => (t i : ℂ)) l (𝓝 (s : ℂ)) :=
    (continuous_ofReal.tendsto s).comp hlim
  have hfin : ∀ z : ℂ, z ≠ -s → Tendsto
      (fun q : ι × ℂ => shift (t q.1) (ht q.1) • (q.2 : OnePoint ℂ)) (l ×ˢ 𝓝 z)
      (𝓝 ((s : ℂ) : OnePoint ℂ)) := fun z hz => by
    have hd : (s : ℂ) * z + 1 ≠ 0 := by
      rw [show (s : ℂ) * z + 1 = s * (z + s) by rw [mul_add, hss]]
      exact mul_ne_zero hs0 fun h => hz (eq_neg_of_add_eq_zero_left h)
    have e1 : Tendsto (fun q : ι × ℂ => (t q.1 : ℂ)) (l ×ˢ 𝓝 z) (𝓝 (s : ℂ)) :=
      hlim'.comp tendsto_fst
    have e2 : Tendsto (fun q : ι × ℂ => q.2) (l ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have hden := (e1.mul e2).add_const 1
    have hl := (e2.add e1).div hden hd
    have hv : (z + s) / ((s : ℂ) * z + 1) = s := by
      rw [div_eq_iff hd]
      linear_combination (-z) * hss
    rw [hv] at hl
    refine ((OnePoint.continuous_coe.tendsto _).comp hl).congr' ?_
    filter_upwards [hden.eventually_ne hd] with q hq
    exact (shift_smul_coe (ht q.1) hq).symm
  have hinf : Tendsto (fun q : ι × ℂ => shift (t q.1) (ht q.1) • sphereInv (q.2 : OnePoint ℂ))
      (l ×ˢ 𝓝 (0 : ℂ)) (𝓝 ((s : ℂ) : OnePoint ℂ)) := by
    have e1 : Tendsto (fun q : ι × ℂ => (t q.1 : ℂ)) (l ×ˢ 𝓝 (0 : ℂ)) (𝓝 (s : ℂ)) :=
      hlim'.comp tendsto_fst
    have e2 : Tendsto (fun q : ι × ℂ => q.2) (l ×ˢ 𝓝 (0 : ℂ)) (𝓝 0) := tendsto_snd
    have hden := e1.add e2
    rw [add_zero] at hden
    have hl := ((e1.mul e2).const_add 1).div hden hs0
    rw [mul_zero, add_zero, show (1 : ℂ) / s = s by rw [div_eq_iff hs0, hss]] at hl
    refine ((OnePoint.continuous_coe.tendsto _).comp hl).congr' ?_
    filter_upwards [hden.eventually_ne hs0] with q hq
    exact (shift_smul_sphereInv (ht q.1) hq).symm
  induction x using OnePoint.rec with
  | infty =>
    have h1 : Tendsto sphereInv (𝓝 (OnePoint.infty : OnePoint ℂ)) (Filter.map OnePoint.some (𝓝 0)) := by
      have := continuous_sphereInv.tendsto OnePoint.infty
      rwa [Canon.Models.RiemannSphereOnePoint.sphereInv_infty, OnePoint.nhds_coe_eq] at this
    have h2 : Tendsto (fun q : ι × OnePoint ℂ => (q.1, sphereInv q.2))
        (l ×ˢ 𝓝 OnePoint.infty) (l ×ˢ Filter.map OnePoint.some (𝓝 (0 : ℂ))) :=
      tendsto_fst.prodMk (h1.comp tendsto_snd)
    rw [prod_map_right] at h2
    have h3 : Tendsto (fun q : ι × OnePoint ℂ => shift (t q.1) (ht q.1) • sphereInv q.2)
        (Filter.map (Prod.map id OnePoint.some) (l ×ˢ 𝓝 (0 : ℂ))) (𝓝 ((s : ℂ) : OnePoint ℂ)) :=
      tendsto_map'_iff.2 hinf
    refine (h3.comp h2).congr fun q => ?_
    simp [sphereInv_sphereInv]
  | coe z =>
    rw [OnePoint.nhds_coe_eq, prod_map_right]
    exact tendsto_map'_iff.2 (hfin z fun h => hx (by rw [h]))

/-- The scaling `w ↦ r w`. -/
def scale (r : ℝ) (hr : r ≠ 0) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![(r : ℂ), 0; 0, 1] (by simp [det_fin_two, hr])

/-- The value of `scale` in the plane. -/
theorem scale_smul_coe {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    scale r hr • (z : OnePoint ℂ) = ((r * z : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [scale, GeneralLinearGroup.mkOfDetNeZero]

/-- The inverse scaling is the scaling seen from `∞`. -/
theorem scale_inv_smul {r : ℝ} (hr : r ≠ 0) (x : OnePoint ℂ) :
    (scale r hr)⁻¹ • x = sphereInv (scale r hr • sphereInv x) := by
  rw [inv_smul_eq_iff]
  have hinf : scale r hr • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    rw [OnePoint.smul_infty_eq_ite]
    simp [scale, GeneralLinearGroup.mkOfDetNeZero]
  induction x using OnePoint.rec with
  | infty =>
    rw [Canon.Models.RiemannSphereOnePoint.sphereInv_infty, scale_smul_coe, mul_zero,
      sphereInv_zero, hinf]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      rw [sphereInv_zero, hinf, Canon.Models.RiemannSphereOnePoint.sphereInv_infty,
        scale_smul_coe, mul_zero]
    · have h1 : (r : ℂ) * z⁻¹ ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 hr) (inv_ne_zero hz)
      rw [sphereInv_coe_of_ne hz, scale_smul_coe, sphereInv_coe_of_ne h1, scale_smul_coe,
        OnePoint.coe_eq_coe]
      have := Complex.ofReal_ne_zero.2 hr
      field_simp

/-- The parameters `a_n = 1 - 1 / (n + 2)`. -/
def nearOne (n : ℕ) : ℝ := 1 - 1 / (n + 2)

/-- The parameters lie in `(0, 1)`. -/
theorem nearOne_mem (n : ℕ) : |nearOne n| < 1 ∧ nearOne n ^ 2 ≠ 1 := by
  have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have h2 : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have h : |nearOne n| < 1 := by
    rw [nearOne, abs_lt]
    constructor <;> linarith
  refine ⟨h, fun he => ?_⟩
  have := sq_abs (nearOne n)
  nlinarith [abs_nonneg (nearOne n)]

/-- The parameters tend to `1`. -/
theorem tendsto_nearOne : Tendsto nearOne atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at h'
  exact h'


end Canon.Models.NodalDiscModel
