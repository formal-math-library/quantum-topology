import Canon.Other.Proofs.Knot.Surface.BandLink
import Canon.Other.Proofs.Lemmas.Knot.MarkedPlane
import Canon.Other.Proofs.Lemmas.Knot.PlaneExamples
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Band links over plane diagrams

A plane diagram is drawn in `ℝ² × ℝ` by giving every component a height that puts the upper
branch higher at each crossing; the bands are vertical. The figure of eight
with its two heights is the basic example.
-/

noncomputable section

open scoped Manifold ContDiff
open Module Set

namespace Canon

/-- The plane times the line has dimension three. -/
lemma finrank_space : finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
  simp [Module.finrank_prod, Module.finrank_self]

/-- The standard frame of `ℝ² × ℝ`. -/
def spaceBasis : Basis (Fin 3) ℝ ((ℝ × ℝ) × ℝ) :=
  (((Basis.finTwoProd ℝ).prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv)

/-- The standard orientation of `ℝ² × ℝ`. -/
def spaceOrientation : ManifoldOrientation 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) :=
  ManifoldOrientation.ofVectorSpace (spaceBasis.reindex (finCongr finrank_space.symm)).orientation

lemma spaceBasis_det (u v w : (ℝ × ℝ) × ℝ) :
    spaceBasis.det ![u, v, w] = u.1.1 * v.1.2 * w.2 - u.1.1 * w.1.2 * v.2 -
      v.1.1 * u.1.2 * w.2 + v.1.1 * w.1.2 * u.2 + w.1.1 * u.1.2 * v.2 - w.1.1 * v.1.2 * u.2 := by
  have h : ∀ x : (ℝ × ℝ) × ℝ, (spaceBasis.repr x : Fin 3 → ℝ) = ![x.1.1, x.1.2, x.2] := fun x => by
    have e0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = .inl 0 := rfl
    have e1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = .inl 1 := rfl
    have e2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = .inr 0 := rfl
    funext k
    fin_cases k <;> simp [spaceBasis, e0, e1, e2]
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, h]

lemma isPositiveFrame_space (x : (ℝ × ℝ) × ℝ) (u v : (ℝ × ℝ) × ℝ) (c : ℝ) :
    IsPositiveFrame (spaceOrientation.orient x)
        (fun k => ![u, v, ((0, 0), c)] (Fin.cast finrank_space k)) ↔
      0 < Link.planeCross u.1 v.1 * c := by
  rw [spaceOrientation, ManifoldOrientation.ofVectorSpace, Basis.isPositiveFrame_orientation,
    Basis.det_reindex]
  have : (fun k => ![u, v, (((0 : ℝ), (0 : ℝ)), c)] (Fin.cast finrank_space k)) ∘
      (finCongr finrank_space.symm) = ![u, v, ((0, 0), c)] := by
    funext k
    simp [Fin.cast]
  rw [this, spaceBasis_det, Link.planeCross]
  constructor <;> intro h <;> linarith

/-- A path in a fibre with nowhere zero velocity strictly between `0` and `1` rises at
an intermediate time exactly when it ends higher. -/
lemma deriv_pos_iff_lt {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z)
    (h0 : ∀ s ∈ Ioo (0 : ℝ) 1, deriv z s ≠ 0) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    0 < deriv z m ↔ z 0 < z 1 := by
  have hc := (hz.continuous_deriv (by simp)).continuousOn (s := Ioo (0 : ℝ) 1)
  obtain ⟨c, hcm, hslope⟩ := exists_deriv_eq_slope z (zero_lt_one' ℝ) hz.continuous.continuousOn
    (hz.differentiable (by simp)).differentiableOn
  rw [sub_zero, div_one] at hslope
  constructor <;> intro h
  · by_contra hle
    obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioo.intermediate_value hcm hm hc
      ⟨(by linarith : deriv z c ≤ 0), h.le⟩
    exact h0 y hy hy0
  · by_contra hle
    obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioo.intermediate_value hm hcm hc
      ⟨not_lt.1 hle, (by linarith : 0 ≤ deriv z c)⟩
    exact h0 y hy hy0

namespace PlaneDiagram

/-- Heights over a plane diagram that put the upper branch higher at each crossing. -/
structure IsHeight (D : PlaneDiagram) (z : Fin D.numComponents → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (z i)
  periodic : ∀ i, Function.Periodic (z i) 1
  ne : ∀ p q : Fin D.numComponents × ℝ, D.curve p.1 p.2 = D.curve q.1 q.2 → ¬SameParam p q →
    z p.1 p.2 ≠ z q.1 q.2
  over : ∀ p q : Fin D.numComponents × ℝ, D.curve p.1 p.2 = D.curve q.1 q.2 → ¬SameParam p q →
    (D.IsOver p.1 p.2 ↔ z q.1 q.2 < z p.1 p.2)

variable (D : PlaneDiagram)

/-- The components lifted to the given heights, with the given band vectors. -/
def liftBand (z : Fin D.numComponents → ℝ → ℝ)
    (v : Fin D.numComponents → ℝ → (ℝ × ℝ) × ℝ) (i : Fin D.numComponents) (t : ℝ) :
    TangentBundle 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) := ⟨(D.curve i t, z i t), v i t⟩

lemma hasDerivAt_lift {z : Fin D.numComponents → ℝ → ℝ} (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (i : Fin D.numComponents) (t : ℝ) :
    HasDerivAt (fun u => (D.curve i u, z i u)) (deriv (D.curve i) t, deriv (z i) t) t :=
  ((D.smooth i).differentiable (by simp) t).hasDerivAt.prodMk
    ((hz i).differentiable (by simp) t).hasDerivAt

lemma isBandFamily_lift {z : Fin D.numComponents → ℝ → ℝ} (hz : D.IsHeight z)
    {v : Fin D.numComponents → ℝ → (ℝ × ℝ) × ℝ} (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hvp : ∀ i, Function.Periodic (v i) 1)
    (hind : ∀ i t, LinearIndependent ℝ
      ![((deriv (D.curve i) t, deriv (z i) t) : (ℝ × ℝ) × ℝ), v i t]) :
    IsBandFamily (D.liftBand z v) := by
  refine ⟨fun i => (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, (ℝ × ℝ) × ℝ)) (n := ∞)).comp (contMDiff_iff_contDiff.2
        ((((D.smooth i).prodMk (hz.smooth i))).prodMk (hv i)) :
          ContMDiff 𝓘(ℝ) 𝓘(ℝ, ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) ∞ _),
    fun i => .inl fun t => ?_, fun i j s t h => ?_, fun i t => ?_⟩
  · simp only [liftBand]
    rw [D.periodic i t, hz.periodic i t, hvp i t]
  · have hxy : D.curve i s = D.curve j t ∧ z i s = z j t := Prod.mk.injEq .. ▸ h
    by_contra hne
    exact hz.ne (i, s) (j, t) hxy.1 hne hxy.2
  · have e : (curveVelocity 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun u => (D.curve i u, z i u)) t : (ℝ × ℝ) × ℝ) =
        (deriv (D.curve i) t, deriv (z i) t) := by
      rw [curveVelocity, mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun u => (D.curve i u, z i u)) (x := t)).trans
        (D.hasDerivAt_lift hz.smooth i t).deriv
    change LinearIndependent ℝ (M := (ℝ × ℝ) × ℝ) ![curveVelocity 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (fun u => (D.curve i u, z i u)) t, v i t]
    rw [e]
    exact hind i t

/-- The lift with vertical bands. -/
def verticalLift {z : Fin D.numComponents → ℝ → ℝ} (hz : D.IsHeight z) :
    BandLink 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) where
  numComponents := D.numComponents
  band := D.liftBand z fun _ _ => ((0, 0), 1)
  isBandFamily := D.isBandFamily_lift hz (fun _ => contDiff_const) (fun _ _ => rfl) fun i t => by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h1 : a • deriv (D.curve i) t = 0 := by
      have h := congrArg Prod.fst hab
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, ← Prod.zero_eq_mk, smul_zero,
        add_zero] at h
      exact h
    have ha := (smul_eq_zero.1 h1).resolve_right (D.deriv_ne_zero i t)
    have h2 := congrArg Prod.snd hab
    simp [ha] at h2
    exact ⟨ha, h2⟩

/-- A path in the fibre, regular between its ends, rises at an intermediate time exactly
when it ends higher. -/
lemma fibre_path {γ : ℝ → (ℝ × ℝ) × ℝ} {x : ℝ × ℝ}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ γ) (hx : ∀ s, (γ s).1 = x)
    (hne : ∀ s ∈ Ioo (0 : ℝ) 1, curveVelocity 𝓘(ℝ, (ℝ × ℝ) × ℝ) γ s ≠ 0)
    {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, (curveVelocity 𝓘(ℝ, (ℝ × ℝ) × ℝ) γ m : (ℝ × ℝ) × ℝ) = ((0, 0), c) ∧ c ≠ 0 ∧
      (0 < c ↔ (γ 0).2 < (γ 1).2) := by
  have hd : ∀ s, (curveVelocity 𝓘(ℝ, (ℝ × ℝ) × ℝ) γ s : (ℝ × ℝ) × ℝ) =
      ((0, 0), deriv (fun u => (γ u).2) s) := fun s => by
    have h1 : HasDerivAt γ (deriv γ s) s :=
      (hγ.contDiff.differentiable (by simp) s).hasDerivAt
    have h2 := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s h1
    have h3 := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s h1
    rw [curveVelocity, mfderiv_eq_fderiv]
    refine (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := γ) (x := s)).trans (Prod.ext ?_ ?_)
    · exact (h2.congr_of_eventuallyEq (.of_forall fun u => (hx u).symm)).unique
        (hasDerivAt_const s x)
    · exact h3.deriv.symm
  have hne' : ∀ s ∈ Ioo (0 : ℝ) 1, deriv (fun u => (γ u).2) s ≠ 0 := fun s hs h0 => hne s hs (by
    show (curveVelocity 𝓘(ℝ, (ℝ × ℝ) × ℝ) γ s : (ℝ × ℝ) × ℝ) = 0
    rw [hd, h0]
    rfl)
  exact ⟨_, hd m, hne' m hm, deriv_pos_iff_lt hγ.contDiff.snd hne' hm⟩

variable {D}

open Real

/-- The height of the figure of eight: above at the branch marked as over. -/
def eightHeight (b : Bool) (_ : Fin 1) (t : ℝ) : ℝ := (if b then -1 else 1) * cos (2 * π * t)

lemma eightHeight_int (b : Bool) (i : Fin 1) (k : ℤ) :
    eightHeight b i k = if b then -1 else 1 := by
  rw [eightHeight, show 2 * π * (k : ℝ) = k * (2 * π) by ring, cos_int_mul_two_pi, mul_one]

lemma eightHeight_half (b : Bool) (i : Fin 1) (k : ℤ) :
    eightHeight b i ((k : ℝ) + 1 / 2) = if b then 1 else -1 := by
  rw [eightHeight, show 2 * π * ((k : ℝ) + 1 / 2) = π + k * (2 * π) by ring,
    cos_add_int_mul_two_pi, cos_pi]
  cases b <;> simp

lemma isOver_int (b : Bool) (i : Fin 1) (k : ℤ) : (eight b).IsOver i k ↔ b = false := by
  show (∃ l : ℤ, (k : ℝ) = l + if b then 1 / 2 else 0) ↔ _
  cases b
  · simp only [Bool.false_eq_true, if_false, iff_true]
    exact ⟨k, by simp⟩
  · simp only [if_true, Bool.true_eq_false, iff_false]
    exact fun ⟨l, hl⟩ => int_ne_half k l hl

lemma isOver_half (b : Bool) (i : Fin 1) (k : ℤ) :
    (eight b).IsOver i ((k : ℝ) + 1 / 2) ↔ b = true := by
  show (∃ l : ℤ, (k : ℝ) + 1 / 2 = l + if b then 1 / 2 else 0) ↔ _
  cases b
  · simp only [Bool.false_eq_true, if_false, iff_false, add_zero]
    exact fun ⟨l, hl⟩ => int_ne_half l k hl.symm
  · simp only [if_true, iff_true]
    exact ⟨k, rfl⟩

lemma isHeight_eight (b : Bool) : (eight b).IsHeight (eightHeight b) where
  smooth _ := contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id))
  periodic _ t := by
    simp only [eightHeight, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, cos_add_two_pi]
  ne := fun ⟨i, s⟩ ⟨j, t⟩ h hne => by
    change Fin 1 at i j
    rcases eightCurve_eq h with ⟨k, hk⟩ | ⟨k, l, hk, hl⟩ | ⟨k, l, hk, hl⟩
    · exact absurd ⟨Subsingleton.elim (α := Fin 1) i j, k, hk⟩ hne
    · subst hk hl
      show eightHeight b i (k : ℝ) ≠ eightHeight b j ((l : ℝ) + 1 / 2)
      rw [eightHeight_int, eightHeight_half]
      cases b <;> norm_num
    · subst hk hl
      show eightHeight b i ((k : ℝ) + 1 / 2) ≠ eightHeight b j (l : ℝ)
      rw [eightHeight_int, eightHeight_half]
      cases b <;> norm_num
  over := fun ⟨i, s⟩ ⟨j, t⟩ h hne => by
    change Fin 1 at i j
    rcases eightCurve_eq h with ⟨k, hk⟩ | ⟨k, l, hk, hl⟩ | ⟨k, l, hk, hl⟩
    · exact absurd ⟨Subsingleton.elim (α := Fin 1) i j, k, hk⟩ hne
    · subst hk hl
      refine (isOver_int b i k).trans ?_
      show b = false ↔ eightHeight b j ((l : ℝ) + 1 / 2) < eightHeight b i (k : ℝ)
      rw [eightHeight_int, eightHeight_half]
      cases b <;> norm_num
    · subst hk hl
      refine (isOver_half b i k).trans ?_
      show b = true ↔ eightHeight b j (l : ℝ) < eightHeight b i ((k : ℝ) + 1 / 2)
      rw [eightHeight_int, eightHeight_half]
      cases b <;> norm_num

lemma eight_double (b : Bool) :
    (eight b).toMarked.IsDouble ((0 : Fin 1), (0 : ℝ)) ((0 : Fin 1), 1 / 2) := by
  refine ⟨?_, ?_⟩
  · show eightCurve 0 = eightCurve (1 / 2)
    have h₁ := eightCurve_int 0
    have h₂ := eightCurve_half 0
    simp only [Int.cast_zero, zero_add] at h₁ h₂
    rw [h₁, h₂]
  · rintro ⟨-, k, hk⟩
    exact int_ne_half k 0 (by dsimp only at hk; push_cast; linarith)

end PlaneDiagram

end Canon
