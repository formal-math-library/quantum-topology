/-
The framings of a linear map, up to relative sign one, are the orientations of its determinant line.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TwoOrientations
import Canon.Lemmas.Supplements.DeterminantLine.SplitBorders
import Mathlib.LinearAlgebra.Ray

/-!
# Framings and the determinant line

Let `D` be a linear map with a framing, so that its kernel and its cokernel have finite dimension.
An orientation of the determinant line `det (ker D) ⊗ (det (coker D))^*` is a ray of this line.
Every framing gives one, in such a way that two framings give the same one exactly if their relative
sign is `1`, and that a framing which splits off the kernel and the cokernel, for bases `k` and `c`,
gives the ray of `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*`.

## Main results

* `Supplements.DeterminantLine.exists_equiv_ray`: classes of framings are the orientations.
* `Supplements.DeterminantLine.finite_kernel`, `Supplements.DeterminantLine.finite_cokernel`.
-/

open SingularInstanton Module
open FloerAnalysis.Orientation (relSign_trans isFraming_stabilise stabilise stabilise_level)
open FurtherNotions.OrientationTransport (gen smul_gen_inj exists_smul_gen_eq gen_eq_smul
  finrank_eq_of_basis)
open scoped TensorProduct

noncomputable section

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {hD : IsLinearMap ℝ fun u : U0 => D u} {T0 : Submodule ℝ T}
  {Q0 : Set (U → ℝ)}

/-- The kernel of a map with a framing has finite dimension: the equations are injective on it. -/
theorem finite_kernel {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) :
    Module.Finite ℝ (kernel hD) := by
  let Q : kernel hD →ₗ[ℝ] Fin f.n → ℝ :=
    { toFun := fun x => f.Q (x : U0)
      map_add' := fun x y => hf.2.2.1 _ (x : U0).2 _ (y : U0).2
      map_smul' := fun r x => hf.2.2.2.1 r _ (x : U0).2 }
  refine Module.Finite.of_injective Q ((injective_iff_map_eq_zero Q).2 fun x hx => ?_)
  have hx0 : D ((x : U0) : U) = 0 := LinearMap.mem_ker.1 x.2
  have h0 : D 0 = 0 := hD.map_zero
  have hQ : f.Q ((x : U0) : U) = 0 := hx
  have h1 := (hf.2.2.2.2 0 T0.zero_mem 0).unique (y₁ := (((x : U0) : U), 0)) (y₂ := (0, 0))
    ⟨(x : U0).2, by simp [Border.extend, hx0, hQ]⟩
    ⟨U0.zero_mem, by simp [Border.extend, h0, hf.Q_zero U0.zero_mem]⟩
  exact Subtype.ext (Subtype.ext (congrArg Prod.fst h1))

/-- The cokernel of a map with a framing has finite dimension: the vectors span it. -/
theorem finite_cokernel {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) :
    Module.Finite ℝ (T0 ⧸ image hD T0) := by
  refine Module.Finite.of_surjective ((image hD T0).mkQ ∘ₗ
    Fintype.linearCombination ℝ fun j => (⟨f.ψ j, hf.1 j⟩ : T0)) fun y => ?_
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := hf.2.2.2.2 t t.2 0
  have h1 : D u + ∑ j, p j • f.ψ j = t := congrArg Prod.fst hx
  refine ⟨p, ((Submodule.Quotient.eq _).2 ?_)⟩
  refine ⟨-⟨u, hu⟩, ?_⟩
  have h2 : D ((-⟨u, hu⟩ : U0) : U) = -D u := hD.map_neg ⟨u, hu⟩
  refine h2.trans ?_
  simp [Fintype.linearCombination_apply, ← h1]

/-- The generator of two bases, with a sign, is not zero. -/
theorem smul_gen_ne_zero {p q : ℕ} (k : Basis (Fin p) ℝ (kernel hD))
    (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)) {r : ℝ} (hr : r ≠ 0) : r • gen k c ≠ 0 := fun h =>
  hr ((smul_gen_inj k c).1 (h.trans (zero_smul ℝ _).symm))

variable (hD T0) in
/-- **The framings up to relative sign one are the orientations of the determinant line.**  The
class of a framing `f` is the ray of `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*` times the relative sign of `f`
and the framing that splits off the kernel and the cokernel for the bases `k` and `c`. -/
theorem exists_equiv_ray (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (h0 : (fun _ => 0) ∈ Q0)
    {f₀ : Border U T} (hf₀ : f₀.IsFraming D U0 T0 Q0) :
    ∃ e : (Quot fun f g : {f : Border U T // f.IsFraming D U0 T0 Q0} =>
        relSign D U0 T0 Q0 f.1 g.1 = 1) ≃ Ray ℝ (Line hD T0),
      ∀ (f : {f : Border U T // f.IsFraming D U0 T0 Q0}) (p q : ℕ)
        (k : Basis (Fin p) ℝ (kernel hD)) (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0))
        (ψ : Fin q → T0) (Q : U →ₗ[ℝ] Fin p → ℝ), IsSplit k c ψ Q →
        ∃ h : (relSign D U0 T0 Set.univ f.1 (border ψ Q) : ℝ) • gen k c ≠ 0,
          e (Quot.mk _ f) = rayOfNeZero ℝ _ h := by
  have := finite_kernel (hD := hD) hf₀
  have := finite_cokernel (hD := hD) hf₀
  have hu : ∀ {f : Border U T}, f.IsFraming D U0 T0 Q0 → f.IsFraming D U0 T0 Set.univ :=
    fun hf => ⟨hf.1, fun _ => trivial, hf.2.2⟩
  have hsq : ∀ {f g : Border U T}, f.IsFraming D U0 T0 Set.univ → g.IsFraming D U0 T0 Set.univ →
      relSign D (U0 : Set U) T0 Set.univ f g * relSign D U0 T0 Set.univ f g = 1 := fun hf hg => by
    conv_lhs => enter [2]; rw [relSign_comm hD]
    rw [relSign_trans hD hf hg hf]
    exact relSign_self hf U0.zero_mem T0.zero_mem hD.map_zero
  let k₀ := finBasis ℝ (kernel hD)
  let c₀ := finBasis ℝ (T0 ⧸ image hD T0)
  obtain ⟨ψ₀, Q₀, h₀⟩ := exists_isSplit k₀ c₀
  have hs₀ := isFraming_split h₀
  set s₀ := border ψ₀ Q₀
  -- the sign of a framing against the split one
  let r : {f : Border U T // f.IsFraming D U0 T0 Q0} → ℝ := fun f =>
    relSign D U0 T0 Set.univ f.1 s₀
  have hr : ∀ f, r f * r f = 1 := fun f => by
    simp only [r]
    exact_mod_cast hsq (hu f.2) hs₀
  have hr0 : ∀ f, r f ≠ 0 := fun f h => by simpa [h] using hr f
  have hrel : ∀ f g : {f : Border U T // f.IsFraming D U0 T0 Q0},
      relSign D U0 T0 Q0 f.1 g.1 = 1 ↔ r f = r g := fun f g => by
    rw [FarFloer.Taubes.relSign_eq_univ f.2 g.2, ← relSign_trans hD (hu f.2) hs₀ (hu g.2),
      relSign_comm hD (f := s₀)]
    have h1 := hr f
    have h2 := hr g
    have h3 : relSign D U0 T0 Set.univ f.1 s₀ * relSign D U0 T0 Set.univ g.1 s₀ = 1 ↔
        r f * r g = 1 := by
      simp only [r]
      exact_mod_cast Iff.rfl
    rw [h3]
    constructor
    · intro h
      linear_combination r g * h - r f * h2
    · intro h
      rw [h, h2]
  let F : (Quot fun f g : {f : Border U T // f.IsFraming D U0 T0 Q0} =>
      relSign D U0 T0 Q0 f.1 g.1 = 1) → Ray ℝ (Line hD T0) :=
    Quot.lift (fun f => rayOfNeZero ℝ (r f • gen k₀ c₀) (smul_gen_ne_zero k₀ c₀ (hr0 f)))
      fun f g h => by simp only [(hrel f g).1 h]
  have hinj : Function.Injective F := fun x y => by
    induction x using Quot.inductionOn with | _ f
    induction y using Quot.inductionOn with | _ g
    intro h
    have h1 := (ray_eq_iff (smul_gen_ne_zero k₀ c₀ (hr0 f)) (smul_gen_ne_zero k₀ c₀ (hr0 g))).1 h
    have h2 : r g • gen k₀ c₀ = (r g * r f) • r f • gen k₀ c₀ := by
      rw [smul_smul, mul_assoc, hr, mul_one]
    rw [h2, sameRay_smul_right_iff_of_ne (smul_gen_ne_zero k₀ c₀ (hr0 f))
      (mul_ne_zero (hr0 g) (hr0 f))] at h1
    refine Quot.sound ((hrel f g).2 ?_)
    rcases mul_self_eq_one_iff.1 (hr f) with hf | hf <;>
      rcases mul_self_eq_one_iff.1 (hr g) with hg | hg <;> rw [hf, hg] at h1 ⊢ <;> norm_num at h1
  have hsurj : Function.Surjective F := fun x => by
    induction x using Module.Ray.ind with | _ v hv
    obtain ⟨t, rfl⟩ := exists_smul_gen_eq k₀ c₀ v
    have ht : t ≠ 0 := fun h => hv (by rw [h, zero_smul])
    have h1 := isFraming_stabilise h0 hf₀ 1
    let i : Fin (stabilise f₀ 1).n := ⟨f₀.n, by
      rw [(stabilise_level f₀ 1).2]; exact f₀.n.lt_succ_self⟩
    have h2 := relSign_negRow h1 hQ U0.zero_mem T0.zero_mem hD.map_zero i
    let f : {f : Border U T // f.IsFraming D U0 T0 Q0} := ⟨_, h1⟩
    let g : {f : Border U T // f.IsFraming D U0 T0 Q0} := ⟨_, h1.negRow hQ i⟩
    have h3 : r g ≠ r f := fun h => by
      have := (hrel g f).2 h
      rw [h2] at this
      omega
    obtain ⟨l, hl⟩ : ∃ l, 0 < r l * t := by
      have h4 : r g = -r f := by
        rcases mul_self_eq_one_iff.1 (hr f) with hf | hf <;>
          rcases mul_self_eq_one_iff.1 (hr g) with hg | hg <;> rw [hf, hg] at h3 ⊢ <;>
          simp at h3 ⊢
      rcases (mul_ne_zero (hr0 f) ht).lt_or_gt with h | h
      · exact ⟨g, by rw [h4]; linarith⟩
      · exact ⟨f, h⟩
    exact ⟨Quot.mk _ l, (ray_eq_iff _ _).2 (sameRay_smul_smul_of_mul_nonneg hl.le)⟩
  refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun f p q k c ψ Q h => ?_⟩
  obtain rfl := (finrank_eq_of_basis k).symm
  obtain rfl := (finrank_eq_of_basis c).symm
  have h1 : (relSign D U0 T0 Set.univ f.1 (border ψ Q) : ℝ) • gen k c =
      (r f * |k₀.det k * c.det c₀|) • gen k₀ c₀ := by
    rw [← relSign_trans hD (hu f.2) hs₀ (isFraming_split h), relSign_split h₀ h,
      gen_eq_smul k₀ k c₀ c, smul_smul]
    congr 1
    push_cast
    rw [mul_assoc, ← sign_mul_self (k₀.det k * c.det c₀)]
  have h2 : 0 < |k₀.det k * c.det c₀| := abs_pos.2 (mul_ne_zero (k₀.isUnit_det k).ne_zero
    (c.isUnit_det c₀).ne_zero)
  refine ⟨h1 ▸ smul_gen_ne_zero k₀ c₀ (mul_ne_zero (hr0 f) h2.ne'), (ray_eq_iff _ _).2 ?_⟩
  rw [h1]
  refine sameRay_smul_smul_of_mul_nonneg ?_
  rw [← mul_assoc, hr, one_mul]
  exact h2.le

end Supplements.DeterminantLine
