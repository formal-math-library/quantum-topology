/-
Cup products of cochains on the nerve and wedge products of their forms.
-/
import Canon.Lemmas.Manifold.CechDeRham.Nerve
import Canon.Lemmas.Manifold.CechDeRham.WedgeTwo
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The product of two-cocycles

For the doubled partition `ρ_a ρ_b` the form of `c (a₀, a₁, a₂) e (b₂, b₃, b₄)` is exactly the
wedge of the forms of `c` and `e` when `e` is a cocycle.  Moving the second factor to the first
index changes it by the form of a coboundary.

## Main definitions

* `CechDeRham.cupTwo`: the product `c (v₀, v₁, v₂) e (v₂, v₃, v₄)`.

## Main results

* `CechDeRham.cochainForm_mul_cup`: the exact product formula.
* `CechDeRham.exists_wedgeForms_cochainForm`: the wedge is the form of the cup product up to an
  exact form.
-/

open Set Finset
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Type*} [Fintype A] {ρ : A → M → ℝ}

/-- A map applied to a triple. -/
theorem comp_vec_three {Y Z : Type*} (r : Y → Z) (x y z : Y) :
    r ∘ ![x, y, z] = ![r x, r y, r z] := by
  funext i
  fin_cases i <;> rfl

/-- The cup product of two cochains of degree two on tuples. -/
def cupTwo {X R : Type*} [CommRing R] (c e : (Fin 3 → X) → R) (v : Fin 5 → X) : R :=
  c ![v 0, v 1, v 2] * e ![v 2, v 3, v 4]

variable (I) in
omit [IsManifold I ∞ M] in
/-- The doubled partition. -/
theorem IsPartition.mul (hρ : IsPartition I ρ) :
    IsPartition I fun (q : A × A) x => ρ q.1 x * ρ q.2 x :=
  ⟨fun q => (hρ.smooth q.1).mul (hρ.smooth q.2), fun x => by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, hρ.sum_eq]⟩

omit [IsManifold I ∞ M] in
/-- The doubled partition refines the partition along the first index. -/
theorem sum_filter_fst [DecidableEq A] (hρ : IsPartition I ρ) (a : A) (x : M) :
    ∑ q ∈ univ.filter (fun q : A × A => q.1 = a), ρ q.1 x * ρ q.2 x = ρ a x := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a (fun b _ hb => by simp [hb])
    (by simp)]
  simp [← Finset.mul_sum, hρ.sum_eq]

omit [IsManifold I ∞ M] in
/-- The doubled partition refines the partition along the second index. -/
theorem sum_filter_snd [DecidableEq A] (hρ : IsPartition I ρ) (a : A) (x : M) :
    ∑ q ∈ univ.filter (fun q : A × A => q.2 = a), ρ q.1 x * ρ q.2 x = ρ a x := by
  rw [Finset.sum_filter, Fintype.sum_prod_type_right, Finset.sum_eq_single a
    (fun b _ hb => by simp [hb]) (by simp)]
  simp [← Finset.sum_mul, hρ.sum_eq]

omit [Fintype A] in
/-- A point in the support of a product lies in both supports. -/
theorem mem_tsupport_of_mul {q : A × A} {x : M}
    (h : x ∈ tsupport fun y => ρ q.1 y * ρ q.2 y) :
    x ∈ tsupport (ρ q.1) ∧ x ∈ tsupport (ρ q.2) :=
  ⟨tsupport_mul_subset_left h, tsupport_mul_subset_right h⟩

/-- **The exact product formula.** -/
theorem cochainForm_mul_cup (hρ : IsPartition I ρ) (c e : (Fin 3 → A) → ℝ)
    (he : ∀ x, ∀ a : Fin 4 → A, (∀ i, x ∈ tsupport (ρ (a i))) → coboundary e a = 0) :
    cochainForm I (fun (q : A × A) x => ρ q.1 x * ρ q.2 x) 4
        (fun v => c ![(v 0).1, (v 1).1, (v 2).1] * e ![(v 2).2, (v 3).2, (v 4).2]) =
      wedgeForms (cochainForm I ρ 2 c) (cochainForm I ρ 2 e) := by
  classical
  set P : A × A → M → ℝ := fun q x => ρ q.1 x * ρ q.2 x with hP
  set T : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := cochainForm I ρ 2 e with hT
  have hPp := hρ.mul I
  have hd : ∀ a, MDifferentiable I 𝓘(ℝ, ℝ) (ρ a) := fun a => (hρ.smooth a).mdifferentiable (by simp)
  -- the last two indices
  have step34 : ∀ (r : ℝ) (b₂ : A),
      tupleForm I P 2 (fun s => r * e ![b₂, (s 0).2, (s 1).2]) =
        r • tupleForm I ρ 2 fun s => e (Fin.cons b₂ s) := by
    intro r b₂
    rw [← tupleForm_comp (π := Prod.snd) hPp (sum_filter_snd hρ) fun s => e (Fin.cons b₂ s),
      ← tupleForm_smul]
    congr 1
    funext s
    have h : (Fin.cons b₂ (Prod.snd ∘ s) : Fin 3 → A) = ![b₂, (s 0).2, (s 1).2] := by
      funext i
      fin_cases i <;> rfl
    simp [h]
  -- the third index
  have hclosed : ∀ x, tupleForm I ρ 3 e x = 0 := fun x => by
    rw [← hρ.extDeriv_cochainForm_eq, hρ.extDeriv_cochainForm_eq_zero he]
    rfl
  have step2 : ∀ a₀ a₁ : A,
      tupleForm I P 3 (fun s => c ![a₀, a₁, (s 0).1] * e ![(s 0).2, (s 1).2, (s 2).2]) =
        ∑ a₂, c ![a₀, a₁, a₂] • diffWedge I (ρ a₂) T := by
    intro a₀ a₁
    funext x
    rw [tupleForm_succ, Finset.sum_apply, Finset.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    have h : ∀ b₂, (fun t : Fin 2 → A × A =>
        c ![a₀, a₁, ((Fin.cons (a₂, b₂) t : Fin 3 → A × A) 0).1] *
          e ![((Fin.cons (a₂, b₂) t : Fin 3 → A × A) 0).2,
            ((Fin.cons (a₂, b₂) t : Fin 3 → A × A) 1).2,
            ((Fin.cons (a₂, b₂) t : Fin 3 → A × A) 2).2]) =
        fun t => c ![a₀, a₁, a₂] * e ![b₂, (t 0).2, (t 1).2] := fun b₂ => rfl
    simp only [h, step34, diffWedge_smul, Pi.smul_apply, ← Finset.smul_sum]
    congr 1
    simp only [hP, diffWedge_mul (hd a₂) (hd _), Finset.sum_add_distrib, ← Finset.smul_sum]
    have h3 := hclosed x
    rw [tupleForm_succ, Finset.sum_apply] at h3
    rw [h3, smul_zero, zero_add]
    -- the weighted sum over the second index is the form of `e`
    have h4 : ∀ b, ρ b x • diffWedge I (ρ a₂) (tupleForm I ρ 2 fun s => e (Fin.cons b s)) x =
        diffWedge I (ρ a₂) ((ρ b x) • tupleForm I ρ 2 fun s => e (Fin.cons b s)) x := fun b => by
      rw [diffWedge_smul]
      rfl
    simp only [h4]
    rw [← Finset.sum_apply, show (∑ b, diffWedge I (ρ a₂) ((ρ b x) • tupleForm I ρ 2 fun s =>
        e (Fin.cons b s))) = diffWedge I (ρ a₂) (∑ b, (ρ b x) • tupleForm I ρ 2 fun s =>
        e (Fin.cons b s)) from
      (map_sum (AddMonoidHom.mk' (diffWedge I (ρ a₂)) fun u w => diffWedge_add _) _ _).symm]
    exact diffWedge_congr rfl (by simp [hT, cochainForm])
  -- the second index
  have step1 : ∀ a₀ : A,
      tupleForm I P 4 (fun s =>
        c ![a₀, (s 0).1, (s 1).1] * e ![(s 1).2, (s 2).2, (s 3).2]) =
        ∑ a₁, ∑ a₂, c ![a₀, a₁, a₂] • diffWedge I (ρ a₁) (diffWedge I (ρ a₂) T) := by
    intro a₀
    rw [tupleForm_succ, ← sum_fiberwise univ Prod.fst]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    have h : ∀ q ∈ univ.filter (fun q : A × A => q.1 = a₁),
        tupleForm I P 3 (fun t => c ![a₀, ((Fin.cons q t : Fin 4 → A × A) 0).1,
            ((Fin.cons q t : Fin 4 → A × A) 1).1] *
          e ![((Fin.cons q t : Fin 4 → A × A) 1).2, ((Fin.cons q t : Fin 4 → A × A) 2).2,
            ((Fin.cons q t : Fin 4 → A × A) 3).2]) =
          ∑ a₂, c ![a₀, a₁, a₂] • diffWedge I (ρ a₂) T := by
      intro q hq
      rw [← (Finset.mem_filter.1 hq).2]
      exact step2 a₀ q.1
    rw [Finset.sum_congr rfl fun q hq => by rw [h q hq],
      ← diffWedge_sum_left _ fun q _ => hPp.smooth q]
    simp only [sum_filter_fst hρ, ← diffWedge_smul]
    exact map_sum (AddMonoidHom.mk' (diffWedge I (ρ a₁)) fun u w => diffWedge_add _) _ _
  -- the first index, and the wedge
  funext x
  rw [cochainForm, Finset.sum_apply, ← sum_fiberwise univ Prod.fst]
  conv_rhs => rw [cochainForm, wedgeForms_sum_left, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  have h : ∀ q ∈ univ.filter (fun q : A × A => q.1 = a₀),
      tupleForm I P 4 (fun t => c ![((Fin.cons q t : Fin 5 → A × A) 0).1,
          ((Fin.cons q t : Fin 5 → A × A) 1).1, ((Fin.cons q t : Fin 5 → A × A) 2).1] *
        e ![((Fin.cons q t : Fin 5 → A × A) 2).2, ((Fin.cons q t : Fin 5 → A × A) 3).2,
          ((Fin.cons q t : Fin 5 → A × A) 4).2]) x =
        (∑ a₁, ∑ a₂, c ![a₀, a₁, a₂] • diffWedge I (ρ a₁) (diffWedge I (ρ a₂) T)) x := by
    intro q hq
    rw [← (Finset.mem_filter.1 hq).2]
    exact congrFun (step1 q.1) x
  rw [Finset.sum_congr rfl fun q hq => by rw [h q hq], ← Finset.sum_smul]
  simp only [hP, sum_filter_fst hρ, wedgeForms_smul_left]
  congr 1
  rw [Finset.sum_apply, tupleForm_succ, wedgeForms_sum_left, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_apply, tupleForm_succ,
    show diffWedge I (ρ a₁) (∑ a₂, diffWedge I (ρ a₂) (tupleForm I ρ 0 fun t => c (Fin.cons a₀
      (Fin.cons a₁ (Fin.cons a₂ t))))) = ∑ a₂, c ![a₀, a₁, a₂] •
        diffWedge I (ρ a₁) (differential I (ρ a₂)) from ?_,
    wedgeForms_sum_left, Finset.sum_apply]
  · refine Finset.sum_congr rfl fun a₂ _ => ?_
    have hw := wedgeForms_smul_left (fun _ : M => c ![a₀, a₁, a₂])
      (diffWedge I (ρ a₁) (differential I (ρ a₂))) T
    rw [Pi.smul_apply, ← wedgeForms_diffWedge]
    exact (congrFun hw x).symm
  · have hone : ∀ f : M → ℝ, diffWedge I f (functionForm I fun _ : M => (1 : ℝ)) =
        differential I f := fun f => by
      funext y
      ext v
      have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
      rw [diffWedge_apply, hv]
      simp [functionForm]
    rw [show diffWedge I (ρ a₁) (∑ a₂, diffWedge I (ρ a₂) (tupleForm I ρ 0 fun t => c (Fin.cons a₀
        (Fin.cons a₁ (Fin.cons a₂ t))))) = _ from
      map_sum (AddMonoidHom.mk' (diffWedge I (ρ a₁)) fun u w => diffWedge_add _) _ _]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [AddMonoidHom.mk'_apply, tupleForm, diffWedge_smul, hone]
    rfl

/-- The coboundary of a product of a two-cochain and a one-cochain. -/
theorem coboundary_mul {X R : Type*} [CommRing R] (c : (Fin 3 → X) → R) (h : (Fin 2 → X) → R)
    (v : Fin 5 → X) :
    coboundary (fun w : Fin 4 → X => c ![w 0, w 1, w 2] * h ![w 2, w 3]) v =
      coboundary c ![v 0, v 1, v 2, v 3] * h ![v 3, v 4] +
        c ![v 0, v 1, v 2] * coboundary h ![v 2, v 3, v 4] := by
  have c5 : ∀ u : (Fin 4 → X) → R, coboundary u v = u ![v 1, v 2, v 3, v 4] -
      u ![v 0, v 2, v 3, v 4] + u ![v 0, v 1, v 3, v 4] - u ![v 0, v 1, v 2, v 4] +
        u ![v 0, v 1, v 2, v 3] := fun u => by
    refine (Fin.sum_univ_five _).trans ?_
    rw [show Fin.removeNth (0 : Fin 5) v = ![v 1, v 2, v 3, v 4] by funext i; fin_cases i <;> rfl,
      show Fin.removeNth (1 : Fin 5) v = ![v 0, v 2, v 3, v 4] by funext i; fin_cases i <;> rfl,
      show Fin.removeNth (2 : Fin 5) v = ![v 0, v 1, v 3, v 4] by funext i; fin_cases i <;> rfl,
      show Fin.removeNth (3 : Fin 5) v = ![v 0, v 1, v 2, v 4] by funext i; fin_cases i <;> rfl,
      show Fin.removeNth (4 : Fin 5) v = ![v 0, v 1, v 2, v 3] by funext i; fin_cases i <;> rfl]
    simp [pow_succ]
    ring
  have c4 : ∀ p q r s : X, coboundary c ![p, q, r, s] =
      c ![q, r, s] - c ![p, r, s] + c ![p, q, s] - c ![p, q, r] := fun p q r s => by
    refine (Fin.sum_univ_four _).trans ?_
    rw [show Fin.removeNth (0 : Fin 4) ![p, q, r, s] = ![q, r, s] by funext i; fin_cases i <;> rfl,
      show Fin.removeNth (1 : Fin 4) ![p, q, r, s] = ![p, r, s] by funext i; fin_cases i <;> rfl,
      show Fin.removeNth (2 : Fin 4) ![p, q, r, s] = ![p, q, s] by funext i; fin_cases i <;> rfl,
      show Fin.removeNth (3 : Fin 4) ![p, q, r, s] = ![p, q, r] by funext i; fin_cases i <;> rfl]
    simp [pow_succ]
    ring
  have c3 : ∀ p q r : X, coboundary h ![p, q, r] = h ![q, r] - h ![p, r] + h ![p, q] :=
    fun p q r => by
    refine (Fin.sum_univ_three _).trans ?_
    rw [show Fin.removeNth (0 : Fin 3) ![p, q, r] = ![q, r] by funext i; fin_cases i <;> rfl,
      show Fin.removeNth (1 : Fin 3) ![p, q, r] = ![p, r] by funext i; fin_cases i <;> rfl,
      show Fin.removeNth (2 : Fin 3) ![p, q, r] = ![p, q] by funext i; fin_cases i <;> rfl]
    simp
    ring
  rw [c5, c4, c3]
  simp
  ring

/-- **The wedge of the forms of two cocycles is the form of their cup product up to an exact
form.** -/
theorem exists_wedgeForms_cochainForm {X : Type*} (hρ : IsPartition I ρ) (p : A → X)
    (c e : (Fin 3 → X) → ℝ)
    (hc : ∀ x, ∀ v : Fin 4 → X, (∀ i, ∃ a, x ∈ tsupport (ρ a) ∧ p a = v i) → coboundary c v = 0)
    (he : ∀ x, ∀ v : Fin 4 → X, (∀ i, ∃ a, x ∈ tsupport (ρ a) ∧ p a = v i) → coboundary e v = 0) :
    ∃ γ : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ, IsSmoothForm I γ ∧
      wedgeForms (cochainForm I ρ 2 fun a => c (p ∘ a)) (cochainForm I ρ 2 fun a => e (p ∘ a)) =
        cochainForm I ρ 4 (fun a => cupTwo c e (p ∘ a)) + extDeriv I γ := by
  classical
  have hPp := hρ.mul I
  set f : A × A → X := fun q => p q.1 with hf
  set g : A × A → X := fun q => p q.2 with hg
  set u : (Fin 4 → A × A) → ℝ := fun v =>
    c ![f (v 0), f (v 1), f (v 2)] * prism f g 2 e ![v 2, v 3] with hu
  refine ⟨cochainForm I (fun (q : A × A) x => ρ q.1 x * ρ q.2 x) 3 u,
    hPp.isSmoothForm_cochainForm u, ?_⟩
  rw [← cochainForm_mul_cup hρ _ _ fun x a ha => he x (p ∘ a) fun i => ⟨a i, ha i, rfl⟩,
    ← cochainForm_comp (π := Prod.fst) hPp (sum_filter_fst hρ), hPp.extDeriv_cochainForm,
    ← cochainForm_add]
  funext x
  refine cochainForm_congr fun v hv => ?_
  have hsupp : ∀ i, x ∈ tsupport (ρ (v i).1) ∧ x ∈ tsupport (ρ (v i).2) :=
    fun i => mem_tsupport_of_mul (hv i)
  rw [Pi.add_apply, hu, show coboundary (fun w : Fin 4 → A × A =>
      c ![f (w 0), f (w 1), f (w 2)] * prism f g 2 e ![w 2, w 3]) v =
    coboundary (fun w : Fin 3 → A × A => c (f ∘ w)) ![v 0, v 1, v 2, v 3] *
        prism f g 2 e ![v 3, v 4] +
      c (f ∘ ![v 0, v 1, v 2]) * coboundary (prism f g 2 e) ![v 2, v 3, v 4] from ?_]
  swap
  · rw [← coboundary_mul (fun w => c (f ∘ w)) (prism f g 2 e) v]
    simp only [comp_vec_three]
  have hc0 : coboundary c (f ∘ ![v 0, v 1, v 2, v 3]) = 0 := hc x _ fun i => by
    fin_cases i
    exacts [⟨_, (hsupp 0).1, rfl⟩, ⟨_, (hsupp 1).1, rfl⟩, ⟨_, (hsupp 2).1, rfl⟩,
      ⟨_, (hsupp 3).1, rfl⟩]
  have hs3 : ∀ j : Fin 3, ∃ k, (![v 2, v 3, v 4] : Fin 3 → A × A) j = v k := fun j => by
    fin_cases j
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  have he0 : prism f g 3 (coboundary e) ![v 2, v 3, v 4] = 0 :=
    prism_eq_zero f g fun w hw => he x w fun i => by
      obtain ⟨j, hj⟩ := hw i
      obtain ⟨k, hk⟩ := hs3 j
      rw [hk] at hj
      rcases hj with hj | hj
      exacts [⟨_, (hsupp k).1, hj.symm⟩, ⟨_, (hsupp k).2, hj.symm⟩]
  have hp := coboundary_prism f g e ![v 2, v 3, v 4]
  rw [he0, add_zero, show g ∘ ![v 2, v 3, v 4] = ![g (v 2), g (v 3), g (v 4)] from
    comp_vec_three g (v 2) (v 3) (v 4), show f ∘ ![v 2, v 3, v 4] = ![f (v 2), f (v 3), f (v 4)]
    from comp_vec_three f (v 2) (v 3) (v 4)] at hp
  rw [coboundary_comp, hc0, zero_mul, zero_add, hp, cupTwo]
  simp only [hf, hg, comp_vec_three, Function.comp_apply]
  ring

end CechDeRham
