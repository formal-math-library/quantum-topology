/-
The irreducible representations of the group of symmetries of a triangle.
-/
import Canon.RepresentationTheory.Lie.GKModule
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Irreducible

/-!
# The dual of the dihedral group of order six

The group of the symmetries of a triangle, with the discrete topology, has exactly three classes
of irreducible representations: the trivial one, the sign and the standard one of dimension two.

## Main result

* `Representation.TriangleGroup.exists_unitaryDual_three`: the three classes and their dimensions.
-/

namespace Representation.TriangleGroup

open DihedralGroup

/-- The standard representation of the symmetries of a triangle: rotations by the two conjugate
primitive cube roots of unity, reflections exchanging the two coordinates. -/
noncomputable def triangleMap : DihedralGroup 3 → Module.End ℂ (Fin 2 → ℂ)
  | r i => LinearMap.pi ![ZMod.stdAddChar i • LinearMap.proj 0,
      ZMod.stdAddChar (-i) • LinearMap.proj 1]
  | sr i => LinearMap.pi ![ZMod.stdAddChar (-i) • LinearMap.proj 1,
      ZMod.stdAddChar i • LinearMap.proj 0]

/-- The map is multiplicative. -/
noncomputable def triangleRep : Representation ℂ (DihedralGroup 3) (Fin 2 → ℂ) where
  toFun := triangleMap
  map_one' := by
    refine LinearMap.ext fun v => funext fun j => ?_
    rw [← DihedralGroup.r_zero]
    fin_cases j <;> simp [triangleMap, -DihedralGroup.r_zero]
  map_mul' a b := by
    refine LinearMap.ext fun v => funext fun j => ?_
    cases a <;> cases b <;> fin_cases j <;>
      simp [triangleMap, ← mul_assoc, ← AddChar.map_add_eq_mul, sub_eq_add_neg, add_comm]

/-- The generating rotation multiplies the coordinates by conjugate characters. -/
theorem triangleRep_apply_r (v : Fin 2 → ℂ) :
    triangleRep (r 1) v = ![ZMod.stdAddChar (1 : ZMod 3) * v 0,
      ZMod.stdAddChar (-1 : ZMod 3) * v 1] := by
  funext j; fin_cases j <;> simp [triangleRep, triangleMap]

/-- The base reflection exchanges the coordinates. -/
theorem triangleRep_apply_sr (v : Fin 2 → ℂ) :
    triangleRep (sr 0) v = ![v 1, v 0] := by
  funext j; fin_cases j <;> simp [triangleRep, triangleMap]

/-- The two characters differ at the generator. -/
theorem chi_ne : (ZMod.stdAddChar (1 : ZMod 3)) ≠ ZMod.stdAddChar (-1 : ZMod 3) :=
  fun h => absurd (ZMod.injective_stdAddChar h) (by decide)

/-- The standard representation is irreducible. -/
theorem triangleRep_isIrreducible : IsIrreducible triangleRep := by
  have hne : (⊥ : Subrepresentation triangleRep) ≠ ⊤ := fun h => by
    exact (bot_ne_top : (⊥ : Submodule ℂ (Fin 2 → ℂ)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)
  refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := fun s => ?_ }
  by_cases h0 : s.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.ext h0)
  · refine Or.inr (Subrepresentation.ext ?_)
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h0
    have hr := s.apply_mem_toSubmodule (r 1) hv
    rw [triangleRep_apply_r] at hr
    set a := ZMod.stdAddChar (1 : ZMod 3)
    set b := ZMod.stdAddChar (-1 : ZMod 3)
    have hab : a - b ≠ 0 := sub_ne_zero.2 chi_ne
    -- both coordinate parts of `v` lie in the subspace
    have hA : (![v 0, 0] : Fin 2 → ℂ) ∈ s.toSubmodule := by
      have := s.toSubmodule.smul_mem (a - b)⁻¹ (s.toSubmodule.sub_mem hr (s.toSubmodule.smul_mem b hv))
      convert this using 1
      funext j; fin_cases j <;> simp [Pi.smul_apply, Matrix.vecHead, Matrix.vecTail]
      field_simp
    have hB : (![0, v 1] : Fin 2 → ℂ) ∈ s.toSubmodule := by
      convert s.toSubmodule.sub_mem hv hA using 1
      funext j; fin_cases j <;> simp
    have he : (![1, 0] : Fin 2 → ℂ) ∈ s.toSubmodule := by
      by_cases h : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 => hv0 (funext fun j => by fin_cases j <;> assumption)
        have := s.toSubmodule.smul_mem (v 1)⁻¹ (s.apply_mem_toSubmodule (sr 0) hB)
        rw [triangleRep_apply_sr] at this
        convert this using 1
        funext j; fin_cases j <;> simp [h1]
      · convert s.toSubmodule.smul_mem (v 0)⁻¹ hA using 1
        funext j; fin_cases j <;> simp [h]
    have he' := s.apply_mem_toSubmodule (sr 0) he
    rw [triangleRep_apply_sr] at he'
    refine eq_top_iff.2 fun w _ => ?_
    convert s.toSubmodule.add_mem (s.toSubmodule.smul_mem (w 0) he)
      (s.toSubmodule.smul_mem (w 1) he') using 1
    funext j; fin_cases j <;> simp

/-- A representation on a line is irreducible. -/
theorem isIrreducible_fin_one (ρ : Representation ℂ (DihedralGroup 3) (Fin 1 → ℂ)) :
    IsIrreducible ρ := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun s => ?_ }
  · exact (bot_ne_top : (⊥ : Submodule ℂ (Fin 1 → ℂ)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule e)
  · rcases eq_or_ne s.toSubmodule ⊥ with h | h
    · exact Or.inl (Subrepresentation.ext h)
    · exact Or.inr (Subrepresentation.ext (Submodule.eq_top_of_finrank_eq (by
        have h1 := Submodule.one_le_finrank_iff.2 h
        have h2 := s.toSubmodule.finrank_le
        simp only [Module.finrank_fin_fun] at h2 ⊢
        omega)))

section

variable [TopologicalSpace (DihedralGroup 3)] [DiscreteTopology (DihedralGroup 3)]

/-- The standard two-dimensional irreducible representation of the triangle group. -/
noncomputable def triangleIrrep : ContinuousIrrep (DihedralGroup 3) where
  n := 2
  rep := triangleRep
  continuous_apply _ := continuous_of_discreteTopology
  isIrreducible := triangleRep_isIrreducible

/-- The sign: one on rotations, minus one on reflections. -/
noncomputable def flipRep : Representation ℂ (DihedralGroup 3) (Fin 1 → ℂ) where
  toFun x := match x with
    | r _ => LinearMap.id
    | sr _ => -LinearMap.id
  map_one' := rfl
  map_mul' a b := by cases a <;> cases b <;> ext <;> simp

omit [TopologicalSpace (DihedralGroup 3)] [DiscreteTopology (DihedralGroup 3)] in
/-- The sign of a rotation is one. -/
theorem flipRep_r (i : ZMod 3) (v : Fin 1 → ℂ) : flipRep (r i) v = v := rfl

omit [TopologicalSpace (DihedralGroup 3)] [DiscreteTopology (DihedralGroup 3)] in
/-- The sign of a reflection is minus one. -/
theorem flipRep_sr (i : ZMod 3) (v : Fin 1 → ℂ) : flipRep (sr i) v = -v := rfl

/-- The sign representation of the triangle group. -/
noncomputable def flipIrrep : ContinuousIrrep (DihedralGroup 3) where
  n := 1
  rep := flipRep
  continuous_apply _ := continuous_of_discreteTopology
  isIrreducible := isIrreducible_fin_one flipRep

/-- The trivial representation of the triangle group. -/
noncomputable def oneIrrep : ContinuousIrrep (DihedralGroup 3) where
  n := 1
  rep := Representation.trivial ℂ _ (Fin 1 → ℂ)
  continuous_apply _ := continuous_of_discreteTopology
  isIrreducible := isIrreducible_fin_one _

omit [DiscreteTopology (DihedralGroup 3)] in
/-- An intertwiner from the generators, between irreducibles and not zero, gives an equivalence. -/
theorem class_eq_of_generators {n : ℕ} (ρ : Representation ℂ (DihedralGroup 3) (Fin n → ℂ))
    [hρ : IsIrreducible ρ] (τ : ContinuousIrrep (DihedralGroup 3))
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin τ.n → ℂ)) (hf : f ≠ 0)
    (hr : ∀ v, f (ρ (r 1) v) = τ.rep (r 1) (f v))
    (hs : ∀ v, f (ρ (sr 0) v) = τ.rep (sr 0) (f v)) :
    Nonempty (ρ.Equiv τ.rep) := by
  have hall : ∀ x v, f (ρ x v) = τ.rep x (f v) := by
    have hpow : ∀ k : ℕ, ∀ v, f (ρ (r (k : ZMod 3)) v) = τ.rep (r (k : ZMod 3)) (f v) := by
      intro k
      induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        rw [show (r ((k + 1 : ℕ) : ZMod 3)) = r (k : ZMod 3) * r 1 by simp, map_mul, map_mul]
        exact (ih _).trans (congrArg _ (hr v))
    rintro (i | i) v
    · simpa using hpow i.val v
    · rw [show sr i = sr 0 * r i by simp, map_mul, map_mul]
      exact (hs _).trans (congrArg _ (by simpa using hpow i.val v))
  let F : IntertwiningMap ρ τ.rep :=
    { f with isIntertwining' := fun x => LinearMap.ext fun v => hall x v }
  have := τ.isIrreducible
  rcases IsIrreducible.bijective_or_eq_zero F with h | h
  · exact ⟨F.ofBijective h⟩
  · exact absurd (congrArg IntertwiningMap.toLinearMap h) hf

omit [DiscreteTopology (DihedralGroup 3)] in
/-- An irreducible representation has positive dimension. -/
theorem one_le_dim (σ : ContinuousIrrep (DihedralGroup 3)) : 1 ≤ σ.n := by
  by_contra h
  have h0 : σ.n = 0 := by omega
  have hS : Subsingleton (Fin σ.n → ℂ) := by rw [h0]; infer_instance
  obtain ⟨a, b, hab⟩ := σ.isIrreducible.exists_pair_ne
  exact hab (Subrepresentation.ext (Subsingleton.elim _ _))

/-- Every irreducible representation is the trivial one, the sign or the standard one. -/
theorem cases_class (σ : ContinuousIrrep (DihedralGroup 3)) :
    Nonempty (oneIrrep.rep.Equiv σ.rep) ∨
      Nonempty (flipIrrep.rep.Equiv σ.rep) ∨ Nonempty (triangleIrrep.rep.Equiv σ.rep) := by
  have : Nonempty (Fin σ.n) := Fin.pos_iff_nonempty.1 (one_le_dim σ)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (σ.rep (r 1))
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hRv : σ.rep (r 1) v = μ • v := hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  set w := σ.rep (sr 0) v with hw
  have hRR : σ.rep (r 2) v = (μ * μ) • v := by
    rw [show (r 2 : DihedralGroup 3) = r 1 * r 1 by decide, map_mul]
    simp [hRv, smul_smul]
  have hμ3 : μ ^ 3 = 1 := by
    have h : σ.rep (r 1) (σ.rep (r 2) v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, show (r 1 * r 2 : DihedralGroup 3) = 1 by decide,
        map_one, Module.End.one_apply]
    rw [hRR, map_smul, hRv, smul_smul] at h
    have : (μ * μ * μ - 1) • v = 0 := by rw [sub_smul, h, one_smul, sub_self]
    linear_combination (smul_eq_zero.1 this).resolve_right hv0
  have hRw : σ.rep (r 1) w = (μ * μ) • w := by
    rw [hw, ← Module.End.mul_apply, ← map_mul,
      show (r 1 * sr 0 : DihedralGroup 3) = sr 0 * r 2 by decide, map_mul, Module.End.mul_apply,
      hRR, map_smul]
  have hSw : σ.rep (sr 0) w = v := by
    rw [hw, ← Module.End.mul_apply, ← map_mul, show (sr 0 * sr 0 : DihedralGroup 3) = 1 by decide,
      map_one, Module.End.one_apply]
  by_cases h1 : μ = 1
  · subst h1
    simp only [one_smul, mul_one] at hRv hRw
    by_cases hu : v + w = 0
    · refine Or.inr (Or.inl (class_eq_of_generators flipRep (hρ := flipIrrep.isIrreducible) σ
        ((LinearMap.proj 0).smulRight v) ?_ ?_ ?_))
      · intro h
        exact hv0 (by simpa using LinearMap.congr_fun h fun _ => 1)
      · intro u
        simp [flipRep_r, hRv]
      · intro u
        have hwv : w = -v := by rw [eq_neg_iff_add_eq_zero, add_comm, hu]
        simp [flipRep_sr, ← hw, hwv]
    · refine Or.inl (class_eq_of_generators (Representation.trivial ℂ _ (Fin 1 → ℂ))
        (hρ := oneIrrep.isIrreducible) σ
        ((LinearMap.proj 0).smulRight (v + w)) ?_ ?_ ?_)
      · intro h
        exact hu (by simpa using LinearMap.congr_fun h fun _ => 1)
      · intro u
        simp [hRv, hRw]
      · intro u
        simp [← hw, hSw, add_comm]
  · refine Or.inr (Or.inr ?_)
    set a := ZMod.stdAddChar (1 : ZMod 3) with ha
    set b := ZMod.stdAddChar (-1 : ZMod 3) with hb
    have hab : a * b = 1 := by rw [ha, hb, ← AddChar.map_add_eq_mul]; simp
    have haa : a * a = b := by rw [ha, hb, ← AddChar.map_add_eq_mul]; rfl
    have hbb : b * b = a := by rw [ha, hb, ← AddChar.map_add_eq_mul]; rfl
    have hfac : (μ - 1) * (μ - a) * (μ - b) = 0 := by
      have hsum : 1 + a + b = 0 := by
        have ha1 : a - 1 ≠ 0 := sub_ne_zero.2 fun h => absurd
          (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)) (by decide)
        exact (mul_eq_zero.1 (show (a - 1) * (1 + a + b) = 0 by linear_combination haa + hab)
          ).resolve_left ha1
      linear_combination hμ3 - (μ ^ 2 - μ) * hsum + (μ - 1) * hab
    rcases mul_eq_zero.1 hfac with h | h
    · have h' : μ = a := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h1))
      subst h'
      rw [haa] at hRw
      refine class_eq_of_generators triangleRep (hρ := triangleRep_isIrreducible) σ
        ((LinearMap.proj 0).smulRight v + (LinearMap.proj 1).smulRight w) ?_ ?_ ?_
      · intro h0
        exact hv0 (by simpa using LinearMap.congr_fun h0 ![1, 0])
      · intro u
        simp [triangleRep_apply_r, ← ha, ← hb, hRv, hRw, smul_smul, mul_comm]
      · intro u
        simp [triangleRep_apply_sr, ← hw, hSw, add_comm]
    · have h' : μ = b := sub_eq_zero.1 h
      subst h'
      rw [hbb] at hRw
      refine class_eq_of_generators triangleRep (hρ := triangleRep_isIrreducible) σ
        ((LinearMap.proj 0).smulRight w + (LinearMap.proj 1).smulRight v) ?_ ?_ ?_
      · intro h0
        exact hv0 (by simpa using LinearMap.congr_fun h0 ![0, 1])
      · intro u
        simp [triangleRep_apply_r, ← ha, ← hb, hRv, hRw, smul_smul, mul_comm]
      · intro u
        simp [triangleRep_apply_sr, ← hw, hSw, add_comm]

/-- The triangle group has three classes of irreducible representations, of dimensions 1, 1, 2. -/
theorem exists_unitaryDual_three :
    ∃ a b c : UnitaryDual (DihedralGroup 3), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ V, V = a ∨ V = b ∨ V = c) ∧
      (Quotient.out (s := ContinuousIrrep.setoid _) a).n = 1 ∧
      (Quotient.out (s := ContinuousIrrep.setoid _) b).n = 1 ∧
      (Quotient.out (s := ContinuousIrrep.setoid _) c).n = 2 := by
  have dim : ∀ {σ τ : ContinuousIrrep (DihedralGroup 3)},
      (Quotient.mk _ σ : UnitaryDual (DihedralGroup 3)) = Quotient.mk _ τ → σ.n = τ.n := by
    intro σ τ h
    obtain ⟨e⟩ := Quotient.exact h
    simpa [Module.finrank_fin_fun] using e.toLinearEquiv.finrank_eq
  refine ⟨Quotient.mk _ oneIrrep, Quotient.mk _ flipIrrep, Quotient.mk _ triangleIrrep, ?_, ?_, ?_,
    fun V => ?_, dim (Quotient.out_eq _), dim (Quotient.out_eq _), dim (Quotient.out_eq _)⟩
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    have h1 : e (fun _ => 1) = -e (fun _ => 1) :=
      LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (sr 0)) fun _ => 1
    have h3 : e (fun _ => 1) = 0 := funext fun i => by
      have h4 := congrFun h1 i
      simp only [Pi.neg_apply] at h4
      simp only [Pi.zero_apply]
      linear_combination (1 / 2 : ℂ) * h4
    exact one_ne_zero (congrFun (EquivLike.injective e (h3.trans (map_zero e).symm))
      ⟨0, Nat.one_pos⟩)
  · exact fun h => absurd (dim h) (by simp [oneIrrep, triangleIrrep])
  · exact fun h => absurd (dim h) (by simp [flipIrrep, triangleIrrep])
  · induction V using Quotient.inductionOn with
    | h σ =>
      exact (cases_class σ).imp (fun h => (Quotient.sound h).symm)
        (Or.imp (fun h => (Quotient.sound h).symm) fun h => (Quotient.sound h).symm)

end

end Representation.TriangleGroup
