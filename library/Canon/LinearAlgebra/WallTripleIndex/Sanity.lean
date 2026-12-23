/-
Tests for Wall's triple index.
-/
import Canon.LinearAlgebra.WallTripleIndex
import Canon.LinearAlgebra.MaslovIndex
import Canon.Lemmas.Goeritz.Signature
import Canon.Lemmas.LinearAlgebra.SymplecticPlane
import Canon.Lemmas.LinearAlgebra.LagrangianTriple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for Wall's triple index
-/

namespace LinearMap.BilinForm

open Module

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {ω : LinearMap.BilinForm ℝ W}
  {A B C : Submodule ℝ W}

/-! ### The form `ψ` -/

/-- **The formula of the source for `ψ`**: for `a`, `a'` in `A ∩ (B + C)` and any choice of
`b'` in `B` and `c'` in `C` with `a' + b' + c' = 0`, the value `ψ([a], [a'])` is `ω(a, b')`. -/
theorem wallForm_mk (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) (a a' : ↥(A ⊓ (B ⊔ C))) {b' c' : W} (hb' : b' ∈ B)
    (hc' : c' ∈ C) (h : (a' : W) + b' + c' = 0) :
    wallForm ω hA hB hC (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω (a : W) b' := by
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 a.2.2
  have hp : ((a : W), -b) ∈ wallSolutions A B C := by
    refine mem_wallSolutions.2 ⟨a.2.1, B.neg_mem hb, ?_⟩
    rw [← hbc]
    simpa using hc
  have hq : ((a' : W), b') ∈ wallSolutions A B C := by
    refine mem_wallSolutions.2 ⟨a'.2.1, hb', ?_⟩
    have e : (a' : W) + b' = -c' := eq_neg_of_add_eq_zero_left h
    rw [e]
    exact C.neg_mem hc'
  exact wallForm_wallClass hA hB hC ⟨_, hp⟩ ⟨_, hq⟩

/-- The formula of the source determines `ψ`: it is the only bilinear form on `U` with
`ψ([a], [a']) = ω(a, b')` for all choices. -/
theorem eq_wallForm_of_forall (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0)
    (ψ : LinearMap.BilinForm ℝ (WallQuotient A B C))
    (h : ∀ (a a' : ↥(A ⊓ (B ⊔ C))) (b' c' : W), b' ∈ B → c' ∈ C → (a' : W) + b' + c' = 0 →
      ψ (Submodule.Quotient.mk a) (Submodule.Quotient.mk a') = ω (a : W) b') :
    ψ = wallForm ω hA hB hC := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  induction u using Submodule.Quotient.induction_on with
  | H a =>
    induction v using Submodule.Quotient.induction_on with
    | H a' =>
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 a'.2.2
      have e : (a' : W) + -b + -c = 0 := by
        rw [← hbc]
        abel
      rw [h a a' (-b) (-c) (B.neg_mem hb) (C.neg_mem hc) e,
        wallForm_mk hA hB hC a a' (B.neg_mem hb) (C.neg_mem hc) e]

/-- **The form `ψ` is symmetric when `ω` is antisymmetric.** -/
theorem wallForm_isSymm (hω : ∀ x y, ω x y = -ω y x) (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    (wallForm ω hA hB hC).IsSymm := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, rfl⟩ := wallClass_surjective A B C u
  obtain ⟨q, rfl⟩ := wallClass_surjective A B C v
  obtain ⟨hpa, hpb, hpc⟩ := mem_wallSolutions.1 p.2
  obtain ⟨hqa, hqb, hqc⟩ := mem_wallSolutions.1 q.2
  have e₁ := hA _ hpa _ hqa
  have e₂ := hB _ hpb _ hqb
  have e₃ := hC _ hpc _ hqc
  have e₄ := hω (p : W × W).2 (q : W × W).1
  simp only [map_add, LinearMap.add_apply] at e₃
  simp only [wallForm_wallClass]
  linarith

/-- **The form `ψ` is nondegenerate when `A`, `B` and `C` are maximal isotropic**, for an
alternating form `ω` on a space `W` of finite dimension: a class `[a]` with `ψ([a], [a']) = 0`
for all `[a']` is zero. -/
theorem wallForm_nondegenerate [FiniteDimensional ℝ W] (hω : ω.IsAlt) (hA : ω.IsLagrangianB A)
    (hB : ω.IsLagrangianB B) (hC : ω.IsLagrangianB C) :
    (wallForm ω hA.1 hB.1 hC.1).Nondegenerate := by
  have hl : ∀ u, (∀ v, wallForm ω hA.1 hB.1 hC.1 u v = 0) → u = 0 := by
    intro u hu
    obtain ⟨p, rfl⟩ := wallClass_surjective A B C u
    obtain ⟨ha, hb, hc⟩ := mem_wallSolutions.1 p.2
    have h₁ : (p : W × W).1 ∈ ω.orthogonal (B ⊓ (A ⊔ C)) := by
      intro n hn
      obtain ⟨a', ha', c', hc', hn'⟩ := Submodule.mem_sup.1 hn.2
      have hq : (-a', n) ∈ wallSolutions A B C := by
        refine mem_wallSolutions.2 ⟨A.neg_mem ha', hn.1, ?_⟩
        rw [← hn']
        simpa using hc'
      have h := hu (wallClass A B C ⟨_, hq⟩)
      rw [wallForm_wallClass] at h
      change ω n (p : W × W).1 = 0
      rw [← hω.neg_eq, h, neg_zero]
    rw [hA.orthogonal_inf_sup hω hB hC] at h₁
    obtain ⟨b, hb', x, hx, hbx⟩ := Submodule.mem_sup.1 h₁
    refine (wallClass_eq_zero_iff p).2 ?_
    rw [← hbx]
    refine Submodule.add_mem_sup ⟨?_, hb'⟩ hx
    have e : b = (p : W × W).1 - x := by
      rw [← hbx]
      abel
    rw [e]
    exact A.sub_mem ha hx.1
  have hs := wallForm_isSymm (fun x y => (hω.neg_eq y x).symm) hA.1 hB.1 hC.1
  exact ⟨hl, fun v hv => hl v fun u => by rw [hs.eq]; exact hv u⟩

/-- **Maximality is needed for nondegeneracy.**  For the zero form on the plane, the two axes
and the diagonal are isotropic and not maximal isotropic, and the form `ψ` is zero on a quotient
`U` that is not zero. -/
theorem not_nondegenerate_wallForm_zero
    (hA : ∀ v ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)), ∀ w ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)),
      (0 : LinearMap.BilinForm ℝ (ℝ × ℝ)) v w = 0)
    (hB : ∀ v ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)), ∀ w ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)),
      (0 : LinearMap.BilinForm ℝ (ℝ × ℝ)) v w = 0)
    (hC : ∀ v ∈ ℝ ∙ ((-1 : ℝ), (-1 : ℝ)), ∀ w ∈ ℝ ∙ ((-1 : ℝ), (-1 : ℝ)),
      (0 : LinearMap.BilinForm ℝ (ℝ × ℝ)) v w = 0) :
    ¬ (wallForm 0 hA hB hC).Nondegenerate := by
  intro h
  have hp : (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) ∈
      wallSolutions (ℝ ∙ ((1 : ℝ), (0 : ℝ))) (ℝ ∙ ((0 : ℝ), (1 : ℝ)))
        (ℝ ∙ ((-1 : ℝ), (-1 : ℝ))) := by
    refine mem_wallSolutions.2 ⟨Submodule.mem_span_singleton_self _,
      Submodule.mem_span_singleton_self _, Submodule.mem_span_singleton.2 ⟨-1, ?_⟩⟩
    ext <;> simp
  have h0 := h.1 (wallClass _ _ _ ⟨_, hp⟩) fun v => by
    obtain ⟨q, rfl⟩ := wallClass_surjective _ _ _ v
    rw [wallForm_wallClass]
    rfl
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 ((wallClass_eq_zero_iff _).1 h0)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hu.1
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hu.2
  obtain ⟨s', hs'⟩ := Submodule.mem_span_singleton.1 hv.1
  obtain ⟨t', ht'⟩ := Submodule.mem_span_singleton.1 hv.2
  have e₁ := congrArg Prod.fst huv
  have e₂ := congrArg Prod.fst ht
  have e₃ := congrArg Prod.snd hs'
  have e₄ := congrArg Prod.fst ht'
  have e₅ := congrArg Prod.snd ht'
  simp only [Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, mul_neg] at e₁ e₂ e₃ e₄ e₅
  linarith

/-! ### Degenerate triples -/

/-- The quotient `U` is zero when the third subspace is the first. -/
theorem subsingleton_wallQuotient_left (A B : Submodule ℝ W) :
    Subsingleton (WallQuotient A B A) := by
  refine ⟨fun u v => ?_⟩
  induction u using Submodule.Quotient.induction_on with
  | H a =>
    induction v using Submodule.Quotient.induction_on with
    | H a' =>
      refine (Submodule.Quotient.eq _).2 ?_
      change (a : W) - a' ∈ (A ⊓ B) ⊔ (A ⊓ A)
      exact Submodule.mem_sup_right ⟨A.sub_mem a.2.1 a'.2.1, A.sub_mem a.2.1 a'.2.1⟩

/-- The quotient `U` is zero when the second and the third subspace agree. -/
theorem subsingleton_wallQuotient_right (A B : Submodule ℝ W) :
    Subsingleton (WallQuotient A B B) := by
  refine ⟨fun u v => ?_⟩
  induction u using Submodule.Quotient.induction_on with
  | H a =>
    induction v using Submodule.Quotient.induction_on with
    | H a' =>
      refine (Submodule.Quotient.eq _).2 ?_
      change (a : W) - a' ∈ (A ⊓ B) ⊔ (A ⊓ B)
      have h := (A ⊓ (B ⊔ B)).sub_mem a.2 a'.2
      exact Submodule.mem_sup_left ⟨h.1, by simpa using h.2⟩

/-- **Example.**  In the plane, the quotient `U` attached to the first axis, the second axis and
the first axis again is zero: there `A ∩ (B + C)` and `(A ∩ B) + (A ∩ C)` are both the first
axis. -/
theorem subsingleton_wallQuotient_plane :
    Subsingleton (WallQuotient (ℝ ∙ ((1 : ℝ), (0 : ℝ))) (ℝ ∙ ((0 : ℝ), (1 : ℝ)))
      (ℝ ∙ ((1 : ℝ), (0 : ℝ)))) :=
  subsingleton_wallQuotient_left _ _

/-- The triple index is zero when the quotient `U` is zero. -/
theorem wallTripleIndex_eq_zero_of_subsingleton (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0)
    [Subsingleton (WallQuotient A B C)] : wallTripleIndex ω hA hB hC = 0 := by
  have h₁ := sigPos_le_finrank (wallForm ω hA hB hC).toQuadraticMap
  have h₂ := sigPos_le_finrank (-(wallForm ω hA hB hC).toQuadraticMap)
  rw [sigPos_neg] at h₂
  rw [finrank_zero_of_subsingleton] at h₁ h₂
  rw [wallTripleIndex]
  omega

/-- **`σ(A, B, A) = 0`.** -/
theorem wallTripleIndex_left (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) : wallTripleIndex ω hA hB hA = 0 :=
  haveI := subsingleton_wallQuotient_left A B
  wallTripleIndex_eq_zero_of_subsingleton hA hB hA

/-- **`σ(A, B, B) = 0`.** -/
theorem wallTripleIndex_right (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) : wallTripleIndex ω hA hB hB = 0 :=
  haveI := subsingleton_wallQuotient_right A B
  wallTripleIndex_eq_zero_of_subsingleton hA hB hB

/-! ### Permuting the three subspaces -/

/-- The solution `(a, c)` of `a + c + b = 0` attached to a solution `(a, b)` of
`a + b + c = 0`. -/
def wallSwap (A B C : Submodule ℝ W) : wallSolutions A B C →ₗ[ℝ] wallSolutions A C B :=
  ((LinearMap.fst ℝ W W).prod (-(LinearMap.fst ℝ W W + LinearMap.snd ℝ W W))).restrict
    fun p hp => by
      obtain ⟨ha, hb, hc⟩ := mem_wallSolutions.1 hp
      refine mem_wallSolutions.2 ⟨ha, C.neg_mem hc, ?_⟩
      have e : p.1 + -(p.1 + p.2) = -p.2 := by abel
      simpa [e] using B.neg_mem hb

theorem wallSwap_apply (p : wallSolutions A B C) :
    (wallSwap A B C p : W × W) = ((p : W × W).1, -((p : W × W).1 + (p : W × W).2)) :=
  rfl

theorem wallSwap_wallSwap (p : wallSolutions A B C) : wallSwap A C B (wallSwap A B C p) = p := by
  apply Subtype.ext
  rw [wallSwap_apply, wallSwap_apply]
  ext <;> simp

/-- **Exchanging the last two subspaces changes the sign: `σ(A, C, B) = -σ(A, B, C)`.** -/
theorem wallTripleIndex_swap (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    wallTripleIndex ω hA hC hB = -wallTripleIndex ω hA hB hC := by
  have h₂ : Function.Surjective (wallClass A C B ∘ₗ wallSwap A B C) := by
    intro u
    obtain ⟨q, rfl⟩ := wallClass_surjective A C B u
    exact ⟨wallSwap A C B q, by simp [wallSwap_wallSwap]⟩
  have hk : LinearMap.ker (wallClass A B C) =
      LinearMap.ker (wallClass A C B ∘ₗ wallSwap A B C) := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, wallClass_eq_zero_iff,
      wallClass_eq_zero_iff, wallSwap_apply, sup_comm]
  have hQ : ∀ p, (-(wallForm ω hA hB hC).toQuadraticMap) (wallClass A B C p) =
      (wallForm ω hA hC hB).toQuadraticMap ((wallClass A C B ∘ₗ wallSwap A B C) p) := by
    intro p
    have e := hA _ (mem_wallSolutions.1 p.2).1 _ (mem_wallSolutions.1 p.2).1
    change -((wallForm ω hA hB hC).toQuadraticMap (wallClass A B C p)) = _
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, wallForm_wallClass, LinearMap.comp_apply,
      wallSwap_apply, map_neg, map_add, e, zero_add]
  have h := QuadraticMap.equivalent_of_ker_eq_of_comp_eq (wallClass_surjective A B C) h₂ hk hQ
  have e₁ := h.sigPos_eq
  have e₂ := h.sigNeg_eq
  rw [sigPos_neg] at e₁
  rw [sigNeg_neg] at e₂
  rw [wallTripleIndex, wallTripleIndex, ← e₁, ← e₂]
  ring

/-- The solution `(b, c)` of `b + c + a = 0` attached to a solution `(a, b)` of
`a + b + c = 0`. -/
def wallRotate (A B C : Submodule ℝ W) : wallSolutions A B C →ₗ[ℝ] wallSolutions B C A :=
  ((LinearMap.snd ℝ W W).prod (-(LinearMap.fst ℝ W W + LinearMap.snd ℝ W W))).restrict
    fun p hp => by
      obtain ⟨ha, hb, hc⟩ := mem_wallSolutions.1 hp
      refine mem_wallSolutions.2 ⟨hb, C.neg_mem hc, ?_⟩
      have e : p.2 + -(p.1 + p.2) = -p.1 := by abel
      simpa [e] using A.neg_mem ha

theorem wallRotate_apply (p : wallSolutions A B C) :
    (wallRotate A B C p : W × W) = ((p : W × W).2, -((p : W × W).1 + (p : W × W).2)) :=
  rfl

/-- **The identification of the source**: for a solution of `a + b + c = 0`, the class `[a]` is
zero in `(A ∩ (B + C)) / ((A ∩ B) + (A ∩ C))` exactly when `[b]` is zero in
`(B ∩ (C + A)) / ((B ∩ C) + (B ∩ A))`. -/
theorem wallClass_wallRotate_eq_zero_iff (p : wallSolutions A B C) :
    wallClass B C A (wallRotate A B C p) = 0 ↔ wallClass A B C p = 0 := by
  obtain ⟨ha, hb, hc⟩ := mem_wallSolutions.1 p.2
  rw [wallClass_eq_zero_iff, wallClass_eq_zero_iff, wallRotate_apply]
  change (p : W × W).2 ∈ (B ⊓ C) ⊔ (B ⊓ A) ↔ (p : W × W).1 ∈ (A ⊓ B) ⊔ (A ⊓ C)
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h
    have e : (p : W × W).1 = -y + ((p : W × W).1 + (p : W × W).2 - x) := by
      rw [← hxy]
      abel
    rw [e]
    refine Submodule.add_mem_sup ⟨A.neg_mem hy.2, B.neg_mem hy.1⟩ ⟨?_, C.sub_mem hc hx.2⟩
    have e' : (p : W × W).1 + (p : W × W).2 - x = (p : W × W).1 + y := by
      rw [← hxy]
      abel
    rw [e']
    exact A.add_mem ha hy.2
  · intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h
    have e : (p : W × W).2 = ((p : W × W).1 + (p : W × W).2 - y) + -x := by
      rw [← hxy]
      abel
    rw [e]
    refine Submodule.add_mem_sup ⟨?_, C.sub_mem hc hy.2⟩ ⟨B.neg_mem hx.2, A.neg_mem hx.1⟩
    have e' : (p : W × W).1 + (p : W × W).2 - y = (p : W × W).2 + x := by
      rw [← hxy]
      abel
    rw [e']
    exact B.add_mem hb hx.2

/-- **The triple index is invariant under cyclic permutations: `σ(B, C, A) = σ(A, B, C)`.** -/
theorem wallTripleIndex_rotate (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    wallTripleIndex ω hB hC hA = wallTripleIndex ω hA hB hC := by
  have h₂ : Function.Surjective (wallClass B C A ∘ₗ wallRotate A B C) := by
    intro u
    obtain ⟨q, rfl⟩ := wallClass_surjective B C A u
    obtain ⟨hb, hc, ha⟩ := mem_wallSolutions.1 q.2
    refine ⟨⟨(-((q : W × W).1 + (q : W × W).2), (q : W × W).1),
      mem_wallSolutions.2 ⟨A.neg_mem ha, hb, ?_⟩⟩, ?_⟩
    · have e : -((q : W × W).1 + (q : W × W).2) + (q : W × W).1 = -(q : W × W).2 := by abel
      rw [e]
      exact C.neg_mem hc
    · rw [LinearMap.comp_apply]
      congr 1
      apply Subtype.ext
      rw [wallRotate_apply]
      ext <;> simp
  have hk : LinearMap.ker (wallClass A B C) =
      LinearMap.ker (wallClass B C A ∘ₗ wallRotate A B C) := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply,
      wallClass_wallRotate_eq_zero_iff]
  have hQ : ∀ p, (wallForm ω hA hB hC).toQuadraticMap (wallClass A B C p) =
      (wallForm ω hB hC hA).toQuadraticMap ((wallClass B C A ∘ₗ wallRotate A B C) p) := by
    intro p
    obtain ⟨ha, hb, hc⟩ := mem_wallSolutions.1 p.2
    have e₁ := hA _ ha _ ha
    have e₂ := hB _ hb _ hb
    have e₃ := hC _ hc _ hc
    simp only [map_add, LinearMap.add_apply] at e₃
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, wallForm_wallClass, LinearMap.comp_apply,
      wallRotate_apply, map_neg, map_add]
    linarith
  have h := QuadraticMap.equivalent_of_ker_eq_of_comp_eq (wallClass_surjective A B C) h₂ hk hQ
  rw [wallTripleIndex, wallTripleIndex, h.sigPos_eq, h.sigNeg_eq]

/-! ### The signature -/

/-- **The triple index counts the positive minus the negative diagonal entries of a
diagonalisation of `ψ`**: for a basis `v` of `U` with `ψ(v i, v j) = 0` for `i ≠ j`, it is the
number of `i` with `ψ(v i, v i) > 0` minus the number of `i` with `ψ(v i, v i) < 0`. -/
theorem wallTripleIndex_eq_ncard_sub_ncard (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) {ι : Type*}
    [Fintype ι] (v : Basis ι ℝ (WallQuotient A B C))
    (hv : ∀ i j, i ≠ j → wallForm ω hA hB hC (v i) (v j) = 0) :
    wallTripleIndex ω hA hB hC =
      ({i | 0 < wallForm ω hA hB hC (v i) (v i)}.ncard : ℤ) -
        ({i | wallForm ω hA hB hC (v i) (v i) < 0}.ncard : ℤ) := by
  have ho : (QuadraticMap.associated (R := ℝ) (wallForm ω hA hB hC).toQuadraticMap).IsOrthoᵢ v := by
    intro i j hij
    change QuadraticMap.associated (R := ℝ) (wallForm ω hA hB hC).toQuadraticMap (v i) (v j) = 0
    rw [QuadraticMap.associated_toQuadraticMap, hv i j hij, hv j i (Ne.symm hij)]
    simp
  have h : QuadraticMap.Equivalent (wallForm ω hA hB hC).toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ fun i => (wallForm ω hA hB hC).toQuadraticMap (v i)) := by
    rw [← QuadraticMap.basisRepr_eq_of_iIsOrtho _ v ho]
    exact ⟨QuadraticMap.isometryEquivBasisRepr _ v⟩
  rw [wallTripleIndex, QuadraticForm.sigPos_of_equiv_weightedSumSquares h,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares h]
  rfl

/-- **The source's case: `ω` antisymmetric.**  Then `ψ` is symmetric, so when `U` has finite
dimension it has a basis `v` with `ψ(v i, v j) = 0` for `i ≠ j`, and the triple index is the
number of `i` with `ψ(v i, v i) > 0` minus the number of `i` with `ψ(v i, v i) < 0`. -/
theorem exists_basis_wallTripleIndex_eq_of_antisymm [FiniteDimensional ℝ (WallQuotient A B C)]
    (hω : ∀ x y, ω x y = -ω y x) (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    (∀ u v, wallForm ω hA hB hC u v = wallForm ω hA hB hC v u) ∧
      ∃ v : Basis (Fin (finrank ℝ (WallQuotient A B C))) ℝ (WallQuotient A B C),
        (∀ i j, i ≠ j → wallForm ω hA hB hC (v i) (v j) = 0) ∧
          wallTripleIndex ω hA hB hC =
            ({i | 0 < wallForm ω hA hB hC (v i) (v i)}.ncard : ℤ) -
              ({i | wallForm ω hA hB hC (v i) (v i) < 0}.ncard : ℤ) := by
  have hs := wallForm_isSymm hω hA hB hC
  obtain ⟨v, hv⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 hs)
  exact ⟨fun u w => hs.eq u w, v, fun i j hij => hv hij,
    wallTripleIndex_eq_ncard_sub_ncard hA hB hC v fun i j hij => hv hij⟩

/-- **The maximal isotropic case.**  Let `ω` be alternating on a space of finite dimension and
let `A`, `B`, `C` be maximal isotropic: every isotropic subspace containing one of them is equal
to it.  Then `ψ` is nondegenerate, a class `u` with `ψ(u, v) = 0` for all `v` being zero.  So the
positive and the negative directions of `ψ` fill `U`: the triple index differs from the dimension
of `U` by an even number, twice the number of negative directions, and its absolute value is at
most this dimension. -/
theorem wallTripleIndex_of_maximal_isotropic [FiniteDimensional ℝ W] (hω : ∀ x, ω x x = 0)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0)
    (mA : ∀ L : Submodule ℝ W, A ≤ L → (∀ x ∈ L, ∀ y ∈ L, ω x y = 0) → L ≤ A)
    (mB : ∀ L : Submodule ℝ W, B ≤ L → (∀ x ∈ L, ∀ y ∈ L, ω x y = 0) → L ≤ B)
    (mC : ∀ L : Submodule ℝ W, C ≤ L → (∀ x ∈ L, ∀ y ∈ L, ω x y = 0) → L ≤ C) :
    (∀ u, (∀ v, wallForm ω hA hB hC u v = 0) → u = 0) ∧
      (∃ m : ℕ, wallTripleIndex ω hA hB hC =
        (finrank ℝ (WallQuotient A B C) : ℤ) - 2 * (m : ℤ)) ∧
      |wallTripleIndex ω hA hB hC| ≤ (finrank ℝ (WallQuotient A B C) : ℤ) := by
  have hn := wallForm_nondegenerate (A := A) (B := B) (C := C) hω ⟨hA, mA⟩ ⟨hB, mB⟩ ⟨hC, mC⟩
  have hs := wallForm_isSymm (fun x y => (IsAlt.neg_eq (B₁ := ω) hω y x).symm) hA hB hC
  have hr : (wallForm ω hA hB hC).toQuadraticMap.radical = ⊥ := by
    rw [QuadraticMap.radical_eq_ker_associated, eq_bot_iff]
    intro u hu
    refine (Submodule.mem_bot ℝ).2 (hn.1 u fun v => ?_)
    have h := LinearMap.congr_fun (LinearMap.mem_ker.1 hu) v
    rw [QuadraticMap.associated_toQuadraticMap, hs.eq v u] at h
    simpa using h
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (wallForm ω hA hB hC).toQuadraticMap)
  rw [hr, finrank_bot, add_zero] at hsum
  refine ⟨hn.1, ⟨sigNeg (wallForm ω hA hB hC).toQuadraticMap, ?_⟩, ?_⟩
  · rw [wallTripleIndex]
    omega
  · rw [wallTripleIndex, abs_le]
    constructor <;> omega

/-- **The triple index is the largest dimension of a subspace of `U` on which `ψ` is positive
definite minus the largest dimension of a subspace on which it is negative definite**, when `U`
has finite dimension. -/
theorem wallTripleIndex_eq_sub_of_isGreatest [Module.Finite ℝ (WallQuotient A B C)]
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) {m n : ℕ}
    (hm : IsGreatest {r | ∃ V : Submodule ℝ (WallQuotient A B C), finrank ℝ V = r ∧
      ∀ u ∈ V, u ≠ 0 → 0 < wallForm ω hA hB hC u u} m)
    (hn : IsGreatest {r | ∃ V : Submodule ℝ (WallQuotient A B C), finrank ℝ V = r ∧
      ∀ u ∈ V, u ≠ 0 → wallForm ω hA hB hC u u < 0} n) :
    wallTripleIndex ω hA hB hC = (m : ℤ) - (n : ℤ) := by
  have h₁ := sigPos_isGreatest (wallForm ω hA hB hC).toQuadraticMap
  have h₂ := sigNeg_isGreatest (wallForm ω hA hB hC).toQuadraticMap
  have e₁ : {r | ∃ V : Submodule ℝ (WallQuotient A B C), finrank ℝ V = r ∧
      ((wallForm ω hA hB hC).toQuadraticMap.restrict V).PosDef} =
      {r | ∃ V : Submodule ℝ (WallQuotient A B C), finrank ℝ V = r ∧
        ∀ u ∈ V, u ≠ 0 → 0 < wallForm ω hA hB hC u u} := by
    ext r
    refine exists_congr fun V => and_congr_right fun _ => ?_
    constructor
    · intro h u hu hu0
      exact h ⟨u, hu⟩ fun h' => hu0 (congrArg Subtype.val h')
    · intro h u hu0
      exact h u u.2 fun h' => hu0 (Subtype.ext h')
  have e₂ : {r | ∃ V : Submodule ℝ (WallQuotient A B C), finrank ℝ V = r ∧
      ((-(wallForm ω hA hB hC).toQuadraticMap).restrict V).PosDef} =
      {r | ∃ V : Submodule ℝ (WallQuotient A B C), finrank ℝ V = r ∧
        ∀ u ∈ V, u ≠ 0 → wallForm ω hA hB hC u u < 0} := by
    ext r
    refine exists_congr fun V => and_congr_right fun _ => ?_
    constructor
    · intro h u hu hu0
      exact neg_pos.1 (h ⟨u, hu⟩ fun h' => hu0 (congrArg Subtype.val h'))
    · intro h u hu0
      exact neg_pos.2 (h u u.2 fun h' => hu0 (Subtype.ext h'))
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [wallTripleIndex, h₁.unique hm, h₂.unique hn]

/-- **The triple index is zero when `U` has infinite dimension.** -/
theorem wallTripleIndex_eq_zero_of_not_finite (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0)
    (h : ¬ Module.Finite ℝ (WallQuotient A B C)) : wallTripleIndex ω hA hB hC = 0 := by
  have h₁ := sigPos_le_finrank (wallForm ω hA hB hC).toQuadraticMap
  have h₂ := sigPos_le_finrank (-(wallForm ω hA hB hC).toQuadraticMap)
  rw [sigPos_neg] at h₂
  rw [finrank_of_not_finite h] at h₁ h₂
  rw [wallTripleIndex]
  omega

/-- **For `W` of finite dimension the triple index is the signature of the form
`(a, b), (a', b') ↦ ω(a, b')` on the solutions of `a + b + c = 0`** themselves, of which `ψ` is
the quotient. -/
theorem wallTripleIndex_eq_wallSolutionForm [FiniteDimensional ℝ W]
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    wallTripleIndex ω hA hB hC =
      (sigPos (wallSolutionForm ω A B C).toQuadraticMap : ℤ) -
        (sigNeg (wallSolutionForm ω A B C).toQuadraticMap : ℤ) := by
  have e : (wallSolutionForm ω A B C).toQuadraticMap =
      (wallForm ω hA hB hC).toQuadraticMap.comp (wallClass A B C) := by
    ext p
    simp [wallSolutionForm_apply]
  rw [e, Goeritz.sigPos_comp_of_surjective _ _ (wallClass_surjective A B C),
    Goeritz.sigNeg_comp_of_surjective _ _ (wallClass_surjective A B C)]
  rfl

/-- **Wall's triple index is a Maslov index**: for `W` of finite dimension, `σ(A, B, C)` is the
Maslov index `μ(B, A, C)` of `LinearMap.BilinForm.maslovIndexB`, the signature of the form
`(b, a) ↦ ω(a, a + b)` on the pairs with `b ∈ B`, `a ∈ A` and `a + b ∈ C`. -/
theorem wallTripleIndex_eq_maslovIndexB [FiniteDimensional ℝ W]
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) : wallTripleIndex ω hA hB hC = ω.maslovIndexB B A C := by
  have hmem : ∀ x : W × W, x ∈ maslovDomain B A C ↔ x.1 ∈ B ∧ x.2 ∈ A ∧ x.1 + x.2 ∈ C :=
    fun x => by simp [maslovDomain, and_assoc]
  let g : maslovDomain B A C →ₗ[ℝ] wallSolutions A B C :=
    ((LinearMap.snd ℝ W W).prod (LinearMap.fst ℝ W W)).restrict fun x hx => by
      obtain ⟨hb, ha, hc⟩ := (hmem x).1 hx
      refine mem_wallSolutions.2 ⟨ha, hb, ?_⟩
      simpa [add_comm] using hc
  have hg : ∀ x, (g x : W × W) = ((x : W × W).2, (x : W × W).1) := fun x => rfl
  have hs : Function.Surjective (wallClass A B C ∘ₗ g) := by
    intro u
    obtain ⟨p, rfl⟩ := wallClass_surjective A B C u
    obtain ⟨ha, hb, hc⟩ := mem_wallSolutions.1 p.2
    refine ⟨⟨((p : W × W).2, (p : W × W).1), (hmem _).2 ⟨hb, ha, ?_⟩⟩, rfl⟩
    simpa [add_comm] using hc
  have e : maslovForm ω B A C = (wallForm ω hA hB hC).toQuadraticMap.comp (wallClass A B C ∘ₗ g) := by
    ext x
    obtain ⟨hb, ha, hc⟩ := (hmem _).1 x.2
    have h := hA _ ha _ ha
    change ω (x : W × W).2 ((x : W × W).1 + (x : W × W).2) = _
    simp [hg, h]
  rw [maslovIndexB, e, Goeritz.sigPos_comp_of_surjective _ _ hs,
    Goeritz.sigNeg_comp_of_surjective _ _ hs]
  rfl

/-! ### Three lines -/

/-- **Three lines.**  For vectors with `x + y + z = 0`, the triple index of the lines they span
is the sign of `ω(x, y)`: it is `1`, `-1` or `0` as `ω(x, y)` is positive, negative or zero. -/
theorem wallTripleIndex_span_singleton {x y z : W} (hz : x + y + z = 0)
    (hA : ∀ v ∈ ℝ ∙ x, ∀ w ∈ ℝ ∙ x, ω v w = 0) (hB : ∀ v ∈ ℝ ∙ y, ∀ w ∈ ℝ ∙ y, ω v w = 0)
    (hC : ∀ v ∈ ℝ ∙ z, ∀ w ∈ ℝ ∙ z, ω v w = 0) :
    wallTripleIndex ω hA hB hC = SignType.sign (ω x y) := by
  have hx : x ∈ (ℝ ∙ x) ⊓ ((ℝ ∙ y) ⊔ (ℝ ∙ z)) := by
    refine ⟨Submodule.mem_span_singleton_self x, ?_⟩
    have e : x = -y + -z := by
      calc x = (x + y + z) + (-y + -z) := by abel
        _ = -y + -z := by rw [hz, zero_add]
    rw [e]
    exact Submodule.add_mem_sup (Submodule.neg_mem _ (Submodule.mem_span_singleton_self y))
      (Submodule.neg_mem _ (Submodule.mem_span_singleton_self z))
  have hu : (wallForm ω hA hB hC).toQuadraticMap (Submodule.Quotient.mk ⟨x, hx⟩) = ω x y :=
    wallForm_mk hA hB hC ⟨x, hx⟩ ⟨x, hx⟩ (Submodule.mem_span_singleton_self y)
      (Submodule.mem_span_singleton_self z) hz
  have hline : finrank ℝ ↥(ℝ ∙ x) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({x} : Set W)
  have hdim : finrank ℝ (WallQuotient (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ z)) ≤ 1 :=
    (Submodule.finrank_quotient_le _).trans ((Submodule.finrank_mono inf_le_left).trans hline)
  rcases lt_trichotomy (ω x y) 0 with h | h | h
  · have hu' : 0 < (-(wallForm ω hA hB hC).toQuadraticMap) (Submodule.Quotient.mk ⟨x, hx⟩) := by
      change 0 < -((wallForm ω hA hB hC).toQuadraticMap (Submodule.Quotient.mk ⟨x, hx⟩))
      rw [hu]
      linarith
    have h₁ := QuadraticForm.sigPos_eq_one_of_finrank_le_one _ hdim hu'
    have h₂ := QuadraticForm.sigNeg_eq_zero_of_finrank_le_one _ hdim hu'
    rw [sigPos_neg] at h₁
    rw [sigNeg_neg] at h₂
    rw [wallTripleIndex, h₁, h₂, sign_neg h]
    simp
  · have h0 : ∀ u, (wallForm ω hA hB hC).toQuadraticMap u = 0 := by
      intro u
      obtain ⟨p, rfl⟩ := wallClass_surjective _ _ _ u
      obtain ⟨ha, hb, -⟩ := mem_wallSolutions.1 p.2
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hb
      rw [LinearMap.BilinMap.toQuadraticMap_apply, wallForm_wallClass, ← hs, ← ht]
      simp [h]
    rw [wallTripleIndex, Goeritz.sigPos_eq_zero_of_nonpos _ fun u => (h0 u).le,
      Goeritz.sigNeg_eq_zero_of_nonneg _ fun u => (h0 u).ge, h]
    simp
  · have hu' : 0 < (wallForm ω hA hB hC).toQuadraticMap (Submodule.Quotient.mk ⟨x, hx⟩) := by
      rw [hu]
      exact h
    rw [wallTripleIndex, QuadraticForm.sigPos_eq_one_of_finrank_le_one _ hdim hu',
      QuadraticForm.sigNeg_eq_zero_of_finrank_le_one _ hdim hu', sign_pos h]
    simp

/-- **Maximality is needed for the parity.**  For the zero form on the plane, the two axes and
the diagonal are isotropic and not maximal isotropic: the triple index is `0`, while the
quotient `U` has dimension `1`. -/
theorem wallTripleIndex_zero_plane
    (hA : ∀ v ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)), ∀ w ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)),
      (0 : LinearMap.BilinForm ℝ (ℝ × ℝ)) v w = 0)
    (hB : ∀ v ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)), ∀ w ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)),
      (0 : LinearMap.BilinForm ℝ (ℝ × ℝ)) v w = 0)
    (hC : ∀ v ∈ ℝ ∙ ((-1 : ℝ), (-1 : ℝ)), ∀ w ∈ ℝ ∙ ((-1 : ℝ), (-1 : ℝ)),
      (0 : LinearMap.BilinForm ℝ (ℝ × ℝ)) v w = 0) :
    wallTripleIndex 0 hA hB hC = 0 ∧
      finrank ℝ (WallQuotient (ℝ ∙ ((1 : ℝ), (0 : ℝ))) (ℝ ∙ ((0 : ℝ), (1 : ℝ)))
        (ℝ ∙ ((-1 : ℝ), (-1 : ℝ)))) = 1 := by
  refine ⟨?_, le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)⟩
  · rw [wallTripleIndex_span_singleton (by ext <;> simp) hA hB hC]
    simp
  · have hline : finrank ℝ ↥(ℝ ∙ ((1 : ℝ), (0 : ℝ))) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({((1 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))
    exact (Submodule.finrank_quotient_le _).trans
      ((Submodule.finrank_mono inf_le_left).trans hline)
  · have := Module.finrank_zero_iff.1 h0
    exact not_nondegenerate_wallForm_zero hA hB hC
      ⟨fun u _ => Subsingleton.elim u 0, fun v _ => Subsingleton.elim v 0⟩

/-- **Example.**  In the plane with the form `ω(x, y) = x₁ y₂ - x₂ y₁`, the triple index of the
first axis, the second axis and the diagonal is `1`. -/
theorem wallTripleIndex_plane :
    (∀ x y : ℝ × ℝ, SymplecticPlaneModel.form x y = x.1 * y.2 - x.2 * y.1) ∧
      ∀ (hA : ∀ v ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)), ∀ w ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)),
          SymplecticPlaneModel.form v w = 0)
        (hB : ∀ v ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)), ∀ w ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)),
          SymplecticPlaneModel.form v w = 0)
        (hC : ∀ v ∈ ℝ ∙ ((-1 : ℝ), (-1 : ℝ)), ∀ w ∈ ℝ ∙ ((-1 : ℝ), (-1 : ℝ)),
          SymplecticPlaneModel.form v w = 0),
        wallTripleIndex SymplecticPlaneModel.form hA hB hC = 1 := by
  refine ⟨fun _ _ => rfl, fun hA hB hC => ?_⟩
  rw [wallTripleIndex_span_singleton (by simp)]
  simp

/-- **Example of a degenerate triple.**  In the plane with the form `x₁ y₂ - x₂ y₁`, take the
first axis, the second axis and the first axis again.  The quotient `U` is zero, as
`A ∩ (B + C)` and `(A ∩ B) + (A ∩ C)` are both the first axis, and the triple index is `0`. -/
theorem wallTripleIndex_plane_left :
    Subsingleton (WallQuotient (ℝ ∙ ((1 : ℝ), (0 : ℝ))) (ℝ ∙ ((0 : ℝ), (1 : ℝ)))
      (ℝ ∙ ((1 : ℝ), (0 : ℝ)))) ∧
      ∀ (hA : ∀ v ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)), ∀ w ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)),
          SymplecticPlaneModel.form v w = 0)
        (hB : ∀ v ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)), ∀ w ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)),
          SymplecticPlaneModel.form v w = 0),
        wallTripleIndex SymplecticPlaneModel.form hA hB hA = 0 :=
  ⟨subsingleton_wallQuotient_plane, fun hA hB => wallTripleIndex_left hA hB⟩

/-- **Example with the other sign.**  In the plane with the form `x₁ y₂ - x₂ y₁`, the triple
index of the first axis, the diagonal and the second axis is `-1`. -/
theorem wallTripleIndex_plane_swap :
    ∀ (hA : ∀ v ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)), ∀ w ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)),
        SymplecticPlaneModel.form v w = 0)
      (hB : ∀ v ∈ ℝ ∙ ((-1 : ℝ), (-1 : ℝ)), ∀ w ∈ ℝ ∙ ((-1 : ℝ), (-1 : ℝ)),
        SymplecticPlaneModel.form v w = 0)
      (hC : ∀ v ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)), ∀ w ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)),
        SymplecticPlaneModel.form v w = 0),
      wallTripleIndex SymplecticPlaneModel.form hA hB hC = -1 := by
  intro hA hB hC
  rw [wallTripleIndex_span_singleton (by simp)]
  simp

end LinearMap.BilinForm
