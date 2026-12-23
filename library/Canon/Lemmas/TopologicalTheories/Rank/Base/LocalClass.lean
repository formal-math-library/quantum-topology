/-
Twisted classes supported at the zeros of complex functions.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Solution.SurfaceCocycle
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationWinding
import Canon.Lemmas.Knot.HalfSolvable.LinkingCocycle
import Canon.Lemmas.SingularCohomology.SmallCocycle
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Nondegenerate

/-!
# Twisted classes at the zeros of a complex function

Let a group valued cocycle be trivialised by `u` on an open set `U` and let `F` be a complex
function whose zeros in `U` lie in a closed subset `Z` of `U`.  The coboundary of the argument of
`F` is an integral cochain at the zeros; gauged by `u` it becomes a twisted cocycle which vanishes
off `Z`.  Two such classes differ by the coboundary of a cochain vanishing off any closed subset of
`U` outside which the quotient of the two functions avoids the negative axis.

## Main definitions

* `FarTopology.Rank.Base.windingClass`: the coboundary of the argument of a function.
* `FarTopology.Rank.Base.IsWindingCocycle`: the twisted cocycle it gives.

## Main results

* `FarTopology.Rank.Base.exists_isWindingCocycle`, `IsWindingCocycle.exists_primitive`.
* `FarTopology.Rank.Base.linearCombination_windingClass`: the value on a chain bounded by a
  curve, from the signs of the real and imaginary parts on it.
* `IsWindingCocycle.exists_local_value`: the class read in a tube.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology GroupRing SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open Knot.GordonLitherland (argCochain angleOf angleSection coe_angleSection angleSection_angleOf
  continuousAt_angleOf)
open scoped Real

noncomputable section

namespace FarTopology.Rank.Base

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The argument of a complex function, as an integral cochain. -/
def argPull (F : C(X, ℂ)) : singularCochain X ℤ 1 := singularCochainMap ℤ ℤ 1 F (argCochain 0)

/-- The coboundary of the argument of a complex function. -/
def windingClass (F : C(X, ℂ)) : singularCochain X ℤ 2 :=
  singularCoboundary ℤ X ℤ 1 (argPull F)

/-- The winding class is a cocycle. -/
theorem singularCoboundary_windingClass (F : C(X, ℂ)) :
    singularCoboundary ℤ X ℤ 2 (windingClass F) = 0 :=
  singularCoboundary_singularCoboundary 1 _

/-- The coboundary of the argument commutes with pulling back. -/
theorem windingClass_comp (F : C(X, ℂ)) (Φ : C(Y, X)) :
    windingClass (F.comp Φ) = singularCochainMap ℤ ℤ 2 Φ (windingClass F) := by
  rw [windingClass, windingClass, singularCochainMap_singularCoboundary]
  rfl

/-- The coboundary of the argument vanishes off the zeros. -/
theorem isVanishingOn_windingClass (F : C(X, ℂ)) :
    IsVanishingOn (windingClass F) {p | F p ≠ 0} := fun σ hσ => by
  rw [windingClass, argPull, ← singularCochainMap_singularCoboundary, singularCochainMap_apply]
  exact Knot.GordonLitherland.isVanishingOn_coboundary_argCochain 0 _ fun t => by
    rw [toMap_toSSet_map]
    exact hσ t

/-- The argument along a path off the zeros. -/
theorem two_pi_mul_argPull_ofPath (F : C(X, ℂ)) {a b : X} (γ : Path a b) (hγ : ∀ t, F (γ t) ≠ 0) :
    2 * π * argPull F (ofPath γ) = AddCircle.liftIncrease (fun t => angleOf (F (γ.extend t))) 0 1 -
      (Complex.arg (F b) - Complex.arg (F a)) := by
  rw [argPull, singularCochainMap_apply, toSSet_map_ofPath, argCochain]
  have hc : ContinuousOn (fun z => angleOf (z - 0)) ({0}ᶜ : Set ℂ) := fun z hz => by
    simpa using (continuousAt_angleOf (z := z) hz).continuousWithinAt
  rw [AddCircle.mul_windingCochain_ofPath Real.two_pi_pos.ne' coe_angleSection hc _ fun t => hγ t]
  simp only [sub_zero, angleSection_angleOf]
  congr 1

/-- **The arguments of two functions** differ by the coboundary of a function on the simplices on
which their quotient avoids the negative axis. -/
theorem exists_argPull_sub (F₀ F₁ : C(X, ℂ)) :
    ∃ L : singularCochain X ℤ 0,
      IsVanishingOn (argPull F₁ - argPull F₀ - singularCoboundary ℤ X ℤ 0 L)
        {p | F₀ p ≠ 0 ∧ F₁ p / F₀ p ∈ Complex.slitPlane} := by
  set D : Set X := {p | F₀ p ≠ 0 ∧ F₁ p / F₀ p ∈ Complex.slitPlane}
  set G : X → ℝ := fun p =>
    Complex.arg (F₁ p / F₀ p) - Complex.arg (F₁ p) + Complex.arg (F₀ p)
  have hne : ∀ p ∈ D, F₁ p ≠ 0 := fun p hp h =>
    Complex.slitPlane_ne_zero hp.2 (by rw [h, zero_div])
  have hG : ∀ p ∈ D, 2 * π * (round (G p / (2 * π)) : ℝ) = G p := by
    intro p hp
    have e : ((G p : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_add, Real.Angle.coe_sub, Complex.arg_div_coe_angle (hne p hp) hp.1]
      abel
    obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.1 e
    rw [← hk, zsmul_eq_mul, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', round_intCast, mul_comm]
  refine ⟨fun v => round (G (toMap v (stdSimplex.vertex 0)) / (2 * π)), fun σ hσ => ?_⟩
  set L : singularCochain X ℤ 0 := fun v => round (G (toMap v (stdSimplex.vertex 0)) / (2 * π))
  obtain ⟨a, b, γ, rfl⟩ : ∃ (a b : X) (γ : Path a b), ofPath γ = σ := ⟨_, _, _, ofPath_edgePath σ⟩
  have hγ : ∀ t, γ t ∈ D := fun t => by
    have h := hσ (stdSimplexHomeomorphUnitInterval.symm t)
    rw [toMap_ofPath] at h
    convert h using 2
    exact (stdSimplexHomeomorphUnitInterval.apply_symm_apply t).symm
  have ha : a ∈ D := γ.source ▸ hγ 0
  have hb : b ∈ D := γ.target ▸ hγ 1
  have hδ : singularCoboundary ℤ X ℤ 0 L (ofPath γ) =
      round (G b / (2 * π)) - round (G a / (2 * π)) := by
    rw [singularCoboundary_apply, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath]
    simp [L, sub_eq_add_neg, vertexAt]
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, γ.extend t ∈ D := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    rw [Path.extend_apply _ ht]
    exact hγ _
  have hΦ : ContinuousOn (fun t => angleOf (F₀ (γ.extend t))) (uIcc 0 1) := fun t ht =>
    ((continuousAt_angleOf (hmem t ht).1).comp (f := fun t => F₀ (γ.extend t))
      (F₀.continuous.comp γ.continuous_extend).continuousAt).continuousWithinAt
  obtain ⟨θ, hθ, hθ'⟩ := AddCircle.exists_lift_uIcc hΦ
  have hg : ContinuousOn (fun t => Complex.arg (F₁ (γ.extend t) / F₀ (γ.extend t))) (uIcc 0 1) :=
    fun t ht => by
      refine ((Complex.continuousAt_arg (hmem t ht).2).comp
        (f := fun t => F₁ (γ.extend t) / F₀ (γ.extend t))
        (ContinuousAt.div ?_ ?_ (hmem t ht).1)).continuousWithinAt
      exacts [(F₁.continuous.comp γ.continuous_extend).continuousAt,
        (F₀.continuous.comp γ.continuous_extend).continuousAt]
  have h0 := AddCircle.liftIncrease_eq (c := 0) hθ fun t ht => by rw [hθ' t ht, add_zero]
  have h1 : AddCircle.liftIncrease (fun t => angleOf (F₁ (γ.extend t))) 0 1 =
      θ 1 + Complex.arg (F₁ b / F₀ b) - (θ 0 + Complex.arg (F₁ a / F₀ a)) := by
    rw [AddCircle.liftIncrease_eq (c := 0) (hθ.add hg) fun t ht => ?_]
    · simp only [Pi.add_apply, Path.extend_one, Path.extend_zero]
    · simp only [Pi.add_apply, add_zero]
      rw [AddCircle.coe_add, hθ' t ht]
      show (Complex.arg (F₀ (γ.extend t)) : Real.Angle) +
        (Complex.arg (F₁ (γ.extend t) / F₀ (γ.extend t)) : Real.Angle) = _
      rw [Complex.arg_div_coe_angle (hne _ (hmem t ht)) (hmem t ht).1, add_sub_cancel]
      rfl
  have e0 := two_pi_mul_argPull_ofPath F₀ γ fun t => (hγ t).1
  have e1 := two_pi_mul_argPull_ofPath F₁ γ fun t => hne _ (hγ t)
  rw [h0] at e0
  rw [h1] at e1
  rw [Pi.sub_apply, Pi.sub_apply, hδ]
  refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)
  push_cast
  rw [mul_sub, mul_sub, mul_sub, e0, e1, hG b hb, hG a ha]
  ring

/-- **The value on a chain bounded by a curve**: the product of the signs by which the real and
the imaginary part of the function follow those of the curve's angle. -/
theorem linearCombination_windingClass (F : C(X, ℂ)) {c : C(Circle, X)} {A : singularChain X 2}
    (hA : singularChainBoundary X 2 A = loopChain c) {s t : ℤ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1)
    (h : ∀ z : Circle, 0 < s * (z : ℂ).re * (F (c z)).re ∨
      (z : ℂ).re = 0 ∧ (F (c z)).re = 0 ∧ 0 < t * (z : ℂ).im * (F (c z)).im) :
    Finsupp.linearCombination ℤ (windingClass F) A = s * t := by
  rw [windingClass, linearCombination_singularCoboundary_eq (R := ℤ) 1, hA,
    Knot.HalfSolvable.loopChain_eq_single_ofPath, Finsupp.linearCombination_single, one_smul]
  have hpull : argPull (F.comp c) (ofPath (Circle.loop 0 1)) =
      argPull F (ofPath ((Circle.loop 0 1).map c.continuous)) := by
    rw [argPull, argPull, singularCochainMap_apply, singularCochainMap_apply, toSSet_map_ofPath,
      toSSet_map_ofPath]
    rfl
  rw [← hpull]
  let e : C(Circle, ℂ) :=
    ⟨fun z => Complex.ofReal (s * (z : ℂ).re) + Complex.ofReal (t * (z : ℂ).im) * Complex.I,
      by fun_prop⟩
  have ere : ∀ z, (e z).re = s * (z : ℂ).re := fun z => by simp [e]
  have eim : ∀ z, (e z).im = t * (z : ℂ).im := fun z => by simp [e]
  have hne : ∀ z, e z ≠ 0 := fun z hz => by
    rcases h z with h' | ⟨h1, -, h'⟩
    · rw [← ere, hz] at h'
      simp at h'
    · rw [← eim, hz] at h'
      simp at h'
  obtain ⟨L, hL⟩ := exists_argPull_sub e (F.comp c)
  have hall : ∀ z, z ∈ {p | e p ≠ 0 ∧ F.comp c p / e p ∈ Complex.slitPlane} := by
    refine fun z => ⟨hne z, ?_⟩
    by_contra hr
    set r := F.comp c z / e z
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hr
    have hF : F (c z) = r * e z := (div_mul_cancel₀ _ (hne z)).symm
    rcases h z with h' | ⟨h1, -, h'⟩
    · rw [hF, Complex.mul_re, hr.2, ← ere] at h'
      nlinarith [sq_nonneg (e z).re]
    · rw [hF, Complex.mul_im, hr.2, ← eim] at h'
      nlinarith [sq_nonneg (e z).im]
  have h0 := hL (ofPath (Circle.loop 0 1)) fun t => hall _
  rw [Pi.sub_apply, Pi.sub_apply, singularCoboundary_apply, Fin.sum_univ_two, δ_zero_ofPath,
    δ_one_ofPath] at h0
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, add_neg_cancel,
    sub_zero, sub_eq_zero] at h0
  rw [h0]
  refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)
  rw [two_pi_mul_argPull_ofPath e (Circle.loop 0 1) fun t => hne _, sub_self, sub_zero]
  set ε : ℤ := s * t with hε
  obtain ⟨d, hd⟩ : ∃ d : ℝ, ((s : ℤ) : ℂ) = Complex.exp (d * Complex.I) := by
    rcases hs with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨π, by simp [Complex.exp_pi_mul_I]⟩
  rw [AddCircle.liftIncrease_eq (c := 0) (θ := fun x => d + ε * (2 * π * x)) (by fun_prop)
    fun x hx => ?_]
  · ring
  · rw [add_zero]
    have hz : ∀ w : ℝ, e (Circle.exp w) = Complex.exp (((d + ε * w : ℝ) : ℂ) * Complex.I) := by
      intro w
      have h' : ((d + ε * w : ℝ) : ℂ) * Complex.I =
          (d : ℂ) * Complex.I + ((ε * w : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h', Complex.exp_add, ← hd]
      refine Complex.ext ?_ ?_ <;>
        simp only [ere, eim, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
          Complex.intCast_im, hε] <;>
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
    rw [uIcc_of_le zero_le_one] at hx
    have hloop : (Circle.loop 0 1).extend x = Circle.exp (2 * π * x) := by
      rw [Path.extend_apply _ hx]
      show Circle.exp (0 + (1 : ℤ) * x * (2 * π)) = _
      congr 1
      push_cast
      ring
    rw [hloop, hz, angleOf, Complex.arg_exp_mul_I]
    exact (Real.Angle.coe_toIocMod _ _).symm

variable {Γ : Type} [Group Γ] {a : singularCochain X Γ 1} {u : X → Γ} {U Z : Set X}

/-- The coboundary of a gauged cochain on a simplex of the trivialised set. -/
theorem equivariantCoboundary_single
    (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, (∀ t, toMap e t ∈ U) →
      a e = u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)
    {n : ℕ} {w : singularCochain X (MonoidAlgebra ℂ Γ) n} {f : singularCochain X ℂ n}
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌} (hσ : ∀ t, toMap σ t ∈ U)
    (hw : ∀ i, w ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = MonoidAlgebra.single
      (u (toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) (stdSimplex.vertex 0)))
      (f ((TopCat.toSSet.obj (TopCat.of X)).δ i σ))) :
    equivariantCoboundary a w σ = MonoidAlgebra.single (u (toMap σ (stdSimplex.vertex 0)))
      (singularCoboundary ℂ X ℂ n f σ) := by
  have hedge : edgeValue a 0 1 (Fin.zero_le _) σ =
      u (toMap σ (stdSimplex.vertex 0)) * (u (toMap σ (stdSimplex.vertex 1)))⁻¹ := by
    rw [edgeValue, hu _ (InfiniteRank.forall_toMap_map_mem _ hσ)]
    simp only [toMap_map_op_apply, stdSimplex.map_vertex]
    rfl
  rw [singularCoboundary_apply, ← MonoidAlgebra.singleAddHom_apply, map_sum, Fin.sum_univ_succ]
  simp only [equivariantCoboundary, hw, Twisted.toMap_δ_vertex, Fin.succAbove_zero,
    Fin.succ_zero_eq_one, Fin.succ_succAbove_zero, hedge, MonoidAlgebra.single_mul_single,
    one_mul, inv_mul_cancel_right, map_zsmul, MonoidAlgebra.singleAddHom_apply, Fin.val_zero,
    pow_zero, one_smul]

/-- The twisted cocycle `x` vanishes off `Z` and on the simplices of `U` it is the coboundary of
the argument of `F` gauged by `u`. -/
structure IsWindingCocycle (a : singularCochain X Γ 1) (u : X → Γ) (U Z : Set X) (F : C(X, ℂ))
    (x : singularCochain X (MonoidAlgebra ℂ Γ) 2) : Prop where
  /-- It is a cocycle. -/
  cocycle : equivariantCoboundary a x = 0
  /-- It vanishes off `Z`. -/
  support : IsVanishingOn x Zᶜ
  /-- Its values in `U`. -/
  eq_single : ∀ σ, (∀ t, toMap σ t ∈ U) →
    x σ = MonoidAlgebra.single (u (toMap σ (stdSimplex.vertex 0))) ((windingClass F σ : ℤ) : ℂ)

/-- The cover by an open set and the complement of a closed subset. -/
theorem iUnion_interior_pair (hU : IsOpen U) (hZ : IsClosed Z) (hZU : Z ⊆ U) :
    ⋃ V ∈ ({U, Zᶜ} : Set (Set X)), interior V = univ := by
  rw [biUnion_insert, biUnion_singleton, hU.interior_eq, hZ.isOpen_compl.interior_eq,
    eq_univ_iff_forall]
  exact fun y => (em (y ∈ Z)).imp (fun h => hZU h) id

/-- **Existence.** -/
theorem exists_isWindingCocycle (ha : IsGroupCocycle a) (hU : IsOpen U) (hZ : IsClosed Z)
    (hZU : Z ⊆ U)
    (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, (∀ t, toMap e t ∈ U) →
      a e = u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)
    {F : C(X, ℂ)} (hF : ∀ p ∈ U, F p = 0 → p ∈ Z) :
    ∃ x, IsWindingCocycle a u U Z F x := by
  classical
  let w : singularCochain X ℂ 2 := fun σ => ((windingClass F σ : ℤ) : ℂ)
  let ψ : singularCochain X ℂ 2 := fun σ => if ∀ t, toMap σ t ∈ U then w σ else 0
  have h0 : ∀ σ, (∀ t, toMap σ t ∈ Zᶜ) → ψ σ = 0 := fun σ hσ => by
    simp only [ψ, w]
    split_ifs with h
    · rw [isVanishingOn_windingClass F σ fun t ht => hσ t (hF _ (h t) ht), Int.cast_zero]
    · rfl
  have hw : singularCoboundary ℂ X ℂ 2 w = 0 := by
    rw [show w = (Int.castAddHom ℂ) ∘ windingClass F from rfl,
      singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ, singularCoboundary_windingClass]
    funext σ
    exact Int.cast_zero
  obtain ⟨τ, hτ, hτψ, hτ0⟩ := AlgebraicTopology.exists_cocycle_eq_on_small (R := ℂ)
    (iUnion_interior_pair hU hZ hZU) (ψ := ψ) fun σ hσ => by
      obtain ⟨V, hV | hV, hσV⟩ := hσ <;> rw [range_subset_iff] at hσV
      · refine Eq.trans ?_ (congrFun hw σ)
        rw [singularCoboundary_apply, singularCoboundary_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg _
          (if_pos (forall_toMap_δ_mem σ i fun t => hV ▸ hσV t))
      · rw [singularCoboundary_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [h0 _ (forall_toMap_δ_mem σ _ fun t => (show V = Zᶜ from hV) ▸ hσV t), smul_zero]
  have hτZ : IsVanishingOn τ Zᶜ := hτ0 Zᶜ fun σ hσ _ => h0 σ hσ
  obtain ⟨x, hx, hxτ⟩ := Rho.exists_cocycle_eq_single ha hU hZ hZU hu hτ hτZ
  refine ⟨x, hx, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · rw [hxτ σ (Or.inr hσ), hτZ σ hσ, MonoidAlgebra.single_zero]
  · rw [hxτ σ (Or.inl hσ), hτψ σ ⟨U, mem_insert _ _, hσ⟩]
    simp only [ψ, w, if_pos hσ]

/-- **The primitive of a difference**: it vanishes off a closed set outside which the quotient of
the functions avoids the negative axis. -/
theorem IsWindingCocycle.exists_primitive (ha : IsGroupCocycle a) (hU : IsOpen U)
    (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, (∀ t, toMap e t ∈ U) →
      a e = u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)
    {F₀ F₁ : C(X, ℂ)} {Z₀ Z₁ W : Set X} {x₀ x₁ : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (h₀ : IsWindingCocycle a u U Z₀ F₀ x₀) (h₁ : IsWindingCocycle a u U Z₁ F₁ x₁)
    (hW : IsClosed W) (hWU : W ⊆ U) (hZ₀ : Z₀ ⊆ W) (hZ₁ : Z₁ ⊆ W)
    (hF : ∀ p ∈ U, p ∉ W → F₀ p ≠ 0 ∧ F₁ p / F₀ p ∈ Complex.slitPlane) :
    ∃ h : singularCochain X (MonoidAlgebra ℂ Γ) 1,
      equivariantCoboundary a h = x₁ - x₀ ∧ IsVanishingOn h Wᶜ := by
  classical
  obtain ⟨L, hL⟩ := exists_argPull_sub F₀ F₁
  set η := argPull F₁ - argPull F₀ - singularCoboundary ℤ X ℤ 0 L with hη
  have hδη : singularCoboundary ℤ X ℤ 1 η = windingClass F₁ - windingClass F₀ := by
    rw [hη, map_sub, map_sub, singularCoboundary_singularCoboundary, sub_zero]
    rfl
  let f : singularCochain X ℂ 1 := fun σ => (η σ : ℂ)
  let w : singularCochain X (MonoidAlgebra ℂ Γ) 1 := fun σ =>
    if ∀ t, toMap σ t ∈ U then MonoidAlgebra.single (u (toMap σ (stdSimplex.vertex 0))) (f σ) else 0
  have h0 : ∀ σ, (∀ t, toMap σ t ∈ Wᶜ) → w σ = 0 := fun σ hσ => by
    simp only [w, f]
    split_ifs with h
    · rw [hL σ fun t => hF _ (h t) (hσ t), Int.cast_zero, MonoidAlgebra.single_zero]
    · rfl
  have hδ : equivariantCoboundary a (x₁ - x₀) = 0 := by
    rw [← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply,
      h₁.cocycle, h₀.cocycle, sub_zero]
  obtain ⟨h, hh, hhw⟩ := exists_eq_coboundary_of_small (iUnion_interior_pair hU hW hWU) ha hδ w
    fun σ hσ => by
      obtain ⟨V, hV | hV, hσV⟩ := hσ <;> rw [range_subset_iff] at hσV
      · have hσU : ∀ t, toMap σ t ∈ U := fun t => hV ▸ hσV t
        rw [equivariantCoboundary_single hu hσU (f := f) fun i =>
          if_pos (forall_toMap_δ_mem σ i hσU), Pi.sub_apply, h₁.eq_single σ hσU,
          h₀.eq_single σ hσU, show f = (Int.castAddHom ℂ) ∘ η from rfl,
          singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ, hδη, ← MonoidAlgebra.single_sub]
        simp
      · have hσW : ∀ t, toMap σ t ∈ Wᶜ := fun t => (show V = Wᶜ from hV) ▸ hσV t
        have := fun i : Fin 3 => h0 ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)
          (forall_toMap_δ_mem σ i hσW)
        rw [Pi.sub_apply, h₁.support σ fun t ht => hσW t (hZ₁ ht),
          h₀.support σ fun t ht => hσW t (hZ₀ ht), sub_zero]
        simp [equivariantCoboundary, this]
  refine ⟨h, hh, fun σ hσ => ?_⟩
  rw [hhw σ ⟨Wᶜ, Or.inr rfl, range_subset_iff.2 hσ⟩, h0 σ hσ]

/-- **The class read through a map into the trivialised set** where the gauge is constant. -/
theorem IsWindingCocycle.pullCochain_eq {F : C(X, ℂ)}
    {x : singularCochain X (MonoidAlgebra ℂ Γ) 2} (h : IsWindingCocycle a u U Z F x)
    {Φ : C(Y, X)} (hΦ : ∀ y, Φ y ∈ U) {g : Γ} (hg : ∀ y, u (Φ y) = g)
    (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌) :
    pullCochain Φ x σ = MonoidAlgebra.single g ((windingClass (F.comp Φ) σ : ℤ) : ℂ) := by
  rw [pullCochain, h.eq_single, windingClass_comp, singularCochainMap_apply]
  · rw [toMap_toSSet_map, hg]
  · exact fun t => by rw [toMap_toSSet_map]; exact hΦ _

/-- **The class read in a tube** on which the gauge is constant and the function follows the disc
coordinate up to the signs `s` and `t`: a constant times an integral cocycle, off the core zero,
with value `s t` on every chain bounded by a positive meridian. -/
theorem IsWindingCocycle.exists_local_value {F : C(X, ℂ)}
    {x : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hx : IsWindingCocycle a u U Z F x)
    {Φ : C(Circle × ℂ, X)} (hΦ : ∀ y, Φ y ∈ U) {g : Γ} (hg : ∀ y, u (Φ y) = g) {s t : ℤ}
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h : ∀ τ ζ, ζ ≠ 0 → 0 < s * ζ.re * (F (Φ (τ, ζ))).re ∨
      ζ.re = 0 ∧ (F (Φ (τ, ζ))).re = 0 ∧ 0 < t * ζ.im * (F (Φ (τ, ζ))).im) :
    ∃ v : singularCochain (Circle × ℂ) ℤ 2, singularCoboundary ℤ _ ℤ 2 v = 0 ∧
      IsVanishingOn v (univ ×ˢ ({0} : Set ℂ))ᶜ ∧
      (∀ σ, pullCochain Φ x σ = MonoidAlgebra.single g ((v σ : ℤ) : ℂ)) ∧
      ∀ (τ : Circle) (R : ℝ), 0 < R → ∀ A : singularChain (Circle × ℂ) 2,
        singularChainBoundary _ 2 A = loopChain ⟨fun z => (τ, (R : ℂ) * z), by fun_prop⟩ →
          Finsupp.linearCombination ℤ v A = s * t := by
  refine ⟨windingClass (F.comp Φ), singularCoboundary_windingClass _,
    (isVanishingOn_windingClass _).mono fun y hy h0 => ?_, hx.pullCochain_eq hΦ hg,
    fun τ R hR A hA => linearCombination_windingClass _ hA hs ht fun z => ?_⟩
  · replace h0 : F (Φ (y.1, y.2)) = 0 := h0
    rcases h y.1 y.2 (fun e => hy ⟨mem_univ _, e⟩) with h' | ⟨-, -, h'⟩ <;> simp [h0] at h'
  · have hz : (R : ℂ) * z ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Circle.coe_ne_zero z)
    refine (h τ _ hz).imp (fun h' => ?_) fun h' => ?_
    · rw [Complex.re_ofReal_mul] at h'
      show 0 < (s : ℝ) * (z : ℂ).re * (F (Φ (τ, (R : ℂ) * z))).re
      nlinarith
    · obtain ⟨h1, h2, h'⟩ := h'
      rw [Complex.re_ofReal_mul, mul_eq_zero] at h1
      rw [Complex.im_ofReal_mul] at h'
      refine ⟨h1.resolve_left hR.ne', h2, ?_⟩
      show 0 < (t : ℝ) * (z : ℂ).im * (F (Φ (τ, (R : ℂ) * z))).im
      nlinarith

end FarTopology.Rank.Base

end
