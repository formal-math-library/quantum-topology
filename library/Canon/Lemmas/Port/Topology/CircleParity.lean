import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Topology.Homotopy.Lifting

/-!
# The parity' of loops of the circle

The double cover `z ↦ z ^ 2` of the circle gives a homomorphism from the fundamental group to
`{±1}`. It is `-1` on every loop that is antipodal to itself half a period later.
-/

noncomputable section

open scoped unitInterval

namespace Circle

theorem eq_one_or_eq_neg_one_of_mem_ker' {k : Circle}
    (hk : k ∈ (powMonoidHom (α := Circle) 2).ker) : k = 1 ∨ k = -1 := by
  have h : (k : ℂ) ^ 2 = 1 := by
    simpa using congrArg (fun z : Circle => (z : ℂ)) (MonoidHom.mem_ker.1 hk)
  exact (sq_eq_one_iff.1 h).imp (fun h => Circle.ext (by simpa using h))
    (fun h => Circle.ext (by simpa using h))

open Classical in
/-- The sign of a square root of one in the circle. -/
def squareRootSign' : (powMonoidHom (α := Circle) 2).ker →* ℤˣ where
  toFun k := if k = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' := by
    intro a b
    rcases eq_one_or_eq_neg_one_of_mem_ker' a.2 with ha | ha <;>
      rcases eq_one_or_eq_neg_one_of_mem_ker' b.2 with hb | hb <;>
      simp [Subtype.ext_iff, ha, hb, Circle.neg_ne_self]

theorem squareRootSign_eq_one_iff' {k : (powMonoidHom (α := Circle) 2).ker} :
    squareRootSign' k = 1 ↔ k = 1 := by
  unfold squareRootSign'
  by_cases h : k = 1 <;> simp [h]

/-- A chosen square root, in the fibre of the double cover. -/
def sqrtPoint' (x : Circle) : (· ^ 2 : Circle → Circle) ⁻¹' {x} :=
  ⟨_, (Circle.isQuotientCoveringMap_npow 2).surjective x |>.choose_spec⟩

/-- The parity' of a loop: the monodromy sign of the double cover `z ↦ z ^ 2`. -/
def parity' (x : Circle) : FundamentalGroup Circle x →* ℤˣ :=
  squareRootSign'.comp <| MulOpposite.opMulEquiv.symm.toMonoidHom.comp <|
    (Circle.isQuotientCoveringMap_npow 2).fundamentalGroupToMulOpposite (sqrtPoint' x)

theorem parity_eq_one_iff' {x : Circle} {g : FundamentalGroup Circle x} :
    parity' x g = 1 ↔
      (Circle.isQuotientCoveringMap_npow 2).isCoveringMap.monodromy g (sqrtPoint' x) =
        sqrtPoint' x := by
  rw [← (Circle.isQuotientCoveringMap_npow 2).fundamentalGroupToMulOpposite_eq_one_iff]
  simp only [parity', MonoidHom.comp_apply, squareRootSign_eq_one_iff']
  exact MulEquiv.map_eq_one_iff _

/-- A closed path whose second half is antipodal to its first half does not lift to a closed
path of the double cover. -/
theorem monodromy_ne_of_antipodal' {y : Circle} (ℓ : Path y y)
    (h : ∀ s t : I, (t : ℝ) = s + 1 / 2 → ℓ t = -ℓ s)
    (e : (· ^ 2 : Circle → Circle) ⁻¹' {y}) :
    (Circle.isQuotientCoveringMap_npow 2).isCoveringMap.monodromy (.mk ℓ) e ≠ e := by
  intro hcon
  let cov := (Circle.isQuotientCoveringMap_npow 2).isCoveringMap
  have he : ℓ 0 = (e : Circle) ^ 2 := ℓ.source.trans e.2.symm
  let L : C(I, Circle) := cov.liftPath ℓ.toContinuousMap e he
  have hL : ∀ t, L t ^ 2 = ℓ t := congrFun (cov.liftPath_lifts ℓ.toContinuousMap e he)
  have hL1 : L 1 = L 0 := (congrArg Subtype.val hcon).trans (cov.liftPath_zero ..).symm
  let a : I → I := fun t => ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  let b : I → I := fun t => ⟨(t : ℝ) / 2 + 1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  have h0 : a 0 = 0 := Subtype.ext (by simp [a])
  have h1 : b 1 = 1 := Subtype.ext (by norm_num [b])
  have hmid : a 1 = b 0 := Subtype.ext (by norm_num [a, b])
  let k : Circle := L (b 0) / L (a 0)
  have hk : k ^ 2 = -1 := by
    rw [div_pow, hL, hL, h (a 0) (b 0) (by simp [a, b]), neg_div, div_self']
  have key : (fun t => L (b t)) = fun t => k * L (a t) := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => ?_) 0 ?_
    · simp only [Function.comp_apply, mul_pow, hk, hL]
      rw [h (a t) (b t) (by simp [a, b]), neg_one_mul]
    · simp [k]
  have e1 : L (b 1) = k * L (a 1) := congrFun key 1
  have e0 : L (b 0) = k * L (a 0) := congrFun key 0
  rw [hmid, e0, ← mul_assoc, ← pow_two, hk, h1, h0, hL1, neg_one_mul] at e1
  exact Circle.neg_ne_self (L 0) e1.symm

/-- The parity' of a conjugate of a loop that is antipodal to itself half a period later. -/
theorem parity_conj_of_antipodal' {x y : Circle} (p : Path x y) (ℓ : Path y y)
    (h : ∀ s t : I, (t : ℝ) = s + 1 / 2 → ℓ t = -ℓ s) :
    parity' x (FundamentalGroup.fromPath (.mk ((p.trans ℓ).trans p.symm))) = -1 := by
  refine (Int.units_eq_one_or _).resolve_left fun h1 => ?_
  let cov := (Circle.isQuotientCoveringMap_npow 2).isCoveringMap
  have hm : cov.monodromy (.mk ((p.trans ℓ).trans p.symm)) (sqrtPoint' x) = sqrtPoint' x :=
    parity_eq_one_iff'.1 h1
  rw [Path.Homotopic.Quotient.mk_trans, cov.monodromy_trans_apply,
    Path.Homotopic.Quotient.mk_trans, cov.monodromy_trans_apply] at hm
  refine monodromy_ne_of_antipodal' ℓ h (cov.monodromy (.mk p) (sqrtPoint' x))
    ((cov.monodromy_bijective (.mk p.symm)).1 (hm.trans ?_))
  rw [← cov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans_symm p),
    Path.Homotopic.Quotient.mk_refl, cov.monodromy_refl, id_eq]

end Circle
