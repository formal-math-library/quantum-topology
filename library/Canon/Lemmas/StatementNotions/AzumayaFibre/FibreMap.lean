/-
The quantised character variety acts on the invariants of the simple modules of the moduli algebra.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.AdjointFunction
import Canon.Lemmas.StatementNotions.AzumayaFibre.Action
import Canon.Lemmas.StatementNotions.QuantumReduction.InvariantClass

/-!
# The invariants of the fibre

The small quantum group `SmallHopf G q` acts on the moduli algebra and leaves the functions of the
points alone.  In the simple module `W` over a point, what kills the vectors that it fixes is a
combination of its elements of counit zero.  So the classes of the moduli algebra modulo the moment
ideal that the small quantum group fixes act on these vectors.

## Main definitions and results

* `StatementNotions.AzumayaFibre.smallAction`: the action on the moduli algebra.
* `StatementNotions.AzumayaFibre.mem_span_iff_forall_apply_eq_zero`: what kills the fixed vectors.
* `StatementNotions.AzumayaFibre.exists_fibreMap`: the quantised character variety acts on them.
-/

open Coalgebra TensorProduct QuantumGroup
open ChainFactorization ChainFactorization.ClassicalCharacterVariety
open ShortProofs.CharacterVariety (actValues postcompose)
open ShortProofs.CharacterVariety.Model (invertedPoint)

noncomputable section

namespace StatementNotions.AzumayaFibre

open SmallHopf

section Vectors

variable {k H W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup W] [Module k W]
  {φ : H →ₐ[k] Module.End k W}

/-- The action on an endomorphism at an invariant vector. -/
theorem innerAct_apply_apply {w : W} (hw : w ∈ invariantVectors φ) (h : H) (b : Module.End k W) :
    innerAct φ h b w = φ h (b w) := by
  have h1 : ∑ i ∈ (ℛ k h).index, counit (R := k) ((ℛ k h).right i) • (ℛ k h).left i = h := by
    have h2 := congr(TensorProduct.rid k H $(Coalgebra.sum_tmul_counit_eq (R := k) (ℛ k h)))
    simpa [-Coalgebra.sum_tmul_counit_eq, map_sum] using h2
  refine Eq.trans ?_ (LinearMap.congr_fun (map_mul_eq_sum φ h b) w).symm
  conv_lhs => rw [← h1]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    mem_invariantVectors.1 hw]

/-- **What kills the invariant vectors** is a combination of the elements of counit zero. -/
theorem mem_span_iff_forall_apply_eq_zero [Module.Finite k H] {b : Module.End k W} :
    b ∈ Ideal.span (φ '' {h | counit (R := k) h = 0}) ↔ ∀ w ∈ invariantVectors φ, b w = 0 := by
  refine ⟨fun hb w hw => ?_, fun hb => ?_⟩
  · induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h, hh, rfl⟩ := hb
      rw [mem_invariantVectors.1 hw, show counit (R := k) h = 0 from hh, zero_smul]
    | zero => rfl
    | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_eq_mul, Module.End.mul_apply, hb, map_zero]
  · let e := Module.finBasis k H
    let Φ : W →ₗ[k] Fin (Module.finrank k H) → W :=
      LinearMap.pi fun i => φ (e i - algebraMap k H (counit (e i)))
    have hΦ : LinearMap.ker Φ ≤ LinearMap.ker b := fun w hw => by
      refine hb w (mem_invariantVectors.2 fun h => ?_)
      have h1 (i) : φ (e i) w = counit (R := k) (e i) • w := by
        have h2 := congrFun hw i
        rwa [LinearMap.pi_apply, map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.zero_apply,
          sub_eq_zero, Module.algebraMap_end_apply] at h2
      exact LinearMap.congr_fun (f := LinearMap.applyₗ w ∘ₗ φ.toLinearMap)
        (g := LinearMap.toSpanSingleton k W w ∘ₗ counit) (e.ext h1) h
    obtain ⟨s, hs⟩ := ((LinearMap.ker Φ).liftQ Φ le_rfl).exists_leftInverse_of_injective
      (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    let c : (Fin (Module.finrank k H) → W) →ₗ[k] W := (LinearMap.ker Φ).liftQ b hΦ ∘ₗ s
    have hc : b = ∑ i, (c ∘ₗ LinearMap.single k _ i) * φ (e i - algebraMap k H (counit (e i))) := by
      refine LinearMap.ext fun w => ?_
      have h1 : c (Φ w) = b w :=
        congrArg ((LinearMap.ker Φ).liftQ b hΦ) (LinearMap.congr_fun hs (Submodule.Quotient.mk w))
      rw [← h1, ← LinearMap.sum_single_apply _ (Φ w), map_sum, LinearMap.sum_apply]
      rfl
    rw [hc]
    refine sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ?_, rfl⟩)
    simp

end Vectors

/-- The law of a module algebra, for a coproduct that is a sum. -/
theorem apply_mul_of_sum {k H A : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring A]
    [Algebra k A] {f : H →ₐ[k] Module.End k A} {h : H} {ι : Type*} {s : Finset ι} {x y : ι → H}
    (hh : ∑ i ∈ s, x i ⊗ₜ[k] y i = comul h) {a b : A}
    (hab : f h (a * b) = ∑ i ∈ s, f (x i) a * f (y i) b) :
    f h (a * b) = LinearMap.mul' k A (TensorProduct.map (TensorProduct.lift f.toLinearMap)
      (TensorProduct.lift f.toLinearMap) (TensorProduct.tensorTensorTensorComm k H H A A
        (comul (R := k) h ⊗ₜ (a ⊗ₜ b)))) := by
  rw [hab, ← hh]
  simp [TensorProduct.sum_tmul]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

variable (D g) in
/-- **The small quantum group acts on the moduli algebra.** -/
def smallAction : Bialgebra.ModuleAlgebra ℂ (SmallHopf G q) (moduliAlgebra D g) where
  act := Ideal.Quotient.liftₐ _ ((moduliAlgebra.action D g).act.comp (G.smallSubalgebra q).val)
    fun a ha => LinearMap.ext fun x => act_eq_zero_of_mem_kernel ha x
  act_mul h a b := by
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h
    exact apply_mul_of_sum (sum_mk_tmul_mk h) (act_coe_mul h a b)
  act_one h := by
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h
    refine ((moduliAlgebra.action D g).act_one h).trans ?_
    rw [counit_coe]
    rfl

omit hq in
/-- What the quantum group fixes modulo an ideal, the small quantum group fixes. -/
theorem smallAction_sub_mem {J : Ideal (moduliAlgebra D g)} {a : moduliAlgebra D g}
    (ha : ∀ h, (moduliAlgebra.action D g).act h a - counit (R := ℂ) h • a ∈ J)
    (h : SmallHopf G q) : (smallAction D g).act h a - counit (R := ℂ) h • a ∈ J := by
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h
  have h1 := ha h
  rwa [counit_coe] at h1

/-- The small quantum group acts on the functions of the points by the counit. -/
theorem smallAction_map (hFr : IsFrobeniusMap D g Fr) (h : SmallHopf G q)
    (f : FramedRing (ClassicalFunctions G) g) :
    (smallAction D g).act h (Fr f) = Coalgebra.counit (R := ℂ) h • Fr f := by
  have key : actValues (smallAction D g) Fr =
      (postcompose Fr).comp ClassicalPoint.constFunction := by
    refine PiTensorProduct.algHom_ext fun i => AlgHom.ext fun x => WithConv.ext (LinearMap.ext
      fun h => ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
    obtain ⟨y, hy⟩ : ∃ y, (invertedPoint G g i).hom y =
        (universalPoint (ClassicalFunctions G) g i).hom x := by
      rcases i with n | n
      · exact ⟨x, rfl⟩
      · let p := universalPoint (ClassicalFunctions G) g (.inr n)
        exact ⟨HopfAlgebra.antipode ℂ x, (AlgHom.congr_fun (AffineGroup.Points.inv_hom p⁻¹)
          x).symm.trans (congrArg (fun p => p.hom x) (inv_inv p))⟩
    have h1 := act_coe_map hFr a i y
    rw [hy, ← map_smul] at h1
    exact h1
  rw [← map_smul]
  exact LinearMap.congr_fun (congrArg WithConv.ofConv (AlgHom.congr_fun key f)) h

omit hq in
/-- The small quantum group acts through the moment map. -/
theorem map_smallAction {B : Type*} [Ring B] [Algebra ℂ B] {π : moduliAlgebra D g →ₐ[ℂ] B}
    {φ : SmallHopf G q →ₐ[ℂ] B} (hφ : IsMomentMap π φ) (h : SmallHopf G q)
    (x : moduliAlgebra D g) : π ((smallAction D g).act h x) = innerAct φ h (π x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
  exact map_act hφ a x

section Fibre

variable {χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ} {W : Type}
    [AddCommGroup W] [Module ℂ W] {π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W}
    {φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W} (h : IsFibreRep Fr χ π φ)

include h

/-- The moment ideal kills the invariant vectors. -/
theorem apply_eq_zero_of_mem_momentIdeal {a : moduliAlgebra D g} (ha : a ∈ momentIdeal D g) {w : W}
    (hw : w ∈ invariantVectors φ) : π a w = 0 :=
  mem_span_iff_forall_apply_eq_zero.1 (h.map_momentIdeal ▸ Ideal.mem_map_of_mem π ha) w hw

/-- Elements with invariant class keep the invariant vectors. -/
theorem apply_mem_invariantVectors {a : moduliAlgebra D g} (ha : ∀ x : SmallHopf G q,
    (smallAction D g).act x a - counit (R := ℂ) x • a ∈ momentIdeal D g) {w : W}
    (hw : w ∈ invariantVectors φ) : π a w ∈ invariantVectors φ := by
  refine mem_invariantVectors.2 fun x => ?_
  have h1 := apply_eq_zero_of_mem_momentIdeal h (ha x) hw
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_smul, LinearMap.smul_apply,
    map_smallAction h.isMomentMap, innerAct_apply_apply hw] at h1
  exact h1

/-- **The quantised character variety acts on the invariants of the fibre.** -/
theorem exists_fibreMap :
    ∃ θ : quantumCharacterVariety D g →ₐ[ℂ] Module.End ℂ (invariantVectors φ),
      ∀ (x : quantumCharacterVariety D g) (a : moduliAlgebra D g), x.1 = Submodule.Quotient.mk a →
        ∀ w, (θ x w : W) = π a w := by
  choose A hA' using fun x : quantumCharacterVariety D g => Submodule.Quotient.mk_surjective _ x.1
  have hA (x) := mk_mem_invariantsModulo_iff.1 ((hA' x).symm ▸ x.2)
  let f (x) : Module.End ℂ (invariantVectors φ) :=
    (π (A x)).restrict fun w hw => apply_mem_invariantVectors h (smallAction_sub_mem (hA x)) hw
  have hf (x) (a) (hx : x.1 = Submodule.Quotient.mk a) (w) : (f x w : W) = π a w := by
    have h1 := apply_eq_zero_of_mem_momentIdeal h
      ((Submodule.Quotient.eq _).1 ((hA' x).trans hx)) w.2
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
  refine ⟨AlgHom.ofLinearMap ⟨⟨f, fun x y => ?_⟩, fun c x => ?_⟩ ?_ fun x y => ?_, hf⟩
  · refine LinearMap.ext fun w => Subtype.ext ((hf (x + y) (A x + A y) ?_ w).trans ?_)
    · exact congrArg₂ (· + ·) (hA' x).symm (hA' y).symm
    · rw [map_add]
      rfl
  · refine LinearMap.ext fun w => Subtype.ext ((hf (c • x) (c • A x) ?_ w).trans ?_)
    · exact congrArg (c • ·) (hA' x).symm
    · rw [map_smul]
      rfl
  · refine LinearMap.ext fun w => Subtype.ext ((hf 1 1 rfl w).trans ?_)
    rw [map_one]
    rfl
  · refine LinearMap.ext fun w => Subtype.ext ((hf (x * y) (A x * A y) ?_ w).trans ?_)
    · change quantumCharacterVariety.mulRight y x.1 = _
      rw [← hA' x]
      exact congrArg (A x • ·) (hA' y).symm
    · rw [map_mul]
      rfl

end Fibre

end StatementNotions.AzumayaFibre

end
