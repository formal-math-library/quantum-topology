/-
The coproduct of the enveloping algebra of a Lie algebra, read as a Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Coproduct
import Canon.Lemmas.Quantization.TensorPair

/-!
# Two coproducts of the enveloping algebra of a Lie algebra

A Lie algebra is a Lie superalgebra whose odd part is zero. Its enveloping algebra has a coproduct
with values in the second tensor power, `UniversalEnvelopingAlgebra.comul`, and one with values in
the graded tensor square, `LieSuper.UniversalEnveloping.comul`. They are the same map.

## Main results

* `exists_algEquiv_comul`: an isomorphism of the two enveloping algebras, over the Lie algebra,
  under which the two coproducts and the two counits agree.
-/

namespace SharedLemmasB.EnvelopingCoproduct

open scoped TensorProduct

open LieSuper (UniversalEnveloping)

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

attribute [local instance] LieRing.ofAssociativeRing

/-- The enveloping algebra of a Lie algebra is that of every purely even Lie superalgebra with the
same bracket. -/
theorem exists_algEquiv (h : LieSuperalgebraB R L) (h0 : h.part 0 = ⊤)
    (hb : ∀ x y, h.bracket x y = ⁅x, y⁆) :
    ∃ e : UniversalEnvelopingAlgebra R L ≃ₐ[R] UniversalEnveloping h,
      ∀ x, e (UniversalEnvelopingAlgebra.ι R x) = UniversalEnveloping.ι h x := by
  have hodd : ∀ x ∈ h.part 1, x = 0 := fun x hx =>
    Submodule.disjoint_def.1 h.isCompl.disjoint x (h0 ▸ Submodule.mem_top) hx
  have hrel : ∀ (i j : ZMod 2) (x y : L), x ∈ h.part i → y ∈ h.part j →
      (UniversalEnvelopingAlgebra.ι R).toLinearMap x *
          (UniversalEnvelopingAlgebra.ι R).toLinearMap y =
        (-1 : R) ^ (i.val * j.val) • ((UniversalEnvelopingAlgebra.ι R).toLinearMap y *
          (UniversalEnvelopingAlgebra.ι R).toLinearMap x) +
        (UniversalEnvelopingAlgebra.ι R).toLinearMap (h.bracket x y) := by
    intro i j x y hx hy
    obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, hb]
      simp only [LieHom.coe_toLinearMap, LieHom.map_lie, LieRing.of_associative_ring_bracket]
      abel
    · rw [hodd x hx]
      simp
  let G : UniversalEnvelopingAlgebra R L →ₐ[R] UniversalEnveloping h :=
    UniversalEnvelopingAlgebra.lift R
      { toLinearMap := UniversalEnveloping.ι h
        map_lie' := fun {x y} => by
          have hxy := UniversalEnveloping.ι_mul_ι (g := h) (i := 0) (j := 0) (x := x) (y := y)
            (h0 ▸ Submodule.mem_top) (h0 ▸ Submodule.mem_top)
          rw [ZMod.val_zero, mul_zero, pow_zero, one_smul, hb] at hxy
          rw [LieRing.of_associative_ring_bracket]
          exact (sub_eq_of_eq_add' hxy).symm }
  have hG : ∀ x : L, G (UniversalEnvelopingAlgebra.ι R x) = UniversalEnveloping.ι h x := fun x =>
    UniversalEnvelopingAlgebra.lift_ι_apply R _ x
  let F : UniversalEnveloping h →ₐ[R] UniversalEnvelopingAlgebra R L :=
    UniversalEnveloping.lift (UniversalEnvelopingAlgebra.ι R).toLinearMap hrel
  have hF : ∀ x : L, F (UniversalEnveloping.ι h x) = UniversalEnvelopingAlgebra.ι R x := fun x =>
    UniversalEnveloping.lift_ι _ hrel x
  refine ⟨AlgEquiv.ofAlgHom G F ?_ ?_, hG⟩
  · refine UniversalEnveloping.hom_ext (LinearMap.ext fun x => ?_)
    change G (F (UniversalEnveloping.ι h x)) = UniversalEnveloping.ι h x
    rw [hF, hG]
  · refine UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x => ?_)
    change F (G (UniversalEnvelopingAlgebra.ι R x)) = UniversalEnvelopingAlgebra.ι R x
    rw [hG, hF]

/-- For a Lie algebra the coproduct with values in the second tensor power and that of the
enveloping superalgebra agree, and so do the counits: there are isomorphisms of the two enveloping
algebras and of the two tensor squares, the second one induced by the first, that match them. -/
theorem exists_algEquiv_comul (h : LieSuperalgebraB R L) (h0 : h.part 0 = ⊤)
    (hb : ∀ x y, h.bracket x y = ⁅x, y⁆) :
    ∃ (e : UniversalEnvelopingAlgebra R L ≃ₐ[R] UniversalEnveloping h)
      (m : (⨂[R] (_ : Fin 2), UniversalEnvelopingAlgebra R L) ≃ₐ[R]
        UniversalEnveloping h ⊗[R] UniversalEnveloping h),
      (∀ x, e (UniversalEnvelopingAlgebra.ι R x) = UniversalEnveloping.ι h x) ∧
      (∀ a b, m (PiTensorProduct.tprod R ![a, b]) = e a ⊗ₜ e b) ∧
      (∀ a, m (UniversalEnvelopingAlgebra.comul R L a) = UniversalEnveloping.comul h (e a)) ∧
      ∀ a, UniversalEnvelopingAlgebra.counit R L a = UniversalEnveloping.counit h (e a) := by
  obtain ⟨e, he⟩ := exists_algEquiv h h0 hb
  let p := AlgEquiv.ofBijective _ (UniversalEnvelopingAlgebra.tensorPair_bijective R L)
  have hp : ∀ a b, p.symm (PiTensorProduct.tprod R ![a, b]) = a ⊗ₜ b := fun a b => by
    rw [AlgEquiv.symm_apply_eq]
    change _ = UniversalEnvelopingAlgebra.tensorPair R L (a ⊗ₜ b)
    rw [UniversalEnvelopingAlgebra.tensorPair_tmul, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext i
    fin_cases i <;> simp
  let m := p.symm.trans (Algebra.TensorProduct.congr e e)
  have hm : ∀ a b, m (PiTensorProduct.tprod R ![a, b]) = e a ⊗ₜ e b := fun a b => by
    change Algebra.TensorProduct.congr e e (p.symm _) = _
    rw [hp]
    rfl
  let D : UniversalEnveloping h →ₐ[R] UniversalEnveloping h ⊗[R] UniversalEnveloping h :=
    AlgHom.ofLinearMap (UniversalEnveloping.comul h) UniversalEnveloping.comul_one
      (UniversalEnveloping.comul_mul_of_even h0)
  have hD : m.toAlgHom.comp (UniversalEnvelopingAlgebra.comul R L) = D.comp e.toAlgHom := by
    refine UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x => ?_)
    change m (UniversalEnvelopingAlgebra.comul R L (UniversalEnvelopingAlgebra.ι R x)) =
      UniversalEnveloping.comul h (e (UniversalEnvelopingAlgebra.ι R x))
    have hx : p.symm (UniversalEnvelopingAlgebra.comul R L (UniversalEnvelopingAlgebra.ι R x)) =
        UniversalEnvelopingAlgebra.ι R x ⊗ₜ 1 + 1 ⊗ₜ UniversalEnvelopingAlgebra.ι R x := by
      rw [AlgEquiv.symm_apply_eq, ← UniversalEnvelopingAlgebra.tensorPair_comulAlgHom]
      exact congrArg _ (UniversalEnvelopingAlgebra.lift_ι_apply R _ x)
    change Algebra.TensorProduct.congr e e (p.symm _) = _
    rw [hx, map_add, he, UniversalEnveloping.comul_ι]
    change e _ ⊗ₜ e _ + e _ ⊗ₜ e _ = _
    rw [he, map_one]
  have hC : UniversalEnvelopingAlgebra.counit R L =
      (UniversalEnveloping.counit h).comp e.toAlgHom := by
    refine UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x => ?_)
    change UniversalEnvelopingAlgebra.counit R L (UniversalEnvelopingAlgebra.ι R x) =
      UniversalEnveloping.counit h (e (UniversalEnvelopingAlgebra.ι R x))
    rw [he, UniversalEnveloping.counit_ι]
    exact UniversalEnvelopingAlgebra.lift_ι_apply R _ x
  exact ⟨e, m, he, hm, AlgHom.congr_fun hD, AlgHom.congr_fun hC⟩

end SharedLemmasB.EnvelopingCoproduct
