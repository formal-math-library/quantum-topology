import Canon.Lemmas.PDG.Derived.GroundFieldOp
import Canon.Lemmas.PDG.Derived.ShiftModule
import Canon.Lemmas.PDG.Morita.DualAdjunction
import Canon.Lemmas.PDG.Morita.K0

/-!
# The Grothendieck group along a Morita equivalence with a ground field

If tensoring with `P` is a Morita equivalence from the ground field `B`, compact modules are, up to
isomorphism in the derived category, `P ⊗ V` with `V` finite-dimensional
(`PDG.Mod.IsMorita.exists_iso_tensorMod`), and the Grothendieck group is free of rank one over
`O_p` on the class of `P`, the class of `P ⊗ V` being the Euler characteristic of `V` times that
(`PDG.Mod.IsMorita.bijective_smul`, `PDG.Mod.IsMorita.of_eq_smul`).
-/

noncomputable section

open CategoryTheory Limits Module
open scoped TensorProduct

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ}

namespace Ground

variable (hB : Function.Bijective (algebraMap k B.carrier))

/-- The ground ring as a line. -/
def scalars : B.carrier ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (Algebra.linearMap k B.carrier) hB).symm

include hB in
/-- The regular module of a ground ring is finite-dimensional. -/
theorem finite_mod_regular : FiniteDimensional k (Mod.regular B).carrier :=
  Module.Finite.of_surjective (Algebra.linearMap k B.carrier) hB.2

end Ground

variable [Fact p.Prime] [CharP k p]

namespace Mod

variable (hB : Function.Bijective (algebraMap k B.carrier)) (P : Mod A)

include hB in
/-- Tensoring with the ground ring does nothing. -/
theorem nonempty_tensorMod_regular_iso : Nonempty (P.tensorMod (regular B) ≅ P) := by
  let e : P.carrier ⊗[k] B.carrier ≃ₗ[A.carrier] P.carrier :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A.carrier P.carrier)
      (Ground.scalars hB)).trans (TensorProduct.AlgebraTensorModule.rid k A.carrier P.carrier)
  have he : ∀ (m : P.carrier) (b : B.carrier), e (m ⊗ₜ[k] b) = Ground.scalars hB b • m :=
    fun m b => rfl
  have hone : Ground.scalars hB (1 : B.carrier) = 1 :=
    (LinearEquiv.symm_apply_eq _).2 (map_one (algebraMap k B.carrier)).symm
  let f : P.tensorMod (regular B) ⟶ P :=
    { toLinearMap := e.toLinearMap
      map_mem := fun n x hx => by
        refine Submodule.tensorGrading_induction (p := fun x => e x ∈ P.grading n)
          (by rw [map_zero]; exact zero_mem _) (fun i j hij m hm b hb => ?_)
          (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
          (fun c x hx => by
            change e.toLinearMap (c • x) ∈ _
            rw [LinearMap.map_smul_of_tower]
            exact Submodule.smul_mem _ c hx) hx
        rw [he]
        rcases eq_or_ne j 0 with rfl | hj
        · rw [← hij, add_zero]
          exact Submodule.smul_mem _ _ hm
        · rw [Ground.eq_zero_of_mem hB hj hb, map_zero, zero_smul]
          exact zero_mem _
      map_d := fun (x : P.carrier ⊗[k] B.carrier) => by
        change e ((TensorProduct.map P.d (LinearMap.id : B.carrier →ₗ[k] B.carrier) +
          TensorProduct.map LinearMap.id B.d :
            P.carrier ⊗[k] B.carrier →ₗ[k] P.carrier ⊗[k] B.carrier) x) = P.d (e x)
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul m b =>
          change e (P.d m ⊗ₜ[k] b + m ⊗ₜ[k] B.d b) = P.d (e (m ⊗ₜ[k] b))
          rw [Ground.d_eq_zero hB, TensorProduct.tmul_zero, add_zero, he, he, map_smul]
        | add x y hx hy => simp only [map_add, hx, hy] }
  exact ⟨{
    hom := f
    inv :=
      { toLinearMap := e.symm.toLinearMap
        map_mem := fun n m hm => by
          have h : e.symm m = m ⊗ₜ[k] (1 : B.carrier) := by
            rw [LinearEquiv.symm_apply_eq, he, hone, one_smul]
          change e.symm m ∈ Submodule.tensorGrading P.grading B.grading n
          rw [h, ← add_zero n]
          exact Submodule.tmul_mem_tensorGrading hm B.isPDGAlgebra.graded.one_mem
        map_d := fun m => by
          change e.symm (P.d m) = _
          refine e.symm_apply_eq.2 ?_
          refine Eq.trans ?_ (f.map_d (e.symm m)).symm
          exact congrArg P.d (e.apply_symm_apply m).symm }
    hom_inv_id := Mod.Hom.ext <| LinearMap.ext e.symm_apply_apply
    inv_hom_id := Mod.Hom.ext <| LinearMap.ext e.apply_symm_apply }⟩

end Mod

namespace Mod.IsMorita

variable {P : Mod A} (h : P.IsMorita B) (hB : Function.Bijective (algebraMap k B.carrier))

include hB h in
/-- A compact module is the generator tensored with a finite-dimensional complex. -/
theorem exists_iso_tensorMod {M : Mod A} (hM : IsCompact.{u} (toDerived M)) :
    ∃ V : Mod B, FiniteDimensional k V.carrier ∧
      Nonempty (toDerived M ≅ toDerived (P.tensorMod V)) := by
  have := hasCoproducts_derivedCategory (A := A)
  have := hasCoproducts_derivedCategory (A := B)
  have := h.isEquivalence
  let E := (P.derivedTensor (B := B)).asEquivalence
  obtain ⟨V, hV, ⟨e⟩⟩ := (Ground.isCompact_iff hB _).1 (hM.map E.symm)
  exact ⟨V, hV, ⟨(E.counitIso.app _).symm ≪≫ P.derivedTensor.mapIso e ≪≫ P.derivedTensorIso V⟩⟩

include hB h in
/-- The generator tensored with a finite-dimensional complex is compact. -/
theorem isCompact_tensorMod (V : Mod B) [FiniteDimensional k V.carrier] :
    IsCompact.{u} (toDerived (P.tensorMod V)) := by
  have := hasCoproducts_derivedCategory (A := A)
  have := hasCoproducts_derivedCategory (A := B)
  exact (h.isCompact_derivedTensor (Ground.isCompact_toDerived hB V)).of_iso
    (P.derivedTensorIso V)

include hB h in
/-- The generator is compact. -/
theorem isCompact : IsCompact.{u} (toDerived P) :=
  have := Ground.finite_mod_regular hB
  (h.isCompact_tensorMod hB (regular B)).of_iso
    (toDerivedIso (P.nonempty_tensorMod_regular_iso hB).some)

end Mod.IsMorita

namespace Mod.IsMorita

variable {A B : Alg k p 2} {P : Mod A} (h : P.IsMorita B)
  (hB : Function.Bijective (algebraMap k B.carrier))
  [Module (SmallQuantumRing p) (GrothendieckGroup A)]
  (hq : ∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)),
    ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
      (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
        GrothendieckGroup.of (toDerived (M.shift 1)) hM')

include hB h hq in
/-- The class of a compact module that is the generator tensored with `V` is the Euler
characteristic of `V` times the class of the generator, and these classes are free. -/
theorem of_eq_smul_and_bijective :
    (∀ (V : Mod B) [FiniteDimensional k V.carrier] (X : DerivedCategory A)
      (hX : IsCompact.{u} X), Nonempty (X ≅ toDerived (P.tensorMod V)) →
      GrothendieckGroup.of X hX =
        Ground.cyclotomicClass V • GrothendieckGroup.of (toDerived P) (h.isCompact hB)) ∧
    Function.Bijective fun c : SmallQuantumRing p =>
      c • GrothendieckGroup.of (toDerived P) (h.isCompact hB) := by
  classical
  have := hasCoproducts_derivedCategory (A := A)
  have := hasCoproducts_derivedCategory (A := B)
  obtain ⟨e, he⟩ := h.exists_grothendieckGroup_equiv
  obtain ⟨ψ, hψ, hval, -, -⟩ := Ground.exists_cyclotomicHom hB
  let ψe := AddEquiv.ofBijective ψ hψ
  let ε : SmallQuantumRing p ≃+ GrothendieckGroup A := ψe.symm.trans e
  have key : ∀ (V : Mod B) [FiniteDimensional k V.carrier] (X : DerivedCategory A)
      (hX : IsCompact.{u} X), Nonempty (X ≅ toDerived (P.tensorMod V)) →
      GrothendieckGroup.of X hX = ε (Ground.cyclotomicClass V) := by
    intro V _ X hX ⟨i⟩
    have hV := Ground.isCompact_toDerived hB V
    have : ψe.symm (Ground.cyclotomicClass V) = GrothendieckGroup.of (toDerived V) hV :=
      ψe.symm_apply_eq.2 (hval V hV).symm
    rw [AddEquiv.trans_apply, this, he]
    exact GrothendieckGroup.of_eq_of_iso _ _ (i ≪≫ (P.derivedTensorIso V).symm)
  have hroot : ∀ c, ε ((SmallQuantumRing.q p : SmallQuantumRing p) * c) =
      (SmallQuantumRing.q p : SmallQuantumRing p) • ε c := by
    intro c
    suffices H : ε.toAddMonoidHom.comp ((AddMonoidHom.mulLeft
        (SmallQuantumRing.q p : SmallQuantumRing p)).comp ψ) =
        (DistribSMul.toAddMonoidHom (GrothendieckGroup A)
          (SmallQuantumRing.q p : SmallQuantumRing p)).comp (ε.toAddMonoidHom.comp ψ) by
      have := DFunLike.congr_fun H (ψe.symm c)
      simpa [ψe.apply_symm_apply c, show ψ (ψe.symm c) = c from ψe.apply_symm_apply c] using this
    refine GrothendieckGroup.hom_ext fun X hX => ?_
    obtain ⟨V, hV, ⟨i⟩⟩ := (Ground.isCompact_iff hB X).1 hX
    have hVc := hX.of_iso i
    have : FiniteDimensional k (V.shift 1).carrier := hV
    rw [GrothendieckGroup.of_eq_of_iso hX hVc i]
    simp only [AddMonoidHom.comp_apply, hval, AddMonoidHom.coe_mulLeft, AddEquiv.coe_toAddMonoidHom,
      DistribSMul.toAddMonoidHom_apply]
    rw [← key V (toDerived (P.tensorMod V)) (h.isCompact_tensorMod hB V) ⟨Iso.refl _⟩]
    obtain ⟨hc, hs⟩ := hq (P.tensorMod V) (h.isCompact_tensorMod hB V)
    rw [hs, show (SmallQuantumRing.q p : SmallQuantumRing p) * Ground.cyclotomicClass V =
      Ground.cyclotomicClass (V.shift 1) by
        rw [Ground.cyclotomicClass_shift, zpow_one]]
    exact (key (V.shift 1) _ hc ⟨toDerivedIso (P.tensorShiftIso V 1).symm⟩).symm
  have hlin : ∀ c d, ε (c * d) = c • ε d := by
    intro c
    let mk : Polynomial ℤ →+* SmallQuantumRing p := AdjoinRoot.mk _
    obtain ⟨f, rfl⟩ : ∃ f, mk f = c := AdjoinRoot.mk_surjective c
    induction f using Polynomial.induction_on with
    | C a =>
      intro d
      rw [show mk (Polynomial.C a) = (a : SmallQuantumRing p) from
          eq_intCast (mk.comp Polynomial.C) a,
        ← zsmul_eq_mul, map_zsmul, Int.cast_smul_eq_zsmul]
    | add f g hf hg => intro d; rw [map_add, add_mul, map_add, hf, hg, add_smul]
    | monomial n a hn =>
      intro d
      rw [pow_succ, ← mul_assoc, mk.map_mul,
        show mk Polynomial.X = (SmallQuantumRing.q p : SmallQuantumRing p) from rfl, mul_assoc, hn,
        hroot, smul_smul]
  have hone : ε 1 = GrothendieckGroup.of (toDerived P) (h.isCompact hB) := by
    have := Ground.finite_mod_regular hB
    have h1 : Ground.cyclotomicClass (regular B) = 1 := by
      have hd : PComplex.gradedDim (regular B).grading = LaurentPolynomial.T 0 := by
        rw [← Ground.gradedDim_line hB 0, Mod.gradedDim_shift]
        simp
      rw [Ground.cyclotomicClass, hd, LaurentPolynomial.T_zero, map_one]
    rw [← h1]
    exact (key (regular B) _ (h.isCompact hB)
      ⟨toDerivedIso (P.nonempty_tensorMod_regular_iso hB).some.symm⟩).symm
  have hsmul : ∀ c, ε c = c • GrothendieckGroup.of (toDerived P) (h.isCompact hB) := fun c => by
    rw [← hone, ← hlin, mul_one]
  refine ⟨fun V _ X hX i => (key V X hX i).trans (hsmul _), ?_⟩
  rw [← funext hsmul]
  exact ε.bijective

include hB h hq in
/-- The class of a module isomorphic to the generator tensored with `V`. -/
theorem of_eq_smul (V : Mod B) [FiniteDimensional k V.carrier] {X : DerivedCategory A}
    (hX : IsCompact.{u} X) (i : X ≅ toDerived (P.tensorMod V)) :
    GrothendieckGroup.of X hX =
      Ground.cyclotomicClass V • GrothendieckGroup.of (toDerived P) (h.isCompact hB) :=
  (h.of_eq_smul_and_bijective hB hq).1 V X hX ⟨i⟩

include hB h hq in
/-- The Grothendieck group is free on the class of the generator. -/
theorem bijective_smul :
    Function.Bijective fun c : SmallQuantumRing p =>
      c • GrothendieckGroup.of (toDerived P) (h.isCompact hB) :=
  (h.of_eq_smul_and_bijective hB hq).2

end Mod.IsMorita

end PDG
