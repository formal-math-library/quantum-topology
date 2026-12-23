/-
Every Weyl module of type A is the representation of a comodule of `O_q(SL_n)`.
-/
import Canon.Lemmas.Tilting.General.CategoryDimNeZero
import Canon.Lemmas.VerlindeSL.TiltingModules.Fundamental
import Canon.Lemmas.VerlindeSL.TiltingModules.Subcomodule
import Canon.Lemmas.VerlindeSL.TiltingModules.VectorRepresentation

/-!
# Weyl modules as comodules

Let `q` be a complex unit, a root of unity of any order included.  A tensor power of the vector
comodule of `O_q(SL_(n+1))` is a tilting module of the restricted quantum group of type `A_n`, and
every Weyl module occurs in a Weyl filtration of one of them.  As subspaces stable under the quantum
group are subcomodules, every Weyl module is the representation of a comodule.

* `VerlindeSL.exists_toRep_of_injective`, `VerlindeSL.exists_toRep_of_surjective`: submodules and
  quotients of the representation of a comodule are representations of comodules.
* `VerlindeSL.exists_weylMultiplicity_ne_zero`: the Weyl modules in tensor powers of the vector
  comodule.
* `VerlindeSL.exists_toRep_weylModule`: the Weyl modules as comodules.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

section Subquotient

variable {X : FDComod ℂ (OqSL ℂ q (n + 1)).1} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q →ₐ[ℂ] Module.End ℂ W}

/-- A representation that embeds in the representation of a comodule is the representation of a
comodule. -/
theorem exists_toRep_of_injective {i : W →ₗ[ℂ] X}
    (hi : Hopf.IsRepHom σ ((toRep q n).obj X).ρ i) (hinj : Function.Injective i) :
    ∃ (Y : FDComod ℂ (OqSL ℂ q (n + 1)).1) (e : W ≃ₗ[ℂ] Y),
      Hopf.IsRepHom σ ((toRep q n).obj Y).ρ e.toLinearMap := by
  obtain ⟨Y, -, f, -, hf, -, hr, -⟩ := exists_exact X (LinearMap.range i) (by
    rintro u _ ⟨w, rfl⟩
    exact ⟨σ u w, hi.apply u w⟩)
  let e : W ≃ₗ[ℂ] Y := (LinearEquiv.ofInjective i hinj).trans
    ((LinearEquiv.ofEq _ _ hr.symm).trans (LinearEquiv.ofInjective _ hf).symm)
  have he : ∀ w, FDComod.Hom.toLinearMap f (e w) = i w := fun w =>
    congrArg Subtype.val ((LinearEquiv.ofInjective _ hf).apply_symm_apply _)
  refine ⟨Y, e, fun u => LinearMap.ext fun w => hf ?_⟩
  refine (he _).trans ((hi.apply u w).trans ?_)
  exact (congrArg (((toRep q n).obj X).ρ u) (he w)).symm.trans
    (Hopf.IsRepHom.apply ((toRep q n).map f).2 u (e w)).symm

/-- A representation `W` that is a quotient of the representation of a comodule `X` is the
representation of a comodule `Z`, a quotient of `X`. -/
theorem exists_toRep_of_surjective {s : X →ₗ[ℂ] W}
    (hs : Hopf.IsRepHom ((toRep q n).obj X).ρ σ s) (hsurj : Function.Surjective s) :
    ∃ (Z : FDComod ℂ (OqSL ℂ q (n + 1)).1) (g : X ⟶ Z) (e : W ≃ₗ[ℂ] Z),
      Hopf.IsRepHom σ ((toRep q n).obj Z).ρ e.toLinearMap ∧
        ∀ v, e (s v) = FDComod.Hom.toLinearMap g v := by
  obtain ⟨-, Z, -, g, -, hg, -, hk⟩ := exists_exact X (LinearMap.ker s) fun u v hv =>
    (hs.apply u v).trans ((congrArg (σ u) hv).trans (map_zero _))
  let e : W ≃ₗ[ℂ] Z := (s.quotKerEquivOfSurjective hsurj).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk.symm).trans
      ((FDComod.Hom.toLinearMap g).quotKerEquivOfSurjective hg))
  have he : ∀ v, e (s v) = FDComod.Hom.toLinearMap g v := fun v =>
    congrArg ((Submodule.quotEquivOfEq _ _ hk.symm).trans
      ((FDComod.Hom.toLinearMap g).quotKerEquivOfSurjective hg))
      ((s.quotKerEquivOfSurjective hsurj).symm_apply_apply (Submodule.Quotient.mk v))
  refine ⟨Z, g, e, fun u => LinearMap.ext fun w => ?_, he⟩
  obtain ⟨v, rfl⟩ := hsurj w
  exact (congrArg e (hs.apply u v)).symm.trans ((he _).trans
    ((Hopf.IsRepHom.apply ((toRep q n).map g).2 u v).trans
      (congrArg (((toRep q n).obj Z).ρ u) (he v)).symm))

end Subquotient

/-- The Weyl modules in a Weyl filtration of the representation of a comodule are representations of
comodules. -/
theorem exists_toRep_weylModule_of_weylMultiplicity_ne_zero
    {X : FDComod ℂ (OqSL ℂ q (n + 1)).1}
    (hX : isTilting (CartanDatum.typeA n) q ((toRep q n).obj X)) {x : Fin n → ℤ}
    (hx : (CartanDatum.typeA n).weylMultiplicity
      (RestrictedUq.character ((toRep q n).obj X).ρ) x ≠ 0) :
    ∃ (W : FDComod ℂ (OqSL ℂ q (n + 1)).1) (e : WeylModule (CartanDatum.typeA n) ℂ q x ≃ₗ[ℂ] W),
      Hopf.IsRepHom (WeylModule.action (CartanDatum.typeA n) ℂ q x) ((toRep q n).obj W).ρ
        e.toLinearMap := by
  have hC : (CartanDatum.typeA n).IsFiniteType := CartanDatum.isFiniteType_typeA n
  let _ : Module (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q)
    ((toRep q n).obj X).V := Module.compHom _ ((toRep q n).obj X).ρ.toRingHom
  have : IsScalarTower ℂ (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q)
      ((toRep q n).obj X).V := ⟨fun c a v => by
    change ((toRep q n).obj X).ρ (c • a) v = c • ((toRep q n).obj X).ρ a v
    rw [map_smul, LinearMap.smul_apply]⟩
  obtain ⟨m, F, h0, h1, hle, hF⟩ := hX.2.1
  obtain ⟨m, y, hy, hch⟩ := exists_character_eq_sum_of_hasFiltration (CartanDatum.typeA n) q hC
    (fun y => (CartanDatum.typeA n).IsDominant y ∧ ∃ (W : FDComod ℂ (OqSL ℂ q (n + 1)).1)
      (e : WeylModule (CartanDatum.typeA n) ℂ q y ≃ₗ[ℂ] W),
      Hopf.IsRepHom (WeylModule.action (CartanDatum.typeA n) ℂ q y) ((toRep q n).obj W).ρ
        e.toLinearMap) (fun _ h => h.1) ((toRep q n).obj X) hX.1
    ⟨m, F, h0, h1, hle, fun j => by
      obtain ⟨y, ⟨e⟩⟩ := hF j
      obtain ⟨Y, eY, hY⟩ := exists_toRep_of_injective (X := X)
        (σ := Algebra.lsmul ℂ ℂ (F j.succ)) (i := (F j.succ).subtype.restrictScalars ℂ)
        (fun _ => rfl) Subtype.val_injective
      obtain ⟨Z, -, eZ, hZ, -⟩ := exists_toRep_of_surjective (X := Y)
        (σ := WeylModule.action (CartanDatum.typeA n) ℂ q y.1)
        (s := (e.toLinearMap ∘ₗ Submodule.mkQ _).restrictScalars ℂ ∘ₗ eY.symm.toLinearMap)
        (Hopf.IsRepHom.comp (fun a => LinearMap.ext fun v =>
          (e.toLinearMap ∘ₗ Submodule.mkQ _).map_smul a v) hY.symm)
        ((e.surjective.comp (Submodule.mkQ_surjective _)).comp eY.symm.surjective)
      exact ⟨⟨y.1, y.2, Z, eZ, hZ⟩, ⟨e⟩⟩⟩
  rw [hch, CartanDatum.weylMultiplicity_sum_weylCharacter_ne_zero_iff _ hC y
    fun j => (hy j).1] at hx
  obtain ⟨j, rfl⟩ := hx
  exact (hy j).2

/-- If the Weyl module of highest weight `y` occurs in the representation of a comodule and `x` is
`y` plus a weight of the vector representation, then the Weyl module of highest weight `x` occurs in
the tensor product of the vector comodule and this comodule. -/
theorem weylMultiplicity_vectorComodule_tensor_ne_zero {X : FDComod ℂ (OqSL ℂ q (n + 1)).1}
    (hn : 1 ≤ n) (hX : isTilting (CartanDatum.typeA n) q ((toRep q n).obj X)) {y x : Fin n → ℤ}
    (hy : (CartanDatum.typeA n).IsDominant y) (hx : (CartanDatum.typeA n).IsDominant x)
    (h : (CartanDatum.typeA n).weylMultiplicity
      (RestrictedUq.character ((toRep q n).obj X).ρ) y ≠ 0) (a : Fin (n + 1))
    (ha : CartanDatum.typeAWeight n (Pi.single a 1) = x - y) :
    (CartanDatum.typeA n).weylMultiplicity (RestrictedUq.character
      ((toRep q n).obj (OqSL.vectorComodule q (n + 1) ⊗ X)).ρ) x ≠ 0 := by
  have hC : (CartanDatum.typeA n).IsFiniteType := CartanDatum.isFiniteType_typeA n
  have hV := isIndecomposableTilting_vectorModule hn q
  obtain ⟨w, hw, hwa⟩ := exists_weylGroup_apply_single a
  let e : (toRep q n).obj (OqSL.vectorComodule q (n + 1) ⊗ X) ≅
      vectorModule n q ⊗ (toRep q n).obj X :=
    (Functor.Monoidal.μIso (toRep q n) _ _).symm ≪≫ whiskerRightIso (toRepVector q n) _
  rw [RestrictedUq.character_eq_of_isRepHom (Hopf.FDRep.linearEquivOfIso e)
    (Hopf.FDRep.isRepHom_linearEquivOfIso e)]
  refine weylMultiplicity_character_tensorObj_ne_zero _ _ hC hV.1 hX
    (a := CartanDatum.typeAWeight n (Pi.single 0 1)) ?_ h ?_
  · rw [(weylMultiplicity_character_of_isIndecomposableTilting _ _ hC hV).1]
    exact one_ne_zero
  · rw [hC.tensorMultiplicity_eq_one_of_apply_eq_sub
      (isDominant_of_isIndecomposableTilting_of_isFiniteType _ _ hC hV) hy hx hw (hwa.trans ha)]
    exact one_ne_zero

variable (q) in
/-- Every dominant weight is the highest weight of a Weyl module in a Weyl filtration of a tensor
power of the vector comodule. -/
theorem exists_weylMultiplicity_ne_zero {x : Fin n → ℤ}
    (hx : (CartanDatum.typeA n).IsDominant x) :
    ∃ X : FDComod ℂ (OqSL ℂ q (n + 1)).1, isTilting (CartanDatum.typeA n) q ((toRep q n).obj X) ∧
      (CartanDatum.typeA n).weylMultiplicity
        (RestrictedUq.character ((toRep q n).obj X).ρ) x ≠ 0 := by
  have hC : (CartanDatum.typeA n).IsFiniteType := CartanDatum.isFiniteType_typeA n
  have hten (X) (hX : isTilting (CartanDatum.typeA n) q ((toRep q n).obj X)) :
      isTilting (CartanDatum.typeA n) q ((toRep q n).obj (OqSL.vectorComodule q (n + 1) ⊗ X)) :=
    isTilting_of_iso _ q (Functor.Monoidal.μIso (toRep q n) _ _)
      (isTilting_tensorObj_of_isFiniteType _ q hC (isTilting_toRep_vectorComodule q n) hX)
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg fun i _ => hx i)
  induction d generalizing x with
  | zero =>
    obtain rfl : x = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 hd i (Finset.mem_univ i)
    have h1 := isIndecomposableTilting_zero_tensorUnit (CartanDatum.typeA n) q
    let e := Functor.Monoidal.εIso (toRep q n)
    refine ⟨𝟙_ _, isTilting_of_iso _ q e h1.1, ?_⟩
    rw [← RestrictedUq.character_eq_of_isRepHom (Hopf.FDRep.linearEquivOfIso e)
      (Hopf.FDRep.isRepHom_linearEquivOfIso e),
      (weylMultiplicity_character_of_isIndecomposableTilting _ _ hC h1).1]
    exact one_ne_zero
  | succ d ih =>
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hd.trans_ne (Nat.cast_ne_zero.2 d.succ_ne_zero))
    have hy : (CartanDatum.typeA n).IsDominant (x - Pi.single i 1) := fun l => by
      have := hx l
      simp only [Pi.sub_apply, Pi.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    have hdom : ∀ j : Fin n, (CartanDatum.typeA n).IsDominant (x - Pi.single i 1 + Pi.single j 1) :=
      fun j => add_nonneg hy (Pi.single_nonneg.2 zero_le_one : (0 : Fin n → ℤ) ≤ Pi.single j 1)
    suffices h : ∀ (m : ℕ) (j : Fin n), j.val = m →
        ∃ X : FDComod ℂ (OqSL ℂ q (n + 1)).1,
          isTilting (CartanDatum.typeA n) q ((toRep q n).obj X) ∧
          (CartanDatum.typeA n).weylMultiplicity (RestrictedUq.character ((toRep q n).obj X).ρ)
            (x - Pi.single i 1 + Pi.single j 1) ≠ 0 by
      simpa using h _ i rfl
    intro m
    induction m with
    | zero =>
      intro j hj
      obtain ⟨X, hX, hm⟩ := ih hy (by simp [Finset.sum_sub_distrib, hd])
      refine ⟨OqSL.vectorComodule q (n + 1) ⊗ X, hten X hX,
        weylMultiplicity_vectorComodule_tensor_ne_zero (by omega) hX hy (hdom j) hm 0 ?_⟩
      rw [add_sub_cancel_left]
      funext l
      rw [CartanDatum.typeAWeight_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero l), sub_zero]
      simp only [Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero, hj]
    | succ m ihm =>
      intro j hj
      obtain ⟨X, hX, hm⟩ := ihm ⟨m, by omega⟩ rfl
      refine ⟨OqSL.vectorComodule q (n + 1) ⊗ X, hten X hX,
        weylMultiplicity_vectorComodule_tensor_ne_zero (by omega) hX (hdom _) (hdom j) hm
          j.castSucc ?_⟩
      rw [add_sub_add_left_eq_sub]
      funext l
      simp only [CartanDatum.typeAWeight_apply, Pi.single_apply, Pi.sub_apply, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega

/-- **Every Weyl module is the representation of a comodule**, for every `n` and every `q`. -/
theorem exists_toRep_weylModule {x : Fin n → ℤ} (hx : (CartanDatum.typeA n).IsDominant x) :
    ∃ (W : FDComod ℂ (OqSL ℂ q (n + 1)).1) (e : WeylModule (CartanDatum.typeA n) ℂ q x ≃ₗ[ℂ] W),
      Hopf.IsRepHom (WeylModule.action (CartanDatum.typeA n) ℂ q x) ((toRep q n).obj W).ρ
        e.toLinearMap :=
  let ⟨_, hX, h⟩ := exists_weylMultiplicity_ne_zero q hx
  exists_toRep_weylModule_of_weylMultiplicity_ne_zero hX h

end VerlindeSL
