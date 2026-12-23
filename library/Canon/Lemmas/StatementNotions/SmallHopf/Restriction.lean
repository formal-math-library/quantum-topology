/-
The restriction of the objects of `Rep_q(G)` to the small quantum group.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepBraiding
import Canon.Lemmas.StatementNotions.SmallHopf.Basic
import Canon.RingTheory.Bialgebra.RepresentationCategory

/-!
# Restriction to the small quantum group

The small quantum group `u_q` acts on all locally finite-dimensional objects of `Rep_q(G)`, not only
on those of finite rank. This is a monoidal functor `Rep_q(G) ⥤ Rep(u_q)` that keeps the underlying
vector spaces.

* `StatementNotions.SmallHopf.restriction G q`: the functor.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- An element that acts by zero on the objects of finite rank acts by zero on all objects. -/
theorem rho_eq_zero (X : LocallyFiniteLusztigRep G ℂ q) {a : G.smallSubalgebra q}
    (ha : a ∈ kernel G q) : X.obj.ρ a = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨A, f, -, h⟩ := FurtherNotions.ModuliAlgebra.exists_free_hom X {v}
  obtain ⟨w, rfl⟩ := h v (Finset.mem_singleton_self v)
  refine (LinearMap.congr_fun (f.2.1 a) w).symm.trans ?_
  rw [ha A, LinearMap.comp_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- The action of the small quantum group on an object. -/
def localRep (X : LocallyFiniteLusztigRep G ℂ q) : SmallHopf G q →ₐ[ℂ] Module.End ℂ X.obj.V :=
  Ideal.Quotient.liftₐ _ (X.obj.ρ.comp (G.smallSubalgebra q).val) fun _ ha => rho_eq_zero X ha

/-- The small quantum group acts on its invariants by the counit. -/
theorem localRep_apply_of_mem_smallInvariants {X : LocallyFiniteLusztigRep G ℂ q} {v : X.obj.V}
    (hv : v ∈ X.obj.smallInvariants) (h : SmallHopf G q) :
    localRep X h v = Coalgebra.counit (R := ℂ) h • v := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
  have h := hv a a.2
  rw [counit_coe] at h
  exact h

/-- The action on a tensor product of two objects. -/
theorem localRep_tensorObj (X Y : LocallyFiniteLusztigRep G ℂ q) :
    localRep (X ⊗ Y) = Hopf.tensorRep (localRep X) (localRep Y) := by
  refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a => ?_)
  change RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ a =
    Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (localRep X) (localRep Y)
        (TensorProduct.map (Ideal.Quotient.mkₐ ℂ (kernel G q)).toLinearMap
          (Ideal.Quotient.mkₐ ℂ (kernel G q)).toLinearMap (Coalgebra.comul a)))
  rw [ChainFactorization.restrictedTensorRep_eq, tensorRep_coe]
  change Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (Algebra.TensorProduct.map
    (X.obj.ρ.comp (G.smallSubalgebra q).val) (Y.obj.ρ.comp (G.smallSubalgebra q).val)
      (Coalgebra.comul a)) = _
  congr 1
  generalize Coalgebra.comul (R := ℂ) a = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

variable (G q) in
/-- **Restriction to the small quantum group**: it acts on every object of `Rep_q(G)`. -/
def restriction : LocallyFiniteLusztigRep G ℂ q ⥤ BialgebraRep ℂ (SmallHopf G q) where
  obj X := ⟨X.obj.V, localRep X⟩
  map f := ⟨f.hom.1, fun h => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
    exact f.hom.2.1 a⟩

/-- Restriction to the small quantum group is monoidal, by the identities. -/
instance : (restriction G q).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := BialgebraRep.isoMk (X := 𝟙_ (BialgebraRep ℂ (SmallHopf G q)))
        (Y := (restriction G q).obj (𝟙_ _)) (LinearEquiv.refl ℂ ℂ) fun h => LinearMap.ext fun c =>
          (localRep_apply_of_mem_smallInvariants (X := 𝟙_ _) (v := c)
            (fun _ ha => ChainFactorization.SmallImage.trivial_rho_eq ha c) h).symm
      μIso := fun X Y => BialgebraRep.isoMk
        (X := (restriction G q).obj X ⊗ (restriction G q).obj Y)
        (Y := (restriction G q).obj (X ⊗ Y)) (LinearEquiv.refl ℂ _) fun h =>
          (DFunLike.congr_fun (localRep_tensorObj X Y) h).symm
      μIso_hom_natural_left := fun _ _ =>
        BialgebraRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ =>
        BialgebraRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ =>
        BialgebraRep.Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => BialgebraRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => BialgebraRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl) }

end StatementNotions.SmallHopf

end
