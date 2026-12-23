/-
Finite-dimensional representations of a finite group form a finite abelian category.
-/
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.MonoidRep
import Canon.Lemmas.TensorCat.RegularRep
import Canon.TensorCat.Basic

/-!
# The representations of a finite group as a finite abelian category

Over any field, of whatever characteristic, the finite-dimensional representations of a
finite group form a finite abelian category.

* `TensorCat.exists_list_of_hasFiniteLength`: an object of finite length maps non-trivially to
  only finitely many simple objects, up to isomorphism.
* `TensorCat.RegularRep.orbitHom`: the morphism from the regular representation that a vector
  determines.
* `TensorCat.RegularRep.enoughProjectives`, `TensorCat.RegularRep.finite_simples`,
  `TensorCat.RegularRep.isFiniteAbelian`.
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace TensorCat

/-- In an abelian category an object of finite length has, up to isomorphism, only finitely
many simple objects to which it maps non-trivially. -/
theorem exists_list_of_hasFiniteLength {C : Type u} [Category.{v} C] [Abelian C] {Y : C}
    (h : HasFiniteLength Y) :
    ∃ l : List C, (∀ S ∈ l, Simple S) ∧
      ∀ (W : C) [Simple W] (φ : Y ⟶ W), φ ≠ 0 → ∃ S ∈ l, Nonempty (W ≅ S) := by
  induction h with
  | zero X hX => exact ⟨[], by simp, fun W _ φ hφ => absurd (hX.eq_of_src φ 0) hφ⟩
  | @step X Y Z i p w hi hp hX hZ ih =>
    obtain ⟨l, hl, hcov⟩ := ih
    refine ⟨Z :: l, List.forall_mem_cons.2 ⟨hZ, hl⟩, fun W _ φ hφ => ?_⟩
    by_cases hiφ : i ≫ φ = 0
    · obtain ⟨hp⟩ := hp
      obtain ⟨ψ, hψ⟩ := CokernelCofork.IsColimit.desc' hp φ hiφ
      have hψ0 : ψ ≠ 0 := fun h0 => hφ (by rw [← hψ, h0, comp_zero])
      have : Simple (CokernelCofork.ofπ p w).pt := hZ
      have := isIso_of_hom_simple hψ0
      exact ⟨Z, List.mem_cons_self, ⟨(asIso ψ).symm⟩⟩
    · obtain ⟨S, hS, e⟩ := hcov W (i ≫ φ) hiφ
      exact ⟨S, List.mem_cons_of_mem _ hS, e⟩

section Regular

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

/-- The morphism from the regular representation to `V` that sends the group element `g` to
`g • x`, for a vector `x` of `V`. -/
noncomputable def RegularRep.orbitHom (V : FDRep k G) (x : V) :
    FDRep.of (Representation.leftRegular k G) ⟶ V where
  hom := ObjectProperty.homMk (X := FGModuleCat.of k (MonoidAlgebra k G))
    (ModuleCat.ofHom (Finsupp.lift V k G (fun g => V.ρ g x) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap))
  comm g := by
    ext h : 2
    refine LinearMap.ext_ring ?_
    show (Finsupp.lift V k G (fun g => V.ρ g x) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
        (Representation.leftRegular k G g (MonoidAlgebra.single h 1)) =
      V.ρ g ((Finsupp.lift V k G (fun g => V.ρ g x) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) (MonoidAlgebra.single h 1))
    simp

/-- The morphism `orbitHom V x` sends the group element `g` to `g • x`. -/
theorem RegularRep.orbitHom_single (V : FDRep k G) (x : V) (g : G) :
    (RegularRep.orbitHom V x).hom.hom.hom (MonoidAlgebra.single g (1 : k)) = V.ρ g x := by
  show (Finsupp.lift V k G (fun g => V.ρ g x) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) (MonoidAlgebra.single g 1) = _
  simp

/-- Two morphisms out of the regular representation that agree at the neutral element of the
group are equal. -/
theorem RegularRep.hom_ext {V : FDRep k G}
    {φ ψ : FDRep.of (Representation.leftRegular k G) ⟶ V}
    (h : φ.hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k)) =
      ψ.hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k))) : φ = ψ := by
  ext g : 3
  refine LinearMap.ext_ring ?_
  have h1 := fdRep_hom_comm_apply φ g (MonoidAlgebra.single (1 : G) (1 : k))
  have h2 := fdRep_hom_comm_apply ψ g (MonoidAlgebra.single (1 : G) (1 : k))
  rw [h] at h1
  have h3 := h1.trans h2.symm
  simpa using h3

variable (k G)

/-- The regular representation of a finite group is projective. -/
theorem RegularRep.projective : Projective (FDRep.of (Representation.leftRegular k G)) where
  factors {E X} f e _ := by
    obtain ⟨x, hx⟩ := fdRep_hom_surjective_of_epi e
      (f.hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k)))
    refine ⟨RegularRep.orbitHom E x, RegularRep.hom_ext ?_⟩
    show e.hom.hom.hom ((RegularRep.orbitHom E x).hom.hom.hom _) = _
    rw [RegularRep.orbitHom_single, map_one]
    exact hx

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The finite-dimensional representations of a finite group have enough projectives: a basis
of `V` gives an epimorphism onto `V` from a sum of copies of the regular representation. -/
theorem RegularRep.enoughProjectives : EnoughProjectives (FDRep k G) where
  presentation V := by
    let b := Module.finBasis k V
    let R : Fin (Module.finrank k V) → FDRep k G :=
      fun _ => FDRep.of (Representation.leftRegular k G)
    refine ⟨{ p := biproduct R, projective := ?_,
              f := biproduct.desc (f := R) fun i => RegularRep.orbitHom V (b i), epi := ?_ }⟩
    · refine ⟨fun {E Y} f e _ => ?_⟩
      have := RegularRep.projective k G
      refine ⟨biproduct.desc fun i => Projective.factorThru (biproduct.ι R i ≫ f) e, ?_⟩
      apply biproduct.hom_ext'
      intro i
      simp
    · refine ⟨fun {Z} g h w => ?_⟩
      apply Action.Hom.ext
      apply FGModuleCat.hom_ext
      refine b.ext fun i => ?_
      have hi : RegularRep.orbitHom V (b i) ≫ g = RegularRep.orbitHom V (b i) ≫ h := by
        have := congrArg (fun t => biproduct.ι R i ≫ t) w
        simpa using this
      have h2 := congrArg (fun t : FDRep.of (Representation.leftRegular k G) ⟶ Z =>
        t.hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k))) hi
      have h3 : (RegularRep.orbitHom V (b i)).hom.hom.hom (MonoidAlgebra.single (1 : G) (1 : k)) =
          b i := by rw [RegularRep.orbitHom_single, map_one]; rfl
      exact (congrArg g.hom.hom.hom h3).symm.trans (h2.trans (congrArg h.hom.hom.hom h3))

/-- A finite group has only finitely many simple finite-dimensional representations up to
isomorphism, over any field: each receives a non-zero morphism from the regular
representation, which has finite length. -/
theorem RegularRep.finite_simples :
    ∃ (n : ℕ) (S : Fin n → FDRep k G),
      (∀ i, Simple (S i)) ∧ ∀ X : FDRep k G, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨l, hl, hcov⟩ := exists_list_of_hasFiniteLength
    (fdRep_induction_simple_extension k G HasFiniteLength.zero HasFiniteLength.step
      (FDRep.of (Representation.leftRegular k G)))
  refine ⟨l.length, l.get, fun i => hl _ (List.get_mem l i), fun X hX => ?_⟩
  obtain ⟨φ, hφ⟩ := RegularRep.exists_hom_ne_zero X (Simple.not_isZero X)
  obtain ⟨S, hS, e⟩ := hcov X φ hφ
  obtain ⟨i, rfl⟩ := List.get_of_mem hS
  exact ⟨i, e⟩

/-- Over any field, the finite-dimensional representations of a finite group form a finite
abelian category. -/
theorem RegularRep.isFiniteAbelian : IsFiniteAbelian k (FDRep k G) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom _ _ := inferInstance
  hasFiniteLength := fdRep_induction_simple_extension k G HasFiniteLength.zero HasFiniteLength.step
  enoughProjectives := RegularRep.enoughProjectives k G
  finite_simples := RegularRep.finite_simples k G

end Regular

end TensorCat
