/-
2-cells of the Morita bicategory that are natural at the companions of isomorphisms of algebras.
-/
import Canon.Morita.StructureCells

/-!
# Naturality of the structure 2-cells at companions

A 2-cell `θ` out of a 1-cell with marked element `1` is determined by the element `θ 1`. When
`θ` and `θ₀` form a commutative square with naturality cells at a 1-cell marked by an
isomorphism of algebras `e`, that isomorphism carries `θ₀ 1` to `θ 1`. Thus the components of a
syllepsis, of a pentagonator and of a hexagonator are elements natural in the algebras.

* `Morita.Alg2.eq_of_square`: the general statement.
* `Morita.Alg2.syllepsis_app_natural`, `Morita.Alg2.pentagonator_app_natural`,
  `Morita.Alg2.hexR_natural`, `Morita.Alg2.hexS_natural`: the statement for an arbitrary
  syllepsis, pentagonator or pair of hexagonators of the Morita bicategory.
* `Morita.Alg2.exists_iso_not_syllepsis_app`: for `k × k`, with `-1 ≠ 1` in `k`, there is an invertible 2-cell between
  the two braidings that is the component of no syllepsis, as it is not natural at the exchange
  of the two factors.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Morita

namespace Alg2

open Bimodule
open Based (base)

variable {k : Type u} [CommRing k] {A B A' B' : Alg2.{u} k}

/-- A 1-cell marked by `e` has `b · base = base · e b`. -/
theorem rsmul_base_of_marking {f : A ⟶ B} [Based f] {e : A.carrier ≃ₐ[k] B.carrier}
    (φ : Marking f e) [Preserves φ.hom] (x : A.carrier) :
    f.str.rsmul (op (e x)) base = f.str.lsmul x base := by
  have h : φ.hom (f.str.rsmul (op (e x)) base) = φ.hom (f.str.lsmul x base) := by
    rw [map_rsmul, map_lsmul, Preserves.map_base (η := φ.hom)]
    show (1 : A.carrier) * e.symm (e x) = x * 1
    rw [AlgEquiv.symm_apply_apply, one_mul, mul_one]
  exact (hom_inv_apply φ _).symm.trans ((congrArg φ.inv h).trans (hom_inv_apply φ _))

/-- The multiples of the marked element of a marked 1-cell are distinct. -/
theorem eq_of_lsmul_base_eq {f : A ⟶ B} [Based f] {e : A.carrier ≃ₐ[k] B.carrier}
    (φ : Marking f e) [Preserves φ.hom] {x y : A.carrier}
    (h : f.str.lsmul x base = f.str.lsmul y base) : x = y := by
  have h' := congrArg φ.hom h
  rw [map_lsmul, map_lsmul, Preserves.map_base (η := φ.hom)] at h'
  exact (mul_one x).symm.trans (h'.trans (mul_one y))

/-- In a commutative square of 2-cells and naturality cells at a 1-cell marked by `e`, the
element of the lower 2-cell is the image under `e` of the element of the upper one. -/
theorem eq_of_square {f : A ⟶ A'} {g : B ⟶ B'} {u v : A' ⟶ B'} {u₀ v₀ : A ⟶ B} [Based f]
    [Based g] [Based u] [Based v] [Based u₀] [Based v₀] {e : A.carrier ≃ₐ[k] A'.carrier}
    (φ : Marking f e) [Preserves φ.hom] {d : A.carrier ≃ₐ[k] B'.carrier}
    (ψ : Marking (v₀ ≫ g) d) [Preserves ψ.hom] {N : f ≫ u ≅ u₀ ≫ g} {N' : f ≫ v ≅ v₀ ≫ g}
    [Preserves N.hom] [Preserves N'.hom] {θ : u ⟶ v} {θ₀ : u₀ ⟶ v₀}
    (h : f ◁ θ ≫ N'.hom = N.hom ≫ θ₀ ▷ g) {w : A'.carrier} {w₀ : A.carrier}
    (hw : θ base = v.str.lsmul w base) (hw₀ : θ₀ base = v₀.str.lsmul w₀ base) :
    w = e w₀ := by
  have h1 : (f ◁ θ ≫ N'.hom) base = (v₀ ≫ g).str.lsmul (e.symm w) base := by
    show N'.hom (tmul f.str v.str base (θ base)) = _
    have h2 : tmul f.str v.str base (θ base) = (f ≫ v).str.lsmul (e.symm w) base := by
      rw [hw, ← tmul_rsmul w base base]
      have h3 := rsmul_base_of_marking φ (e.symm w)
      rw [AlgEquiv.apply_symm_apply] at h3
      exact congrArg (fun m => tmul f.str v.str m base) h3
    rw [h2, map_lsmul, Preserves.map_base (η := N'.hom)]
  have h4 : (N.hom ≫ θ₀ ▷ g) base = (v₀ ≫ g).str.lsmul w₀ base := by
    show (θ₀ ▷ g) (N.hom base) = _
    rw [Preserves.map_base (η := N.hom)]
    show tmul v₀.str g.str (θ₀ base) base = _
    rw [hw₀]
    rfl
  have h5 := eq_of_lsmul_base_eq ψ (h1.symm.trans ((congrArg (fun η => η base) h).trans h4))
  rw [← h5, AlgEquiv.apply_symm_apply]

/-- The components of every syllepsis of the Morita bicategory are natural in the algebras: the
isomorphism `e ⊗ e'` carries the element of the component at `(A, B)` to that at `(A', B')`. -/
theorem syllepsis_app_natural (σ : Syllepsis (braiding k)) (e : A.carrier ≃ₐ[k] A'.carrier)
    (e' : B.carrier ≃ₐ[k] B'.carrier) :
    Algebra.TensorProduct.congr e e' ((σ.app A B).hom (1 : A.carrier ⊗[k] B.carrier)) =
      (σ.app A' B').hom (1 : A'.carrier ⊗[k] B'.carrier) :=
  (eq_of_square
    (Marking.tensor (Marking.refl e) (Marking.refl e'))
    (Marking.comp (Marking.refl (braidEquiv B A).symm)
      (Marking.tensor (Marking.refl e') (Marking.refl e)))
    (σ.naturality (companion e) (companion e'))
    (w := (σ.app A' B').hom (1 : A'.carrier ⊗[k] B'.carrier))
    (w₀ := (σ.app A B).hom (1 : A.carrier ⊗[k] B.carrier))
    (mul_one (M := A'.carrier ⊗[k] B'.carrier) _).symm
    (mul_one (M := A.carrier ⊗[k] B.carrier) _).symm).symm

/-- The components of every pentagonator of the associator of the Morita bicategory are natural
in the algebras. -/
theorem pentagonator_app_natural (π : Pentagonator (tensorAssociator k))
    {C D C' D' : Alg2.{u} k} (eA : A.carrier ≃ₐ[k] A'.carrier)
    (eB : B.carrier ≃ₐ[k] B'.carrier) (eC : C.carrier ≃ₐ[k] C'.carrier)
    (eD : D.carrier ≃ₐ[k] D'.carrier)
    {w' : ((A'.carrier ⊗[k] B'.carrier) ⊗[k] C'.carrier) ⊗[k] D'.carrier}
    {w : ((A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier) ⊗[k] D.carrier}
    (hw' : (π.app A' B' C' D').hom base =
      ((tensorAssociator k).assocApp ((tensorAssociator k).tensorObj A' B') C' D' ≫
        (tensorAssociator k).assocApp A' B' ((tensorAssociator k).tensorObj C' D')).str.lsmul
          w' base)
    (hw : (π.app A B C D).hom base =
      ((tensorAssociator k).assocApp ((tensorAssociator k).tensorObj A B) C D ≫
        (tensorAssociator k).assocApp A B ((tensorAssociator k).tensorObj C D)).str.lsmul
          w base) :
    w' = tensorEquiv (tensorEquiv (tensorEquiv eA eB) eC) eD w :=
  eq_of_square
    (Marking.tensor (Marking.tensor (Marking.tensor (Marking.refl eA) (Marking.refl eB))
      (Marking.refl eC)) (Marking.refl eD))
    (Marking.comp
      (Marking.comp
        (Marking.refl (assocEquiv ((tensorAssociator k).tensorObj A B) C D))
        (Marking.refl (assocEquiv A B ((tensorAssociator k).tensorObj C D))))
      (Marking.tensor (Marking.refl eA)
        (Marking.tensor (Marking.refl eB) (Marking.tensor (Marking.refl eC) (Marking.refl eD)))))
    (π.naturality (companion eA) (companion eB) (companion eC) (companion eD)) hw' hw

/-- The components of the first hexagonator of every choice of hexagonators of the Morita
bicategory are natural in the algebras. -/
theorem hexR_natural (H : Hexagonators (braiding k)) {C C' : Alg2.{u} k}
    (eA : A.carrier ≃ₐ[k] A'.carrier) (eB : B.carrier ≃ₐ[k] B'.carrier)
    (eC : C.carrier ≃ₐ[k] C'.carrier) {w' : (A'.carrier ⊗[k] B'.carrier) ⊗[k] C'.carrier}
    {w : (A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier}
    (hw' : (H.hexR A' B' C').hom base =
      ((tensorAssociator k).tensorHom ((braiding k).bApp A' B') (𝟙 C') ≫
        (tensorAssociator k).assocApp B' A' C' ≫
          (tensorAssociator k).tensorHom (𝟙 B') ((braiding k).bApp A' C')).str.lsmul w' base)
    (hw : (H.hexR A B C).hom base =
      ((tensorAssociator k).tensorHom ((braiding k).bApp A B) (𝟙 C) ≫
        (tensorAssociator k).assocApp B A C ≫
          (tensorAssociator k).tensorHom (𝟙 B) ((braiding k).bApp A C)).str.lsmul w base) :
    w' = tensorEquiv (tensorEquiv eA eB) eC w :=
  eq_of_square
    (Marking.tensor (Marking.tensor (Marking.refl eA) (Marking.refl eB)) (Marking.refl eC))
    (Marking.comp
      (Marking.comp (Marking.tensor (Marking.refl (braidEquiv A B)) (Marking.id C))
        (Marking.comp (Marking.refl (assocEquiv B A C))
          (Marking.tensor (Marking.id B) (Marking.refl (braidEquiv A C)))))
      (Marking.tensor (Marking.refl eB) (Marking.tensor (Marking.refl eC) (Marking.refl eA))))
    (H.hexR_naturality (companion eA) (companion eB) (companion eC)) hw' hw

/-- The components of the second hexagonator of every choice of hexagonators of the Morita
bicategory are natural in the algebras. -/
theorem hexS_natural (H : Hexagonators (braiding k)) {C C' : Alg2.{u} k}
    (eA : A.carrier ≃ₐ[k] A'.carrier) (eB : B.carrier ≃ₐ[k] B'.carrier)
    (eC : C.carrier ≃ₐ[k] C'.carrier) {w' : A'.carrier ⊗[k] (B'.carrier ⊗[k] C'.carrier)}
    {w : A.carrier ⊗[k] (B.carrier ⊗[k] C.carrier)}
    (hw' : (H.hexS A' B' C').hom base =
      ((tensorAssociator k).tensorHom (𝟙 A') ((braiding k).bApp B' C') ≫
        (tensorAssociator k).assocInvApp A' C' B' ≫
          (tensorAssociator k).tensorHom ((braiding k).bApp A' C') (𝟙 B')).str.lsmul w' base)
    (hw : (H.hexS A B C).hom base =
      ((tensorAssociator k).tensorHom (𝟙 A) ((braiding k).bApp B C) ≫
        (tensorAssociator k).assocInvApp A C B ≫
          (tensorAssociator k).tensorHom ((braiding k).bApp A C) (𝟙 B)).str.lsmul w base) :
    w' = tensorEquiv eA (tensorEquiv eB eC) w :=
  eq_of_square
    (Marking.tensor (Marking.refl eA) (Marking.tensor (Marking.refl eB) (Marking.refl eC)))
    (Marking.comp
      (Marking.comp (Marking.tensor (Marking.id A) (Marking.refl (braidEquiv B C)))
        (Marking.comp (Marking.refl (assocEquiv A C B).symm)
          (Marking.tensor (Marking.refl (braidEquiv A C)) (Marking.id B))))
      (Marking.tensor (Marking.tensor (Marking.refl eC) (Marking.refl eA)) (Marking.refl eB)))
    (H.hexS_naturality (companion eA) (companion eB) (companion eC)) hw' hw

/-- For `A = k × k` over a ring with `-1 ≠ 1`, multiplication by `(1, -1) ⊗ (1, 1)` is an invertible 2-cell between the
two braidings of `A` with itself which is the component of no syllepsis: it is not natural at the
exchange of the two factors of `A`. -/
theorem exists_iso_not_syllepsis_app (hk : (-1 : k) ≠ 1) :
    ∃ e : (braiding k).bApp (of k (k × k)) (of k (k × k)) ≅
        (braiding k).bInvApp (of k (k × k)) (of k (k × k)),
      ∀ σ : Syllepsis (braiding k), σ.app (of k (k × k)) (of k (k × k)) ≠ e := by
  let X : Alg2.{u} k := of k (k × k)
  let z : (k × k) ⊗[k] (k × k) := ((1 : k), (-1 : k)) ⊗ₜ ((1 : k), (1 : k))
  have hz : z * z = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
    norm_num [Prod.mk_one_one]
  let l : ((k × k) ⊗[k] (k × k)) ≃ₗ[k] ((k × k) ⊗[k] (k × k)) :=
    { LinearMap.mulLeft k z with
      invFun := fun x => z * x
      left_inv := fun x => show z * (z * x) = x by rw [← mul_assoc, hz, one_mul]
      right_inv := fun x => show z * (z * x) = x by rw [← mul_assoc, hz, one_mul] }
  have hl : IsHom ((braiding k).bApp X X).str ((braiding k).bApp X X).str l.toLinearMap :=
    ⟨fun (a x : (k × k) ⊗[k] (k × k)) => mul_left_comm z a x,
      fun (b : ((k × k) ⊗[k] (k × k))ᵐᵒᵖ) (x : (k × k) ⊗[k] (k × k)) =>
        (mul_assoc z x _).symm⟩
  let c : (braiding k).bApp X X ≅ (braiding k).bInvApp X X :=
    Marking.cell (Marking.refl (braidEquiv X X)) (Marking.refl (braidEquiv X X).symm)
      (syllepsis_equiv X X)
  have hc : Preserves c.hom := ⟨(Preserves.markingCell _ _ _).map_base⟩
  refine ⟨BimoduleCat.isoMk (M := (braiding k).bApp X X) (N := (braiding k).bApp X X) l hl ≪≫ c,
    fun σ h => ?_⟩
  have hv : (σ.app X X).hom (1 : (k × k) ⊗[k] (k × k)) = z := by
    rw [h]
    have h1 : c.hom (1 : (k × k) ⊗[k] (k × k)) =
        (1 : (k × k) ⊗[k] (k × k)) :=
      hc.map_base
    show c.hom (z * 1 : (k × k) ⊗[k] (k × k)) = z
    exact (map_lsmul c.hom z (1 : (k × k) ⊗[k] (k × k))).trans
      ((congrArg _ h1).trans (mul_one z))
  have h2 := syllepsis_app_natural σ (A := X) (A' := X) (B := X) (B' := X)
    (AlgEquiv.ofRingEquiv (f := (RingEquiv.prodComm : k × k ≃+* k × k)) fun _ => rfl) AlgEquiv.refl
  rw [hv] at h2
  have h3 := congrArg (TensorProduct.lift
    ((LinearMap.mul k k).compl₁₂ (LinearMap.fst k k k) (LinearMap.fst k k k))) h2
  simp [z] at h3
  exact hk h3

end Alg2

end Morita
