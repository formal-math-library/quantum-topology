/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AffineSections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.FrameProduct
import Canon.Lemmas.LanglandsSatake.Kunneth.ProductChart
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.OperatorSemiring
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ScalarSections
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleTensor

/-!
# External products of intermediate extensions are simple

Over a product of affine opens with coordinates the sections of an external product are the tensor
product of those of the factors, and the operators of both factors act on them. So they are simple
if those of the factors are and one factor has only scalar endomorphisms, as the intermediate
extension of the structure sheaf of an irreducible subvariety has. These opens cover the product.

## Main results

* `SatakeTheory.exists_smul_pairing_left`, `SatakeTheory.exists_smul_pairing_right`
* `SatakeTheory.hasSimpleSections_externalProduct`
* `SatakeTheory.isSimpleDModule_externalProduct`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace
  ClassicalLanglands LanglandsSatake TensorProduct

namespace SatakeTheory

section Frame

variable {R D D' M L T : Type*} [CommRing R] [rD : Ring D] [rD' : Ring D'] {sD : Semiring D}
  {sD' : Semiring D'} (hD : rD.toSemiring = sD) (hD' : rD'.toSemiring = sD') [AddCommGroup M]
  [@Module D M sD _] [AddCommGroup L] [@Module D' L sD' _] {n : ℕ}

include hD hD'

/-- If the functions and the derivations of a frame lift along a family of maps of modules over two
rings, so do all operators. -/
theorem exists_smul_eq_of_frame (Φ : DifferentialFrame R D n) (β : T → M →+ L)
    (hc : ∀ f, ∃ Q : D', ∀ t m, Q • β t m = β t (Φ.coeff f • m))
    (ho : ∀ i, ∃ Q : D', ∀ t m, Q • β t m = β t (Φ.op i • m)) (P : D) :
    ∃ Q : D', ∀ t m, Q • β t m = β t (P • m) := by
  subst hD hD'
  let A : AddSubgroup D :=
    { carrier := {P | ∃ Q : D', ∀ t m, Q • β t m = β t (P • m)}
      add_mem' := by
        rintro P P' ⟨Q, hQ⟩ ⟨Q', hQ'⟩
        exact ⟨Q + Q', fun t m => by rw [add_smul, hQ, hQ', add_smul, map_add]⟩
      zero_mem' := ⟨0, fun t m => by rw [zero_smul, zero_smul, map_zero]⟩
      neg_mem' := by
        rintro P ⟨Q, hQ⟩
        exact ⟨-Q, fun t m => by rw [neg_smul, hQ, neg_smul, map_neg]⟩ }
  have h : P • (1 : D) ∈ A :=
    Φ.smul_mem_of_forall (N := A)
      (fun f P ⟨Q, hQ⟩ => by
        obtain ⟨Q', hQ'⟩ := hc f
        exact ⟨Q' * Q, fun t m => by rw [mul_smul, hQ, hQ', smul_eq_mul, mul_smul]⟩)
      (fun i P ⟨Q, hQ⟩ => by
        obtain ⟨Q', hQ'⟩ := ho i
        exact ⟨Q' * Q, fun t m => by rw [mul_smul, hQ, hQ', smul_eq_mul, mul_smul]⟩)
      P ⟨1, fun t m => by rw [one_smul, one_smul]⟩
  rwa [smul_eq_mul, mul_one] at h

end Frame

section Simple

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens)

/-- The sections over an open are a simple module over the operators. -/
def HasSimpleSections : Prop :=
  IsSimpleModule (differentialOperatorsOn X U) (sectionsModule X M U)

variable {M U}

/-- The non-zero sections of a simple module over an affine open are simple. -/
theorem hasSimpleSections_of_isSimpleDModule [CharZero k] [Smooth X.hom] (hM : IsSimpleDModule M)
    (hU : IsAffineOpen U) (h : Nontrivial (sectionsModule X M U)) : HasSimpleSections M U :=
  hM.isSimpleModule_sectionsModule hU fun _ hA => isCompact_inf_of_smooth hA U

end Simple

attribute [local instance] sectionsAlgebra operatorsRing

section Pairing

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
  {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p.left q.left X.hom Y.hom)
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModulePairing p q M N E)
  {U : X.left.Opens} {V : Y.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) {r s : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin r)) (e : CoordinateSystem k Γ(Y.left, V) (Fin s))

include H hU hV c e

/-- **An operator of the first factor acts on products of sections.** -/
theorem exists_smul_pairing_left (P : differentialOperatorsOn X U) :
    ∃ Q : differentialOperatorsOn Z (prodOpen p q U V), ∀ (n : sectionsModule Y N V)
      (m : sectionsModule X M U), (Q • φ.app U V m n : sectionsModule Z E (prodOpen p q U V)) =
        φ.app U V (P • m) n :=
  exists_smul_eq_of_frame (toSemiring_operatorsRing X U) (toSemiring_operatorsRing Z _)
    (differentialFrameOn X hU c) (fun n => (φ.app U V).flip n)
    (fun f => ⟨mulOn Z _ (restrictSections Z inf_le_left ((p.left.app U).hom f)),
      fun n m => (φ.app_smul_left U V f m n).symm.trans <|
        congrArg (fun P : differentialOperatorsOn X U => φ.app U V (P • m) n)
          (coe_differentialFrameOn_coeff X hU c f).symm⟩)
    (fun i => ⟨(differentialFrameOn Z (isAffineOpen_prodOpen H hU hV)
      (prodCoordinates H hU hV c e)).op (Fin.castAdd s i), fun n m =>
        (operatorSMul_op_pairing φ hU hV (isAffineOpen_prodOpen H hU hV) c e _
          (prodCoordinates_coord H hU hV c e)
          le_rfl le_rfl (Fin.castAdd s i) m n).trans (Fin.addCases_left _)⟩) P

/-- **An operator of the second factor acts on products of sections.** -/
theorem exists_smul_pairing_right (P : differentialOperatorsOn Y V) :
    ∃ Q : differentialOperatorsOn Z (prodOpen p q U V), ∀ (m : sectionsModule X M U)
      (n : sectionsModule Y N V), (Q • φ.app U V m n : sectionsModule Z E (prodOpen p q U V)) =
        φ.app U V m (P • n) :=
  exists_smul_eq_of_frame (toSemiring_operatorsRing Y V) (toSemiring_operatorsRing Z _)
    (differentialFrameOn Y hV e) (fun m => φ.app U V m)
    (fun f => ⟨mulOn Z _ (restrictSections Z inf_le_right ((q.left.app V).hom f)),
      fun m n => (φ.app_smul_right U V f m n).symm.trans <|
        congrArg (fun P : differentialOperatorsOn Y V => φ.app U V m (P • n))
          (coe_differentialFrameOn_coeff Y hV e f).symm⟩)
    (fun i => ⟨(differentialFrameOn Z (isAffineOpen_prodOpen H hU hV)
      (prodCoordinates H hU hV c e)).op (Fin.natAdd r i), fun m n =>
        (operatorSMul_op_pairing φ hU hV (isAffineOpen_prodOpen H hU hV) c e _
          (prodCoordinates_coord H hU hV c e)
          le_rfl le_rfl (Fin.natAdd r i) m n).trans (Fin.addCases_right _)⟩) P

end Pairing

attribute [local instance] smooth_prod sectionsScalars

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- **The external product of simple sections is simple** if all endomorphisms of the first are
scalars. -/
theorem hasSimpleSections_externalProduct (hM : isQuasicoherentDModule X M)
    (hN : isQuasicoherentDModule Y N) {U : X.left.Opens} {V : Y.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) {r s : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin r))
    (e : CoordinateSystem k Γ(Y.left, V) (Fin s)) (hMU : HasSimpleSections M U)
    (hNV : HasSimpleSections N V)
    (hend : ∀ f : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X M U,
      ∃ r : k, ∀ m, f m = constantOperator X (op U) r • m) :
    HasSimpleSections (((externalProduct X Y).obj M).obj N) (prodOpen prod.fst prod.snd U V) := by
  obtain ⟨φ, hφ⟩ := exists_addEquiv_externalPairing X Y hM hN hU hV
  have H := isPullback_prod_left X Y
  have : SMulCommClass k (differentialOperatorsOn X U) (sectionsModule X M U) :=
    ⟨fun r P m => (mul_smul _ _ m).symm.trans <|
      (congrArg (fun Q : differentialOperatorsOn X U => Q • m)
        (constantOperator_comm (op U) r P)).trans (mul_smul _ _ m)⟩
  refine @isSimpleModule_of_tensor k (differentialOperatorsOn X U) (differentialOperatorsOn Y V)
    (sectionsModule X M U) (sectionsModule Y N V) _ _ _ _ _ _ _ _ hMU hend _ _ hNV _ _ _ _ _ φ
      (fun P => ?_) fun P => ?_
  · obtain ⟨Q, hQ⟩ := exists_smul_pairing_left H (externalPairing X Y M N) hU hV c e P
    exact ⟨Q, fun n m => (congrArg (Q • ·) (hφ m n)).trans ((hQ n m).trans (hφ (P • m) n).symm)⟩
  · obtain ⟨Q, hQ⟩ := exists_smul_pairing_right H (externalPairing X Y M N) hU hV c e P
    exact ⟨Q, fun m n => (congrArg (Q • ·) (hφ m n)).trans ((hQ m n).trans (hφ m (P • n)).symm)⟩

omit [Smooth Y.hom] in
/-- An intermediate extension has sections near each point of its irreducible subvariety. -/
theorem exists_nontrivial_le [IsAlgClosed k] {S : Set X.left} (hS : IsLocallyClosed S)
    (hirr : IsIrreducible S) (hM : IsIntermediateExtensionOfStructure X S M) {U : X.left.Opens}
    {x : X.left} (hx : x ∈ S) (hxU : x ∈ U) : ∃ V ≤ U, IsAffineOpen V ∧
      (∃ n, Nonempty (CoordinateSystem k Γ(X.left, V) (Fin n))) ∧
        Nontrivial (sectionsModule X M V) := by
  by_contra! h
  exact hM.subset_of_isZeroOn hS hirr U.isOpen.isClosed_compl
    (isZeroOn_of_subsingleton fun V n c hV => h V.1 (hV.trans (compl_compl (U : Set X.left)).le)
      V.2 ⟨n, ⟨c⟩⟩) hx hxU

section Simple

variable [IsAlgClosed k] {S : Set X.left} {T : Set Y.left} (hS : IsLocallyClosed S)
  (hirrS : IsIrreducible S) (hT : IsLocallyClosed T) (hirrT : IsIrreducible T)
  (hM : IsIntermediateExtensionOfStructure X S M) (hN : IsIntermediateExtensionOfStructure Y T N)

include hS hirrS hT hirrT hM hN

/-- **The external product of intermediate extensions is simple.** -/
theorem isSimpleDModule_externalProduct :
    IsSimpleDModule (((externalProduct X Y).obj M).obj N) := by
  have hMq := isQuasicoherent_of_isHolonomic (isHolonomic_of_isIntermediateExtension hM)
  have hNq := isQuasicoherent_of_isHolonomic (isHolonomic_of_isIntermediateExtension hN)
  let ι := {U : X.left.Opens // IsAffineOpen U ∧
      ∃ n, Nonempty (CoordinateSystem k Γ(X.left, U) (Fin n))} ×
    {V : Y.left.Opens // IsAffineOpen V ∧
      ∃ n, Nonempty (CoordinateSystem k Γ(Y.left, V) (Fin n))}
  have hnt {U : X.left.Opens} {V : Y.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
      Nontrivial (sectionsModule (X ⨯ Y) (((externalProduct X Y).obj M).obj N)
        (prodOpen prod.fst prod.snd U V)) ↔
      Nontrivial (sectionsModule X M U) ∧ Nontrivial (sectionsModule Y N V) := by
    obtain ⟨φ, -⟩ := exists_addEquiv_externalPairing X Y hMq hNq hU hV
    exact φ.toEquiv.nontrivial_congr.symm.trans nontrivial_tensorProduct_iff
  have hsimple (i : ι) (hi : Nontrivial (sectionsModule (X ⨯ Y)
      (((externalProduct X Y).obj M).obj N) (prodOpen prod.fst prod.snd i.1.1 i.2.1))) :
      HasSimpleSections (((externalProduct X Y).obj M).obj N)
        (prodOpen prod.fst prod.snd i.1.1 i.2.1) := by
    obtain ⟨⟨U, hU, r, ⟨c⟩⟩, ⟨V, hV, s, ⟨e⟩⟩⟩ := i
    obtain ⟨hMi, hNi⟩ := (hnt hU hV).1 hi
    exact hasSimpleSections_externalProduct hMq hNq hU hV c e
      (hasSimpleSections_of_isSimpleDModule (hM.isSimpleDModule hS hirrS) hU hMi)
        (hasSimpleSections_of_isSimpleDModule (hN.isSimpleDModule hT hirrT) hV hNi)
          (exists_forall_eq_constantOperator_smul hS hirrS hM hU)
  refine isSimpleDModule_of_cover (isQuasicoherentDModule_externalProduct X Y hMq hNq) (W := ⊤)
    (ι := ι) (fun i => prodOpen prod.fst prod.snd i.1.1 i.2.1)
    (fun i => isAffineOpen_prodOpen (isPullback_prod_left X Y) i.1.2.1 i.2.2.1) (fun i => le_top)
    (fun z _ => ?_) hsimple (fun i j hi hj => ?_) ?_ fun K _ hK => ?_
  · obtain ⟨U, -, hxU, hU⟩ := exists_affineOpens_coordinateSystem_le (k := k)
      (show (prod.fst : X ⨯ Y ⟶ X).left z ∈ (⊤ : X.left.Opens) from trivial)
    obtain ⟨V, -, hxV, hV⟩ := exists_affineOpens_coordinateSystem_le (k := k)
      (show (prod.snd : X ⨯ Y ⟶ Y).left z ∈ (⊤ : Y.left.Opens) from trivial)
    exact Opens.mem_iSup.2 ⟨⟨⟨U.1, U.2, hU⟩, ⟨V.1, V.2, hV⟩⟩, hxU, hxV⟩
  · obtain ⟨hMi, hNi⟩ := (hnt i.1.2.1 i.2.2.1).1 hi
    obtain ⟨hMj, hNj⟩ := (hnt j.1.2.1 j.2.2.1).1 hj
    obtain ⟨x, hxS, hx⟩ := hirrS.isPreirreducible i.1.1 j.1.1 i.1.1.isOpen j.1.1.isOpen
      (exists_mem_of_nontrivial hM hMi) (exists_mem_of_nontrivial hM hMj)
    obtain ⟨y, hyT, hy⟩ := hirrT.isPreirreducible i.2.1 j.2.1 i.2.1.isOpen j.2.1.isOpen
      (exists_mem_of_nontrivial hN hNi) (exists_mem_of_nontrivial hN hNj)
    obtain ⟨A, hA, hAa, -, hMA⟩ := exists_nontrivial_le hS hirrS hM (U := i.1.1 ⊓ j.1.1) hxS hx
    obtain ⟨B, hB, hBa, -, hNB⟩ := exists_nontrivial_le hT hirrT hN (U := i.2.1 ⊓ j.2.1) hyT hy
    exact ⟨prodOpen prod.fst prod.snd A B,
      fun z hz => ⟨⟨(hA hz.1).1, (hB hz.2).1⟩, ⟨(hA hz.1).2, (hB hz.2).2⟩⟩,
      (hnt hAa hBa).2 ⟨hMA, hNB⟩⟩
  · obtain ⟨x, hx⟩ := hirrS.nonempty
    obtain ⟨y, hy⟩ := hirrT.nonempty
    obtain ⟨A, -, hAa, hc, hMA⟩ := exists_nontrivial_le hS hirrS hM (U := ⊤) hx trivial
    obtain ⟨B, -, hBa, he, hNB⟩ := exists_nontrivial_le hT hirrT hN (U := ⊤) hy trivial
    exact ⟨⟨⟨A, hAa, hc⟩, ⟨B, hBa, he⟩⟩, (hnt hAa hBa).2 ⟨hMA, hNB⟩⟩
  · have h0 : IsZero K := (IsZero.iff_id_eq_zero K).2 <| SheafOfModules.hom_ext <|
      PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <| LinearMap.ext fun x =>
        @Subsingleton.elim _ (hK V.unop le_top) _ _
    exact ⟨fun f => h0.eq_of_src f 0, fun g => h0.eq_of_tgt g 0⟩

end Simple

end SatakeTheory
