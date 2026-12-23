/-
The global dimension of a tensor product over super vector spaces.
-/
import Canon.Lemmas.TensorCat.DeligneGlobalDim
import Canon.Lemmas.TensorCat.WittGroup.CentralizingSubcategories

/-!
# The global dimension of a tensor product over super vector spaces

Let `D` and `D'` be braided fusion categories over an algebraically closed field of
characteristic zero with super vector spaces embedded by `e` and `e'`, the first one onto the
Müger centre.  A tensor product of them over super vector spaces is the category of local
modules over `E = 𝟙 ⊕ X` in `D ⊠ D'`, for `X` the product of the two odd lines.  Tensoring
with `X` fixes no simple object, so each free module on a simple object is simple, two simple
objects give the same one exactly when they differ by `X`, and twice the global dimension of the
tensor product is `dim D * dim D'` (Drinfeld, Gelaki, Nikshych, Ostrik, Proposition 4.26).

* `StandardForms.GaloisSignature.squaredNorm_map_eq`: a linear monoidal functor keeps the squared
  norm of a simple object with simple image.
* `StandardForms.GaloisSignature.isEmpty_tensor_fermion_iso`: the odd line fixes no simple
  object.
* `StandardForms.GaloisSignature.two_mul_globalDim_localMod`: the dimension of the local modules.
* `StandardForms.GaloisSignature.two_mul_globalDim_of_isSuperTensorProduct`: the dimension of a
  tensor product over super vector spaces.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat

universe w v u u₁ u₂ u₃

namespace StandardForms.GaloisSignature

section Map

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D] [IsFusion k D]

/-- A linear monoidal functor of fusion categories preserves the squared norm of a simple object
whose image is simple. -/
theorem squaredNorm_map_eq (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] (X : C) [Simple X]
    [Simple (F.obj X)] : squaredNorm k (F.obj X) = squaredNorm k X := by
  have h1 : SquaredNorm.IsSplit k (𝟙_ C) := isSplit_unit k
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  let : ExactPairing (Xᘁ : C) X := exactPairingCongrRight ψ
  obtain ⟨dL, hL⟩ : ∃ d : k, Pivotal.leftTrace X (Xᘁ : C) (𝟙 X) = d • 𝟙 (𝟙_ C) :=
    ⟨_, h1.eq_smul _⟩
  obtain ⟨dR, hR⟩ : ∃ d : k, Pivotal.rightTrace X (Xᘁ : C) (𝟙 X) = d • 𝟙 (𝟙_ C) :=
    ⟨_, h1.eq_smul _⟩
  let : ExactPairing (F.obj X) (F.obj (Xᘁ : C)) := Functor.Monoidal.mapExactPairing F X _
  let : ExactPairing (F.obj (Xᘁ : C)) (F.obj X) := Functor.Monoidal.mapExactPairing F _ X
  have hL' : Pivotal.leftTrace (F.obj X) (F.obj (Xᘁ : C)) (𝟙 (F.obj X)) = dL • 𝟙 (𝟙_ D) := by
    rw [← F.map_id, Functor.Monoidal.leftTrace_map, hL, F.map_smul, F.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]
  have hR' : Pivotal.rightTrace (F.obj X) (F.obj (Xᘁ : C)) (𝟙 (F.obj X)) = dR • 𝟙 (𝟙_ D) := by
    rw [← F.map_id, Functor.Monoidal.rightTrace_map, hR, F.map_smul, F.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]
  rw [squaredNorm_eq_mul_of_exactPairing k X (Xᘁ : C) hL hR,
    squaredNorm_eq_mul_of_exactPairing k (F.obj X) (F.obj (Xᘁ : C)) hL' hR']

end Map

section Fixed

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  (e : (SuperVec k).1 ⥤ D) [e.Braided] [e.Additive]

include k in
/-- A transparent odd line fixes no simple object. -/
theorem isEmpty_tensor_fermion_iso (he : e.essImage ≤ mugerCenter D) (a : D) [Simple a] :
    IsEmpty (a ⊗ e.obj (SuperVec.fermionLine k) ≅ a) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e
  have hsimple : Simple (e.obj (SuperVec.fermionLine k)) := simple_of_tensor_self_iso_unit k t
  have hc : mugerCenter D (e.obj (SuperVec.fermionLine k)) := he _ (e.obj_mem_essImage _)
  have h1 := (braiding_self_eq_id_of_fixed k _ a t (β_ _ a ≪≫ φ)
    ((mugerCenter_iff D).1 hc _) ((mugerCenter_iff D).1 hc a)).1
  rw [SuperVec.braiding_map_fermionLine k e] at h1
  have h2 : Simple (e.obj (SuperVec.fermionLine k) ⊗ e.obj (SuperVec.fermionLine k)) :=
    (IsInvertible.of_tensorIso t t).simple_tensor_left k _
  refine id_nonzero (e.obj (SuperVec.fermionLine k) ⊗ e.obj (SuperVec.fermionLine k)) ?_
  have h3 : (2 : k) • 𝟙 (e.obj (SuperVec.fermionLine k) ⊗ e.obj (SuperVec.fermionLine k)) = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    rw [neg_smul, one_smul, neg_add_cancel]
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

end Fixed

section LocalModules

variable (k : Type w) [Field k] [IsAlgClosed k]
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalCategory R]
  [BraidedCategory R] [MonoidalPreadditive R] [MonoidalLinear k R] [IsFusion k R]
  [HasCoequalizers R] [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [RightRigidCategory R] {E : R} [MonObj E] [IsCommMonObj E]
  [IsFusion k (LocalMod E)] [RightRigidCategory (LocalMod E)] {X : R}

open LocalMod in
/-- Let `E = 𝟙 ⊕ X` be a transparent algebra with `X ⊗ X ≅ 𝟙`, such that tensoring with `X` fixes
no simple object.  Then twice the global dimension of the category of local `E`-modules is the
global dimension of the ambient category. -/
theorem two_mul_globalDim_localMod (hc : ∀ W : R, Centralize W E)
    (b : BinaryBicone (𝟙_ R) X) (hbil : b.IsBilimit) (i : E ≅ b.pt) (φ : X ⊗ X ≅ 𝟙_ R)
    (hfix : ∀ S : R, Simple S → IsEmpty (S ⊗ X ≅ S)) :
    2 * globalDim k (LocalMod E) = globalDim k R := by
  classical
  have := IsLocallyFinite.hasKernels k R
  have := IsLocallyFinite.hasKernels k (LocalMod E)
  have hfinHom := fun P Q : R => IsLocallyFinite.finite_hom (k := k) P Q
  have hfinHomL := fun P Q : LocalMod E => IsLocallyFinite.finite_hom (k := k) P Q
  have hfin : Finite (TensorCat.SimpleClass R) := TensorCat.SimpleClass.finite_of_isFiniteAbelian k R
  let _ : Fintype (TensorCat.SimpleClass R) := Fintype.ofFinite _
  have hfinL : Finite (TensorCat.SimpleClass (LocalMod E)) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian k (LocalMod E)
  let _ : Fintype (TensorCat.SimpleClass (LocalMod E)) := Fintype.ofFinite _
  let F : R ⥤ LocalMod E := freeFunctor (𝟭 R) fun _ => hc _
  have hX : IsInvertible X := IsInvertible.of_tensorIso φ φ
  have hSX : ∀ (S : R) (_ : Simple S), Simple (S ⊗ X) := fun S _ => hX.simple_tensor_right k S
  -- morphisms between free modules, by adjunction and the two summands of the algebra
  let adj : ∀ (S : R) (N : LocalMod E), (F.obj S ⟶ N) ≃ₗ[k] (S ⟶ N.X) := fun S N =>
    { toFun := fun g => freeFunctorGen (𝟭 R) _ S ≫ g.1
      invFun := fun g => freeFunctorDesc (𝟭 R) _ N g
      map_add' := fun g g' => Preadditive.comp_add ..
      map_smul' := fun r g => Linear.comp_smul ..
      left_inv := fun g => freeFunctor_hom_ext _ _ (freeFunctorGen_desc _ _ _ _)
      right_inv := fun g => freeFunctorGen_desc (d := S) (𝟭 R) (fun _ => hc _) N g }
  have hsplit : ∀ S T : R, Module.finrank k (F.obj S ⟶ F.obj T) =
      Module.finrank k (S ⟶ T) + Module.finrank k (S ⟶ T ⊗ X) := fun S T => by
    let i₁ : T ⟶ T ⊗ E := (ρ_ T).inv ≫ T ◁ (b.inl ≫ i.inv)
    let i₂ : T ⊗ X ⟶ T ⊗ E := T ◁ (b.inr ≫ i.inv)
    let p₁ : T ⊗ E ⟶ T := T ◁ (i.hom ≫ b.fst) ≫ (ρ_ T).hom
    let p₂ : T ⊗ E ⟶ T ⊗ X := T ◁ (i.hom ≫ b.snd)
    have e11 : i₁ ≫ p₁ = 𝟙 T := by simp only [i₁, p₁, Category.assoc]; rw [← whiskerLeft_comp_assoc, Category.assoc, i.inv_hom_id_assoc, b.inl_fst]; simp
    have e22 : i₂ ≫ p₂ = 𝟙 _ := by simp only [i₂, p₂]; rw [← whiskerLeft_comp, Category.assoc, i.inv_hom_id_assoc, b.inr_snd, whiskerLeft_id]
    have e12 : i₁ ≫ p₂ = 0 := by
      simp only [i₁, p₂, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id_assoc, b.inl_snd,
        MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    have e21 : i₂ ≫ p₁ = 0 := by
      simp only [i₂, p₁, ← whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id_assoc,
        b.inr_fst, MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    have etot : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 (T ⊗ E) := by
      simp only [i₁, p₁, i₂, p₂, Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp,
        ← MonoidalPreadditive.whiskerLeft_add]
      rw [← Category.assoc b.fst, ← Category.assoc b.snd, ← Preadditive.comp_add,
        ← Preadditive.add_comp, IsBilimit.binary_total hbil, Category.id_comp, i.hom_inv_id,
        whiskerLeft_id]
    let l : (S ⟶ T ⊗ E) ≃ₗ[k] (S ⟶ T) × (S ⟶ T ⊗ X) :=
      { toFun := fun g => (g ≫ p₁, g ≫ p₂)
        invFun := fun g => g.1 ≫ i₁ + g.2 ≫ i₂
        map_add' := fun g g' => by simp
        map_smul' := fun r g => by simp
        left_inv := fun g => by
          simp only [Category.assoc, ← Preadditive.comp_add, etot, Category.comp_id]
        right_inv := fun g => by simp [e11, e22, e12, e21] }
    rw [(adj S (F.obj T)).finrank_eq, ← Module.finrank_prod]
    exact l.finrank_eq
  have hzero : ∀ (S T : R) (_ : Simple S) (_ : Simple T), IsEmpty (S ≅ T) →
      Module.finrank k (S ⟶ T) = 0 := fun S T _ _ h =>
    finrank_hom_simple_simple_eq_zero_of_not_iso k fun e => h.false e
  have hFs : ∀ (S : R) (_ : Simple S), Simple (F.obj S) := fun S hS => by
    refine simple_of_finrank_end_eq_one k _ ?_
    rw [hsplit S S, hzero S (S ⊗ X) hS (hSX S hS) ⟨fun e => (hfix S hS).false e.symm⟩,
      finrank_endomorphism_simple_eq_one k S]
  -- the map to the simple local modules and the involution on the simple objects
  let f : TensorCat.SimpleClass R → TensorCat.SimpleClass (LocalMod E) := fun a =>
    TensorCat.SimpleClass.mk (h := hFs a.out inferInstance) (F.obj a.out)
  let τ : TensorCat.SimpleClass R → TensorCat.SimpleClass R := fun a =>
    TensorCat.SimpleClass.mk (h := hSX a.out inferInstance) (a.out ⊗ X)
  have hf : ∀ a, Nonempty ((f a).out ≅ F.obj a.out) := fun a =>
    have := hFs a.out inferInstance
    TensorCat.SimpleClass.nonempty_out_mk_iso _
  have hτ : ∀ a, Nonempty ((τ a).out ≅ a.out ⊗ X) := fun a =>
    have := hSX a.out inferInstance
    TensorCat.SimpleClass.nonempty_out_mk_iso _
  have hne : ∀ a, τ a ≠ a := fun a h => by
    obtain ⟨j⟩ := hτ a
    exact (hfix a.out inferInstance).false (j.symm ≪≫ eqToIso (congrArg TensorCat.SimpleClass.out h))
  have hiff : ∀ a c, f c = f a ↔ c = a ∨ c = τ a := fun a c => by
    have := hFs a.out inferInstance
    have := hFs c.out inferInstance
    have := hSX a.out inferInstance
    constructor
    · intro h
      by_contra hn
      push Not at hn
      obtain ⟨jc⟩ := hf c
      obtain ⟨ja⟩ := hf a
      obtain ⟨j⟩ := hτ a
      let e : F.obj c.out ≅ F.obj a.out :=
        jc.symm ≪≫ eqToIso (congrArg TensorCat.SimpleClass.out h) ≪≫ ja
      have h0 : Module.finrank k (F.obj c.out ⟶ F.obj a.out) = 0 := by
        rw [hsplit, hzero c.out a.out inferInstance inferInstance
            ⟨fun s => hn.1 (TensorCat.SimpleClass.eq_of_nonempty_out_iso ⟨s⟩)⟩,
          hzero c.out (a.out ⊗ X) inferInstance inferInstance
            ⟨fun s => hn.2 (TensorCat.SimpleClass.eq_of_nonempty_out_iso ⟨s ≪≫ j.symm⟩)⟩]
      have : Subsingleton (F.obj c.out ⟶ F.obj a.out) := Module.finrank_zero_iff.1 h0
      exact id_nonzero (F.obj c.out) (by
        rw [← e.hom_inv_id, Subsingleton.elim e.hom 0, zero_comp])
    · rintro (rfl | rfl)
      · rfl
      · obtain ⟨j⟩ := hτ a
        have := hFs (τ a).out inferInstance
        have h0 : 0 < Module.finrank k (F.obj (τ a).out ⟶ F.obj a.out) := by
          rw [hsplit]
          have : 0 < Module.finrank k ((τ a).out ⟶ a.out ⊗ X) :=
            Module.finrank_pos_iff_exists_ne_zero.2 ⟨j.hom, fun h0 => id_nonzero (τ a).out (by
              rw [← j.hom_inv_id, h0, zero_comp])⟩
          omega
        obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h0
        have : IsIso g := isIso_of_hom_simple hg
        exact (TensorCat.SimpleClass.mk_eq_mk_iff _ _).2 ⟨asIso g⟩
  have hsurj : ∀ N : TensorCat.SimpleClass (LocalMod E), ∃ a, f a = N := fun N => by
    by_contra hn
    push Not at hn
    obtain ⟨n, S, bc, hS, ⟨hbc⟩, ⟨j⟩⟩ := exists_bicone_simple k N.out.X
    refine id_nonzero N.out (LocalMod.hom_ext ?_)
    change 𝟙 N.out.X = 0
    rw [← Iso.hom_inv_id j, ← Category.id_comp j.inv, ← IsBilimit.total hbc,
      Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨a, ⟨s⟩⟩ := TensorCat.SimpleClass.exists_nonempty_iso_out (S l) (hS l)
    obtain ⟨ja⟩ := hf a
    have := hFs a.out inferInstance
    have h0 : (adj a.out N.out).symm (s.inv ≫ bc.ι l ≫ j.inv) = 0 := by
      by_contra hg
      have : IsIso ((adj a.out N.out).symm (s.inv ≫ bc.ι l ≫ j.inv)) := isIso_of_hom_simple hg
      exact hn a (TensorCat.SimpleClass.eq_of_nonempty_out_iso ⟨ja ≪≫ @asIso _ _ _ _ _ this⟩)
    have h1 : bc.ι l ≫ j.inv = 0 := by
      rw [← cancel_epi s.inv, comp_zero]
      simpa using congrArg (adj a.out N.out) h0
    rw [Category.assoc, h1, comp_zero, comp_zero]
  -- the squared norms
  have hnorm : ∀ a, squaredNorm k (f a).out = squaredNorm k a.out := fun a => by
    have := hFs a.out inferInstance
    obtain ⟨j⟩ := hf a
    rw [squaredNorm_eq_of_iso k j, squaredNorm_map_eq k F a.out]
  rw [globalDim_eq_finsum, globalDim_eq_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← Finset.sum_fiberwise Finset.univ f (fun a : TensorCat.SimpleClass R => squaredNorm k a.out)]
  refine Finset.sum_congr rfl fun N _ => ?_
  obtain ⟨a, rfl⟩ := hsurj N
  have hfib : (Finset.univ.filter fun c => f c = f a) = {a, τ a} := by
    ext c
    simp [hiff]
  rw [hfib, Finset.sum_pair (hne a).symm, ← hnorm, ← hnorm, (hiff a (τ a)).2 (Or.inr rfl)]
  ring

end LocalModules

section Product

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [IsFusion k D]
  {D' : Type u₂} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  [BraidedCategory D'] [RightRigidCategory D'] [IsFusion k D']
  (e : (SuperVec k).1 ⥤ D) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  (e' : (SuperVec k).1 ⥤ D') [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z] [RightRigidCategory Z]

/-- Twice the global dimension of a tensor product over super vector spaces is the product of the
global dimensions of the factors. -/
theorem two_mul_globalDim_of_isSuperTensorProduct (h : IsSuperTensorProduct k e e' Z) :
    2 * globalDim k Z = globalDim k D * globalDim k D' := by
  have hZ : IsFusion k Z := h.isFusion k
  obtain ⟨hx, hy, R, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, E, _, _, hE,
    ⟨b, i, ⟨hbil⟩, -, φ, hμ⟩, H, hHb, hH, hHa, hHl⟩ := h
  have hR : IsFusion k R := hT.isFusion
  let _ : RigidCategory R := IsMultitensor.rigidCategory k R
  have hL : IsFusion k (LocalMod E) := LocalMod.isFusion_of_binaryBicone k E hE b i hbil φ hμ
  let _ : RigidCategory (LocalMod E) := IsMultitensor.rigidCategory k (LocalMod E)
  have := IsLocallyFinite.hasKernels k D
  rw [← globalDim_eq_of_equivalence k H, ← globalDim_eq_mul_of_isDeligneProduct hT]
  refine two_mul_globalDim_localMod k
    (centralize_diagonalAlgebra k hT hb (hx _ (e.obj_mem_essImage _))
      (hy _ (e'.obj_mem_essImage _)) b hbil i) b hbil i φ fun S hS => ⟨fun j => ?_⟩
  obtain ⟨a, c, ha, hc, ⟨s⟩⟩ := (hT.simple_iff_exists_iso_obj S).1 hS
  let j' : T.obj (a ⊗ e.obj (SuperVec.fermionLine k), c ⊗ e'.obj (SuperVec.fermionLine k)) ≅
      T.obj (a, c) :=
    (Functor.Monoidal.μIso T (a, c)
      (e.obj (SuperVec.fermionLine k), e'.obj (SuperVec.fermionLine k))).symm ≪≫ whiskerRightIso s.symm _ ≪≫ j ≪≫ s
  have hax : Simple (a ⊗ e.obj (SuperVec.fermionLine k)) := by
    obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e
    exact (IsInvertible.of_tensorIso t t).simple_tensor_right k a
  have := hS
  refine id_nonzero S ?_
  rw [← s.hom_inv_id, ← Category.id_comp s.inv, ← j'.inv_hom_id]
  have h0 : j'.hom = 0 := hT.eq_zero_of_forall_left_eq_zero (fun g => by
    by_contra hg
    have : IsIso g := isIso_of_hom_simple hg
    exact (isEmpty_tensor_fermion_iso k e hx a).false (asIso g)) _
  rw [h0, comp_zero, zero_comp, comp_zero]

end Product

end StandardForms.GaloisSignature
