/-
The local modules over the diagonal boson of a braided Deligne product.
-/
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.QuantumSl2.WeaklyIntegralValues
import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.LocalModule.BosonCentralize
import Canon.Lemmas.TensorCat.LocalModule.FreeFullyFaithful
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.VecG.SuperLine
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.TensorCat.SuperTensorProduct

/-!
# Local modules over `𝟙 ⊕ (x ⊠ y)`

Let `T : D × D' ⥤ R` exhibit a braided Deligne product of braided fusion categories, let `x` and
`y` be transparent objects of `D` and `D'`, and let `E = 𝟙 ⊕ T (x, y)` be an algebra multiplied
by an isomorphism on the second summand.  Both free module functors `a ↦ T (a, 𝟙) ⊗ E` and
`b ↦ T (𝟙, b) ⊗ E` to the local modules are fully faithful when `y`, respectively `x`, receives no
morphism from the unit object; every simple local module receives a non-zero morphism from a
product of their values on simple objects; and the dimension of the local modules is half that
of `R`.  For the images of the odd line of super vector spaces this is the presentation of the
tensor product over super vector spaces.

* `TensorCat.centralize_diagonalAlgebra`: the algebra is transparent.
* `TensorCat.freeFunctor_fstFunctor_full_and_faithful`,
  `TensorCat.freeFunctor_sndFunctor_full_and_faithful`: the two embeddings.
* `TensorCat.exists_hom_freeFunctor_tensor_ne_zero`: generation by simple objects of the factors.
* `TensorCat.nonempty_freeFunctor_diagonal_iso`: the free modules on `T (x, 𝟙)` and `T (𝟙, y)`
  are isomorphic.
* `TensorCat.FPdimCat_eq_two_mul_localMod`: the dimension.
* `TensorCat.exists_diagonalAlgebra`: the algebra exists when `x` and `y` are fermions.
* `TensorCat.SuperVec.hom_unit_map_fermionLine_eq_zero` and its companions: the image of the odd
  line under an embedding of super vector spaces is such an object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology MonObj
open Functor.LaxMonoidal

universe w v u₁ u₂ u₃ u

namespace TensorCat

section SuperVec

variable (k : Type v) [Field k]

/-- The super vector spaces over a field form a fusion category. -/
theorem SuperVec.isFusion : IsFusion k (SuperVec k).1 :=
  VecG.isFusion

/-- The tensor square of the odd line of super vector spaces is the unit object. -/
theorem SuperVec.nonempty_fermionLine_tensor_iso_unit :
    Nonempty (SuperVec.fermionLine k ⊗ SuperVec.fermionLine k ≅ 𝟙_ (SuperVec k).1) := by
  obtain ⟨t⟩ := VecG.nonempty_single_tensor_single_iso (k := k)
    (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) (Multiplicative.ofAdd (1 : ZMod 2))
    (Multiplicative.ofAdd (1 : ZMod 2))
  exact ⟨t⟩

/-- There is no non-zero morphism from the unit object to the odd line of super vector spaces. -/
theorem SuperVec.hom_unit_fermionLine_eq_zero (g : 𝟙_ (SuperVec k).1 ⟶ SuperVec.fermionLine k) :
    g = 0 :=
  VecG.single_hom_eq_zero (by decide) g

variable {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (e : (SuperVec k).1 ⥤ D)

omit [Linear k D] in
/-- An embedding of super vector spaces sends the odd line to an object that receives no non-zero
morphism from the unit object. -/
theorem SuperVec.hom_unit_map_fermionLine_eq_zero [e.Monoidal] [e.Additive] [e.Full]
    (g : 𝟙_ D ⟶ e.obj (SuperVec.fermionLine k)) : g = 0 := by
  obtain ⟨g₀, hg₀⟩ := e.map_surjective (Functor.OplaxMonoidal.η e ≫ g)
  rw [SuperVec.hom_unit_fermionLine_eq_zero k g₀, e.map_zero] at hg₀
  rw [← cancel_epi (Functor.OplaxMonoidal.η e), comp_zero, ← hg₀]

omit [Preadditive D] [Linear k D] in
/-- The image of the odd line squares to the unit object. -/
theorem SuperVec.nonempty_map_fermionLine_tensor_iso_unit [e.Monoidal] :
    Nonempty (e.obj (SuperVec.fermionLine k) ⊗ e.obj (SuperVec.fermionLine k) ≅ 𝟙_ D) := by
  obtain ⟨t⟩ := SuperVec.nonempty_fermionLine_tensor_iso_unit k
  exact ⟨Functor.Monoidal.μIso e _ _ ≪≫ e.mapIso t ≪≫ (Functor.Monoidal.εIso e).symm⟩

/-- The image of the odd line has self-braiding `-1`. -/
theorem SuperVec.braiding_map_fermionLine [BraidedCategory D] [e.Braided] [e.Additive] :
    (β_ (e.obj (SuperVec.fermionLine k)) (e.obj (SuperVec.fermionLine k))).hom =
      (-1 : k) • 𝟙 (e.obj (SuperVec.fermionLine k) ⊗ e.obj (SuperVec.fermionLine k)) := by
  have hψ : (β_ (SuperVec.fermionLine k) (SuperVec.fermionLine k)).hom =
      -𝟙 (SuperVec.fermionLine k ⊗ SuperVec.fermionLine k) := VecG.braiding_single_sVec k
  rw [neg_smul, one_smul, ← cancel_epi (Functor.OplaxMonoidal.δ e _ _),
    ← cancel_mono (Functor.LaxMonoidal.μ e _ _), Category.assoc, ← Functor.Braided.braided,
    Functor.Monoidal.δ_μ_assoc, hψ, e.map_neg, e.map_id]
  simp

end SuperVec

section Square

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u₁} [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [IsFusion k D]

include k in
/-- An object of a fusion category whose tensor square is the unit object is simple. -/
theorem simple_of_tensor_self_iso_unit {x : D} (t : x ⊗ x ≅ 𝟙_ D) : Simple x := by
  have := IsFusion.simple_unit k D
  have := ((FrobeniusPerron.isInvertible_iff_FPdim_eq_one k x).2
    (GrothendieckRing.perronEigenvalue_mk_eq_one_of_tensor_iso_unit k t)).simple_tensor_left k
      (𝟙_ D)
  exact Simple.of_iso (ρ_ x).symm

include k in
/-- A full and faithful linear functor between fusion categories preserves simple objects. -/
theorem simple_map_of_fullyFaithful {Q : Type u₂} [Category.{u} Q] [Preadditive Q] [Linear k Q]
    [MonoidalCategory Q] [IsFusion k Q] (F : D ⥤ Q) [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (x : D) [Simple x] : Simple (F.obj x) := by
  refine simple_of_finrank_end_eq_one k _ ?_
  have e := LinearEquiv.ofBijective (F.mapLinearMap k (X := x) (Y := x))
    ⟨F.map_injective, F.map_surjective⟩
  rw [← e.finrank_eq]
  refine (finrank_eq_one_iff_of_nonzero' (𝟙 x) (id_nonzero x)).2 fun f => ?_
  obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k x inferInstance f
  exact ⟨c, hc.symm⟩

end Square

section Presentation

variable (k : Type v) [Field k] [IsAlgClosed k]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {D' : Type u₂} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  [BraidedCategory D'] [IsFusion k D']
  {R : Type u₃} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalCategory R]
  [BraidedCategory R] [MonoidalPreadditive R]
  {T : D × D' ⥤ R} [T.Monoidal] {x : D} {y : D'}

omit [IsAlgClosed k] [IsFusion k D] [IsFusion k D'] in
/-- In a braided Deligne product an algebra on a direct sum of the unit object and of
`T (x, y)`, for transparent `x` and `y`, centralizes every object. -/
theorem centralize_diagonalAlgebra (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hx : mugerCenter D x) (hy : mugerCenter D' y) {E : R}
    (b : BinaryBicone (𝟙_ R) (T.obj (x, y))) (hbil : b.IsBilimit) (i : E ≅ b.pt) (W : R) :
    Centralize W E := by
  have hW : Centralize W (T.obj (x, y)) := by
    obtain ⟨n, X', Y', bc, ⟨hbc⟩, ⟨j⟩⟩ := hT.exists_biproduct W
    exact (Centralize.of_isBilimit hbc fun l =>
      (IsProdBraided.centralize_map_prod hb ((mugerCenter_iff D).1 hx (X' l))
        ((mugerCenter_iff D').1 hy (Y' l))).symm).of_iso_left j
  have h1 : Centralize b.toBicone.pt W :=
    Centralize.of_isBilimit (b.toBiconeIsBilimit.symm hbil) fun l => by
      rcases l with _ | _
      · exact centralize_unit_left W
      · exact hW.symm
  exact (h1.of_iso_left i.symm).symm

omit [Preadditive D] [Preadditive D'] [Preadditive R] [IsAlgClosed k] [BraidedCategory D]
  [BraidedCategory D'] [BraidedCategory R] [MonoidalPreadditive R] [IsFusion k D] [IsFusion k D'] in
/-- In a monoidal Deligne product `T (a, 𝟙) ⊗ T (𝟙, b) ≅ T (a, b)`. -/
theorem nonempty_fstFunctor_tensor_sndFunctor_iso (a : D) (b : D') :
    Nonempty ((fstFunctor T).obj a ⊗ (sndFunctor T).obj b ≅ T.obj (a, b)) :=
  ⟨Functor.Monoidal.μIso T (a, 𝟙_ D') (𝟙_ D, b) ≪≫ T.mapIso (Iso.prod (ρ_ a) (λ_ b))⟩

variable {E : R} [MonObj E] [IsCommMonObj E]

open LocalMod in
omit [IsAlgClosed k] [BraidedCategory D] [IsFusion k D] [BraidedCategory D'] in
/-- The free module functor on the first factor is full and faithful when the unit object of the
second factor maps to `y` by zero only. -/
theorem freeFunctor_fstFunctor_full_and_faithful (hT : IsDeligneProduct k T)
    (hc : ∀ W : R, Centralize W E) (b : BinaryBicone (𝟙_ R) (T.obj (x, y)))
    (hbil : b.IsBilimit) (i : E ≅ b.pt) (hη : η[E] ≫ i.hom = b.inl)
    (hy0 : ∀ g : 𝟙_ D' ⟶ y, g = 0) :
    (freeFunctor (fstFunctor T) fun _ => hc _).Full ∧
      (freeFunctor (fstFunctor T) fun _ => hc _).Faithful := by
  have := IsFusion.simple_unit k D'
  have : (fstFunctor T).Full := hT.full_prod'_const_comp (𝟭 D) (𝟙_ D') fun g => by
    obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k) (C := D')).2 g
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩
  have : (fstFunctor T).Faithful :=
    hT.faithful_prod'_const_comp (𝟭 D) (𝟙_ D') (id_nonzero _)
  refine freeFunctor_full_and_faithful_of_binaryBicone (fstFunctor T) _ b hbil i hη
    fun d d' q => ?_
  have h0 : ∀ g : 𝟙_ D' ⟶ 𝟙_ D' ⊗ y, g = 0 := fun g => by
    rw [← cancel_mono (λ_ y).hom, hy0 (g ≫ (λ_ y).hom), zero_comp]
  exact (cancel_mono (Functor.LaxMonoidal.μ T (d', 𝟙_ D') (x, y))).1
    ((hT.eq_zero_of_forall_right_eq_zero h0 _).trans zero_comp.symm)

open LocalMod in
omit [IsAlgClosed k] [BraidedCategory D] [IsFusion k D'] [BraidedCategory D'] in
/-- The free module functor on the second factor is full and faithful when the unit object of
the first factor maps to `x` by zero only. -/
theorem freeFunctor_sndFunctor_full_and_faithful (hT : IsDeligneProduct k T)
    (hc : ∀ W : R, Centralize W E) (b : BinaryBicone (𝟙_ R) (T.obj (x, y)))
    (hbil : b.IsBilimit) (i : E ≅ b.pt) (hη : η[E] ≫ i.hom = b.inl)
    (hx0 : ∀ g : 𝟙_ D ⟶ x, g = 0) :
    (freeFunctor (sndFunctor T) fun _ => hc _).Full ∧
      (freeFunctor (sndFunctor T) fun _ => hc _).Faithful := by
  have := IsFusion.simple_unit k D
  have : (sndFunctor T).Full := ⟨fun {d d'} q => by
    obtain ⟨g, hg⟩ := hT.exists_eq_map_of_forall_eq_smul_left (Y := d) (Y' := d') (𝟙 (𝟙_ D))
      (fun g => by
        obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k) (C := D)).2 g
        exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩) q
    exact ⟨g, hg.symm⟩⟩
  have : (sndFunctor T).Faithful :=
    ⟨fun {_ _} _ _ hgg => hT.eq_of_map_eq_left (X := 𝟙_ D) (X' := 𝟙_ D) (id_nonzero _) hgg⟩
  refine freeFunctor_full_and_faithful_of_binaryBicone (sndFunctor T) _ b hbil i hη
    fun d d' q => ?_
  have h0 : ∀ g : 𝟙_ D ⟶ 𝟙_ D ⊗ x, g = 0 := fun g => by
    rw [← cancel_mono (λ_ x).hom, hx0 (g ≫ (λ_ x).hom), zero_comp]
  exact (cancel_mono (Functor.LaxMonoidal.μ T (𝟙_ D, d') (x, y))).1
    ((hT.eq_zero_of_forall_left_eq_zero h0 _).trans zero_comp.symm)

variable [MonoidalLinear k R] [HasCoequalizers R]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open LocalMod in
omit [BraidedCategory D] [BraidedCategory D'] [MonoidalLinear k R] in
/-- Every simple local module receives a non-zero morphism from a product of the free modules on
simple objects of the two factors. -/
theorem exists_hom_freeFunctor_tensor_ne_zero (hT : IsDeligneProduct k T)
    (hc : ∀ W : R, Centralize W E) (N : LocalMod E) [Simple N] :
    ∃ (a : D) (b : D') (f : (freeFunctor (fstFunctor T) fun _ => hc _).obj a ⊗
      (freeFunctor (sndFunctor T) fun _ => hc _).obj b ⟶ N),
      Simple a ∧ Simple b ∧ f ≠ 0 := by
  have hR : IsFusion k R := hT.isFusion
  let _ : RigidCategory R := IsMultitensor.rigidCategory k R
  let F : R ⥤ LocalMod E := freeFunctor (𝟭 R) fun _ => hc _
  obtain ⟨n, S, bc, hS, ⟨hbc⟩, ⟨j⟩⟩ := exists_bicone_simple k N.X
  have hex : ∃ l, bc.ι l ≫ j.inv ≠ 0 := by
    by_contra h
    push Not at h
    refine id_nonzero N (LocalMod.hom_ext ?_)
    change 𝟙 N.X = 0
    have h1 : 𝟙 N.X = ∑ l, j.hom ≫ bc.π l ≫ bc.ι l ≫ j.inv := by
      simp only [← Preadditive.comp_sum, ← Category.assoc (bc.π _), ← Preadditive.sum_comp,
        IsBilimit.total hbc, Category.id_comp, Iso.hom_inv_id]
    simp only [h1, h, comp_zero, Finset.sum_const_zero]
  obtain ⟨l, hl⟩ := hex
  obtain ⟨a, b, ha, hb, ⟨s⟩⟩ := (hT.simple_iff_exists_iso_obj (S l)).1 (hS l)
  obtain ⟨t⟩ := nonempty_fstFunctor_tensor_sndFunctor_iso (T := T) a b
  let g : (fstFunctor T).obj a ⊗ (sndFunctor T).obj b ⟶ N.X :=
    t.hom ≫ s.inv ≫ bc.ι l ≫ j.inv
  refine ⟨a, b, Functor.LaxMonoidal.μ F _ _ ≫ freeFunctorDesc (𝟭 R) _ N g, ha, hb, fun h0 => hl ?_⟩
  have h1 : freeFunctorDesc (𝟭 R) (fun _ => hc _) N g = 0 :=
    (cancel_epi (Functor.LaxMonoidal.μ F ((fstFunctor T).obj a) ((sndFunctor T).obj b))).1
      (h0.trans comp_zero.symm)
  have h2 := congrArg (fun f => freeFunctorGen (𝟭 R) (fun _ => hc _) _ ≫ f.1) h1
  simp only [freeFunctorGen_desc, zero_val, comp_zero] at h2
  rw [← cancel_epi s.inv, ← cancel_epi t.hom, comp_zero, comp_zero]
  exact h2

variable (hE : IsCondensable k E) (b : BinaryBicone (𝟙_ R) (T.obj (x, y))) (hbil : b.IsBilimit)
  (i : E ≅ b.pt) (φ : T.obj (x, y) ⊗ T.obj (x, y) ≅ 𝟙_ R)
  (hμ : ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ μ[E] = φ.hom ≫ η[E])
  (hc : ∀ W : R, Centralize W E)

open LocalMod in
include hE b hbil i φ hμ in
omit [BraidedCategory D] [BraidedCategory D'] in
/-- When `y ⊗ y ≅ 𝟙` and `x ⊗ x ≅ 𝟙` the free modules on `T (x, 𝟙)` and on `T (𝟙, y)` are
isomorphic: `T (x, 𝟙)` is a summand of `T (𝟙, y) ⊗ E`. -/
theorem nonempty_freeFunctor_diagonal_iso (hT : IsDeligneProduct k T) (t : x ⊗ x ≅ 𝟙_ D)
    (t' : y ⊗ y ≅ 𝟙_ D') :
    Nonempty ((freeFunctor (fstFunctor T) fun _ => hc _).obj x ≅
      (freeFunctor (sndFunctor T) fun _ => hc _).obj y) := by
  have hR : IsFusion k R := hT.isFusion
  have hL : IsFusion k (LocalMod E) := isFusion_of_binaryBicone k E hE b i hbil φ hμ
  have := IsLocallyFinite.hasKernels k (LocalMod E)
  let F : R ⥤ LocalMod E := freeFunctor (𝟭 R) fun _ => hc _
  have hsimple : ∀ (z : R) (_ : z ⊗ z ≅ 𝟙_ R), Simple (F.obj z) := fun z s =>
    simple_of_tensor_self_iso_unit k
      (Functor.Monoidal.μIso F z z ≪≫ F.mapIso s ≪≫ (Functor.Monoidal.εIso F).symm)
  let sx : T.obj (x, 𝟙_ D') ⊗ T.obj (x, 𝟙_ D') ≅ 𝟙_ R :=
    Functor.Monoidal.μIso T (x, 𝟙_ D') (x, 𝟙_ D') ≪≫
      T.mapIso (Iso.prod t (λ_ (𝟙_ D'))) ≪≫ (Functor.Monoidal.εIso T).symm
  let sy : T.obj (𝟙_ D, y) ⊗ T.obj (𝟙_ D, y) ≅ 𝟙_ R :=
    Functor.Monoidal.μIso T (𝟙_ D, y) (𝟙_ D, y) ≪≫
      T.mapIso (Iso.prod (λ_ (𝟙_ D)) t') ≪≫ (Functor.Monoidal.εIso T).symm
  let m : T.obj (𝟙_ D, y) ⊗ T.obj (x, y) ≅ T.obj (x, 𝟙_ D') :=
    Functor.Monoidal.μIso T (𝟙_ D, y) (x, y) ≪≫ T.mapIso (Iso.prod (λ_ x) t')
  have := hsimple _ sx
  have := hsimple _ sy
  let g : T.obj (x, 𝟙_ D') ⟶ T.obj (𝟙_ D, y) ⊗ E :=
    m.inv ≫ T.obj (𝟙_ D, y) ◁ (b.inr ≫ i.inv)
  let f : F.obj (T.obj (x, 𝟙_ D')) ⟶ F.obj (T.obj (𝟙_ D, y)) :=
    freeFunctorDesc (𝟭 R) _ _ g
  have hf : f ≠ 0 := fun h0 => by
    have h1 : g = 0 :=
      (freeFunctorGen_desc (d := T.obj (x, 𝟙_ D')) (𝟭 R) (fun _ => hc _)
        (F.obj (T.obj (𝟙_ D, y))) g).symm.trans
        ((congrArg (fun q => freeFunctorGen (𝟭 R) (fun _ => hc _) _ ≫ q.1) h0).trans comp_zero)
    have h2 : m.inv ≫ T.obj (𝟙_ D, y) ◁ ((b.inr ≫ i.inv) ≫ i.hom ≫ b.snd) = 0 := by
      rw [whiskerLeft_comp, ← Category.assoc]
      exact (congrArg (· ≫ T.obj (𝟙_ D, y) ◁ (i.hom ≫ b.snd)) h1).trans zero_comp
    rw [Category.assoc, Iso.inv_hom_id_assoc, b.inr_snd, MonoidalCategory.whiskerLeft_id,
      Category.comp_id] at h2
    have : Simple (T.obj (x, 𝟙_ D')) := simple_of_tensor_self_iso_unit k sx
    exact id_nonzero (T.obj (x, 𝟙_ D')) (by rw [← m.inv_hom_id, h2, zero_comp])
  have : IsIso f := isIso_of_hom_simple hf
  exact ⟨@asIso _ _ _ _ f this⟩

open LocalMod in
include b hbil i φ hc in
omit [BraidedCategory D] [BraidedCategory D'] in
/-- The dimension of a Deligne product is twice that of the local modules over the algebra. -/
theorem FPdimCat_eq_two_mul_localMod [IsFusion k (LocalMod E)] (hT : IsDeligneProduct k T) :
    FPdimCat k D * FPdimCat k D' = 2 * FPdimCat k (LocalMod E) := by
  have hR : IsFusion k R := hT.isFusion
  let F : R ⥤ LocalMod E := freeFunctor (𝟭 R) fun _ => hc _
  have hdE : FPdim E = 2 := by
    rw [FrobeniusPerron.FPdim_eq_of_iso i, QuantumSl2.FPdim_pt_of_isBilimit k b hbil,
      show FPdim (𝟙_ R) = 1 from GrothendieckRing.perronEigenvalue_mk_unit_of_isFusion k,
      show FPdim (T.obj (x, y)) = 1 from
        GrothendieckRing.perronEigenvalue_mk_eq_one_of_tensor_iso_unit k φ]
    norm_num
  have h2 : FPdimCat k R = FPdimCat k (LocalMod E) * FPdim E := by
    refine FPdimCat_eq_mul_FPdim_of_surjective k F E (fun W => ?_) fun N hN => ?_
    · let l : (F.obj W ⟶ 𝟙_ (LocalMod E)) ≃ₗ[k] (W ⟶ E) :=
        { toFun := fun g => freeFunctorGen (𝟭 R) _ W ≫ g.1
          invFun := fun g => freeFunctorDesc (𝟭 R) _ (𝟙_ (LocalMod E)) g
          map_add' := fun g g' => Preadditive.comp_add ..
          map_smul' := fun r g => Linear.comp_smul ..
          left_inv := fun g => freeFunctor_hom_ext _ _ (freeFunctorGen_desc _ _ _ _)
          right_inv := fun g =>
            freeFunctorGen_desc (d := W) (𝟭 R) (fun _ => hc _) (𝟙_ (LocalMod E)) g }
      exact l.finrank_eq.symm
    · refine ⟨N.X, freeFunctorDesc (𝟭 R) _ N (𝟙 N.X), fun h0 => id_nonzero N ?_⟩
      have h1 := congrArg (fun g => freeFunctorGen (𝟭 R) _ N.X ≫ g.1) h0
      simp only [freeFunctorGen_desc, zero_val, comp_zero] at h1
      exact LocalMod.hom_ext h1
  rw [hT.FPdimCat_eq_mul, hdE] at h2
  linarith

omit [HasCoequalizers R] [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- For fermions `x` and `y` of order two the object `T (x, y)` is a boson, and `𝟙 ⊕ T (x, y)` is
a condensable algebra multiplied by an isomorphism on the second summand. -/
theorem exists_diagonalAlgebra [CharZero k] (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (t : x ⊗ x ≅ 𝟙_ D) (t' : y ⊗ y ≅ 𝟙_ D') (hx : (β_ x x).hom = (-1 : k) • 𝟙 (x ⊗ x))
    (hy : (β_ y y).hom = (-1 : k) • 𝟙 (y ⊗ y)) (hx0 : ∀ g : 𝟙_ D ⟶ x, g = 0) :
    ∃ (E : R) (_ : MonObj E) (_ : IsCommMonObj E), IsCondensable k E ∧
      ∃ (b : BinaryBicone (𝟙_ R) (T.obj (x, y))) (i : E ≅ b.pt), Nonempty b.IsBilimit ∧
        η[E] ≫ i.hom = b.inl ∧ ∃ φ : T.obj (x, y) ⊗ T.obj (x, y) ≅ 𝟙_ R,
          ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ μ[E] = φ.hom ≫ η[E] := by
  have hR : IsFusion k R := hT.isFusion
  have := hT.hasFiniteBiproducts
  let φ : T.obj (x, y) ⊗ T.obj (x, y) ≅ 𝟙_ R :=
    Functor.Monoidal.μIso T (x, y) (x, y) ≪≫ T.mapIso (Iso.prod t t') ≪≫
      (Functor.Monoidal.εIso T).symm
  have hβ : (β_ (T.obj (x, y)) (T.obj (x, y))).hom = 𝟙 _ := by
    have h1 := hb x x y y
    rw [hx, hy, hT.map_smul_id_smul_id, neg_mul_neg, _root_.one_mul, one_smul] at h1
    erw [Category.comp_id] at h1
    rw [← cancel_mono (Functor.LaxMonoidal.μ T (x, y) (x, y)), ← h1, Category.id_comp]
  have hU : ∀ g : 𝟙_ R ⟶ 𝟙_ R, ∃ c : k, g = c • 𝟙 _ := fun g => by
    obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k) (C := R)).2 g
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩
  have h1 : 𝟙 (𝟙_ R) ≠ 0 := by
    have := IsFusion.simple_unit k R
    exact id_nonzero _
  have hX : ∀ g : 𝟙_ R ⟶ T.obj (x, y), g = 0 := fun g => by
    rw [← cancel_epi (Functor.OplaxMonoidal.η T), comp_zero]
    exact hT.eq_zero_of_forall_left_eq_zero (X := 𝟙_ D) (Y := 𝟙_ D') hx0 _
  obtain ⟨E, hmon, hcomm, hE, b, i, hb', hη, hμ⟩ :=
    exists_isCondensable_of_boson k two_ne_zero _ φ hβ hU h1 hX
  exact ⟨E, hmon, hcomm, hE, b, i, hb', hη, φ, hμ⟩

end Presentation

end TensorCat
