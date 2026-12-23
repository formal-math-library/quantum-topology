import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Semisimple.FullImage
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.TensorCat.Deligne
import Canon.TensorCat.GaussSum
import Canon.TensorCat.ProdBraided
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Gauss sums of a Deligne product

Let `C` and `D` be pre-modular categories over an algebraically closed field `k`, with twists
`θ` and `θ'`, and let a monoidal functor `T : C × D ⥤ E` exhibit a braided category `E` with
duals as the Deligne product of `C` and `D` (`TensorCat.IsDeligneProduct`), compatibly with the
braidings (`TensorCat.IsProdBraided`) and with an automorphism `θE` of the identity functor of
`E`: `θE` at `T (X, Y)` is `T (θ_X, θ'_Y)`.  Then each Gauss sum of `E` is the product of the
corresponding Gauss sums of `C` and `D` (`TensorCat.gaussSum_eq_mul_of_isDeligneProduct`), and
the dimension of `E` is the product of the dimensions of `C` and `D`
(`TensorCat.premodularDim_eq_mul_of_isDeligneProduct`).

The proof has three parts.

* `T` is bilinear on morphisms.  Hence, for simple objects `X` and `Y` with scalar
  endomorphisms, `T (X, Y)` has scalar endomorphisms and is not zero, there are no non-zero
  morphisms between `T (X, Y)` and `T (X', Y')` unless `X ≅ X'` and `Y ≅ Y'`, and every object
  of `E` is a finite direct sum of such objects.  So the objects `T (a.out, b.out)` form a
  system of representatives of the simple objects of `E`
  (`TensorCat.IsDeligneProduct.homOrthogonal`, `TensorCat.IsDeligneProduct.nonempty_decomposition`).
* The twist of `T (X, Y)` is the product of the twists (`TensorCat.twistScalar_map_prod`).
* The trace of `T (f, g)` is the image under `T` of the pair of the traces of `f` and `g`
  (`TensorCat.ribbonTrace_map_prod`), computed with the dual `T (Xᘁ, Yᘁ)` of `T (X, Y)`; hence
  the dimension of `T (X, Y)` is the product of the dimensions
  (`TensorCat.ribbonScalarDim_map_prod`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open scoped TensorProduct

universe w v u₁ u₂ u₃

/-- Over a field, the tensor product of two non-zero vectors is not zero. -/
theorem TensorProduct.tmul_ne_zero_of_field {k : Type*} [Field k] {M N : Type*}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {x : M} {y : N} (hx : x ≠ 0)
    (hy : y ≠ 0) : x ⊗ₜ[k] y ≠ 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k M, φ x ≠ 0 := by
    by_contra hcon
    exact hx ((Module.forall_dual_apply_eq_zero_iff k x).mp (not_exists_not.mp hcon))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual k N, ψ y ≠ 0 := by
    by_contra hcon
    exact hy ((Module.forall_dual_apply_eq_zero_iff k y).mp (not_exists_not.mp hcon))
  intro h0
  have h1 : LinearMap.mul' k k (TensorProduct.map φ ψ (x ⊗ₜ[k] y)) = φ x * ψ y := by simp
  rw [h0, map_zero, map_zero] at h1
  exact mul_ne_zero hφ hψ h1.symm

namespace TensorCat

section Bilinear

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

namespace IsDeligneProduct

/-- A functor exhibiting a Deligne product is bilinear on morphisms. -/
theorem exists_bilinear (h : IsDeligneProduct k T) (X X' : C) (Y Y' : D) :
    ∃ B : (X ⟶ X') →ₗ[k] (Y ⟶ Y') →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
      ∀ f g, B f g = T.map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact ⟨(TensorProduct.mk k _ _).compr₂ e.toLinearMap, fun f g => he f g⟩

/-- A functor exhibiting a Deligne product is additive in each variable. -/
theorem map_sum_sum (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (f : ι → (X ⟶ X')) (g : κ → (Y ⟶ Y')) :
    T.map (Prod.mkHom (∑ i ∈ s, f i) (∑ j ∈ t, g j)) =
      ∑ i ∈ s, ∑ j ∈ t, T.map (Prod.mkHom (f i) (g j)) := by
  obtain ⟨B, hB⟩ := h.exists_bilinear X X' Y Y'
  simp only [← hB, map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- A functor exhibiting a Deligne product is linear in each variable. -/
theorem map_smul_smul (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} (a b : k)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (a • f) (b • g)) = (a * b) • T.map (Prod.mkHom f g) := by
  obtain ⟨B, hB⟩ := h.exists_bilinear X X' Y Y'
  simp only [← hB, map_smul, LinearMap.smul_apply, smul_smul, mul_comm b a]

/-- The image of a pair of scalar multiples of identities is a scalar multiple of the
identity. -/
theorem map_smul_id_smul_id (h : IsDeligneProduct k T) (a b : k) (X : C) (Y : D) :
    T.map (Prod.mkHom (a • 𝟙 X) (b • 𝟙 Y)) = (a * b) • 𝟙 (T.obj (X, Y)) := by
  rw [h.map_smul_smul]
  exact congrArg _ (T.map_id (X, Y))

/-- If all endomorphisms of `X` and of `Y` are scalar multiples of the identity, so are all
endomorphisms of `T (X, Y)`. -/
theorem exists_eq_smul_id (h : IsDeligneProduct k T) {X : C} {Y : D}
    (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (hY : ∀ g : Y ⟶ Y, ∃ c : k, g = c • 𝟙 Y)
    (φ : T.obj (X, Y) ⟶ T.obj (X, Y)) : ∃ c : k, φ = c • 𝟙 (T.obj (X, Y)) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul f g =>
    obtain ⟨a, rfl⟩ := hX f
    obtain ⟨b, rfl⟩ := hY g
    exact ⟨a * b, by rw [he, h.map_smul_id_smul_id]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩

/-- If there is no non-zero morphism from `X` to `X'`, there is none from `T (X, Y)` to
`T (X', Y')`. -/
theorem eq_zero_of_left (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (hX : ∀ f : X ⟶ X', f = 0) (φ : T.obj (X, Y) ⟶ T.obj (X', Y')) : φ = 0 := by
  obtain ⟨e, -⟩ := h.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero e
  | tmul f g => rw [hX f, TensorProduct.zero_tmul, map_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- If there is no non-zero morphism from `Y` to `Y'`, there is none from `T (X, Y)` to
`T (X', Y')`. -/
theorem eq_zero_of_right (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (hY : ∀ g : Y ⟶ Y', g = 0) (φ : T.obj (X, Y) ⟶ T.obj (X', Y')) : φ = 0 := by
  obtain ⟨e, -⟩ := h.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero e
  | tmul f g => rw [hY g, TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- If `X` and `Y` are not zero, `T (X, Y)` is not zero. -/
theorem id_ne_zero (h : IsDeligneProduct k T) {X : C} {Y : D} (hX : 𝟙 X ≠ 0) (hY : 𝟙 Y ≠ 0) :
    𝟙 (T.obj (X, Y)) ≠ 0 := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y
  intro h0
  have h1 : e (𝟙 X ⊗ₜ[k] 𝟙 Y) = 0 := (he _ _).trans ((T.map_id (X, Y)).trans h0)
  exact TensorProduct.tmul_ne_zero_of_field hX hY (e.map_eq_zero_iff.mp h1)

variable {I J : Type*} {X : I → C} {Y : J → D}

/-- The objects `T (X i, Y j)` of two Hom-orthogonal families form a Hom-orthogonal family. -/
theorem homOrthogonal (h : IsDeligneProduct k T) (oX : HomOrthogonal X) (oY : HomOrthogonal Y) :
    HomOrthogonal fun p : I × J => T.obj (X p.1, Y p.2) := by
  intro p q hpq
  have key : ∀ φ : T.obj (X p.1, Y p.2) ⟶ T.obj (X q.1, Y q.2), φ = 0 := by
    intro φ
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      exact h.eq_zero_of_right (oY.eq_zero h2) φ
    · exact h.eq_zero_of_left (oX.eq_zero h1) φ
  exact ⟨fun f g => by rw [key f, key g]⟩

/-- If every object of `C` is a finite direct sum of members of the family `X`, and every
object of `D` one of members of `Y`, both families being Hom-orthogonal with scalar
endomorphisms, then every object of the Deligne product is a finite direct sum of objects
`T (X i, Y j)`. -/
theorem nonempty_decomposition (h : IsDeligneProduct k T) (oX : HomOrthogonal X)
    (oY : HomOrthogonal Y) (hX : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hY : ∀ j (g : Y j ⟶ Y j), ∃ c : k, g = c • 𝟙 (Y j))
    (dX : ∀ A : C, Nonempty (Decomposition X A)) (dY : ∀ B : D, Nonempty (Decomposition Y B))
    (Z : E) : Nonempty (Decomposition (fun p : I × J => T.obj (X p.1, Y p.2)) Z) := by
  obtain ⟨n, A, B, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_biproduct Z
  let DA := fun i => (dX (A i)).some
  let DB := fun i => (dY (B i)).some
  refine Decomposition.nonempty_of_sum_comp_eq_id (h.homOrthogonal oX oY)
    (fun p => h.exists_eq_smul_id (hX p.1) (hY p.2))
    (T := Σ i : Fin n, Fin (DA i).n × Fin (DB i).n)
    (fun t => ((DA t.1).idx t.2.1, (DB t.1).idx t.2.2))
    (fun t => e.inv ≫ b.π t.1 ≫ T.map (Prod.mkHom ((DA t.1).π t.2.1) ((DB t.1).π t.2.2)))
    (fun t => T.map (Prod.mkHom ((DA t.1).ι t.2.1) ((DB t.1).ι t.2.2)) ≫ b.ι t.1 ≫ e.hom) ?_
  have key : ∀ i, ∑ t : Fin (DA i).n × Fin (DB i).n,
      (e.inv ≫ b.π i ≫ T.map (Prod.mkHom ((DA i).π t.1) ((DB i).π t.2))) ≫
        T.map (Prod.mkHom ((DA i).ι t.1) ((DB i).ι t.2)) ≫ b.ι i ≫ e.hom =
      e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom := by
    intro i
    have h1 := h.map_sum_sum (T := T) Finset.univ Finset.univ
      (fun j => (DA i).π j ≫ (DA i).ι j) (fun l => (DB i).π l ≫ (DB i).ι l)
    rw [(DA i).total, (DB i).total] at h1
    replace h1 := (T.map_id (A i, B i)).symm.trans h1
    rw [Fintype.sum_prod_type]
    calc _ = e.inv ≫ b.π i ≫ (∑ j, ∑ l, T.map (Prod.mkHom ((DA i).π j ≫ (DA i).ι j)
          ((DB i).π l ≫ (DB i).ι l))) ≫ b.ι i ≫ e.hom := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [← T.map_comp_assoc]
          rfl
      _ = _ := by rw [← h1, Category.id_comp, Category.assoc]
  rw [Fintype.sum_sigma, Finset.sum_congr rfl fun i _ => key i, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]

end IsDeligneProduct

end Bilinear

section ProdPairing

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]

/-- The componentwise exact pairing in a product of monoidal categories. -/
@[reducible]
def prodExactPairing (X X' : C) (Y Y' : D) [ExactPairing X X'] [ExactPairing Y Y'] :
    ExactPairing (C := C × D) (X, Y) (X', Y') where
  coevaluation' := Prod.mkHom (η_ X X') (η_ Y Y')
  evaluation' := Prod.mkHom (ε_ X X') (ε_ Y Y')
  coevaluation_evaluation' :=
    Prod.ext (ExactPairing.coevaluation_evaluation X X') (ExactPairing.coevaluation_evaluation Y Y')
  evaluation_coevaluation' :=
    Prod.ext (ExactPairing.evaluation_coevaluation X X') (ExactPairing.evaluation_coevaluation Y Y')

end ProdPairing

section Trace

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E]

/-- Let `T : C × D ⥤ E` be a monoidal functor that is braided for the direct product braiding
and carries the pair of automorphisms `θ`, `θ'` of the identity functors to `θE`.  Then the
trace of `T (f, g)` with respect to `θE` is the image under `T` of the pair of the traces of
`f` and `g`, transported along the unit isomorphism of `T`. -/
theorem ribbonTrace_map_prod (T : C × D ⥤ E) [T.Monoidal] (hT : IsProdBraided T)
    (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) (θE : 𝟭 E ≅ 𝟭 E)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)))
    {X : C} {Y : D} (f : X ⟶ X) (g : Y ⟶ Y) :
    ribbonTrace θE (T.map (Prod.mkHom f g)) =
      ε T ≫ T.map (Prod.mkHom (ribbonTrace θ f) (ribbonTrace θ' g)) ≫ η T := by
  let _ : ExactPairing (C := C × D) (X, Y) ((Xᘁ : C), (Yᘁ : D)) :=
    prodExactPairing X (Xᘁ : C) Y (Yᘁ : D)
  let _ : ExactPairing (T.obj (X, Y)) (T.obj ((Xᘁ : C), (Yᘁ : D))) :=
    Functor.Monoidal.mapExactPairing T (X, Y) ((Xᘁ : C), (Yᘁ : D))
  rw [ribbonTrace_eq_of_exactPairing θE (T.obj (X, Y)) (T.obj ((Xᘁ : C), (Yᘁ : D)))
      (T.map (Prod.mkHom f g)),
    ribbonTrace_eq_of_exactPairing θ X (Xᘁ : C) f,
    ribbonTrace_eq_of_exactPairing θ' Y (Yᘁ : D) g]
  change (ε T ≫ T.map (Prod.mkHom (η_ X (Xᘁ : C)) (η_ Y (Yᘁ : D))) ≫
        δ T (X, Y) ((Xᘁ : C), (Yᘁ : D))) ≫
      (T.map (Prod.mkHom f g) ≫ θE.hom.app (T.obj (X, Y))) ▷ T.obj ((Xᘁ : C), (Yᘁ : D)) ≫
      (β_ (T.obj (X, Y)) (T.obj ((Xᘁ : C), (Yᘁ : D)))).hom ≫
      (μ T ((Xᘁ : C), (Yᘁ : D)) (X, Y) ≫
        T.map (Prod.mkHom (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : D))) ≫ η T) = _
  have hb := hT X (Xᘁ : C) Y (Yᘁ : D)
  rw [hθ X Y, ← T.map_comp]
  simp only [Category.assoc]
  rw [δ_natural_left_assoc, ← reassoc_of% hb]
  dsimp only [Functor.id_obj]
  rw [Functor.Monoidal.δ_μ_assoc]
  simp only [← T.map_comp_assoc]
  rfl

end Trace

section Scalar

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] in
/-- The twist of `T (X, Y)` is the product of the twists of `X` and `Y`, for objects `X` and
`Y` whose endomorphism rings are the ground field. -/
theorem twistScalar_map_prod (hT : IsDeligneProduct k T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)))
    {X : C} {Y : D} (hX : Function.Bijective (algebraMap k (End X)))
    (hY : Function.Bijective (algebraMap k (End Y))) :
    twistScalar k θE (T.obj (X, Y)) = twistScalar k θ X * twistScalar k θ' Y := by
  have h1 : θE.hom.app (T.obj (X, Y)) =
      (twistScalar k θ X * twistScalar k θ' Y) • 𝟙 (T.obj (X, Y)) := by
    rw [hθ, ← hT.map_smul_id_smul_id, twistScalar_smul_id k θ hX, twistScalar_smul_id k θ' hY]
  change endScalar k (θE.hom.app (T.obj (X, Y))) = _
  rw [h1]
  exact endScalar_smul_id k (hT.id_ne_zero (id_ne_zero_of_bijective_algebraMap hX)
    (id_ne_zero_of_bijective_algebraMap hY)) _

/-- The dimension of `T (X, Y)` is the product of the dimensions of `X` and `Y`, when the
endomorphism rings of the unit objects of `C` and `D` are the ground field. -/
theorem ribbonScalarDim_map_prod [T.Monoidal] (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)))
    (hC : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hD : Function.Bijective (algebraMap k (End (𝟙_ D)))) (X : C) (Y : D) :
    ribbonScalarDim k θE (T.obj (X, Y)) = ribbonScalarDim k θ X * ribbonScalarDim k θ' Y := by
  have hne : 𝟙 (𝟙_ E) ≠ 0 := by
    intro h0
    have h1 : 𝟙 (T.obj (𝟙_ (C × D))) = 0 := by
      rw [← Functor.Monoidal.η_ε T, ← Category.id_comp (ε T), h0, zero_comp, comp_zero]
    exact hT.id_ne_zero (id_ne_zero_of_bijective_algebraMap hC)
      (id_ne_zero_of_bijective_algebraMap hD) h1
  have h1 : ribbonDim θE (T.obj (X, Y)) =
      (ribbonScalarDim k θ X * ribbonScalarDim k θ' Y) • 𝟙 (𝟙_ E) := by
    have h2 := ribbonTrace_map_prod T hb θ θ' θE hθ (𝟙 X) (𝟙 Y)
    rw [show T.map (Prod.mkHom (𝟙 X) (𝟙 Y)) = 𝟙 (T.obj (X, Y)) from T.map_id (X, Y)] at h2
    have hx : ribbonTrace θ (𝟙 X) = ribbonScalarDim k θ X • 𝟙 (𝟙_ C) :=
      (endScalar_smul_id_eq hC _).symm
    have hy : ribbonTrace θ' (𝟙 Y) = ribbonScalarDim k θ' Y • 𝟙 (𝟙_ D) :=
      (endScalar_smul_id_eq hD _).symm
    unfold ribbonDim
    rw [h2, hx, hy, hT.map_smul_id_smul_id, Linear.smul_comp, Linear.comp_smul]
    exact congrArg _ ((congrArg (ε T ≫ ·) (Category.id_comp (η T))).trans
      (Functor.Monoidal.ε_η T))
  unfold ribbonScalarDim
  rw [h1]
  exact endScalar_smul_id k hne _

end Scalar

section GaussSum

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

/-- **Simple objects of a Deligne product.**  Let a monoidal functor `T : C × D ⥤ E` exhibit `E`
as the Deligne product of two braided fusion categories `C` and `D` over an algebraically closed
field, compatibly with the braidings and with automorphisms `θ`, `θ'`, `θE` of the identity
functors.  Then a sum over the classes of simple objects of `E` of a function of the twist and
the dimension is the double sum, over the classes of simple objects of `C` and `D`, of the
function of the products of the twists and of the dimensions. -/
theorem finsum_twistScalar_ribbonScalarDim_eq_sum_of_isDeligneProduct {M : Type*}
    [AddCommMonoid M] [IsFusion k C] [IsFusion k D] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass D)] (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)))
    (F : k → k → M) :
    ∑ᶠ e : SimpleClass E, F (twistScalar k θE e.out) (ribbonScalarDim k θE e.out) =
      ∑ a : SimpleClass C, ∑ b : SimpleClass D,
        F (twistScalar k θ a.out * twistScalar k θ' b.out)
          (ribbonScalarDim k θ a.out * ribbonScalarDim k θ' b.out) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have oC : HomOrthogonal (fun a : SimpleClass C => a.out) := SimpleClass.homOrthogonal_out
  have oD : HomOrthogonal (fun a : SimpleClass D => a.out) := SimpleClass.homOrthogonal_out
  have sC : ∀ (a : SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have sD : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have o : HomOrthogonal S := hT.homOrthogonal oC oD
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id (sC p.1) (sD p.2)
  have hdec : ∀ Z : E, Nonempty (Decomposition S Z) :=
    hT.nonempty_decomposition oC oD sC sD (nonempty_decomposition_out k)
      (nonempty_decomposition_out k)
  have hne : ∀ p, 𝟙 (S p) ≠ 0 := fun p => hT.id_ne_zero (id_nonzero _) (id_nonzero _)
  have : ∀ p, Simple (S p) := fun p => simple_of_forall_decomposition o hs hdec p (hne p)
  have hinj : ∀ p q, Nonempty (S p ≅ S q) → p = q := by
    rintro p q ⟨e⟩
    by_contra hpq
    exact (isEmpty_iso_of_homOrthogonal o hpq (hne p)).false e
  have hsurj : ∀ Z : E, Simple Z → ∃ p, Nonempty (Z ≅ S p) := by
    intro Z hZ
    obtain ⟨DZ⟩ := hdec Z
    obtain ⟨p, ⟨e⟩⟩ := exists_iso_of_simple DZ
    exact ⟨p, ⟨e.symm⟩⟩
  have htw : ∀ p : SimpleClass C × SimpleClass D,
      twistScalar k θE (S p) = twistScalar k θ p.1.out * twistScalar k θ' p.2.out := fun p =>
    twistScalar_map_prod hT hθ (IsLocallyFinite.bijective_algebraMap_end k p.1.out)
      (IsLocallyFinite.bijective_algebraMap_end k p.2.out)
  have hdim : ∀ p : SimpleClass C × SimpleClass D,
      ribbonScalarDim k θE (S p) =
        ribbonScalarDim k θ p.1.out * ribbonScalarDim k θ' p.2.out := fun p =>
    ribbonScalarDim_map_prod hT hb hθ IsTensor.unit_end IsTensor.unit_end p.1.out p.2.out
  rw [finsum_twistScalar_ribbonScalarDim_eq_sum_of_complete k S hinj hsurj θE F,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [htw (a, b), hdim (a, b)]

/-- **Gauss sums of a Deligne product.**  Let `C`, `D` and `E` be pre-modular categories over an
algebraically closed field, with twists `θ`, `θ'` and `θE`, and let a monoidal functor
`T : C × D ⥤ E` exhibit `E` as the Deligne product of `C` and `D`, compatibly with the
braidings and with the twists.  Then each Gauss sum of `E` is the product of the corresponding
Gauss sums of `C` and `D`. -/
theorem gaussSum_eq_mul_of_isDeligneProduct (hC : IsPremodular k θ) (hD : IsPremodular k θ')
    (hE : IsPremodular k θE) (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)))
    (ε : ℤˣ) : gaussSum k θE ε = gaussSum k θ ε * gaussSum k θ' ε := by
  have := hC.1
  have := hD.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite (SimpleClass D)
  rw [gaussSum, gaussSum, gaussSum, if_pos hC, if_pos hD, if_pos hE]
  unfold gaussSumAux
  rw [finsum_twistScalar_ribbonScalarDim_eq_sum_of_isDeligneProduct hT hb hθ
      (fun t d => t ^ (ε : ℤ) * d ^ 2),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_zpow, mul_pow]
  ring

/-- **The dimension of a Deligne product.**  Under the hypotheses of
`TensorCat.gaussSum_eq_mul_of_isDeligneProduct`, the dimension of `E`, the sum of the squares of
the dimensions of its simple objects, is the product of the dimensions of `C` and `D`. -/
theorem premodularDim_eq_mul_of_isDeligneProduct (hC : IsPremodular k θ)
    (hD : IsPremodular k θ') (hE : IsPremodular k θE) (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))) :
    premodularDim k θE = premodularDim k θ * premodularDim k θ' := by
  have := hC.1
  have := hD.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite (SimpleClass D)
  rw [hC.premodularDim_eq, hD.premodularDim_eq, hE.premodularDim_eq]
  unfold premodularDimAux
  rw [finsum_twistScalar_ribbonScalarDim_eq_sum_of_isDeligneProduct hT hb hθ
      (fun _ d => d ^ 2),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_pow _ _ _

end GaussSum

end TensorCat
