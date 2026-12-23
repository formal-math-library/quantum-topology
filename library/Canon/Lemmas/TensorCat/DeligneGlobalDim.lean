/-
The global dimension of a Deligne product of fusion categories is the product of the global
dimensions.
-/
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim

/-!
# The global dimension of a Deligne product

Let `C`, `D` and `E` be fusion categories over an algebraically closed field `k`, and let a
monoidal functor `T : C × D ⥤ E` exhibit `E` as the Deligne product of `C` and `D`
(`TensorCat.IsDeligneProduct`).  No pivotal structure and no braiding is used.

* `TensorCat.leftTrace_map_prod`, `TensorCat.rightTrace_map_prod`: the traces of `T (f, g)`
  with respect to the two-sided dual `T (X', Y')` of `T (X, Y)` are the images under `T` of
  the pairs of the traces of `f` and `g`.
* `TensorCat.globalDim_eq_mul_of_isDeligneProduct`: the global dimension of `E` is the product
  of the global dimensions of `C` and `D`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u₁ u₂ u₃

namespace TensorCat

section Trace

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E]

/-- The left trace of `T (f, g)`, with respect to the images under the monoidal functor `T`
of the componentwise pairings of `(X, Y)` and `(X', Y')`, is the image under `T` of the pair
of the left traces of `f` and `g`, between the unit comparisons of `T`. -/
theorem leftTrace_map_prod (T : C × D ⥤ E) [T.Monoidal] (X X' : C) (Y Y' : D)
    [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y'] [ExactPairing Y' Y]
    (f : X ⟶ X) (g : Y ⟶ Y) :
    @Pivotal.leftTrace E _ _ (T.obj (X, Y)) (T.obj (X', Y'))
        (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ T _ (X, Y) (X', Y')
          (prodExactPairing X X' Y Y'))
        (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ T _ (X', Y') (X, Y)
          (prodExactPairing X' X Y' Y))
        (T.map (Prod.mkHom f g)) =
      ε T ≫ T.map (Prod.mkHom (Pivotal.leftTrace X X' f) (Pivotal.leftTrace Y Y' g)) ≫ η T := by
  let _ : ExactPairing (C := C × D) (X, Y) (X', Y') := prodExactPairing X X' Y Y'
  let _ : ExactPairing (C := C × D) (X', Y') (X, Y) := prodExactPairing X' X Y' Y
  exact Functor.Monoidal.leftTrace_map T (X, Y) (X', Y') (Prod.mkHom f g)

/-- The right trace of `T (f, g)`, with respect to the images under the monoidal functor `T`
of the componentwise pairings of `(X, Y)` and `(X', Y')`, is the image under `T` of the pair
of the right traces of `f` and `g`, between the unit comparisons of `T`. -/
theorem rightTrace_map_prod (T : C × D ⥤ E) [T.Monoidal] (X X' : C) (Y Y' : D)
    [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y'] [ExactPairing Y' Y]
    (f : X ⟶ X) (g : Y ⟶ Y) :
    @Pivotal.rightTrace E _ _ (T.obj (X, Y)) (T.obj (X', Y'))
        (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ T _ (X, Y) (X', Y')
          (prodExactPairing X X' Y Y'))
        (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ T _ (X', Y') (X, Y)
          (prodExactPairing X' X Y' Y))
        (T.map (Prod.mkHom f g)) =
      ε T ≫ T.map (Prod.mkHom (Pivotal.rightTrace X X' f) (Pivotal.rightTrace Y Y' g)) ≫
        η T := by
  let _ : ExactPairing (C := C × D) (X, Y) (X', Y') := prodExactPairing X X' Y Y'
  let _ : ExactPairing (C := C × D) (X', Y') (X, Y) := prodExactPairing X' X Y' Y
  exact Functor.Monoidal.rightTrace_map T (X, Y) (X', Y') (Prod.mkHom f g)

end Trace

section GlobalDim

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

/-- **The global dimension of a Deligne product.**  Let `C`, `D` and `E` be fusion categories
over an algebraically closed field, and let a monoidal functor `T : C × D ⥤ E` exhibit `E` as
the Deligne product of `C` and `D`.  Then the global dimension of `E` is the product of the
global dimensions of `C` and `D`: the simple objects of `E` are the images `T (X, Y)` of the
pairs of simple objects, and the squared norm of `T (X, Y)` is the product of the squared
norms of `X` and `Y`. -/
theorem globalDim_eq_mul_of_isDeligneProduct [IsFusion k C] [IsFusion k D] [IsFusion k E]
    (hT : IsDeligneProduct k T) : globalDim k E = globalDim k C * globalDim k D := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite (SimpleClass D)
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have hunitC : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have hunitD : Function.Bijective (algebraMap k (End (𝟙_ D))) := IsTensor.unit_end
  have oC : HomOrthogonal (fun a : SimpleClass C => a.out) := SimpleClass.homOrthogonal_out
  have oD : HomOrthogonal (fun a : SimpleClass D => a.out) := SimpleClass.homOrthogonal_out
  have sC : ∀ (a : SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have sD : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  -- the simple objects of the product
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have o : HomOrthogonal S := hT.homOrthogonal oC oD
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id (sC p.1) (sD p.2)
  have hdec : ∀ Z : E, Nonempty (Decomposition S Z) :=
    hT.nonempty_decomposition oC oD sC sD (nonempty_decomposition_out k) (nonempty_decomposition_out k)
  have hne : ∀ p, 𝟙 (S p) ≠ 0 := fun p => hT.id_ne_zero (id_nonzero _) (id_nonzero _)
  have hsimple : ∀ p, Simple (S p) := fun p => simple_of_forall_decomposition o hs hdec p (hne p)
  have hinj : ∀ p q, Nonempty (S p ≅ S q) → p = q := by
    rintro p q ⟨e⟩
    by_contra hpq
    exact (isEmpty_iso_of_homOrthogonal o hpq (hne p)).false e
  have hsurj : ∀ Z : E, Simple Z → ∃ p, Nonempty (Z ≅ S p) := by
    intro Z hZ
    obtain ⟨DZ⟩ := hdec Z
    obtain ⟨p, ⟨e⟩⟩ := exists_iso_of_simple DZ
    exact ⟨p, ⟨e.symm⟩⟩
  -- two-sided duals of the simple objects of the factors, and their traces
  let ψC : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.out).some
  let ψD : ∀ b : SimpleClass D, b.out ≅ ((b.outᘁ : D)ᘁ : D) := fun b =>
    (nonempty_iso_rightDual_rightDual k b.out).some
  let pC : ∀ a : SimpleClass C, ExactPairing (a.outᘁ : C) a.out := fun a =>
    exactPairingCongrRight (ψC a)
  let pD : ∀ b : SimpleClass D, ExactPairing (b.outᘁ : D) b.out := fun b =>
    exactPairingCongrRight (ψD b)
  let lC : SimpleClass C → k := fun a =>
    endScalar k (Pivotal.leftTrace a.out (a.outᘁ : C) (𝟙 a.out))
  let rC : SimpleClass C → k := fun a =>
    endScalar k (Pivotal.rightTrace a.out (a.outᘁ : C) (𝟙 a.out))
  let lD : SimpleClass D → k := fun b =>
    endScalar k (Pivotal.leftTrace b.out (b.outᘁ : D) (𝟙 b.out))
  let rD : SimpleClass D → k := fun b =>
    endScalar k (Pivotal.rightTrace b.out (b.outᘁ : D) (𝟙 b.out))
  have hlC : ∀ a : SimpleClass C,
      Pivotal.leftTrace a.out (a.outᘁ : C) (𝟙 a.out) = lC a • 𝟙 (𝟙_ C) := fun a =>
    (endScalar_smul_id_eq hunitC _).symm
  have hrC : ∀ a : SimpleClass C,
      Pivotal.rightTrace a.out (a.outᘁ : C) (𝟙 a.out) = rC a • 𝟙 (𝟙_ C) := fun a =>
    (endScalar_smul_id_eq hunitC _).symm
  have hlD : ∀ b : SimpleClass D,
      Pivotal.leftTrace b.out (b.outᘁ : D) (𝟙 b.out) = lD b • 𝟙 (𝟙_ D) := fun b =>
    (endScalar_smul_id_eq hunitD _).symm
  have hrD : ∀ b : SimpleClass D,
      Pivotal.rightTrace b.out (b.outᘁ : D) (𝟙 b.out) = rD b • 𝟙 (𝟙_ D) := fun b =>
    (endScalar_smul_id_eq hunitD _).symm
  have hC : globalDim k C = ∑ a, lC a * rC a :=
    @globalDim_eq_sum_of_complete k _ _ C _ _ _ _ _ _ (SimpleClass C) _ (fun a => a.out)
      (fun a => (a.outᘁ : C)) (fun _ => inferInstance) (fun _ => inferInstance) pC
      (fun a b h => SimpleClass.eq_of_nonempty_out_iso h)
      (fun X hX => SimpleClass.exists_nonempty_iso_out X hX) _ _ hlC hrC
  have hD : globalDim k D = ∑ b, lD b * rD b :=
    @globalDim_eq_sum_of_complete k _ _ D _ _ _ _ _ _ (SimpleClass D) _ (fun b => b.out)
      (fun b => (b.outᘁ : D)) (fun _ => inferInstance) (fun _ => inferInstance) pD
      (fun a b h => SimpleClass.eq_of_nonempty_out_iso h)
      (fun X hX => SimpleClass.exists_nonempty_iso_out X hX) _ _ hlD hrD
  -- the two-sided duals of the simple objects of the product, and their traces
  let S' : SimpleClass C × SimpleClass D → E := fun p =>
    T.obj ((p.1.outᘁ : C), (p.2.outᘁ : D))
  let pE : ∀ p, ExactPairing (S p) (S' p) := fun p =>
    @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ T _ (p.1.out, p.2.out)
      ((p.1.outᘁ : C), (p.2.outᘁ : D))
      (prodExactPairing p.1.out (p.1.outᘁ : C) p.2.out (p.2.outᘁ : D))
  let pE' : ∀ p, ExactPairing (S' p) (S p) := fun p =>
    @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ T _ ((p.1.outᘁ : C), (p.2.outᘁ : D))
      (p.1.out, p.2.out)
      (prodExactPairing (p.1.outᘁ : C) p.1.out (p.2.outᘁ : D) p.2.out)
  have hunit : ε T ≫ 𝟙 (T.obj (𝟙_ C, 𝟙_ D)) ≫ η T = 𝟙 (𝟙_ E) :=
    (congrArg (ε T ≫ ·) (Category.id_comp (η T))).trans (Functor.Monoidal.ε_η T)
  have hlE : ∀ p, Pivotal.leftTrace (S p) (S' p) (𝟙 (S p)) =
      (lC p.1 * lD p.2) • 𝟙 (𝟙_ E) := fun p => by
    have h2 := leftTrace_map_prod T p.1.out (p.1.outᘁ : C) p.2.out (p.2.outᘁ : D)
      (𝟙 p.1.out) (𝟙 p.2.out)
    rw [show T.map (Prod.mkHom (𝟙 p.1.out) (𝟙 p.2.out)) = 𝟙 (T.obj (p.1.out, p.2.out)) from
      T.map_id (p.1.out, p.2.out)] at h2
    refine h2.trans ?_
    rw [hlC, hlD, hT.map_smul_id_smul_id, Linear.smul_comp, Linear.comp_smul]
    exact congrArg _ hunit
  have hrE : ∀ p, Pivotal.rightTrace (S p) (S' p) (𝟙 (S p)) =
      (rC p.1 * rD p.2) • 𝟙 (𝟙_ E) := fun p => by
    have h2 := rightTrace_map_prod T p.1.out (p.1.outᘁ : C) p.2.out (p.2.outᘁ : D)
      (𝟙 p.1.out) (𝟙 p.2.out)
    rw [show T.map (Prod.mkHom (𝟙 p.1.out) (𝟙 p.2.out)) = 𝟙 (T.obj (p.1.out, p.2.out)) from
      T.map_id (p.1.out, p.2.out)] at h2
    refine h2.trans ?_
    rw [hrC, hrD, hT.map_smul_id_smul_id, Linear.smul_comp, Linear.comp_smul]
    exact congrArg _ hunit
  rw [@globalDim_eq_sum_of_complete k _ _ E _ _ _ _ _ _ (SimpleClass C × SimpleClass D) _ S S'
      hsimple pE pE' hinj hsurj _ _ hlE hrE, hC, hD, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end GlobalDim

end TensorCat
