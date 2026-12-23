import Canon.DerivedGeometry.DG.ModuleFamily.Total
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScaledSets

/-!
# Tuples of modules with scalars at their positions

A scalar at each position of a tuple of modules multiplies the members of the tuple.  As maps of
tuples are multilinear, this commutes with them when scalars are multiplied along the fibres of the
map of positions.

## Main definitions and results

* `DerivedGeometry.MultilinearMap.map_scalars`: multilinear maps on multiples.
* `SatakeTheory.scaleTuple M c`: the multiples of the members of a tuple.
* `SatakeTheory.scaleTuple_comp`: they commute with maps of tuples.
* `SatakeTheory.scaleHom X c`: the multiples of the members of a semifree tuple and its levels.
-/

universe u v

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry
open DerivedGeometry.Koszul (fibre crossing crossing_eq_zero before)

noncomputable section

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

/-- Scalars of the ground ring have degree zero. -/
theorem DGAlgCat.algebraMap_mem (A : DGAlgCat.{u} k) (c : k) :
    algebraMap k A.carrier c ∈ A.deg 0 :=
  SetLike.algebraMap_mem_graded A.deg c

/-- Scalars of the ground ring are cycles. -/
theorem DGAlgCat.d_algebraMap (A : DGAlgCat.{u} k) (c : k) :
    A.d (algebraMap k A.carrier c) = 0 := by
  have h : A.d 1 = 0 := by
    simpa only [mul_one, Int.negOnePow_zero, Units.val_one, one_mul, one_smul, left_eq_add]
      using A.d_mul (1 : A.carrier) SetLike.GradedOne.one_mem
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

/-- Multiplication by a scalar of the ground ring commutes with the differential. -/
theorem DGModule.d_algebraMap_smul (M : DGModule A) (c : k) (x : M.carrier) :
    M.d (algebraMap k A.carrier c • x) = algebraMap k A.carrier c • M.d x := by
  rw [M.d_smul x (A.algebraMap_mem c), A.d_algebraMap, zero_smul, zero_add, Int.negOnePow_zero,
    Units.val_one, one_smul]

/-- Base change keeps multiples by scalars of the ground ring. -/
theorem SemifreeModule.baseChangeMap_algebraMap_smul {C : DGAlgCat.{u} k} (M : SemifreeModule A)
    (φ : A ⟶ B) (ψ : A ⟶ C) (χ : B ⟶ C) (c : k) (x : (M.baseChange φ).toDGModule.carrier) :
    M.baseChangeMap φ ψ χ (algebraMap k B.carrier c • x) =
      algebraMap k C.carrier c • M.baseChangeMap φ ψ χ x := by
  rw [M.baseChangeMap_smul, AlgHom.commutes]

/-- **A multilinear map multiplies by the product of the scalars at its inputs.** -/
theorem MultilinearMap.map_scalars {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A}
    {S : Finset (Fin p)} {N : DGModule B} (f : MultilinearMap φ M S N) (c : Fin p → k)
    (x y : ∀ a, (M a).Homog) (h : ∀ a ∈ S, (y a).degree = (x a).degree ∧
      (y a).val = algebraMap k A.carrier (c a) • (x a).val) :
    f.toFun y = algebraMap k B.carrier (∏ a ∈ S, c a) • f.toFun x := by
  classical
  suffices H : ∀ U : Finset (Fin p), U ⊆ S → f.toFun (fun a => if a ∈ U then y a else x a) =
      algebraMap k B.carrier (∏ a ∈ U, c a) • f.toFun x by
    rw [← H S subset_rfl]
    exact f.congr' fun a ha => (if_pos ha).symm
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp
  | insert a U ha ih =>
    intro hU
    rw [Finset.insert_subset_iff] at hU
    have hy := h a hU.1
    let z : ∀ b, (M b).Homog := fun b => if b ∈ U then y b else x b
    have hza : z a = x a := if_neg ha
    have e1 : (fun b => if b ∈ insert a U then y b else x b) =
        DGModule.slot z a ((z a).smul _ (A.algebraMap_mem (c a))) := by
      funext b
      rcases eq_or_ne b a with rfl | hb
      · rw [if_pos (Finset.mem_insert_self _ _)]
        simp [DGModule.Homog.ext_iff, hy.1, hy.2, hza]
      · simp [hb, z]
    rw [e1, f.map_smul' hU.1, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul,
      AlgHom.commutes, Finset.prod_insert ha, map_mul, mul_smul]
    exact congrArg _ (ih hU.2)

/-- Multiplication by a scalar of the ground ring, as a map with one input. -/
def MultilinearMap.scalar {p : ℕ} (M : Fin p → DGModule A) (a : Fin p) {S : Finset (Fin p)}
    (hS : S = {a}) (c : k) : MultilinearMap (𝟙 A) M S (M a) :=
  .ofSemilinear (𝟙 A) M a hS (M a)
    (DistribSMul.toAddMonoidHom (M a).carrier (algebraMap k A.carrier c))
    (fun {m _} h => zero_add m ▸ (M a).smul_mem (A.algebraMap_mem c) h)
    (fun r u => by
      change algebraMap k A.carrier c • r • u = r • algebraMap k A.carrier c • u
      rw [smul_smul, smul_smul, Algebra.commutes])
    (fun u => ((M a).d_algebraMap_smul c u).symm)

end DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [CommRing k]

section Tuples

variable (M : ModuleTuple.{u} k) {N : ModuleTuple.{u} k}

/-- Multiples of the members of a tuple. -/
def scaleTuple (c : Fin M.index.card → k) : M ⟶ M where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps a := MultilinearMap.scalar M.obj a (ModuleTuple.fibre_id a) (c a)

/-- Multiples commute with a map of tuples when scalars are multiplied along its fibres. -/
theorem scaleTuple_comp (c : Fin M.index.card → k) (φ : M ⟶ N) :
    scaleTuple M c ≫ φ = φ ≫ scaleTuple N (pushScalars φ.indexHom c) := by
  refine ModuleTuple.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) • (φ.maps j).toFun _ =
    (Int.negOnePow (crossing _ _ _) : ℤ) •
      (algebraMap k N.alg.obj.carrier (pushScalars φ.indexHom c j) • (φ.maps j).toFun x)
  rw [crossing_eq_zero, crossing_eq_zero]
  · simp only [Int.negOnePow_zero, Units.val_one, one_smul]
    refine MultilinearMap.map_scalars _ c x _ fun b _ => ⟨?_, rfl⟩
    change ∑ c ∈ fibre (𝟙 M.index : M.index ⟶ M.index) b, (x c).degree = _
    exact (Finset.sum_congr (ModuleTuple.fibre_id b) fun _ _ => rfl).trans
      (Finset.sum_singleton _ _)
  · rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
    have key : ∀ e, e ∈ fibre (φ.indexHom ≫ 𝟙 N.index : M.index ⟶ N.index) j →
        φ.indexHom e = some j := fun e he =>
      (Option.bind_fun_some _).symm.trans (Koszul.mem_fibre.1 he)
    obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
    obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
    exact lt_irrefl _ h
  · rintro b - e - ⟨hbe, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : e = i' := Option.some_injective _ hi'
    exact lt_asymm hbe h

/-- Multiples by one. -/
theorem scaleTuple_one : scaleTuple M 1 = 𝟙 _ := by
  refine ModuleTuple.Hom.ext rfl rfl fun j x => ?_
  change algebraMap k M.alg.obj.carrier 1 • (x j).val = (x j).val
  rw [map_one, one_smul]

/-- Multiples of multiples. -/
theorem scaleTuple_mul (c d : Fin M.index.card → k) :
    scaleTuple M c ≫ scaleTuple M d = scaleTuple M (c * d) := by
  refine ModuleTuple.Hom.ext (Category.comp_id _) (Category.comp_id _) fun j x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) • (algebraMap k M.alg.obj.carrier (d j) •
      (algebraMap k M.alg.obj.carrier (c j) • (x j).val)) =
    algebraMap k M.alg.obj.carrier (c j * d j) • (x j).val
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul, smul_smul, ← map_mul, mul_comm]
  rintro b - e - ⟨hbe, i, i', hi, hi', h⟩
  obtain rfl : b = i := Option.some_injective _ hi
  obtain rfl : e = i' := Option.some_injective _ hi'
  exact lt_asymm hbe h

end Tuples

variable (X : SemifreeTuple k)

/-- Multiples, natural in the simplices. -/
def scaleForms (c : Fin X.index.card → k) : X.forms ⟶ X.forms where
  app n := scaleTuple (X.level n) c
  naturality {n n'} f := by
    refine ModuleTuple.Hom.ext (Category.comp_id _ |>.trans (Category.id_comp _).symm) rfl
      fun a x => ?_
    exact congrArg (fun z => (Int.negOnePow (crossing _ _ _) : ℤ) • z)
      ((X.obj a).baseChangeMap_algebraMap_smul _ _ ((tensorForms X.alg.1).map f).hom (c a)
        (x a).val).symm

/-- **Multiples of the members of a tuple**, as a map of the simplicial category of tuples. -/
def scaleHom (X : (moduleTuples k).Obj) (c : Fin (SemifreeTuple.index X).card → k) : X ⟶ X :=
  ⟨scaleForms X c, fun _ _ => Category.comp_id _⟩

end SatakeTheory

end
