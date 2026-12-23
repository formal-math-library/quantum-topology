/-
The plaquette operators of a tree sphere under the evaluation of its string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeAverage
import Canon.Lemmas.StringNet.ExtendedPlaquetteAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Plaquettes on a tree sphere

The plaquette of a vertex other than the root of a tree sphere does not change the value: the
loop around it closes, at the one edge whose far end it is, to its dimension.  The plaquette of
the root averages the strands around the value.

## Main results

* `evalTree_extendedLoops_of_ne`, `evalTree_extendedLoops_root`: one loop.
* `evalTree_noncommProd_extendedPlaquette`: the product of all plaquettes averages the value.
* `evalTree_comm_of_mem_range`: a state has a morphism of the centre as its value.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

namespace TreeShape

variable {k : Type w} [Field k] {ι : Type t} (s : ι → ι) (d : ι → k)

/-- The weight of a word is the product of the scalars at its edges. -/
theorem weight_eq_prod : ∀ (T : TreeShape) (i : ι),
    T.weight s d i = ((T.spikes s i).map d).prod
  | nil, _ => rfl
  | leaf r, i => weight_eq_prod r (s i)
  | spike a r, i => by
    show d i * a.weight s d (s i) * r.weight s d _ =
      ((i :: (a.spikes s (s i) ++ r.spikes s (s (a.last s (s i))))).map d).prod
    rw [weight_eq_prod a, weight_eq_prod r, List.map_cons, List.prod_cons, List.map_append,
      List.prod_append, mul_assoc]

end TreeShape

section Plaquettes

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base : F → D} {Y : F → Option (Center C)} {f₀ : F} {T : TreeShape}
  (h : IsTreeSphere M base Y f₀ T)

include h in
/-- A loop around the root is a strand around the value. -/
theorem evalTree_extendedLoops_root (A : C) (x : extendedSpace k C M o base Y) :
    evalTree k o h (extendedLoops k M o base Y (loopAt (M.vert (base f₀)) A) x) =
      encircle (treeBlock M base Y f₀ T) A (evalTree k o h x) := by
  rw [evalTree_extendedLoops o h IsFusion.unit_end, loopAt_of_eq rfl, TreeShape.weight_eq_prod,
    List.prod_eq_one, one_smul]
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
  rw [loopAt_of_ne ((h.far_iff _).1 (List.mem_map.2 ⟨i, hi, rfl⟩)),
    PivotalCategoryB.scalarDim_unit k IsFusion.unit_end]

include h in
/-- A loop around another vertex closes to the dimension of its colour. -/
theorem evalTree_extendedLoops_of_ne {p : V} (hp : p ≠ M.vert (base f₀)) (A : C)
    (x : extendedSpace k C M o base Y) :
    evalTree k o h (extendedLoops k M o base Y (loopAt p A) x) =
      PivotalCategoryB.scalarDim k A • evalTree k o h x := by
  classical
  rw [evalTree_extendedLoops o h IsFusion.unit_end,
    encircle_of_iso_unit (IsFusion.unit_end (k := k)) _ (eqToIso (loopAt_of_ne (Ne.symm hp) A))]
  refine congrArg (· • _) ?_
  have hmem := (h.far_iff p).2 hp
  have hd : (fun i => PivotalCategoryB.scalarDim k (loopAt p A (M.vert (M.flip i)))) =
      (fun q => if q = p then PivotalCategoryB.scalarDim k A else 1) ∘
        fun i => M.vert (M.flip i) := by
    funext i
    by_cases hi : M.vert (M.flip i) = p
    · rw [loopAt_of_eq hi, Function.comp_apply, if_pos hi]
    · rw [loopAt_of_ne hi, Function.comp_apply, if_neg hi,
        PivotalCategoryB.scalarDim_unit k IsFusion.unit_end]
  rw [TreeShape.weight_eq_prod, hd, ← List.map_map, ← List.prod_toFinset _ h.nodup_far,
    Finset.prod_ite_eq', if_pos (List.mem_toFinset.2 hmem)]

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
include h in
/-- The plaquette of the root averages the value. -/
theorem evalTree_extendedPlaquette_root (x : extendedSpace k C M o base Y) :
    evalTree k o h (extendedPlaquette k M o base Y (M.vert (base f₀)) x) =
      encircleAverage k (treeBlock M base Y f₀ T) (evalTree k o h x) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  simp only [extendedPlaquette, encircleAverage, finsum_eq_sum_of_fintype,
    LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    evalTree_extendedLoops_root o h]

omit [IsAlgClosed k] in
include h in
/-- The plaquette of another vertex leaves the value alone. -/
theorem evalTree_extendedPlaquette_of_ne
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {p : V} (hp : p ≠ M.vert (base f₀))
    (x : extendedSpace k C M o base Y) :
    evalTree k o h (extendedPlaquette k M o base Y p x) = evalTree k o h x := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h0 : (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) ≠ 0 := hdim
  rw [finsum_eq_sum_of_fintype] at h0
  simp only [extendedPlaquette, finsum_eq_sum_of_fintype, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum, evalTree_extendedLoops_of_ne o h hp, smul_smul,
    ← sq, ← Finset.sum_smul, inv_mul_cancel₀ h0, one_smul]

variable [Fintype V] [DecidableEq V]

omit [IsAlgClosed k] in
include h in
/-- **All plaquettes average the value.** -/
theorem evalTree_noncommProd_extendedPlaquette
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (x : extendedSpace k C M o base Y) :
    evalTree k o h (Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q) x) =
      encircleAverage k (treeBlock M base Y f₀ T) (evalTree k o h x) := by
  suffices H : ∀ (S : Finset V) (hc : (S : Set V).Pairwise
        (Function.onFun Commute (extendedPlaquette k (C := C) M o base Y)))
      (x : extendedSpace k C M o base Y),
      evalTree k o h (S.noncommProd (extendedPlaquette k (C := C) M o base Y) hc x) =
      if M.vert (base f₀) ∈ S then encircleAverage k (treeBlock M base Y f₀ T) (evalTree k o h x)
      else evalTree k o h x from
    (H _ _ x).trans (if_pos (Finset.mem_univ _))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro hc x
    simp
  | insert p S hp ih =>
    intro hc x
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hp, Module.End.mul_apply]
    by_cases hpr : p = M.vert (base f₀)
    · subst hpr
      rw [evalTree_extendedPlaquette_root o h, ih _, if_neg hp,
        if_pos (Finset.mem_insert_self _ _)]
    · rw [evalTree_extendedPlaquette_of_ne o h hdim hpr, ih]
      simp [Finset.mem_insert, Ne.symm hpr]

include h in
/-- **A state has a morphism of the centre as its value.** -/
theorem evalTree_comm_of_mem_range
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {y : extendedSpace k C M o base Y}
    (hy : y ∈ LinearMap.range (Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
      (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q))) (U : C) :
    evalTree k o h y ▷ U ≫ ((treeBlock M base Y f₀ T).2.β U).hom =
      ((𝟙_ (Center C)).2.β U).hom ≫ U ◁ evalTree k o h y := by
  obtain ⟨x, rfl⟩ := hy
  rw [evalTree_noncommProd_extendedPlaquette o h hdim]
  exact encircleAverage_comm k _ _ U

end Plaquettes

end ShortProofs.TuraevViroExtended
