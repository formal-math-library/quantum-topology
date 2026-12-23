/-
The state sum of the cylinder for a fusion category with one class of simple objects.
-/
import Canon.Lemmas.StringNet.CylinderLoops
import Canon.Lemmas.StringNet.LoopUnit
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.PositiveSpherical

/-!
# The cylinder for a fusion category with one simple object

In a fusion category whose only simple object, up to isomorphism, is the unit object, such as
the category of finite-dimensional vector spaces, a loop coloured by the simple object is a loop
coloured by the unit object and may be erased. So every plaquette operator is the identity, and
the state-sum operator of the cylinder over any cell decomposition is the identity: the
Turaev–Viro theory of this category is trivial.

## Main statements

* `StringNet.plaquette_eq_id_of_subsingleton`: every plaquette operator is the identity.
* `StringNet.weightedCylinderSum_eq_id_of_subsingleton`: the state-sum operator of the cylinder is
  the identity, for square roots `r i` of the dimensions.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

omit [IsAlgClosed k] in
/-- In a fusion category with one class of simple objects every plaquette operator is the
identity: the loop around the vertex is coloured by an object isomorphic to the unit object,
of dimension `1`. -/
theorem plaquette_eq_id_of_subsingleton [Subsingleton (SimpleClass C)] (p : V) :
    plaquette k (C := C) M o base p = LinearMap.id := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have hloop : loops k M o base (loopAt p (SimpleClass.unit k C).out) = LinearMap.id := by
    rw [← loops_unit k M o base]
    refine loops_congr_iso (k := k) o base _ _ fun v => ?_
    unfold loopAt
    split_ifs
    · exact ⟨e⟩
    · exact ⟨Iso.refl _⟩
  unfold plaquette
  rw [finsum_eq_single _ (SimpleClass.unit k C) fun i hi => absurd (Subsingleton.elim _ _) hi,
    finsum_eq_single _ (SimpleClass.unit k C) fun i hi => absurd (Subsingleton.elim _ _) hi,
    scalarDim_unit_out, hloop, one_pow, inv_one, one_smul, one_smul]

variable (hbase : ∀ f, M.face (base f) = f)

include hbase in
/-- **The state sum of the cylinder is the identity for a fusion category with one class of
simple objects.** Here `r i` is a square root of the dimension of the simple object `i`. -/
theorem weightedCylinderSum_eq_id_of_subsingleton [CharZero k] [IsSpherical C]
    [Subsingleton (SimpleClass C)] (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedCylinderSum k M o base r = LinearMap.id := by
  have hr0 : ∀ i : SimpleClass C, r i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hA := weightedDualGraphMap_comp_weightedCylinderSum_eq_noncommProd_plaquette_comp k M o base
    hbase r hr
  have hP : Finset.univ.noncommProd (plaquette k (C := C) M o base)
      (fun p _ q _ _ => commute_plaquette k M o base p q) = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1
      fun p _ => plaquette_eq_id_of_subsingleton k M o base p).trans (one_pow _)
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M o base hbase r hr0).1 ?_
  refine (LinearMap.congr_fun hA x).trans ?_
  rw [LinearMap.comp_apply, hP]
  rfl

end StringNet
