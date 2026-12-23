/-
The centralizer of a fusion subcategory of a modular category.
-/
import Canon.TensorCat.ModularSubcategory
import Canon.Lemmas.Pivotal.DoubleCentralizer
import Canon.Lemmas.Semisimple.SchurFamily
import Canon.Lemmas.TensorCat.PremodularFamily
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.SubcategoryModular

/-!
# Centralizers in a modular category

Let `C` be a pre-modular category over a field `k` with ribbon structure `θ`, whose simple
objects have only scalar endomorphisms, and let `D` be a fusion subcategory of `C` that
contains the dual of each of its objects, given by the class `D : ObjectProperty C` of its
objects.  The results of `Canon.Lemmas.Pivotal.DoubleCentralizer` on families of simple objects
with a cyclic trace are applied to the chosen representatives of the classes of simple objects
of `C`, with the scalar trace of `TensorCat.exists_cyclicTrace_of_isPremodular`:

* `TensorCat.isModularSubcategory_iff_isThickMonoidal`: the definition of a modular
  subcategory, restated with the class `TensorCat.IsThickMonoidal` of the lemma files;
* `TensorCat.isModularSubcategory_iff_isUnit_det`: `D` is a modular subcategory if and only if
  the block of the S-matrix of `C` on the classes of its simple objects is invertible;
* `TensorCat.IsModularSubcategory.nonempty_iso_unit_of_centralizer`: a simple object of a
  modular subcategory `D` that centralizes `D` is isomorphic to the unit object;
* `TensorCat.centralizer_centralizer_eq_of_isModular`: if `C` is modular, the centralizer of
  the centralizer of `D` is `D` (Müger, *On the structure of modular categories*,
  Theorem 3.2);
* `TensorCat.IsModularSubcategory.centralizer`: if `C` is modular and `D` is a modular
  subcategory, so is the centralizer of `D` (Müger, Corollary 3.5);
* `TensorCat.prop_of_centralizer_simple_iso_unit`: if `C` is modular and the unit object is the
  only simple object centralizing `D`, then `D` contains every object.

The ground field is arbitrary.
-/

open CategoryTheory MonoidalCategory BraidedCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

section Simples

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- In a semisimple, locally finite braided category over a field `k` whose tensor product is
additive, an object centralizes a class of objects stable under retracts as soon as it
centralizes the chosen representatives of the classes of simple objects that lie in it. -/
theorem centralizer_iff_forall_simpleClass (k : Type w) [Field k] [Linear k C]
    [IsLocallyFinite k C] [BraidedCategory C] [IsSemisimple C]
    [MonoidalPreadditive C] (P : ObjectProperty C) [P.IsStableUnderRetracts] (X : C) :
    centralizer P X ↔ ∀ a : SimpleClass C, P a.out → Centralize X a.out := by
  refine ⟨fun h a ha => h a.out ha, fun h Y hY => ?_⟩
  obtain ⟨D⟩ := nonempty_decomposition_out k Y
  obtain ⟨b, hpt, ⟨hb⟩⟩ := D.exists_bicone
  rw [← hpt]
  exact (Centralize.of_isBilimit hb fun j =>
    (h (D.idx j) (P.prop_of_retract ⟨D.ι j, D.π j, D.ι_π j⟩ hY)).symm).symm

/-- A fusion subcategory of a category with finite direct sums contains an object as soon as
it contains the chosen representatives of the classes of simple objects in a decomposition of
the object. -/
theorem IsThickMonoidal.prop_of_decomposition [Limits.HasFiniteProducts C]
    (P : ObjectProperty C) [IsThickMonoidal P] {Y : C}
    (D : Decomposition (fun a : SimpleClass C => a.out) Y) (h : ∀ j, P (D.idx j).out) : P Y := by
  obtain ⟨b, hpt, ⟨hb⟩⟩ := D.exists_bicone
  rw [← hpt]
  exact IsThickMonoidal.prop_of_bicone P b hb h

end Simples

section Modular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A class of objects is a modular subcategory if and only if it is a thick monoidal class
that contains the duals of its objects and whose full subcategory is a modular category: the
closure conditions in the definition of a modular subcategory are the fields of
`TensorCat.IsThickMonoidal`. -/
theorem isModularSubcategory_iff_isThickMonoidal (θ : 𝟭 C ≅ 𝟭 C) (P : ObjectProperty C) :
    IsModularSubcategory k θ P ↔ ∃ (_ : IsThickMonoidal P) (h : ∀ X : C, P X → P Xᘁ),
      letI := P.rightRigidFullSubcategory h
      IsModular k (restrictTwist P θ) := by
  constructor
  · rintro ⟨hmon, hret, hsum, h, hm⟩
    exact ⟨{ toIsMonoidal := hmon, toIsStableUnderRetracts := hret, prop_biprod := hsum }, h, hm⟩
  · rintro ⟨hP, h, hm⟩
    exact ⟨hP.toIsMonoidal, hP.toIsStableUnderRetracts, hP.prop_biprod, h, hm⟩

/-- A fusion subcategory of a pre-modular category that contains the dual of each of its
objects is a modular subcategory if and only if the block of the S-matrix of the ambient
category on the classes of its simple objects is invertible. -/
theorem isModularSubcategory_iff_isUnit_det [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (P : ObjectProperty C) [IsThickMonoidal P] (h : ∀ X : C, P X → P Xᘁ)
    (hC : IsPremodular k θ) (K : Finset (SimpleClass C)) (hK : ∀ a, a ∈ K ↔ P a.out) :
    IsModularSubcategory k θ P ↔ IsUnit (Matrix.of fun a b : K => sMatrix k θ a b).det := by
  rw [← isModular_restrictTwist_iff_isUnit_det k θ P h hC K hK,
    isModularSubcategory_iff_isThickMonoidal]
  exact ⟨fun ⟨_, _, hm⟩ => hm, fun hm => ⟨inferInstance, h, hm⟩⟩

/-- The three facts on the centralizer of a fusion subcategory `D`, closed under duals, of a
pre-modular category with split simple objects, on the classes of simple objects: a modular
`D` meets its centralizer in the class of the unit object only, and if the category is modular
then the centralizer of the centralizer of `D` is `D`, and the centralizer of a modular `D` is
modular. -/
private theorem centralizer_aux (θ : 𝟭 C ≅ 𝟭 C) (hpre : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) [IsThickMonoidal D] (hD : ∀ X : C, D X → D Xᘁ) :
    (IsModularSubcategory k θ D →
        ∀ a : SimpleClass C, D a.out → centralizer D a.out → Nonempty (a.out ≅ 𝟙_ C)) ∧
      (IsModular k θ → ∀ a : SimpleClass C, centralizer (centralizer D) a.out → D a.out) ∧
      (IsModular k θ → IsModularSubcategory k θ D →
        IsModularSubcategory k θ (centralizer D)) := by
  classical
  have hF := hpre.1
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hsplit' : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX =>
    exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX).2
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let X : SimpleClass C → C := fun a => a.out
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ a, ExactPairing (X' a) (X a) := fun a => twistedPairing θ a.out
  obtain ⟨tr, htr, hcyc, hptr', hunit, hleft'⟩ := exists_cyclicTrace_of_isPremodular k θ hpre
  have hptr : ∀ (i : SimpleClass C) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (Pivotal.rightPartialTrace (X i) (X' i) h) := fun i => hptr' (X i)
  have hleft : ∀ i, Pivotal.leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C) :=
    fun i => hleft' (X i)
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k hsplit' X'
  have hdual : ∀ i, Nonempty (X' i ≅ X (dual i)) := fun i => ⟨(hdual' i).some.symm⟩
  let one : SimpleClass C := SimpleClass.mk (𝟙_ C)
  obtain ⟨e1⟩ : Nonempty (X one ≅ 𝟙_ C) := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have hS : ∀ i j : SimpleClass C,
      tr (X i ⊗ X j) (Pivotal.monodromy (X i) (X j)) = sMatrix k θ i j := fun i j => htr _ _
  have hSK : ∀ K : Finset (SimpleClass C),
      (Matrix.of fun i j : K => tr (X i ⊗ X j) (Pivotal.monodromy (X i) (X j))) =
        Matrix.of fun a b : K => sMatrix k θ a b := fun K => by
    ext i j
    exact hS i j
  have hdet : IsModular k θ → IsUnit (Matrix.of fun i j =>
      tr (X i ⊗ X j) (Pivotal.monodromy (X i) (X j))).det := by
    rintro ⟨-, _, hnd⟩
    have h : (Matrix.of fun i j => tr (X i ⊗ X j) (Pivotal.monodromy (X i) (X j))) =
        sMatrix k θ := by
      ext i j
      exact hS i j
    rw [h, isUnit_iff_ne_zero, ← Matrix.nondegenerate_iff_det_ne_zero]
    exact hnd
  let K : Finset (SimpleClass C) := Finset.univ.filter fun a => D a.out
  let K' : Finset (SimpleClass C) := Finset.univ.filter fun a => centralizer D a.out
  let K'' : Finset (SimpleClass C) :=
    Finset.univ.filter fun a => centralizer (centralizer D) a.out
  have hK : ∀ a, a ∈ K ↔ D a.out := fun a => by simp [K]
  have hK'0 : ∀ a, a ∈ K' ↔ centralizer D a.out := fun a => by simp [K']
  have hK''0 : ∀ a, a ∈ K'' ↔ centralizer (centralizer D) a.out := fun a => by simp [K'']
  have hone : one ∈ K := (hK one).mpr (IsThickMonoidal.prop_of_iso D e1.symm D.prop_unit)
  have hKdual : ∀ i ∈ K, dual i ∈ K := fun i hi =>
    (hK _).mpr (IsThickMonoidal.prop_of_iso D (hdual i).some (hD _ ((hK i).mp hi)))
  have hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ Dec : Decomposition X (X y ⊗ X z), ∀ j, Dec.idx j ∈ K := by
    intro y hy z hz
    obtain ⟨Dec⟩ := nonempty_decomposition_out k (y.out ⊗ z.out)
    exact ⟨Dec, fun j => (hK _).mpr (D.prop_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩
      (D.prop_tensor ((hK y).mp hy) ((hK z).mp hz)))⟩
  have hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, Pivotal.monodromy (X w) (X i) = 𝟙 (X w ⊗ X i) := by
    intro w
    rw [hK'0, centralizer_iff_forall_simpleClass k]
    exact ⟨fun h i hi => h i ((hK i).mp hi), fun h i hi => h i ((hK i).mpr hi)⟩
  have hK'' : ∀ w, w ∈ K'' ↔ ∀ i ∈ K', Pivotal.monodromy (X w) (X i) = 𝟙 (X w ⊗ X i) := by
    intro w
    rw [hK''0, centralizer_iff_forall_simpleClass k]
    exact ⟨fun h i hi => h i ((hK'0 i).mp hi), fun h i hi => h i ((hK'0 i).mpr hi)⟩
  have hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)) := fun y z =>
    nonempty_decomposition_out k _
  have hKdet : IsModularSubcategory k θ D → IsUnit (Matrix.of fun i j : K =>
      tr (X i ⊗ X j) (Pivotal.monodromy (X i) (X j))).det := fun hm => by
    rw [hSK]
    exact (isModularSubcategory_iff_isUnit_det k θ D hD hpre K hK).mp hm
  refine ⟨fun hm a ha ha' => ?_, fun hC a ha => ?_, fun hC hm => ?_⟩
  · have h := ((Pivotal.isUnit_det_trace_monodromy_finset_iff X X' tr hcyc hptr hunit hleft
      SimpleClass.homOrthogonal_out (fun a => hsplit' a.out inferInstance)
      SimpleClass.id_out_ne_zero one e1 dual hdual K hone hKdual hKdec).mp (hKdet hm)).2 a
      ((hK a).mpr ha) ((hK' a).mp ((hK'0 a).mpr ha'))
    rw [h]
    exact ⟨e1⟩
  · have h := (Pivotal.centralizer_centralizer_eq X X' tr hcyc hptr hunit hleft
      SimpleClass.homOrthogonal_out (fun a => hsplit' a.out inferInstance)
      SimpleClass.id_out_ne_zero hdec one e1 dual hdual (hdet hC) K K' K'' hone hKdual hKdec hK'
      hK'').1
    exact (hK a).mp (h ▸ (hK''0 a).mpr ha)
  · have h := Pivotal.isUnit_det_trace_monodromy_centralizer X X' tr hcyc hptr hunit hleft
      SimpleClass.homOrthogonal_out (fun a => hsplit' a.out inferInstance)
      SimpleClass.id_out_ne_zero hdec one e1 dual hdual (hdet hC) K K' hone hKdual hKdec hK'
      (hKdet hm)
    rw [hSK] at h
    exact (isModularSubcategory_iff_isUnit_det k θ (centralizer D)
      (fun X hX => centralizer_of_exactPairing hX) hpre K' hK'0).mpr h

/-- A simple object of a modular subcategory `D` of a pre-modular category with split simple
objects that centralizes `D` is isomorphic to the unit object: the Müger centre of a modular
subcategory is trivial. -/
theorem IsModularSubcategory.nonempty_iso_unit_of_centralizer (θ : 𝟭 C ≅ 𝟭 C)
    (hpre : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) (hm : IsModularSubcategory k θ D) {X : C} (hX : Simple X) (hDX : D X)
    (hcX : centralizer D X) : Nonempty (X ≅ 𝟙_ C) := by
  obtain ⟨_, hD, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hm
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨e'⟩ := (centralizer_aux k θ hpre hsplit D hD).1 hm (SimpleClass.mk X)
    (IsThickMonoidal.prop_of_iso D e.symm hDX) (centralizer_of_iso e.symm hcX)
  exact ⟨e.symm ≪≫ e'⟩

/-- **The double centralizer theorem** (Müger, *On the structure of modular categories*,
Theorem 3.2 (i)).  In a modular category with split simple objects, the centralizer of the
centralizer of a fusion subcategory closed under duals is the subcategory itself. -/
theorem centralizer_centralizer_eq_of_isModular (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) [IsThickMonoidal D] (hD : ∀ X : C, D X → D Xᘁ) :
    centralizer (centralizer D) = D := by
  refine le_antisymm (fun Y hY => ?_) (le_centralizer_centralizer D)
  have hF := hC.1.1
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨Dec⟩ := nonempty_decomposition_out k Y
  exact IsThickMonoidal.prop_of_decomposition D Dec fun j =>
    (centralizer_aux k θ hC.1 hsplit D hD).2.1 hC (Dec.idx j)
      (centralizer_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩ hY)

/-- **The centralizer of a modular subcategory of a modular category is a modular
subcategory** (Müger, *On the structure of modular categories*, Corollary 3.5), for a modular
category with split simple objects. -/
theorem IsModularSubcategory.centralizer (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) (hm : IsModularSubcategory k θ D) :
    IsModularSubcategory k θ (centralizer D) := by
  obtain ⟨_, hD, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hm
  exact (centralizer_aux k θ hC.1 hsplit D hD).2.2 hC hm

/-- In a modular category with split simple objects, a fusion subcategory closed under duals
whose centralizer contains no simple object other than the unit object, up to isomorphism,
contains every object. -/
theorem prop_of_centralizer_simple_iso_unit (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) [IsThickMonoidal D] (hD : ∀ X : C, D X → D Xᘁ)
    (h : ∀ X : C, Simple X → centralizer D X → Nonempty (X ≅ 𝟙_ C)) (X : C) : D X := by
  have hF := hC.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  rw [← centralizer_centralizer_eq_of_isModular k θ hC hsplit D hD,
    centralizer_iff_forall_simpleClass k]
  intro a ha
  obtain ⟨e⟩ := h a.out inferInstance ha
  exact (centralize_unit_right X).of_iso_right e.symm

end Modular

end TensorCat
