/-
The double centralizer theorem in a non-degenerate braided fusion category.
-/
import Canon.Lemmas.SquaredNorm.DoubleCentralizer
import Canon.Lemmas.SphericalCover.Simples
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.FusionSubcategory

/-!
# Centralizers in a non-degenerate braided fusion category

Let `C` be a braided fusion category over an algebraically closed field of characteristic zero
in which the unit object is, up to isomorphism, the only simple transparent object.  Neither a
spherical nor a pivotal structure is assumed.

* `TensorCat.centralizer_centralizer_eq_of_mugerCenter_simple_iso_unit`: the centralizer of the
  centralizer of a fusion subcategory is the subcategory (Drinfeld, Gelaki, Nikshych and Ostrik,
  *On braided fusion categories I*, Theorem 3.10 (ii)).

For a modular category the statement is `TensorCat.centralizer_centralizer_eq_of_isModular`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] [BraidedCategory C]

include k in
/-- **The double centralizer theorem.**  In a non-degenerate braided fusion category over an
algebraically closed field of characteristic zero, the centralizer of the centralizer of a
fusion subcategory is the subcategory. -/
theorem centralizer_centralizer_eq_of_mugerCenter_simple_iso_unit
    (hC : ∀ X : C, Simple X → mugerCenter C X → Nonempty (X ≅ 𝟙_ C))
    (D : ObjectProperty C) [IsThickMonoidal D] :
    centralizer (centralizer D) = D := by
  classical
  refine le_antisymm (fun Z hZ => ?_) (le_centralizer_centralizer D)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨hR⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨q, d, hN⟩ := SphericalCover.exists_isNormalizedFrame_out k (C := C)
  let X : SimpleClass C → C := fun a => a.out
  let Y : SimpleClass C → C := fun a => (a.outᘁ : C)
  let _ : ∀ a, ExactPairing (Y a) (X a) := q
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k
    (IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)) Y
  have hdual : ∀ i, Nonempty (Y i ≅ X (dual i)) := fun i => ⟨(hdual' i).some.symm⟩
  let one : SimpleClass C := SimpleClass.mk (h := simple_unit_of_isSemisimple k) (𝟙_ C)
  have := simple_unit_of_isSemisimple k (C := C)
  obtain ⟨e1⟩ : Nonempty (X one ≅ 𝟙_ C) := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  let K : Finset (SimpleClass C) := Finset.univ.filter fun a => D a.out
  have hK : ∀ a, a ∈ K ↔ D a.out := fun a => by simp [K]
  obtain ⟨Dec⟩ := nonempty_decomposition_out k Z
  refine IsThickMonoidal.prop_of_decomposition D Dec fun j => (hK _).mp ?_
  refine hN.mem_of_centralizes_centralizer one e1 dual hdual
    (SphericalCover.nonempty_decomp_out k)
    (fun y z => nonempty_decomposition_out k (y.out ⊗ z.out)) (fun w hw => ?_) K
    ((hK one).mpr (IsThickMonoidal.prop_of_iso D e1.symm D.prop_unit))
    (fun i hi => (hK _).mpr (IsThickMonoidal.prop_of_iso D (hdual i).some
      (IsThickMonoidal.prop_rightDual k D ((hK i).mp hi))))
    (fun y hy z hz => ?_) (fun z hz => ?_)
  · obtain ⟨e⟩ := hC w.out inferInstance fun V _ => by
      exact (centralizer_iff_forall_simpleClass k (⊤ : ObjectProperty C) _).mpr
        (fun a _ => hw a) V trivial
    rw [← SimpleClass.mk_out w]
    exact (SimpleClass.mk_eq_mk_iff _ _).mpr ⟨e⟩
  · obtain ⟨D'⟩ := nonempty_decomposition_out k (y.out ⊗ z.out)
    exact ⟨D', fun j => (hK _).mpr (D.prop_of_retract ⟨D'.ι j, D'.π j, D'.ι_π j⟩
      (D.prop_tensor ((hK y).mp hy) ((hK z).mp hz)))⟩
  · exact centralizer_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩ hZ z.out
      ((centralizer_iff_forall_simpleClass k D z.out).mpr fun a ha => hz a ((hK a).mpr ha))

end TensorCat
