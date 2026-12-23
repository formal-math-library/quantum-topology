/-
The dimensions of the spins and of the space of a Levin-Wen model with boundary.
-/
import Canon.Lemmas.StringNet.GappedBoundary.VacuumState
import Canon.Lemmas.StringNet.VecG
import Canon.Lemmas.TensorCat.SimpleClassDecomposition
import Canon.StringNet.GappedBoundary.Model

/-!
# The spins and the space

* `StringNet.finrank_hom_out`: morphisms between chosen simple objects.
* `StringNet.finrank_bulkSpin_unit_left`, `StringNet.finrank_bulkSpin_unit_right`: a spin with
  a unit leg is the Kronecker delta of the other two labels.
* `StringNet.finrank_boundarySpin_unit`: the same at a boundary vertex.
* `StringNet.SurfaceLattice.finrank_space`: the space is spanned by all labellings of the edges
  with a vector at every vertex for every three labels.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat GappedBoundary
open scoped TensorProduct

section Schur

variable {k : Type w} [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [IsLocallyFinite k D]

open Classical in
/-- Morphisms between chosen simple objects are the scalars or zero. -/
theorem finrank_hom_out (i j : SimpleClass D) :
    Module.finrank k (i.out ⟶ j.out) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact ((LinearEquiv.ofBijective (Algebra.linearMap k (End i.out))
      (IsLocallyFinite.bijective_algebraMap_end k i.out)).finrank_eq).symm.trans
      (Module.finrank_self k)
  · have : Subsingleton (i.out ⟶ j.out) :=
      ⟨fun f g => (hom_eq_zero_of_ne k h f).trans (hom_eq_zero_of_ne k h g).symm⟩
    exact Module.finrank_zero_of_subsingleton

end Schur

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The chosen unit is a left unit. -/
abbrev unitLegLeft (y : C) : (SimpleClass.unit k C).out ⊗ y ≅ y :=
  whiskerRightIso (unitOutIso (k := k)) y ≪≫ λ_ y

/-- The chosen unit is a right unit. -/
abbrev unitLegRight (y : C) : y ⊗ (SimpleClass.unit k C).out ≅ y :=
  whiskerLeftIso y (unitOutIso (k := k)) ≪≫ ρ_ y

open Classical in
/-- A spin whose left leg has the unit label is the Kronecker delta of the other labels. -/
theorem finrank_bulkSpin_unit_left (split : Bool) (x y : SimpleClass C) :
    Module.finrank k (bulkSpin k split x.out (SimpleClass.unit k C).out y.out) =
      if x = y then 1 else 0 := by
  cases split
  · refine (Linear.homCongr k (unitLegLeft (k := k) y.out) (Iso.refl x.out)).finrank_eq.trans ?_
    rw [finrank_hom_out, if_congr eq_comm rfl rfl]
  · refine (Linear.homCongr k (Iso.refl x.out) (unitLegLeft (k := k) y.out)).finrank_eq.trans ?_
    rw [finrank_hom_out]

open Classical in
/-- A spin whose right leg has the unit label is the Kronecker delta of the other labels. -/
theorem finrank_bulkSpin_unit_right (split : Bool) (x y : SimpleClass C) :
    Module.finrank k (bulkSpin k split x.out y.out (SimpleClass.unit k C).out) =
      if x = y then 1 else 0 := by
  cases split
  · refine (Linear.homCongr k (unitLegRight (k := k) y.out) (Iso.refl x.out)).finrank_eq.trans ?_
    rw [finrank_hom_out, if_congr eq_comm rfl rfl]
  · refine (Linear.homCongr k (Iso.refl x.out) (unitLegRight (k := k) y.out)).finrank_eq.trans ?_
    rw [finrank_hom_out]

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

open Classical in
/-- A spin at a boundary vertex whose bulk edge has the unit label is the Kronecker delta of the
two boundary labels. -/
theorem finrank_boundarySpin_unit [IsLocallyFinite k M] (split : Bool) (m n : SimpleClass M) :
    Module.finrank k (boundarySpin k split (SimpleClass.unit k C).out m.out n.out) =
      if m = n then 1 else 0 := by
  cases split
  · refine (Linear.homCongr k ((actionRight C m.out).mapIso (unitOutIso (k := k)) ≪≫ λₗ[C] m.out)
      (Iso.refl n.out)).finrank_eq.trans ?_
    rw [finrank_hom_out]
  · refine (Linear.homCongr k (Iso.refl m.out)
      ((actionRight C n.out).mapIso (unitOutIso (k := k)) ≪≫ λₗ[C] n.out)).finrank_eq.trans ?_
    rw [finrank_hom_out]

namespace SurfaceLattice

variable {V W E : Type*} (L : SurfaceLattice V W E)

omit [IsAlgClosed k] in
/-- The space is spanned by all labellings of the edges, with a vector of a spin for every three
labels at every vertex. -/
theorem finrank_space [IsLocallyFinite k M] [Fintype V] [Fintype W] [Fintype E]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] :
    Module.finrank k (L.Space k C M) =
      (Fintype.card (SimpleClass C) ^ Fintype.card E *
        Fintype.card (SimpleClass M) ^ Fintype.card W) *
      ((∏ v, ∑ t : Fin 3 → SimpleClass C,
          Module.finrank k (bulkSpin k (L.split v) (t 0).out (t 1).out (t 2).out)) *
        ∏ w, ∑ t : SimpleClass C × SimpleClass M × SimpleClass M,
          Module.finrank k (boundarySpin k (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out)) := by
  have : ∀ (b : Bool) (x : C) (m n : M), Module.Finite k (boundarySpin k b x m n) :=
    fun b _ _ _ => by cases b <;> exact IsLocallyFinite.finite_hom _ _
  change Module.finrank k
    (((⨂[k] _ : E, (SimpleClass C → k)) ⊗[k] (⨂[k] _ : W, (SimpleClass M → k))) ⊗[k]
      ((⨂[k] v : V, L.BulkSite k C v) ⊗[k] (⨂[k] w : W, L.BoundarySite k C M w))) = _
  simp only [Module.finrank_tensorProduct, PiTensorProduct.finrank_eq_prod, Module.finrank_pi,
    Finset.prod_const, Finset.card_univ]
  simp only [BulkSite, BoundarySite, Module.finrank_pi_fintype]

end SurfaceLattice

end StringNet
