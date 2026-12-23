/-
Components of a smooth multicurve up to isotopy, with multiplicities, and the products that they
give in the skein algebra.
-/
import Canon.Lemmas.Skein.PrimitiveFamily
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Skein.ThreadedBasis

/-!
# Isotopy types of the components of a smooth multicurve

Let `α` be an isotopy class of smooth multicurves of a surface.  A family of curves `c j` with
integers `l j` *lists the components of `α` up to isotopy* if, for some multicurve `C` of the
class, the `c j` are components of `C`, pairwise not isotopic, every component of `C` is isotopic
to one of them, and `l j` is the number of the components isotopic to `c j`.  This is the
condition `Skein.IsChebyshevFamily` of `Canon.Skein.ChebyshevElement`, and it is written out in
the statements of this file, which does not import that module.

The file shows that such a family exists for every class, that two of them differ by a
renumbering and by isotopies of the curves, and that therefore a product over the family of
polynomials in the classes of the curves, the polynomial depending on the integer only, does
not depend on the family.

## Main results

* `Skein.componentTypes_of_family`, `Skein.exists_family_of_componentTypes`: the condition in
  terms of a numbering of the components of a multicurve.
* `Skein.exists_componentTypes`: every class has a family.
* `Skein.exists_equiv_of_componentTypes`: two families of a class are matched by a bijection of
  the indices that preserves the isotopy classes of the curves and the integers.
* `Skein.prod_aeval_eq_of_componentTypes`: the product of polynomials in the classes of the
  curves is the same for two families of a class.
* `Skein.curveClass_eq_prod_pow_of_componentTypes`: a multicurve of the class is the product of
  the powers of the curves of a family.
* `Skein.componentTypes_pushoff`: the centre lines of a family of bands, with positive integers,
  are a family for the class of their parallel copies.
* `Skein.exists_basis_prod_aeval_C_of_componentTypes`: the products of Chebyshev polynomials in
  the curves of the families, one for each class, form a basis of the skein algebra.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### The components of a finite disjoint union of curves -/

/-- A smooth simple closed curve contained in the union of a finite family of pairwise disjoint
smooth simple closed curves is one of them. -/
theorem exists_eq_of_subset_iUnion_of_finite {ι : Type*} [Finite ι] {d : ι → Set F}
    (hd : ∀ a, IsSmoothSimpleClosedCurve (d a)) (hdis : Pairwise (Function.onFun Disjoint d))
    {S : Set F} (hS : IsSmoothSimpleClosedCurve S) (hSC : S ⊆ ⋃ a, d a) : ∃ a, S = d a := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨a, hpa⟩ := mem_iUnion.1 (hSC hp)
  refine ⟨a, (hd a).eq_of_subset hS ?_⟩
  rw [← connectedComponentIn_iUnion_of_mem (fun j => (hd j).isConnected.isPreconnected)
    (fun j => (hd j).isCompact.isClosed) hdis hpa]
  exact hS.isConnected.isPreconnected.subset_connectedComponentIn hp hSC

/-- A family of pairwise disjoint smooth simple closed curves has no repetitions. -/
theorem injective_of_pairwise_disjoint {ι : Type*} {d : ι → Set F}
    (hd : ∀ a, IsSmoothSimpleClosedCurve (d a)) (hdis : Pairwise (Function.onFun Disjoint d)) :
    Function.Injective d := by
  intro a b hab
  by_contra hne
  obtain ⟨p, hp⟩ := (hd a).nonempty
  exact disjoint_left.1 (hdis hne) hp (hab ▸ hp)

/-- The number of the smooth simple closed curves with a property that are contained in the
union of a finite family of pairwise disjoint smooth simple closed curves is the number of the
members of the family with the property. -/
theorem ncard_setOf_subset_iUnion {ι : Type*} [Finite ι] {d : ι → Set F}
    (hd : ∀ a, IsSmoothSimpleClosedCurve (d a)) (hdis : Pairwise (Function.onFun Disjoint d))
    (P : Set F → Prop) :
    {S | S ⊆ ⋃ a, d a ∧ IsSmoothSimpleClosedCurve S ∧ P S}.ncard = Nat.card {a // P (d a)} := by
  have hset : {S | S ⊆ ⋃ a, d a ∧ IsSmoothSimpleClosedCurve S ∧ P S} = d '' {a | P (d a)} := by
    ext S
    constructor
    · rintro ⟨hSC, hS, hP⟩
      obtain ⟨a, rfl⟩ := exists_eq_of_subset_iUnion_of_finite hd hdis hS hSC
      exact ⟨a, hP, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨subset_iUnion d a, hd a, ha⟩
  rw [hset, ncard_image_of_injective _ (injective_of_pairwise_disjoint hd hdis),
    ← Nat.card_coe_set_eq]
  rfl

/-! ### Families in terms of a numbering of the components -/

section Family

variable {k : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ} {α : SmoothMulticurveClass F}

/-- Curves `c j` with integers `l j` list the components of a class of smooth multicurves up to
isotopy if the curves are among the members `d a` of a finite family of pairwise disjoint curves
whose union is a multicurve of the class, are pairwise not isotopic, every `d a` is isotopic to
one of them, and the integers count the `d a` isotopic to them. -/
theorem componentTypes_of_family {ι : Type*} [Finite ι] {d : ι → Set F}
    (hd : ∀ a, IsSmoothSimpleClosedCurve (d a)) (hdis : Pairwise (Function.onFun Disjoint d))
    (hα : (⋃ a, d a) ∈ α) (hc : ∀ j, ∃ a, c j = d a)
    (hne : ∀ j j', SmoothIsotopic (c j) (c j') → j = j')
    (hmax : ∀ a, ∃ j, SmoothIsotopic (d a) (c j))
    (hl : ∀ j, Nat.card {a // SmoothIsotopic (d a) (c j)} = l j) :
    ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j := by
  refine ⟨_, hα, fun j => ?_, hne, fun S hSC hS => ?_, fun j => ?_⟩
  · obtain ⟨a, ha⟩ := hc j
    rw [ha]
    exact ⟨subset_iUnion d a, hd a⟩
  · obtain ⟨a, rfl⟩ := exists_eq_of_subset_iUnion_of_finite hd hdis hS hSC
    exact hmax a
  · rw [ncard_setOf_subset_iUnion hd hdis fun S => SmoothIsotopic S (c j)]
    exact hl j

/-- Curves with integers that list the components of a class of smooth multicurves up to
isotopy, in terms of a numbering `d` of the components of a multicurve of the class. -/
theorem exists_family_of_componentTypes
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j) :
    ∃ (n : ℕ) (d : Fin n → Set F), (∀ a, IsSmoothSimpleClosedCurve (d a)) ∧
      Pairwise (Function.onFun Disjoint d) ∧ (⋃ a, d a) ∈ α ∧ (∀ j, ∃ a, c j = d a) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ a, ∃ j, SmoothIsotopic (d a) (c j)) ∧
      ∀ j, Nat.card {a // SmoothIsotopic (d a) (c j)} = l j := by
  obtain ⟨C, hC, hcomp, hne, hmax, hl⟩ := h
  obtain ⟨n, d, hd, hdis, rfl⟩ := SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
  have hd' := fun a => (hd a).1
  refine ⟨n, d, hd', hdis, hC, fun j => ?_, hne,
    fun a => hmax _ (subset_iUnion d a) (hd' a), fun j => ?_⟩
  · exact exists_eq_of_subset_iUnion_of_finite hd' hdis (hcomp j).2 (hcomp j).1
  · rw [← ncard_setOf_subset_iUnion hd' hdis fun S => SmoothIsotopic S (c j)]
    exact hl j

/-- The integers of a family that lists the components of a class up to isotopy are positive. -/
theorem one_le_of_componentTypes
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j)
    (j : Fin k) : 1 ≤ l j := by
  obtain ⟨n, d, -, -, -, hc, -, -, hl⟩ := exists_family_of_componentTypes h
  obtain ⟨a, ha⟩ := hc j
  rw [← hl j]
  have : Nonempty {a // SmoothIsotopic (d a) (c j)} := ⟨⟨a, ha ▸ SmoothIsotopic.refl _⟩⟩
  exact Nat.card_pos

/-- The curves of a family that lists the components of a class up to isotopy bound no smooth
disc. -/
theorem not_boundsSmoothDisk_of_componentTypes
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j)
    (j : Fin k) : ¬ BoundsSmoothDisk (c j) := by
  obtain ⟨C, hC, hcomp, -⟩ := h
  obtain ⟨n, d, hd, hdis, rfl⟩ := SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
  obtain ⟨a, ha⟩ := exists_eq_of_subset_iUnion_of_finite (fun a => (hd a).1) hdis (hcomp j).2
    (hcomp j).1
  rw [ha]
  exact (hd a).2

/-- Two different curves of a family that lists the components of a class up to isotopy are
disjoint. -/
theorem disjoint_of_componentTypes
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j)
    {i j : Fin k} (hij : i ≠ j) : Disjoint (c i) (c j) := by
  obtain ⟨n, d, -, hdis, -, hc, hne, -, -⟩ := exists_family_of_componentTypes h
  obtain ⟨a, ha⟩ := hc i
  obtain ⟨b, hb⟩ := hc j
  rw [ha, hb]
  refine hdis fun hab => hij (hne i j ?_)
  rw [ha, hb, hab]
  exact SmoothIsotopic.refl _

/-- The integers of a family that lists the components of a class up to isotopy add up to the
number of the components of every multicurve of the class that is the union of `n` pairwise
disjoint smooth simple closed curves. -/
theorem sum_eq_of_componentTypes
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j)
    {n : ℕ} {d : Fin n → Set F} (hd : ∀ a, IsSmoothSimpleClosedCurve (d a))
    (hdis : Pairwise (Function.onFun Disjoint d)) (hα : (⋃ a, d a) ∈ α) : ∑ j, l j = n := by
  classical
  obtain ⟨n', d', hd', hdis', hα', hc, hne, hmax, hl⟩ := exists_family_of_componentTypes h
  obtain ⟨φ, hφ⟩ := (SmoothMulticurveClass.smoothIsotopic_of_mem hα' hα).exists_diffeomorph
  obtain ⟨e, -⟩ := exists_equiv_image_eq hd' hd hdis' hdis φ hφ
  obtain rfl : n' = n := Fin.equiv_iff_eq.1 ⟨e⟩
  choose t ht using hmax
  have hfib : ∀ j, l j = (Finset.univ.filter fun a => t a = j).card := fun j => by
    rw [← hl j, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.filter_congr fun a _ => ⟨fun h1 => ?_, fun h1 => ?_⟩)
    · exact hne _ _ ((ht a).symm.trans h1)
    · exact h1 ▸ ht a
  rw [Finset.sum_congr rfl fun j _ => hfib j, ← Finset.card_eq_sum_card_fiberwise
    (f := t) (s := Finset.univ) (t := Finset.univ) fun a _ => Finset.mem_univ _]
  simp

end Family

/-! ### Existence -/

/-- Every class of smooth multicurves has a family of curves with integers that lists its
components up to isotopy. -/
theorem exists_componentTypes (α : SmoothMulticurveClass F) :
    ∃ (k : ℕ) (c : Fin k → Set F) (l : Fin k → ℕ),
      ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j := by
  classical
  obtain ⟨C, hC⟩ := α.exists_mem
  obtain ⟨n, d, hd, hdis, rfl⟩ := SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
  -- a maximal set of components no two of which are isotopic
  obtain ⟨T, hT, hmax⟩ : ∃ T : Finset (Fin n),
      (∀ a ∈ T, ∀ a' ∈ T, SmoothIsotopic (d a) (d a') → a = a') ∧
        ∀ a, ∃ t ∈ T, SmoothIsotopic (d a) (d t) := by
    obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun T : Finset (Fin n) =>
        ∀ a ∈ T, ∀ a' ∈ T, SmoothIsotopic (d a) (d a') → a = a') Finset.card
      ⟨∅, by simp⟩
    have hT := (Finset.mem_filter.1 hTmem).2
    refine ⟨T, hT, fun a => ?_⟩
    by_cases ha : a ∈ T
    · exact ⟨a, ha, SmoothIsotopic.refl _⟩
    by_contra hcon
    push Not at hcon
    have hins : insert a T ∈ Finset.univ.filter fun T : Finset (Fin n) =>
        ∀ a ∈ T, ∀ a' ∈ T, SmoothIsotopic (d a) (d a') → a = a' := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun b hb b' hb' hbb' => ?_⟩
      rcases Finset.mem_insert.1 hb with hba | hb
      · rcases Finset.mem_insert.1 hb' with hb'a | hb'
        · rw [hba, hb'a]
        · rw [hba] at hbb'
          exact absurd hbb' (hcon b' hb')
      · rcases Finset.mem_insert.1 hb' with hb'a | hb'
        · rw [hb'a] at hbb'
          exact absurd hbb'.symm (hcon b hb)
        · exact hT b hb b' hb' hbb'
    have h1 := hTmax _ hins
    rw [Finset.card_insert_of_notMem ha] at h1
    omega
  set e : Fin T.card → Fin n := fun i => (T.equivFin.symm i : Fin n) with he
  have heinj : Function.Injective e := fun i j h => T.equivFin.symm.injective (Subtype.ext h)
  have heT : ∀ i, e i ∈ T := fun i => (T.equivFin.symm i).2
  have hsurj : ∀ t ∈ T, ∃ i, e i = t := fun t ht => ⟨T.equivFin ⟨t, ht⟩, by simp [he]⟩
  refine ⟨T.card, fun i => d (e i), fun i => Nat.card {a // SmoothIsotopic (d a) (d (e i))},
    componentTypes_of_family (fun a => (hd a).1) hdis hC (fun j => ⟨e j, rfl⟩)
      (fun j j' h => heinj (hT _ (heT j) _ (heT j') h)) (fun a => ?_) fun j => rfl⟩
  obtain ⟨t, ht, hat⟩ := hmax a
  obtain ⟨i, rfl⟩ := hsurj t ht
  exact ⟨i, hat⟩

/-! ### Two families of a class -/

section Two

variable {k k' : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ} {c' : Fin k' → Set F} {l' : Fin k' → ℕ}
  {α : SmoothMulticurveClass F}

/-- Two families that list the components of a class of smooth multicurves up to isotopy differ
by a renumbering and by isotopies of the curves: a bijection of the indices carries every curve
of the first family to an isotopic curve of the second with the same integer. -/
theorem exists_equiv_of_componentTypes
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j)
    (h' : ∃ C ∈ α, (∀ j, c' j ⊆ C ∧ IsSmoothSimpleClosedCurve (c' j)) ∧
      (∀ j j', SmoothIsotopic (c' j) (c' j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c' j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c' j)}.ncard = l' j) :
    ∃ σ : Fin k ≃ Fin k', ∀ j, SmoothIsotopic (c j) (c' (σ j)) ∧ l' (σ j) = l j := by
  obtain ⟨n, d, hd, hdis, hα, hc, hne, hmax, hl⟩ := exists_family_of_componentTypes h
  obtain ⟨n', d', hd', hdis', hα', hc', hne', hmax', hl'⟩ := exists_family_of_componentTypes h'
  obtain ⟨Φ, h1, h0, him⟩ := SmoothMulticurveClass.smoothIsotopic_of_mem hα hα'
  obtain ⟨e, he⟩ := exists_equiv_image_eq hd hd' hdis hdis' (timeDiffeo Φ h1 1) him
  have hiso : ∀ a, SmoothIsotopic (d a) (d' (e a)) := fun a => ⟨Φ, h1, h0, he a⟩
  have hex : ∀ j, ∃ j', SmoothIsotopic (c j) (c' j') := fun j => by
    obtain ⟨a, ha⟩ := hc j
    obtain ⟨j', hj'⟩ := hmax' (e a)
    exact ⟨j', ha ▸ (hiso a).trans hj'⟩
  have hex' : ∀ j', ∃ j, SmoothIsotopic (c' j') (c j) := fun j' => by
    obtain ⟨a', ha'⟩ := hc' j'
    obtain ⟨j, hj⟩ := hmax (e.symm a')
    have h2 := hiso (e.symm a')
    rw [e.apply_symm_apply] at h2
    exact ⟨j, ha' ▸ h2.symm.trans hj⟩
  choose τ hτ using hex
  choose τ' hτ' using hex'
  let σ : Fin k ≃ Fin k' :=
    ⟨τ, τ', fun j => (hne _ _ ((hτ j).trans (hτ' (τ j)))).symm,
      fun j' => (hne' _ _ ((hτ' j').trans (hτ (τ' j')))).symm⟩
  refine ⟨σ, fun j => ⟨hτ j, ?_⟩⟩
  rw [← hl j, ← hl' (σ j)]
  refine (Nat.card_congr (e.subtypeEquiv fun a => ?_)).symm
  exact ⟨fun h => (hiso a).symm.trans (h.trans (hτ j)),
    fun h => (hiso a).trans (h.trans (hτ j).symm)⟩

end Two

/-! ### Classes of curves -/

section Class

variable (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-- Isotopic smooth simple closed curves have the same class in the skein algebra. -/
theorem curveClass_eq_of_smoothIsotopic_curve {S S' : Set F} (hS : IsSmoothSimpleClosedCurve S)
    (h : SmoothIsotopic S S') : curveClass o R A S = curveClass o R A S' := by
  have h1 : (⋃ _ : Fin 1, S) = S := iUnion_const S
  have h2 := curveClass_eq_of_smoothIsotopic o R A (c := fun _ : Fin 1 => S) (fun _ => hS)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (D := S') (h1.symm ▸ h)
  rwa [h1] at h2

/-- The classes of two disjoint smooth simple closed curves commute in the skein algebra. -/
theorem commute_curveClass_of_disjoint {S S' : Set F} (hS : IsSmoothSimpleClosedCurve S)
    (hS' : IsSmoothSimpleClosedCurve S') (h : Disjoint S S') :
    Commute (curveClass o R A S) (curveClass o R A S') := by
  rw [curveClass_of_forall_isInteriorPoint o R A fun x hx => hS.isInteriorPoint hx,
    curveClass_of_forall_isInteriorPoint o R A fun x hx => hS'.isInteriorPoint hx]
  exact SkeinAlgebra.commute_mk_ofSet_prod o R A _ _ h

/-- Polynomials in the classes of two disjoint smooth simple closed curves commute. -/
theorem commute_aeval_curveClass_of_disjoint {S S' : Set F} (hS : IsSmoothSimpleClosedCurve S)
    (hS' : IsSmoothSimpleClosedCurve S') (h : Disjoint S S') (p q : Polynomial R) :
    Commute (Polynomial.aeval (curveClass o R A S) p)
      (Polynomial.aeval (curveClass o R A S') q) := by
  have hc := commute_curveClass_of_disjoint o R A hS hS' h
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    ((hc.pow_pow a b).smul_left _).smul_right _

variable {k k' : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ} {c' : Fin k' → Set F} {l' : Fin k' → ℕ}
  {α : SmoothMulticurveClass F}

/-- For two families that list the components of a class of smooth multicurves up to isotopy,
the products of the polynomials `p (l j)` in the classes of the curves `c j` are equal: such a
product depends on the class alone. -/
theorem prod_aeval_eq_of_componentTypes (p : ℕ → Polynomial R)
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j)
    (h' : ∃ C ∈ α, (∀ j, c' j ⊆ C ∧ IsSmoothSimpleClosedCurve (c' j)) ∧
      (∀ j j', SmoothIsotopic (c' j) (c' j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c' j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c' j)}.ncard = l' j) :
    (List.ofFn fun j => Polynomial.aeval (curveClass o R A (c j)) (p (l j))).prod =
      (List.ofFn fun j => Polynomial.aeval (curveClass o R A (c' j)) (p (l' j))).prod := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_componentTypes h h'
  obtain ⟨C, -, hcomp, -⟩ := h
  have hdis' := fun i j (hij : i ≠ j) => disjoint_of_componentTypes h' hij
  obtain ⟨C', -, hcomp', -⟩ := h'
  refine List.prod_ofFn_eq_of_equiv σ _ _ (fun j => ?_) fun i j hij => ?_
  · rw [(hσ j).2, curveClass_eq_of_smoothIsotopic_curve o R A (hcomp j).2 (hσ j).1]
  · exact commute_aeval_curveClass_of_disjoint o R A (hcomp' i).2 (hcomp' j).2 (hdis' i j hij) _ _

/-- A multicurve of a class is, in the skein algebra, the product of the powers of the curves of
a family that lists the components of the class up to isotopy, with the integers of the family
as exponents. -/
theorem curveClass_eq_prod_pow_of_componentTypes
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j)
    {C : Set F} (hC : C ∈ α) :
    curveClass o R A C = (List.ofFn fun j => curveClass o R A (c j) ^ l j).prod := by
  classical
  obtain ⟨n, d, hd, hdis, hα, hc, hne, hmax, hl⟩ := exists_family_of_componentTypes h
  rw [← curveClass_eq_of_smoothIsotopic o R A hd hdis
    (SmoothMulticurveClass.smoothIsotopic_of_mem hα hC), curveClass_iUnion o R A hd hdis]
  choose s hs using hc
  choose t ht using hmax
  have hsinj : Function.Injective s := fun j j' hjj' => hne j j' (by
    rw [hs j, hs j', hjj']
    exact SmoothIsotopic.refl _)
  have hcomm : ∀ a a', Commute (curveClass o R A (d a)) (curveClass o R A (d a')) :=
    fun a a' => by
      rcases eq_or_ne a a' with rfl | hne'
      · exact Commute.refl _
      · exact commute_curveClass_of_disjoint o R A (hd a) (hd a') (hdis hne')
  have hx : ∀ a, curveClass o R A (d a) = curveClass o R A (d (s (t a))) := fun a => by
    rw [← hs (t a)]
    exact curveClass_eq_of_smoothIsotopic_curve o R A (hd a) (ht a)
  have key := List.prod_ofFn_comp_eq_prod_pow_card (fun a => curveClass o R A (d a)) hcomm
    (fun a => s (t a)) s hsinj fun a => ⟨t a, rfl⟩
  rw [show (fun a => curveClass o R A (d a)) = fun a => curveClass o R A (d (s (t a))) from
    funext hx, key]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  rw [← hs j]
  congr 1
  rw [← hl j, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun a _ => ?_)
  constructor
  · intro h1
    rw [← hsinj h1]
    exact ht a
  · intro h1
    exact congrArg s (hne _ _ ((ht a).symm.trans h1))

end Class

/-! ### Examples of families -/

section Examples

variable {k : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ}

/-- The class of the empty multicurve: the empty family lists its components. -/
theorem componentTypes_empty (h : IsSmoothMulticurve (∅ : Set F)) (hk : k = 0) :
    ∃ C ∈ SmoothMulticurveClass.mk ∅ h, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j := by
  subst hk
  refine componentTypes_of_family (d := fun a : Fin 0 => a.elim0) (fun a => a.elim0)
    (fun a => a.elim0) ?_ (fun j => j.elim0) (fun j => j.elim0) (fun a => a.elim0)
    fun j => j.elim0
  rw [iUnion_of_empty]
  exact ⟨h, rfl⟩

/-- A family that lists the components of the class of the empty multicurve is empty. -/
theorem eq_zero_of_componentTypes_empty (h : IsSmoothMulticurve (∅ : Set F))
    (hc : ∃ C ∈ SmoothMulticurveClass.mk ∅ h, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j) :
    k = 0 := by
  obtain ⟨σ, -⟩ := exists_equiv_of_componentTypes hc
    (componentTypes_empty (c := fun a : Fin 0 => a.elim0) (l := fun a => a.elim0) h rfl)
  exact Fin.equiv_iff_eq.1 ⟨σ⟩

/-- The class of a smooth simple closed curve that bounds no smooth disc: the curve with the
integer `1` lists its components. -/
theorem componentTypes_curve {S : Set F} (hS : IsSmoothSimpleClosedCurve S)
    (h : IsSmoothMulticurve S) (hk : k = 1) (hc : ∀ j, c j = S) (hl : ∀ j, l j = 1) :
    ∃ C ∈ SmoothMulticurveClass.mk S h, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j := by
  subst hk
  refine componentTypes_of_family (d := fun _ : Fin 1 => S) (fun _ => hS)
    (fun a b hab => absurd (Subsingleton.elim a b) hab) ?_ (fun j => ⟨0, hc j⟩)
    (fun j j' _ => Subsingleton.elim j j') (fun a => ⟨0, (hc 0).symm ▸ SmoothIsotopic.refl S⟩)
    fun j => ?_
  · rw [iUnion_const]
    exact ⟨h, rfl⟩
  · rw [hl j, hc j]
    have e : {_a : Fin 1 // SmoothIsotopic S S} ≃ Fin 1 :=
      Equiv.subtypeUnivEquiv fun _ => SmoothIsotopic.refl S
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The class of two disjoint isotopic curves: one of them with the integer `2` lists its
components. -/
theorem componentTypes_union_of_smoothIsotopic {S S' : Set F} (hS : IsSmoothSimpleClosedCurve S)
    (hS' : IsSmoothSimpleClosedCurve S') (hdis : Disjoint S S') (hiso : SmoothIsotopic S S')
    (h : IsSmoothMulticurve (S ∪ S')) (hk : k = 1) (hc : ∀ j, c j = S) (hl : ∀ j, l j = 2) :
    ∃ C ∈ SmoothMulticurveClass.mk (S ∪ S') h, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j := by
  subst hk
  have hd : ∀ b : Bool, IsSmoothSimpleClosedCurve (cond b S S') := fun b => by
    cases b
    · exact hS'
    · exact hS
  have hall : ∀ b : Bool, SmoothIsotopic (cond b S S') S := fun b => by
    cases b
    · exact hiso.symm
    · exact SmoothIsotopic.refl S
  refine componentTypes_of_family (d := fun b : Bool => cond b S S') hd (fun a b hab => ?_) ?_
    (fun j => ⟨true, hc j⟩) (fun j j' _ => Subsingleton.elim j j')
    (fun a => ⟨0, (hc 0).symm ▸ hall a⟩) fun j => ?_
  · cases a <;> cases b
    · exact absurd rfl hab
    · exact hdis.symm
    · exact hdis
    · exact absurd rfl hab
  · rw [← union_eq_iUnion]
    exact ⟨h, rfl⟩
  · rw [hl j, hc j]
    have e : {b : Bool // SmoothIsotopic (cond b S S') S} ≃ Bool := Equiv.subtypeUnivEquiv hall
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The class of two disjoint curves that are not isotopic: the two curves with the integers `1`
list its components. -/
theorem componentTypes_union_of_not_smoothIsotopic {S S' : Set F}
    (hS : IsSmoothSimpleClosedCurve S) (hS' : IsSmoothSimpleClosedCurve S')
    (hdis : Disjoint S S') (hiso : ¬ SmoothIsotopic S S') (h : IsSmoothMulticurve (S ∪ S'))
    {c : Fin 2 → Set F} {l : Fin 2 → ℕ} (h0 : c 0 = S) (h1 : c 1 = S') (hl : ∀ j, l j = 1) :
    ∃ C ∈ SmoothMulticurveClass.mk (S ∪ S') h, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j := by
  have hd : ∀ b : Bool, IsSmoothSimpleClosedCurve (cond b S S') := fun b => by
    cases b
    · exact hS'
    · exact hS
  have hiso' : ¬ SmoothIsotopic S' S := fun h' => hiso h'.symm
  refine componentTypes_of_family (d := fun b : Bool => cond b S S') hd (fun a b hab => ?_) ?_
    (Fin.forall_fin_two.2 ⟨⟨true, h0⟩, ⟨false, h1⟩⟩) ?_ (fun a => ?_) fun j => ?_
  · cases a <;> cases b
    · exact absurd rfl hab
    · exact hdis.symm
    · exact hdis
    · exact absurd rfl hab
  · rw [← union_eq_iUnion]
    exact ⟨h, rfl⟩
  · intro j j' hjj'
    fin_cases j <;> fin_cases j'
    · rfl
    · exact absurd (h0 ▸ h1 ▸ hjj') hiso
    · exact absurd (h0 ▸ h1 ▸ hjj') hiso'
    · rfl
  · cases a
    · exact ⟨1, h1.symm ▸ SmoothIsotopic.refl S'⟩
    · exact ⟨0, h0.symm ▸ SmoothIsotopic.refl S⟩
  · rw [hl j, Nat.card_eq_one_iff_exists]
    fin_cases j
    · refine ⟨⟨true, h0.symm ▸ SmoothIsotopic.refl S⟩, fun y => Subtype.ext ?_⟩
      obtain ⟨b, hb⟩ := y
      cases b
      · exact absurd (h0 ▸ hb) hiso'
      · rfl
    · refine ⟨⟨false, h1.symm ▸ SmoothIsotopic.refl S'⟩, fun y => Subtype.ext ?_⟩
      obtain ⟨b, hb⟩ := y
      cases b
      · rfl
      · exact absurd (h1 ▸ hb) hiso

end Examples

/-! ### Parallel copies -/

/-- The centre lines of a family of bands of the surface which bound no smooth disc and are
pairwise not isotopic, with positive integers, list the components of the class of their
parallel copies up to isotopy. -/
theorem componentTypes_pushoff {n : ℕ} {b : Fin n → ℝ × ℝ → F} (hb : IsBandFamily (𝓡∂ 2) b)
    (hdisc : ∀ i, ¬ BoundsSmoothDisk (bandLevel (b i) 0))
    (hne : ∀ i j, SmoothIsotopic (bandLevel (b i) 0) (bandLevel (b j) 0) → i = j)
    {l : Fin n → ℕ} (hl : ∀ i, 1 ≤ l i) {c : Fin n → Set F} (hc : ∀ i, c i = bandLevel (b i) 0)
    {α : SmoothMulticurveClass F}
    (hα : α = SmoothMulticurveClass.mk (pushoff b l) (isSmoothMulticurve_pushoff hb hdisc l)) :
    ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j := by
  subst hα
  obtain rfl : c = fun i => bandLevel (b i) 0 := funext hc
  have hle : ∀ a : (Σ i : Fin n, Fin (l i)), |(a.2 : ℝ) / (2 * l a.1)| ≤ 1 / 2 := fun a =>
    abs_pushoffLevel_le a.2
  have hle1 : ∀ a : (Σ i : Fin n, Fin (l i)), |(a.2 : ℝ) / (2 * l a.1)| ≤ 1 := fun a =>
    (hle a).trans (by norm_num)
  have hiso : ∀ a : (Σ i : Fin n, Fin (l i)),
      SmoothIsotopic (bandLevel (b a.1) ((a.2 : ℝ) / (2 * l a.1))) (bandLevel (b a.1) 0) :=
    fun a => smoothIsotopic_bandLevel_zero hb a.1 (hle a)
  refine componentTypes_of_family
    (d := fun a : (Σ i : Fin n, Fin (l i)) => bandLevel (b a.1) ((a.2 : ℝ) / (2 * l a.1)))
    (fun a => isSmoothSimpleClosedCurve_bandLevel hb a.1 (hle1 a)) (fun a a' haa' => ?_)
    ⟨isSmoothMulticurve_pushoff hb hdisc l, rfl⟩ (fun j => ⟨⟨j, ⟨0, hl j⟩⟩, ?_⟩) hne
    (fun a => ⟨a.1, hiso a⟩) fun j => ?_
  · refine disjoint_bandLevel hb (hle1 a) (hle1 a') ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨i, m⟩ := a
    obtain ⟨i', m'⟩ := a'
    obtain rfl : i = i' := hcon.1
    exact haa' (congrArg _ (pushoffLevel_injective (l i) hcon.2))
  · show bandLevel (b j) 0 = bandLevel (b j) (((0 : ℕ) : ℝ) / (2 * (l j : ℝ)))
    rw [Nat.cast_zero, zero_div]
  · have e : {a : (Σ i : Fin n, Fin (l i)) //
        SmoothIsotopic (bandLevel (b a.1) ((a.2 : ℝ) / (2 * l a.1))) (bandLevel (b j) 0)} ≃
        Fin (l j) :=
      (Equiv.subtypeEquivRight fun a =>
        ⟨fun h => hne _ _ ((hiso a).symm.trans h), fun h => h ▸ hiso a⟩).trans
        (Equiv.sigmaSubtype j)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On an oriented surface, for a smooth simple closed curve `S` that bounds no smooth disc and
every `m ≥ 1` there is a class of smooth multicurves whose components are listed, up to isotopy,
by `S` with the integer `m`: the class of `m` parallel copies of `S`. -/
theorem exists_componentTypes_parallel (o : Manifold.Orientation (𝓡∂ 2) F) {S : Set F}
    (hS : IsSmoothSimpleClosedCurve S) (hdisc : ¬ BoundsSmoothDisk S) {m : ℕ} (hm : 1 ≤ m)
    {c : Fin 1 → Set F} {l : Fin 1 → ℕ} (hc : ∀ j, c j = S) (hl : ∀ j, l j = m) :
    ∃ α : SmoothMulticurveClass F,
      ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j := by
  obtain ⟨b, hb, hlev⟩ := exists_isBandFamily_bandLevel_eq o (c := fun _ : Fin 1 => S)
    (fun _ => hS) fun i j hij => absurd (Subsingleton.elim i j) hij
  exact ⟨_, componentTypes_pushoff hb (fun i => (hlev i).symm ▸ hdisc)
    (fun i j _ => Subsingleton.elim i j) (fun i => (hl i).symm ▸ hm)
    (fun i => (hc i).trans (hlev i).symm) rfl⟩

/-! ### The basis of Chebyshev products -/

section Basis

variable (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-- Lowering the integers of a family that lists the components of a class of smooth multicurves
up to isotopy, some of them possibly to `0`, gives a family for another class: the class of the
parallel copies of the curves whose integer is not `0`.  The monomial of the new family is the
monomial of the old curves with the lowered integers. -/
theorem exists_componentTypes_of_le {k : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ}
    {α : SmoothMulticurveClass F}
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j)
    (j : Fin k → ℕ) :
    ∃ (α' : SmoothMulticurveClass F) (k' : ℕ) (c' : Fin k' → Set F) (l' : Fin k' → ℕ),
      (∃ C ∈ α', (∀ j, c' j ⊆ C ∧ IsSmoothSimpleClosedCurve (c' j)) ∧
        (∀ j j', SmoothIsotopic (c' j) (c' j') → j = j') ∧
        (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c' j)) ∧
        ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c' j)}.ncard = l' j) ∧
      (List.ofFn fun i => curveClass o R A (c' i) ^ l' i).prod =
        (List.ofFn fun i => curveClass o R A (c i) ^ j i).prod ∧
      (List.ofFn l').sum = (List.ofFn j).sum := by
  classical
  set L : List (Fin k) := (List.finRange k).filter fun i => decide (1 ≤ j i) with hL
  have hmem : ∀ a ∈ L, 1 ≤ j a := fun a ha => by
    rw [hL, List.mem_filter] at ha
    simpa using ha.2
  have hinj : Function.Injective L.get :=
    List.nodup_iff_injective_get.1 ((List.nodup_finRange k).filter _)
  obtain ⟨C, hC, hcomp, hne, -⟩ := id h
  obtain ⟨b, hb, hlev⟩ := exists_isBandFamily_bandLevel_eq o
    (c := fun t : Fin L.length => c (L.get t)) (fun t => (hcomp _).2)
    fun t t' htt => disjoint_of_componentTypes h fun e => htt (hinj e)
  have hdisc : ∀ t, ¬ BoundsSmoothDisk (bandLevel (b t) 0) := fun t => by
    rw [hlev t]
    exact not_boundsSmoothDisk_of_componentTypes h _
  refine ⟨SmoothMulticurveClass.mk _ (isSmoothMulticurve_pushoff hb hdisc fun t => j (L.get t)),
    L.length, fun t => c (L.get t), fun t => j (L.get t),
    componentTypes_pushoff hb hdisc (fun t t' htt => ?_) (fun t => hmem _ (List.get_mem L t))
      (fun t => (hlev t).symm) rfl, ?_, ?_⟩
  · rw [hlev t, hlev t'] at htt
    exact hinj (hne _ _ htt)
  · rw [List.ofFn_comp_get L fun i => curveClass o R A (c i) ^ j i, hL,
      List.prod_map_filter_of_eq_one, List.ofFn_eq_map]
    intro i _ hi
    have hj : j i = 0 := by simpa using hi
    rw [hj, pow_zero]
  · rw [List.ofFn_comp_get L j, hL, List.sum_map_filter_of_eq_zero, List.ofFn_eq_map]
    intro i _ hi
    simpa using hi

/-- The products of Chebyshev polynomials in the curves of the classes of smooth multicurves form
a basis of the skein algebra of an oriented surface: there is a basis, indexed by the classes,
whose member at a class is the product of the polynomials `C_(l j)` (`C_0 = 2`, `C_1 = X`) in the
classes of the curves `c j`, for every family that lists the components of the class up to
isotopy. -/
theorem exists_basis_prod_aeval_C_of_componentTypes :
    ∃ b : Module.Basis (SmoothMulticurveClass F) R (SkeinModule (thickenedOrientation o) R A),
      ∀ (α : SmoothMulticurveClass F) (k : ℕ) (c : Fin k → Set F) (l : Fin k → ℕ),
        (∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
        (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
        (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
        ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j) →
        b α = (List.ofFn fun j => Polynomial.aeval (curveClass o R A (c j))
          (Polynomial.Chebyshev.C R (l j))).prod := by
  classical
  obtain ⟨β, hβ⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  choose K c l hcl using fun α : SmoothMulticurveClass F => exists_componentTypes α
  have hsum : ∀ (α : SmoothMulticurveClass F) (k' : ℕ) (c' : Fin k' → Set F) (l' : Fin k' → ℕ),
      (∃ C ∈ α, (∀ j, c' j ⊆ C ∧ IsSmoothSimpleClosedCurve (c' j)) ∧
        (∀ j j', SmoothIsotopic (c' j) (c' j') → j = j') ∧
        (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c' j)) ∧
        ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c' j)}.ncard = l' j) →
      (List.ofFn l').sum = (List.ofFn (l α)).sum := fun α k' c' l' h' => by
    obtain ⟨σ, hσ⟩ := exists_equiv_of_componentTypes h' (hcl α)
    rw [List.sum_ofFn, List.sum_ofFn]
    exact Fintype.sum_equiv σ _ _ fun i => ((hσ i).2).symm
  have hmon : ∀ α, β α = (List.ofFn fun j => curveClass o R A (c α j) ^ l α j).prod := fun α => by
    obtain ⟨C, hC⟩ := α.exists_mem
    rw [hβ α C hC]
    exact curveClass_eq_prod_pow_of_componentTypes o R A (hcl α) hC
  obtain ⟨b', hb'⟩ := ThreadedBasis.exists_basis_prod_aeval_C β
    (fun α => (List.ofFn (l α)).sum)
    (fun α => (List.finRange (K α)).map
      (Sigma.mk (β := fun α : SmoothMulticurveClass F => Fin (K α)) α))
    (fun _ s => curveClass o R A (c s.1 s.2))
    (fun _ s => l s.1 s.2)
    (fun α => (List.nodup_finRange _).map sigma_mk_injective)
    (fun α s hs => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
      exact one_le_of_componentTypes (hcl α) i)
    (fun α => by
      rw [hmon, List.map_map, List.ofFn_eq_map]
      rfl)
    (fun α j hj hlt => by
      obtain ⟨α', k', c', l', h', hprod, hs⟩ :=
        exists_componentTypes_of_le o R A (hcl α) fun i => j ⟨α, i⟩
      refine ⟨α', ?_, ?_⟩
      · rw [← hsum α' k' c' l' h', hs, List.sum_ofFn, List.sum_ofFn]
        obtain ⟨s, hs', hlt'⟩ := hlt
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs'
        exact Finset.sum_lt_sum
          (fun i' _ => hj _ (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩))
          ⟨i, Finset.mem_univ i, hlt'⟩
      · obtain ⟨C', hC'⟩ := α'.exists_mem
        rw [hβ α' C' hC', curveClass_eq_prod_pow_of_componentTypes o R A h' hC', hprod,
          List.map_map, List.ofFn_eq_map]
        rfl)
  refine ⟨b', fun α k' c' l' h' => ?_⟩
  rw [hb', List.map_map, ← prod_aeval_eq_of_componentTypes o R A
    (fun m => Polynomial.Chebyshev.C R m) (hcl α) h', List.ofFn_eq_map]
  rfl

end Basis

end Skein
