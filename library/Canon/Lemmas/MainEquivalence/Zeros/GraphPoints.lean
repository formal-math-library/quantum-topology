import Canon.Lemmas.ClassicalLanglands.GraphsIdeal
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Ideals on flat covers, and the graphs in a union of graphs

An ideal on a scheme is known from its inverse image on a flat cover. Over an integral base a graph
that lies in a union of graphs is one of them.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.eq_of_comap_eq`
* `ClassicalLanglands.exists_eq_of_graphsIdeal_le`
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry

/-- In a flat algebra an element that becomes a member of an ideal is one after multiplication by
elements that generate the unit ideal. -/
theorem Ideal.map_eq_top_of_flat {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : φ.Flat) {J c : Ideal A} {a : A} (ha : φ a ∈ J.map φ) (hc : ∀ r, a * r ∈ J → r ∈ c) :
    c.map φ = ⊤ := by
  algebraize [φ]
  have h : φ a ∈ J • Submodule.span A (Set.range (id : B → B)) := by
    rw [Set.range_id, Submodule.span_univ, Ideal.smul_top_eq_map]
    exact ha
  obtain ⟨b, hb, h⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum J _ _).1 h
  let s := b.support
  obtain ⟨n, d, y, hy, hd⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := B)
    (f := fun i : Option s ↦ i.elim a fun i ↦ -b i) (x := fun i ↦ i.elim 1 fun i ↦ i) (by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, neg_smul, Finset.sum_neg_distrib]
      rw [Finset.sum_coe_sort s fun x ↦ b x • x, Algebra.smul_def, mul_one, add_neg_eq_zero]
      exact h.symm)
  rw [Ideal.eq_top_iff_one, show (1 : B) = _ from hy none]
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc _ ?_))
  have h' := hd j
  rw [Fintype.sum_option] at h'
  rw [show a * d none j = _ from eq_neg_of_add_eq_zero_left h']
  exact neg_mem (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (neg_mem (hb _)))

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f] {I J : Y.IdealSheafData}

/-- **Ideals are known on flat covers.** -/
theorem le_of_comap_le (h : I.comap f ≤ J.comap f) : I ≤ J := by
  intro U a ha
  let c : Ideal Γ(Y, U) := Submodule.comap (LinearMap.mulLeft Γ(Y, U) a) (J.ideal U)
  suffices c = ⊤ by simpa [c] using (Ideal.eq_top_iff_one _).1 this
  by_contra hc
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal c hc
  obtain ⟨x, hx⟩ := f.surjective (U.2.fromSpec ⟨m, hm.isPrime⟩)
  have hxU : f x ∈ U.1 := by
    rw [hx, ← SetLike.mem_coe, ← U.2.range_fromSpec]
    exact ⟨_, rfl⟩
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U.1) hxU
  replace hVU : V ≤ f ⁻¹ᵁ U.1 := hVU
  have hflat : (f.appLE U.1 V hVU).hom.Flat :=
    HasRingHomProperty.appLE @Flat f inferInstance U ⟨V, hV⟩ hVU
  have hmap (K : Y.IdealSheafData) := ideal_comap_eq_map K f U ⟨V, hV⟩ hVU
  have ha' : (f.appLE U.1 V hVU).hom a ∈ (J.ideal U).map (f.appLE U.1 V hVU).hom :=
    hmap J ▸ h ⟨V, hV⟩ (hmap I ▸ Ideal.mem_map_of_mem _ ha)
  have htop := Ideal.map_eq_top_of_flat hflat ha' (c := c) fun _ hr ↦ hr
  have hp := IsAffineOpen.comap_primeIdealOf_appLE U.1 U.2 V hV hVU hxV
  have hm' : U.2.primeIdealOf ⟨f x, hxU⟩ = ⟨m, hm.isPrime⟩ :=
    U.2.isOpenImmersion_fromSpec.base_open.injective ((U.2.fromSpec_primeIdealOf _).trans hx)
  refine (hV.primeIdealOf ⟨x, hxV⟩).2.ne_top (top_le_iff.1 (htop.ge.trans ?_))
  refine Ideal.map_le_iff_le_comap.2 ?_
  exact hcm.trans (congrArg PrimeSpectrum.asIdeal (hp.trans hm')).ge

/-- Ideals with the same inverse image on a flat cover are equal. -/
theorem eq_of_comap_eq (h : I.comap f = J.comap f) : I = J :=
  (le_of_comap_le f h.le).antisymm (le_of_comap_le f h.ge)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace ClassicalLanglands

open Limits (pullback pullback.lift pullback.lift_fst pullback.lift_snd pullback.snd pullback.fst)

variable {B : Scheme.{u}} {X S : Over B} [IsSeparated X.hom] {x y : S ⟶ X}

/-- A point is known from the ideal of its graph. -/
theorem eq_of_ker_graph_le
    (h : (pullback.lift x.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom).ker ≤
      (pullback.lift y.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom).ker) :
    x = y := by
  have := isClosedImmersion_graph x
  have h₁ := IsClosedImmersion.lift_fac _ _ h
  have h₂ := congrArg (· ≫ pullback.snd X.hom S.hom) h₁
  simp only [Category.assoc, pullback.lift_snd, Category.comp_id] at h₂
  rw [h₂, Category.id_comp] at h₁
  ext1
  have h₃ := congrArg (· ≫ pullback.fst X.hom S.hom) h₁
  simp only [pullback.lift_fst] at h₃
  exact h₃

/-- Over an integral base a graph in a union of graphs is one of them. -/
theorem exists_eq_of_graphsIdeal_le [IsIntegral S.left] {ι : Type v} [Fintype ι] (x : ι → (S ⟶ X))
    (h : graphsIdeal x ≤ graphsIdeal fun _ : Unit ↦ y) : ∃ i, x i = y := by
  let Γ (z : S ⟶ X) : S.left ⟶ pullback X.hom S.hom := pullback.lift z.left (𝟙 S.left) (by simp)
  have hy : Γ y (genericPoint S.left) ∈ (graphsIdeal x).support :=
    Scheme.IdealSheafData.support_antitone h <| by
      rw [← SetLike.mem_coe, support_graphsIdeal]
      exact Set.mem_iUnion.2 ⟨(), _, rfl⟩
  rw [← SetLike.mem_coe, support_graphsIdeal] at hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
  refine ⟨i, eq_of_ker_graph_le ?_⟩
  have := isClosedImmersion_graph (x i)
  have hker : (Γ (x i)).ker.comap (Γ y) = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff, Scheme.IdealSheafData.support_comap,
      ← top_le_iff]
    have hc := (TopologicalSpace.Closeds.preimage (Γ (x i)).ker.support (Γ y).continuous).isClosed
    have hg : genericPoint S.left ∈
        TopologicalSpace.Closeds.preimage (Γ (x i)).ker.support (Γ y).continuous := by
      refine (?_ : Γ y (genericPoint S.left) ∈ ((Γ (x i)).ker.support : Set _))
      rw [Scheme.Hom.support_ker]
      exact subset_closure hi
    exact fun z _ ↦ (genericPoint_specializes z).mem_closed hc hg
  exact (Scheme.IdealSheafData.le_map_iff_comap_le.2 hker.le).trans_eq
    (Scheme.IdealSheafData.map_bot _)

end ClassicalLanglands
