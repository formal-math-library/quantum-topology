/-
Cells and two-dimensional cells of a system of null sites as sets of sites.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.Facets
import Canon.Lemmas.SpineCalculus.Filling.ConeTriangulation

/-!
# Cells as finite sets of sites

A cell is the set of the sites in contact with a vertex vector, which it determines. Two cells
with at least three common sites meet in a two-dimensional cell, which lies in no third cell; the
difference of their vectors is a linear form that is zero there and has opposite signs on the two
cells.

## Main definitions

* `SpineCalculus.Filling.IsCellSet`, `centre`: cells and their vectors.
* `SpineCalculus.Filling.IsTwoCell`, `facetForm`: two-dimensional cells and their forms.
* `SpineCalculus.Filling.siteMean`: the mean vector of a set of sites.

## Main results

* `SpineCalculus.Filling.eq_or_eq_of_subset`: a two-dimensional cell is in two cells only.
* `SpineCalculus.Filling.exists_twoCell`: every facet of a cell is a two-dimensional cell.
-/

noncomputable section

open Finsupp Set Hyperbolic Hyperbolic.SiteCells SpineCalculus.EpsteinPenner

namespace SpineCalculus.Filling

variable {ι : Type*} (S : Sites ι)

/-- The set of sites is that of a cell. -/
def IsCellSet (A : Finset ι) : Prop := ∃ x, IsVertex S x ∧ EpsteinPenner.contact S x = A

open Classical in
/-- The vector of a cell. -/
def centre (A : Finset ι) : Space := if h : IsCellSet S A then h.choose else 0

/-- The linear form separating two cells. -/
def facetForm (A B : Finset ι) : Space →ₗ[ℝ] ℝ := polar (centre S B - centre S A)

/-- The set of sites is that of a two-dimensional cell. -/
def IsTwoCell [DecidableEq ι] (F : Finset ι) : Prop :=
  ∃ A B, IsCellSet S A ∧ IsCellSet S B ∧ A ≠ B ∧ A ∩ B = F ∧ 3 ≤ F.card

/-- The mean of the vectors of a set of sites. -/
def siteMean (A : Finset ι) : Space := (A.card : ℝ)⁻¹ • ∑ a ∈ A, S.site a

variable {S} {A B : Finset ι}

namespace IsCellSet

variable (hA : IsCellSet S A)

include hA

/-- The vector of a cell is a vertex with the cell as contact set. -/
theorem centre_spec : IsVertex S (centre S A) ∧ EpsteinPenner.contact S (centre S A) = A := by
  rw [centre, dif_pos hA]
  exact hA.choose_spec

/-- The vector of a cell has value one at its sites. -/
theorem value_centre {a : ι} (ha : a ∈ A) : S.value a (centre S A) = 1 :=
  mem_contact.1 (hA.centre_spec.2.symm ▸ ha : a ∈ EpsteinPenner.contact S (centre S A))

/-- At the other sites its value is larger. -/
theorem one_lt_value_centre {a : ι} (ha : a ∉ A) : 1 < S.value a (centre S A) := by
  refine lt_of_le_of_ne (hA.centre_spec.1.1 a) fun h => ha ?_
  have := mem_contact.2 h.symm
  rwa [hA.centre_spec.2, Finset.mem_coe] at this

/-- The sites of a cell span. -/
theorem span_eq_top : Submodule.span ℝ (S.site '' A) = ⊤ := by
  have := hA.centre_spec.1.2
  rwa [hA.centre_spec.2] at this

/-- A cell has at least four sites. -/
theorem four_le_card : 4 ≤ A.card := by
  have := hA.centre_spec.1.four_le_card
  rwa [hA.centre_spec.2, ncard_coe_finset] at this

/-- A set of sites determines the vector with value one there, if they span. -/
theorem eq_centre {x : Space} (hx : ∀ a ∈ A, S.value a x = 1) : x = centre S A := by
  refine sub_eq_zero.1 (eq_zero_of_forall_polar_eq_zero fun y => LinearMap.mem_ker.1 ?_)
  refine (Submodule.span_le.2 ?_ : Submodule.span ℝ (S.site '' A) ≤ _)
    (hA.span_eq_top.symm ▸ Submodule.mem_top)
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, polar_comm, map_sub]
  exact sub_eq_zero.2 ((hx a ha).trans (hA.value_centre ha).symm)

/-- A cell is no part of another one. -/
theorem eq_of_subset (hB : IsCellSet S B) (h : A ⊆ B) : A = B := by
  have := hA.eq_centre fun a ha => hB.value_centre (h ha)
  exact Finset.coe_injective (by rw [← hA.centre_spec.2, ← hB.centre_spec.2, this])

/-- The form of two cells at the sites of the first: not negative, zero at the common ones. -/
theorem facetForm_nonneg (hB : IsCellSet S B) {a : ι} (ha : a ∈ A) :
    0 ≤ facetForm S A B (S.site a) ∧ (facetForm S A B (S.site a) = 0 ↔ a ∈ B) := by
  have h : facetForm S A B (S.site a) = S.value a (centre S B) - 1 := by
    rw [facetForm, polar_comm, map_sub]
    exact congrArg _ (hA.value_centre ha)
  rw [h, sub_nonneg, sub_eq_zero]
  refine ⟨hB.centre_spec.1.1 a, fun h1 => by_contra fun hb => ?_, hB.value_centre⟩
  exact (hB.one_lt_value_centre hb).ne' h1

end IsCellSet

/-- The form changes sign with the order of the cells. -/
theorem facetForm_swap (z : Space) : facetForm S B A z = -facetForm S A B z := by
  simp [facetForm, map_sub]

/-- The form with the vectors of two cells is nonzero. -/
theorem IsCellSet.sub_ne_zero (hA : IsCellSet S A) (hB : IsCellSet S B) (hne : A ≠ B) :
    centre S B - centre S A ≠ 0 := fun h => hne <| Finset.coe_injective <| by
  rw [← hA.centre_spec.2, ← hB.centre_spec.2, _root_.sub_eq_zero.1 h]

variable (hnull : ∀ a, quad (S.site a) = 0)

include hnull

/-- Different sites pair to a positive number. -/
theorem polar_site_pos {a b : ι} (h : a ≠ b) : 0 < polar (S.site a) (S.site b) := by
  have := S.polar_lt h
  rwa [polar_self, hnull, mul_zero] at this

variable [DecidableEq ι]

/-- The common sites of two cells span the zero set of their form, of dimension three. -/
theorem span_inter_eq_ker (hA : IsCellSet S A) (hB : IsCellSet S B) (hne : A ≠ B)
    (h3 : 3 ≤ (A ∩ B).card) :
    Submodule.span ℝ (S.site '' (A ∩ B : Finset ι)) = LinearMap.ker (facetForm S A B) ∧
      Module.finrank ℝ (Submodule.span ℝ (S.site '' (A ∩ B : Finset ι))) = 3 := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h3
  have hd := hA.sub_ne_zero hB hne
  have h := span_eq_ker (S := S) hd (F := (A ∩ B : Finset ι)) hnull (fun u hu => ?_) ha hb hc hab
    hac hbc
  · refine ⟨h, ?_⟩
    rw [h]
    have h2 := LinearMap.finrank_range_add_finrank_ker (polar (centre S B - centre S A))
    have h3 : Module.finrank ℝ (LinearMap.range (polar (centre S B - centre S A))) = 1 := by
      refine le_antisymm ((Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ))
        (Nat.pos_of_ne_zero fun h0 => hd ?_)
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
      exact eq_zero_of_forall_polar_eq_zero fun z => by rw [h0]; rfl
    rw [finrank_space] at h2
    omega
  · rw [Finset.coe_inter] at hu
    rw [map_sub, sub_eq_zero, hB.value_centre hu.2, hA.value_centre hu.1]

/-- **A two-dimensional cell lies in two cells only.** -/
theorem eq_or_eq_of_subset (hA : IsCellSet S A) (hB : IsCellSet S B) (hne : A ≠ B)
    (h3 : 3 ≤ (A ∩ B).card) {C : Finset ι} (hC : IsCellSet S C) (hsub : A ∩ B ⊆ C) :
    C = A ∨ C = B := by
  by_contra! hcon
  obtain ⟨hvA, hcA⟩ := hA.centre_spec
  obtain ⟨hd, hpos, -, hzero⟩ := hvA.exists_separating hB.centre_spec.1
    fun h => hne (Finset.coe_injective (by rw [← hcA, ← hB.centre_spec.2, h]))
  have hset : {a ∈ EpsteinPenner.contact S (centre S A) |
      S.value a (centre S B - centre S A) = 0} = (A ∩ B : Finset ι) := by
    rw [hzero, hcA, hB.centre_spec.2, Finset.coe_inter]
  have := IsVertex.eq_of_facet hnull hvA hC.centre_spec.1 hd hpos
    (by rw [hset, ncard_coe_finset]; exact h3) (t := 1) (by simpa using hB.centre_spec.1) one_pos
    (by rw [hset, hC.centre_spec.2]; exact Finset.coe_subset.2 hsub)
    fun h => hcon.1 (Finset.coe_injective (by rw [← hcA, ← hC.centre_spec.2, h]))
  exact hcon.2 (Finset.coe_injective (by
    rw [← hB.centre_spec.2, ← hC.centre_spec.2, this, one_smul, add_sub_cancel]))

/-- **Every facet of a cell is a two-dimensional cell**, with another cell on its other side. -/
theorem exists_twoCell (hA : IsCellSet S A) {φ : Space →ₗ[ℝ] ℝ} (hφ : φ ≠ 0)
    (hpos : ∀ a ∈ A, 0 ≤ φ (S.site a)) {t : Finset ι} (htA : t ⊆ A) (ht : 3 ≤ t.card)
    (hzero : ∀ a ∈ t, φ (S.site a) = 0) :
    ∃ B, IsCellSet S B ∧ B ≠ A ∧ t ⊆ A ∩ B := by
  obtain ⟨d, rfl⟩ := exists_polar_eq φ
  have hd : d ≠ 0 := fun h => hφ (by rw [h, map_zero])
  obtain ⟨hvA, hcA⟩ := hA.centre_spec
  have hsub : (t : Set ι) ⊆
      {a ∈ EpsteinPenner.contact S (centre S A) | S.value a d = 0} := fun a ha =>
    ⟨hcA.symm ▸ htA ha, (polar_comm _ _).trans (hzero a ha)⟩
  obtain ⟨r, hr, hv, -, hinter⟩ := hvA.exists_neighbour hnull hd
    (fun a ha => ((polar_comm _ _).trans_ge (hpos a (Finset.mem_coe.1 (hcA ▸ ha)))))
    (ht.trans ((ncard_coe_finset t).symm.le.trans
      (ncard_le_ncard hsub (hvA.1.finite_contact.subset (sep_subset _ _)))))
  refine ⟨hv.1.finite_contact.toFinset, ⟨_, hv, by simp⟩, fun he => ?_, fun a ha => ?_⟩
  · have := hA.eq_centre (x := centre S A + r • d) fun a ha => by
      rw [← he, Finite.mem_toFinset] at ha
      exact mem_contact.1 ha
    exact hd ((smul_eq_zero.1 (add_eq_left.1 this)).resolve_left hr.ne')
  · have : a ∈ EpsteinPenner.contact S (centre S A) ∩
        EpsteinPenner.contact S (centre S A + r • d) := hinter ▸ hsub ha
    exact Finset.mem_inter.2 ⟨htA ha, (Finite.mem_toFinset _).2 this.2⟩

end SpineCalculus.Filling
