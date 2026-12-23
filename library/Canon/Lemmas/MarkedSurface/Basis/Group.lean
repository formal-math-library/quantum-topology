/-
A finite union of connected irreducible diagrams is the bangle of an integer lamination.
-/
import Canon.MarkedSurface.Lamination
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.Lemmas.MarkedSurface.SkeinBasic

/-!
# Grouping the curves of a diagram by ambient isotopy

Let a diagram on a marked surface `(S, M)` be a finite union of connected irreducible diagrams
that meet one another at most in marked points, and suppose that the class in the skein algebra
of such a union is the product of the classes of its members.  Then the class of the diagram is
the bangle of an integer lamination: its curves are one member for each ambient isotopy class of
members, and the weight of a curve is the number of members in its class
(`MarkedSurface.exists_isIntegerLamination_bangle_eq_of_parts`).  Only finite sets are involved:
ambient isotopy is an equivalence relation, and ambient isotopic diagrams have the same class.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- If a diagram is a finite union of connected irreducible diagrams that meet one another at
most in marked points, and the class of such a union is the product of the classes (`hprod`),
then its class is the bangle of an integer lamination: one curve for each ambient isotopy class
of the members, with the number of members of the class as weight. -/
theorem exists_isIntegerLamination_bangle_eq_of_parts {K : Set S} {𝒞 : Set (Set S)}
    (h𝒞 : 𝒞.Finite) (hK : ⋃₀ 𝒞 = K) (hd : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → C ∩ C' ⊆ M)
    (hirr : ∀ C ∈ 𝒞, IsIrreducible M C ∧ IsConnected (C \ M))
    (hprod : ∀ s : Finset (Set S), (∀ C ∈ s, IsCurveDiagram M C) →
      (∀ C ∈ s, ∀ C' ∈ s, C ≠ C' → C ∩ C' ⊆ M) →
      SkeinAlgebra.mk M (⋃ C ∈ s, C) = ∏ C ∈ s, SkeinAlgebra.mk M C) :
    ∃ μ : Set S →₀ ℕ, IsIntegerLamination M μ ∧ bangle M μ = SkeinAlgebra.mk M K := by
  classical
  have hmem : ∀ C, C ∈ h𝒞.toFinset ↔ C ∈ 𝒞 := fun C => h𝒞.mem_toFinset
  -- the members ambient isotopic to a given one, and a representative of each such class
  let cls : Set S → Finset (Set S) := fun C => h𝒞.toFinset.filter fun D => AmbientIsotopic M C D
  let pick : Finset (Set S) → Set S := fun t => if h : t.Nonempty then h.choose else ∅
  have hpick : ∀ t : Finset (Set S), t.Nonempty → pick t ∈ t := fun t ht => by
    simp only [pick, dif_pos ht]
    exact ht.choose_spec
  have hcls : ∀ C ∈ 𝒞, pick (cls C) ∈ 𝒞 ∧ AmbientIsotopic M C (pick (cls C)) := fun C hC => by
    have h := hpick (cls C)
      ⟨C, Finset.mem_filter.2 ⟨(hmem C).2 hC, exists_isotopy_refl M C⟩⟩
    exact ⟨(hmem _).1 (Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2⟩
  have hcongr : ∀ C D : Set S, AmbientIsotopic M C D → pick (cls C) = pick (cls D) :=
    fun C D hCD => by
      have h : cls C = cls D := Finset.filter_congr fun E _ =>
        ⟨fun hCE => exists_isotopy_trans (exists_isotopy_symm hCD) hCE,
          fun hDE => exists_isotopy_trans hCD hDE⟩
      rw [h]
  -- the lamination: every member contributes `1` to the weight of its representative
  let μ : Set S →₀ ℕ := ∑ C ∈ h𝒞.toFinset, Finsupp.single (pick (cls C)) 1
  have hsupp : ∀ D ∈ μ.support, ∃ C ∈ 𝒞, pick (cls C) = D := fun D hD => by
    by_contra hne
    refine Finsupp.mem_support_iff.1 hD ?_
    show (∑ C ∈ h𝒞.toFinset, Finsupp.single (pick (cls C)) 1) D = 0
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [Finsupp.single_apply, if_neg]
    exact fun h => hne ⟨C, (hmem C).1 hC, h⟩
  refine ⟨μ, ⟨fun D hD => ?_, fun D hD D' hD' hne => ?_⟩, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := hsupp D hD
    exact hirr _ (hcls C hC).1
  · obtain ⟨C, hC, rfl⟩ := hsupp D hD
    obtain ⟨C', hC', rfl⟩ := hsupp D' hD'
    refine ⟨hd _ (hcls C hC).1 _ (hcls C' hC').1 hne, fun hiso => hne ?_⟩
    exact hcongr C C' (exists_isotopy_trans (exists_isotopy_trans (hcls C hC).2 hiso)
      (exists_isotopy_symm (hcls C' hC').2))
  · have hcurve : ∀ C ∈ h𝒞.toFinset, IsCurveDiagram M C := fun C hC =>
      (hirr C ((hmem C).1 hC)).1.1
    have hunion : ⋃ C ∈ h𝒞.toFinset, C = K := by
      rw [← hK]
      ext x
      simp only [Set.mem_iUnion, Set.mem_sUnion, hmem, exists_prop]
    have hterm : ∀ C ∈ h𝒞.toFinset,
        (Finsupp.single (pick (cls C)) 1).prod (fun C a => SkeinAlgebra.mk M C ^ a) =
          SkeinAlgebra.mk M C := fun C hC => by
      rw [Finsupp.prod_single_index (h := fun C a => SkeinAlgebra.mk M C ^ a) (pow_zero _),
        pow_one]
      have h := hcls C ((hmem C).1 hC)
      exact (SkeinAlgebra.mk_eq_of_ambientIsotopic (hcurve C hC) (hirr _ h.1).1.1 h.2).symm
    show (∑ C ∈ h𝒞.toFinset, Finsupp.single (pick (cls C)) 1).prod
      (fun C a => SkeinAlgebra.mk M C ^ a) = SkeinAlgebra.mk M K
    rw [← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finset.prod_congr rfl hterm, ← hunion]
    exact (hprod _ hcurve fun C hC C' hC' hne =>
      hd C ((hmem C).1 hC) C' ((hmem C').1 hC') hne).symm

end MarkedSurface
