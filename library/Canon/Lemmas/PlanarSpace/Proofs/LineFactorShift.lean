/-
The local homology of a product with the line at a cylinder.
-/
import Canon.Models.ConvexUnionLocalHomology
import Canon.Models.LocalHomologyTransport

/-!
# Local homology of a product with the line

For a closed subset `K` of a space `Z` the local homology of `Z × ℝ` at the cylinder `K × ℝ` is that
at `K × 0`, one degree higher: local homology vanishes at the two halves of the cylinder, as one can
push their complements down or up, and the relative Mayer–Vietoris sequence of the halves gives the
shift.

## Main results

* `Jordan.subsingleton_LH_upper`, `Jordan.subsingleton_LH_lower`: local homology vanishes at
  half cylinders.
* `Jordan.shiftEquiv`: the shift of degrees.
* `Jordan.surjective_restrict_shift`: if the restriction from `K × 0` to `A × 0` is
  surjective, then so is that from `K × ℝ` to `A × ℝ`, one degree lower.
-/

open Set LocalHomologyPairs LocalHomologyTransport CategoryTheory Limits

universe u

namespace Jordan

variable (R : Type u) [CommRing R]

section General

variable {M : Type u} [TopologicalSpace M]

/-- The restriction of local homology from `T` to `S` is bijective if the inclusion of the
complements is a homotopy equivalence. -/
theorem bijective_restrict_of_homotopyEquiv {S T : Set M} (h : S ⊆ T)
    (e : ContinuousMap.HomotopyEquiv ↥Tᶜ ↥Sᶜ) (he : ∀ x, (e x : M) = x) (k : ℕ) :
    Function.Bijective (restrict R h k) := by
  have heq : TopCat.ofHom e.toFun = (pairRestrict h).hom.left :=
    TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext (he x))
  have h₁ := ConvexLocalHomology.quasiIso_map_of_homotopyEquiv R e
  rw [heq] at h₁
  have := ConvexLocalHomology.isIso_singularHomologyMap_of_quasiIso R (pairRestrict h) h₁
    (ConvexLocalHomology.quasiIso_map_id R _) k
  exact (asIso (TopPair.singularHomologyMap R (pairRestrict h) k)).toLinearEquiv.bijective

/-- The restriction between equal sets is bijective. -/
theorem bijective_restrict_of_eq {S T : Set M} (h : S = T) (k : ℕ) :
    Function.Bijective (restrict R h.subset k) := by
  subst h
  rw [show ⇑(restrict R (subset_refl S) k) = id from funext (LocalHomologyPairs.restrict_id R S k)]
  exact Function.bijective_id

variable {R} in
/-- The connecting map of the relative Mayer–Vietoris sequence is bijective if local homology
vanishes at both sets. -/
theorem bijective_relδ {K₁ K₂ : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂)
    (hs₁ : ∀ k, Subsingleton (LH R M K₁ k)) (hs₂ : ∀ k, Subsingleton (LH R M K₂ k)) (k : ℕ) :
    Function.Bijective (relδ R h₁ h₂ k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun u => ?_⟩
  · obtain ⟨a, rfl⟩ := (relMV_exact_inter R h₁ h₂ k c).1 hc
    rw [Subsingleton.elim a 0, map_zero]
  · exact (relMV_exact_union R h₁ h₂ k u).1 (Subsingleton.elim _ _)

end General

variable {Z : Type u} [TopologicalSpace Z]

/-- **Pushing down.** The restriction from `T` to `S` is bijective if the complements of both sets
contain with a point the points below it, and for every point of the complement of `S` the point of
height `-1` on the same line lies in the complement of `T`. -/
theorem bijective_restrict_of_lower {S T : Set (Z × ℝ)} (h : S ⊆ T)
    (hS : ∀ z t t', t' ≤ t → (z, t) ∉ S → (z, t') ∉ S)
    (hT : ∀ z t t', t' ≤ t → (z, t) ∉ T → (z, t') ∉ T)
    (hST : ∀ z t, (z, t) ∉ S → (z, -1) ∉ T) (k : ℕ) :
    Function.Bijective (restrict R h k) := by
  have hle : ∀ (s : unitInterval) (t : ℝ), (1 - (s : ℝ)) * min t (-1) + s * t ≤ t := by
    intro s t
    nlinarith [s.2.1, s.2.2, min_le_left t (-1)]
  exact bijective_restrict_of_homotopyEquiv R h
    { toFun := ⟨inclusion (compl_subset_compl.2 h), continuous_inclusion _⟩
      invFun := ⟨fun p => ⟨(p.1.1, min p.1.2 (-1)),
        hT _ _ _ (min_le_right _ _) (hST _ _ p.2)⟩, by fun_prop⟩
      left_inv := ⟨{
        toFun := fun q => ⟨(q.2.1.1, (1 - (q.1 : ℝ)) * min q.2.1.2 (-1) + q.1 * q.2.1.2),
          hT _ _ _ (hle q.1 _) q.2.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun p => Subtype.ext (Prod.ext rfl (by simp))
        map_one_left := fun p => Subtype.ext (Prod.ext rfl (by simp)) }⟩
      right_inv := ⟨{
        toFun := fun q => ⟨(q.2.1.1, (1 - (q.1 : ℝ)) * min q.2.1.2 (-1) + q.1 * q.2.1.2),
          hS _ _ _ (hle q.1 _) q.2.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun p => Subtype.ext (Prod.ext rfl (by simp))
        map_one_left := fun p => Subtype.ext (Prod.ext rfl (by simp)) }⟩ } (fun _ => rfl) k

/-- Local homology vanishes at the upper half of a cylinder. -/
theorem subsingleton_LH_upper (K : Set Z) (k : ℕ) :
    Subsingleton (LH R (Z × ℝ) (K ×ˢ Ici 0) k) := by
  have := ConvexUnionLocalHomology.subsingleton_LH_empty R (M := Z × ℝ) k
  refine (bijective_restrict_of_lower R (empty_subset (K ×ˢ Ici (0 : ℝ))) (fun _ _ _ _ h => h)
    (fun z t t' ht h h' => h ⟨h'.1, (mem_Ici.1 h'.2).trans ht⟩)
    (fun z t _ h' => ?_) k).1.subsingleton
  have := mem_Ici.1 h'.2
  norm_num at this

/-- Local homology vanishes at the lower half of a cylinder. -/
theorem subsingleton_LH_lower (K : Set Z) (k : ℕ) :
    Subsingleton (LH R (Z × ℝ) (K ×ˢ Iic 0) k) := by
  have := subsingleton_LH_upper R K k
  let e : Z × ℝ ≃ₜ Z × ℝ := (Homeomorph.refl Z).prodCongr (Homeomorph.neg ℝ)
  refine (homeoEquiv R e (K := K ×ˢ Iic 0) (L := K ×ˢ Ici 0) ?_ k).injective.subsingleton
  ext ⟨z, t⟩
  constructor
  · rintro ⟨⟨z', t'⟩, ⟨hz, ht⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨hz, neg_nonneg.2 (mem_Iic.1 ht)⟩
  · rintro ⟨hz, ht⟩
    exact ⟨(z, -t), ⟨hz, neg_nonpos.2 (mem_Ici.1 ht)⟩, Prod.ext rfl (neg_neg t)⟩

omit [TopologicalSpace Z] in
/-- The two halves of a cylinder meet in its middle. -/
theorem upper_inter_lower (K : Set Z) : K ×ˢ Ici (0 : ℝ) ∩ K ×ˢ Iic 0 = K ×ˢ {0} := by
  rw [← prod_inter, Ici_inter_Iic, Icc_self]

omit [TopologicalSpace Z] in
/-- The two halves make up the cylinder. -/
theorem upper_union_lower (K : Set Z) : K ×ˢ Ici (0 : ℝ) ∪ K ×ˢ Iic 0 = Prod.fst ⁻¹' K := by
  rw [← prod_union, union_comm, Iic_union_Ici, prod_univ]

variable {A K : Set Z}

/-- **The shift**: the local homology at the cylinder over a closed set is that at its middle, one
degree higher. -/
noncomputable def shiftEquiv (hK : IsClosed K) (k : ℕ) :
    LH R (Z × ℝ) (K ×ˢ {0}) (k + 1) ≃ₗ[R] LH R (Z × ℝ) (Prod.fst ⁻¹' K) k :=
  ((LinearEquiv.ofBijective _ (bijective_restrict_of_eq R (upper_inter_lower K) (k + 1))).trans
    (LinearEquiv.ofBijective _ (bijective_relδ (hK.prod isClosed_Ici) (hK.prod isClosed_Iic)
      (subsingleton_LH_upper R K) (subsingleton_LH_lower R K) k))).trans
    (LinearEquiv.ofBijective _ (bijective_restrict_of_eq R (upper_union_lower K).symm k))

/-- If the restriction from `K × 0` to `A × 0` is surjective, then every class at the union of the
upper half cylinder over `K` and the lower one over `A` vanishes at `K × 0` and this lower half. -/
theorem restrict_eq_zero_of_surjective (hA : IsClosed A) (hK : IsClosed K) (h : A ⊆ K) (k : ℕ)
    (hs : Function.Surjective
      (restrict R (prod_mono_left h : A ×ˢ {(0 : ℝ)} ⊆ K ×ˢ {0}) (k + 1)))
    (hI : K ×ˢ {(0 : ℝ)} ∪ A ×ˢ Iic 0 ⊆ K ×ˢ Ici 0 ∪ A ×ˢ Iic 0)
    (c : LH R (Z × ℝ) (K ×ˢ Ici 0 ∪ A ×ˢ Iic 0) k) : restrict R hI k c = 0 := by
  have := subsingleton_LH_upper R K k
  have := subsingleton_LH_lower R A k
  have h₀ : K ×ˢ {(0 : ℝ)} ⊆ K ×ˢ Ici 0 := prod_mono_right (singleton_subset_iff.2 self_mem_Ici)
  have h₁ : A ×ˢ {(0 : ℝ)} ⊆ K ×ˢ {0} ∩ A ×ˢ Iic 0 :=
    subset_inter (prod_mono_left h) (prod_mono_right (singleton_subset_iff.2 self_mem_Iic))
  have h₂ : K ×ˢ {(0 : ℝ)} ∩ A ×ˢ Iic 0 ⊆ A ×ˢ {0} := fun p hp => ⟨hp.2.1, hp.1.2⟩
  obtain ⟨d, hd⟩ := (relMV_exact_union R (hK.prod isClosed_singleton) (hA.prod isClosed_Iic) k
    (restrict R hI k c)).1 (Prod.ext (by
      change restrict R subset_union_left k (restrict R hI k c) = 0
      rw [restrict_comp, ← restrict_comp R h₀ subset_union_left,
        Subsingleton.elim (restrict R subset_union_left k c) 0, map_zero]) (Subsingleton.elim _ _))
  obtain ⟨e, he⟩ := hs (restrict R h₁ (k + 1) d)
  rw [← hd]
  refine (relMV_exact_inter R (hK.prod isClosed_singleton) (hA.prod isClosed_Iic) k d).2
    ⟨(e, 0), ?_⟩
  change restrict R inter_subset_left (k + 1) e - restrict R inter_subset_right (k + 1) 0 = d
  rw [map_zero, sub_zero, ← restrict_comp R h₂ (prod_mono_left h), he, restrict_comp,
    LocalHomologyPairs.restrict_id]

/-- If the restriction from `K × 0` to `A × 0` is surjective, then so is that from the cylinder over
`K` to the cylinder over `A`, one degree lower. -/
theorem surjective_restrict_shift (hA : IsClosed A) (hK : IsClosed K) (h : A ⊆ K) (k : ℕ)
    (hs : Function.Surjective
      (restrict R (prod_mono_left h : A ×ˢ {(0 : ℝ)} ⊆ K ×ˢ {0}) (k + 1))) :
    Function.Surjective (restrict R
      (preimage_mono h : (Prod.fst ⁻¹' A : Set (Z × ℝ)) ⊆ Prod.fst ⁻¹' K) k) := by
  set T := K ×ˢ Ici (0 : ℝ) ∪ A ×ˢ Iic (0 : ℝ)
  have hT : IsClosed T := (hK.prod isClosed_Ici).union (hA.prod isClosed_Iic)
  have hAT : Prod.fst ⁻¹' A ⊆ T := fun p hp =>
    (le_total 0 p.2).imp (fun h' => ⟨h hp, h'⟩) fun h' => ⟨hp, h'⟩
  have hKT : Prod.fst ⁻¹' K ⊆ T ∪ K ×ˢ Iic (0 : ℝ) := fun p hp =>
    (le_total 0 p.2).imp (fun h' => Or.inl ⟨hp, h'⟩) fun h' => ⟨hp, h'⟩
  have hI : K ×ˢ {(0 : ℝ)} ∪ A ×ˢ Iic 0 ⊆ T :=
    union_subset_union_left _ (prod_mono_right (singleton_subset_iff.2 self_mem_Ici))
  have hTI : T ∩ K ×ˢ Iic (0 : ℝ) ⊆ K ×ˢ {0} ∪ A ×ˢ Iic 0 := by
    rw [union_inter_distrib_right, upper_inter_lower]
    exact union_subset_union_right _ inter_subset_left
  intro c
  obtain ⟨c', rfl⟩ := (bijective_restrict_of_lower R hAT (fun _ _ _ _ h => h)
    (fun z t t' ht h₁ h₂ => h₁ (h₂.elim (fun h₂ => Or.inl ⟨h₂.1, (mem_Ici.1 h₂.2).trans ht⟩)
      fun h₂ => hAT h₂.1))
    (fun z t h₁ h₂ => h₂.elim (fun h₂ => by
      have := mem_Ici.1 h₂.2
      norm_num at this) fun h₂ => h₁ h₂.1) k).2 c
  obtain ⟨u, hu⟩ := (relMV_exact_mid R hT (hK.prod isClosed_Iic) k (c', 0)).1 (by
    change restrict R inter_subset_left k c' - restrict R inter_subset_right k 0 = 0
    rw [map_zero, sub_zero, ← restrict_comp R hTI hI,
      restrict_eq_zero_of_surjective R hA hK h k hs hI c', map_zero])
  obtain rfl : restrict R subset_union_left k u = c' := congrArg Prod.fst hu
  refine ⟨restrict R hKT k u, ?_⟩
  rw [restrict_comp, restrict_comp]

end Jordan
