/-
The components of the unit object of the category of pairs of finite dimensional vector spaces.
-/
import Canon.TensorCat.UnitComponent
import Canon.Lemmas.TensorCat.UnitEndTrace.Pair
import Canon.Lemmas.TensorCat.UnitEndVec
import Canon.Lemmas.Grothendieck.BasedRing
import Mathlib.Algebra.Category.FGModuleCat.Abelian

/-!
# Components of the unit pair of vector spaces

The unit object of the category of pairs of finite dimensional vector spaces over a field `k`
is the pair `(k, k)`. Its ring of endomorphisms is `k × k`, with the two primitive idempotents
`(1, 0)` and `(0, 1)`, and the unit object has two components: the pairs `(k, 0)` and `(0, k)`.

* `TensorCat.pairUnitComponent k j`: the component of the unit pair at the index `j`, the pair
  that is the line at `j` and zero at the other index, with the idempotent that is the identity
  at `j` and zero at the other index.
* `TensorCat.exists_idem_eq_pairUnitIdempotent`: every component of the unit pair has one of
  these two idempotents.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type) [Field k]

/-- The idempotent of the unit pair of vector spaces at the index `j` is idempotent. -/
theorem pairUnitIdempotent_comp_self (j : WalkingPair) :
    pairUnitIdempotent (C := FGModuleCat.{0} k) j ≫ pairUnitIdempotent j =
      pairUnitIdempotent j := by
  refine pair_hom_ext_at j ?_ ?_
  · change (pairUnitIdempotent (C := FGModuleCat.{0} k) j).app ⟨j⟩ ≫
      (pairUnitIdempotent j).app ⟨j⟩ = (pairUnitIdempotent j).app ⟨j⟩
    rw [pairUnitIdempotent_app_self]
    exact Category.id_comp _
  · change (pairUnitIdempotent (C := FGModuleCat.{0} k) j).app ⟨WalkingPair.swap j⟩ ≫
      (pairUnitIdempotent j).app ⟨WalkingPair.swap j⟩ =
        (pairUnitIdempotent j).app ⟨WalkingPair.swap j⟩
    rw [pairUnitIdempotent_app_swap]
    exact comp_zero

/-- The idempotent of the unit pair of vector spaces at the index `j` is not zero. -/
theorem pairUnitIdempotent_ne_zero (j : WalkingPair) :
    pairUnitIdempotent (C := FGModuleCat.{0} k) j ≠ 0 := fun h =>
  fgModuleCat_id_unit_ne_zero k (by
    rw [← pairUnitIdempotent_app_self (C := FGModuleCat.{0} k) j, h]
    rfl)

/-- The idempotent of the unit pair of vector spaces at the index `j` is primitive: it is not
the sum of two orthogonal idempotents different from zero. -/
theorem pairUnitIdempotent_eq_zero_or_eq_zero (j : WalkingPair)
    (e f : 𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k) ⟶
      𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k))
    (he : e ≫ e = e) (hf : f ≫ f = f) (hef : e ≫ f = 0)
    (hsum : e + f = pairUnitIdempotent j) : e = 0 ∨ f = 0 := by
  have hs : e.app ⟨WalkingPair.swap j⟩ + f.app ⟨WalkingPair.swap j⟩ = 0 := by
    rw [← pairUnitIdempotent_app_swap (C := FGModuleCat.{0} k) j, ← hsum]
    rfl
  have he' : e.app ⟨WalkingPair.swap j⟩ ≫ e.app ⟨WalkingPair.swap j⟩ =
      e.app ⟨WalkingPair.swap j⟩ := congrArg (fun α => α.app ⟨WalkingPair.swap j⟩) he
  have hf' : f.app ⟨WalkingPair.swap j⟩ ≫ f.app ⟨WalkingPair.swap j⟩ =
      f.app ⟨WalkingPair.swap j⟩ := congrArg (fun α => α.app ⟨WalkingPair.swap j⟩) hf
  have hef' : ∀ l : Discrete WalkingPair, e.app l ≫ f.app l = 0 := fun l =>
    congrArg (fun α => α.app l) hef
  have he0 : e.app ⟨WalkingPair.swap j⟩ = 0 := by
    have h1 : e.app ⟨WalkingPair.swap j⟩ ≫
        (e.app ⟨WalkingPair.swap j⟩ + f.app ⟨WalkingPair.swap j⟩) = 0 := by
      rw [hs, comp_zero]
    rwa [Preadditive.comp_add, he', hef', add_zero] at h1
  have hf0 : f.app ⟨WalkingPair.swap j⟩ = 0 := by rwa [he0, zero_add] at hs
  rcases fgModuleCat_unit_end_eq_zero_or_eq_zero k (e.app ⟨j⟩) (f.app ⟨j⟩) (hef' _) with h | h
  · exact Or.inl (pair_hom_ext_at j h he0)
  · exact Or.inr (pair_hom_ext_at j h hf0)

open ZeroObject in
/-- The pair of vector spaces that is the line `k` at the index `j` and zero at the other
index: the pairs `(k, 0)` and `(0, k)`. -/
noncomputable def pairUnitSummand : WalkingPair → (Discrete WalkingPair ⥤ FGModuleCat.{0} k)
  | .left => pair (𝟙_ (FGModuleCat.{0} k)) 0
  | .right => pair 0 (𝟙_ (FGModuleCat.{0} k))

/-- The projection of the unit pair `(k, k)` onto its summand at the index `j`. -/
noncomputable def pairUnitSummandπ : (j : WalkingPair) →
    (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k) ⟶ pairUnitSummand k j)
  | .left => mapPair (𝟙 (𝟙_ (FGModuleCat.{0} k))) 0
  | .right => mapPair 0 (𝟙 (𝟙_ (FGModuleCat.{0} k)))

/-- The inclusion of the summand at the index `j` into the unit pair `(k, k)`. -/
noncomputable def pairUnitSummandι : (j : WalkingPair) →
    (pairUnitSummand k j ⟶ 𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k))
  | .left => mapPair (𝟙 (𝟙_ (FGModuleCat.{0} k))) 0
  | .right => mapPair 0 (𝟙 (𝟙_ (FGModuleCat.{0} k)))

/-- The projection of the unit pair onto its summand at the index `j`, followed by the inclusion of
the summand, is the idempotent `pairUnitIdempotent j`. -/
theorem pairUnitSummandπ_comp_ι (j : WalkingPair) :
    pairUnitSummandπ k j ≫ pairUnitSummandι k j = pairUnitIdempotent j := by
  cases j
  · exact pair_hom_ext (Category.id_comp _) comp_zero
  · exact pair_hom_ext comp_zero (Category.id_comp _)

/-- The inclusion of the summand at the index `j` into the unit pair, followed by the projection
onto the summand, is the identity. -/
theorem pairUnitSummandι_comp_π (j : WalkingPair) :
    pairUnitSummandι k j ≫ pairUnitSummandπ k j = 𝟙 (pairUnitSummand k j) := by
  cases j
  · exact pair_hom_ext (Category.id_comp _) ((isZero_zero _).eq_of_src _ _)
  · exact pair_hom_ext ((isZero_zero _).eq_of_src _ _) (Category.id_comp _)

/-- The component of the unit pair `(k, k)` of vector spaces at the index `j`: the pair that is
the line at `j` and zero at the other index, with the idempotent that is the identity at `j`
and zero at the other index. -/
noncomputable def pairUnitComponent (j : WalkingPair) :
    UnitComponent (Discrete WalkingPair ⥤ FGModuleCat.{0} k) where
  idem := pairUnitIdempotent j
  idem_comp_idem := pairUnitIdempotent_comp_self k j
  idem_ne_zero := pairUnitIdempotent_ne_zero k j
  eq_zero_or_eq_zero e f he hf hef _ hsum :=
    pairUnitIdempotent_eq_zero_or_eq_zero k j e f he hf hef hsum
  obj := pairUnitSummand k j
  π := pairUnitSummandπ k j
  ι := pairUnitSummandι k j
  epi_π := (IsSplitEpi.mk' ⟨pairUnitSummandι k j, pairUnitSummandι_comp_π k j⟩).epi
  mono_ι := (IsSplitMono.mk' ⟨pairUnitSummandπ k j, pairUnitSummandι_comp_π k j⟩).mono
  π_comp_ι := pairUnitSummandπ_comp_ι k j

/-- Every component of the unit pair of vector spaces has the idempotent of one of the two
indices. -/
theorem exists_idem_eq_pairUnitIdempotent
    (c : UnitComponent (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) :
    ∃ j, c.idem = pairUnitIdempotent j := by
  have hu : (Finset.univ : Finset WalkingPair) = {WalkingPair.left, WalkingPair.right} := rfl
  have hsum : c.idem ≫ pairUnitIdempotent .left + c.idem ≫ pairUnitIdempotent .right =
      c.idem := by
    rw [← Preadditive.comp_add]
    have h := sum_pairUnitIdempotent (C := FGModuleCat.{0} k)
    rw [hu, Finset.sum_pair (by decide)] at h
    rw [h, Category.comp_id]
  have hcomm : ∀ g : 𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k) ⟶ 𝟙_ _,
      g ≫ c.idem = c.idem ≫ g := fun g => unit_end_comm _ _
  have key : ∀ j : WalkingPair, (c.idem ≫ pairUnitIdempotent j) ≫
      (c.idem ≫ pairUnitIdempotent j) = c.idem ≫ pairUnitIdempotent j := fun j => by
    rw [Category.assoc, ← Category.assoc (pairUnitIdempotent j), hcomm, Category.assoc,
      pairUnitIdempotent_comp_self, ← Category.assoc, c.idem_comp_idem]
  have horth : ∀ j l : WalkingPair, j ≠ l → (c.idem ≫ pairUnitIdempotent j) ≫
      (c.idem ≫ pairUnitIdempotent l) = 0 := fun j l h => by
    rw [Category.assoc, ← Category.assoc (pairUnitIdempotent j), hcomm, Category.assoc,
      pairUnitIdempotent_comp_of_ne h, comp_zero, comp_zero]
  have prim : ∀ j : WalkingPair, c.idem ≫ pairUnitIdempotent j = c.idem →
      c.idem = pairUnitIdempotent j := fun j hj => by
    have h1 : (pairUnitIdempotent j - c.idem) ≫ (pairUnitIdempotent j - c.idem) =
        pairUnitIdempotent j - c.idem := by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub,
        pairUnitIdempotent_comp_self, hj, hcomm, hj, c.idem_comp_idem, sub_self, sub_zero]
    have h2 : c.idem ≫ (pairUnitIdempotent j - c.idem) = 0 := by
      rw [Preadditive.comp_sub, hj, c.idem_comp_idem, sub_self]
    rcases pairUnitIdempotent_eq_zero_or_eq_zero k j c.idem (pairUnitIdempotent j - c.idem)
      c.idem_comp_idem h1 h2 (add_sub_cancel _ _) with h | h
    · exact absurd h c.idem_ne_zero
    · exact (sub_eq_zero.1 h).symm
  rcases c.eq_zero_or_eq_zero _ _ (key .left) (key .right) (horth _ _ (by decide))
    (horth _ _ (by decide)) hsum with h | h
  · rw [h, zero_add] at hsum
    exact ⟨.right, prim _ hsum⟩
  · rw [h, add_zero] at hsum
    exact ⟨.left, prim _ hsum⟩

end TensorCat
