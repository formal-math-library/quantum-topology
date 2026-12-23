import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.AffineBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearCoordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenComplement
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PunctureClasses

/-!
# Classes on the zeros of the coordinates of a linear stack

The functions on the common zeros of some coordinates of a linear stack restrict to the zeros of one
more coordinate. The part where this coordinate is invertible is the line bundle of its character,
without the zero section, over the linear stack with the other coordinates. So the Gysin sequence of
the line bundle describes the classes on the smaller closed substack.

## Main results

* `WebsterWilliamson.linearStack.exists_comp_eq_iff`: the classes that come from the zeros of one
  more coordinate are the multiples of the Chern class of its character.
* `WebsterWilliamson.linearStack.injective_precomp`: these classes inject, if the product with the
  Chern class is injective.
* `WebsterWilliamson.linearStack.ext_eq_zero`: there are no classes of degree less than two.
-/

universe w

open CategoryTheory Abelian Limits

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

namespace linearStack

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ι κ : Type} [Fintype κ] {χ : ι → κ → ℤ} {J : Finset ι} {j : ι}

/-- The zeros of coordinates other than the coordinate `j`. -/
theorem locus_restrict (hj : j ∉ J) (p : Chart (linearStack χ ∅ k) F) :
    ((chartMap (isAffineBundle_restrict χ k (· ≠ j)).isSmooth).obj p).locus
      (coordinate (fun i : {i // i ≠ j} ↦ χ i) ∅ k '' {i | i.1 ∈ J}) =
        p.locus (coordinate χ ∅ k '' J) := by
  ext P
  constructor
  · rintro h _ ⟨i, hi, rfl⟩
    exact h _ ⟨⟨i, fun h ↦ hj (h ▸ hi)⟩, hi, rfl⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact h _ ⟨i.1, hi, rfl⟩

variable [DecidableEq ι]

omit [Fintype k] in
theorem semiInvariantSets_insert : (semiInvariantSets (coordinate χ ∅ k)).obj (insert j J) ⊆
    insert (coordinate χ ∅ k j) ((semiInvariantSets (coordinate χ ∅ k)).obj J) := by
  rintro _ ⟨i, hi, rfl⟩
  obtain rfl | hi := Finset.mem_insert.1 hi
  exacts [.inl rfl, .inr ⟨i, hi, rfl⟩]

section Open

variable {ℓ : ℕ} [Fact ℓ.Prime]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {Y : Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ])} {n : ℕ}

/-- The classes that vanish where the coordinate `j` is invertible come from its zeros. -/
theorem mapExactFunctor_nonzeroPart_eq_zero_iff
    (x : Ext ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) Y n) :
    x.mapExactFunctor (inverseImage (isSmooth_nonzeroPart χ k j) ℤ_[ℓ]) = 0 ↔
      ∃ z, (Ext.mk₀ ((regularFunctor F ℓ (coordinate χ ∅ k)).map
        (homOfLE (J.subset_insert j)))).comp z (zero_add _) = x :=
  mapExactFunctor_inverseImage_eq_zero_iff _ _ (regularAut ℓ) (fun _ _ _ ↦ Function.bijective_id)
    (injective_onPoints_nonzeroPart χ k j) (fun _ _ _ _ ↦ mem_range_nonzeroPart_iff)
    ((semiInvariantSets (coordinate χ ∅ k)).map (homOfLE (J.subset_insert j)))
    ⟨j, J.mem_insert_self j, rfl⟩ semiInvariantSets_insert x

theorem injective_precomp_of_surjective
    (h : Function.Surjective ((inverseImage (isSmooth_nonzeroPart χ k j) ℤ_[ℓ]).mapExtAddHom
      ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) Y n)) :
    Function.Injective ((Ext.mk₀ ((regularFunctor F ℓ (coordinate χ ∅ k)).map
      (homOfLE (J.subset_insert j)))).precomp Y (zero_add (n + 1))) :=
  injective_precomp_locallyConstantFunctor_map _ _ (regularAut ℓ)
    (fun _ _ _ ↦ Function.bijective_id) (injective_onPoints_nonzeroPart χ k j)
    (fun _ _ _ _ ↦ mem_range_nonzeroPart_iff)
    ((semiInvariantSets (coordinate χ ∅ k)).map (homOfLE (J.subset_insert j)))
    ⟨j, J.mem_insert_self j, rfl⟩ semiInvariantSets_insert h

end Open

variable [Finite ι] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (C : ChernClasses k F ℓ) (hj : j ∉ J)

include C hj

/-- The classes that come from the zeros of one more coordinate are the multiples of the Chern class
of its character. -/
theorem exists_comp_eq_iff {b b' : ℤ} (hb : b + 1 = b') {n : ℕ}
    (x : Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
      ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) (constantSheaf F ℓ ∅ b') (n + 2)) :
    (∃ z, (Ext.mk₀ ((regularFunctor F ℓ (coordinate χ ∅ k)).map
      (homOfLE (J.subset_insert j)))).comp z (zero_add _) = x) ↔
        ∃ y : Ext ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) (constantSheaf F ℓ ∅ b) n,
          y.comp (C.chern (exponentCharacter χ k ∅ (χ j)) hb) rfl = x :=
  (mapExactFunctor_nonzeroPart_eq_zero_iff x).symm.trans <|
    mapExactFunctor_puncture_eq_zero_iff (isAffineBundle_restrict χ k (· ≠ j)).isSmooth
      (locallyConstantIso _ (regularAut ℓ) (locus_restrict hj))
      (bijective_mapExtAddHom_constantSheaf (isAffineBundle_restrict χ k (· ≠ j)) _ _)
      (isSmooth_nonzeroPart χ k j) (inverseImage_comp _ _ _ _ (restrict_comp_nonzeroPart χ k j)) C
      (fun _ _ _ _ ↦ rfl) hb x

/-- If the product with the Chern class of the character is injective, then the classes on the zeros
of one more coordinate inject. -/
theorem injective_precomp {b b' : ℤ} (hb : b + 1 = b') {n : ℕ}
    (hy : ∀ y : Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
      ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) (constantSheaf F ℓ ∅ b) n,
        y.comp (C.chern (exponentCharacter χ k ∅ (χ j)) hb) rfl = 0 → y = 0) :
    Function.Injective ((Ext.mk₀ ((regularFunctor F ℓ (coordinate χ ∅ k)).map
      (homOfLE (J.subset_insert j)))).precomp (constantSheaf F ℓ ∅ b') (zero_add (n + 2))) :=
  injective_precomp_of_surjective <|
    surjective_mapExtAddHom_puncture (isAffineBundle_restrict χ k (· ≠ j)).isSmooth
      (locallyConstantIso _ (regularAut ℓ) (locus_restrict hj))
      (bijective_mapExtAddHom_constantSheaf (isAffineBundle_restrict χ k (· ≠ j)) _ _)
      (isSmooth_nonzeroPart χ k j) (inverseImage_comp _ _ _ _ (restrict_comp_nonzeroPart χ k j)) C
      (fun _ _ _ _ ↦ rfl) hb hy

/-- There are no classes of degree less than two on the zeros of one more coordinate. -/
theorem ext_eq_zero {b : ℤ} {n : ℕ} (hn : n < 2)
    (z : Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
      ((regularFunctor F ℓ (coordinate χ ∅ k)).obj (insert j J)) (constantSheaf F ℓ ∅ b) n) :
    z = 0 := by
  let hρ := isAffineBundle_restrict χ k (· ≠ j)
  let e := locallyConstantIso hρ.isSmooth (F := F) (regularAut ℓ) (locus_restrict hj)
  let r := (regularFunctor F ℓ (coordinate χ ∅ k)).map (homOfLE (J.subset_insert j))
  have h := inverseImage_comp (F := F) hρ.isSmooth (isSmooth_nonzeroPart χ k j)
    (Character.isSmooth_projection _) ℤ_[ℓ] (restrict_comp_nonzeroPart χ k j)
  have hr : Function.Injective ((Ext.mk₀ r).precomp (constantSheaf F ℓ ∅ b) (zero_add n)) := by
    obtain rfl | rfl : n = 0 ∨ n = 1 := by lia
    · have : Epi r := epi_locallyConstantFunctor_map _ (regularAut ℓ)
        ((semiInvariantSets (coordinate χ ∅ k)).map (homOfLE (J.subset_insert j)))
      exact Ext.precomp_mk₀_injective_of_epi _ r
    · exact injective_precomp_of_surjective
        (surjective_mapExtAddHom_puncture_zero hρ.isSmooth e (isSmooth_nonzeroPart χ k j) h C b)
  refine (map_eq_zero_iff _ hr).1 (injective_mapExtAddHom_puncture hρ.isSmooth e
    (bijective_mapExtAddHom_constantSheaf hρ _ _) (isSmooth_nonzeroPart χ k j) h C b hn ?_)
  exact ((mapExactFunctor_nonzeroPart_eq_zero_iff _).2 ⟨z, rfl⟩).trans (map_zero _).symm

end linearStack

end WebsterWilliamson
