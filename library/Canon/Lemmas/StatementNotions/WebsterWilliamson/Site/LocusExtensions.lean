import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ZeroSection
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ClosedExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenInclusion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenUnions
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Extensions by the locally constant functions on a closed substack

The extensions by the locally constant functions on a closed substack do not change under the
restriction to an open substack that contains it. Those of a constant sheaf are those of its
restriction to the closed substack.

## Main results

* `WebsterWilliamson.QuotientStack.OpenPart.exists_isEtale`: a point of an open substack has an
  étale neighbourhood in it.
* `WebsterWilliamson.QuotientStack.bijective_mapExtAddHom_of_mem_range`,
  `WebsterWilliamson.QuotientStack.bijective_mapExtAddHom_of_locus_subset`,
  `WebsterWilliamson.QuotientStack.bijective_comp_locallyConstantRestriction`
-/

universe w w' w''

open CategoryTheory Limits Abelian

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- The value of a chart at a point of its spectrum. -/
def Chart.residuePoint (q : Chart S F) (P : PrimeSpectrum q.ring) :
    S.Points P.asIdeal.ResidueField :=
  mapPoint (IsScalarTower.toAlgHom k q.ring P.asIdeal.ResidueField) q.point

omit [Fintype k] [Algebra.IsAlgebraic k F] in
theorem Chart.mem_locus_iff_residuePoint {q : Chart S F} {P : PrimeSpectrum q.ring}
    {Z : Set (SemiInvariant S)} : P ∈ q.locus Z ↔ ∀ c ∈ Z, c.value (q.residuePoint P) = 0 :=
  forall₂_congr fun c _ ↦ Ideal.algebraMap_residueField_eq_zero.symm.trans
    (Eq.congr_left (c.map_value (IsScalarTower.toAlgHom k q.ring P.asIdeal.ResidueField) q.point))

/-- A point of an open substack has an étale neighbourhood in it. -/
theorem OpenPart.exists_isEtale (U : OpenPart S) {q : Chart S F} {P : PrimeSpectrum q.ring}
    (h : q.residuePoint P ∈ U.1 _) : ∃ (q' : Chart S F) (f : q' ⟶ q), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧ openSubstack F U q' := by
  obtain ⟨I, hI⟩ := U.2 _ q.point
  have hP : P ∈ (PrimeSpectrum.zeroLocus (I : Set q.ring))ᶜ := fun h' ↦ by
    refine bot_ne_top (α := Ideal P.asIdeal.ResidueField) (.trans ?_ ((hI _ _).1 h))
    refine ((Ideal.map_eq_bot_iff_le_ker _).2 fun a ha ↦ ?_).symm
    exact (Ideal.algebraMap_residueField_eq_zero).2 (h' ha)
  obtain ⟨q', f, hf, hP, hU⟩ :=
    exists_isEtale_of_isOpen (PrimeSpectrum.isClosed_zeroLocus (I : Set q.ring)).isOpen_compl hP
  refine ⟨q', f, hf, hP, ((U.1 _).smul_mem_iff' f.translation).1 ?_⟩
  rw [f.translation_smul]
  refine (hI _ _).2 ?_
  by_contra h
  obtain ⟨M, hM, h⟩ := Ideal.exists_le_maximal _ h
  exact hU ⟨⟨M, hM.isPrime⟩, rfl⟩ (Ideal.map_le_iff_le_comap.1 h)

variable {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
  {Z : Set (SemiInvariant S)}

/-- The functions on a closed substack vanish on an open substack that does not meet it. -/
theorem isZero_inverseImage_locallyConstantSheaf {W : OpenPart S}
    (h : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ W.1 L →
      ∃ c ∈ Z, c.value x ≠ 0) :
    IsZero ((inverseImage W.isSmooth_inclusion R).obj (locallyConstantSheaf F M θ Z)) := by
  rw [IsZero.iff_id_eq_zero]
  ext p x
  let q := (chartMap W.isSmooth_inclusion).obj p.unop
  have (P : q.locus Z) : False := by
    obtain ⟨c, hc, h⟩ := h _ (q.residuePoint P.1) (OpenPart.map _ p.unop.point.2)
    exact h (mem_locus_iff_residuePoint.1 P.2 c hc)
  exact LocallyConstant.ext fun P ↦ (this P).elim

variable [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]
  [∀ U : OpenPart S, HasExt.{w'} (Sheaf (etaleTopology (Weil.openSubstack U) F) (ModuleCat.{0} R))]

section

variable (U : OpenPart S) (h : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L),
    (∀ c ∈ Z, c.value x = 0) → x ∈ U.1 L)

include h

/-- The extensions by the functions on a closed substack are those of the inverse images for a map
onto an open substack that contains it. -/
theorem bijective_mapExtAddHom_of_mem_range {T : QuotientStack k}
    [HasExt.{w''} (Sheaf (etaleTopology T F) (ModuleCat.{0} R))] {φ : Map T S} (hφ : φ.IsSmooth)
    (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))
    (h₂ : ∀ (A : Type) [CommRing A] [Algebra k A],
      Function.Injective (φ.onPoints : T.Points A → S.Points A))
    (h₃ : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ U.1 A, x ∈ Set.range φ.onPoints)
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) (n : ℕ) : Function.Bijective
      ((inverseImage hφ R).mapExtAddHom X (locallyConstantSheaf F M θ Z) n) := by
  obtain ⟨W, hW, hW'⟩ := OpenPart.exists_union ((fun c : SemiInvariant S ↦ c.openPart) '' Z)
  have key (q : Chart S F) (hq : openSubstack F U q ∨ openSubstack F W q) :
      q.point ∈ Set.range (φ.onPoints (A := q.ring)) ∨
        q.point ∈ Set.range (W.inclusion.onPoints (A := q.ring)) :=
    hq.imp (h₃ q.ring q.point) fun h ↦ ⟨⟨_, h⟩, rfl⟩
  refine bijective_mapExtAddHom_of_isZero hφ h₁ h₂ W.isSmooth_inclusion
    (fun _ _ _ ↦ Function.bijective_id) (fun _ _ _ ↦ Subtype.val_injective) (fun q P ↦ ?_)
    (isZero_inverseImage_locallyConstantSheaf M θ fun L _ _ x hx ↦ ?_) X n
  · by_cases hP : ∀ c ∈ Z, c.value (q.residuePoint P) = 0
    · obtain ⟨q', f, hf, hP, h⟩ := U.exists_isEtale (h _ _ hP)
      exact ⟨q', f, hf, hP, key q' (.inl h)⟩
    · push Not at hP
      obtain ⟨c, hc, hP⟩ := hP
      obtain ⟨q', f, hf, hP, h⟩ :=
        W.exists_isEtale (hW _ ⟨c, hc, rfl⟩ _ _ _ (isUnit_iff_ne_zero.2 hP))
      exact ⟨q', f, hf, hP, key q' (.inr h)⟩
  · obtain ⟨_, ⟨c, hc, rfl⟩, h⟩ := hW' L x hx
    exact ⟨c, hc, (show IsUnit (c.value x) from h).ne_zero⟩

/-- The extensions by the functions on a closed substack are those of the restrictions to an open
substack that contains it. -/
theorem bijective_mapExtAddHom_of_locus_subset
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) (n : ℕ) : Function.Bijective
      ((inverseImage U.isSmooth_inclusion R).mapExtAddHom X (locallyConstantSheaf F M θ Z) n) :=
  bijective_mapExtAddHom_of_mem_range M θ U h U.isSmooth_inclusion
    (fun _ _ _ ↦ Function.bijective_id) (fun _ _ _ ↦ Subtype.val_injective)
    (fun _ _ _ x hx ↦ ⟨⟨x, hx⟩, rfl⟩) X n

end

/-- The extensions of a constant sheaf by the functions on a closed substack are those of its
restriction to the closed substack. -/
theorem bijective_comp_locallyConstantRestriction (M' : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ' : Aut M')
    (n : ℕ) : Function.Bijective fun x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} R))
      (locallyConstantSheaf F M' θ' Z) (locallyConstantSheaf F M θ Z) n ↦
        (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} R))
          (locallyConstantRestriction F M' θ' (Set.empty_subset Z))).comp x (zero_add n) := by
  obtain ⟨W, hW, hW'⟩ := OpenPart.exists_union ((fun c : SemiInvariant S ↦ c.openPart) '' Z)
  have h₁ (L : Type) [Field L] [Algebra k L] (x : S.Points L) (hx : x ∈ W.1 L) :
      ∃ c ∈ Z, c.value x ≠ 0 := by
    obtain ⟨_, ⟨c, hc, rfl⟩, h⟩ := hW' L x hx
    exact ⟨c, hc, (show IsUnit (c.value x) from h).ne_zero⟩
  have h₂ (q : Chart S F) : imagePart F W.inclusion q ↔ openSubstack F W q :=
    (imagePart_iff_of_bijective fun _ _ _ ↦ Function.bijective_id).trans
      ⟨fun ⟨x, hx⟩ ↦ (show q.point ∈ W.1 _ from hx ▸ x.2), fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩
  refine bijective_comp_of_isOpenQuotient @W.isSmooth_inclusion
    (fun _ _ _ ↦ Function.bijective_id) (fun _ _ _ ↦ Subtype.val_injective)
    (isOpenQuotient_locallyConstantRestriction M' θ' _ (fun q Q hq hQ ↦ ?_) fun q Q hQ ↦ ?_)
    (isZero_inverseImage_locallyConstantSheaf M θ h₁) n
  · obtain ⟨c, hc, h⟩ := h₁ _ (q.residuePoint Q) (OpenPart.map _ ((h₂ q).1 hq))
    exact h (mem_locus_iff_residuePoint.1 hQ c hc)
  · rw [mem_locus_iff_residuePoint] at hQ
    push Not at hQ
    obtain ⟨c, hc, hQ⟩ := hQ
    obtain ⟨q', f, hf, hQ, h⟩ :=
      W.exists_isEtale (hW _ ⟨c, hc, rfl⟩ _ _ _ (isUnit_iff_ne_zero.2 hQ))
    exact ⟨q', f, (h₂ q').2 h, hf, hQ⟩

end WebsterWilliamson.QuotientStack
