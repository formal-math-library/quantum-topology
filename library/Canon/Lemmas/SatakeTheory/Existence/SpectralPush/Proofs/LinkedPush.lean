import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.LinkedInduction

/-!
# Linked families have compact units

Let `b : B ⟶ S` have compact units, as the classifying space of a reductive group has.  So have the
families of points of `B` over parameters, one for each of finitely many labels, and the families
with links over sets of parameters that are cut out by affine parts.  By
`SatakeTheory.HasCompactUnits.exists_pushforward` pushforward from them is computed on affine parts,
preserves small colimits and satisfies the projection formula.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, arXiv:0805.0157,
Proposition 3.10.

## Main results

* `SatakeTheory.hasCompactUnit_labelledFamilies`: families without links.
* `SatakeTheory.hasCompactUnits_linkedFamilies`: families with links.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves
open DerivedGeometry
open scoped Cardinal

noncomputable section

namespace SatakeTheory

variable {M S K U B : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  {hp : IsModuleFamily p}

/-- The unit sheaf on affine parameters is compact. -/
theorem hasCompactUnit_of_isStronglyInitial (hgen : UnitGenerates hp) [hU : Quasicategory U]
    (v : U ⟶ S) {c : U _⦋0⦌} (hc : IsStronglyInitial c) : HasCompactUnit hp v := fun e he => by
  obtain ⟨hL, -⟩ := hp.sheaves_perfect_of_isStronglyInitial v hc
  have : Quasicategory (Operators.underlyingSSet (sheaves hp.family v)) := hL.1
  exact ⟨(hgen hU v c hc e he).1, fun d => (hasSmallFillers_of_locallySmall hL.2.2.1).small_hom e d⟩

/-- The unit sheaf is compact on the source of a map with compact units if it is so on the
target. -/
theorem HasCompactUnits.hasCompactUnit (hgen : UnitGenerates hp)
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    [Quasicategory K] {v : K ⟶ S} (hv : leftFibrations v) {z : U ⟶ K} (hz : leftFibrations z)
    (h : HasCompactUnits hp v z) (hK : HasCompactUnit hp v) : HasCompactUnit hp (z ≫ v) := by
  obtain ⟨-, G, adj, hG, -⟩ := h.exists_pushforward hgen hS hv hz
  exact .of_adjunction adj hG hK

variable {b : B ⟶ S}

omit [Quasicategory S] in
/-- Maps into labelled families are families of maps. -/
theorem exists_labelledFamilies_lift {X : SSet.{u + 1}} {v : K ⟶ S} {J : Type} (k : X ⟶ K)
    (s : J → (X ⟶ B)) (hs : ∀ j, s j ≫ b = k ≫ v) :
    ∃ t : X ⟶ labelledFamilies b v J, t ≫ labelledFamilies.proj b v J = k ∧
      ∀ j, t ≫ labelledFamilies.member b v j = s j :=
  ⟨{ app := fun n => ↾fun x => ⟨(k.app n x, fun j => (s j).app n x), fun j =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (hs j) n) x⟩
     naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
        (Prod.ext (NatTrans.naturality_apply k θ x)
          (funext fun j => NatTrans.naturality_apply (s j) θ x)) }, rfl, fun _ => rfl⟩

omit [Quasicategory S] in
/-- Maps into labelled families are determined by their members. -/
theorem labelledFamilies_hom_ext {X : SSet.{u + 1}} {v : K ⟶ S} {J : Type}
    {f g : X ⟶ labelledFamilies b v J}
    (h₀ : f ≫ labelledFamilies.proj b v J = g ≫ labelledFamilies.proj b v J)
    (h₁ : ∀ j, f ≫ labelledFamilies.member b v j = g ≫ labelledFamilies.member b v j) : f = g :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) x)
      (funext fun j => ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ j) n) x)))

omit [Quasicategory S] in
/-- The labelled families are left fibred over the base. -/
theorem leftFibrations_labelledFamilies (hb : leftFibrations b) (v : K ⟶ S) (J : Type) :
    leftFibrations (labelledFamilies.proj b v J) := by
  intro X Y i hi
  refine ⟨fun {f g} sq => ?_⟩
  have := hb i hi
  have hsq : ∀ j, CommSq (f ≫ labelledFamilies.member b v j) i b (g ≫ v) := fun j =>
    ⟨by rw [Category.assoc, labelledFamilies.member_comp, ← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨t, ht, htj⟩ := exists_labelledFamilies_lift (b := b) (v := v) g (fun j => (hsq j).lift)
    fun j => (hsq j).fac_right
  exact ⟨⟨⟨t, labelledFamilies_hom_ext (by rw [Category.assoc, ht, sq.w])
    fun j => by rw [Category.assoc, htj, (hsq j).fac_left], ht⟩⟩⟩

omit [Quasicategory S] in
/-- The families for one more label are a base change. -/
theorem isPullback_labelledFamilies_option (v : K ⟶ S) (J : Type) :
    ∃ y : labelledFamilies b v (Option J) ⟶ labelledFamilies b v J,
      y ≫ labelledFamilies.proj b v J = labelledFamilies.proj b v (Option J) ∧
        IsPullback (labelledFamilies.member b v none) y b (labelledFamilies.proj b v J ≫ v) := by
  obtain ⟨y, hy, hyj⟩ := exists_labelledFamilies_lift (b := b) (v := v)
    (labelledFamilies.proj b v (Option J)) (fun j => labelledFamilies.member b v (some j))
    fun j => labelledFamilies.member_comp b v (some j)
  refine ⟨y, hy, ⟨⟨?_⟩, ⟨Limits.PullbackCone.isLimitAux' _ fun s => ?_⟩⟩⟩
  · rw [labelledFamilies.member_comp, ← hy, Category.assoc]
  · have hs : ∀ j : Option J, (j.elim s.fst fun j => s.snd ≫ labelledFamilies.member b v j) ≫ b =
        (s.snd ≫ labelledFamilies.proj b v J) ≫ v := by
      rintro (_ | j)
      · exact s.condition.trans (Category.assoc _ _ _).symm
      · exact (Category.assoc _ _ _).trans ((congrArg (s.snd ≫ ·)
          (labelledFamilies.member_comp b v j)).trans (Category.assoc _ _ _).symm)
    have ht := (exists_labelledFamilies_lift _ _ hs).choose_spec
    refine ⟨_, ht.2 none, labelledFamilies_hom_ext ?_ fun j => ?_, fun {m} h₁ h₂ =>
      labelledFamilies_hom_ext ?_ fun j => ?_⟩
    · exact (Category.assoc _ y _).trans ((congrArg (_ ≫ ·) hy).trans ht.1)
    · exact (Category.assoc _ y _).trans ((congrArg (_ ≫ ·) (hyj j)).trans (ht.2 (some j)))
    · exact ((congrArg (m ≫ ·) hy).symm.trans (Category.assoc m y _).symm).trans
        ((congrArg (· ≫ _) h₂).trans ht.1.symm)
    · obtain _ | j := j
      · exact h₁.trans (ht.2 none).symm
      · exact ((congrArg (m ≫ ·) (hyj j)).symm.trans (Category.assoc m y _).symm).trans
          ((congrArg (· ≫ _) h₂).trans (ht.2 (some j)).symm)

/-- **The unit sheaf on labelled families** over affine parameters is compact. -/
theorem hasCompactUnit_labelledFamilies (hgen : UnitGenerates hp)
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    (hb : leftFibrations b) (hB : HasCompactUnits hp (𝟙 S) b) (J : Type) [Finite J] {v : U ⟶ S}
    (hv : leftFibrations v) {c : U _⦋0⦌} (hc : IsStronglyInitial c) :
    HasCompactUnit hp (labelledFamilies.proj b v J ≫ v) := by
  have := hv.innerFibration
  have : Quasicategory U := quasicategory_of_innerFibration v
  induction J using Finite.induction_empty_option with
  | of_equiv e h =>
    obtain ⟨ζ, hζ, hζj⟩ := exists_labelledFamilies_lift (b := b) (v := v)
      (labelledFamilies.proj b v _) (fun j => labelledFamilies.member b v (e j))
      fun j => labelledFamilies.member_comp b v _
    obtain ⟨ζ', hζ', hζj'⟩ := exists_labelledFamilies_lift (b := b) (v := v)
      (labelledFamilies.proj b v _) (fun j => labelledFamilies.member b v (e.symm j))
      fun j => labelledFamilies.member_comp b v _
    have : IsIso ζ := ⟨ζ', labelledFamilies_hom_ext
      (by rw [Category.assoc, hζ', hζ, Category.id_comp]) fun j => by
        rw [Category.assoc, hζj', hζj, e.apply_symm_apply, Category.id_comp],
      labelledFamilies_hom_ext (by rw [Category.assoc, hζ, hζ', Category.id_comp])
      fun j => by rw [Category.assoc, hζj, hζj', e.symm_apply_apply, Category.id_comp]⟩
    have := h.of_isIso ζ
    rwa [← Category.assoc, hζ] at this
  | h_empty =>
    obtain ⟨ζ, hζ, -⟩ := exists_labelledFamilies_lift (b := b) (v := v) (J := PEmpty) (𝟙 U)
      (fun j => j.elim) fun j => j.elim
    have : IsIso (labelledFamilies.proj b v PEmpty) := ⟨ζ, labelledFamilies_hom_ext
      (by rw [Category.assoc, hζ, Category.comp_id, Category.id_comp]) fun j => j.elim, hζ⟩
    exact (hasCompactUnit_of_isStronglyInitial hgen v hc).of_isIso _
  | @h_option J _ h =>
    obtain ⟨y, hy, hsq⟩ := isPullback_labelledFamilies_option (b := b) v J
    have hJ : leftFibrations (labelledFamilies.proj b v J ≫ v) :=
      SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ (leftFibrations_labelledFamilies hb v J) hv
    have := hJ.innerFibration
    have : Quasicategory (labelledFamilies b v J) :=
      quasicategory_of_innerFibration (labelledFamilies.proj b v J ≫ v)
    have hy' := hB.of_isPullback hsq hJ
    rw [Category.comp_id] at hy'
    rw [← hy, Category.assoc]
    exact hy'.hasCompactUnit hgen hS hJ
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq hb) h

/-- **Linked families have compact units** when the sets of links are closed under sources of edges
and cut out over the affine parts of the base. -/
theorem hasCompactUnits_linkedFamilies (hgen : UnitGenerates hp)
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    (hb : leftFibrations b) (hB : HasCompactUnits hp (𝟙 S) b) {J : Type} [Finite J] {v : K ⟶ S}
    (hv : leftFibrations v) {Λ : J → J → Set (K _⦋0⦌)}
    (hΛ : ∀ (i j : J) {x y : K _⦋0⦌}, SSet.Edge x y → y ∈ Λ i j → x ∈ Λ i j)
    (hcut : ∀ i j, IsLocallyCutOut p v (Λ i j)) :
    HasCompactUnits hp v (linkedFamilies.proj b v Λ) := by
  intro U W g a f hsq hg c hc
  let e := hsq.isoIsPullback _ _ (isPullback_linkedFamilies b v Λ g)
  have h := (HasCompactUnit.linkedFamilies (Λ := fun i j => g.app _ ⁻¹' Λ i j) hS hb
    (fun J' _ U v hv c hc => hasCompactUnit_labelledFamilies hgen hS hb hB J' hv hc)
    (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hg hv) hc
    (fun i j {x y} e => hΛ i j (e.map g)) fun i j => (hcut i j).comp hg).of_isIso e.hom
  rwa [← Category.assoc, hsq.isoIsPullback_hom_snd] at h

end SatakeTheory
