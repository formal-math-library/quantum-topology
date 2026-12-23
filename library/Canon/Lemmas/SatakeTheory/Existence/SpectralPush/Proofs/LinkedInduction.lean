import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.LinkedUnit

/-!
# Compact unit sheaves on linked families over affine parameters

Induction on the number of pairs of labels that are linked somewhere but not everywhere reduces the
linked families over affine parameters to families without links.

## Main definitions and results

* `SatakeTheory.IsLocallyCutOut`: sets of vertices cut out over all affine parts.
* `SatakeTheory.HasCompactUnit.linkedFamilies`: the unit sheaf is compact.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves
open DerivedGeometry
open scoped Cardinal

noncomputable section

namespace SatakeTheory

variable {M S K L U B : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} {b : B ⟶ S} {J : Type}

variable (p) in
/-- A set of vertices of the parameters is *cut out* over their affine parts. -/
def IsLocallyCutOut (v : K ⟶ S) (Λ : Set (K _⦋0⦌)) : Prop :=
  ∀ ⦃U : SSet.{u + 1}⦄ (g : U ⟶ K), leftFibrations g → ∀ c : U _⦋0⦌, IsStronglyInitial c →
    IsCutOut p (g ≫ v) (g.app _ ⁻¹' Λ)

/-- Restriction of a set that is cut out. -/
theorem IsLocallyCutOut.comp {v : K ⟶ S} {Λ : Set (K _⦋0⦌)} (h : IsLocallyCutOut p v Λ)
    {g : L ⟶ K} (hg : leftFibrations g) : IsLocallyCutOut p (g ≫ v) (g.app _ ⁻¹' Λ) :=
  fun U g' hg' c hc => by
    have := h (g' ≫ g) (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hg' hg) c hc
    rwa [Category.assoc] at this

/-- The set of all vertices is cut out. -/
theorem isLocallyCutOut_univ (v : K ⟶ S) : IsLocallyCutOut p v Set.univ := fun _ _ _ _ _ =>
  ⟨Empty, inferInstance, Empty.elim, fun a => a.elim, fun a => a.elim,
    fun _ hy => absurd trivial hy⟩

variable [Quasicategory S] {hp : IsModuleFamily p}

/-- Compact unit sheaves are kept by isomorphisms of the parameters. -/
theorem HasCompactUnit.of_isIso {v : K ⟶ S} (hv : HasCompactUnit hp v) (z : L ⟶ K) [IsIso z] :
    HasCompactUnit hp (z ≫ v) := by
  have hid : ∀ {C : SSet.{u + 1}} (w : C ⟶ S) (y : C ⟶ C) (h : y ≫ w = w), y = 𝟙 C →
      pullbackFunctor hp.family y h = 𝟙 _ := by
    rintro C w _ h rfl
    refine ObjectProperty.hom_ext _ (FamilySheaves.hom_ext ?_)
    rw [whiskerLeft_pullbackFunctor, id_whiskerRight, Category.id_comp]
    exact ((MonoidalCategory.whiskerLeft_id _ _ =≫ _).trans (Category.id_comp _)).symm
  have h₁ := (pullbackFunctor_comp hp.family z (rfl : z ≫ v = _) (inv z)
    (IsIso.inv_hom_id_assoc z v)).trans (hid v _ _ (IsIso.inv_hom_id z))
  have h₂ := (pullbackFunctor_comp hp.family (inv z) (IsIso.inv_hom_id_assoc z v) z
    (rfl : z ≫ v = _)).trans (hid (z ≫ v) _ _ (IsIso.hom_inv_id z))
  have : IsIso (pullbackFunctor hp.family z (rfl : z ≫ v = _)).hom :=
    ⟨(pullbackFunctor hp.family (inv z) (IsIso.inv_hom_id_assoc z v)).hom,
      congrArg (fun φ => φ.hom) h₁, congrArg (fun φ => φ.hom) h₂⟩
  have : Quasicategory (underlyingQCat (sheaves hp.family v)).obj :=
    (underlyingQCat (sheaves hp.family v)).property
  exact .of_isEquivalence (isEquivalence_of_isIso
    (pullbackFunctor hp.family z (rfl : z ≫ v = _)).hom) hv

omit [Quasicategory S] in
/-- When two labels are linked nowhere or everywhere, the linked families are the families for the
classes of labels. -/
theorem exists_isIso_linkedFamilies (v : U ⟶ S) {Λ : J → J → Set (U _⦋0⦌)}
    (hΛ : ∀ i j, Λ i j = ∅ ∨ Λ i j = Set.univ) :
    ∃ ζ : labelledFamilies b v (Quot fun i j => Λ i j = Set.univ) ⟶ linkedFamilies b v Λ,
      IsIso ζ ∧ ζ ≫ linkedFamilies.proj b v Λ = labelledFamilies.proj b v _ := by
  refine ⟨linkedFamilies.lift (labelledFamilies.proj b v _)
    (fun j => labelledFamilies.member b v (Quot.mk _ j))
    (fun j => labelledFamilies.member_comp b v _) fun i j n x hx => ?_, ?_,
    linkedFamilies.lift_proj _ _ _ _⟩
  · have h := (hΛ i j).resolve_left fun h => by
      have := hx (SimplexCategory.const ⦋0⦌ n.unop 0)
      rwa [h] at this
    rw [Quot.sound (r := fun i j => Λ i j = Set.univ) h]
  · refine (NatTrans.isIso_iff_isIso_app _).2 fun n =>
      (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun x => ?_⟩
    · refine Subtype.ext (Prod.ext (congrArg (fun z => z.1.1.1) h) (funext fun q => ?_))
      obtain ⟨j, rfl⟩ := Quot.exists_rep q
      exact congrFun (congrArg (fun z => z.1.1.2) h) j
    · refine ⟨⟨(x.1.1.1, Quot.lift x.1.1.2 fun i j h => linkedFamilies.member_app_eq x fun e => ?_),
        fun q => ?_⟩, rfl⟩
      · rw [h]
        trivial
      · obtain ⟨j, rfl⟩ := Quot.exists_rep q
        exact x.1.2 j

/-- **The unit sheaf on linked families** over affine parameters is compact if it is so on the
families without links. -/
theorem HasCompactUnit.linkedFamilies [Finite J]
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    (hb : leftFibrations b)
    (hB : ∀ (J' : Type) [Finite J'] {U : SSet.{u + 1}} (v : U ⟶ S), leftFibrations v →
      ∀ c : U _⦋0⦌, IsStronglyInitial c → HasCompactUnit hp (labelledFamilies.proj b v J' ≫ v))
    {v : U ⟶ S} (hv : leftFibrations v) {c : U _⦋0⦌} (hc : IsStronglyInitial c)
    {Λ : J → J → Set (U _⦋0⦌)}
    (hΛ : ∀ (i j : J) {x y : U _⦋0⦌}, SSet.Edge x y → y ∈ Λ i j → x ∈ Λ i j)
    (hcut : ∀ i j, IsLocallyCutOut p v (Λ i j)) :
    HasCompactUnit hp (linkedFamilies.proj b v Λ ≫ v) := by
  obtain ⟨n, h⟩ : ∃ n, (Set.ofPred fun e : J × J =>
      Λ e.1 e.2 ≠ ∅ ∧ Λ e.1 e.2 ≠ Set.univ).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    subst h
    by_cases hE : ∃ i j, Λ i j ≠ ∅ ∧ Λ i j ≠ Set.univ
    · obtain ⟨i, j, hij⟩ := hE
      have hcut₀ := hcut i j (𝟙 U) (SSet.leftHornInclusions.{u + 1}.rlp.id_mem U) c hc
      rw [Category.id_comp] at hcut₀
      refine .linkedFamilies_of_isCutOut hS hv hc hb hΛ i j hcut₀
        (fun {V} r hr ⟨x, hx⟩ hrx => ?_) ?_
      · refine ih _ (Set.ncard_lt_ncard ⟨fun e he => ⟨fun h => he.1 ?_, fun h => he.2 ?_⟩,
          fun h => (h (a := (i, j)) hij).1 (Set.eq_empty_of_forall_notMem hrx)⟩)
          (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hr hv) hx
          (fun i j {x y} e => hΛ i j (e.map r)) (fun i j => (hcut i j).comp hr) rfl
        · change r.app _ ⁻¹' Λ e.1 e.2 = ∅
          rw [h, Set.preimage_empty]
        · change r.app _ ⁻¹' Λ e.1 e.2 = Set.univ
          rw [h, Set.preimage_univ]
      · have hΛ' : ∀ i' j', {y | i' = i ∧ j' = j ∨ y ∈ Λ i' j'} = Set.univ ∧ i' = i ∧ j' = j ∨
            {y | i' = i ∧ j' = j ∨ y ∈ Λ i' j'} = Λ i' j' := fun i' j' => by
          by_cases h : i' = i ∧ j' = j
          · exact Or.inl ⟨Set.eq_univ_of_forall fun _ => Or.inl h, h⟩
          · exact Or.inr (Set.ext fun _ => or_iff_right h)
        refine ih _ (Set.ncard_lt_ncard ⟨fun e he => ?_, fun h => ?_⟩) hv hc (fun i' j' x y e => ?_)
          (fun i' j' => ?_) rfl
        · obtain ⟨h, -⟩ | h := hΛ' e.1 e.2
          · exact absurd h he.2
          · exact ⟨fun h' => he.1 (h.trans h'), fun h' => he.2 (h.trans h')⟩
        · exact (h (a := (i, j)) hij).2 (Set.eq_univ_of_forall fun _ => Or.inl ⟨rfl, rfl⟩)
        · exact fun hy => hy.imp_right (hΛ i' j' e)
        · obtain ⟨h, -⟩ | h := hΛ' i' j'
          · exact (congrArg (IsLocallyCutOut p v) h).mpr (isLocallyCutOut_univ v)
          · exact (congrArg (IsLocallyCutOut p v) h).mpr (hcut i' j')
    · obtain ⟨ζ, _, hζ⟩ := exists_isIso_linkedFamilies (b := b) v fun i j => by
        by_contra h
        exact hE ⟨i, j, not_or.1 h⟩
      have := (hB _ v hv c hc).of_isIso (inv ζ)
      rwa [← hζ, Category.assoc, IsIso.inv_hom_id_assoc] at this

end SatakeTheory
