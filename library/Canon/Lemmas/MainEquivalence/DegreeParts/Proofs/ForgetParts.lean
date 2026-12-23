import Canon.Lemmas.LanglandsStatement.RankOne.PoincareMultiplicative
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DistinctValues
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.PartSquares
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SpreadParts

/-!
# Parts of the functions near distinct points when points are added

Let `f : W' ⟶ V × T` be affine such that inverse images of sheaves along `W' ⟶ V` and its products
are fully faithful.  A part of the functions on the maps to `W'` from the neighbourhoods of tuples
of distinct points stays a part when points are added: the weight of `T` at them is zero.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `MainEquivalence.forgetPowerMap`: the product of a power of `f` with a prestack.
* `MainEquivalence.sourceModel`, `MainEquivalence.targetModel`: the comparison with powers.
* `MainEquivalence.IsDegreePart.forget`: parts stay parts.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor AlgebraicGeometry
open Limits (productIsProduct)

noncomputable section

namespace MainEquivalence

attribute [local instance] hasFiniteProducts_prestack

section Powers

variable {k : Type u} [Field k] {W' V T : Prestack k} (f : W' ⟶ prod V T) (μ : Type u) [Finite μ]
  {R R₀ : Prestack k}

/-- The product of the power of a map to a product with a prestack. -/
def forgetPowerMap (R : Prestack k) : prod (∏ᶜ fun _ : μ => W') R ⟶
    prod (∏ᶜ fun _ : μ => T) (prod (∏ᶜ fun _ : μ => V) R) :=
  prod.map (prod.lift (Limits.Pi.map fun _ => f ≫ prod.snd V T)
    (Limits.Pi.map fun _ => f ≫ prod.fst V T)) (𝟙 R) ≫ (prodAssoc _ _ R).hom

/-- Products with another prestack are base changes. -/
theorem isPullback_powerMap (r : R ⟶ R₀) :
    IsPullback (Hom.points (forgetPowerMap f μ R)) (Hom.points (prod.map (𝟙 _) r))
      (Hom.points (prod.map (𝟙 _) (prod.map (𝟙 _) r))) (Hom.points (forgetPowerMap f μ R₀)) := by
  have h {Y Z : Prestack k} (g : Y ⟶ Z) [IsIso g] : IsIso (Hom.points g) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map g))
  let A := ∏ᶜ fun _ : μ => W'
  let P := ∏ᶜ fun _ : μ => T
  let Q := ∏ᶜ fun _ : μ => V
  have := h (prodAssoc P Q R).hom
  have := h (prodAssoc P Q R₀).hom
  let g : A ⟶ prod P Q := prod.lift (Limits.Pi.map fun _ => f ≫ prod.snd V T)
    (Limits.Pi.map fun _ => f ≫ prod.fst V T)
  have e : (prodAssoc P Q R).hom ≫ prod.map (𝟙 P) (prod.map (𝟙 Q) r) =
      prod.map (𝟙 _) r ≫ (prodAssoc P Q R₀).hom := by
    refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;> simp only [prodAssoc, Category.assoc,
      prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_snd.{u},
      reassoc_of% @prod.map_fst.{u}, reassoc_of% @prod.map_snd.{u}, Category.comp_id,
      Category.id_comp]
  refine IsPullback.paste_horiz ?_ (.of_horiz_isIso ⟨congrArg Hom.points e⟩)
  have hg (R : Prestack k) : Hom.points (prod.map g (𝟙 R)) ≫ Hom.points (prod.snd _ R) =
      Hom.points (prod.snd A R) :=
    congrArg (fun m : prod A R ⟶ R => Hom.points m) ((prod.map_snd _ _).trans (Category.comp_id _))
  refine .of_right (h₁₂ := Hom.points (prod.snd _ R)) (h₂₂ := Hom.points (prod.snd _ R₀))
    (v₁₃ := Hom.points r) ?_ (congrArg Hom.points (?_ : prod.map g (𝟙 R) ≫ prod.map (𝟙 _) r =
      prod.map (𝟙 A) r ≫ prod.map g (𝟙 R₀))) (isPullback_prodMap_id _ r).flip
  · exact (hg R).symm ▸ (hg R₀).symm ▸ (isPullback_prodMap_id A r).flip
  · rw [prodMap_comp_prodMap, prodMap_comp_prodMap, Category.comp_id, Category.id_comp,
      Category.comp_id, Category.id_comp]

variable {f} in
/-- The products of a power of an affine map with a prestack are affine. -/
theorem isAffineMorphism_powerMap (hf : IsAffineMorphism (Hom.points f)) :
    IsAffineMorphism (Hom.points (forgetPowerMap f μ R)) := by
  have := animatedAlgebras.quasicategory k
  have (A : Prestack k) := quasicategory_of_leftFibrations A.property
  obtain ⟨hB⟩ := exists_isLimit_prod (productIsProduct fun _ : μ => T)
    (productIsProduct fun _ : μ => V)
  refine (isAffineMorphism_of_isLimit_fan hf (productIsProduct fun _ : μ => W') hB
    (fun j => prod.hom_ext ?_ ?_) R).comp (isAffineMorphism_points_of_isIso _)
  · rw [Category.assoc, prod.lift_fst, ← Category.assoc, prod.lift_snd]
    exact (Limits.Pi.map_π _ _).trans (Category.assoc _ _ _).symm
  · rw [Category.assoc, prod.lift_snd, ← Category.assoc, prod.lift_fst]
    exact (Limits.Pi.map_π _ _).trans (Category.assoc _ _ _).symm

variable {μ f} in
/-- Parts of the functions on powers stay parts when the product is with another prestack. -/
theorem IsDegreePart.prodMap_powerMap [CharZero k] (hf : IsAffineMorphism (Hom.points f))
    (hT : IsPerfectArtinStack T) {r : R ⟶ R₀} (hr : SSet.leftFibrations (Hom.points r))
    {ℓ : SheafClasses (prod (∏ᶜ fun _ : μ => T) (prod (∏ᶜ fun _ : μ => V) R₀))}
    (hℓ : ℓ ∈ dualisableClasses _) {c : _}
    {w : (sheafPullback (forgetPowerMap f μ R₀)).obj c ⟶ Tori.unitSheaf _}
    (hw : IsDegreePart (forgetPowerMap f μ R₀) (prod.snd _ _) ℓ w)
    (sq : prod.map (𝟙 _) r ≫ forgetPowerMap f μ R₀ =
      forgetPowerMap f μ R ≫ prod.map (𝟙 _) (prod.map (𝟙 _) r)) :
    IsDegreePart (forgetPowerMap f μ R) (prod.snd _ _)
      (pullbackClass (prod.map (𝟙 _) (prod.map (𝟙 _) r)) ℓ) (pullFunctions sq w) := by
  have hl (A : Prestack k) {B C : Prestack k} {s : B ⟶ C}
      (hs : SSet.leftFibrations (Hom.points s)) :
      SSet.leftFibrations (Hom.points (prod.map (𝟙 A) s)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_prodMap_id A s).flip hs
  have hp := hasPerfectFibres_of_isAffineMorphism (isAffineMorphism_powerMap μ hf (R := R₀))
  have := isLeftAdjoint_of_hasPerfectFibres hp
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback (forgetPowerMap f μ R₀))
  exact hw.pull sq (prod.map_snd _ _) hℓ
    (b := (sheafPullback (forgetPowerMap f μ R₀)).rightAdjoint.obj (Tori.unitSheaf _))
    (β := adj.counit.app _) (fun N => (adj.homEquiv N _).symm.bijective)
    (keepsCounits_of_isPullback hp (hl _ (hl _ hr)) (isPullback_powerMap f μ r) sq _)
    fun V => keepsCounits_of_isPullback (hasPerfectFibres_prodSnd (isPerfectArtinStack_power hT μ
      (productIsProduct fun _ : μ => T)) _) (hl _ hr) (isPullback_prodMap_id _ _).flip
        (prod.map_snd _ _) V

end Powers

section Models

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W' V T R R₀ : Prestack k}
  (f : W' ⟶ prod V T) {κ μ : Type u} [Finite μ] (i : μ → κ) (ρ : distinctSpread X V κ ⟶ R)

/-- The values in `W'` at some points and the image in `R` of the map to `V`. -/
def sourceModel : distinctSpread X W' κ ⟶ prod (∏ᶜ fun _ : μ => W') R :=
  prod.lift (distinctValues X W' i)
    (distinctSpreadMap X f κ ≫ distinctSpreadMap X (prod.fst V T) κ ≫ ρ)

/-- The values in `T` and `V` at some points and the image in `R` of the map to `V`. -/
def targetModel : distinctSpread X (prod V T) κ ⟶
    prod (∏ᶜ fun _ : μ => T) (prod (∏ᶜ fun _ : μ => V) R) :=
  prod.lift (distinctValues X (prod V T) i ≫ Limits.Pi.map fun _ => prod.snd V T)
    (distinctSpreadMap X (prod.fst V T) κ ≫ prod.lift (distinctValues X V i) ρ)

/-- The comparisons commute with `f`. -/
theorem sourceModel_powerMap :
    sourceModel X f i ρ ≫ forgetPowerMap f μ R = distinctSpreadMap X f κ ≫ targetModel X i ρ := by
  have e₁ := distinctSpreadMap_values X f i
  have e₂ := distinctSpreadMap_values X (prod.fst V T) i
  have h : distinctValues X W' i ≫ prod.lift (Limits.Pi.map fun _ => f ≫ prod.snd V T)
      (Limits.Pi.map fun _ => f ≫ prod.fst V T) =
        prod.lift (distinctSpreadMap X f κ ≫ distinctValues X (prod V T) i ≫
          Limits.Pi.map fun _ => prod.snd V T)
        (distinctSpreadMap X f κ ≫ distinctSpreadMap X (prod.fst V T) κ ≫
          distinctValues X V i) := by
    rw [e₂, ← Category.assoc, e₁, ← Category.assoc, e₁, comp_prodLift, Category.assoc,
      Category.assoc, Limits.Pi.map_comp_map, Limits.Pi.map_comp_map]
  rw [sourceModel, forgetPowerMap, ← Category.assoc, prod.lift_map, Category.comp_id,
    lift_prodAssoc, h, prod.lift_fst, prod.lift_snd, targetModel, comp_prodLift, comp_prodLift, comp_prodLift]

variable {i} (hi : Function.Injective i) {ρ} {ρ₀ : distinctSpread X V μ ⟶ R₀} {r : R ⟶ R₀}
  (hr : ρ ≫ r = distinctSpreadForget X V hi ≫ ρ₀)

include hr in
/-- The comparison for `W'` when points are left out. -/
theorem sourceModel_forget : sourceModel X f i ρ ≫ prod.map (𝟙 _) r =
    distinctSpreadForget X W' hi ≫ sourceModel X f id ρ₀ := by
  rw [sourceModel, sourceModel, prod.lift_map, comp_prodLift, Category.comp_id,
    distinctSpreadForget_values, ← Category.assoc (distinctSpreadForget X W' hi),
    distinctSpreadForget_map, Category.assoc, Category.assoc, hr, Category.assoc,
    ← Category.assoc (distinctSpreadForget _ _ hi), distinctSpreadForget_map, Category.assoc]

include hr in
/-- The comparison for `V × T` when points are left out. -/
theorem targetModel_forget : targetModel X (T := T) i ρ ≫ prod.map (𝟙 _) (prod.map (𝟙 _) r) =
    distinctSpreadForget X (prod V T) hi ≫ targetModel X id ρ₀ := by
  rw [targetModel, targetModel, prod.lift_map, comp_prodLift (distinctSpreadForget X _ hi),
    Category.comp_id]
  refine congrArg₂ prod.lift ?_ ?_
  · rw [← Category.assoc, distinctSpreadForget_values]
  · rw [Category.assoc, prod.lift_map, Category.comp_id, hr, ← distinctSpreadForget_values X V hi,
      ← comp_prodLift, ← Category.assoc, ← distinctSpreadForget_map, Category.assoc]

end Models

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSeparated X.hom] {W' V T : Prestack k} {κ μ ν : Type u}

section Equivalences

variable [Finite μ]

/-- Over tuples of distinct points the comparison is an equivalence on sheaves. -/
theorem isEquivalence_sourceModel (hW' : IsDerivedStack W'.obj) (f : W' ⟶ prod V T) :
    (sheafPullback (sourceModel X f (id : μ → μ) (distinctSpreadProj X V μ))).IsEquivalence := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  rw [sourceModel, distinctSpreadMap_proj, distinctSpreadMap_proj]
  exact (isPointwiseEquivalence_values X hW').isEquivalence_qcohHo_map

/-- Over tuples of distinct points the comparison is an equivalence on sheaves. -/
theorem isEquivalence_targetModel (hV : IsDerivedStack V.obj) (hT : IsDerivedStack T.obj) :
    (sheafPullback (targetModel X (T := T) (id : μ → μ)
      (distinctSpreadProj X V μ))).IsEquivalence := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hP := productIsProduct fun _ : μ => T
  have h := (isPointwiseEquivalence_distinctSpread_prod X hV hT hP).comp
    (isPointwiseEquivalence_prodMap_right _ (isPointwiseEquivalence_values X hV))
  refine IsPointwiseEquivalence.isEquivalence_qcohHo_map (Eq.mp (congrArg IsPointwiseEquivalence
    ((prod.lift_map _ _ _ _).trans ?_)) h)
  refine congrArg (prod.lift · _) ((Category.comp_id _).trans (Limits.Pi.hom_ext _ _ fun j => ?_))
  rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, distinctValues_π]
  exact (hP.fac _ ⟨j⟩).trans (Category.assoc _ _ _).symm

/-- The values in `V` at the other points determine sheaves. -/
theorem fullyFaithful_sourceModel [Finite ν] (hW' : IsDerivedStack W'.obj) {f : W' ⟶ prod V T}
    (hf : universallyFaithful k (f ≫ prod.fst V T)) {i : μ → κ} {j : ν → κ}
    (h : Function.Bijective (Sum.elim i j)) : Nonempty (sheafPullback (sourceModel X f i
      (prod.lift (distinctValues X V j) (distinctSpreadProj X V κ)))).FullyFaithful := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := (isPointwiseEquivalence_values_sum X hW' h).isEquivalence_qcohHo_map
  let g := Limits.Pi.map fun _ : ν => f ≫ prod.fst V T
  obtain ⟨hg⟩ := universallyFaithful_of_isLimit_fan hf (productIsProduct fun _ : ν => W')
    (productIsProduct fun _ : ν => V) (g := g) (fun j => Limits.Pi.map_π _ _) (distinctTuples X κ)
      (∏ᶜ fun _ : μ => W')
  have e : sourceModel X f i (prod.lift (distinctValues X V j) (distinctSpreadProj X V κ)) =
      prod.lift (distinctValues X W' i) (prod.lift (distinctValues X W' j)
        (distinctSpreadProj X W' κ)) ≫ prod.map (𝟙 _) (prod.map g (𝟙 _)) := by
    have h := distinctSpreadMap_values X (prod.fst V T) j
    rw [prod.lift_map, prod.lift_map, sourceModel, comp_prodLift, comp_prodLift,
      distinctSpreadMap_proj, distinctSpreadMap_proj, Category.comp_id, Category.comp_id, h,
      ← Category.assoc, distinctSpreadMap_values, Category.assoc, Limits.Pi.map_comp_map]
  rw [e, sheafPullback_comp]
  exact ⟨hg.comp (.ofFullyFaithful _)⟩

end Equivalences

/-- **Parts of the functions near distinct points** stay such when points are added. -/
theorem IsDegreePart.forget [Finite κ] {i : μ → κ} (hi : Function.Injective i) {f : W' ⟶ prod V T}
    (ha : IsAffineMorphism (Hom.points f)) (hW' : IsDerivedStack W'.obj) (hV : IsDerivedStack V.obj)
    (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T) (hF : ∀ Z : Prestack k, Nonempty
      (sheafPullback (prod.map (𝟙 Z) (f ≫ prod.fst V T))).FullyFaithful)
    (ℓ : (SheafClasses (distinctSpread X (prod V T) μ))ˣ)
    {c : qcohHo.obj (op (distinctSpread X (prod V T) μ))}
    {w : (sheafPullback (distinctSpreadMap X f μ)).obj c ⟶ Tori.unitSheaf (distinctSpread X W' μ)}
    (hw : IsDegreePart (distinctSpreadMap X f μ) (distinctSpreadMap X (prod.fst V T) μ) ℓ w) :
    IsDegreePart (distinctSpreadMap X f κ) (distinctSpreadMap X (prod.fst V T) κ)
      (pullbackClass (distinctSpreadForget X (prod V T) hi) ℓ)
      (pullFunctions (distinctSpreadForget_map X W' hi f) w) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : Finite μ := .of_injective i hi
  let ν := {x : κ // x ∉ Set.range i}
  let j : ν → κ := Subtype.val
  have hij : Function.Bijective (Sum.elim i j) :=
    ⟨hi.sumElim Subtype.val_injective fun a b h => b.2 ⟨a, h⟩, fun x =>
      (em (x ∈ Set.range i)).elim (fun ⟨a, h⟩ => ⟨.inl a, h⟩) fun h => ⟨.inr ⟨x, h⟩, rfl⟩⟩
  let ρ := prod.lift (distinctValues X V j) (distinctSpreadProj X V κ)
  let r := prod.snd (∏ᶜ fun _ : ν => V) _ ≫ distinctForget X hi
  have hρ : ρ ≫ r = distinctSpreadForget X V hi ≫ distinctSpreadProj X V μ := by
    rw [← Category.assoc, prod.lift_snd, distinctSpreadForget_proj]
  have hr : SSet.leftFibrations (Hom.points r) :=
    InfinityCat.IsDiscreteLeftFibration.leftFibrations_of_comp
      ((isDiscreteLeftFibration_fullSubcomplex_ι distinctPoints_closed).comp
        (InfinityCat.isDiscreteLeftFibration_nerveElements _ _)) (Hom.points_proj r)
          (Prestack.prod _ _).property
  have := isEquivalence_sourceModel X (μ := μ) hW' f
  have := isEquivalence_targetModel X (μ := μ) hV hT
  have := (isPointwiseEquivalence_values X (μ := μ) hV).isEquivalence_qcohHo_map
  have := (isPointwiseEquivalence_values_sum X hV hij).isEquivalence_qcohHo_map
  obtain ⟨hff⟩ := fullyFaithful_sourceModel X hW' hF hij
  obtain ⟨ℓ₀, rfl⟩ := (Units.mapEquiv (MulEquiv.ofBijective _
    (bijective_pullbackClass_of_isEquivalence (targetModel X (T := T) (id : μ → μ)
      (distinctSpreadProj X V μ))))).surjective ℓ
  have sq := sourceModel_powerMap X f (id : μ → μ) (distinctSpreadProj X V μ)
  have sq' : prod.map (𝟙 _) r ≫ forgetPowerMap f μ _ =
      forgetPowerMap f μ _ ≫ prod.map (𝟙 _) (prod.map (𝟙 _) r) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_powerMap f μ r).w.symm)
  obtain ⟨c₀, w₀, j₀, rfl⟩ := exists_pullFunctions sq w
  have h₁ : IsDegreePart (forgetPowerMap f μ (distinctTuples X μ)) (prod.snd _ _) ℓ₀ w₀ :=
    IsDegreePart.of_pull sq (prod.lift_snd _ _) (by simpa using hw.of_iso j₀.symm)
  have h₂ := h₁.prodMap_powerMap ha hT' hr (unit_mem_dualisableClasses ℓ₀) sq'
  have h₃ := (h₂.of_bijective (sourceModel_powerMap X f i ρ) (prod.lift_snd _ _)
    fun N => hff.map_bijective _ _).of_isEquivalence
  obtain ⟨j₁, hj₁⟩ := exists_pullFunctions_eq sq (distinctSpreadForget_map X W' hi f) sq'
    (sourceModel_powerMap X f i ρ) (sourceModel_forget X f hi hρ).symm
      (targetModel_forget X hi hρ).symm w₀
  have h₄ := h₃.of_iso ((sheafPullback (distinctSpreadForget X (prod V T) hi)).mapIso j₀ ≪≫ j₁)
  rw [pullbackClass_pullbackClass, targetModel_forget X hi hρ, ← pullbackClass_pullbackClass] at h₄
  rw [pullFunctions_comp, hj₁]
  exact Eq.mp (congrArg (IsDegreePart _ _ _) (by simp)) h₄

end MainEquivalence
