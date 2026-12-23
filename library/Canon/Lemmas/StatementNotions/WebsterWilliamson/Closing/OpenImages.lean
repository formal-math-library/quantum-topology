import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Thom
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.SupportImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ThomClass

/-!
# Direct images of classes for open substacks

Let `j` be the inclusion of an open substack that contains the zeros `Z` of some functions on a
quotient stack. A class `τ` of the constant sheaf on `Z` sends classes on the open substack to
classes on the stack: it restricts a class to `Z` and multiplies it by `τ`.

## Main definitions

* `Map.IsOpenAround`: the map is the inclusion of an open substack around the zeros.
* `Classes.openImage`: the direct image, for classes of any sheaf.

## Main results

* `Classes.comap_openImage`, `Classes.comap_pull_openImage`: the direct image is natural.
* `Classes.openImage_mul`: the direct image is linear for Chern classes.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson.QuotientStack

section Open

variable {k : Type} [CommRing k] {S S' T T' : QuotientStack k}

/-- The map is the inclusion of an open substack that contains the zeros of some functions. -/
structure Map.IsOpenAround (j : Map S' S) (Z : Set (SemiInvariant S)) : Prop where
  bijective_onGroup (A : Type) [CommRing A] [Algebra k A] : Function.Bijective (j.onGroup A)
  injective_onPoints (A : Type) [CommRing A] [Algebra k A] :
    Function.Injective (j.onPoints : S'.Points A → S.Points A)
  exists_openPart : ∃ U : OpenPart S, U.ContainsZeros Z ∧
    ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ Set.range j.onPoints ↔ x ∈ U.1 A

/-- The inverse image of an open substack. -/
def OpenPart.preimage (U : OpenPart T) (φ : Map S T) : OpenPart S :=
  ⟨fun A _ _ ↦ ⟨{x | φ.onPoints x ∈ U.1 A}, fun g x h ↦
    (congrArg (· ∈ U.1 A) (φ.onPoints_smul g x)).mpr ((U.1 A).smul_mem _ h)⟩, fun A _ _ x ↦ by
      obtain ⟨I, hI⟩ := U.2 A (φ.onPoints x)
      exact ⟨I, fun B _ _ f ↦ (iff_of_eq (congrArg (· ∈ U.1 B) (φ.onPoints_mapPoint f x))).trans
        (hI B f)⟩⟩

theorem OpenPart.isOpenAround_inclusion {U : OpenPart S} {Z : Set (SemiInvariant S)}
    (h : U.ContainsZeros Z) : U.inclusion.IsOpenAround Z where
  bijective_onGroup _ _ _ := Function.bijective_id
  injective_onPoints _ _ _ := Subtype.val_injective
  exists_openPart := ⟨U, h, fun _ _ _ _ ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩⟩

/-- The inverse image of an open substack. -/
theorem Map.IsOpenAround.of_preimage {i : Map T' T} {Y : Set (SemiInvariant T)}
    (h : i.IsOpenAround Y) {φ : Map S T} {j : Map S' S}
    (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (j.onGroup A))
    (h₂ : ∀ (A : Type) [CommRing A] [Algebra k A],
      Function.Injective (j.onPoints : S'.Points A → S.Points A))
    (h₃ : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ Set.range j.onPoints ↔ φ.onPoints x ∈ Set.range i.onPoints) {Z : Set (SemiInvariant S)}
    (hZ : φ.IsPreimage Y Z) : j.IsOpenAround Z where
  bijective_onGroup := h₁
  injective_onPoints := h₂
  exists_openPart := by
    obtain ⟨U, hU, hU'⟩ := h.exists_openPart
    exact ⟨U.preimage φ, fun L _ _ x hx ↦ hU L _ fun c hc ↦ (hZ L x ⊥).2 hx c hc,
      fun A _ _ x ↦ (h₃ A x).trans (hU' A _)⟩

end Open

open Charts Chart

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S S' T T' : QuotientStack k}

/-- The extensions by the constant sheaf on the zeros of some functions are those of the
restrictions to an open substack around the zeros. -/
theorem Map.IsOpenAround.bijective_mapExtAddHom {j : Map S' S} {Z : Set (SemiInvariant S)}
    (h : j.IsOpenAround Z) (hj : j.IsSmooth)
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ) (n : ℕ) :
    Function.Bijective ((inverseImage hj ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ Z b) n) := by
  obtain ⟨U, hU, hU'⟩ := h.exists_openPart
  exact bijective_mapExtAddHom_of_mem_range _ _ U hU hj h.bijective_onGroup h.injective_onPoints
    (fun A _ _ x ↦ (hU' A x).2) X n

variable (F ℓ) in
/-- Classes of the constant sheaf on the zeros of some functions, one for each twist. -/
abbrev ZeroClass (Z : Set (SemiInvariant S)) (r : ℕ) : Type w :=
  ∀ b b' : ℤ, b + r = b' → Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ Z b) (constantSheaf F ℓ ∅ b') (2 * r)

section Lift

variable {j : Map S' S} (hj : j.IsSmooth) {Z : Set (SemiInvariant S)}
  (hZ : j.IsOpenAround Z)

/-- The extension of the restriction of a class to the zeros of some functions. -/
def openLift (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ) (n : ℕ) :
    Ext ((inverseImage hj ℤ_[ℓ]).obj P) (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]]
      Ext P (constantSheaf F ℓ Z b) n :=
  extLift ℤ_[ℓ] (inverseImage hj ℤ_[ℓ]) (.refl _) (constantIso F hj ℓ b)
    (constantRestriction F ℓ (Set.empty_subset Z) b) (hZ.bijective_mapExtAddHom hj P b) n

theorem openLift_comap {P Q : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ Q) (b : ℤ)
    (n : ℕ) (y : Ext ((inverseImage hj ℤ_[ℓ]).obj Q) (constantSheaf F ℓ ∅ b) n) :
    openLift @hj hZ P b n ((Ext.mk₀ ((inverseImage hj ℤ_[ℓ]).map f)).comp y (zero_add n)) =
      (Ext.mk₀ f).comp (openLift @hj hZ Q b n y) (zero_add n) := by
  refine .trans ?_ (extLift_comp ℤ_[ℓ] (inverseImage hj ℤ_[ℓ]) (f := constantIso F hj ℓ b)
    (h := hZ.bijective_mapExtAddHom hj Q b) (e := .refl _) (e' := .refl _)
    (hZ.bijective_mapExtAddHom hj P b) (zero_add n) (Ext.mk₀ f) y)
  rw [extMap_mk₀ ℤ_[ℓ] (inverseImage hj ℤ_[ℓ]) (u' := (inverseImage hj ℤ_[ℓ]).map f) (by simp)]
  rfl

end Lift

section Square

variable {j : Map S' S} (hj : j.IsSmooth) {Z : Set (SemiInvariant S)}
  (hZ : j.IsOpenAround Z) {i : Map T' T} (hi : i.IsSmooth) {Y : Set (SemiInvariant T)}
  (hY : i.IsOpenAround Y) {φ : Map S T} (hφ : φ.IsSmooth) {φ' : Map S' T'}
  (hφ' : φ'.IsSmooth) (h : i.comp φ' = φ.comp j) (hYZ : φ.IsPreimage Y Z)
  {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} {b : ℤ} {n : ℕ}

/-- The restriction of a class to the zeros of some functions is natural. -/
theorem extMap_openLift
    (y : Ext ((inverseImage hi ℤ_[ℓ]).obj Q) (constantSheaf F ℓ ∅ b) n) :
    extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (.refl _) (locusIso F ℓ hφ hYZ b) n
        (openLift @hi hY Q b n y) =
      openLift @hj hZ ((inverseImage hφ ℤ_[ℓ]).obj Q) b n
        ((Ext.mk₀ (squareMap @hj @hφ @hφ' @hi h (𝟙 ((inverseImage hφ ℤ_[ℓ]).obj Q)))).comp
          (extMap ℤ_[ℓ] (inverseImage hφ' ℤ_[ℓ]) (.refl _) (constantIso F hφ' ℓ b) n y)
            (zero_add n)) := by
  have hψ : (φ.comp j).IsSmooth := Map.IsSmooth.comp hφ hj
  let α := Classes.compIso F ℓ @hj @hφ @hψ rfl
  let β := Classes.compIso F ℓ @hφ' @hi @hψ h
  let M := constantSheaf F ℓ Y b
  let V₁ := inverseImage (F := F) hj ℤ_[ℓ]
  let dM : (inverseImage hψ ℤ_[ℓ]).obj M ≅ V₁.obj (constantSheaf F ℓ Z b) :=
    (α.app M).symm ≪≫ V₁.mapIso (locusIso F ℓ hφ hYZ b)
  refine (extMap_extLift_eq ℤ_[ℓ] (inverseImage hi ℤ_[ℓ]) (inverseImage hj ℤ_[ℓ])
    (inverseImage hφ ℤ_[ℓ]) (inverseImage hφ' ℤ_[ℓ]) α.hom β.hom
      (hY.bijective_mapExtAddHom hi Q b) (hZ.bijective_mapExtAddHom hj _ b) (e := .refl _)
      (e₁ := .refl _) (f₁ := constantIso F hj ℓ b)
      (r₁ := constantRestriction F ℓ (Set.empty_subset Z) b)
      (gX := .refl _)
      (gX' := β.app Q ≪≫ (α.app Q).symm) (dX := (α.app Q).symm) (dM := dM)
      (gL' := constantIso F hφ' ℓ b) (gM' := β.app M ≪≫ dM) ?_ ?_ ?_ rfl ?_ y).trans ?_
  · exact (Category.comp_id _).trans ((V₁.map_id _).trans (α.hom_inv_id_app Q).symm)
  · exact (α.hom_inv_id_app_assoc M _).symm
  · exact (congrArg (· ≫ β.hom.app Q ≫ α.inv.app Q) ((inverseImage hφ' ℤ_[ℓ]).map_id _)).trans
      (Category.id_comp _)
  · let V := inverseImage (F := F) hi ℤ_[ℓ]
    let G := inverseImage (F := F) hφ ℤ_[ℓ]
    let G' := inverseImage (F := F) hφ' ℤ_[ℓ]
    let L := constantSheaf (S := T) F ℓ ∅ b
    let r := constantRestriction F ℓ (Set.empty_subset Y) b
    let r₁ := constantRestriction F ℓ (Set.empty_subset Z) b
    have h₃ : V₁.map (constantIso F hφ ℓ b).hom ≫ (constantIso F hj ℓ b).hom =
        α.hom.app L ≫ (constantIso F hψ ℓ b).hom :=
      Classes.map_constantIso_compIso @hj @hφ @hψ rfl b
    have h₄ : G'.map (constantIso F hi ℓ b).hom ≫ (constantIso F hφ' ℓ b).hom =
        β.hom.app L ≫ (constantIso F hψ ℓ b).hom :=
      Classes.map_constantIso_compIso @hφ' @hi @hψ h b
    have h₅ : G.map r ≫ (locusIso F ℓ hφ hYZ b).hom = (constantIso F hφ ℓ b).hom ≫ r₁ := rfl
    change G'.map ((constantIso F hi ℓ b).inv ≫ V.map r) ≫ β.hom.app M ≫
      α.inv.app M ≫ V₁.map (locusIso F ℓ hφ hYZ b).hom = (constantIso F hφ' ℓ b).hom ≫
        (constantIso F hj ℓ b).inv ≫ V₁.map r₁
    have h₆ : G'.map (V.map r) ≫ β.hom.app M = β.hom.app L ≫ (inverseImage hψ ℤ_[ℓ]).map r :=
      β.hom.naturality r
    have h₇ : (inverseImage hψ ℤ_[ℓ]).map r ≫ α.inv.app M = α.inv.app L ≫ V₁.map (G.map r) :=
      α.inv.naturality r
    rw [← Iso.eq_comp_inv, Category.assoc] at h₃
    rw [G'.map_comp, Category.assoc, reassoc_of% h₆, reassoc_of% h₇, ← V₁.map_comp, h₅, V₁.map_comp,
      h₃, Category.assoc, Category.assoc, α.inv_hom_id_app_assoc, ← reassoc_of% h₄,
      ← G'.map_comp_assoc, Iso.inv_hom_id, G'.map_id, Category.id_comp]
  · refine congrArg (openLift @hj hZ ((inverseImage hφ ℤ_[ℓ]).obj Q) b n) ?_
    have h₁ : (β.app Q ≪≫ (α.app Q).symm).inv =
        squareMap @hj @hφ @hφ' @hi h (𝟙 ((inverseImage hφ ℤ_[ℓ]).obj Q)) :=
      ((congrArg (· ≫ α.hom.app Q ≫ β.inv.app Q) (V₁.map_id _)).trans (Category.id_comp _)).symm
    rw [extMap_apply, extMap_apply, h₁, Iso.refl_inv, Ext.mk₀_id_comp]
    exact Ext.comp_assoc_of_third_deg_zero ..

end Square

namespace Classes

section Image

variable {j : Map S' S} (hj : j.IsSmooth) {Z : Set (SemiInvariant S)}
  (hZ : j.IsOpenAround Z) {r : ℕ} (τ : ZeroClass F ℓ Z r)
  (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))

/-- The direct image, in one degree. -/
def openImageAt {b b' : ℤ} {n n' : ℕ} (hb : b + r = b') (hn : n + 2 * r = n') :
    Ext ((inverseImage hj ℤ_[ℓ]).obj P) (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]]
      Ext P (constantSheaf F ℓ ∅ b') n' :=
  (τ _ _ hb).postcompOfLinear ℤ_[ℓ] P hn ∘ₗ openLift @hj hZ P b n

/-- The direct image of the classes on an open substack for classes of the constant sheaf on the
zeros of some functions. -/
def openImage : Classes ((inverseImage hj ℤ_[ℓ]).obj P) →ₗ[ℤ_[ℓ]] Classes P :=
  .pi fun b ↦ .pi fun n ↦ if h : 2 * r ≤ n then
    openImageAt @hj hZ τ P (Int.sub_add_cancel b r) (Nat.sub_add_cancel h) ∘ₗ component _ _ else 0

variable {P}

theorem openImage_apply_of_lt {b : ℤ} {n : ℕ} (hn : n < 2 * r)
    (x : Classes ((inverseImage hj ℤ_[ℓ]).obj P)) : openImage @hj hZ τ P x b n = 0 :=
  congrArg (fun f : Classes ((inverseImage hj ℤ_[ℓ]).obj P) →ₗ[ℤ_[ℓ]]
    Ext P (constantSheaf F ℓ ∅ b) n ↦ f x) (dif_neg hn.not_ge)

theorem openImage_apply {b b' : ℤ} {n n' : ℕ} (hb : b + r = b') (hn : n + 2 * r = n')
    (x : Classes ((inverseImage hj ℤ_[ℓ]).obj P)) :
    openImage @hj hZ τ P x b' n' = openImageAt @hj hZ τ P hb hn (x b n) := by
  have h : 2 * r ≤ n' := hn ▸ Nat.le_add_left _ _
  obtain rfl : b = b' - r := eq_sub_of_add_eq hb
  obtain rfl := Nat.eq_sub_of_add_eq hn
  rw [openImage, LinearMap.pi_apply, LinearMap.pi_apply, dif_pos h]
  rfl

/-- The direct image is natural in the sheaf. -/
theorem comap_openImage {Q : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ Q)
    (x : Classes ((inverseImage hj ℤ_[ℓ]).obj Q)) : comap f (openImage @hj hZ τ Q x) =
      openImage @hj hZ τ P (comap ((inverseImage hj ℤ_[ℓ]).map f) x) := by
  funext b' n'
  rw [comap_apply]
  obtain hn | hn := lt_or_ge n' (2 * r)
  · rw [openImage_apply_of_lt @hj hZ τ hn, openImage_apply_of_lt @hj hZ τ hn, Ext.comp_zero]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [openImage_apply @hj hZ τ (Int.sub_add_cancel b' r) rfl,
      openImage_apply @hj hZ τ (Int.sub_add_cancel b' r) rfl, comap_apply]
    refine (Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)).symm.trans ?_
    exact congrArg (Ext.comp · _ _) (openLift_comap @hj hZ f _ n _).symm

theorem raises_openImage : Raises (openImage @hj hZ τ P) r (2 * r) := by
  intro x b' n' h
  obtain hn | hn := lt_or_ge n' (2 * r)
  · exact openImage_apply_of_lt @hj hZ τ hn x
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [openImage_apply @hj hZ τ (Int.sub_add_cancel b' r) rfl, h _ n (Int.sub_add_cancel b' r) rfl,
      map_zero]

variable (c : ChernClasses.{w} k F ℓ) {χ : Character S} {χ' : Character S'}
  (hχ : ∀ {b b' a a' : ℤ} (hb : b + r = b') (ha : a + r = a'), c.Commutes χ (τ _ _ hb) (τ _ _ ha))
  (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S'.Group A),
    χ.value A (j.onGroup A g) = χ'.value A g)

include hχ h in
theorem openImageAt_comp_chern {b b' b₁ b₁' : ℤ} {n n' n₁ n₁' : ℕ} (hb : b + r = b')
    (hb₁ : b₁ + r = b₁') (hn : n + 2 * r = n') (hn₁ : n + 2 = n₁) (ha : b + 1 = b₁)
    (hm : n₁ + 2 * r = n₁') (ha' : b' + 1 = b₁') (hm' : n' + 2 = n₁')
    (y : Ext ((inverseImage hj ℤ_[ℓ]).obj P) (constantSheaf F ℓ ∅ b) n) :
    openImageAt @hj hZ τ P hb₁ hm (y.comp (c.chern χ' ha) hn₁) =
      (openImageAt @hj hZ τ P hb hn y).comp (c.chern χ ha') hm' := by
  obtain ⟨γ, hγ⟩ := (bijective_comp_constantRestriction (F := F) Z b b₁ 2).2
    ((c.chern χ ha).comp (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset Z) b₁)) (add_zero 2))
  obtain rfl : χ.pullback j = χ' := Character.ext h
  have h₁ := comp_extLift ℤ_[ℓ] (inverseImage hj ℤ_[ℓ]) (e := .refl _) (f := constantIso F hj ℓ b)
    (f₂ := constantIso F hj ℓ b₁) (h := hZ.bijective_mapExtAddHom hj P b)
    (h₂ := hZ.bijective_mapExtAddHom hj P b₁) hn₁ hγ y
  have h₂ : extMap ℤ_[ℓ] (inverseImage hj ℤ_[ℓ]) (constantIso F hj ℓ b) (constantIso F hj ℓ b₁) 2
      (c.chern χ ha) = c.chern (χ.pullback j) ha := twistMap_chern_one c hj ha
  rw [h₂] at h₁
  refine (congrArg (Ext.comp · (τ _ _ hb₁) hm) h₁).trans ?_
  refine (Ext.comp_assoc _ _ _ hn₁ (add_comm 2 (2 * r)) (by omega)).trans ?_
  rw [hχ hb hb₁ ha ha' (2 * r + 2) (add_comm 2 (2 * r)) rfl γ hγ]
  exact (Ext.comp_assoc _ _ _ hn rfl (by omega)).symm

include hχ h in
/-- The direct image is linear for Chern classes. -/
theorem openImage_mul (x : Classes ((inverseImage hj ℤ_[ℓ]).obj P)) :
    openImage @hj hZ τ P (c.mul χ' x) = c.mul χ (openImage @hj hZ τ P x) := by
  have h₀ (b' : ℤ) (m n' : ℕ) (hm : m < 2) (hn : m + 2 * r = n') :
      openImage @hj hZ τ P (c.mul χ' x) b' n' = 0 := by
    rw [openImage_apply @hj hZ τ (Int.sub_add_cancel b' r) hn, c.mul_apply_of_lt χ' hm, map_zero]
  refine c.eq_mul (fun b n hn ↦ ?_) fun {b b'} hb n ↦ ?_
  · obtain hn' | hn' := lt_or_ge n (2 * r)
    · exact openImage_apply_of_lt @hj hZ τ hn' _
    · exact h₀ b (n - 2 * r) n (by omega) (by omega)
  · obtain hn | hn := lt_or_ge n (2 * r)
    · rw [openImage_apply_of_lt @hj hZ τ hn, Ext.zero_comp]
      obtain hn' | hn' := lt_or_ge (n + 2) (2 * r)
      · exact openImage_apply_of_lt @hj hZ τ hn' _
      · exact h₀ b' (n + 2 - 2 * r) (n + 2) (by omega) (by omega)
    · have hb' : b - r + 1 = b' - r := by rw [← hb, sub_add_eq_add_sub]
      have hm : n - 2 * r + 2 * r = n := Nat.sub_add_cancel hn
      have hm' : n - 2 * r + 2 + 2 * r = n + 2 := by omega
      have h₁ := openImageAt_comp_chern @hj hZ τ c hχ h (Int.sub_add_cancel b r)
        (Int.sub_add_cancel b' r) hm rfl hb' hm' hb rfl (x (b - r) (n - 2 * r))
      rw [openImage_apply @hj hZ τ (Int.sub_add_cancel b' r) hm', c.mul_apply χ' hb' rfl, h₁,
        openImage_apply @hj hZ τ (Int.sub_add_cancel b r) hm]

end Image

section Square

variable {j : Map S' S} (hj : j.IsSmooth) {Z : Set (SemiInvariant S)}
  (hZ : j.IsOpenAround Z) {i : Map T' T} (hi : i.IsSmooth) {Y : Set (SemiInvariant T)}
  (hY : i.IsOpenAround Y) {φ : Map S T} (hφ : φ.IsSmooth) {φ' : Map S' T'}
  (hφ' : φ'.IsSmooth) (h : i.comp φ' = φ.comp j) (hYZ : φ.IsPreimage Y Z)
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q)
  {r : ℕ} (τ : ZeroClass F ℓ Y r)

/-- The inverse image of classes of the constant sheaf on the zeros of some functions. -/
def _root_.WebsterWilliamson.QuotientStack.ZeroClass.pull : ZeroClass F ℓ Z r :=
  fun b b' hb ↦ locusTwistMap hφ hYZ (.empty φ) b b' (2 * r) (τ _ _ hb)

/-- The direct image is natural. -/
theorem comap_pull_openImage (x : Classes ((inverseImage hi ℤ_[ℓ]).obj Q)) :
    comap f (pull @hφ Q (openImage @hi hY τ Q x)) = openImage @hj hZ (ZeroClass.pull hφ hYZ τ) P
      (comap (squareMap @hj @hφ @hφ' @hi h f) (pull @hφ' _ x)) := by
  have h₁ : squareMap @hj @hφ @hφ' @hi h f = (inverseImage hj ℤ_[ℓ]).map f ≫
      squareMap @hj @hφ @hφ' @hi h (𝟙 ((inverseImage hφ ℤ_[ℓ]).obj Q)) := by
    rw [squareMap, squareMap, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [h₁, ← comap_comap, ← comap_openImage]
  refine congrArg (comap f) (funext fun b' ↦ funext fun n' ↦ ?_)
  rw [pull_apply]
  obtain hn | hn := lt_or_ge n' (2 * r)
  · rw [openImage_apply_of_lt _ _ _ hn, openImage_apply_of_lt _ _ _ hn, map_zero]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [openImage_apply _ _ _ (Int.sub_add_cancel b' r) rfl,
      openImage_apply _ _ _ (Int.sub_add_cancel b' r) rfl, comap_apply, pull_apply]
    refine (extMap_comp ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (locusIso F ℓ hφ hYZ _)
      (constantIso F hφ ℓ b') _ _ rfl).trans ?_
    exact congrArg (Ext.comp · _ _) (extMap_openLift @hj hZ @hi hY @hφ @hφ' h hYZ _)

end Square

end Classes

/-- Inverse images compose. -/
theorem ZeroClass.pull_pull {U : QuotientStack k} {φ : Map T U} (hφ : φ.IsSmooth)
    {X : Set (SemiInvariant U)} {Y : Set (SemiInvariant T)} (h : φ.IsPreimage X Y) {r : ℕ}
    (τ : ZeroClass F ℓ X r) {θ : Map S T} (hθ : θ.IsSmooth) {Z : Set (SemiInvariant S)}
    (h' : θ.IsPreimage Y Z) {ψ : Map S U} (hψ : ψ.IsSmooth) (hc : φ.comp θ = ψ)
    (h'' : ψ.IsPreimage X Z) : (τ.pull @hφ h).pull @hθ h' = τ.pull @hψ h'' :=
  funext fun _ ↦ funext fun _ ↦ funext fun hb ↦
    locusTwistMap_locusTwistMap @hθ @hφ h (.empty φ) h' (.empty θ) @hψ hc h'' (.empty ψ) (τ _ _ hb)

end WebsterWilliamson.QuotientStack
