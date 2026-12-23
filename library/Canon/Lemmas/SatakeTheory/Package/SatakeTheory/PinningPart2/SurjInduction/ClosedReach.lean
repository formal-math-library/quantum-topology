import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.NaturalDuality
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateShifted

/-!
# Classes of an object and of its image

Let `E` be an exact endofunctor of an abelian category which restricts to a closed piece, and `S`
the complexes supported there. Composites with the restriction of a class to the piece give every
class with supports exactly when composites with its map give every map into the part of the target
in `S`. So a functor between derived categories which carries parts to parts takes a class that
reaches every class with supports to one that does so.

## Main definitions

* `SatakeTheory.ClosedReach.IsPartIn`: the part of an object in a class of objects.
* `SatakeTheory.ClosedReach.IsClosedRestriction`: restriction to a closed piece.

## Main results

* `SatakeTheory.ClosedReach.IsPartIn.map`: the image of a part is a part.
* `SatakeTheory.ClosedReach.IsClosedRestriction.surjective_classEquiv_iff`: reaching read on the part.
* `SatakeTheory.ClosedReach.exists_class_image_of_parts`: the image of a class of least degree.
* `SatakeTheory.ClosedReach.subsingleton_ext_image_of_parts`: extensions by a dual object.
-/

noncomputable section

universe t w w' w₁ w₂ w₁' w₂' v v₁ v₂ u u₁ u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory LanglandsSatake

namespace SatakePackage.SatakeTheory.ClosedReach

open SatakePackage

section Parts

variable {T : Type u₁} [Category.{v₁} T] {T' : Type u₂} [Category.{v₂} T']

/-- `G` is the part of `N` in `S`: maps from objects of `S` to `N` factor uniquely through it. -/
structure IsPartIn (S : ObjectProperty T) {G N : T} (ε : G ⟶ N) : Prop where
  prop : S G
  bijective : ∀ K, S K → Function.Bijective fun a : K ⟶ G => a ≫ ε

/-- The image of a map into a shifted object. -/
theorem bijective_map_shift_comp [HasShift T ℤ] [HasShift T' ℤ] (L : T ⥤ T') [L.CommShift ℤ]
    {P : ObjectProperty T}
    (hP : ∀ K (n : ℤ), P K → P (K⟦n⟧)) {N : T} {N' : T'} {τ : L.obj N ⟶ N'}
    (hτ : ∀ K, P K → Function.Bijective fun y : K ⟶ N => L.map y ≫ τ) (e : ℤ) (K : T) (hK : P K) :
    Function.Bijective fun y : K ⟶ N⟦e⟧ =>
      L.map y ≫ (L.commShiftIso e).hom.app N ≫ (shiftFunctor T' e).map τ := by
  let e₀ : (K⟦-e⟧)⟦e⟧ ≅ K := (shiftFunctorCompIsoId _ (-e) e (neg_add_cancel _)).app K
  let E₁ : (K⟦-e⟧ ⟶ N) ≃ (K ⟶ N⟦e⟧) :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ e)).homEquiv).trans e₀.homFromEquiv
  let E₂ : (L.obj (K⟦-e⟧) ⟶ N') ≃ (L.obj K ⟶ N'⟦e⟧) :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ e)).homEquiv).trans
      (((L.commShiftIso e).app _).symm ≪≫ L.mapIso e₀).homFromEquiv
  refine (Function.Bijective.of_comp_iff _ E₁.bijective).1 ?_
  convert E₂.bijective.comp (hτ _ (hP _ _ hK)) using 1
  funext y
  have hc := L.commShiftIso_hom_naturality y e
  simp [E₁, E₂, Iso.homFromEquiv, reassoc_of% hc]

variable {S S₀ : ObjectProperty T} {G N : T} {ε : G ⟶ N}

/-- The part of an isomorphic object. -/
theorem IsPartIn.comp_iso (h : IsPartIn S ε) {N' : T} (i : N ≅ N') : IsPartIn S (ε ≫ i.hom) :=
  ⟨h.prop, fun K hK => by
    convert (i.homToEquiv (Z := K)).bijective.comp (h.bijective K hK) using 1
    funext a
    exact (Category.assoc _ _ _).symm⟩

/-- The part of a shifted object. -/
theorem IsPartIn.shift [HasShift T ℤ] (hS : ∀ K (n : ℤ), S K → S (K⟦n⟧)) (h : IsPartIn S ε)
    (n : ℤ) : IsPartIn S ((shiftFunctor T n).map ε) :=
  ⟨hS _ n h.prop, fun K hK => by
    simpa using bijective_map_shift_comp (𝟭 T) hS (τ := ε) (by simpa using h.bijective) n K hK⟩

/-- A part in a smaller class is the part in the larger one, when this lies in the smaller. -/
theorem IsPartIn.of_le (h : IsPartIn S₀ ε) (hle : S₀ ≤ S) {G₁ : T} {ε₁ : G₁ ⟶ N}
    (h₁ : IsPartIn S ε₁) (hG₁ : S₀ G₁) : IsPartIn S ε := by
  obtain ⟨a, ha⟩ := (h.bijective _ hG₁).2 ε₁
  obtain ⟨b, hb⟩ := (h₁.bijective _ (hle _ h.prop)).2 ε
  dsimp only at ha hb
  have hab : a ≫ b = 𝟙 _ := (h₁.bijective _ h₁.prop).1 (by simp [ha, hb])
  have hba : b ≫ a = 𝟙 _ := (h.bijective _ h.prop).1 (by simp [ha, hb])
  refine ⟨hle _ h.prop, fun K hK => ?_⟩
  refine (Function.Bijective.of_comp_iff (fun c : K ⟶ G => c ≫ ε)
    (Iso.homToEquiv (Z := K) ⟨a, b, hab, hba⟩).bijective).1 ?_
  convert h₁.bijective K hK using 1
  funext c
  simp [Iso.homToEquiv, ha]

/-- **The image of a part is the part of the image**, when the objects of `S'` are the images of
those of `S`. -/
theorem IsPartIn.map (h : IsPartIn S ε) (L : T ⥤ T') {S' : ObjectProperty T'} (hG : S' (L.obj G))
    (hL : ∀ K, S K → Function.Bijective fun a : K ⟶ G => L.map a)
    (hS' : ∀ K', S' K' → ∃ K, S K ∧ Nonempty (K' ≅ L.obj K)) {N' : T'} {τ : L.obj N ⟶ N'}
    (hτ : ∀ K, S K → Function.Bijective fun y : K ⟶ N => L.map y ≫ τ) :
    IsPartIn S' (L.map ε ≫ τ) := by
  refine ⟨hG, fun K' hK' => ?_⟩
  obtain ⟨K, hK, ⟨i⟩⟩ := hS' K' hK'
  have h₁ : Function.Bijective fun b : L.obj K ⟶ L.obj G => b ≫ L.map ε ≫ τ := by
    refine (Function.Bijective.of_comp_iff _ (hL K hK)).1 ?_
    convert (hτ K hK).comp (h.bijective K hK) using 1
    funext a
    simp
  convert i.symm.homFromEquiv.bijective.comp (h₁.comp i.homFromEquiv.bijective) using 1
  funext b
  simp [Iso.homFromEquiv]

end Parts

section Reading

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w'} C] [HasDerivedCategory.{w} C]

/-- `E` with `τ` restricts to a closed piece: the restrictions lie in `S`, and maps from them to
objects of `S` are the maps from the object itself. -/
structure IsClosedRestriction {E : C ⥤ C} (τ : 𝟭 C ⟶ E) (S : ObjectProperty (DerivedCategory C)) :
    Prop where
  prop : ∀ A, S ((singleFunctor C 0).obj (E.obj A))
  bijective : ∀ A K, S K → Function.Bijective
    fun a : (singleFunctor C 0).obj (E.obj A) ⟶ K => (singleFunctor C 0).map (τ.app A) ≫ a

variable {E : C ⥤ C} {τ : 𝟭 C ⟶ E} {S : ObjectProperty (DerivedCategory C)}
  (hE : IsClosedRestriction τ S) {A M B : C}

omit [HasExt.{w'} C] in
include hE in
/-- Maps from the restriction of `A` are the maps from `A` to the part. -/
theorem IsClosedRestriction.exists_equiv {G N : DerivedCategory C} {ε : G ⟶ N} (hε : IsPartIn S ε)
    (A : C) : ∃ Φ : ((singleFunctor C 0).obj A ⟶ G) ≃ ((singleFunctor C 0).obj (E.obj A) ⟶ N),
      ∀ a : (singleFunctor C 0).obj (E.obj A) ⟶ G,
        Φ ((singleFunctor C 0).map (τ.app A) ≫ a) = a ≫ ε :=
  ⟨(Equiv.ofBijective _ (hE.bijective A G hε.prop)).symm.trans
    (Equiv.ofBijective _ (hε.bijective _ (hE.prop A))), fun a => congrArg (fun b => b ≫ ε)
      ((Equiv.ofBijective _ (hE.bijective A G hε.prop)).symm_apply_apply a)⟩

variable [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] [EnoughInjectives C]

include hE in
/-- **Composites with the restriction of a class** give every class exactly when composites with
its map give every map into the part. -/
theorem IsClosedRestriction.surjective_comp_iff [IsIso (τ.app M)] {p q r : ℕ} (h : p + q = r)
    (v : Ext A M p) {T G : DerivedCategory C} (e : T ≅ ((singleFunctor C 0).obj M)⟦(p : ℤ)⟧)
    {x : (singleFunctor C 0).obj A ⟶ T} (hx : x ≫ e.hom = v.hom) (hT : S T)
    {ε : G ⟶ ((singleFunctor C 0).obj B)⟦(r : ℤ)⟧} (hε : IsPartIn S ε) :
    (Function.Surjective fun b : Ext (E.obj M) B q => (v.mapExactFunctor E).comp b h) ↔
      Function.Surjective fun b : T ⟶ G => x ≫ b := by
  have hnat : v.comp (Ext.mk₀ (τ.app M)) (add_zero p) =
      (Ext.mk₀ (τ.app A)).comp (v.mapExactFunctor E) (zero_add p) := by
    have h := ExtExternal.mapExactFunctor_naturality τ v
    rwa [mapExactFunctor_id_of_enoughInjectives] at h
  obtain ⟨Φ, hΦ⟩ := hE.exists_equiv hε A
  obtain ⟨xZ, hxZ⟩ := (hE.bijective A T hT).2 x
  dsimp only at hxZ
  have key : ∀ b : T ⟶ G, Φ (x ≫ b) = xZ ≫ b ≫ ε := fun b => by
    rw [← hxZ, Category.assoc, hΦ, Category.assoc]
  let v' : Ext (E.obj A) M p := (v.mapExactFunctor E).comp (Ext.mk₀ (inv (τ.app M))) (add_zero p)
  have hv : (Ext.mk₀ (τ.app A)).comp v' (zero_add p) = v := by
    rw [← Ext.comp_assoc_of_third_deg_zero, ← hnat, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]
  have hv' : xZ ≫ e.hom = v'.hom := by
    rw [← Iso.eq_comp_inv]
    refine (hE.bijective A T hT).1 ?_
    have h := congrArg Ext.hom hv
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ← hx] at h
    dsimp only
    rw [hxZ, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₁ : (Function.Surjective fun b : Ext (E.obj M) B q => (v.mapExactFunctor E).comp b h) ↔
      Function.Surjective fun b : Ext M B q => v'.comp b h := by
    have hb : Function.Bijective fun b : Ext M B q =>
        (Ext.mk₀ (inv (τ.app M))).comp b (zero_add q) :=
      Function.bijective_iff_has_inverse.2
        ⟨fun b => (Ext.mk₀ (τ.app M)).comp b (zero_add q), fun b => by simp, fun b => by simp⟩
    rw [← Function.Surjective.of_comp_iff _ hb.2]
    exact iff_of_eq (congrArg _ (funext fun b =>
      (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm))
  rw [h₁, ← surjective_comp_iff_surjective_ext_comp h e xZ v' hv']
  refine ⟨fun hs d => ?_, fun hs d => ?_⟩
  · obtain ⟨b, hb⟩ := hs (Φ d)
    obtain ⟨b', rfl⟩ := (hε.bijective T hT).2 b
    exact ⟨b', Φ.injective ((key b').trans hb)⟩
  · obtain ⟨b, hb⟩ := hs (Φ.symm d)
    exact ⟨b ≫ ε, (key b).symm.trans ((congrArg Φ hb).trans (Φ.apply_symm_apply d))⟩

end Reading

section Shifted

/-- Composition with a map into the image of a fully faithful functor. -/
theorem surjective_comp_map_iff {C : Type*} [Category C] {D : Type*} [Category D] (F : C ⥤ D)
    [F.Full] [F.Faithful] {A M G : C} {A' : D} (i : F.obj A ≅ A') (f : A ⟶ M) :
    (Function.Surjective fun b : F.obj M ⟶ F.obj G => (i.inv ≫ F.map f) ≫ b) ↔
      Function.Surjective fun b : M ⟶ G => f ≫ b := by
  refine ⟨fun h d => ?_, fun h d => ?_⟩
  · obtain ⟨b, hb⟩ := h (i.inv ≫ F.map d)
    obtain ⟨b, rfl⟩ := F.map_surjective b
    exact ⟨b, F.map_injective ((cancel_epi i.inv).1 (by simpa using hb))⟩
  · obtain ⟨d, rfl⟩ : ∃ d₀ : A ⟶ G, i.inv ≫ F.map d₀ = d := ⟨F.preimage (i.hom ≫ d), by simp⟩
    obtain ⟨b, rfl⟩ := h d
    exact ⟨F.map b, by simp⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The shift of `A[-n]` back to `A`. -/
abbrev unshiftIso (A : DerivedCategory C) (n : ℤ) : (A⟦-n⟧)⟦n⟧ ≅ A :=
  (shiftFunctorCompIsoId _ (-n) n (neg_add_cancel n)).app A

/-- Two shifts are one. -/
abbrev degreeIso (M : DerivedCategory C) {a n l : ℤ} (h : a + n = l) : (M⟦a⟧)⟦n⟧ ≅ M⟦l⟧ :=
  ((shiftFunctorAdd' _ a n l h).app M).symm

/-- The shifts of a dualising object in the degree of the classes with supports. -/
abbrev targetIso (B : DerivedCategory C) {n e r : ℤ} (h : e + 2 * n = r) :
    ((B⟦n⟧)⟦e⟧)⟦n⟧ ≅ B⟦r⟧ :=
  (shiftFunctor _ n).mapIso (degreeIso B (rfl : n + e = _)) ≪≫ degreeIso B (by omega)

variable [HasExt.{w'} C]

/-- Maps from `A[-n]` to a shifted object are classes. -/
def classEquiv (A M : C) {a : ℤ} {n l : ℕ} (h : a + (n : ℤ) = l) :
    (((singleFunctor C 0).obj A)⟦(-(n : ℤ))⟧ ⟶ ((singleFunctor C 0).obj M)⟦a⟧) ≃ Ext A M l :=
  ((((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (n : ℤ))).homEquiv).trans
    (unshiftIso _ _).homFromEquiv).trans (degreeIso _ h).homToEquiv).trans Ext.homEquiv.symm

/-- The class of a map. -/
theorem classEquiv_hom (A M : C) {a : ℤ} {n l : ℕ} (h : a + (n : ℤ) = l)
    (f : ((singleFunctor C 0).obj A)⟦(-(n : ℤ))⟧ ⟶ ((singleFunctor C 0).obj M)⟦a⟧) :
    (classEquiv A M h f).hom =
      ((unshiftIso _ (n : ℤ)).inv ≫ (shiftFunctor _ (n : ℤ)).map f) ≫ (degreeIso _ h).hom :=
  Ext.homEquiv.apply_symm_apply _

/-- The class of a multiple. -/
theorem classEquiv_smul {k : Type*} [Field k] [Linear k C] (A M : C) {a : ℤ} {n l : ℕ}
    (h : a + (n : ℤ) = l) (c : k)
    (f : ((singleFunctor C 0).obj A)⟦(-(n : ℤ))⟧ ⟶ ((singleFunctor C 0).obj M)⟦a⟧) :
    classEquiv A M h (c • f) = c • classEquiv A M h f :=
  Ext.ext <| by simp [classEquiv_hom, Ext.smul_hom]

/-- There are no maps from `A[-n]` to a shifted object when there are no classes. -/
theorem subsingleton_hom_shift (A M : C) (a : ℤ) (n : ℕ)
    (h : ∀ l : ℕ, (l : ℤ) = a + n → Subsingleton (Ext A M l)) :
    Subsingleton (((singleFunctor C 0).obj A)⟦(-(n : ℤ))⟧ ⟶ ((singleFunctor C 0).obj M)⟦a⟧) := by
  have : Subsingleton ((singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj M)⟦a + (n : ℤ)⟧) := by
    rcases lt_or_ge (a + (n : ℤ)) 0 with hl | hl
    · exact LanglandsStatement.subsingleton_hom_shift_of_neg A M hl
    · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hl
      have := h l hl.symm
      rw [hl]
      exact Ext.homEquiv.symm.subsingleton
  exact (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (n : ℤ))).homEquiv).trans
    ((unshiftIso _ _).homFromEquiv.trans (degreeIso _ rfl).homToEquiv)).subsingleton

variable {E : C ⥤ C} {τ : 𝟭 C ⟶ E} {S : ObjectProperty (DerivedCategory C)}
  (hE : IsClosedRestriction τ S) (hS : ∀ K (n : ℤ), S K → S (K⟦n⟧)) {A M B : C} {a e : ℤ} {n : ℕ}
  {G : DerivedCategory C} {ε : G ⟶ (((singleFunctor C 0).obj B)⟦(n : ℤ)⟧)⟦e⟧} (hε : IsPartIn S ε)

include hE hS hε in
/-- There are no maps to the part when there are no classes with supports in its degree. -/
theorem IsClosedRestriction.subsingleton_hom_part
    (h : ∀ r : ℕ, (r : ℤ) = e + 2 * (n : ℤ) → Subsingleton (Ext (E.obj A) B r)) :
    Subsingleton (((singleFunctor C 0).obj A)⟦(-(n : ℤ))⟧ ⟶ G) := by
  obtain ⟨Φ, -⟩ := hE.exists_equiv ((hε.shift hS (n : ℤ)).comp_iso (targetIso _ rfl)) A
  have : Subsingleton ((singleFunctor C 0).obj (E.obj A) ⟶
      ((singleFunctor C 0).obj B)⟦e + 2 * (n : ℤ)⟧) := by
    rcases lt_or_ge (e + 2 * (n : ℤ)) 0 with hl | hl
    · exact LanglandsStatement.subsingleton_hom_shift_of_neg _ _ hl
    · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hl
      have := h r hr.symm
      rw [hr]
      exact Ext.homEquiv.symm.subsingleton
  exact (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (n : ℤ))).homEquiv).trans
    ((unshiftIso _ _).homFromEquiv.trans Φ)).subsingleton

variable [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] [EnoughInjectives C]
  [IsIso (τ.app M)] (hM : S ((singleFunctor C 0).obj M))

include hE hS hε hM in
/-- **Reaching in one degree, read on the part.** -/
theorem IsClosedRestriction.surjective_classEquiv_iff {p q r : ℕ} (hp : a + (n : ℤ) = p)
    (hqr : p + q = r) (hr : e + 2 * (n : ℤ) = r)
    (f : ((singleFunctor C 0).obj A)⟦(-(n : ℤ))⟧ ⟶ ((singleFunctor C 0).obj M)⟦a⟧) :
    (Function.Surjective fun b : Ext (E.obj M) B q =>
        ((classEquiv A M hp f).mapExactFunctor E).comp b hqr) ↔
      Function.Surjective fun b : ((singleFunctor C 0).obj M)⟦a⟧ ⟶ G => f ≫ b :=
  (hE.surjective_comp_iff hqr (classEquiv A M hp f) (degreeIso _ hp) (classEquiv_hom A M hp f).symm
    (hS _ _ (hS _ _ hM)) ((hε.shift hS (n : ℤ)).comp_iso (targetIso _ hr))).trans
      (surjective_comp_map_iff (shiftFunctor _ (n : ℤ)) (unshiftIso _ (n : ℤ)) f)

end Shifted

section Image

variable {k : Type t} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C]
  [HasDerivedCategory.{w₁} C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₂} D] {L : DerivedCategory C ⥤ DerivedCategory D} [L.CommShift ℤ]
  {A M : C} {A' M' : D} (i : L.obj ((singleFunctor C 0).obj M) ≅ (singleFunctor D 0).obj M')
  {m n : ℕ} {P : ObjectProperty (DerivedCategory C)}
  {σ : ((singleFunctor D 0).obj A')⟦(-(n : ℤ))⟧ ⟶ L.obj (((singleFunctor C 0).obj A)⟦(-(m : ℤ))⟧)}
  (hσ : ∀ K, P K → Function.Bijective
    fun f : ((singleFunctor C 0).obj A)⟦(-(m : ℤ))⟧ ⟶ K => σ ≫ L.map f)
  (hM : ∀ a : ℤ, P (((singleFunctor C 0).obj M)⟦a⟧))

/-- The image of a shifted object. -/
abbrev imageShiftIso (a : ℤ) :
    L.obj (((singleFunctor C 0).obj M)⟦a⟧) ≅ ((singleFunctor D 0).obj M')⟦a⟧ :=
  (L.commShiftIso a).app _ ≪≫ (shiftFunctor _ a).mapIso i

include hσ hM in
/-- Classes of the image are those of the object. -/
theorem bijective_imageShift (a : ℤ) :
    Function.Bijective fun f : ((singleFunctor C 0).obj A)⟦(-(m : ℤ))⟧ ⟶
      ((singleFunctor C 0).obj M)⟦a⟧ => σ ≫ L.map f ≫ (imageShiftIso i a).hom := by
  convert (imageShiftIso i a).homToEquiv.bijective.comp (hσ _ (hM a)) using 1
  funext f
  exact (Category.assoc _ _ _).symm

/-- Maps between shifted objects are shifted maps. -/
def homShiftEquiv (A M : C) {a b l : ℤ} (h : a + l = b) :
    (((singleFunctor C 0).obj A)⟦a⟧ ⟶ ((singleFunctor C 0).obj M)⟦b⟧) ≃
      ((singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj M)⟦l⟧) :=
  (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ a)).homEquiv).trans
    (degreeIso _ (by omega : l + a = b)).homToEquiv).symm

include i hM in
/-- **Maps to a dual object vanish on the image where they do on the object.** -/
theorem subsingleton_ext_image_of_parts [HasExt.{w₁'} C] [HasExt.{w₂'} D]
    {τ : L.obj (((singleFunctor C 0).obj A)⟦(m : ℤ)⟧) ⟶ ((singleFunctor D 0).obj A')⟦(n : ℤ)⟧}
    (hτ : ∀ K, P K → Function.Bijective
      fun y : K ⟶ ((singleFunctor C 0).obj A)⟦(m : ℤ)⟧ => L.map y ≫ τ) {q : ℕ}
    (h : ∀ l : ℕ, l + n = q + m → Subsingleton (Ext M A l)) : Subsingleton (Ext M' A' q) := by
  have h₀ : Subsingleton ((singleFunctor C 0).obj M ⟶
      ((singleFunctor C 0).obj A)⟦(q : ℤ) + m - n⟧) := by
    rcases lt_or_ge ((q : ℤ) + m - n) 0 with hl | hl
    · exact LanglandsStatement.subsingleton_hom_shift_of_neg M A hl
    · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hl
      have := h l (by omega)
      rw [hl]
      exact Ext.homEquiv.symm.subsingleton
  have h₁ := (homShiftEquiv M A (a := (n : ℤ) - q) (b := m) (l := (q : ℤ) + m - n)
    (by omega)).subsingleton
  have h₂ := (Equiv.ofBijective _ (hτ _ (hM ((n : ℤ) - q)))).symm.subsingleton
  exact (Ext.homEquiv.trans ((homShiftEquiv M' A' (a := (n : ℤ) - q) (b := n) (l := q)
    (by omega)).symm.trans
    (imageShiftIso i _).symm.homFromEquiv)).subsingleton

variable [HasExt.{w₁'} C] [HasExt.{w₂'} D] [Linear k C] [Linear k D] [L.Linear k]
  {E : C ⥤ C} {τ : 𝟭 C ⟶ E} {S : ObjectProperty (DerivedCategory C)} (hE : IsClosedRestriction τ S)
  (hS : ∀ K (n : ℤ), S K → S (K⟦n⟧)) [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E] [EnoughInjectives C] [IsIso (τ.app M)]
  {E' : D ⥤ D} {τ' : 𝟭 D ⟶ E'} {S' : ObjectProperty (DerivedCategory D)}
  (hE' : IsClosedRestriction τ' S') (hS' : ∀ K (n : ℤ), S' K → S' (K⟦n⟧)) [E'.Additive]
  [PreservesFiniteLimits E'] [PreservesFiniteColimits E'] [EnoughInjectives D] [IsIso (τ'.app M')]
  (hSM : S ((singleFunctor C 0).obj M)) (hSM' : S' ((singleFunctor D 0).obj M'))
  (hpart : ∀ e : ℤ, ∃ (G : DerivedCategory C)
    (ε : G ⟶ (((singleFunctor C 0).obj A)⟦(m : ℤ)⟧)⟦e⟧)
    (ε' : L.obj G ⟶ (((singleFunctor D 0).obj A')⟦(n : ℤ)⟧)⟦e⟧),
    P G ∧ IsPartIn S ε ∧ IsPartIn S' ε')

include i hσ hM hE hS hE' hS' hSM hSM' hpart in
/-- **A spanning class of least degree of `M` gives one of its image, which reaches as it does.** -/
theorem exists_class_image_of_parts {s j : ℕ} (hsj : j + m = s + n) {v : Ext A M s}
    (hv : ∀ a, ∃ c : k, c • v = a) (hbelow : ∀ q < s, Subsingleton (Ext A M q))
    (hreach : ∀ q r (h : s + q = r), Function.Surjective
      fun b : Ext (E.obj M) A q => (v.mapExactFunctor E).comp b h)
    (hlow : ∀ r < s, Subsingleton (Ext (E.obj A) A r)) :
    ∃ v' : Ext A' M' j, (∀ a, ∃ c : k, c • v' = a) ∧ (∀ q < j, Subsingleton (Ext A' M' q)) ∧
      ∀ q r (h : j + q = r), Function.Surjective
        fun b : Ext (E'.obj M') A' q => (v'.mapExactFunctor E').comp b h := by
  let a : ℤ := (s : ℤ) - m
  have ha : a + (m : ℤ) = s := by simp [a]
  have ha' : a + (n : ℤ) = j := by simp only [a]; omega
  obtain ⟨f, rfl⟩ := (classEquiv A M ha).surjective v
  refine ⟨classEquiv A' M' ha' (σ ≫ L.map f ≫ (imageShiftIso i a).hom), fun z => ?_, fun q hq => ?_,
    fun q r hqr => ?_⟩
  · obtain ⟨z, rfl⟩ := (classEquiv A' M' ha').surjective z
    obtain ⟨f₀, rfl⟩ := (bijective_imageShift i hσ hM a).2 z
    obtain ⟨c, hc⟩ := hv (classEquiv A M ha f₀)
    rw [← classEquiv_smul] at hc
    obtain rfl := (classEquiv A M ha).injective hc
    exact ⟨c, by rw [← classEquiv_smul]; simp⟩
  · have := subsingleton_hom_shift A M ((q : ℤ) - n) m fun l hl => hbelow l (by omega)
    exact ((Equiv.ofBijective _ (bijective_imageShift i hσ hM ((q : ℤ) - n))).trans
      (classEquiv A' M' (by omega))).symm.subsingleton
  · obtain ⟨G, ε, ε', hG, hε, hε'⟩ := hpart ((r : ℤ) - 2 * n)
    refine (hE'.surjective_classEquiv_iff hS' hε' hSM' ha' hqr (by omega) _).2 ?_
    have hx : Function.Surjective fun b : ((singleFunctor C 0).obj M)⟦a⟧ ⟶ G => f ≫ b := by
      by_cases hr : (s : ℤ) ≤ (r : ℤ) - 2 * n + 2 * m
      · obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℕ, ((s + q₀ : ℕ) : ℤ) = (r : ℤ) - 2 * n + 2 * m :=
          ⟨((r : ℤ) - 2 * n + 2 * m - s).toNat, by omega⟩
        exact (hE.surjective_classEquiv_iff hS hε hSM ha rfl hq₀.symm f).1 (hreach q₀ _ rfl)
      · have := hE.subsingleton_hom_part hS hε fun r' hr' => hlow r' (by omega)
        exact fun d => ⟨0, Subsingleton.elim _ _⟩
    intro d
    obtain ⟨d, rfl⟩ := (hσ G hG).2 d
    obtain ⟨b, rfl⟩ := hx d
    exact ⟨(imageShiftIso i a).inv ≫ L.map b, by simp⟩

end Image

end SatakePackage.SatakeTheory.ClosedReach

end
