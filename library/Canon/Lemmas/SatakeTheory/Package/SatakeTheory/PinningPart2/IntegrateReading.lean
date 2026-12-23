import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateExtension
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateShifted

/-!
# Classes with supports read in a full subcategory

Let `D` be a full subcategory of the derived category of modules on a space in which every object
has a part supported away from `U`, universal among all complexes. Then classes with supports in
the complement `Z` of `U` are maps in `D`: composites with a class give every class with supports
in `Z` exactly when composites with its map give every map into the supported part.

## Main definitions

* `SatakeTheory.HasPartsOutside`, `SatakeTheory.HasSupportedParts`: the supported parts of the objects
  of `D`.
* `SatakeTheory.ReadsClasses`: classes are maps in `D`, and reaching is read on supported parts.

## Main results

* `SatakeTheory.HasPartsOutside.universal`: all supported parts are universal among complexes.
* `SatakeTheory.HasSupportedParts.receivesNothing`: no classes, no maps into the part.
* `SatakeTheory.HasSupportedParts.factorsInto`: a piece without classes.
* `SatakeTheory.HasSupportedParts.readsClasses`: classes with supports are maps in `D`.
-/

noncomputable section

universe w u v v₁

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace DerivedCategory
  ClassicalLanglands LanglandsStatement LanglandsStatement.Strata
  SatakePackage.LanglandsStatement.Strata LanglandsSatake SatakePackage.LanglandsSatake
  Pretriangulated

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

variable {D : Type v} [Category.{v₁} D]

section Parts

variable (S S' : ObjectProperty D) (Q N : D)

/-- The part of `N` in `S` receives no map from `Q`. -/
def ReceivesNothing : Prop :=
  ∀ (G : D) (ε : G ⟶ N), S G → (∀ K, S K → Function.Bijective fun a : K ⟶ G => a ≫ ε) →
    Subsingleton (Q ⟶ G)

/-- Every map from `Q` to the part of `N` in `S` factors through an object of `S'`. -/
def FactorsInto : Prop :=
  ∀ (G : D) (ε : G ⟶ N), S G → (∀ K, S K → Function.Bijective fun a : K ⟶ G => a ≫ ε) →
    ∀ d : Q ⟶ G, ∃ (K : D) (d₁ : Q ⟶ K) (d₂ : K ⟶ G), S' K ∧ d₁ ≫ d₂ = d

/-- The elements of `E`, of degree `p`, are maps from `Q` to `T`, and one reaches everything in the
degree `r` exactly when composites with its map give every map to the part of `Q[r]` in `S`. -/
def ReadsClasses {E : Type*} [Add E] (p : ℕ) (reaches : E → ∀ q r, p + q = r → Prop)
    [Preadditive D] [HasShift D ℤ] (T : D) : Prop :=
  ∃ θ : E ≃+ (Q ⟶ T), ∀ (v : E) (q r : ℕ) (h : p + q = r) (G : D) (ε : G ⟶ Q⟦(r : ℤ)⟧), S G →
    (∀ K, S K → Function.Bijective fun a : K ⟶ G => a ≫ ε) →
      (reaches v q r h ↔ Function.Surjective fun b : T ⟶ G => θ v ≫ b)

end Parts

section ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A map killed on the subobject comes from the quotient. -/
theorem exists_comp_of_shortExact {E : ShortComplex C} (hE : E.ShortExact) {T : DerivedCategory C}
    (x : (singleFunctor C 0).obj E.X₂ ⟶ T) (h : (singleFunctor C 0).map E.f ≫ x = 0) :
    ∃ c : (singleFunctor C 0).obj E.X₃ ⟶ T, (singleFunctor C 0).map E.g ≫ c = x := by
  obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ hE.singleTriangle_distinguished x h
  exact ⟨c, hc.symm⟩

end ShortExact

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- Every object of `D` has a part in `S`, universal also among all complexes supported away from
`U`. -/
def HasPartsOutside (U : Opens X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing U R))]
    (ι : D ⥤ DerivedCategory (SheafOfModules.{u} R)) (S : ObjectProperty D) : Prop :=
  ∀ M : D, ∃ (G : D) (ε : G ⟶ M), S G ∧ supportOutside U R (ι.obj G) ∧
    (∀ K, supportOutside U R K → Function.Bijective fun a : K ⟶ ι.obj G => a ≫ ι.map ε) ∧
    ∀ K, S K → Function.Bijective fun a : K ⟶ G => a ≫ ε

/-- Objects of `D` have parts outside `U`, for some localisation on `U`. -/
def HasSupportedParts (U : Opens X) (ι : D ⥤ DerivedCategory (SheafOfModules.{u} R))
    (S : ObjectProperty D) : Prop :=
  ∃ _ : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing U R)),
    HasPartsOutside U ι S

/-- **A part universal in `S` is universal among all complexes.** -/
theorem HasPartsOutside.universal {U : Opens X}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing U R))]
    {ι : D ⥤ DerivedCategory (SheafOfModules.{u} R)} {S : ObjectProperty D}
    (h : HasPartsOutside U ι S) {N G : D} {ε : G ⟶ N} (hG : S G)
    (hε : ∀ K, S K → Function.Bijective fun a : K ⟶ G => a ≫ ε) :
    supportOutside U R (ι.obj G) ∧ ∀ K, supportOutside U R K →
      Function.Bijective fun a : K ⟶ ι.obj G => a ≫ ι.map ε := by
  obtain ⟨G₀, ε₀, h₀, hs₀, hu₀, hb₀⟩ := h N
  obtain ⟨a, ha⟩ := (hb₀ G hG).2 ε
  obtain ⟨b, hb⟩ := (hε G₀ h₀).2 ε₀
  dsimp only at ha hb
  let e : G ≅ G₀ := ⟨a, b, (hε G hG).1 (by simp [hb, ha]), (hb₀ G₀ h₀).1 (by simp [hb, ha])⟩
  have := isTriangulated_supportOutside U R
  refine ⟨(supportOutside U R).prop_of_iso (ι.mapIso e).symm hs₀, fun K hK => ?_⟩
  convert (hu₀ K hK).comp ((ι.mapIso e).homToEquiv (Z := K)).bijective using 1
  funext c
  simp [e, Iso.homToEquiv, ← ha]

/-- Composites with the restriction of `v` to `Z` give every class of degree `r`. -/
def ReachesIn {Z : Set X} (hZ : IsClosed Z) {A M : SheafOfModules.{u} R} {p : ℕ}
    (B : SheafOfModules.{u} R) (v : Ext A M p) (q r : ℕ) (h : p + q = r) : Prop :=
  Function.Surjective fun b : Ext ((extendByZero hZ.isLocallyClosed).obj M) B q =>
    (restrictedClass hZ.isLocallyClosed v).comp b h

variable {ι : D ⥤ DerivedCategory (SheafOfModules.{u} R)} {U U' : Opens X} {S S' : ObjectProperty D}
  (hS : HasSupportedParts U ι S)

variable (hS' : HasSupportedParts U' ι S') {Z Z' : Set X} (hZ : IsClosed Z)
  (hU : (U : Set X) = Zᶜ) (hZ' : IsClosed Z') (hU' : (U' : Set X) = Z'ᶜ)
  {A M B : SheafOfModules.{u} R} [ι.Full] [ι.Faithful] {Q N : D}
  (eQ : ι.obj Q ≅ (singleFunctor _ 0).obj A) {m : ℕ}
  (eN : ι.obj N ≅ ((singleFunctor _ 0).obj B)⟦(m : ℤ)⟧)

include hS hU eQ eN in
/-- A part receives nothing when there are no classes with supports of its degree. -/
theorem HasSupportedParts.receivesNothing
    (h : Subsingleton (Ext.{u} ((extendByZero hZ.isLocallyClosed).obj A) B m)) :
    ReceivesNothing S Q N := fun G ε hG hε => by
  obtain ⟨_, hS⟩ := hS
  obtain ⟨hs, hb⟩ := hS.universal hG hε
  obtain ⟨Φ, -⟩ := bijective_restrictToClosed_lift hZ hU hs hb (M := A)
  exact ((Functor.FullyFaithful.ofFullyFaithful ι).homEquiv.trans
    ((eQ.homFromEquiv.trans Φ).trans (eN.homToEquiv.trans Ext.homEquiv.symm))).subsingleton

include hS hS' hZ hU hZ' hU' eQ eN in
/-- **A piece without classes**: every map to the part on `Z` comes from the part on `Z'`. -/
theorem HasSupportedParts.factorsInto (hsub : Z' ⊆ Z) (hC : IsLocallyClosed (Z \ Z'))
    (h : Subsingleton (Ext.{u} ((extendByZero hC).obj A) B m)) : FactorsInto S S' Q N :=
  fun G ε hG hε d => by
  obtain ⟨_, hS⟩ := hS
  obtain ⟨hs, hb⟩ := hS.universal hG hε
  obtain ⟨_, hS'⟩ := hS'
  obtain ⟨G', ε', hk', hs', hb', -⟩ := hS' N
  obtain ⟨g, hg⟩ := exists_isCanonical_of_closed (R := R) hZ.isLocallyClosed hZ'.isLocallyClosed
    hsub hZ' (Set.inter_eq_left.2 hsub) A
  obtain ⟨i, hi⟩ := exists_isCanonical_of_open (R := R) hC hZ.isLocallyClosed Set.sdiff_subset
    hZ'.isOpen_compl (Set.inter_comm _ _) A
  obtain ⟨xZ, hxZ⟩ := (bijective_map_restrictToClosed_comp hZ hU A hs).2 (eQ.inv ≫ ι.map d)
  obtain ⟨c, hc⟩ := exists_comp_of_shortExact (shortExact_of_isCanonical hi hg
    disjoint_sdiff_self_left (Set.sdiff_union_of_subset hsub)) (xZ ≫ ι.map ε ≫ eN.hom)
      ((Ext.homEquiv (X := (extendByZero hC).obj A)).symm.injective (Subsingleton.elim _ _))
  obtain ⟨z, hz⟩ := (hb' _ (supportOutside_single_of_isZero_stalkAb fun x hx =>
    isZero_stalkAb_extendByZero hZ'.isLocallyClosed A fun h => hU'.le hx h)).2 (c ≫ eN.inv)
  obtain ⟨κ, hκ⟩ := (hb _ (supportOutside_mono (R := R)
    (fun x hx => hU'.ge fun h => hU.le hx (hsub h)) hs')).2 (ι.map ε')
  have hx : (singleFunctor _ 0).map g ≫ z ≫ κ = xZ := by
    refine (hb _ (supportOutside_single_of_isZero_stalkAb fun x hx =>
      isZero_stalkAb_extendByZero hZ.isLocallyClosed A fun h => hU.le hx h)).1 ?_
    dsimp only at hκ hz hc ⊢
    rw [Category.assoc, Category.assoc, hκ, hz, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
    exact hc
  obtain ⟨d₁, hd₁⟩ := ι.map_surjective
    (eQ.hom ≫ (singleFunctor _ 0).map (restrictToClosed A hZ') ≫ z)
  obtain ⟨d₂, rfl⟩ := ι.map_surjective κ
  refine ⟨G', d₁, d₂, hk', ι.map_injective ?_⟩
  dsimp only at hxZ
  rw [ι.map_comp, hd₁, Category.assoc, Category.assoc, ← Iso.eq_inv_comp, ← hxZ, ← hx,
    ← IsCanonical.restrictToClosed_comp hZ hZ' hsub hg, Functor.map_comp, Category.assoc]

variable (hM : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb R x).obj M)) {p : ℕ}

include hU hM in
omit [ι.Full] [ι.Faithful] in
/-- **Composites with the restriction of a class to `Z` give every class with supports in `Z`**
exactly when composites with its map give every map into the supported part. -/
theorem surjective_restrictedClass_comp_iff
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing U R))] {q r : ℕ}
    (h : p + q = r) (v : Ext A M p) {T G : DerivedCategory (SheafOfModules.{u} R)}
    (e : T ≅ ((singleFunctor _ 0).obj M)⟦(p : ℤ)⟧) {x : (singleFunctor _ 0).obj A ⟶ T}
    (hx : x ≫ e.hom = v.hom) {ε : G ⟶ ((singleFunctor _ 0).obj B)⟦(r : ℤ)⟧}
    (hG : supportOutside U R G)
    (hε : ∀ K, supportOutside U R K → Function.Bijective fun a : K ⟶ G => a ≫ ε) :
    (Function.Surjective fun b : Ext ((extendByZero hZ.isLocallyClosed).obj M) B q =>
        (restrictedClass hZ.isLocallyClosed v).comp b h) ↔
      Function.Surjective fun b : T ⟶ G => x ≫ b := by
  have := isTriangulated_supportOutside U R
  have hT : supportOutside U R T := (supportOutside U R).prop_of_iso e.symm
    ((supportOutside U R).le_shift (p : ℤ) _
      (supportOutside_single_of_isZero_stalkAb fun x hx => hM x fun h => hU.le hx h))
  obtain ⟨v', hv', hiff⟩ := exists_extension_surjective_comp_iff hZ hM v
  have hxZ : (singleFunctor _ 0).map (restrictToClosed A hZ) ≫ v'.hom ≫ e.inv = x := by
    have h := congrArg Ext.hom hv'
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ← hx] at h
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hiff, ← surjective_comp_iff_surjective_ext_comp h e (v'.hom ≫ e.inv) v' (by simp),
    surjective_comp_iff_of_supportedPart hZ hU hG hε hT x (v'.hom ≫ e.inv) hxZ]

include hS hU hM eQ in
/-- **Classes with supports are maps in `D`.** -/
theorem HasSupportedParts.readsClasses [Preadditive D] [ι.Additive] [HasShift D ℤ] {T : D}
    (e : ι.obj T ≅ ((singleFunctor _ 0).obj M)⟦(p : ℤ)⟧)
    (er : ∀ r : ℕ, ι.obj (Q⟦(r : ℤ)⟧) ≅ ((singleFunctor _ 0).obj B)⟦(r : ℤ)⟧) :
    ReadsClasses S Q p (ReachesIn hZ (A := A) (M := M) B) T := by
  have key : ∀ x : ι.obj Q ⟶ ι.obj T,
      (Ext.homEquiv.symm (eQ.inv ≫ x ≫ e.hom)).hom = eQ.inv ≫ x ≫ e.hom :=
    fun x => Ext.homEquiv.apply_symm_apply _
  let θ : Ext A M p ≃+ (Q ⟶ T) :=
    { toFun := fun v => ι.preimage (eQ.hom ≫ v.hom ≫ e.inv)
      invFun := fun x => Ext.homEquiv.symm (eQ.inv ≫ ι.map x ≫ e.hom)
      left_inv := fun v => Ext.ext <| (key _).trans (by simp)
      right_inv := fun x => ι.map_injective <| (ι.map_preimage _).trans (by simp [key])
      map_add' := fun a b => ι.map_injective (by simp) }
  refine ⟨θ, fun v q r h G ε hG hε => ?_⟩
  obtain ⟨_, hS⟩ := hS
  obtain ⟨hs, hb⟩ := hS.universal hG hε
  rw [ReachesIn, surjective_restrictedClass_comp_iff hZ hU hM h v e (x := eQ.inv ≫ ι.map (θ v))
    (by simp [θ]) hs (ε := ι.map ε ≫ (er r).hom) fun K hK => by
      convert ((er r).homToEquiv (Z := K)).bijective.comp (hb K hK) using 1
      funext a
      exact (Category.assoc _ _ _).symm]
  constructor
  · intro hs c
    obtain ⟨z, hz⟩ := hs (eQ.inv ≫ ι.map c)
    obtain ⟨z, rfl⟩ := ι.map_surjective z
    refine ⟨z, ι.map_injective ((cancel_epi eQ.inv).1 ?_)⟩
    simpa using hz
  · intro hs c
    obtain ⟨c, rfl⟩ : ∃ c' : Q ⟶ G, eQ.inv ≫ ι.map c' = c := ⟨ι.preimage (eQ.hom ≫ c), by simp⟩
    obtain ⟨z, rfl⟩ := hs c
    exact ⟨ι.map z, by simp⟩

end SatakePackage.SatakeTheory

end
