import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateHolonomic
import Mathlib.Topology.Sets.Closeds

/-!
# Integration over cells and generation of classes with supports by one class

Let `f : X ⟶ Y` be proper and smooth of relative dimension `d`, and let a closed `X₀` of `Y` be
filtered by closed subsets so that on each difference either there are no classes of degree `q`
with supports in it or it is smooth with a section into `Y₀ ⊆ X` whose boundary has no classes in
degree `q + 2 d + 1`. Then integration from the part of `f^! O[q]` on `Y₀` is onto the part of
`O[q]` on `X₀`; so if composites with a class of `M` give every map into the former, composites
with its image in `f_* M` give every class with supports in `X₀`.

## Main results

* `SatakeTheory.pull_map_eq_zero_of_subsingleton_ext`: a piece without classes.
* `SatakeTheory.surjective_integration_of_cells`
* `SatakeTheory.surjective_comp_push_map_of_extension`
* `SatakeTheory.surjective_comp_extension_of_cells`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedCategory
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake Pretriangulated
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

set_option maxHeartbeats 1000000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
include I in
/-- **A piece without classes needs no lift.** -/
theorem pull_map_eq_zero_of_subsingleton_ext {Y : SmoothVariety k}
    [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))] {q : ℕ}
    {Z Z' : Closeds Y.obj.left} (hsub : Z' ≤ Z)
    {hC : IsLocallyClosed ((Z : Set Y.obj.left) \ Z')}
    [Subsingleton (Ext.{u} ((extendByZero hC).obj (structureModule Y.obj))
      (structureModule Y.obj) q)]
    {G : Hol.{w} Y} {ε : G ⟶ (holStructureModule Y)⟦(q : ℤ)⟧} {UX : Y.obj.left.Opens}
    (hUX : UX ≤ Z.compl) (hε : ∀ K, I.operations.vanishesOn Y UX K →
      Function.Bijective fun a : K ⟶ G => a ≫ ε)
    (d : holStructureModule Y ⟶ G)
    (hd : (I.operations.pull (openInclusion Y Z.compl)).map d = 0) :
    (I.operations.pull (openInclusion Y Z'.compl)).map d = 0 := by
  have := Y.property.1
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing Z.compl (differentialOperatorSheaf Y.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing Z'.compl (differentialOperatorSheaf Y.obj))) :=
    HasDerivedCategory.standard _
  let M₀ := structureModule Y.obj
  obtain ⟨G', θ, d', hG', hθ, rfl⟩ := exists_comp_eq_of_pull_map_eq_zero I.operations _ d hd
  have hε' : ∀ K, (P.holPull (openInclusion Y Z.compl)).kernel K →
      Function.Bijective fun a : K ⟶ G' => a ≫ θ ≫ ε := fun K hK => by
    have := (hε K (I.operations.vanishesOn_mono hUX hK)).comp (hθ K hK)
    convert this using 1
    funext a
    exact (Category.assoc _ _ _).symm
  obtain ⟨g, hg⟩ := exists_isCanonical_of_closed (R := differentialOperatorSheaf Y.obj)
    Z.isClosed.isLocallyClosed Z'.isClosed.isLocallyClosed hsub Z'.isClosed
    (Set.inter_eq_left.2 hsub) M₀
  obtain ⟨i, hi⟩ := exists_isCanonical_of_open (R := differentialOperatorSheaf Y.obj) hC
    Z.isClosed.isLocallyClosed Set.sdiff_subset Z'.isClosed.isOpen_compl (Set.inter_comm _ _) M₀
  have hS := shortExact_of_isCanonical hi hg disjoint_sdiff_self_left
    (Set.sdiff_union_of_subset hsub)
  rw [Functor.map_comp]
  refine (congrArg (· ≫ _) (pull_map_eq_zero_of_restriction P Z.isClosed rfl hG' hε' Z'.isClosed
    hsub rfl (Iso.refl _) hg d' fun xZ _ => ?_)).trans zero_comp
  let e : ((holStructureModule Y)⟦(q : ℤ)⟧).obj ≅ ((singleFunctor _ 0).obj M₀)⟦(q : ℤ)⟧ :=
    ((holonomicComplexes Y.obj).ι.commShiftIso (q : ℤ)).app (holStructureModule Y)
  let a := xZ ≫ (θ ≫ ε).hom
  have h0 : (singleFunctor _ 0).map i ≫ a ≫ e.hom = 0 :=
    (Ext.homEquiv (X := (extendByZero hC).obj M₀)).symm.injective (Subsingleton.elim _ _)
  obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ hS.singleTriangle_distinguished (a ≫ e.hom) h0
  refine ⟨c ≫ e.inv, (Category.assoc _ _ _).symm.trans ?_⟩
  exact (congrArg (· ≫ e.inv) hc.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) e.hom_inv_id).trans (Category.comp_id a)))

omit [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Two adjuncts in a row are natural in the target: maps agree once their adjuncts do. -/
theorem comp_map_eq_of_adjuncts {A B C : Type*} [Category A] [Category B] [Category C]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {S : C ⥤ B} {S' : B ⥤ C} (adj' : S ⊣ S') {a : A}
    {c : C} (e : L.obj a ≅ S.obj c) {M F : B} (x : a ⟶ R.obj M) (β : M ⟶ F) (φ : a ⟶ R.obj F)
    (h : adj'.homEquiv c M (e.inv ≫ (adj.homEquiv a M).symm x) ≫ S'.map β =
      adj'.homEquiv c F (e.inv ≫ (adj.homEquiv a F).symm φ)) :
    x ≫ R.map β = φ := by
  rw [← adj'.homEquiv_naturality_right, Category.assoc, ← adj.homEquiv_naturality_right_symm,
    (adj'.homEquiv c F).injective.eq_iff, cancel_epi, (adj.homEquiv a F).symm.injective.eq_iff] at h
  exact h

omit [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A composite in a full subcategory, computed in the whole category. -/
theorem comp_eq_of_eq_homMk {A : Type*} [Category A] {Q : ObjectProperty A}
    {K L N : Q.FullSubcategory} {a : K ⟶ L} {z : L ⟶ N} {c : K ⟶ N} {b : L.obj ⟶ N.obj}
    (hz : z = ObjectProperty.homMk b) (h : a.hom ≫ b = c.hom) : a ≫ z = c := by
  subst hz
  exact ObjectProperty.hom_ext _ h

variable {X Y : SmoothVariety k} (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.hom.left]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))]
  (e : I.operations.bang f ≅ I.operations.push f) {q : ℕ} {UX : Y.obj.left.Opens}
  {V : X.obj.left.Opens} {G : Hol.{w} Y} {F : Hol.{w} X}
  {ε : G ⟶ (holStructureModule Y)⟦(q : ℤ)⟧}
  {δ : F ⟶ (I.operations.pull f).obj ((holStructureModule Y)⟦(q : ℤ)⟧)}
  (hG : I.operations.vanishesOn Y UX G)
  (hε : ∀ K, I.operations.vanishesOn Y UX K → Function.Bijective fun a : K ⟶ G => a ≫ ε)
  (hδ : ∀ K, I.operations.vanishesOn X V K → Function.Bijective fun a : K ⟶ F => a ≫ δ)
  {t : (I.operations.push f).obj F ⟶ G}
  (ht : t ≫ ε = (((I.operations.bangAdj f).ofNatIsoLeft e).homEquiv F _).symm δ)
  (Z : ℕ → Closeds Y.obj.left) (N : ℕ) (h₀ : Z 0 = ⊥) (hN : (Z N).compl = UX)
  (hmono : Monotone Z)
  (hcell : ∀ n < N,
    (∃ hC : IsLocallyClosed ((Z (n + 1) : Set Y.obj.left) \ Z n),
      Subsingleton (Ext.{u} ((extendByZero hC).obj (structureModule Y.obj))
        (structureModule Y.obj) q)) ∨
    ∃ (S : Closeds X.obj.left) (_ : V ≤ S.compl)
      (_ : toSchemeHom f ⁻¹ᵁ (Z (n + 1)).compl ≤ S.compl) (C : SmoothVariety k)
      (s : C ⟶ restrictOpen X (toSchemeHom f ⁻¹ᵁ (Z n).compl))
      (_ : IsClosedImmersion (toSchemeHom s)) (i : C ⟶ restrictOpen Y (Z n).compl)
      (_ : IsClosedImmersion (toSchemeHom i)),
      s ≫ restrictHom f (Z n).compl _ le_rfl = i ∧
      (∀ p, p ∈ toSchemeHom (openInclusion X (toSchemeHom f ⁻¹ᵁ (Z n).compl)) ⁻¹ᵁ S.compl ↔
        p ∉ Set.range (toSchemeHom s)) ∧
      (∀ p, p ∈ toSchemeHom (openInclusion Y (Z n).compl) ⁻¹ᵁ (Z (n + 1)).compl ↔
        p ∉ Set.range (toSchemeHom i)) ∧
      Subsingleton (Ext.{u} ((extendByZero
        (S.isClosed.inter ((Z n).isClosed.preimage (toSchemeHom f).continuous)).isLocallyClosed).obj
          (structureModule X.obj)) (structureModule X.obj) (q + 2 * d + 1)))

set_option maxHeartbeats 1000000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
include d hG hε hδ ht h₀ hN hmono hcell in
/-- **Integration is surjective when the closed subset is filtered by cells with sections.** -/
theorem surjective_integration_of_cells :
    Function.Surjective fun φ : holStructureModule Y ⟶ (I.operations.push f).obj F => φ ≫ t := by
  refine surjective_comp_trace I.operations f UX hG (fun n => (Z n).compl) N ?_ hN
    fun n hn a ha => ?_
  · change (Z 0).compl = ⊤
    exact SetLike.coe_injective (by simp [h₀])
  have hU : UX ≤ (Z (n + 1)).compl := hN ▸ fun p hp h => hp (hmono hn h)
  rcases hcell n hn with ⟨hC, _⟩ | ⟨S, hV, hle, C, s, _, i, _, hsi, hs, hi, _⟩
  · refine ⟨0, ?_⟩
    rw [zero_comp, Functor.map_zero, pull_map_eq_zero_of_subsingleton_ext I (hC := hC)
      (hmono (Nat.le_succ n)) hU hε a ha]
  · have hB : ((S.compl ⊔ toSchemeHom f ⁻¹ᵁ (Z n).compl : X.obj.left.Opens) : Set X.obj.left) =
        ((S : Set X.obj.left) ∩ toSchemeHom f ⁻¹' (Z n : Set Y.obj.left))ᶜ := by
      rw [Set.compl_inter]
      rfl
    refine exists_pull_map_eq_of_section (X := X) (Y := Y) (Q := holStructureModule Y)
      (Q' := (holStructureModule Y)⟦(q : ℤ)⟧) (G := G) (F := F) I.operations f UX V e hε hδ ht
      (Z (n + 1)).compl (Z n).compl hU S.compl hV hle s i hsi hs hi ?_ a ha
    intro T θ hTV hTW hθ
    exact subsingleton_hom_boundary (X := X) (Y := Y) I f d q S.compl
      (toSchemeHom f ⁻¹ᵁ (Z n).compl) hTV hTW hθ
      (S.isClosed.inter ((Z n).isClosed.preimage (toSchemeHom f).continuous)) hB

set_option maxHeartbeats 1000000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
omit [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))] in
include hδ in
/-- **Generation upstairs in the language of classes with supports**: if composites with the
extension to `Y₀` of a class of `M` give every class with supports in `Y₀`, composites with the
class give every map into the part on `Y₀`. -/
theorem surjective_comp_push_map_of_extension (hF : I.operations.vanishesOn X V F)
    {Y₀ : Set X.obj.left} (hY₀ : IsClosed Y₀) (hV : (V : Set X.obj.left) = Y₀ᶜ) {M : Hol.{w} X}
    (hM : I.operations.vanishesOn X V M)
    (eS : (I.operations.star f).obj (holStructureModule Y) ≅
      (holStructureModule X)⟦(-(d : ℤ))⟧)
    (x : holStructureModule Y ⟶ (I.operations.push f).obj M)
    (xY : (singleFunctor _ 0).obj ((extendByZero hY₀.isLocallyClosed).obj (structureModule X.obj)) ⟶
      (M⟦(d : ℤ)⟧).obj)
    (hx : (singleFunctor _ 0).map (restrictToClosed (structureModule X.obj) hY₀) ≫ xY =
      (((shiftEquiv (Hol.{w} X) (d : ℤ)).symm.toAdjunction.homEquiv (holStructureModule X) M)
        (eS.inv ≫ ((I.operations.starAdj f).homEquiv _ _).symm x)).hom)
    (hsurj : Function.Surjective fun b : (M⟦(d : ℤ)⟧).obj ⟶
      ((singleFunctor _ 0).obj (structureModule X.obj))⟦((q + 2 * d : ℕ) : ℤ)⟧ => xY ≫ b) :
    Function.Surjective fun β : M ⟶ F => x ≫ (I.operations.push f).map β := by
  have := X.property.1
  let O := I.operations
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf X.obj))) :=
    HasDerivedCategory.standard _
  have hst : ∀ (K : Hol.{w} X) (n : ℤ), O.vanishesOn X V K → O.vanishesOn X V (K⟦n⟧) :=
    fun K n hK => ((shiftFunctor _ n).map_isZero hK).of_iso
      (((O.pull (openInclusion X V)).commShiftIso n).app K)
  obtain ⟨eX⟩ := nonempty_holPull_structureModule_iso (P := P) f d
  let eM : (((O.pull f).obj ((holStructureModule Y)⟦(q : ℤ)⟧))⟦(d : ℤ)⟧).obj ≅
      ((singleFunctor _ 0).obj (structureModule X.obj))⟦((q + 2 * d : ℕ) : ℤ)⟧ :=
    (holonomicComplexes X.obj).ι.mapIso ((shiftFunctor _ (d : ℤ)).mapIso
        (((O.pull f).commShiftIso (q : ℤ)).app _ ≪≫ (shiftFunctor _ (q : ℤ)).mapIso eX ≪≫
          ((shiftFunctorAdd' _ (d : ℤ) (q : ℤ) ((d : ℤ) + q) rfl).app _).symm) ≪≫
      ((shiftFunctorAdd' _ ((d : ℤ) + q) (d : ℤ) ((q + 2 * d : ℕ) : ℤ)
        (by push_cast; ring)).app _).symm) ≪≫
    ((holonomicComplexes X.obj).ι.commShiftIso _).app _
  obtain ⟨hs, hb⟩ := supportedPart_universal P (hst F d hF)
    (fun K hK => bijective_comp_shift_map _ hst hδ (d : ℤ) K hK)
  obtain ⟨hsM, -⟩ := supportedPart_universal P (hst M d hM) (ε := 𝟙 _)
    (fun K _ => by
      convert (Function.bijective_id (α := K ⟶ M⟦(d : ℤ)⟧)) using 1
      funext a
      exact Category.comp_id a)
  have hsurj' : Function.Surjective fun b : (M⟦(d : ℤ)⟧).obj ⟶
      (((O.pull f).obj ((holStructureModule Y)⟦(q : ℤ)⟧))⟦(d : ℤ)⟧).obj => xY ≫ b := fun c => by
    obtain ⟨b, hb'⟩ := hsurj (c ≫ eM.hom)
    refine ⟨b ≫ eM.inv, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eM.inv) hb').trans ?_)⟩
    exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) eM.hom_inv_id).trans (Category.comp_id c))
  have key := (surjective_comp_iff_of_supportedPart hY₀ hV hs hb hsM _ xY hx).1 hsurj'
  let adj := (shiftEquiv (Hol.{w} X) (d : ℤ)).symm.toAdjunction
  intro φ
  obtain ⟨b, hb'⟩ := key ((adj.homEquiv _ _ (eS.inv ≫ ((O.starAdj f).homEquiv _ _).symm φ)).hom)
  obtain ⟨β, hβ⟩ := (shiftFunctor (Hol.{w} X) (d : ℤ)).map_surjective
    (ObjectProperty.homMk b : M⟦(d : ℤ)⟧ ⟶ F⟦(d : ℤ)⟧)
  exact ⟨β, comp_map_eq_of_adjuncts (O.starAdj f) adj eS x β φ (comp_eq_of_eq_homMk hβ hb')⟩

set_option maxHeartbeats 1000000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
include d hG hε hδ ht h₀ hN hmono hcell in
/-- **Generation passes along `f`**: if composites with `x` give every map into the part on `Y₀`,
composites with an extension of `x` to `X₀` give every class with supports in `X₀`. -/
theorem surjective_comp_extension_of_cells {M : Hol.{w} X}
    (hM : I.operations.vanishesOn Y UX ((I.operations.push f).obj M))
    (x : holStructureModule Y ⟶ (I.operations.push f).obj M)
    (hx : Function.Surjective fun β : M ⟶ F => x ≫ (I.operations.push f).map β)
    (xX : (singleFunctor _ 0).obj ((extendByZero
      (Z N).isClosed.isLocallyClosed).obj (structureModule Y.obj)) ⟶
        ((I.operations.push f).obj M).obj)
    (hxX : (singleFunctor _ 0).map (restrictToClosed (structureModule Y.obj) (Z N).isClosed) ≫ xX =
      x.hom) :
    Function.Surjective fun b : ((I.operations.push f).obj M).obj ⟶
      ((singleFunctor _ 0).obj (structureModule Y.obj))⟦(q : ℤ)⟧ => xX ≫ b := by
  have := Y.property.1
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing UX (differentialOperatorSheaf Y.obj))) :=
    HasDerivedCategory.standard _
  obtain ⟨hs, hb⟩ := supportedPart_universal P hG hε
  obtain ⟨hsM, -⟩ := supportedPart_universal P hM (ε := 𝟙 _)
    (fun K _ => by
      convert (Function.bijective_id (α := K ⟶ (I.operations.push f).obj M)) using 1
      funext a
      exact Category.comp_id a)
  have hsurj := surjective_comp_of_surjective_map (I.operations.push f) t x hx
    (surjective_integration_of_cells I f d e hG hε hδ ht Z N h₀ hN hmono hcell)
  let eq : ((holStructureModule Y)⟦(q : ℤ)⟧).obj ≅
      ((singleFunctor _ 0).obj (structureModule Y.obj))⟦(q : ℤ)⟧ :=
    ((holonomicComplexes Y.obj).ι.commShiftIso (q : ℤ)).app (holStructureModule Y)
  have key := (surjective_comp_iff_of_supportedPart (Z N).isClosed (congrArg SetLike.coe hN.symm)
    hs hb hsM x.hom xX hxX).2 fun c => by
      obtain ⟨b, hb'⟩ := hsurj (ObjectProperty.homMk c)
      exact ⟨b.hom, congrArg (fun z : holStructureModule Y ⟶ G => z.hom) hb'⟩
  intro c
  obtain ⟨b, hb'⟩ := key (c ≫ eq.inv)
  refine ⟨b ≫ eq.hom, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eq.hom) hb').trans ?_)⟩
  exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) eq.inv_hom_id).trans (Category.comp_id c))

end SatakeTheory

end
