/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Corepresented
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateHolonomic
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateShifted
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.Classes
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.ClosedPart

/-!
# Reaching classes along a closed immersion

Let `g : X ⟶ Y` be a closed immersion taking the part of dimension `m` into that of dimension `n`.
A class of degree `s` of a module on that part gives one of degree `i = s + n - m` of its image,
bijectively. When the first reaches the classes with supports in a closed `Z` and there are none
below degree `s`, the second reaches those with supports in `g '' Z`: the part of `O_n` supported
there is the image of that of `O_m` supported on `Z`.

## Main results

* `SatakeTheory.surjective_partEquiv_iff`: reaching read on the supported part.
* `SatakeTheory.reaches_image_part`: reaching passes along the closed immersion.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
  Opposite DerivedCategory DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsStatement LanglandsSatake

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

section Normalised

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- The shift of `O_n[-n]` back to `O_n`. -/
abbrev partSourceIso (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] (n : ℕ) :
    (partSource X n)⟦(n : ℤ)⟧ ≅ (singleFunctor _ 0).obj (structureModuleOfDim X n) :=
  (shiftFunctorCompIsoId _ (-(n : ℤ)) (n : ℤ) (neg_add_cancel _)).app _

/-- The shifted module in the degree of its classes. -/
abbrev degreeIso (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {a : ℤ} {n l : ℕ}
    (h : a + (n : ℤ) = l) :
    (((singleFunctor _ 0).obj M)⟦a⟧)⟦(n : ℤ)⟧ ≅ ((singleFunctor _ 0).obj M)⟦(l : ℤ)⟧ :=
  ((shiftFunctorAdd' _ a (n : ℤ) (l : ℤ) h).app _).symm

/-- Maps out of `O_n[-n]` into a shifted module are classes. -/
def partEquiv (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {a : ℤ} {n l : ℕ}
    (h : a + (n : ℤ) = l) :
    (partSource X n ⟶ ((singleFunctor _ 0).obj M)⟦a⟧) ≃ Ext (structureModuleOfDim X n) M l :=
  ((((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (n : ℤ))).homEquiv).trans
    (partSourceIso X n).homFromEquiv).trans (degreeIso M h).homToEquiv).trans Ext.homEquiv.symm

omit [CharZero k] in
/-- The class of a map. -/
theorem partEquiv_hom (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {a : ℤ} {n l : ℕ}
    (h : a + (n : ℤ) = l) (f : partSource X n ⟶ ((singleFunctor _ 0).obj M)⟦a⟧) :
    (partEquiv M h f).hom =
      ((partSourceIso X n).inv ≫ (shiftFunctor _ (n : ℤ)).map f) ≫ (degreeIso M h).hom :=
  Ext.homEquiv.apply_symm_apply _

omit [CharZero k] in
/-- The class of a multiple. -/
theorem partEquiv_smul (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {a : ℤ} {n l : ℕ}
    (h : a + (n : ℤ) = l) (c : k) (f : partSource X n ⟶ ((singleFunctor _ 0).obj M)⟦a⟧) :
    partEquiv M h (c • f) = c • partEquiv M h f :=
  Ext.ext <| by simp [partEquiv_hom, Ext.smul_hom]

/-- The dualising complex of a part in the degree of the classes with supports. -/
abbrev targetIso (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] (n : ℕ) (e : ℤ) {r : ℤ}
    (h : e + 2 * (n : ℤ) = r) :
    ((partTarget X n)⟦e⟧)⟦(n : ℤ)⟧ ≅
      ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦r⟧ :=
  (shiftFunctor _ (n : ℤ)).mapIso ((shiftFunctorAdd' _ (n : ℤ) e (n + e : ℤ) rfl).app _).symm ≪≫
    ((shiftFunctorAdd' _ (n + e : ℤ) (n : ℤ) r (by omega)).app _).symm

variable {Z : Set X.left} (hZ : IsClosed Z) {U : X.left.Opens} (hU : (U : Set X.left) = Zᶜ)
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X)))]
  {n : ℕ} {e : ℤ} {G : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
  {ε : G ⟶ (partTarget X n)⟦e⟧} (hG : supportOutside U (differentialOperatorSheaf X) G)
  (hε : ∀ K, supportOutside U (differentialOperatorSheaf X) K →
    Function.Bijective fun a : K ⟶ G => a ≫ ε)

include hG hε in
omit [CharZero k] in
/-- The part shifted into the degree of the classes is universal. -/
theorem supportedPart_shift {r : ℤ} (h : e + 2 * (n : ℤ) = r) :
    supportOutside U (differentialOperatorSheaf X) (G⟦(n : ℤ)⟧) ∧
      ∀ K, supportOutside U (differentialOperatorSheaf X) K →
        Function.Bijective fun a : K ⟶ G⟦(n : ℤ)⟧ =>
          a ≫ ((shiftFunctor _ (n : ℤ)).map ε ≫ (targetIso X n e h).hom) := by
  have hst : ∀ (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (a : ℤ),
      supportOutside U (differentialOperatorSheaf X) K →
        supportOutside U (differentialOperatorSheaf X) (K⟦a⟧) := fun K a hK =>
    ((shiftFunctor _ a).map_isZero hK).of_iso
      ((((restrictModules U (differentialOperatorSheaf X)).mapDerivedCategory).commShiftIso a).app
        K)
  refine ⟨hst _ _ hG, fun K hK => ?_⟩
  have := ((targetIso X n e h).homToEquiv (Z := K)).bijective.comp
    (bijective_comp_shift_map _ hst hε (n : ℤ) K hK)
  convert this using 1
  funext a
  exact (Category.assoc _ _ _).symm

include hZ hU hG hε in
omit [CharZero k] in
/-- There are no maps from `O_n[-n]` to the part when there are no classes with supports in the
degree of the part. -/
theorem subsingleton_hom_part
    (hlow : ∀ r : ℕ, (r : ℤ) = e + 2 * (n : ℤ) → Subsingleton (Ext ((extendByZero
      hZ.isLocallyClosed).obj (structureModuleOfDim X n)) (structureModuleOfDim X n) r)) :
    Subsingleton (partSource X n ⟶ G) := by
  obtain ⟨hG', hε'⟩ := supportedPart_shift hG hε (rfl : e + 2 * (n : ℤ) = _)
  obtain ⟨Φ, -⟩ := bijective_restrictToClosed_lift hZ hU hG' hε'
    (M := structureModuleOfDim X n)
  have : Subsingleton ((singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj
      (structureModuleOfDim X n)) ⟶
        ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦e + 2 * (n : ℤ)⟧) := by
    rcases lt_or_ge (e + 2 * (n : ℤ)) 0 with h | h
    · exact LanglandsStatement.subsingleton_hom_shift_of_neg _ _ h
    · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h
      have := hlow r hr.symm
      rw [hr]
      exact Ext.homEquiv.symm.subsingleton
  exact (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (n : ℤ))).homEquiv).trans
    ((partSourceIso X n).homFromEquiv.trans Φ)).subsingleton

set_option maxHeartbeats 800000 in
include hU hG hε in
omit [CharZero k] in
/-- **Reaching in one degree, read on the supported part.** -/
theorem surjective_partEquiv_iff {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : ∀ x, x ∉ Z →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M))
    {a : ℤ} {p q r : ℕ} (hp : a + (n : ℤ) = p) (hqr : p + q = r) (hr : e + 2 * (n : ℤ) = r)
    (f : partSource X n ⟶ ((singleFunctor _ 0).obj M)⟦a⟧) :
    (Function.Surjective fun b : Ext ((extendByZero hZ.isLocallyClosed).obj M)
        (structureModuleOfDim X n) q =>
          (Strata.restrictedClass hZ.isLocallyClosed (partEquiv M hp f)).comp b hqr) ↔
      Function.Surjective fun b : ((singleFunctor _ 0).obj M)⟦a⟧ ⟶ G => f ≫ b := by
  obtain ⟨hG', hε'⟩ := supportedPart_shift hG hε hr
  let v := partEquiv M hp f
  let N := (((singleFunctor _ 0).obj M)⟦a⟧)⟦(n : ℤ)⟧
  let x : (singleFunctor _ 0).obj (structureModuleOfDim X n) ⟶ N :=
    (partSourceIso X n).inv ≫ (shiftFunctor _ (n : ℤ)).map f
  have hN : supportOutside U (differentialOperatorSheaf X) N := by
    have hs : ∀ (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (l : ℤ),
        supportOutside U (differentialOperatorSheaf X) K →
          supportOutside U (differentialOperatorSheaf X) (K⟦l⟧) := fun K l hK =>
      ((shiftFunctor _ l).map_isZero hK).of_iso
        ((((restrictModules U (differentialOperatorSheaf X)).mapDerivedCategory).commShiftIso l).app
          K)
    exact hs _ _ (hs _ _ (supportOutside_single_of_isZero_stalkAb fun y hy =>
      hM y fun h => hU.le hy h))
  obtain ⟨v', hv', hiff⟩ := exists_extension_surjective_comp_iff hZ hM v
  let xZ := v'.hom ≫ (degreeIso M hp).inv
  have hxZ : (singleFunctor _ 0).map (restrictToClosed (structureModuleOfDim X n) hZ) ≫ xZ = x := by
    have h := congrArg Ext.hom hv'
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, partEquiv_hom] at h
    change _ ≫ v'.hom ≫ _ = _
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hxv : xZ ≫ (degreeIso M hp).hom = v'.hom := by simp [xZ]
  rw [hiff, ← surjective_comp_iff_surjective_ext_comp hqr (degreeIso M hp) xZ v' hxv,
    surjective_comp_iff_of_supportedPart hZ hU hG' hε' hN x xZ hxZ]
  let F := Functor.FullyFaithful.ofFullyFaithful (shiftFunctor
    (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (n : ℤ))
  constructor
  · intro hs d
    obtain ⟨b, hb⟩ := hs ((partSourceIso X n).inv ≫ (shiftFunctor _ (n : ℤ)).map d)
    obtain ⟨b₀, rfl⟩ := F.homEquiv.surjective b
    refine ⟨b₀, (shiftFunctor _ (n : ℤ)).map_injective
      ((cancel_epi (partSourceIso X n).inv).1 ?_)⟩
    rw [Functor.map_comp, ← Category.assoc]
    exact hb
  · intro hs d
    obtain ⟨d₀, hd₀⟩ := F.homEquiv.surjective ((partSourceIso X n).hom ≫ d)
    obtain ⟨b, hb⟩ := hs d₀
    refine ⟨(shiftFunctor _ (n : ℤ)).map b, ?_⟩
    change x ≫ (shiftFunctor _ (n : ℤ)).map b = d
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_comp_eq]
    exact ((congrArg (shiftFunctor _ (n : ℤ)).map hb).trans hd₀)

end Normalised

section Image

variable [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [IsProper X.hom] [IsProper Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]

omit [CharZero k] [IsAlgClosed k] [IsProper X.hom] [Smooth X.hom] in
/-- A complex with cohomology on a closed subset of the part of dimension `m` lives on the part. -/
theorem inPart_of_supported [Smooth X.hom]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))} {Z : Set X.left}
    {m : ℕ} (hZm : Z ⊆ dimensionLocus X m)
    (h : ∀ i, ∀ x ∉ Z, IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj
      ((homologyFunctor _ i).obj K))) : InPart m K := fun i _ hq =>
  LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx =>
    h i x fun hxZ => hq (dimensionLocus_unique hx (hZm hxZ))

omit [CharZero k] [IsAlgClosed k] [IsProper X.hom] [Smooth X.hom] in
/-- The cohomology of a shifted module lives where the module does. -/
theorem isZero_stalkAb_homology_shift {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {x : X.left} (hx : IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M))
    (a i : ℤ) : IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj
      ((homologyFunctor _ i).obj (((singleFunctor _ 0).obj M)⟦a⟧))) := by
  refine IsZero.of_iso ?_ ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).mapIso
    (((homologyFunctor _ 0).shiftIso a i (a + i) rfl).app _))
  by_cases h0 : a + i = 0
  · rw [h0]
    exact hx.of_iso ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).mapIso
      ((singleFunctorCompHomologyFunctorIso _ 0).app M))
  · refine (SheafOfModules.stalkAb (differentialOperatorSheaf X) x).map_isZero ?_
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · exact DerivedCategory.isZero_of_isGE _ 0 _ hlt
    · exact DerivedCategory.isZero_of_isLE _ 0 _ hgt

/-- The image of a shifted module. -/
abbrev imageShiftIso (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (a : ℤ) :
    (pushforwardDModule g).mapDerivedCategory.obj (((singleFunctor _ 0).obj M)⟦a⟧) ≅
      ((singleFunctor _ 0).obj ((pushforwardDModule g).obj M))⟦a⟧ :=
  ((pushforwardDModule g).mapDerivedCategory.commShiftIso a).app _ ≪≫
    (shiftFunctor _ a).mapIso (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).app M)

variable {m n : ℕ}

omit [IsAlgClosed k] [IsProper X.hom] [IsProper Y.hom] [IsClosedImmersion g.left] in
/-- The trace of the part in any degree. -/
theorem bijective_partTrace_shift
    (τ : (pushforwardDModule g).mapDerivedCategory.obj (partTarget X m) ⟶ partTarget Y n)
    (hτ : ∀ K, holonomicComplexes X K → InPart m K → Function.Bijective
      fun y : K ⟶ partTarget X m => (pushforwardDModule g).mapDerivedCategory.map y ≫ τ)
    (e : ℤ) {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : holonomicComplexes X K) (hKm : InPart m K) :
    Function.Bijective fun y : K ⟶ (partTarget X m)⟦e⟧ =>
      (pushforwardDModule g).mapDerivedCategory.map y ≫
        ((pushforwardDModule g).mapDerivedCategory.commShiftIso e).hom.app (partTarget X m) ≫
          (shiftFunctor _ e).map τ := by
  let G := (pushforwardDModule g).mapDerivedCategory
  let K' := K⟦-e⟧
  let e₀ : K'⟦e⟧ ≅ K := (shiftFunctorCompIsoId _ (-e) e (neg_add_cancel _)).app K
  have hK'm : InPart m K' := fun i q hq =>
    LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx =>
      (Semipurity.isZero_stalkAb_of_isZeroOn (hKm (-e + i) q hq) hx).of_iso
        ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).mapIso
          (((homologyFunctor _ 0).shiftIso (-e) i (-e + i) rfl).app K))
  let E₁ : (K' ⟶ partTarget X m) ≃ (K ⟶ (partTarget X m)⟦e⟧) :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ e)).homEquiv).trans e₀.homFromEquiv
  let E₂ : (G.obj K' ⟶ partTarget Y n) ≃ (G.obj K ⟶ (partTarget Y n)⟦e⟧) :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ e)).homEquiv).trans
      (((G.commShiftIso e).app K').symm ≪≫ G.mapIso e₀).homFromEquiv
  refine (Function.Bijective.of_comp_iff _ E₁.bijective).1 ?_
  convert E₂.bijective.comp (hτ K' ((holonomicComplexes X).le_shift _ _ hK) hK'm) using 1
  funext y
  have hc := G.commShiftIso_hom_naturality y e
  simp [E₁, E₂, G, Iso.homFromEquiv, reassoc_of% hc]

set_option maxHeartbeats 800000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
/-- **The supported part of `O_n` on an image is the image of that of `O_m`.** -/
theorem supportedPart_image
    (τ : (pushforwardDModule g).mapDerivedCategory.obj (partTarget X m) ⟶ partTarget Y n)
    (hτ : ∀ K, holonomicComplexes X K → InPart m K → Function.Bijective
      fun y : K ⟶ partTarget X m => (pushforwardDModule g).mapDerivedCategory.map y ≫ τ)
    {Z : Set X.left} (hZm : Z ⊆ dimensionLocus X m)
    {U : X.left.Opens} (hU : (U : Set X.left) = Zᶜ)
    {U' : Y.left.Opens} (hU' : (U' : Set Y.left) = (g.left '' Z)ᶜ)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U' (differentialOperatorSheaf Y)))]
    (e : ℤ) {G₀ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {ε₀ : G₀ ⟶ (partTarget X m)⟦e⟧} (hG₀ : holonomicComplexes X G₀)
    (hs₀ : supportOutside U (differentialOperatorSheaf X) G₀)
    (hε₀ : ∀ K, supportOutside U (differentialOperatorSheaf X) K →
      Function.Bijective fun a : K ⟶ G₀ => a ≫ ε₀) :
    supportOutside U' (differentialOperatorSheaf Y)
        ((pushforwardDModule g).mapDerivedCategory.obj G₀) ∧
      ∀ K, supportOutside U' (differentialOperatorSheaf Y) K →
        Function.Bijective fun a : K ⟶ (pushforwardDModule g).mapDerivedCategory.obj G₀ =>
          a ≫ (pushforwardDModule g).mapDerivedCategory.map ε₀ ≫
            ((pushforwardDModule g).mapDerivedCategory.commShiftIso e).hom.app (partTarget X m) ≫
              (shiftFunctor _ e).map τ := by
  obtain ⟨X, rfl⟩ : ∃ X' : SmoothVariety k, X'.obj = X :=
    ⟨⟨X, ‹_›, inferInstance, inferInstance⟩, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Y' : SmoothVariety k, Y'.obj = Y :=
    ⟨⟨Y, ‹_›, inferInstance, inferInstance⟩, rfl⟩
  obtain ⟨i, rfl⟩ : ∃ i : X ⟶ Y, i.hom = g := ⟨ObjectProperty.homMk g, rfl⟩
  let G := (pushforwardDModule i.hom).mapDerivedCategory
  have hP : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  have : IsClosedImmersion (toSchemeHom i) := ‹IsClosedImmersion i.hom.left›
  let R : Y.obj.left.Opens :=
    ⟨(Set.range i.hom.left)ᶜ, i.hom.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hRU : R ≤ U' := fun y hy => hU'.ge fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
  have himage : supportOutside U' (differentialOperatorSheaf Y.obj) (G.obj G₀) :=
    supportOutside_of_isZero_stalkAb_homology fun j y hy => by
      refine IsZero.of_iso ?_ ((SheafOfModules.stalkAb (differentialOperatorSheaf Y.obj) y).mapIso
        (((pushforwardDModule i.hom).mapDerivedHomologyIso j).app G₀))
      refine Semipurity.isZero_stalkAb_of_isZeroOn
        ((isZeroOn_pushforwardDModule_iff i.hom _).2 ?_) hy
      exact LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx =>
        isZero_stalkAb_homology_of_mem hs₀ j (hU.ge fun hxZ =>
          hU'.le (show i.hom.left x ∈ (U' : Set Y.obj.left) from hx) ⟨x, hxZ, rfl⟩)
  let G₁ : Hol.{w} Y := ⟨G.obj G₀, holonomicComplexes_map i.hom hG₀⟩
  let T : Hol.{w} Y := ⟨(partTarget Y.obj n)⟦e⟧, (holonomicComplexes Y.obj).le_shift _ _
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim Y.obj n _)⟩
  let ε₁ : G₁ ⟶ T := ObjectProperty.homMk (G.map ε₀ ≫
    (G.commShiftIso e).hom.app (partTarget X.obj m) ≫ (shiftFunctor _ e).map τ)
  have hk : ∀ K : Hol.{w} Y, (hP.holPull (openInclusion Y U')).kernel K ↔
      supportOutside U' (differentialOperatorSheaf Y.obj) K.obj := fun K =>
    ⟨fun h => (isZero_shriekPullback_openInclusion_iff Y U' K.property).1
        ((holonomicComplexes _).ι.map_isZero h),
      fun h => IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
        ((isZero_shriekPullback_openInclusion_iff Y U' K.property).2 h)⟩
  obtain ⟨h₁, h₂⟩ := supportedPart_universal hP ((hk G₁).2 himage) (ε := ε₁) fun L hL => by
    obtain ⟨N, ⟨eN⟩⟩ := exists_iso_push_of_vanishesOn I.operations i (U := R)
      (fun _ => Iff.rfl) (I.operations.vanishesOn_mono hRU hL)
    have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion i.hom
    obtain ⟨_, _⟩ :=
      hflat.preservesFiniteLimits_colimits_embeddingImage i.hom.left.isClosedEmbedding
    let d : L.obj ≅ G.obj N.obj := (holonomicComplexes _).ι.mapIso eN ≪≫
      (directImageIsoEmbeddingImage i.hom i.hom.left.isClosedEmbedding hflat).app
        ⟨N.obj, N.property.1.2⟩
    have hN : ∀ j, ∀ x ∉ Z, IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X.obj) x).obj
        ((homologyFunctor _ j).obj N.obj)) := fun j x hx => by
      have h0 : IsZeroOn ((pushforwardDModule i.hom).obj ((homologyFunctor _ j).obj N.obj)) U' :=
        LanglandsSatake.isZeroOn_of_isZero_stalkAb fun y hy =>
          (isZero_stalkAb_homology_of_mem ((hk L).1 hL) j hy).of_iso
            ((SheafOfModules.stalkAb (differentialOperatorSheaf Y.obj) y).mapIso
              ((((pushforwardDModule i.hom).mapDerivedHomologyIso j).app N.obj).symm ≪≫
                (homologyFunctor _ j).mapIso d.symm))
      refine Semipurity.isZero_stalkAb_of_isZeroOn
        ((isZeroOn_pushforwardDModule_iff i.hom _).1 h0) ?_
      refine hU'.ge fun ⟨x', hx', h⟩ => hx ?_
      exact i.hom.left.isClosedEmbedding.injective h ▸ hx'
    have hNsupp : supportOutside U (differentialOperatorSheaf X.obj) N.obj :=
      supportOutside_of_isZero_stalkAb_homology fun j x hx => hN j x fun h => hU.le hx h
    have hbij := ((bijective_partTrace_shift i.hom τ hτ e N.property
      (inPart_of_supported hZm hN)).comp (hε₀ N.obj hNsupp))
    have hG : Function.Bijective fun a : N.obj ⟶ G₀ => G.map a :=
      CupTransfer.bijective_mapDerivedCategory_pushforward (g := i.hom) _ _ hG₀.1
    have key : Function.Bijective fun b : G.obj N.obj ⟶ G.obj G₀ => b ≫ ε₁.hom := by
      refine (Function.Bijective.of_comp_iff _ hG).1 ?_
      convert hbij using 1
      funext a
      simp [ε₁, G]
    refine ⟨fun a b h => (holonomicComplexes _).ι.map_injective
      ((cancel_epi d.inv).1 (key.1 ?_)), fun b => ?_⟩
    · dsimp only
      rw [Category.assoc, Category.assoc]
      exact congrArg (d.inv ≫ ·) (congrArg (fun c : L ⟶ T => c.hom) h)
    · obtain ⟨a, ha⟩ := key.2 (d.inv ≫ b.hom)
      refine ⟨ObjectProperty.homMk (d.hom ≫ a), ObjectProperty.hom_ext _ ?_⟩
      change (d.hom ≫ a) ≫ ε₁.hom = b.hom
      rw [Category.assoc]
      exact (congrArg (d.hom ≫ ·) ha).trans (d.hom_inv_id_assoc _)
  exact ⟨h₁, h₂⟩

variable {σ : partSource Y n ⟶ (pushforwardDModule g).mapDerivedCategory.obj (partSource X m)}
  (hσ : ∀ K, TStructure.t.minus K → InPart m K → Function.Bijective
    fun f : partSource X m ⟶ K => σ ≫ (pushforwardDModule g).mapDerivedCategory.map f)
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
  {Z : Set X.left} (hZ : IsClosed Z) (hZm : Z ⊆ dimensionLocus X m)
  (hsupp : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M))

include hσ hM hZm hsupp in
omit [IsAlgClosed k] [IsProper X.hom] [IsProper Y.hom] [IsClosedImmersion g.left] in
/-- Classes of the part of the image are those of the module. -/
theorem bijective_partPush (a : ℤ) :
    Function.Bijective fun f : partSource X m ⟶ ((singleFunctor _ 0).obj M)⟦a⟧ =>
      σ ≫ (pushforwardDModule g).mapDerivedCategory.map f ≫ (imageShiftIso g M a).hom := by
  have := (imageShiftIso g M a).homToEquiv.bijective.comp
    (hσ _ ((holonomicComplexes X).le_shift a _ (holonomicComplexes_single hM)).1.2
      (inPart_of_supported hZm fun i x hx => isZero_stalkAb_homology_shift (hsupp x hx) a i))
  convert this using 1
  funext f
  simp [Iso.homToEquiv]

set_option maxHeartbeats 800000 in
include hσ hZm hsupp in
/-- **Reaching passes along the closed immersion.** -/
theorem reaches_image_part {s i : ℕ} {a : ℤ} (ha : a + (m : ℤ) = s) (ha' : a + (n : ℤ) = i)
    (f : partSource X m ⟶ ((singleFunctor _ 0).obj M)⟦a⟧)
    (hreach : Reaches hZ.isLocallyClosed (partEquiv M ha f) (structureModuleOfDim X m))
    (hlow : ∀ r < s, Subsingleton (Ext ((extendByZero hZ.isLocallyClosed).obj
      (structureModuleOfDim X m)) (structureModuleOfDim X m) r)) :
    Reaches (g.left.isClosedEmbedding.isClosedMap _ hZ).isLocallyClosed
      (partEquiv ((pushforwardDModule g).obj M) ha'
        (σ ≫ (pushforwardDModule g).mapDerivedCategory.map f ≫ (imageShiftIso g M a).hom))
      (structureModuleOfDim Y n) := by
  obtain ⟨τ, hτ⟩ := exists_partTrace g σ hσ
  intro q r hqr
  let e : ℤ := (r : ℤ) - 2 * n
  let hZ' := g.left.isClosedEmbedding.isClosedMap _ hZ
  let U : X.left.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  let U' : Y.left.Opens := ⟨(g.left '' Z)ᶜ, hZ'.isOpen_compl⟩
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U' (differentialOperatorSheaf Y))) :=
    HasDerivedCategory.standard _
  have hP : HolonomicPreservation.{w} k := holonomicPreservation
  let X' : SmoothVariety k := ⟨X, ‹_›, inferInstance, inferInstance⟩
  obtain ⟨G₀, ε₀, -, hs₀, hε₀, -⟩ := exists_holonomic_supportedPart hP X' U
    ⟨(partTarget X m)⟦e⟧, (holonomicComplexes X).le_shift _ _
      (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X m _)⟩
  obtain ⟨hs', hε'⟩ := supportedPart_image g τ hτ hZm (U := U) rfl (U' := U') rfl e
    G₀.property hs₀ hε₀
  refine (surjective_partEquiv_iff hZ' (U := U') rfl hs' hε'
    (fun y hy => Semipurity.isZero_stalkAb_of_isZeroOn ((isZeroOn_pushforwardDModule_iff g M).2
      (LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx =>
        hsupp x fun h => (show g.left x ∈ (g.left '' Z)ᶜ from hx) ⟨x, h, rfl⟩))
          (V := U') hy) ha' hqr (by simp only [e]; omega) _).2 ?_
  have hx : Function.Surjective fun b : ((singleFunctor _ 0).obj M)⟦a⟧ ⟶ G₀.obj => f ≫ b := by
    by_cases hr : (s : ℤ) ≤ e + 2 * m
    · obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℕ, ((s + q₀ : ℕ) : ℤ) = e + 2 * m :=
        ⟨(e + 2 * m - s).toNat, by omega⟩
      exact (surjective_partEquiv_iff hZ (U := U) rfl hs₀ hε₀ hsupp ha rfl hq₀.symm f).1
        (hreach q₀ _ rfl)
    · have := subsingleton_hom_part hZ (U := U) rfl hs₀ hε₀
        fun r' hr' => hlow r' (by omega)
      exact fun d => ⟨0, Subsingleton.elim _ _⟩
  intro d
  obtain ⟨d₀, hd₀⟩ := (hσ G₀.obj G₀.property.1.2 (inPart_of_supported hZm fun j x hx =>
    isZero_stalkAb_homology_of_mem hs₀ j (show x ∈ U from hx))).2 d
  obtain ⟨b, rfl⟩ := hx d₀
  refine ⟨(imageShiftIso g M a).inv ≫ (pushforwardDModule g).mapDerivedCategory.map b, ?_⟩
  refine Eq.trans ?_ hd₀
  simp

end Image

end SatakeTheory

end
