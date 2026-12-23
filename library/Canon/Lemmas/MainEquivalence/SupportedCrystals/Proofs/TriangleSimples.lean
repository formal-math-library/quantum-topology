import Canon.Lemmas.MainEquivalence.Centre.Proofs.CentreShift
import Canon.Lemmas.MainEquivalence.Isogeny.FieldLabels
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.MonoidalComparison
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds
import Canon.Lemmas.SatakeTheory.Existence.Strata.DiscreteObjects
import Canon.Lemmas.SatakeTheory.Existence.Values.Rational.Proofs.SimpleValues
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PureTransfer

/-!
# Simple perverse crystals on the affine Grassmannian

A map between perverse crystals that is injective on maps from perverse crystals has a fibre without
maps from perverse crystals.  On the affine Grassmannian at a point, for crystals that the change of
sign of roots negates, such a fibre has the bound `-1` at smooth charts.  So a perverse crystal is
simple when each map to it from a perverse crystal, not zero, whose fibre has this bound is an
isomorphism.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Baumann and Riche, Notes on the geometric Satake equivalence, arXiv:1703.07288, Section
4.1, Definition 4.1.

## Main results

* `MainEquivalence.negatedCrystals_of_distTriang`: fibres of maps between negated crystals.
* `MainEquivalence.hasChartBound_of_subsingleton`: bounds on the affine Grassmannian.
* `MainEquivalence.isSimplePerverse_of_distTriang`: simple perverse crystals.
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement AlgebraicGeometry ClassicalLanglands
  HopfAlgebra DerivedCategory SatakeTheory LanglandsTheory
open DerivedGeometry.ClassicalPrestack (dmodPullback)

namespace MainEquivalence

section Negated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {c : CatCenter C}

/-- Maps to the first object of a triangle that become zero in the second come from the third. -/
theorem exists_fibre_lifts {T : Triangle C} (hT : T ∈ distTriang C) :
    ∃ δ : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁, ∀ {Y : C} (x : Y ⟶ T.obj₁), x ≫ T.mor₁ = 0 →
      ∃ g, x = g ≫ δ :=
  ⟨T.invRotate.mor₁, fun x hx => Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) x hx⟩

/-- **Fibres of maps between negated objects are negated.** -/
theorem app_eq_neg_id_of_distTriang (hc : c * c = 1)
    (hs : ∀ Y : C, (shiftFunctor C (-1 : ℤ)).map (c.app Y) = c.app (Y⟦(-1 : ℤ)⟧)) {T : Triangle C}
    (hT : T ∈ distTriang C) (h₂ : c.app T.obj₂ = -𝟙 _) (h₃ : c.app T.obj₃ = -𝟙 _)
    [IsIso (𝟙 T.obj₁ + 𝟙 T.obj₁)] : c.app T.obj₁ = -𝟙 _ := by
  obtain ⟨δ, hδ⟩ := exists_fibre_lifts hT
  have hθ : (c.app T.obj₁ + 𝟙 _) ≫ T.mor₁ = 0 := by
    have h : c.app T.obj₁ ≫ T.mor₁ = T.mor₁ ≫ c.app T.obj₂ := (c.naturality T.mor₁).symm
    rw [Preadditive.add_comp, h, h₂, Preadditive.comp_neg, Category.comp_id, Category.id_comp,
      neg_add_cancel]
  obtain ⟨g, hg⟩ := hδ _ hθ
  have h₁ : δ ≫ (c.app T.obj₁ + 𝟙 _) = 0 := by
    have h : δ ≫ c.app T.obj₁ = c.app (T.obj₃⟦(-1 : ℤ)⟧) ≫ δ := c.naturality δ
    rw [Preadditive.comp_add, h, ← hs, h₃, Functor.map_neg, CategoryTheory.Functor.map_id,
      Preadditive.neg_comp, Category.comp_id, Category.id_comp, neg_add_cancel]
  have h₄ : c.app T.obj₁ ≫ c.app T.obj₁ = 𝟙 _ :=
    (CatCenter.mul_app _ _ _).symm.trans (congrArg (fun z : CatCenter C => z.app T.obj₁) hc)
  have h₅ : (c.app T.obj₁ + 𝟙 _) ≫ (c.app T.obj₁ + 𝟙 _) = 0 := by
    nth_rw 1 [hg]
    rw [Category.assoc, h₁, comp_zero]
  have h₆ : (c.app T.obj₁ + 𝟙 _) ≫ (𝟙 T.obj₁ + 𝟙 T.obj₁) = 0 := by
    rw [← h₅]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.comp_id, Category.id_comp, h₄]
    abel
  exact eq_neg_of_add_eq_zero_left ((cancel_mono (𝟙 T.obj₁ + 𝟙 T.obj₁)).1
    (h₆.trans zero_comp.symm))

end Negated

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}

section Window

variable [IsAlgClosed k] {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
  {Q : Type*} [Category* Q] {c : CatCenter (HoCrystals P)} (hc : c * c = 1)
  {S : ObjectProperty (HoCrystals P)} {U : HoCrystals P ⥤ Q} {Z : ObjectProperty A}
  {V : DerivedCategory A ⥤ Q} {d : ℤ} (h : IsCrystalWindow c S U Z V d)

include hc h in
/-- The complex at a window of a negated crystal of bound zero without maps from perverse crystals
has no cohomology in the degree of the window. -/
theorem isGE_of_subsingleton {G : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (hG : negatedCrystals c (hoObj G)) (hb : HasChartBound P 0 G)
    (hN : ∀ N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌, IsPerverse P N →
      Subsingleton (hoObj N ⟶ hoObj G)) {K : DerivedCategory A} (hK : withCohomology Z K)
    (e : U.obj (hoObj G) ≅ V.obj K) : K.IsGE (d + 1) := by
  have hKd : K.IsGE d := sub_zero d ▸ h.isGE hG hK e hb
  obtain ⟨H, τ, ⟨i⟩, hτ⟩ := exists_lowestCohomology K d
  have hH : Z H := h.of_mono i.hom (hK d)
  obtain ⟨N, hNS, ⟨eN⟩⟩ := h.exists_source (h.withCohomology_singleFunctor hH)
  obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  have := hN N (h.isPerverse hc hNS hH eN)
  obtain ⟨a, ha⟩ := (h.bijective_source hNS hG).2 (eN.hom ≫ V.map τ ≫ e.inv)
  obtain ⟨b, hb'⟩ := (h.bijective_source hNS hG).2 (eN.hom ≫ V.map 0 ≫ e.inv)
  rw [Subsingleton.elim a b, hb', cancel_epi, cancel_mono] at ha
  have h₀ : τ = 0 := ((h.bijective_window (h.withCohomology_singleFunctor hH)).1 ha).symm
  have h₁ : IsZero H := (IsZero.iff_id_eq_zero H).2 ((singleFunctor A d).map_injective
    ((hτ _ (by rw [h₀, comp_zero])).trans (Functor.map_zero _ _ _).symm))
  refine (isGE_iff _ _).2 fun n hn => ?_
  obtain rfl | hn := eq_or_lt_of_le (Int.lt_add_one_iff.1 hn)
  · exact h₁.of_iso i.symm
  · exact (isGE_iff K d).1 hKd n hn

end Window

section Windows

variable [IsAlgClosed k] {P' : ClassicalPrestack k} {Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory}
  (hΦ : LiftsSmoothLocally Φ)
  (hfin : ∀ a : P'.obj, HasFiniteRationalFibres P' a → HasFiniteRationalFibres P (Φ.obj a))
  {ι : Type*} {β' : P'.baseCenter} {V : ι → SchemeWindow P' β'} (hV : AreExhausting V)
  [∀ i, HasDerivedCategory.{w} (DModule (V i).scheme.obj)]
  {E : ∀ i, DerivedCategory (DModule (V i).scheme.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack (V i).scheme.obj)}
  (hE : ∀ i, IsCrystalComparison (V i).scheme (E i))
  [Quasicategory (QCoh P'.deRham : SSet.{u + 1})] [Quasicategory (QCoh P.deRham : SSet.{u + 1})]

include hΦ hfin hV hE in
/-- **Bounds are seen by maps from perverse crystals**, for negated crystals on a prestack with an
exhausting family of windows in smooth schemes. -/
theorem hasChartBound_of_schemeWindows (hequiv : InfinityCat.IsEquivalence (dmodPullback Φ))
    {β : P.baseCenter} (hβ : β * β = 1) (hβ' : β' * β' = 1)
    (hcentre : ∀ a, Φ.map (β'.1.app a) = β.1.app (Φ.obj a))
    {G : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hG : negatedCrystals (P.hoCentre β) (hoObj G))
    (hb : HasChartBound P 0 G) (hN : ∀ N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌, IsPerverse P N →
      Subsingleton (hoObj N ⟶ hoObj G)) : HasChartBound P (-1) G := by
  have hneg (M) : negatedCrystals (P.hoCentre β) M ↔
      negatedCrystals (P'.hoCentre β') ((hoPullback Φ).obj M) :=
    ⟨negatedCrystals_hoPullback Φ hcentre, negatedCrystals_of_hoPullback Φ hcentre (by
      have := isEquivalence_hoFunctor_map hequiv
      exact (hoPullback Φ).map_injective)⟩
  have hc : P.hoCentre β * P.hoCentre β = 1 := by rw [← map_mul, hβ, map_one]
  rw [← hΦ.hasChartBound_pullback_iff hfin]
  refine hV.hasChartBound fun i => ?_
  have := isClosedUnderIsomorphisms_negatedCrystalsOff (P'.hoCentre β') (V i).off
  have hw := ((V i).isCrystalWindow (hE i) hβ').of_pullback hΦ hfin hequiv hneg
  obtain ⟨K, hK, ⟨e⟩⟩ := hw.exists_window hG
  refine ((V i).hasChartBound_source_iff (hE i) hK e (-1)).2 ?_
  rw [sub_neg_eq_add]
  exact isGE_of_subsingleton hc hw hG hb hN hK e

end Windows

section Fibres

variable {T : Triangle (StableHomotopy (isStableCategory_qcoh P.deRham))} (hT : T ∈ distTriang _)

include hT

/-- The fibre of a map of crystals of bound zero has this bound. -/
theorem hasChartBound_fibre [IsAlgClosed k] (h₂ : HasChartBound P 0 T.obj₂.as.as)
    (h₃ : HasChartBound P 0 T.obj₃.as.as) : HasChartBound P 0 T.obj₁.as.as :=
  chartBounded.of_triangle (inv_rot_of_distTriang _ hT)
    (((chartBounded.shift_iff (s := 0) (A := T.obj₃) (-1)).2 h₃).mono (by norm_num)) h₂

/-- The fibre of a monomorphism of perverse crystals has no maps from perverse crystals. -/
theorem subsingleton_hom_fibre [IsAlgClosed k] (h₃ : HasChartBound P 0 T.obj₃.as.as)
    {N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hN : IsPerverse P N)
    (hf : Function.Injective fun g : StableHomotopy.mk _ N ⟶ T.obj₂ => g ≫ T.mor₂) :
    Subsingleton (StableHomotopy.mk _ N ⟶ T.obj₁) := by
  have hst := isStableCategory_qcoh P.deRham
  let w := (T.obj₃⟦(-1 : ℤ)⟧).as.as
  have hb : HasChartBound P (-1) w :=
    ((chartBounded.shift_iff (s := 0) (A := T.obj₃) (-1)).2 h₃).mono (by norm_num)
  obtain ⟨y, hy⟩ := exists_isSuspension hst w
  have hw : Subsingleton (StableHomotopy.mk hst N ⟶ T.obj₃⟦(-1 : ℤ)⟧) :=
    hN.1 y ((mem_perverseCoconnective_iff_hasChartBound P y).2
      ((hasChartBound_iff_of_isSuspension (s := -1) hy).2 hb)) w hy
  obtain ⟨δ, hδ⟩ := exists_fibre_lifts hT
  have key (x : StableHomotopy.mk _ N ⟶ T.obj₁) : x = 0 := by
    have hx : x ≫ T.mor₁ = 0 := hf (by
      change (x ≫ T.mor₁) ≫ T.mor₂ = 0 ≫ T.mor₂
      rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero, zero_comp])
    obtain ⟨y, rfl⟩ := hδ x hx
    exact (congrArg (· ≫ δ) (hw.elim y 0)).trans zero_comp
  exact ⟨fun x y => (key x).trans (key y).symm⟩

end Fibres

attribute [local instance] preadditiveCrystals in
/-- **Fibres of maps between negated crystals are negated.** -/
theorem negatedCrystals_of_distTriang {β : P.baseCenter} (hβ : β * β = 1)
    [Quasicategory (QCoh P.deRham : SSet.{u + 1})]
    {T : Triangle (StableHomotopy (isStableCategory_qcoh P.deRham))} (hT : T ∈ distTriang _)
    (h₂ : negatedCrystals (P.hoCentre β) T.obj₂) (h₃ : negatedCrystals (P.hoCentre β) T.obj₃) :
    negatedCrystals (P.hoCentre β) T.obj₁ := by
  have hst := isStableCategory_qcoh P.deRham
  let c : CatCenter (StableHomotopy hst) := P.hoCentre β
  have : IsIso (𝟙 T.obj₁ + 𝟙 T.obj₁) := isIso_id_add_id P.deRham T.obj₁
  have hc : c * c = 1 := (map_mul P.hoCentre β β).symm.trans
    ((congrArg _ hβ).trans (map_one P.hoCentre))
  exact app_eq_neg_id_of_distTriang hc (fun Y => MonoidAction.shift_map_toCatCenter _
    P.lift_basePoint_centreAction hst β (-1) Y) hT h₂ h₃

section Simple

variable [IsAlgClosed k] {β : P.baseCenter} (hβ : β * β = 1)
  [Quasicategory (QCoh P.deRham : SSet.{u + 1})]
  (hexh : ∀ G : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌, negatedCrystals (P.hoCentre β) (hoObj G) →
    HasChartBound P 0 G → (∀ N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌, IsPerverse P N →
      Subsingleton (hoObj N ⟶ hoObj G)) → HasChartBound P (-1) G)
  {L : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hL : IsPerverse P L) (hL₀ : ¬ IsZero (hoObj L))
  (hn : negatedCrystals (P.hoCentre β) (hoObj L))

include hβ hexh hL hL₀ hn in
/-- **Simple perverse crystals**: each map from a perverse crystal, not zero, whose fibre has the
bound `-1` is an isomorphism. -/
theorem isSimplePerverse_of_forall_isIso
    (h : ∀ T ∈ (distTriang (StableHomotopy (isStableCategory_qcoh P.deRham))),
      HasChartBound P (-1) T.obj₁.as.as → IsPerverse P T.obj₂.as.as → ¬ IsZero T.obj₂ →
        T.obj₃ = hoObj L → IsIso T.mor₂) : IsSimplePerverse P L := by
  have hst := isStableCategory_qcoh P.deRham
  have hb (N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) (hN : IsPerverse P N) :=
    (mem_perverseCoconnective_iff_hasChartBound P N).1 hN.2
  refine ⟨hL, fun m hm f hf => ⟨fun _ hz => hL₀ ((isZero_hoObj hz).of_iso (asIso f).symm),
    fun hz => ?_⟩⟩
  have hmn := negatedCrystals_of_injective hn (hf m hm)
  obtain ⟨A, a, δ, hT⟩ := distinguished_cocone_triangle₁
    (show StableHomotopy.mk hst m ⟶ StableHomotopy.mk hst L from f)
  have h₂ : HasChartBound P 0 (StableHomotopy.mk hst m).as.as := hb m hm
  have h₃ : HasChartBound P 0 (StableHomotopy.mk hst L).as.as := hb L hL
  have h₁ := hasChartBound_fibre hT h₂ h₃
  have hA := negatedCrystals_of_distTriang hβ hT hmn hn
  obtain ⟨o, ho⟩ := hst.exists_zero
  exact h _ hT (hexh A.as.as hA h₁ fun N hN => subsingleton_hom_fibre hT h₃ hN (hf N hN)) hm
    (fun h₀ => hz (isZeroVertex_of_iso ((isZero_hoObj ho).iso h₀) ho)) rfl

end Simple

section Grassmannian

variable {H Λ : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (B : BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : testScheme (CommAlgCat.of k k) ⟶ X)

include hH B in
/-- **Bounds on the affine Grassmannian** are seen by maps from perverse crystals. -/
theorem hasChartBound_of_subsingleton
    {G : (QCoh (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌}
    (hn : negatedCrystals ((grassmannianGerbeAt (H := H) x).hoCentre (pointSign x)) (hoObj G))
    (hb : HasChartBound _ 0 G) (hN : ∀ N : (QCoh (grassmannianGerbeAt (H := H) x).deRham :
      SSet.{u + 1}) _⦋0⦌, IsPerverse _ N → Subsingleton (hoObj N ⟶ hoObj G)) :
    HasChartBound _ (-1) G := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  have : Algebra.Smooth k H := hH.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨θ⟩ := nonempty_canonicalSquareRoot X
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F⟩ := nonempty_adjointForm hH
  obtain ⟨E, hE, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨σ, hσ⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨t, ht⟩ := LoopFamilies.exists_uniformizer (PointFibre.ratPoint x)
  let V (i : {N // 0 ≤ N}) := pointWindow hH B 𝒜 F ht hσ i.1
  have hV : AreExhausting V := areExhausting_pointWindow hH B 𝒜 F ht hσ 0
  exact hasChartBound_of_schemeWindows (liftsSmoothLocally_chartedPointsι hH 𝒜 F x)
    (fun a => hasFiniteRationalFibres_chartedPointsι hH 𝒜 F x (a := a)) hV (fun i => hE _)
    (isEquivalence_chartedFibre hH) (pointSign_mul_self x) ((map_mul _ _ _).symm.trans
      ((congrArg _ (pointSign_mul_self x)).trans (map_one _))) (fun _ => rfl) hn hb hN

include hH B in
/-- **Simple perverse crystals on the affine Grassmannian**: a perverse crystal is simple when each
map to it from a perverse crystal, not zero, whose fibre has the bound `-1` is an isomorphism. -/
theorem isSimplePerverse_of_distTriang
    {L : (QCoh (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌} (hL : IsPerverse _ L)
    (hL₀ : ¬ IsZero (hoObj L))
    (hn : negatedCrystals ((grassmannianGerbeAt (H := H) x).hoCentre (pointSign x)) (hoObj L))
    (h : ∀ T ∈ (distTriang (StableHomotopy (isStableCategory_qcoh
        (grassmannianGerbeAt (H := H) x).deRham))), HasChartBound _ (-1) T.obj₁.as.as →
      IsPerverse _ T.obj₂.as.as → ¬ IsZero T.obj₂ → T.obj₃ = hoObj L → IsIso T.mor₂) :
    IsSimplePerverse _ L := by
  have := Prestack.quasicategory_qcoh (grassmannianGerbeAt (H := H) x).deRham
  exact isSimplePerverse_of_forall_isIso (pointSign_mul_self x)
    (fun G => hasChartBound_of_subsingleton hH B x) hL hL₀ hn h

end Grassmannian

end MainEquivalence
