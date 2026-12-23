import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearSmoothChart
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedParts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FieldSupport
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.ReachedPieces

/-!
# Crystals that vanish off an open and closed part

Crystals on a prestack in groupoids with disjoint pieces that reach its points are the families of
crystals on the pieces. So maps to or from a crystal that vanishes off an open and closed part are
the maps of crystals on this part.

## Main results

* `MainEquivalence.eq_of_pieces`: maps that agree on disjoint pieces.
* `MainEquivalence.bijective_hoPull_map_of_cutOut`: maps on an open and closed part.
* `MainEquivalence.isZero_hoPull_of_cutOut`: crystals that vanish off it.
-/

noncomputable section

universe w u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack
open LanglandsTheory.Kashiwara (CutOut)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace MainEquivalence

section Products

variable {ι : Type w} {Y : SSet.{w}} {Z : ι → SSet.{w}} (F : ∀ i, Y ⟶ Z i) [IsIso (Pi.lift F)]

/-- **Maps to a product** of quasicategories up to equivalence are determined by their values. -/
theorem eq_of_map_eq_piLift {C : SSet.{w}} [Quasicategory Y] [∀ i, Quasicategory (Z i)]
    [Quasicategory C] {D : C ⟶ Y} (hD : InfinityCat.IsEquivalence D) {P : ∀ i, C ⟶ Z i}
    (hP : ∀ i, D ≫ F i = P i) {M N : ((truncation 2).obj C).HomotopyCategory} {f g : M ⟶ N}
    (h : ∀ i, (mapHomotopyCategory ((truncation 2).map (P i))).map f =
      (mapHomotopyCategory ((truncation 2).map (P i))).map g) : f = g := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective M
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective N
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
  have : (mapHomotopyCategory ((truncation 2).map D)).IsEquivalence :=
    isEquivalence_hoFunctor_map hD
  refine (mapHomotopyCategory ((truncation 2).map D)).map_injective ?_
  change HomotopyCategory.homMk (e.map D).toTruncated =
    HomotopyCategory.homMk (e'.map D).toTruncated
  have s (i : ι) : Edge.CompStruct ((e.map D).map (F i)) (Edge.id _) ((e'.map D).map (F i)) :=
    ((TwoCells.nonempty_compStruct_iff _ _ _).2
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
        ((Category.comp_id _).trans (Operators.homMk_eq_of_edge_eq
          (congrArg (fun P => P.app _ e.edge) (hP i)).symm
            (congrArg (fun P => P.app _ e'.edge) (hP i)).symm (h i))))).some
  obtain ⟨t, ht⟩ := (bijective_app_piLift F 2).2 fun i => (s i).simplex
  have hδ (j : Fin 3) (i : ι) : (F i).app _ (Y.δ j t) = (Z i).δ j (s i).simplex :=
    (δ_naturality_apply (F i) j t).trans (congrArg _ (congrFun ht i))
  have T : Edge.CompStruct (e.map D) (Edge.id _) (e'.map D) := Edge.CompStruct.mk t
    ((bijective_app_piLift F 1).1 (funext fun i => (hδ 2 i).trans (s i).d₂))
    ((bijective_app_piLift F 1).1 (funext fun i => (hδ 0 i).trans ((s i).d₀.trans
      (σ_naturality_apply _ _ _).symm)))
    ((bijective_app_piLift F 1).1 (funext fun i => (hδ 1 i).trans (s i).d₁))
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    (Truncated.HomotopyCategory.homMk_id _).symm)).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨T⟩)

end Products

variable {k : Type u} [Field k] [CharZero k]

/-- **Maps of crystals agree** if they do on disjoint pieces that reach the points smooth
locally. -/
theorem eq_of_pieces {ι : Type (u + 1)} {X' : ι → ClassicalPrestack k} {X : ClassicalPrestack k}
    (F : ∀ i, (X' i).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (hff : ∀ i (z z' : (X' i).obj), IsReduced ((X' i).p.obj z') → Nontrivial ((X' i).p.obj z') →
      Function.Bijective ((F i).map : (z ⟶ z') → ((F i).obj z ⟶ (F i).obj z')))
    (hdisj : ∀ i j (z : (X' i).obj) (z' : (X' j).obj), IsReduced ((X' j).p.obj z') →
      Nontrivial ((X' j).p.obj z') → Nonempty ((F i).obj z ⟶ (F j).obj z') → i = j)
    (hcov : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (y : X.obj) (m : x ⟶ y), (∃ i z, Nonempty ((F i).obj z ⟶ y)) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {M N : StableHomotopy (isStableCategory_qcoh X.deRham)} {f g : M ⟶ N}
    (h : ∀ i, (hoPull (deRhamMap (F i))).map f = (hoPull (deRhamMap (F i))).map g) : f = g := by
  have := fun W : Prestack k => quasicategory_qcoh W
  have := isIso_piLift_dmodPullback_coproductι (X' := X')
  exact eq_of_map_eq_piLift (fun i => dmodPullback (coproductι (X' := X') i))
    (isEquivalence_dmodPullback_of_reached _ (bijective_coproductDesc_map F hff hdisj)
      fun x hx p =>
        let ⟨y, m, ⟨i, z, hz⟩, hm⟩ := hcov x hx p
        ⟨y, m, ⟨⟨i, z⟩, hz⟩, hm⟩)
    (fun i => (underlyingPullback_comp _ _).symm.trans
      (congrArg underlyingPullback (deRhamMap_coproductι_comp F i))) h

variable {P : ClassicalPrestack k} {S O : ObjectProperty P.obj}

omit [CharZero k] in
/-- Complementary cut-out parts are disjoint. -/
theorem false_of_cutOut (h : CutOut P {a | S a} {a | O a}) {a : P.obj} (ha : IsReduced (P.p.obj a))
    [Nontrivial (P.p.obj a)] (hS : S a) (hO : O a) : False := by
  obtain ⟨t, ht⟩ := h a ha
  refine bot_ne_top (Eq.trans (Ideal.span_eq_bot.2 ?_).symm ((ht a (𝟙 a) ha).2.1 hO))
  rintro _ ⟨x, hx, rfl⟩
  exact (ht a (𝟙 a) ha).1.1 hS x hx

omit [CharZero k] in
/-- **An open and closed part and its complement reach all points** smooth locally. -/
theorem exists_smooth_of_cutOut (h : CutOut P {a | S a} {a | O a})
    (h' : CutOut P {a | O a} {a | S a}) {x : P.obj} (hx : IsReduced (P.p.obj x))
    (p : PrimeSpectrum (P.p.obj x)) : ∃ (y : P.obj) (m : x ⟶ y), (S y ∨ O y) ∧
      (P.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom) := by
  obtain ⟨t, ht⟩ := h x hx
  obtain ⟨t', ht'⟩ := h' x hx
  obtain ⟨f, hf, hp⟩ : ∃ f, (f ∈ t ∨ f ∈ t') ∧ f ∉ p.asIdeal := by
    by_contra! hc
    have key {T : CommAlgCat.{u} k} (π : P.p.obj x ⟶ T) (hT : IsField T)
        (hπ : ∀ f ∈ p.asIdeal, π.hom f = 0) : False := by
      obtain ⟨c, φ, hφ⟩ := P.exists_lift x π
      obtain rfl : P.p.obj c = T := IsHomLift.codomain_eq P.p π φ
      rw [IsHomLift.eq_of_isHomLift P.p π φ] at hπ
      have := hT.isDomain
      exact false_of_cutOut h (a := c) inferInstance
        ((ht c φ inferInstance).1.2 fun f hf => hπ f (hc f (.inl hf)))
          ((ht' c φ inferInstance).1.2 fun f hf => hπ f (hc f (.inr hf)))
    exact key (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (P.p.obj x) p.asIdeal.ResidueField))
      (Field.toIsField _) fun f hf => Ideal.algebraMap_residueField_eq_zero.2 hf
  obtain ⟨y, m, hm⟩ := P.exists_isLocalization_away x f
  let := (P.p.map m).hom.toRingHom.toAlgebra
  have : IsLocalization.Away f (P.p.obj y) := hm
  have hy : IsReduced (P.p.obj y) := isReduced_localizationPreserves (.powers f) (P.p.obj y) hx
  have hu {s : Finset (P.p.obj x)} (hs : f ∈ s) :
      Ideal.span ((P.p.map m).hom '' (s : Set (P.p.obj x))) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨f, hs, rfl⟩)
      (IsLocalization.Away.algebraMap_isUnit (S := P.p.obj y) f)
  exact ⟨y, m, hf.symm.imp (fun hf => (ht' y m hy).2.2 (hu hf)) fun hf => (ht y m hy).2.2 (hu hf),
    Algebra.Smooth.of_isLocalization_Away (A := P.p.obj y) f,
    (PrimeSpectrum.localization_away_comap_range (P.p.obj y) f).symm.subset hp⟩

/-- **Maps of crystals are maps on an open and closed part** if only one map is there on the
complement. -/
theorem bijective_hoPull_map_of_cutOut {hS : ∀ {a b : P.obj}, (a ⟶ b) → S a → S b}
    {hO : ∀ {a b : P.obj}, (a ⟶ b) → O a → O b} (h : CutOut P {a | S a} {a | O a})
    (h' : CutOut P {a | O a} {a | S a}) {M N : StableHomotopy (isStableCategory_qcoh P.deRham)}
    (hMN : Nonempty (Unique ((hoPull (ClassicalPrestack.deRhamMap (restrictPointsι P O hO))).obj M ⟶
      (hoPull (ClassicalPrestack.deRhamMap (restrictPointsι P O hO))).obj N))) :
    Function.Bijective ((hoPull (ClassicalPrestack.deRhamMap (restrictPointsι P S hS))).map :
      (M ⟶ N) → _) := by
  let T : ULift.{u + 1} Bool → ObjectProperty P.obj := fun i => i.down.rec O S
  have hT : ∀ i {a b : P.obj}, (a ⟶ b) → T i a → T i b := by
    rintro ⟨_ | _⟩ a b f ha
    exacts [hO f ha, hS f ha]
  have hff (i) (z z' : (restrictPoints P (T i) (hT i)).obj) :
      Function.Bijective ((restrictPointsι P (T i) (hT i)).map : (z ⟶ z') → _) :=
    ⟨fun g g' e => (T i).hom_ext e, fun g => ⟨(T i).homMk g, rfl⟩⟩
  have hdisj : ∀ (i j) (z : (restrictPoints P (T i) (hT i)).obj)
      (z' : (restrictPoints P (T j) (hT j)).obj), IsReduced (P.p.obj z'.obj) →
        Nontrivial (P.p.obj z'.obj) → (z.obj ⟶ z'.obj) → i = j := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ z z' hr hn m
    exacts [rfl, (false_of_cutOut h hr z'.property (hO m z.property)).elim,
      (false_of_cutOut h hr (hS m z.property) z'.property).elim, rfl]
  have hcov (x : P.obj) (hx : IsReduced (P.p.obj x)) (p : PrimeSpectrum (P.p.obj x)) :
      ∃ (y : P.obj) (m : x ⟶ y), (∃ i z, Nonempty ((restrictPointsι P (T i) (hT i)).obj z ⟶ y)) ∧
        (P.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom) := by
    obtain ⟨y, m, hy | hy, hm⟩ := exists_smooth_of_cutOut h h' hx p
    exacts [⟨y, m, ⟨⟨true⟩, ⟨y, hy⟩, ⟨𝟙 y⟩⟩, hm⟩, ⟨y, m, ⟨⟨false⟩, ⟨y, hy⟩, ⟨𝟙 y⟩⟩, hm⟩]
  obtain ⟨hMN⟩ := hMN
  refine ⟨fun f g e => eq_of_pieces (fun i => restrictPointsι P (T i) (hT i))
    (fun i z z' _ _ => hff i z z') (fun i j z z' hr hn ⟨m⟩ => hdisj i j z z' hr hn m) hcov ?_,
    fun g => ?_⟩
  · rintro ⟨_ | _⟩
    exacts [hMN.instSubsingleton.elim _ _, e]
  · obtain ⟨f, hf⟩ := exists_map_eq_of_pieces (fun i => restrictPointsι P (T i) (hT i))
      (fun i z z' _ _ => hff i z z') (fun i j z z' hr hn ⟨m⟩ => hdisj i j z z' hr hn m) hcov
      (M := M) (N := N) (fun i => match i with
        | ⟨true⟩ => g
        | ⟨false⟩ => hMN.default)
    exact ⟨f, hf ⟨true⟩⟩

/-- **A crystal that vanishes off an open and closed part** at the points over fields is zero on the
complement. -/
theorem isZero_hoPull_of_cutOut {hS : ∀ {a b : P.obj}, (a ⟶ b) → S a → S b}
    {hO : ∀ {a b : P.obj}, (a ⟶ b) → O a → O b} (h : CutOut P {a | S a} {a | O a})
    (hP : IsSeenAtFields P) {A : StableHomotopy (isStableCategory_qcoh P.deRham)}
    (hA : ∀ q ∈ pointsOff (restrictPointsι P S hS), IsField (P.p.obj q) →
      VanishesAt (toSkeleton ((toSheafColours _).obj A)) q) :
    IsZero ((hoPull (ClassicalPrestack.deRhamMap (restrictPointsι P O hO))).obj A) := by
  have hA' := mem_zeroCrystals_pointsOff_of_fields (isEmbeddedPart_of_cutOut (hW := hS) h).1
    (isEmbeddedPart_of_cutOut (hW := hS) h).2 hP (M := A.as.as) (isZeroAtFields_iff_vanishesAt.2 hA)
  refine (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun y n =>
    (SatakeTheory.OneLabel.homologyVanishes_crystalPullback_iff (restrictPointsι P O hO) A y n).2
      (SatakeTheory.OneLabel.mem_zeroCrystals_iff.1 hA' _ ?_ n)
  refine (congrArg (· ∈ pointsOff _)
    (LanglandsTheory.classicalPointAt_dgPointsMap (restrictPointsι P O hO) y)).mpr ?_
  exact fun b hb => ⟨fun m => by
    have : IsDomain (P.p.obj b.obj) := hb.isDomain
    exact false_of_cutOut h (a := b.obj) inferInstance b.property
      (hO m (classicalPointAt y).property)⟩

end MainEquivalence

end
