import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekAssembly

/-!
# Shriek images along an atlas from those on its charts

Let smooth charts `a` reach every point of a prestack in groupoids and have smooth coproducts with
the points of a class, and let `a₀` be a point of the class with scheme `Y`.  If on each single
chart a crystal on `Y` has a universal arrow to pullback, kept by all smooth changes of base, then
it has one to pullback from the prestack: a tuple of charts is a smooth change of base of its first
member.  Only points that are smooth over the prestack are used, as for induced D-modules, which
have no shriek image along a map that is not smooth.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Frame.HasStableShriek`: a shriek image on a point, kept by smooth
  changes of base;
* `SatakeTheory.CoarseFunctor.Frame.HasStableShriek.of_smooth`: it passes along smooth maps;
* `SatakeTheory.CoarseFunctor.Frame.exists_isUniversalArrow_pointFunctor`: a universal arrow to
  restriction from the prestack to a point, from those on the charts.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry
open InfinityCat InfinityCat.MarkedPair InfinityCat.replacement
open LanglandsStatement (schemeDeRham)
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemeDeRhamPrestackMap)
open DerivedGeometry.Prestack (QCoh dgPoints underlyingPullback sheafSections)

namespace SatakeTheory.CoarseFunctor.Frame

section Keep

variable {C D C' D' C'' D'' : SSet.{u}} {G : D ⟶ C} {G' : D' ⟶ C'} {G'' : D'' ⟶ C''} {w : C ⟶ C'}
  {z : D ⟶ D'} {w' : C' ⟶ C''} {z' : D' ⟶ D''} {c : C _⦋0⦌}

/-- A square that keeps universal arrows carries their existence. -/
theorem exists_isUniversalArrow_of_keeps (hkeep : KeepsUniversalArrows G G' w z c)
    (h : G ≫ w = z ≫ G') (hex : ∃ (d : D _⦋0⦌) (a : Edge c (G.app _ d)), IsUniversalArrow G a) :
    ∃ (d : D' _⦋0⦌) (a : Edge (w.app _ c) (G'.app _ d)), IsUniversalArrow G' a := by
  obtain ⟨d, a, ha⟩ := hex
  exact ⟨_, carriedEdge h a, hkeep d a (carriedEdge h a) rfl ha⟩

variable [Quasicategory C'] [Quasicategory D'] [Quasicategory C''] [Quasicategory D'']

/-- If a square and a composite with it keep universal arrows out of `c`, which has one, so does
the second square out of the image of `c`. -/
theorem keepsUniversalArrows_of_comp (hkeep : KeepsUniversalArrows G G' w z c)
    (h : G ≫ w = z ≫ G') (h' : G' ≫ w' = z' ≫ G'')
    (hcomp : KeepsUniversalArrows G G'' (w ≫ w') (z ≫ z') c)
    (hex : ∃ (d : D _⦋0⦌) (a : Edge c (G.app _ d)), IsUniversalArrow G a) :
    KeepsUniversalArrows G' G'' w' z' (w.app _ c) := by
  obtain ⟨d, a, ha⟩ := hex
  exact keepsUniversalArrows_of_exists h' (hkeep d a (carriedEdge h a) rfl ha)
    (e' := carriedEdge h' (carriedEdge h a)) rfl
    (hcomp d a (carriedEdge h' (carriedEdge h a)) rfl ha)

end Keep

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k) {a₀ : X.obj}
  {Y : Over (Spec (CommRingCat.of k))}
  (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj a₀)) ⟶ Y)
  (M : (QCoh (schemeDeRham Y) : SSet.{u + 1}) _⦋0⦌)

/-- The crystal has a shriek image on the point `b`, kept by smooth changes of base: on every
coproduct of `a₀` and `b` it has a universal arrow to pullback from `b`, and smooth maps out of `b`
keep universal arrows. -/
def HasStableShriek (b : X.obj) : Prop :=
  ∀ ⦃c : X.obj⦄ (m₀ : a₀ ⟶ c) (m₁ : b ⟶ c),
    (∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : b ⟶ y), ∃! t : c ⟶ y, m₀ ≫ t = f₀ ∧ m₁ ≫ t = f₁) →
    (∃ (B : (QCoh (schemeDeRham (pointSpec b)) : SSet.{u + 1}) _⦋0⦌)
      (u : Edge (pointCrystal X e M m₀) ((underlyingPullback (pointMap m₁)).app _ B)),
      IsUniversalArrow (underlyingPullback (pointMap m₁)) u) ∧
    ∀ ⦃b' c' : X.obj⦄ (m₀' : a₀ ⟶ c') (m₁' : b' ⟶ c') (t : b ⟶ b') (t₀ : c ⟶ c'),
      (∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : b' ⟶ y),
        ∃! s : c' ⟶ y, m₀' ≫ s = f₀ ∧ m₁' ≫ s = f₁) →
      m₀ ≫ t₀ = m₀' → m₁ ≫ t₀ = t ≫ m₁' → smoothPointMaps X t →
      KeepsUniversalArrows (underlyingPullback (pointMap m₁)) (underlyingPullback (pointMap m₁'))
        (underlyingPullback (pointMap t₀)) (underlyingPullback (pointMap t))
        (pointCrystal X e M m₀)

section Stable

variable {X e M}

/-- The crystal on a point is pulled back along maps of points. -/
theorem pointCrystal_comp {c c' : X.obj} (m₀ : a₀ ⟶ c) (t₀ : c ⟶ c') :
    (underlyingPullback (pointMap t₀)).app _ (pointCrystal X e M m₀) =
      pointCrystal X e M (m₀ ≫ t₀) := by
  have h : schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map (X.p.map (m₀ ≫ t₀)).op ≫ e) =
      pointMap t₀ ≫ schemeDeRhamPrestackMap
        ((algSpec (CommRingCat.of k)).map (X.p.map m₀).op ≫ e) := by
    have hcomp {P Q R : CommAlgCat.{u} k ⥤ Type u} (α : P ⟶ Q) (β : Q ⟶ R) :
        deRhamMap (ofFunctorMap (α ≫ β)) =
          deRhamMap (ofFunctorMap α) ≫ deRhamMap (ofFunctorMap β) := rfl
    refine (congrArg (fun f => deRhamMap (ofFunctorMap f)) ((congrArg (Scheme.schemePoints _).map (?_ :
      (algSpec (CommRingCat.of k)).map (X.p.map (m₀ ≫ t₀)).op ≫ e =
        (algSpec (CommRingCat.of k)).map (X.p.map t₀).op ≫
          (algSpec (CommRingCat.of k)).map (X.p.map m₀).op ≫ e)).trans
            (Functor.map_comp _ _ _))).trans (hcomp _ _)
    rw [X.p.map_comp, op_comp, Functor.map_comp, Category.assoc]
  have h' := (congrArg underlyingPullback h).trans (Prestack.underlyingPullback_comp _ _)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) M :).symm

/-- Pullback along composites of points. -/
theorem underlyingPullback_pointMap_comp {b c d : X.obj} (m : b ⟶ c) (t : c ⟶ d) :
    underlyingPullback (pointMap (m ≫ t)) =
      underlyingPullback (pointMap m) ≫ underlyingPullback (pointMap t) :=
  (congrArg underlyingPullback (pointMap_comp m t)).trans (Prestack.underlyingPullback_comp _ _)

/-- Squares of points give squares of pullbacks. -/
theorem underlyingPullback_pointMap_square {b c b' c' : X.obj} {m₁ : b ⟶ c} {m₁' : b' ⟶ c'}
    {t : b ⟶ b'} {t₀ : c ⟶ c'} (h : m₁ ≫ t₀ = t ≫ m₁') :
    underlyingPullback (pointMap m₁) ≫ underlyingPullback (pointMap t₀) =
      underlyingPullback (pointMap t) ≫ underlyingPullback (pointMap m₁') :=
  (underlyingPullback_pointMap_comp m₁ t₀).symm.trans
    ((congrArg (fun m => underlyingPullback (pointMap m)) h).trans
      (underlyingPullback_pointMap_comp t m₁'))

/-- **Stable shriek images pass along smooth maps of points**, by change of base. -/
theorem HasStableShriek.of_smooth {b b' : X.obj} (h : HasStableShriek X e M b)
    (hb : ∃ (c : X.obj) (m₀ : a₀ ⟶ c) (m₁ : b ⟶ c),
      ∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : b ⟶ y), ∃! t : c ⟶ y, m₀ ≫ t = f₀ ∧ m₁ ≫ t = f₁)
    (t : b ⟶ b') (ht : smoothPointMaps X t) : HasStableShriek X e M b' := by
  obtain ⟨c, m₀, m₁, hc⟩ := hb
  obtain ⟨hex, hkeep⟩ := h m₀ m₁ hc
  have := fun W : Prestack k => (Prestack.isStableCategory_qcoh W).quasicategory
  have hW := (isMultiplicative_smoothPointMaps X).1
  intro c' m₀' m₁' hc'
  obtain ⟨t₀, ⟨h₀, h₁⟩, -⟩ := hc m₀' (t ≫ m₁')
  have h₀' := pointCrystal_comp (e := e) (M := M) m₀ t₀
  rw [h₀] at h₀'
  rw [← h₀']
  have key := hkeep m₀' m₁' t t₀ hc' h₀ h₁ ht
  refine ⟨exists_isUniversalArrow_of_keeps key (underlyingPullback_pointMap_square h₁) hex,
    fun b'' c'' m₀'' m₁'' s s₀ hc'' hs₀ hs₁ hs => ?_⟩
  refine keepsUniversalArrows_of_comp key (underlyingPullback_pointMap_square h₁)
    (underlyingPullback_pointMap_square hs₁) ?_ hex
  rw [← underlyingPullback_pointMap_comp, ← underlyingPullback_pointMap_comp]
  exact hkeep m₀'' m₁'' (t ≫ s) (t₀ ≫ s₀) hc'' (by rw [← Category.assoc, h₀, hs₀])
    (by rw [← Category.assoc, h₁, Category.assoc, hs₁, Category.assoc]) (hW.comp_mem t s ht hs)

end Stable

variable {Λ : Type (u + 1)} (a : Λ → X.obj) (P : ObjectProperty X.obj)
  (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
  (hP : ∀ i, P (a i)) (hP₀ : P a₀)
  (hpair : ∀ (i : Λ) (b : X.obj), P b → ∃ (c : X.obj) (m : a i ⟶ c) (n : b ⟶ c), P c ∧
    smoothPointMaps X n ∧
      ∀ {y : X.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  (hshriek : ∀ i, HasStableShriek X e M (a i))

include hP hP₀ hpair hshriek in
/-- The coproduct of a tuple of charts has stable shriek images. -/
theorem hasStableShriek_tuple {n : ℕ} (l : Fin (n + 1) → Λ) {b : X.obj}
    {ι : ∀ p, a (l p) ⟶ b}
    (hι : ∀ {y : X.obj} (f : ∀ p, a (l p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p) :
    HasStableShriek X e M b := by
  obtain ⟨_, _⟩ := isMultiplicative_smoothPointMaps X
  obtain ⟨c, m₁, m₀, -, -, hc⟩ := hpair (l 0) a₀ hP₀
  refine (hshriek (l 0)).of_smooth ⟨c, m₀, m₁, fun f₀ f₁ => ?_⟩ (ι 0) ?_
  · obtain ⟨t, ht, ht'⟩ := hc f₁ f₀
    exact ⟨t, ht.symm, fun s hs => ht' s hs.symm⟩
  · exact property_of_injective a P (smoothPointMaps X) hpair (l := l) (m := 0)
      (g := fun _ => (0 : Fin (n + 1)))
      (fun p q _ => (Fin.fin_one_eq_zero p).trans (Fin.fin_one_eq_zero q).symm) (hP (l 0))
      (ι' := fun _ => 𝟙 (a (l 0))) (fun f => ⟨f 0, fun p => by
        obtain rfl := Fin.fin_one_eq_zero p
        exact Category.id_comp _, fun t ht => (Category.id_comp t).symm.trans (ht 0)⟩) hι
      fun _ => Category.id_comp _

include hP hP₀ hpair hshriek in
/-- Every level has a universal arrow. -/
theorem exists_isUniversalArrow_levels (l : LabelledSimplex Λ) :
    ∃ (x : _) (u : Edge (levelSection X a e M l) ((levelRestriction X a l).app _ x)),
      IsUniversalArrow (levelRestriction X a (a₀ := a₀) l) u := by
  have := (isMultiplicative_smoothPointMaps X).1
  obtain ⟨b, ι, -, hι⟩ := exists_coproduct_tuple a P (smoothPointMaps X) hpair hP l.label
  obtain ⟨c, m₀, m₁, -, hc⟩ := exists_coproduct_adjoin a P (smoothPointMaps X) hpair hP₀ hι
  exact exists_isUniversalArrow_level X a e M hι hc
    (hasStableShriek_tuple X e M a P hP hP₀ hpair hshriek l.label hι m₀ m₁ hc).1

include hP hP₀ hpair hshriek in
/-- Injective maps of tuples are smooth changes of base, and keep universal arrows. -/
theorem keepsUniversalArrows_of_injective {i j : LabelledSimplex Λ} (g : i ⟶ j)
    (hg : Function.Injective (AsSmall.down.map g.1).toOrderHom) :
    KeepsUniversalArrows (levelRestriction X a i) (levelRestriction X a j)
      (levelChange₀ X a a₀ g) (levelChange X a g) (levelSection X a e M i) := by
  let W : MorphismProperty X.obj := smoothPointMaps X
  obtain ⟨_, _⟩ : W.IsMultiplicative ∧ W.RespectsIso := isMultiplicative_smoothPointMaps X
  obtain ⟨bi, ιi, hbi, hιi⟩ := exists_coproduct_tuple a P W hpair hP i.label
  obtain ⟨bj, ιj, -, hιj⟩ := exists_coproduct_tuple a P W hpair hP j.label
  obtain ⟨ci, n₀, n₁, -, hci⟩ := exists_coproduct_adjoin a P W hpair hP₀ hιi
  obtain ⟨cj, m₀, m₁, -, hcj⟩ := exists_coproduct_adjoin a P W hpair hP₀ hιj
  let φ := (AsSmall.down.map g.1).toOrderHom
  obtain ⟨t, ht, -⟩ := hιi fun p => eqToHom (congrArg a (g.2 p).symm) ≫ ιj (φ p)
  obtain ⟨t₀, ⟨h₀, h₁⟩, -⟩ := hci m₀ (t ≫ m₁)
  have hW : W t := by
    refine property_of_injective a P W hpair (l := j.label) hg hbi
      (ι' := fun p => eqToHom (congrArg a (g.2 p)) ≫ ιi p) ?_ hιj fun p => ?_
    · intro z ψ
      obtain ⟨s, hs, hs'⟩ := hιi fun p => eqToHom (congrArg a (g.2 p).symm) ≫ ψ p
      exact ⟨s, fun p => by simp [hs p], fun s' h => hs' s' fun p => by simp [← h p]⟩
    · simp [ht p, φ]
  obtain ⟨hex, hkeep⟩ :=
    hasStableShriek_tuple X e M a P hP hP₀ hpair hshriek i.label hιi n₀ n₁ hci
  exact keepsUniversalArrows_level_of_pointMap X a e M hιj hcj hιi hci ht h₀ h₁
    (hkeep m₀ m₁ t t₀ hcj h₀ h₁ hW) hex

include hP hP₀ hpair hshriek in
/-- **The universal arrows on the levels are kept by all maps of tuples.** -/
theorem keepsUniversalArrows_levels {i j : LabelledSimplex Λ} (g : i ⟶ j) :
    KeepsUniversalArrows (levelRestriction X a i) (levelRestriction X a j)
      (levelChange₀ X a a₀ g) (levelChange X a g) (levelSection X a e M i) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  -- a surjection, which has a section, followed by an injection
  let φ : AsSmall.down.obj i.obj ⟶ AsSmall.down.obj j.obj := AsSmall.down.map g.1
  let l : LabelledSimplex Λ :=
    ⟨AsSmall.up.obj (image φ), fun p => j.label ((image.ι φ).toOrderHom p)⟩
  have hfac : ∀ p, (image.ι φ).toOrderHom ((factorThruImage φ).toOrderHom p) = φ.toOrderHom p :=
    fun p => congrArg (fun f => f.toOrderHom p) (image.fac φ)
  let g₁ : i ⟶ l := ⟨AsSmall.up.map (factorThruImage φ), fun p =>
    (congrArg j.label (hfac p)).trans (g.2 p)⟩
  let g₂ : l ⟶ j := ⟨AsSmall.up.map (image.ι φ), fun _ => rfl⟩
  have hg : g = g₁ ≫ g₂ := Subtype.ext (ULift.ext _ _ (image.fac φ).symm)
  obtain ⟨s, hs, hsinj⟩ : ∃ s : l ⟶ i, s ≫ g₁ = 𝟙 l ∧
      Function.Injective (AsSmall.down.map s.1).toOrderHom := by
    have : IsSplitEpi (factorThruImage φ) := isSplitEpi_of_epi _
    let σ := section_ (factorThruImage φ)
    have hσ : ∀ p, (factorThruImage φ).toOrderHom (σ.toOrderHom p) = p :=
      fun p => congrArg (fun f => f.toOrderHom p) (IsSplitEpi.id (factorThruImage φ))
    exact ⟨⟨AsSmall.up.map σ, fun p => (g₁.2 _).symm.trans (congrArg l.label (hσ p))⟩,
      Subtype.ext (ULift.ext _ _ (IsSplitEpi.id (factorThruImage φ))),
      Function.LeftInverse.injective hσ⟩
  have hid := levelChange_comp X a (a₀ := a₀) s g₁
  rw [hs, (levelChange_id X a (a₀ := a₀) l).1, (levelChange_id X a l).2] at hid
  have h₁ := (keepsUniversalArrows_of_injective X e M a P hP hP₀ hpair hshriek s
    hsinj).of_retraction (levelRestriction_levelChange X a g₁) (levelRestriction_levelChange X a s)
    hid.1 hid.2 (levelChange₀_levelSection X a e M s)
    (exists_isUniversalArrow_levels X e M a P hP hP₀ hpair hshriek l)
  have h₂ := keepsUniversalArrows_of_injective X e M a P hP hP₀ hpair hshriek g₂
    (SimplexCategory.mono_iff_injective.1 (show Mono (image.ι φ) from inferInstance))
  rw [← levelChange₀_levelSection X a e M g₁] at h₂
  have h := h₁.comp (levelRestriction_levelChange X a g₁) h₂
  rw [(levelChange_comp X a (a₀ := a₀) g₁ g₂).1, (levelChange_comp X a g₁ g₂).2, ← hg] at h
  exact h

include ha hP hP₀ hpair hshriek in
/-- **Shriek images on the charts glue to one on the prestack.** -/
theorem exists_isUniversalArrow_slicePoints :
    ∃ (B : (sectionsOver (moduleOneProj k) (dgPoints.algebra X.deRham) : SSet.{u + 1}) _⦋0⦌)
      (u : Edge (slicesSection X e M)
        ((restriction (moduleOneProj k) (slicePoints X a₀) rfl).app _ B)),
      IsUniversalArrow (restriction (moduleOneProj k) (slicePoints X a₀) rfl) u := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  obtain ⟨hd, hd₀⟩ := descends_tuples_charts X a ha a₀
  exact exists_isUniversalArrow_restriction (P := tupleSlices a (classicalPoints X))
    (P₀ := tupleSlices a (slicePointsClassical X a₀)) hq (sliceTuplesMap X a a₀)
    (slicePoints X a₀) rfl
    (fun l => tupleSlicesMap_base a (classicalPoints X) (slicePoints X a₀) _ rfl l)
    (sliceTuplesMap_levelBase X a) hd hd₀ (slicesSection X e M)
    (exists_isUniversalArrow_levels X e M a P hP hP₀ hpair hshriek)
    fun g x u u' hu' hu =>
      (keepsUniversalArrows_levels X e M a P hP hP₀ hpair hshriek g x u
        (u'.ofEq (levelChange₀_levelSection X a e M g).symm rfl) hu' hu).of_endpoints_eq
          (levelChange₀_levelSection X a e M g) rfl u' rfl

include ha hP hP₀ hpair hshriek in
/-- **The shriek image along the map of a point**: a crystal on the scheme of `a₀` with stable
shriek images on the charts has a universal arrow to restriction from the prestack to `a₀`. -/
theorem exists_isUniversalArrow_pointFunctor [IsIso e] :
    ∃ (B : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
      (u : Edge M ((underlyingPullback (deRhamMap (pointFunctor X e))).app _ B)),
      IsUniversalArrow (underlyingPullback (deRhamMap (pointFunctor X e))) u := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  have := fun W : Prestack k => InfinityCat.quasicategory_of_iso (Prestack.sectionsIso hM W)
  obtain ⟨B, u, hu⟩ := exists_isUniversalArrow_slicePoints X e M a P ha hP hP₀ hpair hshriek
  have hσ := (dgPointsMap_pointFunctor X e).symm
  let v₀ := slicePoints X a₀ ≫ dgPoints.algebra X.deRham
  have hv : schemeSlice X e ≫ v₀ = dgPoints.algebra (schemeDeRham Y) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσ).trans
      (Prestack.dgPointsMap_algebra (deRhamMap (pointFunctor X e))))
  have hd : Descends (moduleOneProj k) v₀ (schemeSlice X e) := by
    rw [← show sliceScheme X e ≫ dgPoints.algebra _ = v₀ from sliceScheme_algebra X e]
    exact (descends_of_trivialFibration hq.1 (trivialFibrations_sliceScheme X e)).of_comp_left
      (by rw [schemeSlice_sliceScheme]; exact descends_id hq.1 _)
  let E₀ := restriction (moduleOneProj k) (schemeSlice X e) hv ≫
    (Prestack.sectionsIso hM (schemeDeRham Y)).hom
  have hE₀ : InfinityCat.IsEquivalence E₀ := IsEquivalence.comp
    ((descends_iff_isEquivalence hv).1 hd) (InfinityCat.isEquivalence_of_isIso _)
  have hsq : restriction (moduleOneProj k) (slicePoints X a₀) rfl ≫ E₀ =
      (Prestack.sectionsIso hM X.deRham).hom ≫
        underlyingPullback (deRhamMap (pointFunctor X e)) := by
    refine Eq.trans ?_
      (Prestack.sectionsIso_hom_comp_underlyingPullback hM (deRhamMap (pointFunctor X e))).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((restriction_comp _ _).trans (restriction_congr _ _ hσ)))
  have hsrc : E₀.app _ (slicesSection X e M) = M := by
    have h : sheafSections hM (sliceScheme X e) (sliceScheme_algebra X e) ≫ E₀ = 𝟙 _ :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((Prestack.sheafSections_comp_restriction hM (sliceScheme_algebra X e) (schemeSlice X e)
          hv).trans ((congrArg ((Prestack.sectionsIso hM (schemeDeRham Y)).inv ≫ ·)
              ((restriction_congr _ (Category.id_comp _) (schemeSlice_sliceScheme X e)).trans
                (restriction_id _ _))).trans (Category.comp_id _)))).trans (Iso.inv_hom_id _))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h _) M :)
  exact ⟨_, (carriedEdge hsq u).ofEq hsrc rfl,
    (hu.map_square (InfinityCat.isEquivalence_of_isIso _) hE₀ hsq).of_endpoints_eq hsrc rfl _ rfl⟩

end SatakeTheory.CoarseFunctor.Frame

end
