import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelChains
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LevelCrystals
import Canon.Lemmas.SatakeTheory.Existence.Proofs.QuotientCrystals

/-!
# Crystals from crystals on lattice windows

Let the points of a prestack `T` have chains of loops.  A crystal on the lattice ambient of level
`N` that descends to the quotient by jets gives a crystal on `T` that vanishes off the points of
level `N`.

## Main definitions and results

* `SatakeTheory.OneLabel.WindowFunctor`: functors to crystals on `T` from functors to crystals on a
  lattice ambient, with `SatakeTheory.OneLabel.WindowFunctor.truncate` for jets of higher order.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement LanglandsTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPointsι deRhamMap)
open DerivedGeometry.Prestack (qcohHo sheafPullback)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {N : ℕ}

/-- The points of the lattice ambient. -/
@[reducible] def windowPoints (N : ℕ) : ClassicalPrestack k :=
  ClassicalPrestack.ofFunctor ((Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k))

/-- The map from the lattice ambient to its quotient by jets. -/
@[reducible] def windowAtlas {m : ℕ} (hm : 2 * N ≤ m) : (windowPoints ρ N).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.quotient (jetsOnWindows ρ N hm)).toBasedCategory :=
  quotientAtlas (A := jetsOnWindows ρ N hm) (Iso.refl _)

/-- The inclusion of the lattice ambients. -/
@[reducible] def windowInclusion (N : ℕ) : (windowPoints ρ N).toBasedCategory ⥤ᵇ
    (windowPoints ρ (N + 1)).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map (ρ.ambientInclusion N k))

theorem windowAtlas_truncateQuotient {m n : ℕ} (hm : 2 * N ≤ m) (h : m ≤ n) :
    (windowAtlas ρ (hm.trans h)).comp (truncateQuotient ρ N hm h) = windowAtlas ρ hm :=
  based_ext (ActedFunctor.QuotientPoint.functor_ext (fun _ => rfl) (fun _ => HEq.rfl)
    fun _ => heq_of_eq (map_one _))

/-- The maps to two quotients commute with a map that is equivariant over a map of groups. -/
private theorem quotientAtlas_quotientMapOver {G G' : CommAlgCat.{u} k ⥤ GrpCat.{u}} {φ : G ⟶ G'}
    {A : ActedFunctor G} {A' : ActedFunctor G'} {W W' : Over (Spec (CommRingCat.of k))}
    {θ : A.space ≅ (Scheme.schemePoints (.of k)).obj W}
    {θ' : A'.space ≅ (Scheme.schemePoints (.of k)).obj W'} {t : A.space ⟶ A'.space}
    (ht : ∀ R g x, t.app R (A.act R g x) = A'.act R (φ.app R g) (t.app R x)) {f : W ⟶ W'}
    (h : θ.inv ≫ t = (Scheme.schemePoints (.of k)).map f ≫ θ'.inv) :
    (quotientAtlas θ).comp (ClassicalPrestack.quotientMapOver φ t ht) =
      (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map f)).comp
        (quotientAtlas θ') :=
  based_ext (ActedFunctor.QuotientPoint.functor_ext
    (fun z => congrArg (ActedFunctor.QuotientPoint.mk _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app h z.1) z.2)) (fun _ => HEq.rfl) fun _ => heq_of_eq (map_one _))

theorem windowAtlas_includeQuotient {m : ℕ} (hm : 2 * (N + 1) ≤ m) :
    (windowAtlas ρ (N := N) (m := m) (by omega)).comp (includeQuotient ρ N hm) =
      (windowInclusion ρ N).comp (windowAtlas ρ hm) :=
  quotientAtlas_quotientMapOver _ ((Category.id_comp _).trans (Category.comp_id _).symm)

variable [CharZero k]

/-- Crystals on a prestack, up to isomorphism. -/
@[reducible] def Crystals (T : ClassicalPrestack k) : Type (u + 1) := qcohHo.obj (op T.deRham)

/-- Pullback of crystals. -/
@[reducible] def crystalPullback {T T' : ClassicalPrestack k}
    (F : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) :
    Crystals T ⥤ Crystals T' :=
  sheafPullback (deRhamMap F)

theorem crystalPullback_comp {T T' T'' : ClassicalPrestack k}
    (F : T''.toBasedCategory ⥤ᵇ T'.toBasedCategory) (G : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) :
    crystalPullback (F.comp G) = crystalPullback G ⋙ crystalPullback F :=
  Prestack.sheafPullback_comp (deRhamMap F) (deRhamMap G)

/-- Spread functors along pullbacks of crystals change along commuting squares of maps. -/
def changeCrystals {𝒞 : Type w} [Category* 𝒞] {T A Q W A' Q' W' : ClassicalPrestack k}
    {r : A.toBasedCategory ⥤ᵇ T.toBasedCategory} {w : A.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {u : W.toBasedCategory ⥤ᵇ Q.toBasedCategory} {r' : A'.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {w' : A'.toBasedCategory ⥤ᵇ Q'.toBasedCategory} {u' : W'.toBasedCategory ⥤ᵇ Q'.toBasedCategory}
    {s : A'.toBasedCategory ⥤ᵇ A.toBasedCategory} {t : Q'.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {i : W'.toBasedCategory ⥤ᵇ W.toBasedCategory} (hs : s.comp r = r')
    (hw : w'.comp t = s.comp w) (hu : u'.comp t = i.comp u) {Z Z' : ObjectProperty (Crystals T)}
    {C : 𝒞 ⥤ Crystals W} (S : SpreadFunctor (crystalPullback r) (crystalPullback w)
      (crystalPullback u) Z C) (hZ : ∀ c, Z' (S.functor.obj c)) :
    SpreadFunctor (crystalPullback r') (crystalPullback w') (crystalPullback u') Z'
      (C ⋙ crystalPullback i) :=
  S.change (t := crystalPullback t)
    (eqToIso ((congrArg crystalPullback hs.symm).trans (crystalPullback_comp s r)))
    (eqToIso ((crystalPullback_comp _ _).symm.trans
      ((congrArg crystalPullback hw).trans (crystalPullback_comp _ _))))
    (eqToIso ((crystalPullback_comp _ _).symm.trans
      ((congrArg crystalPullback hu).trans (crystalPullback_comp _ _)))) hZ

/-- Spread functors along pullbacks of crystals along maps that factor. -/
def factorCrystals {𝒞 : Type w} [Category* 𝒞] {T A Q W Q' : ClassicalPrestack k}
    {r : A.toBasedCategory ⥤ᵇ T.toBasedCategory} {w : A.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {u : W.toBasedCategory ⥤ᵇ Q.toBasedCategory} {w' : A.toBasedCategory ⥤ᵇ Q'.toBasedCategory}
    {u' : W.toBasedCategory ⥤ᵇ Q'.toBasedCategory} {t : Q'.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (hw : w'.comp t = w) (hu : u'.comp t = u) {Z : ObjectProperty (Crystals T)}
    {C : 𝒞 ⥤ Crystals W} (S : SpreadFunctor (crystalPullback r) (crystalPullback w)
      (crystalPullback u) Z C) :
    SpreadFunctor (crystalPullback r) (crystalPullback w') (crystalPullback u') Z (C ⋙ 𝟭 _) :=
  S.change (t := crystalPullback t) (Functor.rightUnitor _).symm
    (eqToIso ((crystalPullback_comp _ _).symm.trans
      ((congrArg crystalPullback hw).trans (Functor.comp_id _).symm)))
    (eqToIso ((crystalPullback_comp _ _).symm.trans
      ((congrArg crystalPullback hu).trans (Functor.comp_id _).symm))) S.property

variable {I : Type v} {T : ClassicalPrestack k}
  (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) (i j : I)

/-- The crystals that vanish off the points of level `N`. -/
def supportedAt (N : ℕ) : ObjectProperty (Crystals T) := fun M =>
  M.as.as ∈ Kashiwara.zeroCrystals T (Kashiwara.avoiding T {b | ofLevel ℓ ρ N i j b})

variable {𝒞 : Type w} [Category* 𝒞]

/-- A functor to the crystals on `T` that comes from one to the crystals on the lattice ambient of
level `N`, by descent to the quotient by jets. -/
@[reducible] def WindowFunctor {m : ℕ} (hm : 2 * N ≤ m) (C : 𝒞 ⥤ Crystals (windowPoints ρ N)) :=
  SpreadFunctor (crystalPullback (restrictPointsι T (ofLevel ℓ ρ N i j) ofLevel_of_hom))
    (crystalPullback (levelWindow ℓ ρ i j hm)) (crystalPullback (windowAtlas ρ hm))
    (supportedAt ρ ℓ i j N) C

/-- Restriction to the points of level `N` sees the crystals that vanish off them. -/
theorem isEquivalenceOnto_ofLevel : IsEquivalenceOnto
    (crystalPullback (restrictPointsι T (ofLevel ℓ ρ N i j) ofLevel_of_hom))
    (supportedAt ρ ℓ i j N) ⊤ :=
  isEquivalenceOnto_restrictPointsι (cutOut_ofLevel ℓ ρ N i j) ofLevel_of_hom

variable {ρ ℓ i j} {C : 𝒞 ⥤ Crystals (windowPoints ρ N)}

/-- A functor through jets of one order is one through jets of higher order. -/
def WindowFunctor.truncate {m n : ℕ} (hm : 2 * N ≤ m) (h : m ≤ n)
    (S : WindowFunctor ρ ℓ i j hm C) : WindowFunctor ρ ℓ i j (hm.trans h) (C ⋙ 𝟭 _) :=
  factorCrystals (levelWindow_truncateQuotient ℓ ρ i j hm h) (windowAtlas_truncateQuotient ρ hm h) S

end SatakeTheory.OneLabel

end
