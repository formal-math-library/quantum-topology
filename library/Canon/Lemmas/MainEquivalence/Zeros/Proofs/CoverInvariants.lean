import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SpectrumPoints
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ExteriorCoefficients
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TwistedInvariants
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ColourCoefficient
import Canon.Lemmas.MainEquivalence.Quotients.PairsOverAffine
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.UniversalZeros

/-!
# Universal invariant arrows on finite covers

Let `T` be a finite cover of the spectrum of a smooth algebra, with an isomorphism to it from the
spectrum of an algebra `R`.  Symmetric sheaves on tuples of points of a curve have restrictions to
`T` and to the points of `R`, on which the permutations act.  Universal invariant arrows from the
second restriction to inverse images of sheaves give such arrows from the first to inverse images of
crystals.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pointsToScheme`: the points of the algebra of an affine scheme.
* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_of_isIso`: isomorphisms of prestacks.
* `SatakeTheory.MainEquivalence.nonempty_iso_colourPullback_moduleCrystal`: sheaves and crystals.
* `MainEquivalence.exists_isUniversalInvariant_restrict`: finite covers.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite LanglandsSpectral LanglandsStatement
open DerivedGeometry (ClassicalPrestack Prestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctorMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint (moduleCrystal chartRestriction)

namespace SatakeTheory.MainEquivalence

/-- Images of objects with an action along composites. -/
theorem ActedObject.map_map {A B C : Type*} [Category* A] [Category* B] [Category* C] {H : Type*}
    [Group H] {P : H → A ⥤ A} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} (c : ActedObject P hP) {t : A ⥤ B}
    {Q : H → B ⥤ B} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)} (ht : ∀ σ, P σ ⋙ t = t ⋙ Q σ) {t' : B ⥤ C}
    {R : H → C ⥤ C} {hR : ∀ σ τ, R τ ⋙ R σ = R (σ * τ)} (ht' : ∀ σ, Q σ ⋙ t' = t' ⋙ R σ) {s : A ⥤ C}
    (hs : ∀ σ, P σ ⋙ s = s ⋙ R σ) (h : t ⋙ t' = s) :
    (c.map t (hQ := hQ) ht).map t' (hQ := hR) ht' = c.map s (hQ := hR) hs := by
  subst h
  have key (σ) : ((c.map t (hQ := hQ) ht).map t' (hQ := hR) ht').move σ =
      (c.map (t ⋙ t') (hQ := hR) hs).move σ := by
    ext
    simp [ActedObject.map, eqToHom_map]
  unfold ActedObject.map at key ⊢
  congr 1
  funext σ
  exact key σ

variable {k : Type u} [Field k]

/-- The points of the algebra of an affine scheme, as points of the scheme. -/
def pointsToScheme {R : CommAlgCat.{u} k} {T : Over (Spec (CommRingCat.of k))}
    (e : (algSpec (.of k)).obj (op R) ⟶ T) : (affineBase R).deRham ⟶ (schemeDeRham k).obj T :=
  deRhamMap (toSpec R) ≫ (schemeDeRham k).map e

section Maps

variable {R S : CommAlgCat.{u} k} {T T' : Over (Spec (CommRingCat.of k))}
  (e : (algSpec (.of k)).obj (op R) ⟶ T)

/-- An isomorphism with the spectrum gives one of the points. -/
theorem isIso_pointsToScheme [IsIso e] : IsIso (pointsToScheme e) :=
  @IsIso.comp_isIso _ _ _ _ _ (deRhamMap (toSpec R)) ((schemeDeRham k).map e)
    (isIso_deRhamMap_toSpec R) ((schemeDeRham k).map_isIso e)

/-- Maps of schemes and of their algebras, on points. -/
theorem deRhamMap_comp_pointsToScheme {e' : (algSpec (.of k)).obj (op S) ⟶ T'} {p : T ⟶ T'}
    {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (h : e ≫ p = (algSpec (.of k)).map (affineMap φ).op ≫ e') :
    deRhamMap φ ≫ pointsToScheme e' = pointsToScheme e ≫ (schemeDeRham k).map p := by
  have hφ : φ = ofFunctorMap (coyoneda.map (affineMap φ).op) := affineMap_injective
    ((Category.comp_id _).trans (Category.comp_id (affineMap φ))).symm
  have h₁ : deRhamMap φ ≫ deRhamMap (toSpec S) = deRhamMap (toSpec R) ≫
      (schemeDeRham k).map ((algSpec (.of k)).map (affineMap φ).op) :=
    (congrArg (deRhamMap · ≫ deRhamMap (toSpec S)) hφ).trans (deRhamMap_comp_toSpec _)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (deRhamMap (toSpec R) ≫ ·)
      (((schemeDeRham k).map_comp _ _).symm.trans ((congrArg (schemeDeRham k).map h.symm).trans
        ((schemeDeRham k).map_comp _ _)))).trans (Category.assoc _ _ _).symm)))

end Maps

/-- The universal point of an affine scheme gives the identity. -/
theorem pointsTo_basePoint (S : CommAlgCat.{u} k) :
    pointsTo (basePoint S) = BasedFunctor.id (affineBase S).toBasedCategory := by
  obtain ⟨α⟩ := nonempty_pointsTo_comp_natTrans (BasedFunctor.id (affineBase S).toBasedCategory)
    (a := basePoint S) (BasedFunctor.id (affineBase S).toBasedCategory) (m := 𝟙 _)
    (IsHomLift.id rfl)
  exact eq_of_hom_affineBase α

variable [CharZero k]

section Transport

variable {V W W' D D' : Prestack k} {H : Type*} [Group H] {s : H → (V ⟶ V)}
  {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} (M : ActedSheaf hs) {a : H → (W ⟶ W)}
  (ha : ∀ σ τ, a σ ≫ a τ = a (σ * τ)) {y : W ⟶ V} (hy : ∀ σ, a σ ≫ y = y ≫ s σ) {q : W ⟶ D}
  (hq : ∀ σ, a σ ≫ q = q) {b : H → (W' ⟶ W')} (hb : ∀ σ τ, b σ ≫ b τ = b (σ * τ)) {j : W' ⟶ W}
  [IsIso j] (hj : ∀ σ, b σ ≫ j = j ≫ a σ) (hy' : ∀ σ, b σ ≫ j ≫ y = (j ≫ y) ≫ s σ) {q' : W' ⟶ D'}
  (hq' : ∀ σ, b σ ≫ q' = q') {i : D' ⟶ D} [IsIso i] (hi : q' ≫ i = j ≫ q)

include hj hi in
/-- **Universal invariant arrows along isomorphisms.** -/
theorem exists_isUniversalInvariant_of_isIso {K' : sheafColours D'}
    {μ : (M.pullback hb (j ≫ y) hy').obj ⟶ (colourPullback q').obj K'}
    (hμ : IsUniversalInvariant (fun _ : Unit => (M.pullback hb (j ≫ y) hy').toBase hq') fun _ => μ)
    {K : sheafColours D} (κ : K' ≅ (colourPullback i).obj K) :
    ∃ e : (M.pullback ha y hy).obj ⟶ (colourPullback q).obj K,
      IsUniversalInvariant (fun _ : Unit => (M.pullback ha y hy).toBase hq) fun _ => e := by
  have hj' (σ) : a σ ≫ inv j = inv j ≫ b σ := by
    rw [IsIso.comp_inv_eq, Category.assoc, hj, IsIso.inv_hom_id_assoc]
  have h : (M.pullback hb (j ≫ y) hy').pullback ha (inv j) hj' = M.pullback ha y hy :=
    M.map_map _ _ _ (colourPullback_of_comp (IsIso.inv_hom_id_assoc j y))
  have w : colourPullback q' ⋙ colourPullback (inv j) =
      colourPullback (inv i) ⋙ colourPullback q := by
    refine (colourPullback_of_comp ?_).trans (colourPullback_comp rfl)
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, hi]
  have := isEquivalence_colourPullback_of_isIso (inv i)
  have := isEquivalence_colourPullback_of_isIso (inv j)
  obtain ⟨θ, -⟩ := exists_colourPullback_id (IsIso.inv_hom_id i)
  have h' := (hμ.map_of_bijective (colourPullback (inv i)) (f' := fun _ => colourPullback q)
    (a' := fun _ => ((M.pullback hb (j ≫ y) hy').pullback ha (inv j) hj').toBase hq)
    (fun _ X x => squareArrow w x) (fun _ X =>
      (eqToIso (Functor.congr_obj w X)).homToEquiv.bijective.comp
        ⟨(colourPullback (inv j)).map_injective, (colourPullback (inv j)).map_surjective⟩)
    (fun _ X Y x φ => squareArrow_comp w x φ)
    fun _ X σ x => ActedObject.act_squareArrow _ w _ _ _ σ x).comp_iso
      ((colourPullback (inv i)).mapIso κ ≪≫ θ.app K)
  rw [← h]
  exact ⟨_, h'⟩

end Transport

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Sheaves on the points of a smooth algebra come from crystals on its spectrum. -/
theorem nonempty_iso_colourPullback_moduleCrystal {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    (K : sheafColours (affineBase S).deRham) :
    Nonempty (K ≅ (colourPullback (pointsToScheme (𝟙 ((algSpec (.of k)).obj (op S))))).obj
      ((toSheafColours _).obj
        ((moduleCrystal k S).obj ((colourComplex (basePoint S)).obj K)))) := by
  have := isEquivalence_toSheafColours (affineBase S).deRham
  let J := (toSheafColours (affineBase S).deRham).inv.obj K
  let κ : (toSheafColours (affineBase S).deRham).obj J ≅ K :=
    (toSheafColours (affineBase S).deRham).asEquivalence.counitIso.app K
  obtain ⟨i⟩ := nonempty_colourPullback_pointsTo_iso (basePoint S) J
  have h₀ : (colourPullback (deRhamMap (pointsTo (basePoint S)))).obj ((toSheafColours _).obj J) =
      (toSheafColours _).obj J := by
    rw [pointsTo_basePoint]
    exact (congrArg (fun f => (colourPullback f).obj _) (deRhamMap_id _)).trans
      (colourPullback_id_obj _)
  let t : (moduleCrystal k S).obj ((colourComplex (basePoint S)).obj K) ≅
      (chartRestriction (basePoint S)).obj J := (moduleCrystal k S).asEquivalence.counitIso.app _
  have h : pointsToScheme (𝟙 ((algSpec (.of k)).obj (op S))) = deRhamMap (toSpec S) :=
    (congrArg (deRhamMap (toSpec S) ≫ ·) ((schemeDeRham k).map_id _)).trans (Category.comp_id _)
  rw [h]
  exact ⟨κ.symm ≪≫ eqToIso h₀.symm ≪≫ i ≪≫ (toSheafColoursIso (deRhamMap (toSpec S))).app _ ≪≫
    (colourPullback (deRhamMap (toSpec S))).mapIso ((toSheafColours _).mapIso t.symm)⟩

end SatakeTheory.MainEquivalence

namespace MainEquivalence

open SatakeTheory SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Universal invariant arrows** on the algebra of a finite cover give those on the cover. -/
theorem exists_isUniversalInvariant_restrict {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
    (M : TupleSheaf X ι) {R S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    {T : Over (Spec (CommRingCat.of k))} {p : T ⟶ (algSpec (.of k)).obj (op S)} {y : ι → (T ⟶ X)}
    {a : Equiv.Perm ι → (T ⟶ T)} (ha : ∀ v w, a v ≫ a w = a (v * w))
    (hy : ∀ w i, a w ≫ y i = y (w i)) (hp : ∀ w, a w ≫ p = p)
    {e : (algSpec (.of k)).obj (op R) ⟶ T} [IsIso e]
    {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (hφ : e ≫ p = (algSpec (.of k)).map (affineMap φ).op)
    {b : Equiv.Perm ι → ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
    (hb : ∀ σ, e ≫ a σ = (algSpec (.of k)).map (affineMap (b σ)).op ≫ e)
    (hb' : ∀ σ τ, deRhamMap (b σ) ≫ deRhamMap (b τ) = deRhamMap (b (σ * τ)))
    (hbφ : ∀ σ, deRhamMap (b σ) ≫ deRhamMap φ = deRhamMap φ)
    {g : (affineBase R).deRham ⟶ tuplesDeRham X ι} (hge : pointsToScheme e ≫ tupleMap y = g)
    (hg : ∀ σ, deRhamMap (b σ) ≫ g = g ≫ tuplesDiagonal X σ)
    {K : sheafColours (affineBase S).deRham}
    {μ : (ActedSheaf.pullback M hb' g hg).obj ⟶ (colourPullback (deRhamMap φ)).obj K}
    (hμ : IsUniversalInvariant (fun _ : Unit => (ActedSheaf.pullback M hb' g hg).toBase hbφ)
      fun _ => μ)
    {Q : SchemeCrystals ((algSpec (.of k)).obj (op S))}
    (hQ : Nonempty ((moduleCrystal k S).obj ((colourComplex (basePoint S)).obj K) ≅ Q)) :
    ∃ ν : (M.restrict ha hy).obj ⟶
        (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj Q,
      IsUniversalInvariant (fun _ : Unit => quotientArrows hp (M.restrict ha hy)) fun _ => ν := by
  subst hge
  obtain ⟨t⟩ := hQ
  obtain ⟨κ⟩ := nonempty_iso_colourPullback_moduleCrystal K
  have := isIso_pointsToScheme e
  have := isIso_pointsToScheme (𝟙 ((algSpec (CommRingCat.of k)).obj (op S)))
  let θ : SchemeCrystals ((algSpec (.of k)).obj (op S)) ⥤ sheafColours _ := toSheafColours _
  have : θ.IsEquivalence := isEquivalence_toSheafColours _
  obtain ⟨ν, hν, h⟩ := exists_isUniversalInvariant_of_isIso M
    (fun v w => ((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ (ha v w)))
    (fun σ => deRhamMap_tupleMap (hy σ))
    (fun w => ((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ (hp w))) hb'
    (fun σ => deRhamMap_comp_pointsToScheme e (hb σ)) hg hbφ
    (deRhamMap_comp_pointsToScheme e (hφ.trans (Category.comp_id _).symm)) hμ
    (κ ≪≫ (colourPullback _).mapIso (θ.mapIso t))
  refine ⟨ν, hν, fun R x hx => ?_⟩
  obtain ⟨ψ, h, h'⟩ := h x hx
  obtain ⟨ψ, rfl⟩ := θ.map_surjective ψ
  exact ⟨ψ, h, fun ψ' hψ' => θ.map_injective (h' _ hψ')⟩

end MainEquivalence

end
