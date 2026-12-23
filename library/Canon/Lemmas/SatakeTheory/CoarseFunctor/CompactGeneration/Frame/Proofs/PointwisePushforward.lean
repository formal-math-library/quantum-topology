import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.BundleComonad
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedLinear
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.PointwiseBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.SmoothRetract

/-!
# Pushforward of crystals along étale maps and projections is pointwise

An étale map of affine schemes is affine on the dg points of de Rham prestacks, as étale algebras
lift uniquely over nilpotent thickenings.  On an affine space the functions are a compact
crystal, so pushforward to the point preserves colimits.  Hence pushforward of crystals along
étale maps, and along projections from affine spaces, exists and is computed at each dg point of
the target.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.hasPointwisePushforward_of_etale`: étale maps.
* `SatakeTheory.CoarseFunctor.Frame.hasPointwisePushforward_mvPolynomial`: projections.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet AlgebraicGeometry InfinityCat
  TensorProduct DerivedGeometry DerivedGeometry.Prestack ReducedPoints
open InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsSpectral (elementsFibre existsUnique_etaleLift_of_ker_le_nilradical)
open LanglandsTheory (pointElements)
open LanglandsTheory.CrystalPoint (exists_etale_liftAlgebra)

namespace SatakeTheory.CoarseFunctor.Frame

section Lifts

variable {k : Type u} [CommRing k]

/-- Étale maps of algebras are stable under pushout. -/
theorem etale_of_isPushout {A B O P : CommAlgCat.{u} k} {ξ : A ⟶ B} {φ : A ⟶ O} {f : B ⟶ P}
    {i : O ⟶ P} (hP : IsPushout ξ φ f i) (he : φ.hom.toRingHom.Etale) :
    f.hom.toRingHom.Etale := by
  have := preservesLimitsOfSize_algSpec.{0, 0, u} (R := CommRingCat.of k)
  have h := (hP.op.map (algSpec (CommRingCat.of k))).map (Over.forget _)
  have hφ : Etale ((algSpec (CommRingCat.of k)).map φ.op).left :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 he
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).1
    (MorphismProperty.of_isPullback (P := @Etale) h hφ)

variable {A O : CommAlgCat.{u} k}

/-- **Étale algebras over a point in the reduction**: the pushout along a point in the reduction of
an algebra lifts to an algebra étale over the algebra itself, universal among those under it over
whose reductions the point extends. -/
theorem exists_etale_pointLift {φ : A ⟶ O} (he : φ.hom.toRingHom.Etale) (a : CommAlgCat.{u} k)
    (ξ : A ⟶ (CommAlgCat.nilradicalReduction k).obj a) :
    ∃ (E : CommAlgCat.{u} k) (f : a ⟶ E) (η : O ⟶ (CommAlgCat.nilradicalReduction k).obj E),
      f.hom.toRingHom.Etale ∧ φ ≫ η = ξ ≫ (CommAlgCat.nilradicalReduction k).map f ∧
      ∀ {C : CommAlgCat.{u} k} (g : a ⟶ C) (w : O ⟶ (CommAlgCat.nilradicalReduction k).obj C),
        φ ≫ w = ξ ≫ (CommAlgCat.nilradicalReduction k).map g →
          ∃! h : E ⟶ C, f ≫ h = g ∧ η ≫ (CommAlgCat.nilradicalReduction k).map h = w := by
  have hP := IsPushout.of_hasPushout ξ φ
  let f₀ := pushout.inl ξ φ
  let i₀ := pushout.inr ξ φ
  have hf₀ : f₀.hom.toRingHom.Etale := etale_of_isPushout hP he
  obtain ⟨E, f, p, hf, hp, hnil, hfp⟩ := exists_etale_liftAlgebra f₀ hf₀
  have hsurj : ∀ {C : CommAlgCat.{u} k} {l l' : pushout ξ φ ⟶ C}, p ≫ l = p ≫ l' → l = l' :=
    fun {C l l'} h => CommAlgCat.hom_ext (AlgHom.ext fun t => by
      obtain ⟨t, rfl⟩ := hp t
      exact ConcreteCategory.congr_hom h t)
  have hfac : ∀ {C : CommAlgCat.{u} k} (l : E ⟶ (CommAlgCat.nilradicalReduction k).obj C),
      ∃ l₀ : pushout ξ φ ⟶ (CommAlgCat.nilradicalReduction k).obj C, p ≫ l₀ = l := fun {C} l => by
    have : IsReduced ((CommAlgCat.nilradicalReduction k).obj C) :=
      (Ideal.isRadical_iff_quotient_reduced (nilradical C)).1 (Ideal.radical_isRadical 0)
    have hker : RingHom.ker p.hom.toRingHom ≤ RingHom.ker l.hom.toRingHom :=
      fun e he => ((hnil e he).map l.hom).eq_zero
    exact ⟨CommAlgCat.ofHom (AlgHom.liftOfSurjective p.hom hp l.hom hker),
      CommAlgCat.hom_ext (AlgHom.ext fun e =>
        AlgHom.liftOfSurjective_apply p.hom hp l.hom hker e)⟩
  have hepi : ∀ {C : CommAlgCat.{u} k} {l l' : (CommAlgCat.nilradicalReduction k).obj a ⟶ C},
      (CommAlgCat.toReduction k).app a ≫ l = (CommAlgCat.toReduction k).app a ≫ l' → l = l' :=
    fun {C l l'} h => CommAlgCat.hom_ext (AlgHom.ext fun t => by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      exact ConcreteCategory.congr_hom h t)
  have hnat : ∀ {B C : CommAlgCat.{u} k} (g : B ⟶ C),
      g ≫ (CommAlgCat.toReduction k).app C =
        (CommAlgCat.toReduction k).app B ≫ (CommAlgCat.nilradicalReduction k).map g :=
    fun g => (CommAlgCat.toReduction k).naturality g
  obtain ⟨r, hr⟩ := hfac ((CommAlgCat.toReduction k).app E)
  have hfr : f₀ ≫ r = (CommAlgCat.nilradicalReduction k).map f := hepi (by
    rw [← reassoc_of% hfp, hr, hnat])
  refine ⟨E, f, i₀ ≫ r, hf, ?_, @fun C g w hw => ?_⟩
  · rw [← hfr, ← Category.assoc, ← Category.assoc, ← hP.w]
  let h₀ := hP.desc ((CommAlgCat.nilradicalReduction k).map g) w hw.symm
  have hf₀' : f₀ ≫ h₀ = (CommAlgCat.nilradicalReduction k).map g := hP.inl_desc _ _ _
  have hi₀ : i₀ ≫ h₀ = w := hP.inr_desc _ _ _
  have hgl : f ≫ p ≫ h₀ = g ≫ (CommAlgCat.toReduction k).app C := by
    rw [reassoc_of% hfp, hf₀', hnat]
  have key : ∀ h : E ⟶ C, f ≫ h = g →
      (h ≫ (CommAlgCat.toReduction k).app C = p ≫ h₀ ↔
        (i₀ ≫ r) ≫ (CommAlgCat.nilradicalReduction k).map h = w) := fun h hh => by
    rw [hnat, ← hr, Category.assoc]
    refine ⟨fun e => ?_, fun e => congrArg (p ≫ ·) (hP.hom_ext ?_ ?_)⟩
    · rw [Category.assoc, hsurj e, hi₀]
    · exact ((reassoc_of% hfr) _).trans ((Functor.map_comp _ _ _).symm.trans
        ((congrArg _ hh).trans hf₀'.symm))
    · exact ((Category.assoc _ _ _).symm.trans e).trans hi₀.symm
  let := f.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  have : Algebra.Etale a E := hf
  let l : E →ₐ[a] C ⧸ nilradical C :=
    { (p ≫ h₀).hom.toRingHom with commutes' := fun r => ConcreteCategory.congr_hom hgl r }
  obtain ⟨h, hh, hu⟩ := existsUnique_etaleLift_of_ker_le_nilradical
    (Ideal.Quotient.mkₐ a (nilradical C)) Ideal.Quotient.mk_surjective
    (fun y hy => Ideal.Quotient.eq_zero_iff_mem.1 hy) l
  have hk : ∀ c : k, h (algebraMap k E c) = algebraMap k C c := fun c => by
    rw [← f.hom.commutes c]
    exact (h.commutes (algebraMap k a c)).trans (g.hom.commutes c)
  let h₁ : E ⟶ C := CommAlgCat.ofHom { h.toRingHom with commutes' := hk }
  have hh₁ : f ≫ h₁ = g := CommAlgCat.hom_ext (AlgHom.ext fun r => h.commutes r)
  refine ⟨h₁, ⟨hh₁, (key h₁ hh₁).1 (CommAlgCat.hom_ext (AlgHom.ext fun e =>
    DFunLike.congr_fun hh e))⟩, fun h' hh' => ?_⟩
  have h₂ := (key h' hh'.1).2 hh'.2
  let h'' : E →ₐ[a] C :=
    { h'.hom.toRingHom with commutes' := fun r => ConcreteCategory.congr_hom hh'.1 r }
  have := hu h'' (AlgHom.ext fun e => ConcreteCategory.congr_hom h₂ e)
  exact CommAlgCat.hom_ext (AlgHom.ext fun e => DFunLike.congr_fun this e)

variable {G H : CommAlgCat.{u} k ⥤ Type u} {γ₀ : G.obj A}
  (hγ : ∀ B, Function.Bijective fun f : A ⟶ B => G.map f γ₀)
  {η₀ : H.obj O} (hη : ∀ B, Function.Bijective fun f : O ⟶ B => H.map f η₀) (α : H ⟶ G)
  {φ : A ⟶ O} (hφ : α.app O η₀ = G.map φ γ₀) (he : φ.hom.toRingHom.Etale)

include hγ hη hφ he in
/-- **An étale algebra has initial étale lifts over reductions.** -/
theorem exists_isInitial_elementsFibre_of_etale (a : CommAlgCat.{u} k)
    (ξ : G.obj ((CommAlgCat.nilradicalReduction k).obj a)) :
    ∃ p : (elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α) (pointElements ξ)).Elements,
      Nonempty (IsInitial p) ∧ p.1.hom.hom.toRingHom.Etale := by
  obtain ⟨ξ, rfl⟩ := (hγ _).2 ξ
  obtain ⟨E, f, η, hf, hfη, huniv⟩ := exists_etale_pointLift he a ξ
  have hpt : ∀ {B : CommAlgCat.{u} k} (f : O ⟶ B), α.app B (H.map f η₀) = G.map (φ ≫ f) γ₀ :=
    fun f => (NatTrans.naturality_apply α f η₀).trans
      ((congrArg (G.map f) hφ).trans (Functor.map_comp_apply G _ _ _).symm)
  let F := elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α) (pointElements (G.map ξ γ₀))
  let p₀ := Functor.elementsMk F (Under.mk f) ⟨H.map η η₀, (hpt η).trans
    ((congrArg (fun m => G.map m γ₀) hfη).trans (Functor.map_comp_apply G _ _ _))⟩
  refine ⟨p₀, ?_, hf⟩
  have key : ∀ q : F.Elements, Nonempty (Unique (p₀ ⟶ q)) := by
    rintro ⟨Y, w, hw⟩
    obtain ⟨w, rfl⟩ := (hη ((CommAlgCat.nilradicalReduction k).obj Y.right)).2 w
    obtain ⟨h, ⟨hh, hhw⟩, hu⟩ := huniv Y.hom w
      ((hγ _).1 ((hpt w).symm.trans (hw.trans (Functor.map_comp_apply G _ _ _).symm)))
    exact ⟨{
      default := CategoryOfElements.homMk _ _ (Under.homMk h hh) (Subtype.ext
        ((Functor.map_comp_apply H _ _ _).symm.trans (congrArg (fun m => H.map m η₀) hhw)))
      uniq := fun n => CategoryOfElements.ext _ _ _ (Under.UnderMorphism.ext (hu _
        ⟨Under.w n.1, (hη _).1 ((Functor.map_comp_apply H _ _ _).trans
          (congrArg Subtype.val n.2))⟩)) }⟩
  exact ⟨@IsInitial.ofUnique _ _ _ fun q => (key q).some⟩

end Lifts

section Etale

variable {k : Type u}

/-- The points of a spectrum are the maps out of its algebra. -/
theorem bijective_map_schemePoints_algSpec [CommRing k] (A B : CommAlgCat.{u} k) :
    Function.Bijective fun f : A ⟶ B =>
      ((Scheme.schemePoints (CommRingCat.of k)).obj
        ((algSpec (CommRingCat.of k)).obj (op A))).map f (𝟙 _) := by
  have h := ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_bijective (op B) (op A)).comp
    (opEquiv (op B) (op A)).symm.bijective
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp h
  exact (Category.comp_id _).symm

variable [Field k] [CharZero k]

/-- **Pushforward of crystals along an étale map is pointwise.** -/
theorem hasPointwisePushforward_of_etale {A A' : CommAlgCat.{u} k} (f : A ⟶ A')
    (hf : f.hom.toRingHom.Etale) :
    HasPointwisePushforward ((deRhamSpec k).map f.op) := by
  let α := (Scheme.schemePoints (CommRingCat.of k)).map ((algSpec (CommRingCat.of k)).map f.op)
  obtain ⟨-, -, -, h, -⟩ := exists_affinePushforward ((functorDeRham k).map α)
    (leftFibrations_dgPointsMap _ (leftFibrations_points_functorDeRham α))
    (LanglandsTheory.isAffineMorphism_dgPointsMap_functorDeRham α (isEquivalence_toAnimated k)
      (exists_isInitial_elementsFibre_of_etale (bijective_map_schemePoints_algSpec A)
        (bijective_map_schemePoints_algSpec A') α
        ((Category.comp_id ((algSpec (CommRingCat.of k)).map f.op)).symm) hf))
    (isStableCategory_qcoh _).quasicategory (isStableCategory_qcoh _).quasicategory
  exact h

end Etale

section Products

variable {k : Type u} [CommRing k]

open MvPolynomial in
/-- Polynomials over an algebra are its coproduct with polynomials over the ground ring. -/
theorem isPushout_mvPolynomial (A : CommAlgCat.{u} k) (n : ℕ) :
    IsPushout (CommAlgCat.ofHom (Algebra.ofId k (MvPolynomial (Fin n) k)))
      (CommAlgCat.ofHom (Algebra.ofId k A))
      (CommAlgCat.ofHom (aeval (X : Fin n → MvPolynomial (Fin n) A)))
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (MvPolynomial (Fin n) A))) :=
  .of_isColimit' ⟨CommAlgCat.hom_ext (Subsingleton.elim _ _)⟩ <|
    PushoutCocone.IsColimit.mk _
      (fun s => CommAlgCat.ofHom (aevalTower s.inr.hom fun l => s.inl.hom (X l)))
      (fun s => CommAlgCat.hom_ext (algHom_ext fun l => by simp))
      (fun s => CommAlgCat.hom_ext (AlgHom.ext fun a => by simp))
      fun s m h₁ h₂ => CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun a => by simp [← h₂])
        fun l => by simp [← h₁])

/-- The de Rham prestack of a final functor of points is the point. -/
theorem isIso_proj_functorDeRham {K : CommAlgCat.{u} k ⥤ Type u} (hK : IsTerminal K) :
    IsIso ((functorDeRham k).obj K).proj := by
  let K₀ : CommAlgCat.{u} k ⥤ Type u := (Functor.const _).obj PUnit.{u + 1}
  have : IsIso (nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ K₀))) :=
    ⟨nerveMap ({ obj R := ⟨R, PUnit.unit⟩, map f := ⟨f, rfl⟩ } :
      RedAlg k ⥤ ((reducedAlgebras k).ι ⋙ K₀).Elements), rfl, rfl⟩
  have : IsIso ((functorDeRham k).obj K₀).proj :=
    (isPullback_functorDeRhamToReduced K₀).isIso_snd_of_isIso
  let e : K ≅ K₀ := hK.uniqueUpToIso (Functor.isTerminalConst _ Types.isTerminalPUnit)
  have : IsIso (Hom.points ((functorDeRham k).map e.hom)) :=
    ⟨Hom.points ((functorDeRham k).map e.inv),
      congrArg Hom.points ((functorDeRham k).mapIso e).hom_inv_id,
      congrArg Hom.points ((functorDeRham k).mapIso e).inv_hom_id⟩
  exact Hom.points_proj ((functorDeRham k).map e.hom) ▸ inferInstance

/-- The spectrum of the ground ring has one point over each algebra. -/
def isTerminalSchemePoints : IsTerminal ((Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))) :=
  have := preservesLimitsOfSize_algSpec.{0, 0, u} (R := CommRingCat.of k)
  (((terminalOpOfInitial CommAlgCat.isInitialSelf).isTerminalObj
    (algSpec (CommRingCat.of k))).isTerminalObj yoneda).isTerminalObj
      ((Functor.whiskeringLeft _ _ _).obj (algSpec (CommRingCat.of k)).rightOp)

end Products

section Pushforward

variable {k : Type u} [Field k]

/-- The de Rham prestack of a product of functors of points is a product. -/
theorem isPullback_toPoint_functorDeRham {P G H K : CommAlgCat.{u} k ⥤ Type u} {a : P ⟶ G}
    {b : P ⟶ H} {f : G ⟶ K} {g : H ⟶ K} (sq : IsPullback a b f g) (hK : IsTerminal K) :
    IsPullback (dgPointsMap ((functorDeRham k).map a)) (dgPointsMap ((functorDeRham k).map b))
      (dgPointsMap (toPoint ((functorDeRham k).obj G)))
      (dgPointsMap (toPoint ((functorDeRham k).obj H))) := by
  have := isIso_proj_functorDeRham hK
  let e := asIso ((functorDeRham k).obj K).proj
  refine isPullback_dgPointsMap_of_points ?_ (toPoint_ext _ _)
  exact (isPullback_functorDeRham sq).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp)
    (by simp) ((Hom.points_proj _).trans (Category.id_comp _).symm)
    ((Hom.points_proj _).trans (Category.id_comp _).symm)

variable [CharZero k]

/-- Maps between crystals on an affine space form small sets. -/
theorem small_hom_deRhamSpec (n : ℕ) (x y : AlgSheaves (deRhamSpec k) (MvPolynomial (Fin n) k)) :
    Small.{u} (x ⟶ y) := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  obtain ⟨E, hE, -⟩ := exists_crystalEquivalences (k := k) (isEquivalence_toAnimated k)
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  have := hE (MvPolynomial (Fin n) k)
    ⟨MvPolynomial.X, KaehlerDifferential.mvPolynomialBasis k (Fin n),
      KaehlerDifferential.mvPolynomialBasis_apply k (Fin n)⟩
  exact ⟨_, ⟨(Functor.FullyFaithful.ofFullyFaithful (E (MvPolynomial (Fin n) k)).inv).homEquiv⟩⟩

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))

/-- Pushforward of crystals from an affine space to the point preserves colimits. -/
theorem exists_pushforward_affineSpace (n : ℕ) :
    let G := (deRhamSpec k).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k)))
    ∃ Gq : underlyingQCat (qcohMonoidal hq G) ⟶ underlyingQCat (qcohMonoidal hq (point k)),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
        (D := qcohMonoidal hq G) (isSymMonFunctor_pullback hq (toPoint G))) Gq) ∧
      SSet.PreservesSmallColimits.{u} Gq.hom := by
  intro G
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_point (k := k)
  obtain ⟨Gq, ⟨adj⟩⟩ := exists_adjunction_of_small_hom_unit hq
    InfinityFoundations.exists_isTriangulated_hoFunctor
    (isEquivalence_underlyingEvaluation_of_isStronglyInitial (point k) hy) (toPoint G)
    fun z _ d => small_hom_deRhamSpec n (hoObj z) (hoObj d)
  refine ⟨Gq, ⟨adj⟩, InfinityCat.Adjunction.preservesSmallColimits_of_isCompactGenerator.{u, u + 1}
    adj (isStableCategory_qcoh (point k)) (isStableCategory_qcoh G)
    (isCocomplete_qcoh (point k)) (isCocomplete_qcoh G)
    (x := structureSheaf (point k)) (isCompactGenerator_structureSheaf_point (k := k)) ?_⟩
  let R := CommAlgCat.of k (MvPolynomial (Fin n) k)
  have := locallyOfFiniteType_algSpec R
  have := isSeparated_algSpec R
  exact (congrArg (SSet.IsCardinalCompact.{u} Cardinal.aleph0)
    (Subtype.ext (pullback_structureSheaf (toPoint G)))).mpr
      (isCardinalCompact_structureSheaf_schemeDeRham (𝟙 ((algSpec (CommRingCat.of k)).obj (op R)))
        (isEquivalence_toAnimated k))

omit [Quasicategory (DGAlgebra k)] in
/-- **Pushforward of crystals along the projection from an affine space is pointwise.** -/
theorem hasPointwisePushforward_mvPolynomial (A : CommAlgCat.{u} k) (n : ℕ) :
    HasPointwisePushforward ((deRhamSpec k).map (toPolynomials A n).op) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adj⟩, hG⟩ := exists_pushforward_affineSpace hq n
  have h := isPullback_schemePoints (isPushout_mvPolynomial A n)
  exact hasPointwisePushforward_of_isSliceProduct hq
    (.of_isPullback_toPoint (leftFibrations_points_functorDeRham _)
      (isPullback_toPoint_functorDeRham h isTerminalSchemePoints)) adj hG

end Pushforward

end SatakeTheory.CoarseFunctor.Frame

end
