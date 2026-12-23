import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.NerveAdjunctionLocality
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorDiagrams
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.LanglandsSpectral.RK1.ClassifyingEvaluation

/-!
# Classified families of torsors at a point

Let a map into the maps out of a left fibration `N` classify a family of torsors over the tensor
products with the algebras of a diagram in `N`.  A point over the ground field of one of these
algebras gives a section of `N`, and evaluation at the section is the family of torsors pushed
along the evaluation at the point: the map also classifies the pushed family over all maps out of
the algebras of the diagram, since these start at the identities.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.isClassifyingFamily_of_leftAnodyne`: an initial part of the diagram is
  enough.
* `SatakeTheory.CoarseFunctor.identityArrows`: the diagram among the maps out of its algebras.
* `SatakeTheory.CoarseFunctor.exists_section_classifying`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open DerivedGeometry LanglandsSpectral
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {C J J' : Type (u + 1)} [Category.{u} C] [Category.{u} J] [Category.{u} J']
  {r : C ⥤ CommAlgCat.{u} k} {q : J ⥤ CommAlgCat.{u} k}
  {Φ : C × J ⥤ LocallyTrivialTorsor k H}
  {BG : Prestack k} {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {N : Over (animatedAlgebras k : SSet.{u + 1})}
  {ρ : arrowTriples N.hom (𝟙 _) ⟶ N.left}
  {hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
  {u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ mappingFibration N BG.obj}

/-- The product of a simplicial set with a left anodyne map is left anodyne. -/
theorem leftAnodyne_whiskerLeft {K L : SSet.{u}} {i : K ⟶ L} (hi : SSet.leftAnodyne i)
    (A : SSet.{u}) : SSet.leftAnodyne (A ◁ i) := by
  intro E S p hp
  have he : ∀ {Z T : SSet.{u}} (a b : ((⊥ : A.Subcomplex) : SSet.{u}) ⊗ Z ⟶ T), a = b :=
    fun a b => by
      ext n z
      exact z.1.2.elim
  refine ⟨fun {v w} sq => ?_⟩
  obtain ⟨l, hl, -, hl'⟩ := hp.exists_lift_pushoutProduct (⊥ : A.Subcomplex).ι i
    (SSet.leftAnodyne_pushoutObjObjι _ hi) w
    { app := fun _ => ↾fun z => z.1.2.elim
      naturality := fun _ _ _ => by ext z; exact z.1.2.elim } v (he _ _) sq.w (he _ _)
  exact ⟨⟨⟨l, hl', hl⟩⟩⟩

/-- The sections along a part of the second diagram are the restricted sections. -/
theorem whiskerLeft_sectionsAdjunct (G : J' ⥤ J) :
    (nerve C ◁ nerveMap G) ≫ sectionsAdjunct
        (T := Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)) ρ hρ u'
        (tensorArrows (nerveMap r) q (tensorLeft k)) (tensorArrows (nerveMap r) q (tensorRight k))
        (tensorArrows_left_source _ q) (tensorArrows_right_source _ q)
        (tensorArrows_common_target _ q) f =
      sectionsAdjunct (T := Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)) ρ hρ
        ((Over.homMk (nerveMap G) rfl :
          Over.mk (nerveMap (G ⋙ q) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
            Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k)) ≫ u')
        (tensorArrows (nerveMap r) (G ⋙ q) (tensorLeft k))
        (tensorArrows (nerveMap r) (G ⋙ q) (tensorRight k))
        (tensorArrows_left_source _ (G ⋙ q)) (tensorArrows_right_source _ (G ⋙ q))
        (tensorArrows_common_target _ (G ⋙ q)) f := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ adjunctMap f) ?_)
  refine triples_ext ?_ ?_ ?_
  · simp only [Category.assoc, sectionsTriple, triplesLift_point]
    exact whiskerLeft_fst _ _
  · simp only [Category.assoc, sectionsTriple, triplesLift_arrow]
    rfl
  · simp only [Category.assoc, sectionsTriple, triplesLift_end, movedPoint]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ρ) ?_)
    refine triples_ext ?_ ?_ ?_
    · simp only [Category.assoc, triplesLift_point]
      exact whiskerLeft_snd_assoc _ _ _
    · simp only [Category.assoc, triplesLift_arrow]
      rfl
    · simp only [Category.assoc, triplesLift_end]
      rfl

/-- **A map classifies a family when it does so along an initial part of the second diagram.** -/
theorem isClassifyingFamily_of_leftAnodyne (G : J' ⥤ J) (hG : SSet.leftAnodyne (nerveMap G))
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H =
      r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    (hf : IsClassifyingFamily r (G ⋙ q) ψ ρ hρ
      ((Over.homMk (nerveMap G) rfl :
          Over.mk (nerveMap (G ⋙ q) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
            Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k)) ≫ u')
      ((𝟭 C).prod G ⋙ Φ) f) :
    IsClassifyingFamily r q ψ ρ hρ u' Φ f := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨K, hK₀, hK₁, hK⟩ := hf
  let s := sectionsAdjunct (T := Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)) ρ hρ
    u' (tensorArrows (nerveMap r) q (tensorLeft k)) (tensorArrows (nerveMap r) q (tensorRight k))
    (tensorArrows_left_source _ q) (tensorArrows_right_source _ q)
    (tensorArrows_common_target _ q) f
  have hs : s ≫ BG.obj.hom = tensorValuesMap (nerveMap r) q :=
    (sectionsAdjunct_hom _ _ _ _ _ _ _ _ _).trans (tensorArrows_target _ q _)
  have ht := torsorPoints_hom r q hΦ ψ
  let T' : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (tensorValuesMap (nerveMap r) q)
  let T : Over (animatedAlgebras k : SSet.{u + 1}) :=
    Over.mk ((nerve C ◁ nerveMap G) ≫ tensorValuesMap (nerveMap r) q)
  let g : T ⟶ T' := Over.homMk (nerve C ◁ nerveMap G) rfl
  have e : AreNaturallyEquivalentOver BG.obj.hom (g ≫ Over.homMk s hs : T ⟶ BG.obj).left
      (g ≫ Over.homMk (torsorPoints ψ Φ) ht : T ⟶ BG.obj).left := by
    refine SSet.areNaturallyEquivalentOver_of_overHomotopy (T := T) BG.property K ?_ ?_ ?_
    · exact hK₀.trans (whiskerLeft_sectionsAdjunct G).symm
    · refine hK₁.trans ((torsorPoints_prod G (𝟭 C)).symm.trans ?_)
      exact congrArg (· ≫ torsorPoints ψ Φ) (MonoidalCategory.id_tensorHom _ _)
    · exact hK
  have hg := SSet.isLocalAlong_of_leftAnodyne g (leftAnodyne_whiskerLeft hG _) BG.property
  obtain ⟨L, hL₀, hL₁, hL, -⟩ := (hg.areNaturallyEquivalentOver BG.property
    (f := Over.homMk s hs) (f' := Over.homMk (torsorPoints ψ Φ) ht)
      e).exists_invertibleTransformation
  exact ⟨L, hL₀, hL₁, hL.trans (congrArg (fst _ _ ≫ ·) hs)⟩

variable (q) in
/-- The objects of a diagram of algebras, among the maps out of its algebras. -/
def identityArrows : J ⥤ Comma q (𝟭 (CommAlgCat.{u} k)) where
  obj j := ⟨j, q.obj j, 𝟙 _⟩
  map a := { left := a, right := q.map a }

variable (q) in
/-- Every map out of an algebra of the diagram starts at an identity. -/
def fromIdentityArrows : Comma.fst q (𝟭 (CommAlgCat.{u} k)) ⋙ identityArrows q ⟶ 𝟭 _ where
  app x :=
    { left := 𝟙 _
      right := x.hom
      w := congrArg (· ≫ x.hom) (q.map_id x.left) }
  naturality _ _ a :=
    CommaMorphism.ext ((Category.comp_id a.left).trans (Category.id_comp a.left).symm) a.w

variable (q) in
/-- The objects are an initial part. -/
theorem leftAnodyne_nerveMap_identityArrows : SSet.leftAnodyne (nerveMap (identityArrows q)) := by
  have : Mono (nerveMap (identityArrows q)) :=
    mono_of_mono_fac (show nerveMap (identityArrows q) ≫ nerveMap (Comma.fst q (𝟭 _)) = 𝟙 _
      from rfl)
  refine SSet.leftAnodyne_of_deformation _ (nerveMap (Comma.fst q (𝟭 _)))
    (nerveHomotopy (fromIdentityArrows q)) (fst _ _) ?_ ?_ ?_
  · exact (ι₀_nerveHomotopy _).trans rfl
  · exact ι₁_nerveHomotopy (fromIdentityArrows q)
  · rw [whiskerRight_nerveMap_comp_nerveHomotopy]
    exact ((nerveHomotopy_id (identityArrows q)).symm.trans (congrArg nerveHomotopy (by
      ext c
      · rfl
      · rfl))).trans rfl

/-- The tensor product with the ground field. -/
theorem rightUnitor_hom_tensorLeft (A : CommAlgCat.{u} k) :
    (ρ_ A).hom ≫ (DerivedGeometry.tensorLeft k).app (A, 𝟙_ (CommAlgCat.{u} k)) = 𝟙 _ :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext
    (AlgHom.ext fun a => congrArg (· ⊗ₜ[k] (1 : k)) (one_smul k a)) (Algebra.ext_id _ _ _))

/-- **Families of torsors at a point of an algebra of the diagram.**  Evaluated at a suitable
section, a map classifying a family of torsors is the family at `j`, pushed along the evaluation at
a point over the ground field. -/
theorem exists_section_classifying (hN : SSet.leftFibrations N.hom)
    (hρc : constTriple N.hom (𝟙 _) ≫ ρ = pullback.fst N.hom (𝟙 _)) (j : J)
    (ε : q.obj j ⟶ 𝟙_ (CommAlgCat.{u} k)) :
    ∃ σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ N,
      ∀ {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
        {Φ : C × J ⥤ LocallyTrivialTorsor k H},
        Φ ⋙ LocallyTrivialTorsor.forget k H =
            r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) →
        ∀ {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
          mappingFibration N BG.obj}, IsClassifyingFamily r q ψ ρ hρ u' Φ f →
        ∀ {G : C ⥤ LocallyTrivialTorsor k H}, G ⋙ LocallyTrivialTorsor.forget k H = r →
        ∀ θ : Prod.sectL C j ⋙ Φ ⟶ G,
          (∀ c, HEq ((LocallyTrivialTorsor.forget k H).map (θ.app c))
            ((r.obj c ◁ ε) ≫ (ρ_ (r.obj c)).hom)) →
          AreNaturallyEquivalentOver BG.obj.hom (f ≫ evalSection σ BG.obj).left
            (nerveMap G ≫ ψ.left) := by
  let w := animatedAlgebras.ofAlgebraFunctor k
  let T := identityArrows q
  let q' : Comma q (𝟭 (CommAlgCat.{u} k)) ⥤ CommAlgCat.{u} k := Comma.snd q (𝟭 _)
  have := leftAnodyne_nerveMap_identityArrows q N.hom hN
  have sq : CommSq u'.left (nerveMap T) N.hom (nerveMap q' ≫ w) := ⟨Over.w u'⟩
  let v : Over.mk (nerveMap q' ≫ w) ⟶ N := Over.homMk sq.lift sq.fac_right
  have hv : (Over.homMk (nerveMap T) rfl : Over.mk (nerveMap (T ⋙ q') ≫ w) ⟶
      Over.mk (nerveMap q' ≫ w)) ≫ v = u' := Over.OverMorphism.ext sq.fac_left
  let i₀ : Comma q (𝟭 (CommAlgCat.{u} k)) := ⟨j, 𝟙_ _, ε⟩
  obtain ⟨σ, hσ, hσ₀⟩ := LeftClass.exists_section hN (isStronglyInitial_ofAlgebraFunctor_ground k)
    (t := v.left.app (op ⦋0⦌) (nerveEquiv.symm i₀))
    (ConcreteCategory.congr_hom (congr_app (Over.w v) (op ⦋0⦌)) (nerveEquiv.symm i₀))
  refine ⟨Over.homMk σ hσ, fun {C} _ {r Φ} hΦ {f} hf {G} hG θ hθ => ?_⟩
  subst hG
  let r := G ⋙ LocallyTrivialTorsor.forget k H
  -- the family pushed along all maps out of the algebras of the diagram
  let P : C × Comma q (𝟭 (CommAlgCat.{u} k)) ⥤ C × J := (𝟭 C).prod (Comma.fst q (𝟭 _))
  let β : (P ⋙ Φ) ⋙ LocallyTrivialTorsor.forget k H ⟶
      r.prod q' ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) :=
    eqToHom (congrArg (P ⋙ ·) hΦ) ≫ Functor.whiskerRight
      (NatTrans.prod (𝟙 r) (Comma.natTrans q (𝟭 _)) : r.prod (Comma.fst q (𝟭 _) ⋙ q) ⟶ r.prod q')
      (MonoidalCategory.tensor (CommAlgCat.{u} k))
  have hβ : ∀ z, β.app z = eqToHom (CategoryTheory.Functor.congr_obj hΦ (P.obj z)) ≫
      (r.obj z.1 ◁ z.2.hom) := fun z =>
    congrArg₂ (· ≫ ·) (eqToHom_app _ _) (MonoidalCategory.id_tensorHom _ _)
  let Φ' : C × Comma q (𝟭 (CommAlgCat.{u} k)) ⥤ LocallyTrivialTorsor k H :=
    LanglandsSpectral.LocallyTrivialTorsor.pushDiagram (P ⋙ Φ) β
  have hΦ' : Φ' ⋙ LocallyTrivialTorsor.forget k H =
      r.prod q' ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) := rfl
  have hf' : IsClassifyingFamily r q' ψ ρ hρ v Φ' f := by
    refine isClassifyingFamily_of_leftAnodyne T (leftAnodyne_nerveMap_identityArrows q) hΦ' ?_
    rw [hv]
    have h₁ : ((𝟭 C).prod T ⋙ Φ') ⋙ LocallyTrivialTorsor.forget k H =
      r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) := rfl
    refine (isClassifyingFamily_iff_π₀ h₁).2 (((isClassifyingFamily_iff_π₀ hΦ).1 hf).trans
      (π₀_mk_torsorPoints_eq_of_natTrans hΦ h₁ (Functor.whiskerLeft ((𝟭 C).prod T)
        (LanglandsSpectral.LocallyTrivialTorsor.toPushDiagram (P ⋙ Φ) β)) fun a => ?_))
    refine (hβ _).trans ?_
    exact (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  -- the torsors at the point
  have hθ' : ∀ c, (θ.app c).base = eqToHom (CategoryTheory.Functor.congr_obj hΦ (c, j)) ≫
      ((G.obj c).base ◁ ε) ≫ (ρ_ (G.obj c).base).hom := fun c =>
    eq_of_heq ((hθ c).trans (eqToHom_comp_heq _ _).symm)
  have key : ∀ c, ∃ g : G.obj c ⟶ Φ'.obj (c, i₀),
      g.base = (DerivedGeometry.tensorLeft k).app ((G.obj c).base, 𝟙_ (CommAlgCat.{u} k)) ∧
        θ.app c ≫ g = LanglandsSpectral.LocallyTrivialTorsor.pushHom (Φ.obj (c, j))
          (β.app (c, i₀)) := fun c =>
    LanglandsSpectral.LocallyTrivialTorsor.exists_hom_comp_eq _ _ _ (by
      refine Eq.trans ?_ (hβ (c, i₀)).symm
      refine (congrArg (· ≫ _) (hθ' c)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_)))
      exact (congrArg (_ ≫ ·) (rightUnitor_hom_tensorLeft _)).trans (Category.comp_id _))
  choose g hg hθg using key
  refine areNaturallyEquivalentOver_evalSection_classifying ψ hρc hf' (Over.homMk σ hσ) i₀ hσ₀.symm
    (G := G) rfl hΦ' ⟨g, fun c c' a => ?_⟩ (fun c => heq_of_eq (hg c)) fun c => ?_
  · refine LanglandsSpectral.LocallyTrivialTorsor.hom_ext_of_comp (θ.app c) ?_ ?_
    · change (G.map a).base ≫ (g c').base = (g c).base ≫ _
      rw [hg, hg]
      exact (DerivedGeometry.tensorLeft k).naturality (X := ((G.obj c).base, 𝟙_ _))
        (Y := ((G.obj c').base, 𝟙_ _)) ((G.map a).base, 𝟙 _)
    · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g c') (θ.naturality a).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hθg c'))))).trans ?_
      refine Eq.trans ?_ ((congrArg (· ≫ Φ'.map ((a, 𝟙 i₀) : (c, i₀) ⟶ (c', i₀)))
        (hθg c)).symm.trans (Category.assoc _ _ _))
      exact (LanglandsSpectral.LocallyTrivialTorsor.pushHom_pushMap (P ⋙ Φ) β
        ((a, 𝟙 i₀) : (c, i₀) ⟶ (c', i₀))).symm
  · exact ⟨(ρ_ _).hom, CommAlgCat.hom_ext (AlgHom.ext fun x => one_smul k x),
      rightUnitor_hom_tensorLeft _⟩

end SatakeTheory.CoarseFunctor

end
