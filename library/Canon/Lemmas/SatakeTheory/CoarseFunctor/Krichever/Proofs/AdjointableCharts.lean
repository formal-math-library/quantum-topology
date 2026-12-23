import Canon.DerivedGeometry.SchemeStack.Proofs.PointsClauses
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SchemeStackOpenImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Graph
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ProperScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ForgetfulSquare

/-!
# Charts of affine opens are universally left adjointable

The stack of a proper scheme `X` is universally left adjointable over the de Rham prestack of `X`.
Its points over the de Rham prestack of an open `W` are those that land in `W`.  When `W` is affine
these have an initial one, so this part of the stack is the chart of `W`.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversallyLeftAdjointable_chart`: every chart of `W`.
* `SatakeTheory.CoarseFunctor.exists_chartAt`: there is one.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open LanglandsTheory.CrystalPoint (dgPoint finiteTypePoints ofReductionPoint openDeRham
  schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-! ### Initial vertices of full subcomplexes -/

/-- Initial vertices of a full subcomplex are initial in a discrete left fibration with injective
vertices whose image lies in it. -/
theorem isStronglyInitial_of_discrete {A B : SSet.{u}} {i : A ⟶ B} (hi : IsDiscreteLeftFibration i)
    (hinj : Function.Injective (i.app (op ⦋0⦌))) {P : Set (B _⦋0⦌)} (hP : ∀ a, i.app _ a ∈ P)
    {x : A _⦋0⦌} {b : B _⦋0⦌} (hb : i.app _ x = b) {h}
    (hx : IsStronglyInitial (X := (InfinityCat.fullSubcomplex B P : SSet.{u})) ⟨b, h⟩) :
    IsStronglyInitial x := by
  subst hb
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hx n (Subcomplex.lift (σ ≫ i) (range_le_fullSubcomplex _ fun z =>
    hP (σ.app _ z))) (Subtype.ext (congrArg (i.app _) hσ))
  let t : Δ[n + 1] ⟶ B := τ ≫ (InfinityCat.fullSubcomplex B P).ι
  have ht : ∂Δ[n + 1].ι ≫ t = σ ≫ i :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hτ).trans (Subcomplex.lift_ι _ _))
  have h₀ : i.app _ x = vertexOf (SSet.yonedaEquiv t) 0 := by
    rw [vertexOf_yonedaEquiv, ← hσ]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) (boundaryVertex n 0)).symm
  obtain ⟨y, ⟨hy, -⟩, -⟩ := hi (n + 1) _ x h₀
  have e : (∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm y) ≫ i = σ ≫ i := by
    rw [Category.assoc, ← ht]
    refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy]
  exact ⟨SSet.yonedaEquiv.symm y, hi.hom_ext e fun v =>
    hinj (ConcreteCategory.congr_hom (NatTrans.congr_app e _) v)⟩

/-- Vertices equivalent to an initial vertex of a full subcomplex are initial in it. -/
theorem isStronglyInitial_fullSubcomplex_of_invStruct {B : SSet.{u}} [Quasicategory B]
    {P : Set (B _⦋0⦌)} {a b : B _⦋0⦌} {e : Edge a b} (I : e.InvStruct) {ha}
    (h : IsStronglyInitial (X := (InfinityCat.fullSubcomplex B P : SSet.{u})) ⟨a, ha⟩) (hb) :
    IsStronglyInitial (X := (InfinityCat.fullSubcomplex B P : SSet.{u})) ⟨b, hb⟩ := by
  have he := mem_fullSubcomplex_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 ha)
    ((vertex_mem_fullSubcomplex_iff _).1 hb)
  let e' : Edge (X := (InfinityCat.fullSubcomplex B P : SSet.{u})) ⟨a, ha⟩ ⟨b, hb⟩ :=
    Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have I' : IsInvertibleEdge e' := isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (X := (InfinityCat.fullSubcomplex B P : SSet.{u})) ⟨e.edge, he⟩) rfl
    (isInvertibleEdge_fullSubcomplex _
      (isInvertibleEdge_of_edge_eq (f := e) rfl (isInvertibleEdge_of_invStruct I)))
  exact h.of_invStruct I'.nonempty_invStruct.some

variable {k : Type u} [Field k]

/-! ### The points of the stack over an open -/

/-- Quotients by nilradicals are surjective on spectra. -/
theorem surjective_comap_of_ker {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (h : Function.Surjective f.hom ∧ RingHom.ker f.hom = nilradical (R : Type u)) :
    Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom) := by
  rw [← Set.range_eq_univ]
  refine (range_comap_of_surjective S f.hom.toRingHom h.1).trans ?_
  rw [show RingHom.ker f.hom.toRingHom = nilradical R from h.2, PrimeSpectrum.zeroLocus_nilradical]

/-- The points of the de Rham prestack of an open land in it. -/
theorem pointRange_openDeRham {X : Over (Spec (CommRingCat.of k))} (W : X.left.Opens)
    (w : (schemePrestack (openOver W)).deRham.points _⦋0⦌) :
    ClosedSupport.pointRange (nerveEquiv (((fibreProduct (schemePrestack X).pointsProjection
      (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _).app _
        ((Hom.points (openDeRham W)).app _ w))) ⊆ W := by
  obtain ⟨⟨x, a⟩, h⟩ := w
  rintro _ ⟨q, rfl⟩
  exact ((nerveEquiv x).2.left q).2

section Locus

variable {X : Over (Spec (CommRingCat.of k))} {Y : Prestack k}
  {η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj}

/-- Every classical point is that of a point of the scheme, up to an edge. -/
theorem exists_edge_classicalPoints (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η))
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve X}
    (he : schemeOnClassicalPoints η ≫ e = 𝟙 _) (v : (classicalPoints Y.obj).left _⦋0⦌) :
    ∃ t : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements,
      Nonempty (Edge ((schemeOnClassicalPoints η).app _ (nerveEquiv.symm t)) v) ∧
        ClosedSupport.pointRange t ⊆ ClosedSupport.pointRange (nerveEquiv (e.app _ v)) := by
  obtain ⟨_, _, G, -, h⟩ := hcl
  obtain ⟨d, hd⟩ := h.exists_edge v
  obtain ⟨I⟩ := hd.nonempty_invStruct
  refine ⟨nerveEquiv (G.app _ v), ⟨d.ofEq (congrArg ((schemeOnClassicalPoints η).app _)
    (nerveEquiv.symm_apply_apply _).symm) rfl⟩, ?_⟩
  have ha : e.app _ ((G ≫ schemeOnClassicalPoints η).app _ v) = G.app _ v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌)) (G.app _ v)
  exact ClosedSupport.pointRange_subset (nerve.homEquiv ((I.inv.map e).ofEq rfl ha))

/-- The passage of points to reductions is surjective on spectra. -/
theorem surjective_comap_component {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hθ : animatedAlgebras.IsReductionTransformation k θ) {H : Y.points ⊗ Δ[1] ⟶ Y.points}
    (hH : H ≫ Y.proj = Y.proj ▷ Δ[1] ≫ θ) {g : Y.points ⟶ Y.points} (h₀ : ι₀ ≫ H = 𝟙 _)
    (h₁ : ι₁ ≫ H = g) (x : Y.points _⦋0⦌) :
    Function.Surjective (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) Y.proj
      (MapEdge.component H h₀ h₁ x)).hom.toRingHom) := by
  have h : Y.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) =
      SSet.yonedaEquiv (lift (SSet.const (Y.proj.app _ x)) (𝟙 Δ[1]) ≫ θ) := by
    rw [← HoCat.component_comp_map H Y.proj x, hH, HoCat.component_whiskerRight]
  have key : ∀ x y : ComposableArrows (CommAlgCat.{u} k) 1, x = y →
      Function.Surjective y.hom.hom ∧ RingHom.ker y.hom.hom = nilradical y.left →
      Function.Surjective x.hom.hom ∧ RingHom.ker x.hom.hom = nilradical x.left := by
    rintro _ _ rfl h
    exact h
  let e := (MapEdge.component H h₀ h₁ x).map (Y.proj ≫ animatedAlgebras.piZero k)
  have he : Function.Surjective e.edge.hom.hom ∧ RingHom.ker e.edge.hom.hom =
      nilradical e.edge.left :=
    key e.edge ((animatedAlgebras.piZero k).app _
      (SSet.yonedaEquiv (lift (SSet.const (Y.proj.app _ x)) (𝟙 Δ[1]) ≫ θ)))
      (congrArg (fun z => (animatedAlgebras.piZero k).app _ z) h) (hθ.2.2 (Y.proj.app _ x))
  exact surjective_comap_of_ker _ (surjective_and_ker_eq_nilradical_homEquiv he)

/-- **Points of the stack of a scheme land where their classical points do.** -/
theorem mem_pointLocus_of_pointRange
    (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η))
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve X}
    (he : schemeOnClassicalPoints η ≫ e = 𝟙 _)
    {f : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) Y.proj x)) ⟶ X}
    (c : ∀ t : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements,
      pointRing (animatedAlgebras.piZero k) Y.proj
        (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.1)
    (hf : ∀ x y (d : SSet.Edge x y),
      (algSpec _).map (pointMap (animatedAlgebras.piZero k) Y.proj d).op ≫ f x = f y)
    (hfc : ∀ t, f (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) =
      (algSpec _).map (c t).inv.op ≫ t.2)
    {s : Y ⟶ deRham Y} (hs : IsToDeRham s) {W : Set X.left} {x : Y.points _⦋0⦌}
    (hx : ClosedSupport.pointRange (nerveEquiv (e.app _
      ((ClosedSupport.deRhamClassicalPoint Y).app _ ((Hom.points s).app _ x)))) ⊆ W) :
    x ∈ pointLocus f W := by
  obtain ⟨θ, hθ, H, hH, h₀, h₁⟩ := hs
  obtain ⟨t, ⟨d⟩, ht⟩ := exists_edge_classicalPoints hcl he
    ((ClosedSupport.deRhamClassicalPoint Y).app _ ((Hom.points s).app _ x))
  have h : η.left.app (op ⦋0⦌) (nerveEquiv.symm t) ∈ pointLocus f W := by
    change Set.range (f _).left ⊆ W
    rw [hfc t]
    rintro _ ⟨q, rfl⟩
    exact hx (ht ⟨_, rfl⟩)
  have h' := pointLocus_edge hf
    (d.map ((fibreProduct Y.proj (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ fst _ _)) h
  rintro _ ⟨q, rfl⟩
  obtain ⟨q', rfl⟩ := surjective_comap_component hθ hH h₀ h₁ x q
  exact h' ⟨q', (apply_left_comap hf (MapEdge.component H h₀ h₁ x) q').symm⟩

end Locus

/-! ### The charts -/

variable [CharZero k]

/-- **Charts of open parts**: a prestack over an open part of a discrete prestack is universally
left adjointable when its initial point is that of the part of such a prestack over it. -/
theorem isUniversallyLeftAdjointable_of_open {U V T S : Prestack k}
    (hT : IsDiscreteLeftFibration T.proj) (hS : IsDiscreteLeftFibration S.proj) {g : S ⟶ T}
    [Mono (Hom.points g)] {c : V ⟶ T} (H : IsUniversallyLeftAdjointable c)
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) {d : U ⟶ S}
    {z : (dgPoints V : SSet.{u + 1}) _⦋0⦌}
    (hz : (dgPointsMap c).app _ z = (dgPointsMap (d ≫ g)).app _ y) {P : Set (V.points _⦋0⦌)}
    (hP : ∀ (x : V.points _⦋0⦌) (w : S.points _⦋0⦌),
      (Hom.points c).app _ x = (Hom.points g).app _ w → x ∈ P) {h}
    (hi : IsStronglyInitial (X := (InfinityCat.fullSubcomplex V.points P : SSet.{u + 1}))
      ⟨z.1.1, h⟩) :
    IsUniversallyLeftAdjointable d := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hg : IsDiscreteLeftFibration (Hom.points g) :=
    hT.of_comp ((Hom.points_proj g).symm ▸ hS)
  have sq := fibreProduct.isPullback_of_discrete hT c g
  have : Mono (Hom.points (fibreProduct.fst c g)) := MorphismProperty.of_isPullback
    (P := MorphismProperty.monomorphisms SSet.{u + 1}) sq.flip (.infer_property _)
  obtain ⟨t, ht, ht'⟩ := ((Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 z.1.1 ((Hom.points d).app _ y.1.1)
      (congrArg (fun a => a.1.1) hz)
  have hp : (fibreProduct c g).proj.app _ t = (toAnimated k).app _ z.1.2 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (fibreProduct.fst c g))
      (op ⦋0⦌)) t).symm.trans ((congrArg (V.proj.app _) ht).trans z.2)
  let z' : (dgPoints (fibreProduct c g) : SSet.{u + 1}) _⦋0⦌ := ⟨(t, z.1.2), hp⟩
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (fibreProduct c g).points :=
    have := (fibreProduct c g).2.innerFibration
    SSet.quasicategory_of_innerFibration (fibreProduct c g).proj
  have hz' : IsStronglyInitial z' :=
    (AnimatedEquivalence.isEquivalence_dgPoints_fst (fibreProduct c g)).isStronglyInitial_of_app
      (isStronglyInitial_of_discrete (hg.of_isPullback sq.flip)
        ((mono_iff_injective _).1 inferInstance)
        (fun a => hP _ ((Hom.points (fibreProduct.snd c g)).app _ a)
          (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) a)) ht hi)
  obtain ⟨v, hv, hvd⟩ := exists_isPointwiseEquivalence_comp_eq hS hy hz' (d := d)
    (c := fibreProduct.snd c g)
    (Subtype.ext (Prod.ext ht'.symm (congrArg (fun a => a.1.2) hz).symm))
  exact (H.baseChange g).of_square hv (isPointwiseEquivalence_id _)
    (hvd.trans (Category.comp_id _).symm)

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : X.left.Opens}
  {p : ReductionPoint X} [_root_.IsReduced p.1.obj] [IsOpenImmersion p.2.left]
  (hW : Set.range p.2.left = W)

include hW

/-- **Charts of affine opens of proper schemes** are universally left adjointable over the de Rham
prestacks of these opens. -/
theorem isUniversallyLeftAdjointable_chart {U : Prestack k}
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    {d : U ⟶ (schemePrestack (openOver W)).deRham}
    (hd : (dgPointsMap (d ≫ openDeRham W)).app _ y = dgPoint ((ofReductionPoint X).obj p)) :
    IsUniversallyLeftAdjointable d := by
  obtain ⟨F, θ, hθ, -, hcl⟩ := exists_schemeStacks_points k
  obtain ⟨s, hs⟩ := exists_isToDeRham (F.obj X)
  obtain ⟨e, φ, -, he, -, hφ⟩ :=
    LanglandsSpectral.RankOne.exists_deRham_classicalPoints (θ.app X) (hcl X)
  have H : IsUniversallyLeftAdjointable (s ≫ φ) := isUniversallyLeftAdjointable_toSchemeDeRham
    ⟨inferInstance, inferInstance, inferInstance⟩ (s ≫ φ)
      (isUniversallyLeftAdjointable_toPoint_schemeStack hθ X)
  obtain ⟨f, c, hf, hc, hfc⟩ := exists_pointFunction_schemeOnClassicalPoints (θ.app X) (hcl X)
  obtain ⟨i, hi⟩ := exists_toReductionPoint_eq p
  obtain ⟨z, E, ⟨I⟩, hz⟩ := exists_dgPoint_schemeStack hθ hs (toDgPoints_comp_dgPointsMap he hφ)
    ⟨p.1, i.hom ≫ p.2⟩
  let j := i.hom ≫ p.2
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (i.hom.left ≫ p.2.left))
  have hj : Set.range j.left = W := (i.hom.left.surjective.range_comp p.2.left).trans hW
  obtain ⟨h, hj'⟩ := LanglandsSpectral.isStronglyInitial_image_of_isOpenImmersion (hθ X) c hf hc
    hfc j
  have := LanglandsTheory.CrystalPoint.mono_schemePoints_openι W
  have := mono_points_functorDeRham ((Scheme.schemePoints (CommRingCat.of k)).map (openι W))
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (F.obj X).points :=
    have := (F.obj X).2.innerFibration
    SSet.quasicategory_of_innerFibration (F.obj X).proj
  refine isUniversallyLeftAdjointable_of_open (isDiscreteLeftFibration_functorDeRham _)
    (isDiscreteLeftFibration_functorDeRham _) H hy (z := z)
    (hz.trans ((congrArg (fun q => dgPoint ((ofReductionPoint X).obj q)) hi).trans hd.symm))
    (P := pointLocus f (Set.range j.left)) (fun x w hx => ?_)
    (isStronglyInitial_fullSubcomplex_of_invStruct (B := (F.obj X).points) I hj'
      ((vertex_mem_fullSubcomplex_iff _).2
        (pointLocus_edge hf E ((vertex_mem_fullSubcomplex_iff _).1 h))))
  refine mem_pointLocus_of_pointRange (hcl X) he c hf hfc hs ?_
  have hx' : (Hom.points φ).app (op ⦋0⦌) ((Hom.points s).app _ x) =
      (Hom.points (openDeRham W)).app _ w := hx
  have h' := (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋0⦌))
    ((Hom.points s).app _ x)).symm.trans (congrArg (((fibreProduct
      (schemePrestack X).pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫
        fst _ _).app _) hx')
  exact (congrArg (fun v => ClosedSupport.pointRange (nerveEquiv v)) h').le.trans
    ((pointRange_openDeRham W w).trans hj.ge)

/-- **The chart of an affine open at its classical point.** -/
theorem exists_chartAt :
    ∃ (U : Prestack k) (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌)
      (d : U ⟶ (schemePrestack (openOver W)).deRham), IsStronglyInitial y ∧
        (dgPointsMap (d ≫ openDeRham W)).app _ y =
          (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm p) ∧
        IsUniversallyLeftAdjointable d ∧ leftFibrations (Hom.points d) := by
  obtain ⟨U, y, d, hy, hd⟩ := exists_openDeRham_chart p hW.le
  exact ⟨U, y, d, hy, hd.trans (finiteTypePoints_app p).symm,
    isUniversallyLeftAdjointable_chart hW hy hd,
    (isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp (Hom.points_proj d) U.2⟩

end SatakeTheory.CoarseFunctor

end
