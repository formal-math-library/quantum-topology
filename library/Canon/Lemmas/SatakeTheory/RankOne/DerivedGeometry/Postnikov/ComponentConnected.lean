import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteComparison
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.ConstantFamily

/-!
# Points over a split extension that lead to one component are joined

Let `X` be a left fibration local along a cone on a cospan and `σ` a section over the diagram.
When the loops at the value of `σ` over the end are connected, the points over the apex that lead
to the components of `σ` form one component.  Over the square of `T ⊕ N[m]`: the points over
`T ⊕ N[m]` whose images over the quotient lie in the component of the value of a section `c` lie
in the component of its value, as soon as the loops at that value over `T ⊕ N[m + 1]` are
connected.

## Main results

* `SSet.π₀_mk_eq_of_mem_fibreComponents`
* `DerivedGeometry.π₀_mk_eq_squareZeroShift_of_transports`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.LeftLocalization
open SSet (overFibreMap leftFibrations hoObj edgeClass)

noncomputable section

namespace SatakeTheory.RankOne.SSet

open _root_.SSet

variable {B : SSet.{u}} {C : Type u} [SmallCategory C] [Quiver.IsThin C]
  {X : Over B} {d : nerve C ⟶ B} {σ : Over.mk d ⟶ X}
  {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ nerve C} [Mono D]

/-- **The points over the apex leading to the components of a section are joined** when the loops
at its value over the end are connected. -/
theorem π₀_mk_eq_of_mem_fibreComponents (hX : leftFibrations X.hom)
    (hj : IsLocalAlong (Over.homMk D : Over.mk (D ≫ d) ⟶ Over.mk d) X) {t' : (nerve C) _⦋0⦌}
    (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ nerve C))
    (h : Subsingleton (π₀ (HigherCat.hoPullback
      (sectionPoint d σ (D.app _ (cospanVertex WalkingCospan.one)))
      (sectionPoint d σ (D.app _ (cospanVertex WalkingCospan.one))))))
    {x x' : (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ t'))) _⦋0⦌}
    (hx : x ∈ fibreComponents d D (alongDiagramSection d σ) t')
    (hx' : x' ∈ fibreComponents d D (alongDiagramSection d σ) t') :
    π₀.mk x = π₀.mk x' := by
  let s := alongDiagramSection d σ
  have hA := leftFibrations_alongDiagram (d := d) hX
  have hP : leftFibrations (componentFibration D s).hom :=
    leftFibrations_componentPoints hA
  -- the section has its values in the components
  have hs : ∀ c, s.left.app (op ⦋0⦌) c ∈ componentPoints D s :=
    componentPoints_of_section hA s fun l ↦
      (mem_componentPoints_iff hA (hom_app_section _)).2 ⟨Edge.id _⟩
  let s' : Over.mk (𝟙 (nerve C)) ⟶ componentFibration D s :=
    Over.homMk (Subcomplex.lift s.left (range_le_fullSubcomplex _ hs))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (alongDiagram d X).hom)
        (Subcomplex.lift_ι _ _)).trans (Over.w s)))
  have hl : IsLocalAlong (cospanToIndex D) (componentFibration D s) := by
    have : Mono (cospanToIndex (C := C) D).left := inferInstanceAs (Mono D)
    exact (restricts_iff_isLocalAlong hP _).1
      (restricts_componentFibration_of_isLocalAlong hX hj)
  have hend : ∀ w : Δ[0] ⟶ pullback (componentFibration D s).hom
      (SSet.const (X := Δ[0]) (D.app _ (cospanVertex WalkingCospan.one))),
      w ≫ pullback.fst _ _ = SSet.const
        ((s' ≫ 𝟙 _).left.app _ (D.app _ (cospanVertex WalkingCospan.one))) →
      Subsingleton (π₀ (HigherCat.hoPullback w w)) := by
    intro w hw
    let v := D.app (op ⦋0⦌) (cospanVertex WalkingCospan.one)
    let e := componentFibreIso d D s v
    let ι := (InfinityCat.fullSubcomplex _ (fibreComponents d D s v)).ι
    have hwσ : (w ≫ e.hom) ≫ ι = sectionPoint d σ v := by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp only [e, ι, Category.assoc]
      rw [← Category.assoc e.hom, componentFibreIso_hom_ι, pullback.lift_fst,
        ← Category.assoc w (pullback.fst _ _), hw, pullback.lift_fst]
      rw [Category.comp_id, SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const ?_
      change (s.left ≫ pullback.fst X.hom d).app _ v = σ.left.app _ v
      rw [show s.left ≫ pullback.fst X.hom d = σ.left from pullback.lift_fst _ _ _]
    have h₁ : Subsingleton (π₀ (HigherCat.hoPullback ((w ≫ e.hom) ≫ ι) ((w ≫ e.hom) ≫ ι))) := by
      rw [hwσ]
      exact h
    have := kanComplex_fibre_of_leftFibration hX (d.app _ v)
    have := InfinityCat.kanComplex_fullSubcomplex
      (X := pullback X.hom (SSet.const (X := Δ[0]) (d.app _ v))) (fibreComponents d D s v)
    have := kanComplex_fibre_of_leftFibration hP v
    have := HigherCat.kanComplex_stdSimplex_zero.{u}
    have h₂ : Subsingleton (π₀ (HigherCat.hoPullback (w ≫ e.hom) (w ≫ e.hom))) :=
      (HigherCat.isWeakEquivalence_of_isIso
        (HigherCat.hoPullback.map (f := w ≫ e.hom) (g := w ≫ e.hom) (f' := (w ≫ e.hom) ≫ ι)
          (g' := (w ≫ e.hom) ≫ ι) (𝟙 _) (𝟙 _) ι (Category.id_comp _).symm
          (Category.id_comp _).symm)).bijective_mapπ₀.1.subsingleton
    exact (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0])
      (HigherCat.isWeakEquivalence_of_isIso e.hom) (f := w) (g := w)
      (Category.id_comp _).symm (Category.id_comp _).symm).bijective_mapπ₀.1.subsingleton
  have : Subsingleton (π₀ (pullback (componentFibration D s).hom
      (SSet.const (X := Δ[0]) (D.app _ (ComposableArrows.mk₀
        (AsSmall.up.obj WalkingCospan.left)))))) := subsingleton_π₀_componentPoints hA _
  have : Subsingleton (π₀ (pullback (componentFibration D s).hom
      (SSet.const (X := Δ[0]) (D.app _ (ComposableArrows.mk₀
        (AsSmall.up.obj WalkingCospan.right)))))) := subsingleton_π₀_componentPoints hA _
  have key := IsLocalAlong.subsingleton_range_mapπ₀_apex (T' := Over.mk (𝟙 (nerve C))) hP hP hl
    ht' (𝟙 (componentFibration D s)) s' hend
  -- back to the fibre
  let e := componentFibreIso d D s t'
  let lift : ∀ {y}, y ∈ fibreComponents d D s t' →
      (InfinityCat.fullSubcomplex (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ t')))
        (fibreComponents d D s t') : SSet.{u}) _⦋0⦌ :=
    fun {y} hy ↦ ⟨y, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hy⟩
  have hid : overFibreMap (𝟙 (componentFibration D s)) t' = 𝟙 _ :=
    pullback.hom_ext (by simp [overFibreMap, pullback.map])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hcomp : ∀ {y} (hy : y ∈ fibreComponents d D s t'),
      π₀.mk (e.inv.app _ (lift hy)) ∈ Set.range (mapπ₀ (overFibreMap
        (𝟙 (componentFibration D s)) t')) := fun {y} hy ↦
    ⟨π₀.mk (e.inv.app _ (lift hy)), by rw [hid, mapπ₀_id_apply]⟩
  have he := congrArg (mapπ₀ (e.hom ≫ (InfinityCat.fullSubcomplex _ _).ι))
    (key (hcomp hx) (hcomp hx'))
  rw [mapπ₀_mk, mapπ₀_mk] at he
  have hfix : ∀ {y} (hy : y ∈ fibreComponents d D s t'),
      (e.hom ≫ (InfinityCat.fullSubcomplex _ _).ι).app _ (e.inv.app _ (lift hy)) = y :=
    fun {y} hy ↦ congrArg (fun m ↦ m.app (op ⦋0⦌) (lift hy))
      (e.inv_hom_id_assoc (InfinityCat.fullSubcomplex _ _).ι)
  rwa [hfix hx, hfix hx'] at he

end SatakeTheory.RankOne.SSet

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X : Over (animatedAlgebras k : SSet.{u + 1})}
  (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

/-- **Points over `T ⊕ N[m]` leading to the component of a section.**  They lie in its component
when the loops at its value over `T ⊕ N[m + 1]` are connected. -/
theorem π₀_mk_eq_squareZeroShift_of_transports (hX : leftFibrations X.hom) (m : ℕ)
    (hs : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) X)
    (c : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ X)
    (h : ∀ y : Δ[0] ⟶ algebraFibre X (squareZeroShift k T N (m + 1 : ℕ)),
      y ≫ pullback.fst _ _ = SSet.const
        (c.left.app _ (resolvedPoint (squareZeroShift k T N (m + 1 : ℕ)))) →
      Subsingleton (SSet.π₀ (HigherCat.hoPullback y y)))
    (x : (algebraFibre X (squareZeroShift k T N (m : ℕ))) _⦋0⦌)
    {y : (algebraFibre X (commQuotient (splitSquareZero k T N m).isDGIdeal_ann)) _⦋0⦌}
    (hxy : Transports (resolvedClass
      (commQuotientMap (splitSquareZero k T N m).isDGIdeal_ann)) x y)
    (hy : SSet.π₀.mk y = SSet.π₀.mk (SSet.yonedaEquiv (mappingFibration.sectionFibrePoint c
      (resolvedPoint (commQuotient (splitSquareZero k T N m).isDGIdeal_ann))))) :
    SSet.π₀.mk x = SSet.π₀.mk (SSet.yonedaEquiv (mappingFibration.sectionFibrePoint c
      (resolvedPoint (squareZeroShift k T N (m : ℕ))))) := by
  have := animatedAlgebras.quasicategory k
  let S := splitSquareZero k T N (m : ℤ)
  let d := resolvedDiagram (coneFunctor S.squareCone)
  let D := nerveMap (shapeIncl.{u} WalkingCospan)
  have : Mono D := mono_coneInclusion S.squareCone
  let σ : Over.mk d ⟶ X := Over.homMk (d ≫ c.left) (by
    rw [Category.assoc, Over.w c]
    exact Category.comp_id _)
  have hsp : ∀ v, SSet.sectionPoint d σ v = mappingFibration.sectionFibrePoint c (d.app _ v) :=
    fun v ↦ pullback.hom_ext ((pullback.lift_fst _ _ _).trans
      ((SSet.const_comp _ _).trans (by
        rw [mappingFibration.sectionFibrePoint, pullback.lift_fst, SSet.const_comp]; rfl)))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  -- the loops at the value over the end
  have hone : Subsingleton (SSet.π₀ (HigherCat.hoPullback
      (SSet.sectionPoint d σ (D.app _ (SSet.cospanVertex WalkingCospan.one)))
      (SSet.sectionPoint d σ (D.app _ (SSet.cospanVertex WalkingCospan.one))))) := by
    rw [hsp]
    have key : ∀ b, resolvedPoint S.base = b → Subsingleton (SSet.π₀ (HigherCat.hoPullback
        (mappingFibration.sectionFibrePoint c b) (mappingFibration.sectionFibrePoint c b))) := by
      rintro _ rfl
      refine subsingleton_π₀_loops_algebraFibre_of_bijective hX c
        (splitSquareZero_base_connective T N (Int.natCast_nonneg m))
        (squareZeroShift_connective k T N (Int.natCast_nonneg (m + 1)))
        (splitBaseMap k T N m) (splitBaseMap_bijective k T N _) h _ ?_
      rw [mappingFibration.sectionFibrePoint, pullback.lift_fst, SSet.const_comp]
    exact key _ (squareCone_diagram_app S WalkingCospan.one).symm
  obtain ⟨θ₀, hθ₁, -⟩ := exists_inv_resolvedClass
    (S.cover_connective (squareZeroShift_connective k T N (Int.natCast_nonneg m)))
    (fun i hi => splitSquareZero_quotient_discrete k T N (m : ℤ) i hi.ne) _
    S.toQuot_surjective fun a ha hda => S.exists_toQuot_primitive' ha hda
  have hθ : resolvedClass (commQuotientMap S.isDGIdeal_ann) ≫ θ₀ = resolvedClass S.incl := by
    refine (congrArg (· ≫ θ₀) ((congrArg resolvedClass S.incl_toQuot.symm).trans
      (resolvedClass_comp _ _))).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (resolvedClass S.incl ≫ ·) hθ₁).trans (Category.comp_id _)
  have key : ∀ a r l (_ : d.app _ squareApexVertex = a)
      (_ : d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.right)) = r)
      (_ : d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.left)) = l)
      (cr : hoObj a ⟶ hoObj r) (cl : hoObj a ⟶ hoObj l) (θ : hoObj r ⟶ hoObj l),
      (∃ (p : hoObj (d.app _ squareApexVertex) = hoObj a)
        (q : hoObj r = hoObj (d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.right)))),
          edgeClass ((squareApexEdge WalkingCospan.right).map d) = eqToHom p ≫ cr ≫ eqToHom q) →
      (∃ (p : hoObj (d.app _ squareApexVertex) = hoObj a)
        (q : hoObj l = hoObj (d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.left)))),
          edgeClass ((squareApexEdge WalkingCospan.left).map d) = eqToHom p ≫ cl ≫ eqToHom q) →
      cr ≫ θ = cl →
      ∀ (x : (pullback X.hom (SSet.const (X := Δ[0]) a)) _⦋0⦌)
        (y : (pullback X.hom (SSet.const (X := Δ[0]) r)) _⦋0⦌), Transports cr x y →
        SSet.π₀.mk y = SSet.π₀.mk (SSet.yonedaEquiv (mappingFibration.sectionFibrePoint c r)) →
        SSet.π₀.mk x = SSet.π₀.mk (SSet.yonedaEquiv (mappingFibration.sectionFibrePoint c a)) := by
    rintro _ _ _ rfl rfl rfl cr cl θ ⟨_, _, hr⟩ ⟨_, _, hl⟩ hleg x y hxy hy
    obtain rfl : cr = edgeClass ((squareApexEdge WalkingCospan.right).map d) := by
      rw [hr, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain rfl : cl = edgeClass ((squareApexEdge WalkingCospan.left).map d) := by
      rw [hl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← hsp] at hy ⊢
    have hR := SSet.transports_sectionPoint σ (squareApexEdge WalkingCospan.right)
    have hL := SSet.transports_sectionPoint σ (squareApexEdge WalkingCospan.left)
    have mem : ∀ z, Transports (edgeClass ((squareApexEdge WalkingCospan.right).map d)) z
        (SSet.yonedaEquiv (SSet.sectionPoint d σ
          (D.app _ (SSet.cospanVertex WalkingCospan.right)))) →
        z ∈ SSet.fibreComponents d D (SSet.alongDiagramSection d σ) squareApexVertex :=
      fun z hz => by
      refine SSet.mem_fibreComponents_of_transports hX fun v => ?_
      obtain ⟨j, hj, hv⟩ := exists_squareFoot v
      refine ⟨SSet.cospanVertex j, hv, squareApexEdge j, ?_⟩
      rcases hj with rfl | rfl
      · exact hleg ▸ hz.trans hX (hR.div' hX hL hleg)
      · exact hz
    exact SSet.π₀_mk_eq_of_mem_fibreComponents hX hs
      (leftAnodyne_const_asSmall WithInitial.starInitial) hone
      (mem x (hxy.congr hX rfl hy)) (mem _ hR)
  obtain ⟨p, q, hr⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right))
    (squareApexEdge WalkingCospan.right) rfl
  obtain ⟨p', q', hl⟩ := exists_edgeClass_resolvedDiagram (coneFunctor S.squareCone)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.left))
    (squareApexEdge WalkingCospan.left) rfl
  exact key _ _ _ (resolvedDiagram_app _ _) (squareCone_diagram_app S WalkingCospan.right)
    (squareCone_diagram_app S WalkingCospan.left)
    (resolvedClass (commQuotientMap S.isDGIdeal_ann)) (resolvedClass S.incl) θ₀
    ⟨p, q, hr⟩ ⟨p', q', hl⟩ hθ x y hxy hy

end SatakeTheory.RankOne.DerivedGeometry

end
