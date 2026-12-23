import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionScalars

/-!
# Values of functions at points over ordinary algebras

A function on a prestack has a value at every point over an ordinary algebra `A`, an element of
`A`.  It is the value at a dg point over the resolution of `A` to which the point maps.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ordinaryValue`: the value, an element of the algebra.
* `SatakeTheory.MainEquivalence.ordinaryValue_pullFunction`: values are natural in the prestack, the
  algebra and the point.
* `SatakeTheory.MainEquivalence.bijective_ordinaryValue`: at an initial point the functions are the
  elements of the algebra; `SatakeTheory.MainEquivalence.bijective_ordinaryValue_of_edge`: so they are
  at the reflection of an initial point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Opposite Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.CoarseFunctor
open SSet.Truncated.HomotopyCategory (homMk)
open InfinityCat.SegalFibration (mapHo)

/-- Being strongly initial depends on the isomorphism class in the homotopy category alone. -/
theorem InfinityCat.IsStronglyInitial.of_iso {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (hx : IsStronglyInitial x) (i : hoObj x ≅ hoObj y) : IsStronglyInitial y := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  exact hx.of_invStruct (nonempty_invStruct_of_isIso_homMk e (he ▸ i.isIso_hom)).some

/-- An equivalence reaches each vertex, up to isomorphism. -/
theorem InfinityCat.IsEquivalence.exists_iso {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F)
    (y : Y _⦋0⦌) : ∃ x : X _⦋0⦌, Nonempty (hoObj (F.app _ x) ≅ hoObj y) := by
  obtain ⟨⟨⟨x⟩⟩, i⟩ := (isEquivalence_hoFunctor_map hF).essSurj.mem_essImage (hoObj y)
  exact ⟨x, i⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {S S' : Prestack k} {x : S.points _⦋0⦌}
  {x' : S'.points _⦋0⦌} {A A' : CommAlgCat.{u} k}
  {H : nerve (CommAlgCat.{u} k) ⊗ Δ[1] ⟶ animatedAlgebras k}
  (h₀ : ι₀ ≫ H = animatedAlgebras.ofAlgebraFunctor k)
  (h₁ : ι₁ ≫ H = resolvedPoints k ≫ toAnimated k)

/-- A point over an ordinary algebra maps to a dg point over the resolution. -/
theorem exists_resolved (hx : S.proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) :
    ∃ (v : (dgPoints S : SSet.{u + 1}) _⦋0⦌) (j : Edge x ((dgPoints.point S).app _ v)),
      IsOverResolution v A ∧
        S.proj.app _ j.edge = (MapEdge.component H h₀ h₁ (ComposableArrows.mk₀ A)).edge := by
  let c := MapEdge.component H h₀ h₁ (ComposableArrows.mk₀ A)
  obtain ⟨e, he, hc⟩ := leftFibrations.exists_lift_edge S.property x c.edge
    (c.src_eq.trans hx.symm)
  have h : S.proj.app _ (S.points.δ 0 e) = (toAnimated k).app _
      ((resolvedPoints k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) :=
    (δ_naturality_apply S.proj 0 e).trans
      ((congrArg ((animatedAlgebras k : SSet.{u + 1}).δ 0) hc).trans c.tgt_eq)
  exact ⟨⟨(S.points.δ 0 e, (resolvedPoints k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)), h⟩,
    Edge.mk e he rfl, congrArg ((resolvedPoints k).app _) (ComposableArrows.ext₀ rfl), hc⟩

/-- Maps of points over ordinary algebras give maps of the dg points. -/
theorem exists_resolved_edge {v : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    {v' : (dgPoints S' : SSet.{u + 1}) _⦋0⦌} (hv : IsOverResolution v A)
    (hv' : IsOverResolution v' A') {j : Edge x ((dgPoints.point S).app _ v)}
    (hj : S.proj.app _ j.edge = (MapEdge.component H h₀ h₁ (ComposableArrows.mk₀ A)).edge)
    {j' : Edge x' ((dgPoints.point S').app _ v')}
    (hj' : S'.proj.app _ j'.edge = (MapEdge.component H h₀ h₁ (ComposableArrows.mk₀ A')).edge)
    (t : S' ⟶ S) {m : A ⟶ A'} (e : Edge x ((Hom.points t).app _ x'))
    (he : S.proj.app _ e.edge =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (nerve.edgeMk m).edge) :
    ∃ E : Edge v ((dgPointsMap t).app _ v'), (dgPoints.algebra S).app (op ⦋1⦌) E.edge =
      (resolvedPoints k).app (op ⦋1⦌) (nerve.edgeMk m).edge := by
  obtain ⟨d, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_compStruct_of_homotopy H h₀ h₁ (nerve.edgeMk m)
  let c := MapEdge.component H h₀ h₁ (ComposableArrows.mk₀ A)
  let c' := MapEdge.component H h₀ h₁ (ComposableArrows.mk₀ A')
  let i := j'.map (Hom.points t)
  let r := (nerve.edgeMk m).map (resolvedPoints k ≫ toAnimated k)
  have hi : S.proj.app _ i.edge = c'.edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w t.hom) (op ⦋1⦌)) j'.edge).trans hj'
  have hx : _ = S.proj.app _ x := c.src_eq.symm.trans
    ((congrArg ((animatedAlgebras k : SSet.{u + 1}).δ 1) hj.symm).trans (j.map S.proj).src_eq)
  have hy : _ = S.proj.app _ ((dgPoints.point S).app _ v) := c.tgt_eq.symm.trans
    ((congrArg ((animatedAlgebras k : SSet.{u + 1}).δ 0) hj.symm).trans (j.map S.proj).tgt_eq)
  have hy' := c'.tgt_eq.symm.trans
    ((congrArg ((animatedAlgebras k : SSet.{u + 1}).δ 0) hi.symm).trans (i.map S.proj).tgt_eq)
  obtain ⟨f, hf, -⟩ := S.property.exists_composite e i
    (b := Edge.mk d.edge (d.src_eq.trans hx) (d.tgt_eq.trans hy'))
    (Edge.CompStruct.mk c₁.simplex (c₁.d₂.trans he.symm) (c₁.d₀.trans hi.symm) c₁.d₁)
  obtain ⟨g, hg, -⟩ := S.property.exists_comparison j f
    (b := Edge.mk r.edge (r.src_eq.trans hy) (r.tgt_eq.trans hy'))
    (Edge.CompStruct.mk c₂.simplex (c₂.d₂.trans hj.symm) c₂.d₀ (c₂.d₁.trans hf.symm))
  have hr : ∀ B : CommAlgCat.{u} k, (resolvedPoints k).app (op ⦋0⦌) (ComposableArrows.mk₀ B) =
      (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm B) := fun B =>
    congrArg ((resolvedPoints k).app _) (ComposableArrows.ext₀ rfl)
  let r' := (nerve.edgeMk m).map (resolvedPoints k)
  exact ⟨Edge.mk ⟨(g.edge, r'.edge), hg⟩
    (Subtype.ext (Prod.ext g.src_eq (r'.src_eq.trans ((hr A).trans hv.symm))))
    (Subtype.ext (Prod.ext g.tgt_eq (r'.tgt_eq.trans ((hr A').trans hv'.symm)))), rfl⟩

/-- At a dg point over an ordinary algebra to which a strongly initial point maps, with the same
components, the functions are the elements of the algebra. -/
theorem bijective_functionAt_of_hom {v : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (h : IsOverResolution v A) {x₀ : S.points _⦋0⦌} (hx₀ : IsStronglyInitial x₀)
    (e : hoObj x₀ ⟶ hoObj ((dgPoints.point S).app _ v))
    (he : IsIso ((pointRingFunctor (animatedAlgebras.piZero k) S.proj).map e)) :
    Function.Bijective (functionAt h) := by
  have := animatedAlgebras.quasicategory k
  have hq := isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) S
  have : Quasicategory S.points := hq.2.1
  obtain ⟨v₀, ⟨i⟩⟩ := hq.exists_iso x₀
  have hv₀ : IsStronglyInitial v₀ := hq.isStronglyInitial_of_app (hx₀.of_iso i.symm)
  obtain ⟨E⟩ := hv₀.nonempty_edge v
  have hE : (mapHo (dgPoints.point S)).map (homMk E.toTruncated) = i.hom ≫ e :=
    (Iso.inv_comp_eq i).1 (hx₀.hom_eq _ _)
  let P := pointRingFunctor (animatedAlgebras.piZero k) S.proj
  have h₁ : IsIso (P.map ((mapHo (dgPoints.point S)).map (homMk E.toTruncated))) :=
    ((congrArg P.map hE).trans (P.map_comp i.hom e)) ▸ IsIso.comp_isIso' (P.mapIso i).isIso_hom he
  have h₂ : IsIso (sheafValueMap (unitObject S) E).ring :=
    (NatIso.isIso_map_iff (sheafPointRingIso (unitObject S).as.as) (homMk E.toTruncated)).1 h₁
  have h₃ : ⇑(functionAt h) = resolvedRing (unitObject S) h ∘
      (sheafValueMap (unitObject S) E).ring.hom ∘ functionValue (unitObject S) v₀ :=
    funext fun a => congrArg (resolvedRing (unitObject S) h)
      (sheafValueMap_functionValue (unitObject S) E a).symm
  rw [h₃]
  exact (resolvedRing (unitObject S) h).bijective.comp ((ConcreteCategory.bijective_of_isIso
    (sheafValueMap (unitObject S) E).ring).comp (bijective_functionValue (unitObject S) hv₀))

/-- The value of a function at a dg point over an ordinary algebra, linear over the field. -/
def linearFunctionAt {v : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (h : IsOverResolution v A) :
    End (unitObject S) →ₐ[k] A where
  toRingHom := functionAt h
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (functionAt_smul h c 1).trans (congrArg (c • ·) (map_one (functionAt h)))

variable (k) in
/-- **Values of functions at points over ordinary algebras**, natural in the stack, the algebra and
the point.  At an initial point, and at a point to which one maps with the same components, the
functions are the elements of the algebra. -/
theorem exists_functionValues :
    ∃ ev : ∀ {S : Prestack k} {x : S.points _⦋0⦌} {A : CommAlgCat.{u} k}, S.proj.app _ x =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A) →
      End (unitObject S) →ₐ[k] A,
    (∀ {S : Prestack k} {x : S.points _⦋0⦌} {A : CommAlgCat.{u} k} (h : S.proj.app _ x =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))
      {x₀ : S.points _⦋0⦌} (e : Edge x₀ x), IsStronglyInitial x₀ →
      IsIso (nerve.homEquiv ((e.map S.proj).map (animatedAlgebras.piZero k))) →
        Function.Bijective (ev h)) ∧
    ∀ {S S' : Prestack k} {x : S.points _⦋0⦌} {x' : S'.points _⦋0⦌} {A A' : CommAlgCat.{u} k}
      (h : S.proj.app _ x =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))
      (h' : S'.proj.app _ x' =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A'))
      (t : S' ⟶ S) (m : A ⟶ A') (e : Edge x ((Hom.points t).app _ x')),
        S.proj.app _ e.edge =
          (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (nerve.edgeMk m).edge →
        ∀ f, ev h' (pullFunction t f) = m.hom (ev h f) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨H, h₀, h₁, hH⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm
  choose v j hv hj using fun (S : Prestack k) (x : S.points _⦋0⦌) (A : CommAlgCat.{u} k)
    (h : S.proj.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ A)) => exists_resolved h₀ h₁ h
  refine ⟨fun {S x A} h => linearFunctionAt (hv S x A h), fun {S x A} h {x₀} e hx₀ he => ?_,
    fun {S S' x x' A A'} h h' t m e he f => ?_⟩
  · have hc := (isInvertibleEdge_iff_edge _).1 (hH (ComposableArrows.mk₀ A))
    have : Quasicategory S.points :=
      (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) S).2.1
    have hi : IsIso (homMk (j S x A h).toTruncated) :=
      (isInvertibleEdge_iff_isIso_class _).1 ((isInvertibleEdge_iff_edge _).2
        (S.property.isInvertibleEdge_of_map ((hj S x A h).symm ▸ hc)))
    let P := pointRingFunctor (animatedAlgebras.piZero k) S.proj
    have he' : IsIso (P.map (homMk e.toTruncated)) :=
      (pointRingFunctor_map_homMk (animatedAlgebras.piZero k) S.proj e).symm ▸ he
    exact bijective_functionAt_of_hom (hv S x A h) hx₀
      (homMk e.toTruncated ≫ homMk (j S x A h).toTruncated)
      ((P.map_comp _ _).symm ▸ IsIso.comp_isIso' he' (P.map_isIso _))
  · obtain ⟨E, hE⟩ := exists_resolved_edge h₀ h₁ (hv S x A h) (hv S' x' A' h') (hj S x A h)
      (hj S' x' A' h') t e he
    exact functionAt_pullFunction (hv S x A h) (hv S' x' A' h') E hE f

/-- **The value of a function** at a point over an ordinary algebra. -/
def ordinaryValue (h : S.proj.app _ x = discreteVertex A) : End (unitObject S) →ₐ[k] A :=
  (exists_functionValues k).choose h

/-- At a point to which an initial one maps, with the same components, the functions are the
elements of the algebra. -/
theorem bijective_ordinaryValue_of_edge (h : S.proj.app _ x = discreteVertex A)
    {x₀ : S.points _⦋0⦌} (e : Edge x₀ x) (hx₀ : IsStronglyInitial x₀)
    (he : IsIso (nerve.homEquiv ((e.map S.proj).map (animatedAlgebras.piZero k)))) :
    Function.Bijective (ordinaryValue h) :=
  (exists_functionValues k).choose_spec.1 h e hx₀ he

/-- At an initial point the functions are the elements of the algebra. -/
theorem bijective_ordinaryValue (h : S.proj.app _ x = discreteVertex A)
    (hx : IsStronglyInitial x) : Function.Bijective (ordinaryValue h) :=
  bijective_ordinaryValue_of_edge h (Edge.id x) hx ((isInvertibleEdge_iff_isIso_homEquiv _).1
    (((isInvertibleEdge_id x).map S.proj).map (animatedAlgebras.piZero k)))

/-- **Values of functions are natural.** -/
theorem ordinaryValue_pullFunction (h : S.proj.app _ x = discreteVertex A)
    (h' : S'.proj.app _ x' = discreteVertex A') (t : S' ⟶ S) {m : A ⟶ A'}
    {e : Edge x ((Hom.points t).app _ x')} (he : S.proj.app _ e.edge = (discreteEdge m).edge)
    (f : End (unitObject S)) :
    ordinaryValue h' (pullFunction t f) = m.hom (ordinaryValue h f) :=
  (exists_functionValues k).choose_spec.2 h h' t m e he f

end SatakeTheory.MainEquivalence

end
