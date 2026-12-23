import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.ChartValues
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.PointImages

/-!
# Direct images of the points of a diagram

A diagram of points of a prestack `Y` over ordinary algebras, with parameters in an algebra `R`,
gives a diagram of sheaves on the product of `Y` with the affine scheme `S` of `R`: the direct
images of the affine schemes under these points.  On smooth charts of `Y` their sections are
functions on coproducts in the diagram.

## Main definitions and results

* `SatakeTheory.MainEquivalence.diagramImages`: the diagram of direct images.
* `SatakeTheory.MainEquivalence.diagramScalar`: the action of functions on them.
* `SatakeTheory.MainEquivalence.ChartValues`: values of their sections on a chart.
* `SatakeTheory.MainEquivalence.nonempty_chartValues`: these values exist.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor
  DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

theorem leftFibrations_points_prodSnd {k : Type u} [CommRing k] (S Y : Prestack k) :
    leftFibrations (Hom.points (prod.snd S Y)) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
    (IsPullback.of_hasPullback S.proj Y.proj) S.property

/-- Functions pull back along composites. -/
theorem pullFunction_pullFunction {k : Type u} [Field k] [CharZero k] {X X' X'' : Prestack k}
    (t : X'' ⟶ X') (g : X' ⟶ X) (a : End (unitObject X)) :
    pullFunction t (pullFunction g a) = pullFunction (t ≫ g) a := by
  rw [pullFunction, pullFunction, pullFunction, pullSection, pullSection, pullSection,
    hoPull_map_of_comp (t := t) (p := g) rfl]
  simp [eqToHom_map]

section Slices

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J] {α : J ⥤ CommAlgCat.{u} k}
  {S Y : Prestack k} {Φ : Over.mk (nerveMap α ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj}
  {R : CommAlgCat.{u} k}
  {Ψ : Over.mk (nerveMap (StructuredArrow.proj R α ⋙ α) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (prod S Y).obj}

variable (Ψ) in
/-- The affine scheme under a point of the diagram, over `Y`. -/
abbrev diagramSlice (N : StructuredArrow R α) : pointSlice (prod S Y) (objectPoint Ψ N) ⟶ Y :=
  pointSlice.toBase (prod S Y) (objectPoint Ψ N) ≫ prod.snd S Y

theorem leftFibrations_diagramSlice (N : StructuredArrow R α) :
    leftFibrations (Hom.points (diagramSlice Ψ N)) :=
  MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
    (pointSlice.leftFibrations_points _ _) (leftFibrations_points_prodSnd S Y)

theorem diagramSlice_identityPoint
    (hΨ : Ψ.left ≫ Hom.points (prod.snd S Y) = nerveMap (StructuredArrow.proj R α) ≫ Φ.left)
    (N : StructuredArrow R α) :
    (Hom.points (diagramSlice Ψ N)).app _ (pointSlice.identityPoint _ (objectPoint Ψ N)) =
      objectPoint Φ N.right := by
  refine (congrArg ((Hom.points (prod.snd S Y)).app _) (pointSlice.toBase_identityPoint _ _)).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hΨ (op ⦋0⦌)) _).trans ?_)
  exact congrArg (Φ.left.app _) (ComposableArrows.ext₀ rfl)

end Slices

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {α : J ⥤ CommAlgCat.{u} k} {S Y : Prestack k}
  {Φ : Over.mk (nerveMap α ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj} {R : CommAlgCat.{u} k}
  {Ψ : Over.mk (nerveMap (StructuredArrow.proj R α ⋙ α) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (prod S Y).obj}
  (D : ∀ z : (prod S Y).points _⦋0⦌, DirectImage (pointSlice.toBase (prod S Y) z))

variable (Ψ) in
/-- **The direct images** of the affine schemes under the points of a diagram. -/
def diagramImages : StructuredArrow R α ⥤ StableHomotopy (isStableCategory_qcoh (prod S Y)) :=
  nerveClasses Ψ.left ⋙ pointImages D

variable (hΨ : Ψ.left ≫ Hom.points (prod.snd S Y) = nerveMap (StructuredArrow.proj R α) ≫ Φ.left)

/-- Functions on the affine scheme under a point of the diagram, as elements of the algebra. -/
def diagramFunctions (N : StructuredArrow R α) :
    End (unitObject (pointSlice (prod S Y) (objectPoint Ψ N))) ≃ₐ[k] α.obj N.right :=
  AlgEquiv.ofBijective _ (bijective_ordinaryValue
    (proj_of_app_eq (diagramSlice_identityPoint hΨ N)) (isStronglyInitial_identityPoint _))

/-- **Functions act** on the direct images of the diagram. -/
def diagramScalar (N : StructuredArrow R α) :
    α.obj N.right →ₐ[k] End ((diagramImages Ψ D).obj N) :=
  (D (objectPoint Ψ N)).scalar.comp (diagramFunctions hΨ N).symm.toAlgHom

include hΨ

/-- The maps of the diagram are given by maps over the product. -/
theorem exists_diagramImages_map_eq {N N' : StructuredArrow R α} (m : N ⟶ N') :
    ∃ (τ : pointSlice (prod S Y) (objectPoint Ψ N') ⟶ pointSlice (prod S Y) (objectPoint Ψ N))
      (w : τ ≫ pointSlice.toBase _ _ = pointSlice.toBase _ _)
      (ε : Edge (pointSlice.identityPoint _ (objectPoint Ψ N))
        ((Hom.points τ).app _ (pointSlice.identityPoint _ (objectPoint Ψ N')))),
      (Hom.points (diagramSlice Ψ N)).app _ ε.edge = ((nerve.edgeMk m.right).map Φ.left).edge ∧
        (diagramImages Ψ D).map m = (D _).restrict (D _) τ w := by
  obtain ⟨τ, w, ε, hε⟩ := exists_isEdgeMap ((nerve.edgeMk m).map Ψ.left)
  refine ⟨τ, w, ε, ?_, (pointImages_map D _).trans (edgeRestrict_eq D w ⟨ε, hε⟩)⟩
  refine (congrArg ((Hom.points (prod.snd S Y)).app _) hε).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hΨ (op ⦋1⦌)) _).trans ?_)
  exact congrArg (Φ.left.app _) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Functions pull back along the maps of the diagram as elements of the algebras. -/
theorem pullFunction_diagramFunctions_symm {N N' : StructuredArrow R α} {m : N ⟶ N'}
    {τ : pointSlice (prod S Y) (objectPoint Ψ N') ⟶ pointSlice (prod S Y) (objectPoint Ψ N)}
    {ε : Edge (pointSlice.identityPoint _ (objectPoint Ψ N))
      ((Hom.points τ).app _ (pointSlice.identityPoint _ (objectPoint Ψ N')))}
    (hε : (Hom.points (diagramSlice Ψ N)).app _ ε.edge =
      ((nerve.edgeMk m.right).map Φ.left).edge) (b : α.obj N.right) :
    pullFunction τ ((diagramFunctions hΨ N).symm b) =
      (diagramFunctions hΨ N').symm ((α.map m.right).hom b) := by
  refine ((diagramFunctions hΨ N').symm_apply_eq.2 ?_).symm
  refine Eq.trans ?_ (ordinaryValue_pullFunction
    (proj_of_app_eq (diagramSlice_identityPoint hΨ N)) _ _ (proj_of_app_eq_edgeMk hε) _).symm
  exact congrArg (α.map m.right).hom ((diagramFunctions hΨ N).apply_symm_apply b).symm

/-- The maps of the diagram are semilinear. -/
theorem diagramScalar_comp_map {N N' : StructuredArrow R α} (m : N ⟶ N') (b : α.obj N.right) :
    (diagramScalar D hΨ N b).asHom ≫ (diagramImages Ψ D).map m =
      (diagramImages Ψ D).map m ≫ (diagramScalar D hΨ N' ((α.map m.right).hom b)).asHom := by
  obtain ⟨τ, w, ε, hε, h⟩ := exists_diagramImages_map_eq D hΨ m
  rw [h]
  refine ((D _).scalar_comp_restrict (D _) τ w ((diagramFunctions hΨ N).symm b)).trans ?_
  rw [pullFunction_diagramFunctions_symm hΨ hε]
  rfl

variable {y : Y.points _⦋0⦌} [(nerveClasses Φ.left).Full] [(nerveClasses Φ.left).Faithful]

/-- Maps of the diagram act by maps of coproducts. -/
theorem chartValue_map_diagram {N N' : StructuredArrow R α} (m : N ⟶ N')
    (P : CoproductPoint Φ (diagramSlice Ψ N) y) (P' : CoproductPoint Φ (diagramSlice Ψ N') y)
    {n : P.obj ⟶ P'.obj}
    (h₁ : P.left (isStronglyInitial_identityPoint _) (diagramSlice_identityPoint hΨ N) ≫ n =
      m.right ≫ P'.left (isStronglyInitial_identityPoint _) (diagramSlice_identityPoint hΨ N'))
    (h₂ : P.right ≫ (nerveClasses Φ.left).map n = P'.right)
    (s : ChartSections y ((diagramImages Ψ D).obj N)) :
    chartValue P' (D _) (s.map ((diagramImages Ψ D).map m)) =
      (α.map n).hom (chartValue P (D _) s) := by
  obtain ⟨τ, w, ε, hε, h⟩ := exists_diagramImages_map_eq D hΨ m
  rw [h]
  exact chartValue_map_restrict P P' (D _) (D _) (leftFibrations_diagramSlice N)
    (isStronglyInitial_identityPoint _) (diagramSlice_identityPoint hΨ N) w
    (isStronglyInitial_identityPoint _) (diagramSlice_identityPoint hΨ N') ε hε h₁ h₂ s

omit [(nerveClasses Φ.left).Full] [(nerveClasses Φ.left).Faithful] in
variable (y) in
/-- **Values of the sections of direct images** on a chart.  The object `base` is the reflection of
the chart to the diagram, and a section has a value at every object under `base` and the object of
the direct image. -/
structure ChartValues where
  /-- The reflection of the chart to the diagram. -/
  base : J
  /-- The value of a section. -/
  value (N : StructuredArrow R α) {V : J} (u : N.right ⟶ V) (v : base ⟶ V) :
    ChartSections y ((diagramImages Ψ D).obj N) →+ α.obj V
  value_comp (N : StructuredArrow R α) {V V' : J} (u : N.right ⟶ V) (v : base ⟶ V) (n : V ⟶ V')
    (s) : value N (u ≫ n) (v ≫ n) s = (α.map n).hom (value N u v s)
  value_map {N N' : StructuredArrow R α} (m : N ⟶ N') {V : J} (u : N'.right ⟶ V) (v : base ⟶ V)
    (s : ChartSections y ((diagramImages Ψ D).obj N)) :
    value N' u v (s.map ((diagramImages Ψ D).map m)) = value N (m.right ≫ u) v s
  value_scalar (N : StructuredArrow R α) {V : J} (u : N.right ⟶ V) (v : base ⟶ V)
    (s : ChartSections y ((diagramImages Ψ D).obj N)) (b : α.obj N.right) :
    value N u v (s.map (diagramScalar D hΨ N b).asHom) = (α.map u).hom b * value N u v s
  exists_multiple (r : R) (a : α.obj base) : ∃ f : End (unitObject (prod S (pointSlice Y y))),
    ∀ (N : StructuredArrow R α) {V : J} (u : N.right ⟶ V) (v : base ⟶ V) (s),
      value N u v (f ≫ s) = (α.map u).hom (N.hom.hom r) * (α.map v).hom a * value N u v s
  bijective_value (N : StructuredArrow R α) {V : J} {u : N.right ⟶ V} {v : base ⟶ V}
    (h : Limits.IsColimit (Limits.BinaryCofan.mk u v)) : Function.Bijective (value N u v)
  exists_isColimit (N : StructuredArrow R α) : ∃ (V : J) (u : N.right ⟶ V) (v : base ⟶ V),
    Nonempty (Limits.IsColimit (Limits.BinaryCofan.mk u v)) ∧ (α.map u).hom.toRingHom.Smooth
  subsingleton (N : StructuredArrow R α) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((unitObject (prod S (pointSlice Y y)))⟦n⟧ ⟶
      (hoPull (chartMap S y)).obj ((diagramImages Ψ D).obj N))

/-- **Sections of direct images on a smooth chart have values.** -/
theorem nonempty_chartValues (hΦ : IsEssentiallySurjectiveOnOrdinary Φ) (hy : IsSmoothPoint Y y)
    {x : S.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hR : S.proj.app _ x = DerivedGeometry.discreteVertex R)
    (hΨ' : ∀ N : StructuredArrow R α, ∃ e : Edge x ((Hom.points (prod.fst S Y)).app _
      (objectPoint Ψ N)), S.proj.app _ e.edge = (discreteEdge N.hom).edge)
    (hZ : ∀ N, IsAffineMorphism (Hom.points (pointSlice.toBase (prod S Y) (objectPoint Ψ N)))) :
    Nonempty (ChartValues D hΨ y) := by
  choose P hP using fun N => exists_coproductPoint hΦ hy (leftFibrations_diagramSlice N)
    (isStronglyInitial_identityPoint _) (diagramSlice_identityPoint hΨ N)
  obtain ⟨U, e, he, hU⟩ := exists_reflection hΦ y
  choose p hp using fun N => (hU (P N).right).exists
  let l (N) := (P N).left (isStronglyInitial_identityPoint _) (diagramSlice_identityPoint hΨ N)
  have key (N) {V : J} (n : (P N).obj ⟶ V) (v : U ⟶ V) : p N ≫ n = v ↔
      (P N).right ≫ (nerveClasses Φ.left).map n = edgeClass e ≫ (nerveClasses Φ.left).map v := by
    have h : (P N).right ≫ (nerveClasses Φ.left).map n =
        edgeClass e ≫ (nerveClasses Φ.left).map (p N ≫ n) := by
      rw [← hp, Functor.map_comp]
      exact Category.assoc _ _ _
    rw [h]
    exact ⟨fun h => by rw [h], fun h => (hU _).unique h rfl⟩
  have hd (N) {V : J} (u : N.right ⟶ V) (v : U ⟶ V) :
      ∃! n : (P N).obj ⟶ V, l N ≫ n = u ∧ p N ≫ n = v := by
    simp only [key]
    exact (P N).existsUnique_comp_eq _ _ (leftFibrations_diagramSlice N) u _
  choose d hd hd' using hd
  have hc (N) : Nonempty (Limits.IsColimit (Limits.BinaryCofan.mk (l N) (p N))) :=
    ⟨Limits.BinaryCofan.IsColimit.mk _ (fun u v => d N u v) (fun u v => (hd N u v).1)
      (fun u v => (hd N u v).2) fun u v m h h' => hd' N u v m ⟨h, h'⟩⟩
  refine ⟨{
    base := U
    value N V u v := (α.map (d N u v)).hom.toRingHom.toAddMonoidHom.comp (chartValue (P N) (D _))
    value_comp := fun N V V' u v n s => ?_
    value_map := fun {N N'} m V u v s => ?_
    value_scalar := fun N V u v s b => ?_
    exists_multiple := fun r a => ?_
    bijective_value := fun N V u v h => ?_
    exists_isColimit := fun N => ?_
    subsingleton := fun N n hn => ?_ }⟩
  · have h : d N (u ≫ n) (v ≫ n) = d N u v ≫ n := (hd' N _ _ _
      ⟨by rw [← Category.assoc, (hd N u v).1], by rw [← Category.assoc, (hd N u v).2]⟩).symm
    rw [h, Functor.map_comp]
    rfl
  · have h : d N (m.right ≫ l N') (p N') ≫ d N' u v = d N (m.right ≫ u) v := hd' N _ _ _
      ⟨by rw [← Category.assoc, (hd N _ _).1, Category.assoc, (hd N' u v).1],
        by rw [← Category.assoc, (hd N _ _).2, (hd N' u v).2]⟩
    have h' := chartValue_map_diagram D hΨ m (P N) (P N') (hd N (m.right ≫ l N') (p N')).1
      (((key N _ _).1 (hd N (m.right ≫ l N') (p N')).2).trans (hp N')) s
    rw [← h, Functor.map_comp]
    exact congrArg (α.map (d N' u v)).hom h'
  · have h : α.map u = α.map (l N) ≫ α.map (d N u v) := by rw [← Functor.map_comp, (hd N u v).1]
    let φ := diagramFunctions hΨ N
    refine (congrArg (α.map (d N u v)).hom ((chartValue_map_scalar (P N) (D _)
      (leftFibrations_diagramSlice N) (isStronglyInitial_identityPoint _)
        (diagramSlice_identityPoint hΨ N) (φ.symm b) s).trans
          (congrArg (fun x => (α.map (l N)).hom x * _) (φ.apply_symm_apply b)))).trans ?_
    rw [h, map_mul]
    rfl
  · obtain ⟨g, rfl⟩ := (bijective_ordinaryValue hR hx).2 r
    obtain ⟨φ, hφ, hφ'⟩ := exists_sliceFunctions e he
    obtain ⟨g', rfl⟩ := hφ.2 a
    refine ⟨pullFunction (prod.fst S _) g ≫ pullFunction (prod.snd S _) g', fun N V u v s => ?_⟩
    have h₁ : ordinaryValue (P N).proj_point (pullFunction (chartProduct.toChart _ y)
        (pullFunction (prod.fst S _) g)) = (α.map (l N)).hom (N.hom.hom (ordinaryValue hR g)) := by
      have h : chartProduct.toChart (pointSlice.toBase (prod S Y) (objectPoint Ψ N)) y ≫
          prod.fst S _ = chartProduct.fst _ y ≫ pointSlice.toBase _ _ ≫ prod.fst S Y :=
        prod.lift_fst _ _
      obtain ⟨ε, hε⟩ := hΨ' N
      rw [pullFunction_pullFunction, h, ← pullFunction_pullFunction]
      refine ((P N).ordinaryValue_pullFunction_fst (isStronglyInitial_identityPoint _)
        (diagramSlice_identityPoint hΨ N) (leftFibrations_diagramSlice N) _).trans ?_
      exact congrArg (α.map (l N)).hom (ordinaryValue_pullFunction hR
        (proj_of_app_eq (diagramSlice_identityPoint hΨ N)) (pointSlice.toBase _ _ ≫ prod.fst S Y)
          (e := ε.ofEq rfl (congrArg ((Hom.points (prod.fst S Y)).app _)
            (pointSlice.toBase_identityPoint _ _).symm)) hε g)
    have h₂ : ordinaryValue (P N).proj_point (pullFunction (chartProduct.toChart _ y)
        (pullFunction (prod.snd S _) g')) = (α.map (p N)).hom (φ g') := by
      have h : chartProduct.toChart (pointSlice.toBase (prod S Y) (objectPoint Ψ N)) y ≫
          prod.snd S _ = chartProduct.snd _ y := prod.lift_snd _ _
      rw [pullFunction_pullFunction, h]
      exact hφ' (P N) (hp N) g'
    have hu : α.map u = α.map (l N) ≫ α.map (d N u v) := by rw [← Functor.map_comp, (hd N u v).1]
    have hv : α.map v = α.map (p N) ≫ α.map (d N u v) := by rw [← Functor.map_comp, (hd N u v).2]
    rw [hu, hv, Category.assoc]
    refine (congrArg (α.map (d N u v)).hom ((chartValue_comp (P N) (D _) _ _).trans
      (congrArg₂ (· * ·) h₁ ((chartValue_comp (P N) (D _) _ _).trans
        (congrArg (· * _) h₂))))).trans ?_
    rw [map_mul, map_mul, ← mul_assoc]
    rfl
  · obtain ⟨h'⟩ := hc N
    have e : (h'.coconePointUniqueUpToIso h).hom = d N u v := hd' N u v _
      ⟨h'.comp_coconePointUniqueUpToIso_hom h ⟨.left⟩,
        h'.comp_coconePointUniqueUpToIso_hom h ⟨.right⟩⟩
    have : IsIso (d N u v) := e ▸ (h'.coconePointUniqueUpToIso h).isIso_hom
    exact (ConcreteCategory.bijective_of_isIso (α.map (d N u v))).comp
      (bijective_chartValue (P N) (D _) (pointSlice.leftFibrations_points _ _) (hZ N))
  · exact ⟨_, l N, p N, hc N, (P N).smooth_left _ _
      (hP N ((isStronglyInitial_identityPoint _).nonempty_edge _).some)⟩
  · exact subsingleton_unitObject_shift_chart (P N) (D _) (pointSlice.leftFibrations_points _ _)
      (hZ N) hn

end SatakeTheory.MainEquivalence
