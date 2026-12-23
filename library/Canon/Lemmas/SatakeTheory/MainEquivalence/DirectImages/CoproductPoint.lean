import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.AffineMorphism.CoproductWith
import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.InfinityCat.ClassesOver
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.StrictArrows
import Canon.Lemmas.SatakeTheory.MainEquivalence.OrdinaryReflection

/-!
# Coproducts with smooth charts

A full diagram `J` of points of a prestack `Y` over ordinary algebras, which meets every point of
`Y` over an ordinary algebra. For a point `M` of the diagram and a smooth point `y` of `Y` the fibre
product of the affines under `M` and `y` is affine, and its functions are ordinary, since it is
smooth over the functions of `M`. So it is the affine under a point of the diagram: the coproduct
of `M` and `y`. Instead of the affine under `M` any prestack over `Y` with an initial point will do.

## Main definitions and results

* `SatakeTheory.MainEquivalence.chartProduct`: the fibre product with the affine under a point.
* `SatakeTheory.MainEquivalence.CoproductPoint`: its initial point, over a point of the diagram.
* `SatakeTheory.MainEquivalence.exists_coproductPoint`: it exists if the point of `Y` is smooth.
* `SatakeTheory.MainEquivalence.CoproductPoint.existsUnique_comp_eq`: it is a coproduct.
* `SatakeTheory.MainEquivalence.CoproductPoint.smooth_left`: it is smooth over the given point.
* `SatakeTheory.MainEquivalence.CoproductPoint.exists_edge`: maps of coproducts are given by edges of
  the fibre products.
* `SatakeTheory.MainEquivalence.exists_reflection`: reflections of points to the diagram.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry InfinityCat
  DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J] {α : J ⥤ CommAlgCat.{u} k}
  {Y : Prestack k} (Φ : Over.mk (nerveMap α ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj)

/-- The point of an object. -/
abbrev objectPoint (M : J) : Y.points _⦋0⦌ :=
  Φ.left.app _ (ComposableArrows.mk₀ M)

theorem proj_objectPoint (M : J) : Y.proj.app _ (objectPoint Φ M) = discreteVertex (α.obj M) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w Φ) (op ⦋0⦌)) _).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

theorem proj_edgeMk {M N : J} (m : M ⟶ N) :
    Y.proj.app _ ((nerve.edgeMk m).map Φ.left).edge = (discreteEdge (α.map m)).edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w Φ) (op ⦋1⦌)) _).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- Every point over an ordinary algebra is the point of an object, up to an invertible edge. -/
def IsEssentiallySurjectiveOnOrdinary : Prop :=
  ∀ (y : Y.points _⦋0⦌) (A : CommAlgCat.{u} k), Y.proj.app _ y =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A) →
    ∃ (M : J) (e : Edge (objectPoint Φ M) y), IsInvertibleEdge e

variable {T : Prestack k} (F : T ⟶ Y) (y : Y.points _⦋0⦌)

/-- The fibre product with the affine under a point. -/
abbrev chartProduct : Prestack k :=
  strictPullback F (pointSlice.toBase Y y) (pointSlice.leftFibrations_points Y y)

/-- A strongly initial point of the fibre product with the affine under `y`, over the point of an
object. -/
structure CoproductPoint where
  /-- The object. -/
  obj : J
  /-- The point of the fibre product. -/
  point : (chartProduct F y).points _⦋0⦌
  isStronglyInitial_point : IsStronglyInitial point
  app_point : (Hom.points (strictPullback.fst F (pointSlice.toBase Y y) _ ≫ F)).app _ point =
    objectPoint Φ obj

variable {Φ F y}

theorem proj_of_app_eq {t : T.points _⦋0⦌} {M : J} (h : (Hom.points F).app _ t = objectPoint Φ M) :
    T.proj.app _ t = discreteVertex (α.obj M) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj F) (op ⦋0⦌)) t).symm.trans
    ((congrArg (Y.proj.app _) h).trans (proj_objectPoint Φ M))

theorem proj_of_app_eq_edgeMk {t t' : T.points _⦋0⦌} {M N : J} {m : M ⟶ N} {e : Edge t t'}
    (h : (Hom.points F).app _ e.edge = ((nerve.edgeMk m).map Φ.left).edge) :
    T.proj.app _ e.edge = (discreteEdge (α.map m)).edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj F) (op ⦋1⦌)) e.edge).symm.trans
    ((congrArg (Y.proj.app _) h).trans (proj_edgeMk Φ m))

theorem CoproductPoint.proj_point (P : CoproductPoint Φ F y) :
    (chartProduct F y).proj.app _ P.point = discreteVertex (α.obj P.obj) :=
  proj_of_app_eq (F := strictPullback.fst F (pointSlice.toBase Y y) _ ≫ F) P.app_point

theorem exists_coproductPoint (hΦ : IsEssentiallySurjectiveOnOrdinary Φ) (hy : IsSmoothPoint Y y)
    (hF : leftFibrations (Hom.points F)) {t : T.points _⦋0⦌} (ht : IsStronglyInitial t) {M : J}
    (hM : (Hom.points F).app _ t = objectPoint Φ M) : ∃ P : CoproductPoint Φ F y,
      ∀ e : Edge t ((Hom.points (strictPullback.fst F (pointSlice.toBase Y y) _)).app _ P.point),
        animatedAlgebras.IsSmooth (T.proj.app _ e.edge) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have := T.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have : Quasicategory T.points := quasicategory_of_innerFibration T.proj
  have : Quasicategory (pointSlice Y y).points :=
    have := (pointSlice Y y).property.innerFibration
    quasicategory_of_innerFibration (pointSlice Y y).proj
  obtain ⟨v, e₀, hv, he₀⟩ := IsAffineMorphismWith.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge Y.property hy hF ht
  let i : (chartProduct F y).points ⟶ T.points :=
    Hom.points (strictPullback.fst F (pointSlice.toBase Y y) _)
  let π : (chartProduct F y).points ⟶ Y.points := i ≫ Hom.points F
  have hπ : leftFibrations π := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _
      (pointSlice.leftFibrations_points Y y)) hF
  have := hπ.innerFibration
  have : Quasicategory (chartProduct F y).points := quasicategory_of_innerFibration π
  have hFp (n : ℕ) (s : T.points _⦋n⦌) : Y.proj.app _ ((Hom.points F).app _ s) = T.proj.app _ s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj F) (op ⦋n⦌)) s
  -- the point lies over an ordinary algebra
  have htr : animatedAlgebras.IsTruncated 0 (Y.proj.app _ (π.app _ v)) := by
    refine isTruncated_of_isFlat ((e₀.map (Hom.points F)).map Y.proj) he₀.1 ?_
    rw [hM, proj_objectPoint]
    exact isTruncated_discreteVertex _
  obtain ⟨R, d, hd⟩ := exists_edge_ofAlgebraFunctor_of_isTruncated htr
  obtain ⟨d', hd', -⟩ := exists_inverse_edge hd
  obtain ⟨y₂, hy₂, f, hf⟩ := LeftClass.exists_edge_from Y.property rfl d'
  have hf' : IsInvertibleEdge f := (isInvertibleEdge_iff_edge f).2
    (Y.property.isInvertibleEdge_of_map (hf ▸ (isInvertibleEdge_iff_edge d').1 hd'))
  obtain ⟨N, g, hg⟩ := hΦ y₂ R hy₂
  obtain ⟨g', hg', -⟩ := exists_inverse_edge hg
  obtain ⟨h, hh⟩ := TwoCells.exists_homMk_eq (edgeClass f ≫ edgeClass g')
  have hh' : IsInvertibleEdge h := by
    rw [isInvertibleEdge_iff_isIso_class] at hf' hg' ⊢
    rw [hh]
    infer_instance
  obtain ⟨x', l, hx', hx'N, hl⟩ := hπ.exists_isStronglyInitial_of_invertible hv rfl h
    hh'.nonempty_invStruct
  refine ⟨⟨N, x', hx', hx'N⟩, fun e => ?_⟩
  have hl' : IsInvertibleEdge l := (isInvertibleEdge_iff_edge l).2 (hπ.isInvertibleEdge_of_map
    ((congrArg Y.points.IsInvertibleEdge hl).mpr ((isInvertibleEdge_iff_edge h).1 hh')))
  obtain ⟨σ⟩ := ht.nonempty_compStruct e₀ (l.map i) e
  have h₁ : animatedAlgebras.IsSmooth (e₀.map T.proj).edge :=
    (congrArg animatedAlgebras.IsSmooth (hFp 1 e₀.edge)).mp he₀
  have h₂ : IsInvertibleEdge ((l.map i).map T.proj) := (hl'.map i).map T.proj
  have h₂ := animatedAlgebras.isSmooth_of_isInvertibleEdge _ h₂
  have h₄ : animatedAlgebras.IsSmooth (e.map T.proj).edge :=
    animatedAlgebras.IsSmooth.comp (e₀₁ := e₀.map T.proj) (e₁₂ := (l.map i).map T.proj)
      (e₀₂ := e.map T.proj) (σ.map T.proj) h₁ h₂
  exact h₄

section Projections

variable (F y)

/-- The projection of the fibre product. -/
abbrev chartProduct.fst : chartProduct F y ⟶ T :=
  strictPullback.fst F (pointSlice.toBase Y y) (pointSlice.leftFibrations_points Y y)

/-- The projection of the fibre product to the affine under a point. -/
abbrev chartProduct.snd : chartProduct F y ⟶ pointSlice Y y :=
  strictPullback.snd F (pointSlice.toBase Y y) (pointSlice.leftFibrations_points Y y)

/-- The fibre product with the affine under a point is a pullback of prestacks. -/
theorem isPullback_chartProduct :
    IsPullback (chartProduct.fst F y) (chartProduct.snd F y) F (pointSlice.toBase Y y) :=
  IsPullback.of_map (ObjectProperty.ι _ ⋙ Over.forget _)
    (strictPullback.condition _ _ (pointSlice.leftFibrations_points Y y))
    (strictPullback.isPullback_points _ _ (pointSlice.leftFibrations_points Y y))

/-- The identity of a point is strongly initial in the affine under it. -/
theorem isStronglyInitial_identityPoint : IsStronglyInitial (pointSlice.identityPoint Y y) :=
  have := pointSlice.quasicategory_base Y
  HomInitial.isStronglyInitial_identity y

end Projections

namespace CoproductPoint

variable (P : CoproductPoint Φ F y)

theorem app_snd_point : (Hom.points (pointSlice.toBase Y y)).app _
    ((Hom.points (chartProduct.snd F y)).app _ P.point) = objectPoint Φ P.obj :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points
    (isPullback_chartProduct F y).w.symm) (op ⦋0⦌)) _).trans P.app_point

/-- The second leg. -/
def right : hoObj y ⟶ hoObj (objectPoint Φ P.obj) :=
  classOver (Hom.points (pointSlice.toBase Y y)) (pointSlice.toBase_identityPoint Y y)
    P.app_snd_point (edgeClass ((isStronglyInitial_identityPoint y).nonempty_edge _).some)

theorem right_eq (e : Edge (pointSlice.identityPoint Y y)
    ((Hom.points (chartProduct.snd F y)).app _ P.point)) : P.right =
      classOver (Hom.points (pointSlice.toBase Y y)) (pointSlice.toBase_identityPoint Y y)
        P.app_snd_point (edgeClass e) := by
  have := pointSlice.quasicategory_base (pointSlice Y y)
  exact congrArg (classOver _ _ _) ((isStronglyInitial_identityPoint y).hom_eq _ _)

variable [(nerveClasses Φ.left).Full] {t : T.points _⦋0⦌} (ht : IsStronglyInitial t) {M : J}
  (hM : (Hom.points F).app _ t = objectPoint Φ M)

/-- The first leg. -/
def left : M ⟶ P.obj :=
  (nerveClasses Φ.left).preimage (classOver (Hom.points F) hM P.app_point
    (edgeClass (ht.nonempty_edge _).some))

theorem map_left (e : Edge t ((Hom.points (chartProduct.fst F y)).app _ P.point)) :
    (nerveClasses Φ.left).map (P.left ht hM) =
      classOver (Hom.points F) hM P.app_point (edgeClass e) := by
  have := pointSlice.quasicategory_base T
  exact ((nerveClasses Φ.left).map_preimage _).trans
    (congrArg (classOver _ _ _) (ht.hom_eq _ _))

/-- **The coproduct.** -/
theorem existsUnique_comp_eq [(nerveClasses Φ.left).Faithful] (hF : leftFibrations (Hom.points F))
    {N : J} (u : M ⟶ N) (v : hoObj y ⟶ hoObj (objectPoint Φ N)) : ∃! n : P.obj ⟶ N,
      P.left ht hM ≫ n = u ∧ P.right ≫ (nerveClasses Φ.left).map n = v := by
  have := pointSlice.quasicategory_base T
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pointSlice Y y)
  obtain ⟨n, ⟨h₁, h₂⟩, hn⟩ := existsUnique_classOver hF (pointSlice.leftFibrations_points Y y) ht
    (isStronglyInitial_identityPoint y) P.isStronglyInitial_point
    (edgeClass (ht.nonempty_edge _).some)
    (edgeClass ((isStronglyInitial_identityPoint y).nonempty_edge _).some) hM
    (pointSlice.toBase_identityPoint Y y) P.app_point P.app_snd_point (objectPoint Φ N)
    ((nerveClasses Φ.left).map u) v
  obtain ⟨n, rfl⟩ := (nerveClasses Φ.left).map_surjective (X := P.obj) (Y := N) n
  have h (m : P.obj ⟶ N) : (nerveClasses Φ.left).map (P.left ht hM ≫ m) = classOver (Hom.points F)
      hM P.app_point (edgeClass (ht.nonempty_edge _).some) ≫ (nerveClasses Φ.left).map m :=
    ((nerveClasses Φ.left).map_comp _ _).trans (congrArg (· ≫ _) (P.map_left ht hM _))
  exact ⟨n, ⟨(nerveClasses Φ.left).map_injective ((h n).trans h₁), h₂⟩, fun m ⟨h₁, h₂⟩ =>
    (nerveClasses Φ.left).map_injective (hn _ ⟨(h m).symm.trans (congrArg _ h₁), h₂⟩)⟩

/-- The first leg is smooth. -/
theorem smooth_left {e : Edge t ((Hom.points (chartProduct.fst F y)).app _ P.point)}
    (he : animatedAlgebras.IsSmooth (T.proj.app _ e.edge)) :
    (α.map (P.left ht hM)).hom.toRingHom.Smooth := by
  have h₁ : Y.proj.app _ ((e.map (Hom.points F)).ofEq hM P.app_point).edge =
      T.proj.app _ e.edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj F) (op ⦋1⦌)) e.edge
  have h₂ : edgeClass ((nerve.edgeMk (P.left ht hM)).map Φ.left) =
      edgeClass ((e.map (Hom.points F)).ofEq hM P.app_point) :=
    (P.map_left ht hM e).trans (classOver_edgeClass _ _ _ _ _ rfl)
  have := pointSlice.quasicategory_base Y
  have hf := isSmooth_of_homMk_eq h₂ ((congrArg animatedAlgebras.IsSmooth h₁).mpr he)
  rw [proj_edgeMk] at hf
  exact (DiscreteValues.ringHom_discreteEdge_iff _ RingHom.Smooth.respectsIso).1 hf.2

end CoproductPoint

section Maps

variable {T' : Prestack k} {F' : T' ⟶ Y} {τ : T' ⟶ T} (w : τ ≫ F = F')

variable (y) in
/-- The map of fibre products of a map over `Y`. -/
def chartProduct.map : chartProduct F' y ⟶ chartProduct F y :=
  (isPullback_chartProduct F y).lift (chartProduct.fst F' y ≫ τ) (chartProduct.snd F' y)
    (by rw [Category.assoc, w, (isPullback_chartProduct F' y).w])

@[simp]
theorem chartProduct.map_fst : chartProduct.map y w ≫ chartProduct.fst F y =
    chartProduct.fst F' y ≫ τ :=
  (isPullback_chartProduct F y).lift_fst _ _ _

@[simp]
theorem chartProduct.map_snd : chartProduct.map y w ≫ chartProduct.snd F y =
    chartProduct.snd F' y :=
  (isPullback_chartProduct F y).lift_snd _ _ _

/-- **Maps of coproducts are given by edges** of the fibre products. -/
theorem CoproductPoint.exists_edge [(nerveClasses Φ.left).Full] [(nerveClasses Φ.left).Faithful]
    (hF : leftFibrations (Hom.points F)) (P : CoproductPoint Φ F y) (P' : CoproductPoint Φ F' y)
    {t : T.points _⦋0⦌} {t' : T'.points _⦋0⦌} (ht : IsStronglyInitial t)
    (ht' : IsStronglyInitial t') {M M' : J} (hM : (Hom.points F).app _ t = objectPoint Φ M)
    (hM' : (Hom.points F').app _ t' = objectPoint Φ M') {m : M ⟶ M'}
    (ε : Edge t ((Hom.points τ).app _ t'))
    (hε : (Hom.points F).app _ ε.edge = ((nerve.edgeMk m).map Φ.left).edge) {n : P.obj ⟶ P'.obj}
    (h₁ : P.left ht hM ≫ n = m ≫ P'.left ht' hM')
    (h₂ : P.right ≫ (nerveClasses Φ.left).map n = P'.right) :
    ∃ E : Edge P.point ((Hom.points (chartProduct.map y w)).app _ P'.point),
      (chartProduct F y).proj.app _ E.edge = (discreteEdge (α.map n)).edge := by
  have := pointSlice.quasicategory_base T
  have := pointSlice.quasicategory_base T'
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pointSlice Y y)
  have := pointSlice.quasicategory_base (chartProduct F y)
  have := pointSlice.quasicategory_base (chartProduct F' y)
  obtain ⟨E⟩ := P.isStronglyInitial_point.nonempty_edge
    ((Hom.points (chartProduct.map y w)).app _ P'.point)
  have hπ : (Hom.points (chartProduct.fst F y ≫ F)).app _
      ((Hom.points (chartProduct.map y w)).app _ P'.point) = objectPoint Φ P'.obj := by
    have : chartProduct.map y w ≫ chartProduct.fst F y ≫ F = chartProduct.fst F' y ≫ F' := by
      rw [reassoc_of% chartProduct.map_fst w, w]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points this) (op ⦋0⦌))
      P'.point).trans P'.app_point
  obtain ⟨c, hc⟩ := (nerveClasses Φ.left).map_surjective (X := P.obj) (Y := P'.obj)
    (classOver (Hom.points (chartProduct.fst F y ≫ F)) P.app_point hπ (edgeClass E))
  have hτ : (Hom.points (chartProduct.fst F y)).app _
      ((Hom.points (chartProduct.map y w)).app _ P'.point) = (Hom.points τ).app _
        ((Hom.points (chartProduct.fst F' y)).app _ P'.point) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points (chartProduct.map_fst w))
      (op ⦋0⦌)) P'.point
  have hσ : (Hom.points (chartProduct.snd F y)).app _
      ((Hom.points (chartProduct.map y w)).app _ P'.point) =
        (Hom.points (chartProduct.snd F' y)).app _ P'.point :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points (chartProduct.map_snd w))
      (op ⦋0⦌)) P'.point
  have hcn : c = n := by
    refine (P.existsUnique_comp_eq ht hM hF (m ≫ P'.left ht' hM') P'.right).unique
      ⟨(nerveClasses Φ.left).map_injective ?_, ?_⟩ ⟨h₁, h₂⟩
    · have hMτ : (Hom.points F).app _ ((Hom.points τ).app _ t') = objectPoint Φ M' :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points w) (op ⦋0⦌)) t').trans
          hM'
      have hPτ : (Hom.points F).app _ ((Hom.points τ).app _
          ((Hom.points (chartProduct.fst F' y)).app _ P'.point)) = objectPoint Φ P'.obj :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points w) (op ⦋0⦌)) _).trans
          P'.app_point
      obtain ⟨a⟩ := ht.nonempty_edge ((Hom.points (chartProduct.fst F y)).app _ P.point)
      obtain ⟨a'⟩ := ht'.nonempty_edge ((Hom.points (chartProduct.fst F' y)).app _ P'.point)
      have e₁ : (nerveClasses Φ.left).map c = classOver (Hom.points F) P.app_point hPτ
          (classOver (Hom.points (chartProduct.fst F y)) rfl hτ (edgeClass E)) :=
        hc.trans (classOver_classOver _ _ _ _ _ _ _).symm
      have e₂ : (nerveClasses Φ.left).map m = classOver (Hom.points F) hM hMτ (edgeClass ε) :=
        (classOver_edgeClass _ _ _ _ ((nerve.edgeMk m).map Φ.left) hε).symm
      have e₃ : (nerveClasses Φ.left).map (P'.left ht' hM') = classOver (Hom.points F) hMτ hPτ
          (classOver (Hom.points τ) rfl rfl (edgeClass a')) :=
        (P'.map_left ht' hM' a').trans ((classOver_congr (congrArg Hom.points w.symm) _ _ _ _
          _).trans (classOver_classOver _ _ _ _ _ _ _).symm)
      refine ((nerveClasses Φ.left).map_comp _ _).trans (Eq.trans ?_
        ((nerveClasses Φ.left).map_comp _ _).symm)
      rw [e₁, e₂, e₃, P.map_left ht hM a]
      exact (classOver_comp _ _ _ _ _ _).symm.trans ((congrArg _ (ht.hom_eq _ _)).trans
        (classOver_comp _ _ _ _ _ _))
    · obtain ⟨b⟩ := (isStronglyInitial_identityPoint y).nonempty_edge
        ((Hom.points (chartProduct.snd F y)).app _ P.point)
      obtain ⟨b'⟩ := (isStronglyInitial_identityPoint y).nonempty_edge
        ((Hom.points (chartProduct.snd F' y)).app _ P'.point)
      have e₁ : (nerveClasses Φ.left).map c = classOver (Hom.points (pointSlice.toBase Y y))
          P.app_snd_point P'.app_snd_point
            (classOver (Hom.points (chartProduct.snd F y)) rfl hσ (edgeClass E)) :=
        hc.trans ((classOver_congr (congrArg Hom.points (isPullback_chartProduct F y).w) _ _ _ _
          _).trans (classOver_classOver _ _ _ _ _ _ _).symm)
      rw [e₁, P.right_eq b, P'.right_eq b']
      exact (classOver_comp _ _ _ _ _ _).symm.trans
        (congrArg _ ((isStronglyInitial_identityPoint y).hom_eq _ _))
  subst hcn
  have hπ' : leftFibrations (Hom.points (chartProduct.fst F y ≫ F)) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _
        (pointSlice.leftFibrations_points Y y)) hF
  have := hπ'.innerFibration
  obtain ⟨E₁, hE₁⟩ := exists_edge_over_of_classOver (Hom.points (chartProduct.fst F y ≫ F))
    P.app_point hπ E (e' := (nerve.edgeMk c).map Φ.left) hc.symm
  exact ⟨E₁, proj_of_app_eq_edgeMk hE₁⟩

end Maps

/-- **Reflections**: every point has a universal edge to a point of the diagram, and this edge is an
isomorphism on `π₀`. -/
theorem exists_reflection [(nerveClasses Φ.left).Full] [(nerveClasses Φ.left).Faithful]
    (hΦ : IsEssentiallySurjectiveOnOrdinary Φ) (y : Y.points _⦋0⦌) :
    ∃ (U : J) (e : Edge y (objectPoint Φ U)),
      IsInvertibleEdge ((e.map Y.proj).map (animatedAlgebras.piZero k)) ∧
        ∀ {N : J} (p : hoObj y ⟶ hoObj (objectPoint Φ N)),
          ∃! v : U ⟶ N, edgeClass e ≫ (nerveClasses Φ.left).map v = p := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨A, y₀, e, hA, he, h⟩ := exists_ordinaryReflection y
  obtain ⟨U, g, hg⟩ := hΦ y₀ A hA
  obtain ⟨g', hg', hgg'⟩ := exists_inverse_edge hg
  obtain ⟨f, ⟨σ⟩⟩ := InfinityCat.exists_compStruct e g'
  have hf : edgeClass f = edgeClass e ≫ edgeClass g' :=
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨σ⟩).symm
  replace hgg' : edgeClass g ≫ edgeClass g' = 𝟙 _ := hgg'
  have : IsIso (edgeClass g) := (isInvertibleEdge_iff_isIso_class _).1 hg
  refine ⟨U, f, ?_, fun {N} p => ?_⟩
  · have h₁ := (isInvertibleEdge_iff_isIso_homEquiv _).1
      ((hg'.map Y.proj).map (animatedAlgebras.piZero k))
    refine (isInvertibleEdge_iff_isIso_homEquiv _).2 ?_
    rw [← nerve.homEquiv_comp ((σ.map Y.proj).map (animatedAlgebras.piZero k))]
    infer_instance
  · obtain ⟨t, ht, ht'⟩ := h (α.obj N) (objectPoint Φ N) (proj_objectPoint Φ N) p
    have key (v : U ⟶ N) : edgeClass f ≫ (nerveClasses Φ.left).map v = p ↔
        (nerveClasses Φ.left).map v = edgeClass g ≫ t := by
      have hv : edgeClass f ≫ (nerveClasses Φ.left).map v =
          edgeClass e ≫ inv (edgeClass g) ≫ (nerveClasses Φ.left).map v := by
        rw [← IsIso.eq_inv_of_hom_inv_id hgg']
        exact (congrArg (· ≫ _) hf).trans (Category.assoc _ _ _)
      rw [hv]
      refine ⟨fun hv => (IsIso.inv_comp_eq (edgeClass g)).1 (ht' _ hv), fun hv => ?_⟩
      exact (congrArg (edgeClass e ≫ ·) ((IsIso.inv_comp_eq (edgeClass g)).2 hv)).trans ht
    obtain ⟨v, hv⟩ := (nerveClasses Φ.left).map_surjective (X := U) (Y := N) (edgeClass g ≫ t)
    exact ⟨v, (key v).2 hv, fun v' hv' =>
      (nerveClasses Φ.left).map_injective (((key v').1 hv').trans hv.symm)⟩

end SatakeTheory.MainEquivalence
