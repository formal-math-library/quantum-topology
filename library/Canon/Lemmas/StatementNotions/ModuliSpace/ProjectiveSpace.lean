import Canon.Lemmas.StatementNotions.ModuliSpace.Coordinates
import Canon.Lemmas.StatementNotions.ModuliSpace.ScaledFunction
import Canon.Lemmas.StatementNotions.ModuliSpace.SEquivalence

/-!
# Projective space as a moduli space

The tuples of `n + 1` functions, read up to units, are the families of points of the quotient of
affine space by the multiplicative group. Those without common zeros have projective `n`-space as
moduli space.

## Main definitions

* `StatementNotions.ScaledFunction.withoutCommonZeros k n`: these tuples.
* `StatementNotions.ScaledFunction.toProjectiveSpace k n`: their map to projective space.

## Main results

* `StatementNotions.ScaledFunction.isModuliSpace_toProjectiveSpace`: it is the moduli space.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace StatementNotions.ScaledFunction

variable (k : Type) [Field k] (n : ℕ)

/-- The tuples of functions without common zeros. -/
def withoutCommonZeros : ObjectProperty (ScaledFunction k (Fin (n + 1))) :=
  fun a => ⨆ i, a.base.left.basicOpen (a.val i) = ⊤

variable {k n} {a b : (withoutCommonZeros k n).FullSubcategory}

variable (a) in
theorem exists_coordinateMap : ∃ q : a.obj.base ⟶ Over.mk (projectiveSpaceToBase n k),
    HasCoordinates (projectiveSpaceChartData n k) q.left a.obj.val := by
  obtain ⟨g, hg, h⟩ := exists_hasCoordinates a.obj.base.hom a.property
  exact ⟨Over.homMk g hg, h⟩

variable (a) in
/-- The map to projective space given by functions without common zeros. -/
def coordinateMap : a.obj.base ⟶ Over.mk (projectiveSpaceToBase n k) :=
  (exists_coordinateMap a).choose

variable (a) in
theorem hasCoordinates_coordinateMap :
    HasCoordinates (projectiveSpaceChartData n k) (coordinateMap a).left a.obj.val :=
  (exists_coordinateMap a).choose_spec

theorem eq_coordinateMap {q : a.obj.base ⟶ Over.mk (projectiveSpaceToBase n k)}
    (h : HasCoordinates (projectiveSpaceChartData n k) q.left a.obj.val) : q = coordinateMap a :=
  Over.OverMorphism.ext (h.eq (hasCoordinates_coordinateMap a)
    ((Over.w q).trans (Over.w (coordinateMap a)).symm))

/-- The map does not change under arrows. -/
theorem map_comp_coordinateMap (f : a ⟶ b) : f.hom.map ≫ coordinateMap b = coordinateMap a :=
  eq_coordinateMap ((hasCoordinates_coordinateMap b).comp f.hom.map.left f.hom.unit.isUnit
    f.hom.pull_val)

/-- Families with the same map to projective space are related by an arrow. -/
theorem exists_hom (g : a.obj.base ⟶ b.obj.base) (h : g ≫ coordinateMap b = coordinateMap a)
    {i : Fin (n + 1)} (hi : IsUnit (a.obj.val i)) : ∃ f : a ⟶ b, f.hom.map = g := by
  have h1 := (hasCoordinates_coordinateMap b).comp g.left isUnit_one fun i => (one_mul _).symm
  have h2 := hasCoordinates_coordinateMap a
  rw [← h] at h2
  obtain ⟨u, hu⟩ := h1.exists_unit h2 hi
  exact ⟨⟨⟨g, u, hu⟩⟩, rfl⟩

variable (k n) in
/-- The map of the tuples without common zeros to projective space. -/
def toProjectiveSpace : Cocone ((withoutCommonZeros k n).ι ⋙ toBase) where
  pt := Over.mk (projectiveSpaceToBase n k)
  ι :=
    { app := coordinateMap
      naturality := fun _ _ f => (map_comp_coordinateMap f).trans (Category.comp_id _).symm }

section Charts

variable {S : Over (Spec (CommRingCat.of k))} (q : S ⟶ Over.mk (projectiveSpaceToBase n k))
  {i : Fin (n + 1)} (h : ⊤ ≤ q.left ⁻¹ᵁ (projectiveSpaceChartData n k).chart i)

/-- The coordinates of a map to a chart of projective space, scaled so that one of them is one. -/
def chartFamily : (withoutCommonZeros k n).FullSubcategory :=
  ⟨⟨S, fun l => q.left.appLE _ ⊤ h ((projectiveSpaceChartData n k).ratio i l)⟩,
    (hasCoordinates_of_le h).iSup_basicOpen⟩

theorem coordinateMap_chartFamily : coordinateMap (chartFamily q h) = q :=
  (eq_coordinateMap (hasCoordinates_of_le h)).symm

theorem isUnit_chartFamily : IsUnit ((chartFamily q h).obj.val i) := by
  have h1 : (chartFamily q h).obj.val i = 1 :=
    (congrArg _ ((projectiveSpaceChartData n k).ratio_self i)).trans (map_one _)
  exact h1 ▸ isUnit_one

end Charts

/-- Maps of the families to a scheme agree where the maps to projective space do. -/
theorem comp_app_eq (s : Cocone ((withoutCommonZeros k n).ι ⋙ toBase))
    (g : a.obj.base ⟶ b.obj.base) (h : g ≫ coordinateMap b = coordinateMap a)
    {i : Fin (n + 1)} (hi : IsUnit (a.obj.val i)) : g ≫ s.ι.app b = s.ι.app a := by
  obtain ⟨f, rfl⟩ := exists_hom g h hi
  exact s.w f

variable (k n) in
/-- The coordinates of a chart of projective space. -/
def chartPoint (i : Fin (n + 1)) : (withoutCommonZeros k n).FullSubcategory :=
  let U := (projectiveSpaceChartData n k).chart i
  chartFamily (S := Over.mk (U.ι ≫ projectiveSpaceToBase n k)) (Over.homMk U.ι) (i := i)
    U.ι_preimage_self.ge

theorem coordinateMap_chartPoint (i : Fin (n + 1)) :
    (coordinateMap (chartPoint k n i)).left = ((projectiveSpaceChartData n k).chart i).ι :=
  congrArg CommaMorphism.left (coordinateMap_chartFamily _ _)

/-- A map of the families to a scheme, on a family in a chart. -/
theorem comp_app_chartPoint (s : Cocone ((withoutCommonZeros k n).ι ⋙ toBase)) {i j : Fin (n + 1)}
    (hi : IsUnit (a.obj.val i))
    (g : a.obj.base.left ⟶ ((projectiveSpaceChartData n k).chart j).toScheme)
    (h : g ≫ ((projectiveSpaceChartData n k).chart j).ι = (coordinateMap a).left) :
    g ≫ (s.ι.app (chartPoint k n j)).left = (s.ι.app a).left := by
  refine congrArg CommaMorphism.left (comp_app_eq s (b := chartPoint k n j) (Over.homMk g ?_)
    (Over.OverMorphism.ext ?_) hi)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    exact Over.w (coordinateMap a)
  · exact (congrArg (g ≫ ·) (coordinateMap_chartPoint j)).trans h

variable (k n) in
/-- The covering of projective space by its charts. -/
abbrev chartCover : (projectiveSpaceRing n k).OpenCover :=
  (projectiveSpaceRing n k).openCoverOfIsOpenCover (projectiveSpaceChartData n k).chart
    (IsOpenCover.mk (projectiveSpaceChartData n k).iSup_chart)

/-- Every map of the families to a scheme comes from a map of projective space. -/
theorem exists_desc (s : Cocone ((withoutCommonZeros k n).ι ⋙ toBase)) :
    ∃ m : Over.mk (projectiveSpaceToBase n k) ⟶ s.pt, ∀ i : Fin (n + 1),
      ((projectiveSpaceChartData n k).chart i).ι ≫ m.left = (s.ι.app (chartPoint k n i)).left := by
  let D := projectiveSpaceChartData n k
  let m : projectiveSpaceRing n k ⟶ s.pt.left :=
    (chartCover k n).glueMorphisms (fun i => (s.ι.app (chartPoint k n i)).left) fun i j => by
      let p := pullback.fst ((chartCover k n).f i) ((chartCover k n).f j)
      let q : Over.mk (p ≫ (D.chart i).ι ≫ projectiveSpaceToBase n k) ⟶
          Over.mk (projectiveSpaceToBase n k) := Over.homMk (p ≫ (D.chart i).ι)
      have hq : ⊤ ≤ q.left ⁻¹ᵁ D.chart i :=
        (p.preimage_mono (D.chart i).ι_preimage_self.ge)
      have h1 : (coordinateMap (chartFamily q hq)).left = p ≫ (D.chart i).ι :=
        congrArg CommaMorphism.left (coordinateMap_chartFamily q hq)
      exact (comp_app_chartPoint s (isUnit_chartFamily q hq) p h1.symm).trans
        (comp_app_chartPoint s (isUnit_chartFamily q hq) _
          (pullback.condition.symm.trans h1.symm)).symm
  have hm (i : Fin (n + 1)) : (D.chart i).ι ≫ m = (s.ι.app (chartPoint k n i)).left :=
    (chartCover k n).ι_glueMorphisms _ _ i
  refine ⟨Over.homMk m ((chartCover k n).hom_ext _ _ fun i => ?_), hm⟩
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ s.pt.hom) (hm i)).trans (Over.w (s.ι.app (chartPoint k n i))))

/-- The map of projective space induces the given one. -/
theorem coordinateMap_comp {s : Cocone ((withoutCommonZeros k n).ι ⋙ toBase)}
    {m : Over.mk (projectiveSpaceToBase n k) ⟶ s.pt}
    (hm : ∀ i : Fin (n + 1), ((projectiveSpaceChartData n k).chart i).ι ≫ m.left =
      (s.ι.app (chartPoint k n i)).left) (a : (withoutCommonZeros k n).FullSubcategory) :
    (coordinateMap a).left ≫ m.left = (s.ι.app a).left := by
  let D := projectiveSpaceChartData n k
  let q := (coordinateMap a).left
  have hcov : IsOpenCover fun i => q ⁻¹ᵁ D.chart i :=
    IsOpenCover.mk ((q.preimage_iSup _).symm.trans ((congrArg _ D.iSup_chart).trans q.preimage_top))
  refine (a.obj.base.left.openCoverOfIsOpenCover _ hcov).hom_ext _ _ fun (i : Fin (n + 1)) => ?_
  let V := q ⁻¹ᵁ D.chart i
  let j : Over.mk (V.ι ≫ a.obj.base.hom) ⟶ a.obj.base := Over.homMk V.ι rfl
  let q' := j ≫ coordinateMap a
  have hq : ⊤ ≤ q'.left ⁻¹ᵁ D.chart i := V.ι_preimage_self.ge
  have h1 : coordinateMap (chartFamily q' hq) = q' := coordinateMap_chartFamily q' hq
  have h2 := congrArg CommaMorphism.left
    (comp_app_eq s (a := chartFamily q' hq) (b := a) j h1.symm (isUnit_chartFamily q' hq))
  have h3 := comp_app_chartPoint s (isUnit_chartFamily q' hq) (q.resLE (D.chart i) V le_rfl)
    ((Scheme.Hom.resLE_comp_ι q le_rfl).trans (congrArg CommaMorphism.left h1).symm)
  refine Eq.trans ?_ (h3.trans h2.symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hm i))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ m.left) (Scheme.Hom.resLE_comp_ι q le_rfl)).symm.trans (Category.assoc _ _ _))

/-- **Projective space is universal** for the maps of the tuples without common zeros to schemes. -/
def isColimitToProjectiveSpace : IsColimit (toProjectiveSpace k n) :=
  IsColimit.ofExistsUnique fun s => by
    obtain ⟨m, hm⟩ := exists_desc s
    refine ⟨m, fun a => Over.OverMorphism.ext ?_, fun m' h' => Over.OverMorphism.ext ?_⟩
    · exact coordinateMap_comp hm a
    · refine (chartCover k n).hom_ext _ _ fun i => ?_
      refine Eq.trans ?_ (hm i).symm
      exact (congrArg (· ≫ m'.left) (coordinateMap_chartPoint i)).symm.trans
        (congrArg CommaMorphism.left (h' (chartPoint k n i)))

/-- On a scheme with one point one of the functions is invertible. -/
theorem exists_isUnit (a : (withoutCommonZeros k n).FullSubcategory) [Nonempty a.obj.base.left]
    [Subsingleton a.obj.base.left] : ∃ i, IsUnit (a.obj.val i) := by
  let x := Classical.arbitrary a.obj.base.left
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (a.property.ge (Opens.mem_top x))
  refine ⟨i, ?_⟩
  have h : ⊤ ≤ a.obj.base.left.basicOpen (a.obj.val i) := fun y _ => Subsingleton.elim x y ▸ hi
  exact restrictFunction_top (a.obj.val i) ▸ isUnit_restrictFunction h

/-- **Projective space is the moduli space of the tuples of functions without common zeros**, read
up to units. -/
theorem isModuliSpace_toProjectiveSpace : IsModuliSpace (toProjectiveSpace k n) where
  nonempty_isColimit := ⟨isColimitToProjectiveSpace⟩
  exists_lift K _ _ b p := by
    let x : (Over.mk b).left := (default : Spec (CommRingCat.of K))
    have : Subsingleton (Over.mk b).left := inferInstanceAs (Subsingleton (Spec (.of K)))
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 ((projectiveSpaceChartData n k).iSup_chart.ge
      (Opens.mem_top (p.left x)))
    have h : ⊤ ≤ p.left ⁻¹ᵁ (projectiveSpaceChartData n k).chart i := fun y _ =>
      Subsingleton.elim x y ▸ hi
    exact ⟨chartFamily p h, Iso.refl _,
      (Category.id_comp p).trans (coordinateMap_chartFamily p h).symm⟩
  eq_iff K _ _ b x y _ _ := by
    refine ⟨fun h => ?_, eq_of_isSEquivalent (toProjectiveSpace k n)⟩
    let e : y.left.obj.base.left ≅ Spec (CommRingCat.of K) := (Over.forget _).mapIso (asIso y.hom)
    have : Nonempty y.left.obj.base.left := ⟨e.inv default⟩
    have : Subsingleton y.left.obj.base.left := (Scheme.homeoOfIso e).toEquiv.subsingleton
    obtain ⟨i, hi⟩ := exists_isUnit y.left
    have hg : y.hom ≫ inv x.hom ≫ (toProjectiveSpace k n).ι.app x.left =
        (toProjectiveSpace k n).ι.app y.left := by
      rw [h, IsIso.hom_inv_id_assoc]
    have hg' : (y.hom ≫ inv x.hom) ≫ x.hom = y.hom := by simp
    obtain ⟨f, hf⟩ := exists_hom (y.hom ≫ inv x.hom : ((withoutCommonZeros k n).ι ⋙ toBase).obj _ ⟶ _)
      ((Category.assoc _ _ _).trans hg) hi
    let g : y ⟶ x := CostructuredArrow.homMk f ((congrArg (· ≫ x.hom) hf).trans hg')
    have : ((withoutCommonZeros k n).ι ⋙ toBase).IsStronglyCartesian
      (((withoutCommonZeros k n).ι ⋙ toBase).map g.left) g.left := isStronglyCartesian_ι_comp f
    exact .rel _ _ (isDegeneration_of_hom g)

end StatementNotions.ScaledFunction
