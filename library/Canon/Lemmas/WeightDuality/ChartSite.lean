import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.EnoughPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemLimits
import Mathlib.CategoryTheory.Sites.Point.Map

/-!
# The site of the charts of a quotient stack has enough points

Every chart of a quotient stack is a scheme over the stack, with a level. So the geometric points
give enough points of the site of the charts. A map from a chart to a scheme comes from a unique map
of schemes.

## Main results

* `WeightDuality.isConservativeFamilyOfPoints_map`: images of enough points.
* `WeightDuality.isRightAdjoint_post`: a criterion for functors between categories of objects over
  an object.
-/

universe w

open CategoryTheory Limits Opposite GrothendieckTopology

noncomputable section

namespace WeightDuality

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor between categories of objects over an object has a left adjoint, if for every map `f`
to the image of this object there is a universal map to the images of objects over it. -/
theorem isRightAdjoint_post {v : C ⥤ D} {c : C} (h : ∀ {d : D} (f : d ⟶ v.obj c),
    ∃ (c' : C) (t : d ⟶ v.obj c'), ∀ {b : C} (a : b ⟶ c) (s : d ⟶ v.obj b), s ≫ v.map a = f →
      ∃! r : c' ⟶ b, t ≫ v.map r = s) : (Over.post (X := c) v).IsRightAdjoint := by
  refine isRightAdjoint_iff_hasInitial_structuredArrow.2 fun Y ↦ ?_
  obtain ⟨c', t, h⟩ := h Y.hom
  obtain ⟨g, hg, hg'⟩ := h (𝟙 c) Y.hom ((congrArg _ (v.map_id c)).trans (Category.comp_id _))
  choose r hr hr' using fun W : StructuredArrow Y (Over.post (X := c) v) ↦
    h W.right.hom W.hom.left (Over.w W.hom)
  let a : Y ⟶ (Over.post v).obj (Over.mk g) := Over.homMk t hg
  have hr₀ (W) : r W ≫ W.right.hom = g := hg' _ <|
    (congrArg (t ≫ ·) (v.map_comp (r W) W.right.hom)).trans <|
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hr W)).trans (Over.w W.hom))
  exact (IsInitial.ofUniqueHom (X := StructuredArrow.mk a)
    (fun W ↦ StructuredArrow.homMk (Over.homMk (r W) (hr₀ W)) (Over.OverMorphism.ext (hr W)))
    fun W m ↦ StructuredArrow.ext _ _ (Over.OverMorphism.ext
      (hr' W _ congr(($(StructuredArrow.w m)).left)))).hasInitial

variable [LocallySmall.{w} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} {ι : Type*}
  (v : ι → C ⥤ D) [∀ i, (v i).IsContinuous J K] [∀ i, (v i).IsCocontinuous J K]

/-- The images of enough points of a site under continuous and cocontinuous functors are enough
points, if every object is in the image of one of the functors. -/
theorem isConservativeFamilyOfPoints_map (hv : ∀ d, ∃ i c, Nonempty ((v i).obj c ≅ d))
    {P : ObjectProperty (Point.{w} J)} (hP : P.IsConservativeFamilyOfPoints) :
    (ObjectProperty.ofObj fun x : ι × P.FullSubcategory ↦
      x.2.obj.map (v x.1) K).IsConservativeFamilyOfPoints where
  jointlyReflectIsomorphisms_type := ⟨fun {M N} f hf ↦ by
    have h (i : ι) : IsIso (((v i).sheafPushforwardContinuous (Type w) J K).map f) :=
      (hP.jointlyReflectIsomorphisms_type.isIso_iff _).2 fun Φ ↦
        (NatIso.isIso_map_iff (Φ.obj.sheafFiberMapIso (v i) K (Type w)) f).1 (hf ⟨_, ⟨(i, Φ)⟩⟩)
    have h' (d : Dᵒᵖ) : IsIso (((sheafToPresheaf K _).map f).app d) := by
      obtain ⟨i, c, ⟨e⟩⟩ := hv d.unop
      have := h i
      exact (NatTrans.isIso_app_iff_of_iso f.hom e.op).2 <| inferInstanceAs <|
        IsIso ((sheafToPresheaf J _ ⋙ (evaluation _ _).obj (op c)).map
          (((v i).sheafPushforwardContinuous (Type w) J K).map f))
    have := NatIso.isIso_of_isIso_app ((sheafToPresheaf K _).map f)
    exact isIso_of_reflects_iso f (sheafToPresheaf K _)⟩

end WeightDuality

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- A map from a chart to a scheme comes from a unique map of schemes. -/
theorem Chart.existsUnique_toScheme_comp {p : Chart S F} {q : LisseEtale S F} {n : ℤ} {i : ℕ}
    (f : p ⟶ q.toChart i) (h : p.level ≤ i) (hn : f.power = n) :
    ∃! g : p.scheme n ⟶ q, p.toScheme n h ≫ LisseEtale.chartMap g (le_refl i) = f := by
  have h' : ofScheme (p.toScheme n h) rfl = 𝟙 (p.scheme n) := LisseEtale.Hom.ext rfl rfl
  refine ⟨ofScheme f hn, toScheme_comp f hn, fun g hg ↦ ?_⟩
  have := ofScheme_comp (hg.trans (toScheme_comp f hn).symm) (n := n) rfl rfl
  exact (Category.id_comp g).symm.trans ((congrArg (· ≫ g) h'.symm).trans (this.trans
    ((congrArg (· ≫ ofScheme f hn) h').trans (Category.id_comp _))))

/-- The charts over a scheme are schemes over it. -/
instance (p : LisseEtale S F) (i : ℕ) :
    (Over.post (X := p) (LisseEtale.charts S F i)).IsRightAdjoint :=
  WeightDuality.isRightAdjoint_post fun {q} (f : q ⟶ p.toChart i) ↦
    have h : q.level ≤ i := f.level_le
    ⟨q.scheme f.power, q.toScheme f.power h,
      fun {r} a (s : q ⟶ r.toChart i) (hs : s ≫ LisseEtale.chartMap a (le_refl i) = f) ↦
        Chart.existsUnique_toScheme_comp s h
          ((add_zero _).symm.trans (congrArg Chart.Hom.power hs))⟩

variable (S F) [IsAlgClosure k F]

/-- The site of the charts has enough points. -/
theorem exists_isConservativeFamilyOfPoints :
    ∃ P : ObjectProperty (Point.{0} (etaleTopology S F)), P.IsConservativeFamilyOfPoints :=
  ⟨_, WeightDuality.isConservativeFamilyOfPoints_map (LisseEtale.charts S F)
    (fun q ↦ ⟨q.level, q.scheme 0, ⟨(asIso (q.toScheme 0 le_rfl)).symm⟩⟩)
    (isConservativeFamilyOfPoints_toPoint S F)⟩

end WebsterWilliamson.QuotientStack
