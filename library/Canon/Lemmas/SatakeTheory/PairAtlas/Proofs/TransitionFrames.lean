import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopBundles
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopFrames
import Canon.Lemmas.SatakeTheory.PairAtlas.Proofs.DiscCharts

/-!
# Bundles with a given transition change by loops

A bundle on a curve may be given by a transition on two charts at a point. Its second section is a
frame on the disc at the point. If the transition is multiplied by a loop in the coordinate, then
the bundle is changed by this loop.

## Main result

* `SatakeTheory.HeckeSlices.exists_hasTransition`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra AlgebraicGeometry.SchemeTorsor
open LanglandsStatement ClassicalLanglands AlgebraicGeometry.SplitTorus
open BeilinsonDrinfeldGrassmannian ClassicalLanglands.CurveBridge SatakeTheory.CoarseFunctor
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

section

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {Y Y' Y₀ V₀ V₁ D : Over B} {P : SchemeTorsor G Y₀} {Q : SchemeTorsor G Y} {E : SchemeTorsor G Y'}

/-- **Maps of torsors from sections on two pieces** with one transition. -/
theorem exists_mapOver_sections {q : Y ⟶ Y₀} (n : MapOver q Q P) {r : Y ⟶ Y'} {j₀ : V₀ ⟶ Y}
    {j₁ : V₁ ⟶ Y} {i₀ : D ⟶ V₀} {i₁ : D ⟶ V₁} (hD : IsPullback i₀ i₁ j₀ j₁)
    (hV : IsOpenPair j₀ j₁) {g : D ⟶ G} {s₀ : V₀ ⟶ P.tot} {s₁ : V₁ ⟶ P.tot}
    (hs₀ : s₀ ≫ P.proj = j₀ ≫ q) (hs₁ : s₁ ≫ P.proj = j₁ ≫ q)
    (hs : i₁ ≫ s₁ = lift (i₀ ≫ s₀) g ≫ P.act) {x₀ : V₀ ⟶ E.tot} {x₁ : V₁ ⟶ E.tot}
    (hx₀ : x₀ ≫ E.proj = j₀ ≫ r) (hx₁ : x₁ ≫ E.proj = j₁ ≫ r)
    (hx : i₁ ≫ x₁ = lift (i₀ ≫ x₀) g ≫ E.act) :
    ∃ m : MapOver r Q E, ∀ {T : Over B} {t : T ⟶ Q.tot} {p : T ⟶ V₁},
      t ≫ Q.proj = p ≫ j₁ → t ≫ n.hom = p ≫ s₁ → t ≫ m.hom = p ≫ x₁ := by
  let t₀ : V₀ ⟶ Q.tot := n.isPullback.lift s₀ j₀ hs₀
  let t₁ : V₁ ⟶ Q.tot := n.isPullback.lift s₁ j₁ hs₁
  have h₀ : t₀ ≫ Q.proj = j₀ := n.isPullback.lift_snd _ _ _
  have h₁ : t₁ ≫ Q.proj = j₁ := n.isPullback.lift_snd _ _ _
  have h₀' : t₀ ≫ n.hom = s₀ := n.isPullback.lift_fst _ _ _
  have h₁' : t₁ ≫ n.hom = s₁ := n.isPullback.lift_fst _ _ _
  have ht : i₁ ≫ t₁ = lift (i₀ ≫ t₀) g ≫ Q.act := by
    refine n.isPullback.hom_ext ?_ ?_
    · rw [act_lift_mapOver, Category.assoc, Category.assoc, h₀', h₁', hs]
    · rw [act_lift_proj, Category.assoc, Category.assoc, h₀, h₁, hD.w]
  obtain ⟨u, ⟨hu, hu₀, hu₁⟩, -⟩ := existsUnique_desc_sections Q hD hV h₀ h₁ ht E.action x₀ x₁ hx
  have hp : u ≫ E.proj = Q.proj ≫ r := by
    refine hom_ext_sections Q hD hV h₀ h₁ ht ?_ ?_ ?_ ?_
    · rw [← Category.assoc, hu, act_lift_proj, Category.assoc]
    · rw [← Category.assoc, Q.act_proj, Category.assoc]
    · rw [← Category.assoc, hu₀, ← Category.assoc, h₀, hx₀]
    · rw [← Category.assoc, hu₁, ← Category.assoc, h₁, hx₁]
  refine ⟨⟨u, isPullback_of_equivariant u hp hu, hu⟩, fun {T t p} h h' ↦ ?_⟩
  have h₂ : t = p ≫ t₁ := n.isPullback.hom_ext (by rw [h', Category.assoc, h₁'])
    (by rw [h, Category.assoc, h₁])
  rw [h₂, Category.assoc, hu₁]

end

variable {k : Type u} [Field k] {G C Y : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {R₀ R₁ R' R A : CommAlgCat.{u} k} {a : R₀ ⟶ R} {r : R₁ ⟶ R'}
  {b : R' ⟶ R} {i₀ : affineBase R₀ ⟶ C} {i₁ : affineBase R₁ ⟶ C} {P : SchemeTorsor G C}
  {f₀ : affineBase R₀ ⟶ P.tot} {f₁ : affineBase R₁ ⟶ P.tot} {g : affineBase R ⟶ G}
  {E : SchemeTorsor G (C ⊗ affineBase A)} {e₀ : affineBase ((chartFunctor R₀).obj A) ⟶ E.tot}
  {e₁ : affineBase ((chartFunctor R₁).obj A) ⟶ E.tot}
  {c : affineBase ((chartFunctor R').obj A) ⟶ G} {Q : SchemeTorsor G Y} {j : Y ⟶ C ⊗ affineBase A}
  {j₀ : affineBase ((chartFunctor R₀).obj A) ⟶ Y} {j₁ : affineBase ((chartFunctor R').obj A) ⟶ Y}

/-- **Torsors on a smaller part of two charts** with a family that has another transition: if this
differs by a point of the group on the smaller chart, then there is a map. -/
theorem exists_mapOver_charts (hf₀ : f₀ ≫ P.proj = i₀) (hf₁ : f₁ ≫ P.proj = i₁)
    (hf : affineMap (r ≫ b) ≫ f₁ = lift (affineMap a ≫ f₀) g ≫ P.act)
    (he₀ : e₀ ≫ E.proj = chartIncl i₀ A) (he₁ : e₁ ≫ E.proj = chartIncl i₁ A)
    (he : affineMap ((BunUnipotent.chartMap (r ≫ b)).app A) ≫ e₁ =
      lift (affineMap ((BunUnipotent.chartMap a).app A) ≫ e₀) ((affineMap (chartLeft R A) ≫ g) *
        (affineMap ((BunUnipotent.chartMap b).app A) ≫ c)) ≫ E.act)
    (hj₀ : j₀ ≫ j = chartIncl i₀ A) (hj₁ : j₁ ≫ j = chartIncl (affineMap r ≫ i₁) A)
    (hD : IsPullback (affineMap ((BunUnipotent.chartMap a).app A))
      (affineMap ((BunUnipotent.chartMap b).app A)) j₀ j₁)
    (hV : IsOpenPair j₀ j₁) (n : MapOver (j ≫ fst C _) Q P) :
    ∃ m : MapOver j Q E, ∀ {T : Over (Spec (CommRingCat.of k))} {t : T ⟶ Q.tot}
      {p : T ⟶ affineBase ((chartFunctor R').obj A)}, t ≫ Q.proj = p ≫ j₁ →
        t ≫ n.hom = p ≫ affineMap (chartLeft R' A) ≫ affineMap r ≫ f₁ →
          t ≫ m.hom = lift (p ≫ affineMap ((BunUnipotent.chartMap r).app A) ≫ e₁) (p ≫ c)⁻¹ ≫
            E.act := by
  have hl {R R' : CommAlgCat.{u} k} (a : R ⟶ R') : affineMap ((BunUnipotent.chartMap a).app A) ≫
      affineMap (chartLeft R A) = affineMap (chartLeft R' A) ≫ affineMap a := by
    rw [← affineMap_comp, chartLeft_chartMap, affineMap_comp]
  have hm : affineMap ((BunUnipotent.chartMap b).app A) ≫
      affineMap ((BunUnipotent.chartMap r).app A) =
        affineMap ((BunUnipotent.chartMap (r ≫ b)).app A) := by
    rw [← affineMap_comp]
    exact congrArg affineMap (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl))
  obtain ⟨m, hm⟩ := exists_mapOver_sections (E := E) (r := j) n hD hV
    (s₀ := affineMap (chartLeft R₀ A) ≫ f₀) (s₁ := affineMap (chartLeft R' A) ≫ affineMap r ≫ f₁)
    (g := affineMap (chartLeft R A) ≫ g) (x₀ := e₀)
    (x₁ := lift (affineMap ((BunUnipotent.chartMap r).app A) ≫ e₁) c⁻¹ ≫ E.act)
    (by rw [Category.assoc, hf₀, ← Category.assoc j₀, hj₀, chartIncl_fst])
    (by rw [Category.assoc, Category.assoc, hf₁, ← Category.assoc j₁, hj₁, chartIncl_fst])
    (by rw [← Category.assoc, hl, Category.assoc, ← affineMap_comp_assoc r b, hf, comp_lift_assoc,
        ← Category.assoc (affineMap ((BunUnipotent.chartMap a).app A)), hl, Category.assoc])
    (he₀.trans hj₀.symm) (by rw [act_lift_proj, Category.assoc, he₁, chartMap_chartIncl, hj₁])
    (by rw [comp_lift_assoc, ← Category.assoc, hm, he, GrpObj.comp_inv,
        ← GrpObj.RightAction.act_mul, mul_inv_cancel_right])
  exact ⟨m, fun h h' ↦ (hm h h').trans (by rw [comp_lift_assoc, GrpObj.comp_inv])⟩

end AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FinitePresentation k H] {x : specOver (.of k k) ⟶ X} (D : PointedCover x)

/-- **Each transition has a bundle with a frame on the disc** whose changes by loops have the
products of the transition and the loops. -/
theorem exists_hasTransition (g : Points k H D.R) :
    ∃ (E₁ : SchemeTorsor (hopfGroup k H) (X ⊗ specOver (.of k k)))
      (σ : DiscFrame D.isAffineOpen₁ D.isCoordinate D.le_preimage E₁), HasTransition D σ g := by
  have := DiscCover.flat_hopfGroup (k := k) (H := H)
  have := DiscCover.locallyOfFinitePresentation_hopfGroup (k := k) (H := H)
  have hD : IsPullback (affineMap D.a₀) (affineMap D.a₁) (chartι D.isAffineOpen₀)
      (chartι D.isAffineOpen₁) :=
    isPullback_chartι _ _ (D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t)
  obtain ⟨E₀, f₀, f₁, hf₀, hf₁, hf⟩ := exists_transition hD
    (isOpenPair_chartι D.isAffineOpen₀ D.isAffineOpen₁ D.sup_eq_top)
    (algHomEquivSpec (pointHom g) : affineBase D.R ⟶ hopfGroup k H)
  obtain ⟨d, hd, hd'⟩ := D.exists_discChart
  let q := fst X (specOver (.of k k))
  let σ : DiscFrame D.isAffineOpen₁ D.isCoordinate D.le_preimage (E₀.pullback q) :=
    ⟨(E₀.isPullback_pullbackFst q).lift (seriesMap (A := .of k k) d ≫ f₁) (seriesDisc _ _ _)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf₁).trans hd')),
      IsPullback.lift_snd _ _ _ _⟩
  refine ⟨_, σ, fun A h φ hφ hφT ψ hψ hψT E e₀ e₁ he₀ he₁ he ↦ ?_⟩
  let f : CommAlgCat.of k k →ₐ[k] A := Algebra.ofId k A
  obtain ⟨j₀, j₁, hj₀, hj₁, hV, hP⟩ := D.exists_offCharts f
  obtain ⟨φ', hφ', hφT', hφφ'⟩ := PointedCover.exists_offLoop hφ hφT
  let c : affineBase ((chartFunctor (chartAlg X.hom D.offChart)).obj A) ⟶ hopfGroup k H :=
    algHomEquivSpec (pointHom (pointsMap k H φ' h))
  have hc : (algHomEquivSpec (pointHom (pointsMap k H Algebra.TensorProduct.includeLeft g *
      pointsMap k H φ h)) : affineBase ((chartFunctor D.R).obj A) ⟶ hopfGroup k H) =
        (affineMap (chartLeft D.R A) ≫ algHomEquivSpec (pointHom g)) *
          (affineMap ((BunUnipotent.chartMap D.offRes).app A) ≫ c) := by
    refine (algHomEquivSpec_mul _ _).trans (congrArg₂ (· * ·) (algHomEquivSpec_comp _ _)
      (Eq.trans ?_ (algHomEquivSpec_comp _ _)))
    rw [← hφφ']
    rfl
  have hj₁' : j₁ ≫ graphsComplementι _ =
      chartIncl (affineMap D.toOff ≫ chartι D.isAffineOpen₁) A :=
    hj₁.trans (congrArg (chartIncl (R := chartAlg X.hom D.offChart) · A)
      (chartRes_chartι _ _ _).symm)
  have hq : offToBase (oneTuple x) f ≫ q = graphsComplementι _ ≫ fst X _ := by
    rw [offToBase, Category.assoc, whiskerLeft_fst]
  obtain ⟨m, hm⟩ := exists_mapOver_charts (r := D.toOff) (b := D.offRes) (c := c) hf₀ hf₁
    (D.toOff_offRes.symm ▸ hf) he₀ he₁ (by
      rw [← hc, ← he]
      exact congrArg (fun z ↦ affineMap ((BunUnipotent.chartMap z).app A) ≫ e₁) D.toOff_offRes)
    hj₀ hj₁' hP hV
    ((MapOver.ofPullback (E₀.pullback q) (offToBase (oneTuple x) f)).compOver
      (MapOver.ofPullback E₀ q) hq)
  let M : Modification A (oneTuple x) (E₀.pullback q) := ⟨f, E, m⟩
  obtain ⟨p, rfl, hp⟩ := PointedCover.exists_puncturedDisc hd f hφ' hφT' hψ hψT
  refine ⟨M, rfl, (exists_isLoopFrame_iff σ M).1 ⟨discChart d f ≫ e₁, ?_, ?_⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he₁).trans (discChart_chartIncl f hd'))
  · have h₁ : (algHomEquivSpec p : puncturedDiscOver k A ⟶ _) ≫ c =
        loopSection k H A (pointsMap k H (p.comp φ') h) := (algHomEquivSpec_comp _ _).symm
    have h₂ := hm (t := offFrame σ M) (p := algHomEquivSpec p) (by
      refine (offFrame_proj σ M).trans (graphsComplement.hom_ext ((paramOff_ι _ _ _ _).trans ?_))
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hj₁').trans
        (puncturedChart_chartIncl hp hd'))).symm) (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E₀.pullbackFst q)
        (offFrame_fst σ M)).trans (Eq.trans ?_ (puncturedChart_comp hp f₁).symm))
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _)))))
    have h₃ {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ E.tot) (g : T ⟶ hopfGroup k H) :
        lift (lift t g⁻¹ ≫ E.act) g ≫ E.act = t := by
      rw [← GrpObj.RightAction.act_mul, inv_mul_cancel, GrpObj.RightAction.act_one_point]
    refine Eq.trans ?_ (congrArg (fun z ↦ lift z _ ≫ E.act)
      (h₂.trans (congrArg (fun z ↦ lift _ z⁻¹ ≫ E.act) h₁))).symm
    refine Eq.trans ?_ (h₃ _ _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e₁) hp.symm).trans
      (Category.assoc _ _ _))

end SatakeTheory.HeckeSlices

end
