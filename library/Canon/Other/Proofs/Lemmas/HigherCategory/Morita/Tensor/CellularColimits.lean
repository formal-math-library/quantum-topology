import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCells
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeLeftExtended
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.StableFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension

/-!
# Colimits of the cellular maps under a map, for algebras on cellular maps

For an algebra on the cellular maps into `k`, the diagram of the cellular maps under `d` in the
value at the source of `d` is in each cell invertibly homotopic to the bar construction there,
restricted along a final functor. So it has a colimit which all maps out of that source preserve
once the bar constructions at the cells have tensor stable colimits.

## Main results

* `Canon.NerveSection.exists_commaCylinder`
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

namespace MultiSimplex

variable {n : ℕ}

/-- The cellular maps into `k`, over multi-simplices. -/
abbrev cellularForget (k : MultiSimplex n) : (CellularOver k)ᵒᵖ ⥤ (MultiSimplex n)ᵒᵖ :=
  ((cellularOver k).ι ⋙ Over.forget k).op

variable {k : MultiSimplex n}

/-- The arrows of the cellular maps under `d`, as a transformation to the source of `d`. -/
def commaTransform (d : (Over k)ᵒᵖ) :
    CostructuredArrow.proj (cellularOver k).ι.op d ⋙ cellularForget k ⟶
      (Functor.const _).obj (op d.unop.left) where
  app x := x.hom.unop.left.op
  naturality _ _ f := Quiver.Hom.unop_inj
    ((congrArg (fun h ↦ h.unop.left) (CostructuredArrow.w f)).trans (Category.id_comp _).symm)

/-- The spans over a cell, from the cellular maps under `d` to their restrictions. -/
noncomputable def cellTransformUnder (d : (Over k)ᵒᵖ) (c : Cell d.unop.left) :
    (activeUnder d).ι ⋙ CostructuredArrow.map (toCell d c) ⟶
      cellProjection d c ⋙ barUnder (cellMap c ≫ d.unop.hom) ⋙ (activeUnder _).ι where
  app X := CostructuredArrow.homMk
    (ObjectProperty.homMk (Over.homMk (spanIncl (cellMap c ≫ X.obj.hom.unop.left)) rfl :
      (cellProjectionObj d c X).obj.obj ⟶ X.obj.left.unop.obj) :
        (barInclusion _).obj (cellProjectionObj d c X) ⟶ X.obj.left.unop).op
    (Quiver.Hom.unop_inj (Over.OverMorphism.ext
      ((congrArg (· ≫ spanIncl _) (eq_endsMap (isActive_toSpan
        (cellMap c ≫ X.obj.hom.unop.left))).symm).trans (toSpan_comp _))))
  naturality {_ _} f := CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (exists_cellProjectionMap d c f).choose_spec.1.symm)))

end MultiSimplex

namespace NerveSection

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}
  (t₀ : NerveSection (nerveMap (cellularForget k)) F)

/-- The values at the cellular maps under `d`, pushed forward to the value at the source of `d`. -/
noncomputable def commaPush (d : (Over k)ᵒᵖ) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (CostructuredArrow (cellularOver k).ι.op d)) ⟶
      F.obj (op d.unop.left) :=
  pushforwardNerve (G := CostructuredArrow.proj (cellularOver k).ι.op d ⋙ cellularForget k)
    (t₀.pullback (nerveMap (CostructuredArrow.proj (cellularOver k).ι.op d))) (commaTransform d)

/-- The bar construction of a section on the cellular maps, as a diagram in the unit cell. -/
noncomputable def cellularBar (φ : one n ⟶ k) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex φ)ᵒᵖ) ⟶ F.obj (op (one n)) :=
  pushforwardNerve (G := (barShape φ).ι.op ⋙ activeProjection k)
    (t₀.pullback (nerveMap (barInclusion φ).op))
    (Functor.whiskerLeft (barShape φ).ι.op (endsTransform k))

/-- Pushed along an arrow out of `d` the values are those at the composed arrows. -/
theorem commaPush_map {d d' : (Over k)ᵒᵖ} (e : d ⟶ d') :
    t₀.commaPush d ≫ F.map e.unop.left.op =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.map e)) ≫ t₀.commaPush d' := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (F.map_comp ((commaTransform d).app σ.down.right) e.unop.left.op) m) _).symm

/-- The bar construction at `φ` is the restriction of the values at the cellular maps under it. -/
theorem map_barUnder_commaPush (φ : one n ⟶ k) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap (barUnder φ ⋙ (activeUnder _).ι)) ≫
        t₀.commaPush (op (Over.mk φ)) = t₀.cellularBar φ :=
  rfl

variable {t₀}

/-- For an algebra an inert arrow of cellular maps under `d` is sent to an equivalence. -/
theorem PreservesCocartesian.isEquivalenceEdge_commaPush
    (halg : t₀.PreservesCocartesian (MultiSimplex.inert n))
    {d : (Over k)ᵒᵖ} {x y : CostructuredArrow (cellularOver k).ι.op d} (f : x ⟶ y)
    (hf : IsInert f.left.unop.hom.left) :
    SSet.IsEquivalenceEdge_o ((nerveEdge f).map (t₀.commaPush d)) := by
  refine SSet.isEquivalenceEdge_of_edge_eq ?_ (SSet.isEquivalenceEdge_mk'_app
    (halg (ComposableArrows.mk₁ f ⋙ CostructuredArrow.proj _ _)
      (isStronglyCocartesian_ι_forget_op _ _ _) hf)
    (F.map ((commaTransform d).app y)))
  rfl

end NerveSection

/-- The bar construction at `φ` has a tensor stable colimit. -/
def NerveSection.HasStableBar {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {k : MultiSimplex n}
    (t₀ : NerveSection (nerveMap (cellularForget k)) C.diagram) (φ : one n ⟶ k) : Prop :=
  ∃ K z, SSet.ι₀ ≫ K = t₀.cellularBar φ ∧ C.IsTensorStable K z

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {k : MultiSimplex n}
  {t₀ : NerveSection (nerveMap (cellularForget k)) C.diagram}

open EnMonoidalQuasicategory in
/-- If the bar constructions at the cells of `d` have tensor stable colimits then the values at the
cellular maps under `d` have a colimit in the value at the source of `d`, tensor stable in the
cells, which all maps preserve. -/
theorem NerveSection.exists_commaCylinder (halg : t₀.PreservesCocartesian (MultiSimplex.inert n))
    {d : (Over k)ᵒᵖ}
    (h : ∀ c : Cell d.unop.left, t₀.HasStableBar (MultiSimplex.cellMap c ≫ d.unop.hom)) :
    ∃ K z, SSet.ι₀ ≫ K = t₀.commaPush d ∧ SSet.ι₁ ≫ K = SSet.const z ∧
      (∀ c : Cell d.unop.left, C.IsTensorStable
        (SSet.uliftFunctor.{u, 0}.map (nerveMap (activeUnder d).ι) ▷ Δ[1] ≫ K ≫
          C.diagram.map (MultiSimplex.cellMap c).op)
        ((C.diagram.map (MultiSimplex.cellMap c).op).app _ z)) ∧
      ∀ {m : MultiSimplex n} (g : m ⟶ d.unop.left),
        SSet.IsColimitCylinder (K ≫ C.diagram.map g.op) ((C.diagram.map g.op).app _ z) := by
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  have := C.isQuasicategory (op d.unop.left)
  choose kb zb hb₀ hb using h
  let U := SSet.uliftFunctor.{u, 0}
  let e : C.diagram.obj (op d.unop.left) ⟶ ∏ᶜ fun _ : Cell d.unop.left ↦ C.underlying :=
    Pi.lift fun c ↦ C.diagram.map (MultiSimplex.cellMap c).op
  let k' : ∀ c, U.obj (nerve (activeUnder d).FullSubcategory) ⊗ Δ[1] ⟶ C.underlying :=
    fun c ↦ U.map (nerveMap (cellProjection d c)) ▷ Δ[1] ≫ kb c
  have hk' : ∀ c, SSet.ι₁ ≫ k' c = SSet.const (zb c) := fun c ↦ by
    rw [SSet.ι₁_comp_assoc, (hb c).1.ι₁_eq_const, SSet.comp_const]
  let D := U.map (nerveMap (activeUnder d).ι) ≫ t₀.commaPush d
  let μ : ∀ c, SSet.Homotopy (D ≫ e ≫ Pi.π _ c) (SSet.ι₀ ≫ k' c) := fun c ↦
    SSet.Homotopy.ofCylinder
      (nerveCylinder _ ≫ U.map (nerveMap (Functor.uncurry.obj
        (ComposableArrows.mk₁ (cellTransformUnder d c)))) ≫ t₀.commaPush _)
      (by
        rw [reassoc_of% ι₀_nerveCylinder_mk₁ (cellTransformUnder d c)]
        show _ = D ≫ e ≫ Pi.π _ c
        rw [Pi.lift_π, Category.assoc]
        erw [t₀.commaPush_map (toCell d c)]
        rfl)
      (by
        rw [reassoc_of% ι₁_nerveCylinder_mk₁ (cellTransformUnder d c), SSet.ι₀_comp_assoc, hb₀,
          ← t₀.map_barUnder_commaPush]
        rfl)
  have hμ : ∀ c, (μ c).IsInvertible := fun c p ↦ by
    let X := (show ComposableArrows _ 0 from p.down).obj 0
    refine SSet.isEquivalenceEdge_of_edge_eq ?_
      (halg.isEquivalenceEdge_commaPush ((cellTransformUnder d c).app X) (isInert_spanIncl _))
    refine congrArg ((t₀.commaPush _).app _) (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl ?_))
    let T' := cellProjection d c ⋙ barUnder (MultiSimplex.cellMap c ≫ d.unop.hom) ⋙
      (activeUnder _).ι
    show (cellTransformUnder d c).app X = 𝟙 _ ≫
      ((cellTransformUnder d c).app X ≫ T'.map (p.down.map' 0 0)) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
      ((congrArg T'.map (CategoryTheory.Functor.map_id _ _)).trans (T'.map_id _)).symm)
  obtain ⟨K₁, z, hK₀, hK₁, hK⟩ :=
    SSet.exists_cylinder_of_pi (C.segal d.unop.left) D k' zb hk' μ hμ
  have hcell : ∀ c, C.IsTensorStable (K₁ ≫ C.diagram.map (MultiSimplex.cellMap c).op)
      ((C.diagram.map (MultiSimplex.cellMap c).op).app _ z) := fun c ↦ by
    have key : ∀ (g : C.underlying ⟶ C.underlying),
        SSet.IsColimitCylinder (kb c ≫ g) (g.app _ (zb c)) →
        SSet.IsColimitCylinder ((K₁ ≫ C.diagram.map (MultiSimplex.cellMap c).op) ≫ g)
          (g.app _ ((C.diagram.map (MultiSimplex.cellMap c).op).app _ z)) := fun g hg ↦ by
      have hp := hg.precomp (U.map (nerveMap (cellProjection d c))) fun H H' ↦
        SSet.coconeSpace_o.isColimitCocone_reindex_final _
          (isWeakEquivalence_nerve_cellProjection) H H'
      rw [← Category.assoc] at hp
      have := hK c g hp
      rwa [Pi.lift_π] at this
    refine ⟨?_, fun i x y g hg ↦ key g ((hb c).2 i x y g hg)⟩
    simpa using key (𝟙 _) (by simpa using (hb c).1)
  obtain ⟨K, hk₀, hk₁, hk⟩ := SSet.exists_cylinder_extension_final (activeUnder d).ι
    (fun l ↦ isWeakEquivalence_nerve_activeUnder l) (t₀.commaPush d) hK₀ hK₁
  refine ⟨K, z, hk₀, hk₁, fun c ↦ ?_, fun {m} g ↦ ?_⟩
  · have key : ∀ g : C.underlying ⟶ C.underlying,
        SSet.IsColimitCylinder ((K₁ ≫ C.diagram.map (MultiSimplex.cellMap c).op) ≫ g)
          (g.app _ ((C.diagram.map (MultiSimplex.cellMap c).op).app _ z)) →
        SSet.IsColimitCylinder ((U.map (nerveMap (activeUnder d).ι) ▷ Δ[1] ≫ K ≫
            C.diagram.map (MultiSimplex.cellMap c).op) ≫ g)
          (g.app _ ((C.diagram.map (MultiSimplex.cellMap c).op).app _ z)) := fun g hg ↦ by
      rw [Category.assoc] at hg
      have := (hk (C.diagram.map (MultiSimplex.cellMap c).op ≫ g) hg).precomp
        (U.map (nerveMap (activeUnder d).ι)) fun H H' ↦
        SSet.coconeSpace_o.isColimitCocone_reindex_final _
          (fun l ↦ isWeakEquivalence_nerve_activeUnder l) H H'
      rwa [Category.assoc, Category.assoc]
    refine ⟨?_, fun i x y g hg ↦ key g ((hcell c).2 i x y g hg)⟩
    simpa using key (𝟙 _) (by simpa using (hcell c).1)
  · have := C.isQuasicategory (op m)
    exact hk _ (isColimitCylinder_map_of_cells
      (isWeakEquivalence_terminalFrom_nerve_activeUnder d)
      (isWeakEquivalence_nerve_diag_activeUnder d) hK₁ hcell g)

end Canon
