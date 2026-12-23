import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.Homotopies

/-!
# Direct images of functions are a functor on families of points

A family of points of a prestack `V`, given by a functor from a category, has the affine prestacks
over `V` of its members.  The direct images of their functions form a functor to the sheaves on `V`.

## Main results

* `SatakeTheory.MainEquivalence.exists_sliceMap`: an edge of points gives a map of slices.
* `SatakeTheory.MainEquivalence.exists_imageFunctor`: the functor.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [CommRing k] {V : Prestack k} {v v' v'' : V.points _⦋0⦌}

/-- **An edge of points gives a map of slices.** -/
theorem exists_sliceMap (γ : Edge v v') :
    ∃ h : pointSlice V v' ⟶ pointSlice V v, h ≫ pointSlice.toBase V v = pointSlice.toBase V v' ∧
      (Hom.points h).app _ (pointSlice.identityPoint V v') = altSlice.edgeVertex v γ := by
  have := pointSlice.quasicategory_base V
  obtain ⟨h, hh, hx⟩ := (pointSlice.leftFibrations_points V v).exists_map_of_isStronglyInitial
    (Hom.points (pointSlice.toBase V v')) (HomInitial.isStronglyInitial_identity v')
    (altSlice.edgeVertex v γ)
    ((SSet.yonedaEquiv_const v').trans (pointSlice.toBase_identityPoint V v').symm)
  refine ⟨ObjectProperty.homMk (Over.homMk h ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext hh), hx⟩
  change h ≫ Hom.points (pointSlice.toBase V v) ≫ V.proj = _
  rw [← Category.assoc, hh]
  rfl

/-- A map of slices lies over an edge of points if the image of the universal point is joined with
the universal point by an edge over it. -/
def LiesOverEdge (h : pointSlice V v' ⟶ pointSlice V v) (γ : V.points _⦋1⦌) : Prop :=
  ∃ η : Edge (pointSlice.identityPoint V v)
      ((Hom.points h).app _ (pointSlice.identityPoint V v')),
    (Hom.points (pointSlice.toBase V v)).app _ η.edge = γ

/-- The map of an edge lies over it. -/
theorem liesOverEdge_of_app_eq {h : pointSlice V v' ⟶ pointSlice V v} (γ : Edge v v')
    (hh : (Hom.points h).app _ (pointSlice.identityPoint V v') = altSlice.edgeVertex v γ) :
    LiesOverEdge h γ.edge := by
  obtain ⟨η, hη⟩ := altSlice.exists_edge_identity γ
  exact ⟨η.ofEq rfl hh.symm, hη⟩

/-- The identity lies over the identity. -/
theorem liesOverEdge_id : LiesOverEdge (𝟙 (pointSlice V v)) (V.points.σ 0 v) :=
  ⟨Edge.id _, (σ_naturality_apply _ 0 _).trans (congrArg _ (pointSlice.toBase_identityPoint V v))⟩

/-- Composites lie over composites. -/
theorem LiesOverEdge.comp {h : pointSlice V v' ⟶ pointSlice V v}
    {h' : pointSlice V v'' ⟶ pointSlice V v'}
    (w : h ≫ pointSlice.toBase V v = pointSlice.toBase V v') {γ : Edge v v'} {γ' : Edge v' v''}
    {γ'' : Edge v v''} (hh : LiesOverEdge h γ.edge)
    (hh' : LiesOverEdge h' γ'.edge) (t : Edge.CompStruct γ γ' γ'') :
    LiesOverEdge (h' ≫ h) γ''.edge := by
  have := (pointSlice.leftFibrations_points V v).innerFibration
  obtain ⟨η, hη⟩ := hh
  obtain ⟨η', hη'⟩ := hh'
  obtain ⟨τ, h₂, h₀, hτ⟩ := exists_triangle_over (Hom.points (pointSlice.toBase V v)) η.edge
    (η'.map (Hom.points h)).edge (η.tgt_eq.trans (η'.map (Hom.points h)).src_eq.symm) t.simplex
    (t.d₂.trans hη.symm) (t.d₀.trans (hη'.symm.trans
      (congrArg (fun f => (Hom.points f).app _ η'.edge) w).symm))
  refine ⟨Edge.mk ((pointSlice V v).points.δ 1 τ) ?_ ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ).symm.trans
      ((congrArg ((pointSlice V v).points.δ 1) h₂).trans η.src_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).trans
      ((congrArg ((pointSlice V v).points.δ 0) h₀).trans (η'.map (Hom.points h)).tgt_eq)
  · exact (δ_naturality_apply _ 1 τ).trans ((congrArg (V.points.δ 1) hτ).trans t.d₁)

end

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {V : Prestack k}

/-- Maps of slices over one edge of points give one map of direct images. -/
theorem directImageMap_eq_of_liesOverEdge {v v' : V.points _⦋0⦌}
    {G : ColoursQCoh hm (pointSlice V v) ⥤ ColoursQCoh hm V}
    (adj : pullbackColourMap hm (pointSlice.toBase V v) ⊣ G)
    {G' : ColoursQCoh hm (pointSlice V v') ⥤ ColoursQCoh hm V}
    (adj' : pullbackColourMap hm (pointSlice.toBase V v') ⊣ G')
    {h h' : pointSlice V v' ⟶ pointSlice V v} (w : h ≫ pointSlice.toBase V v = _)
    (w' : h' ≫ pointSlice.toBase V v = _) {γ : V.points _⦋1⦌} (hh : LiesOverEdge h γ)
    (hh' : LiesOverEdge h' γ) : directImageMap adj adj' h w = directImageMap adj adj' h' w' := by
  have := pointSlice.quasicategory_base V
  have hπ := pointSlice.leftFibrations_points V v
  obtain ⟨η, hη⟩ := hh
  obtain ⟨η', hη'⟩ := hh'
  obtain ⟨τ, h₂, h₁, hτ⟩ := hπ.exists_triangle η.edge η'.edge (V.points.σ 1 γ)
    (η.src_eq.trans η'.src_eq.symm) ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) γ).trans hη.symm)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) γ).trans hη'.symm)
  refine directImageMap_eq_of_edge hπ adj adj' h h' w w'
    (HomInitial.isStronglyInitial_identity v') (Edge.mk ((pointSlice V v).points.δ 0 τ) ?_ ?_) ?_
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg ((pointSlice V v).points.δ 0) h₂).trans η.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg ((pointSlice V v).points.δ 0) h₁).trans η'.tgt_eq)
  · refine (δ_naturality_apply _ 0 τ).trans ((congrArg (V.points.δ 0) hτ).trans ?_)
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl γ).trans
      (congrArg (V.points.σ 0) ?_)
    rw [← hη]
    refine (δ_naturality_apply _ 0 _).symm.trans ((congrArg _ η.tgt_eq).trans ?_)
    exact congrArg (fun f => (Hom.points f).app _ (pointSlice.identityPoint V v')) w

variable {C : Type (u + 1)} [Category.{u} C] (g : nerve C ⟶ V.points)

/-- The point of an object. -/
abbrev pointOf (A : C) : V.points _⦋0⦌ := g.app _ (nerveEquiv.symm A)

variable {G : ∀ A : C, ColoursQCoh hm (pointSlice V (pointOf g A)) ⥤ ColoursQCoh hm V}
  (adj : ∀ A, pullbackColourMap hm (pointSlice.toBase V (pointOf g A)) ⊣ G A)

/-- **The direct images of functions are a functor.** -/
theorem exists_imageFunctor : ∃ (D : C ⥤ ColoursQCoh hm V) (i : ∀ A, D.obj A ≅ (G A).obj (𝟙_ _)),
    ∀ {A A' : C} (m : A ⟶ A') (h : pointSlice V (pointOf g A') ⟶ pointSlice V (pointOf g A))
      (w : h ≫ pointSlice.toBase V _ = pointSlice.toBase V _),
      (Hom.points h).app _ (pointSlice.identityPoint V _) =
          altSlice.edgeVertex _ ((nerve.edgeMk m).map g) →
        D.map m ≫ (i A').hom = (i A).hom ≫ directImageMap (adj A) (adj A') h w := by
  choose s hs hi using fun {A A' : C} (m : A ⟶ A') => exists_sliceMap ((nerve.edgeMk m).map g)
  have hl {A A' : C} (m : A ⟶ A') := liesOverEdge_of_app_eq _ (hi m)
  refine ⟨{ obj A := (G A).obj (𝟙_ _)
            map m := directImageMap (adj _) (adj _) (s m) (hs m)
            map_id A := ?_
            map_comp {A B C} m n := ?_ }, fun A => Iso.refl _, fun {A A'} m h w hh => ?_⟩
  · refine (directImageMap_eq_of_liesOverEdge (adj A) (adj A) (hs (𝟙 A)) (Category.id_comp _)
      (hl (𝟙 A)) ?_).trans (directImageMap_id (adj A))
    have e : ((nerve.edgeMk (𝟙 A)).map g).edge = V.points.σ 0 (pointOf g A) :=
      (congrArg (fun e => (Edge.map e g).edge) (nerve.edgeMk_id A)).trans
        (σ_naturality_apply g 0 _)
    exact e ▸ liesOverEdge_id
  · have w : (s n ≫ s m) ≫ pointSlice.toBase V _ = pointSlice.toBase V _ := by
      rw [Category.assoc, hs, hs]
    exact (directImageMap_eq_of_liesOverEdge (adj A) (adj C) (hs (m ≫ n)) w (hl (m ≫ n))
      ((hl m).comp (hs m) (hl n)
        (((nerve.nonempty_compStruct_iff m n (m ≫ n)).2 rfl).some.map g))).trans
          (directImageMap_comp (adj A) (adj B) (adj C) (s m) (hs m) (s n) (hs n) w)
  · exact (Category.comp_id _).trans ((directImageMap_eq_of_liesOverEdge (adj A) (adj A') (hs m) w
      (hl m) (liesOverEdge_of_app_eq _ hh)).trans (Category.id_comp _).symm)

end SatakeTheory.MainEquivalence

end
