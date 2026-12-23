import Canon.Lemmas.InfinityCat.Operators.ProjectionTransformation

/-!
# The projection transformation of two families

For a symmetric monoidal functor from `C` to `D` with right adjoint `G` on underlying
infinity-categories, a map `m` from `K` to `D` and a map `i` from `K` to `C`, the projection maps
`G m ⊗ i ⟶ G (m ⊗ F i)` form a natural transformation: it is the adjunct of a morphism of the
monoidal homotopy category of functors out of `K`.  If the projection formula holds it is a natural
equivalence.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `SatakeTheory.areNaturallyEquivalent_lift_push_tensor`: the projection formula, natural in both
  variables.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Functor.LaxMonoidal Functor.OplaxMonoidal InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory

namespace SatakeTheory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {hf : IsSymmetricMonoidalFunctor C D f} {G : underlyingQCat D ⟶ underlyingQCat C}
  {adj : InfinityCat.Adjunction (underlyingFunctor hf) G}

/-- The value at a vertex of the map `F (G m) ⟶ m` of diagrams given by the counit is the
counit. -/
theorem exists_eval_counit_family {K : SSet.{u}} (m : K ⟶ (underlying D.proj : SSet.{u}))
    (z : K _⦋0⦌)
    (hε₀ : ι₀ ≫ (m ▷ Δ[1]) ≫ adj.counit = (m ≫ G.hom) ≫ (underlyingFunctor hf).hom)
    (hε₁ : ι₁ ≫ (m ▷ Δ[1]) ≫ adj.counit = m) :
    ∃ (hX : (colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
        (isOperatorCategory_homotopyIndex C) (pointwiseEval C K z)).obj
          (diagramColour (m ≫ G.hom)) = colourAt C (G.hom.app _ (m.app _ z)))
      (hY : (colourFunctor (isOperatorCategory_homotopyIndex (pointwise D K))
        (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z)).obj
          (diagramColour m) = colourAt D (m.app _ z)),
      (evalPostIso hf K z).hom.app (diagramColour (m ≫ G.hom)) ≫
        (colourFunctor (isOperatorCategory_homotopyIndex (pointwise D K))
          (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z)).map
            (eqToHom (colour_post hf _) ≫ diagramHom _ hε₀ hε₁) =
      eqToHom (congrArg (colourFunctor (isOperatorCategory_homotopyIndex C)
        (isOperatorCategory_homotopyIndex D) (ofSymMon hf)).obj hX) ≫
          colourCounit hf adj (m.app _ z) ≫ eqToHom hY.symm := by
  obtain ⟨h, h', e⟩ := evalPostIso_comp_map hf hε₀ hε₁ z
  refine ⟨colour_eval _ z, colour_eval _ z, e.trans ?_⟩
  have hcl : Truncated.HomotopyCategory.homMk (MapEdge.component _ hε₀ hε₁ z).toTruncated =
      Truncated.HomotopyCategory.homMk (TwoCells.componentEdge (f := G ≫ underlyingFunctor hf)
        (g := 𝟙 _) adj.counit adj.ι₀_counit adj.ι₁_counit (m.app _ z)).toTruncated :=
    congrArg (fun d => Truncated.HomotopyCategory.homMk d)
      (Truncated.Edge.ext (HoCat.component_whiskerRight adj.counit m z))
  rw [hcl]
  rfl

/-- **The projection formula is natural in both variables**: a right adjoint carries the tensor
products of a family with the images of another one to tensor products. -/
theorem areNaturallyEquivalent_lift_push_tensor (h : SatisfiesProjectionFormula hf adj)
    {K : SSet.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    {T' : (underlying D.proj : SSet.{u}) ⊗ (underlying D.proj : SSet.{u}) ⟶
      (underlying D.proj : SSet.{u})} (hT' : D.IsTensorProduct T')
    (m : K ⟶ (underlying D.proj : SSet.{u})) (i : K ⟶ (underlying C.proj : SSet.{u})) :
    AreNaturallyEquivalent (lift (m ≫ G.hom) i ≫ T)
      (lift m (i ≫ (underlyingFunctor hf).hom) ≫ T' ≫ G.hom) := by
  let F := (underlyingFunctor hf).hom
  let p : K ⟶ (underlying C.proj : SSet.{u}) := lift (m ≫ G.hom) i ≫ T
  let q : K ⟶ (underlying D.proj : SSet.{u}) := lift m (i ≫ F) ≫ T'
  let hE := isOperatorCategory_homotopyIndex (pointwise C K)
  let hE' := isOperatorCategory_homotopyIndex (pointwise D K)
  let Φ' := colourFunctor hE hE' (pointwisePost hf K)
  let rC : Colours hE := diagramColour (m ≫ G.hom)
  let bC : Colours hE := diagramColour i
  let mD : Colours hE' := diagramColour m
  obtain ⟨j⟩ := nonempty_diagramColour_tensor_iso hT (m ≫ G.hom) i
  obtain ⟨j'⟩ := nonempty_diagramColour_tensor_iso hT' m (i ≫ F)
  have hε₀ : ι₀ ≫ (m ▷ Δ[1]) ≫ adj.counit = (m ≫ G.hom) ≫ F := by
    rw [ι₀_comp_assoc, adj.ι₀_counit]
    exact (Category.assoc _ _ _).symm
  have hε₁ : ι₁ ≫ (m ▷ Δ[1]) ≫ adj.counit = m := by
    rw [ι₁_comp_assoc, adj.ι₁_counit]
    exact Category.comp_id m
  let e : Φ'.obj rC ⟶ mD := eqToHom (colour_post hf _) ≫ diagramHom _ hε₀ hε₁
  let l : diagramColour q ≅ mD ⊗ Φ'.obj bC :=
    j'.symm ≪≫ whiskerLeftIso mD (eqToIso (colour_post hf i).symm)
  let c : diagramColour (p ≫ F) ⟶ diagramColour q :=
    eqToHom (colour_post hf p).symm ≫ Φ'.map j.inv ≫ (δ Φ' rC bC ≫ e ▷ Φ'.obj bC) ≫ l.inv
  obtain ⟨hc, hc₀, hc₁, hhc⟩ := exists_diagramHom c
  have hη₀ : ι₀ ≫ (p ▷ Δ[1]) ≫ adj.unit = p := by
    rw [ι₀_comp_assoc, adj.ι₀_unit]
    exact Category.comp_id p
  have hη₁ : ι₁ ≫ (p ▷ Δ[1]) ≫ adj.unit = p ≫ F ≫ G.hom := by
    rw [ι₁_comp_assoc, adj.ι₁_unit]
  have hg₀ : ι₀ ≫ hc ≫ G.hom = p ≫ F ≫ G.hom := by
    rw [← Category.assoc, hc₀, Category.assoc]
  have hg₁ : ι₁ ≫ hc ≫ G.hom = q ≫ G.hom := by rw [← Category.assoc, hc₁]
  obtain ⟨τ, h₀, h₁, hτ⟩ :=
    exists_diagramHom (diagramHom _ hη₀ hη₁ ≫ diagramHom (hc ≫ G.hom) hg₀ hg₁)
  refine ⟨τ, h₀, h₁.trans (Category.assoc _ _ _), fun z => ?_⟩
  suffices IsInvertibleEdge (MapEdge.component τ h₀ h₁ z) from
    isInvertibleEdge_of_edge_eq (f := MapEdge.component τ h₀ h₁ z) (f' := Edge.mk' _) rfl this
  rw [isInvertibleEdge_iff_isIso_class (MapEdge.component τ h₀ h₁ z),
    homMk_component_adjunct hf adj hc₀ hc₁ rfl hη₀ hη₁ hg₀ hg₁ h₀ h₁ hτ z]
  obtain ⟨⟨P, Q, d, hd⟩, hinv⟩ := h (m.app _ z) (i.app _ z)
  obtain ⟨x, c', hc', hx, hiff⟩ := exists_projection_of_isProjectionMap hf adj hd
  let hP := isOperatorCategory_homotopyIndex C
  let S := colourFunctor hE hP (pointwiseEval C K z)
  let S' := colourFunctor hE' (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z)
  let Φ := colourFunctor hP (isOperatorCategory_homotopyIndex D) (ofSymMon hf)
  let iq : colourAt D (q.app _ z) ≅ S'.obj (mD ⊗ Φ'.obj bC) :=
    eqToIso (colour_eval q z).symm ≪≫ S'.mapIso l
  let v : S.obj (diagramColour p) ⟶ colourAt C (G.hom.app _ (q.app _ z)) :=
    eqToHom (colour_eval p z) ≫ (underlyingToColours C).map
      (adjunctOf hf adj (MapEdge.component hc hc₀ hc₁ z))
  have hT : ∀ V, Function.Bijective fun y : V ⟶ colourAt C (G.hom.app _ (q.app _ z)) =>
      Φ.map y ≫ colourCounit hf adj (q.app _ z) ≫ iq.hom := fun V => by
    suffices h : (fun y : V ⟶ colourAt C (G.hom.app _ (q.app _ z)) =>
        Φ.map y ≫ colourCounit hf adj (q.app _ z) ≫ iq.hom) =
        ⇑iq.homToEquiv ∘ fun y => Φ.map y ≫ colourCounit hf adj (q.app _ z) from
      h ▸ iq.homToEquiv.bijective.comp (bijective_colourCounit hf adj (q.app _ z) V)
    exact funext fun y => (Category.assoc _ _ _).symm
  obtain ⟨d₁, c₁, hc₁', hd₁, hiff₁⟩ := exists_projection_of_square (evalPostIso hf K z) (M := mD)
    (R := rC) (B := bC) e (colourCounit hf adj (q.app _ z) ≫ iq.hom) hT (S.map j.hom ≫ v)
    (map_eq_of_square (evalPostIso hf K z) j.hom (map_adjunctOf_eval hf adj hc₀ hc₁ z)
      (by
        rw [hhc]
        simp only [c, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        refine (congrArg (Φ'.map j.hom ≫ ·) (eqToHom_trans_assoc _ _ _)).trans ?_
        refine (congrArg (Φ'.map j.hom ≫ ·) (Category.id_comp _)).trans ?_
        exact (Φ'.map_comp_assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          ((congrArg Φ'.map j.hom_inv_id).trans (Φ'.map_id _))).trans (Category.id_comp _))))
  obtain ⟨hX, hY, hcε⟩ := exists_eval_counit_family m z hε₀ hε₁
  obtain ⟨x₁, c₂, hc₂', hx₁, hiff₂⟩ := exists_projection_of_eqToHom hX (colour_eval i z) hY hcε
    hc₁' hd₁
  have : IsIso (S.map j.hom) := (S.mapIso j).isIso_hom
  have hv : IsIso v := (isIso_comp_left_iff (S.map j.hom) v).1 (hiff₁.1 (hiff₂.1
    ((isIso_iff_of_universal c' c₂ hc' hc₂' x x₁ (hx.trans hx₁.symm)).1
      (hiff.2 (hinv P Q d hd)))))
  exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (underlyingToColours C)
    ((isIso_comp_left_iff _ _).1 hv) _

end SatakeTheory
