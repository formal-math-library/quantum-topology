import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.MainEquivalence.Separated.FactorsOver

/-!
# Points of a zero locus over subalgebras

Let `L` be the fibre product of a section `s` of a map `f : V ⟶ X` and of a map `g : U ⟶ V`, and let
`φ : R ⟶ T` be a map of ordinary algebras.  If an edge of `V` over `φ` is determined by its image in
`X` and by its target, a point of `U` over `R` comes from `L` as soon as it does over `T`.

## Main results

* `MainEquivalence.factorsOver_of_zeroLocus`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {D : Type u} [SmallCategory D] {B : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V}
  {Θ : nerve D ⟶ B}

/-- The path of a point of a strict cone is constant. -/
theorem vertexPath_lift {T : Over B} (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g)
    (t : T.left _⦋0⦌) : (vertexPath f g ((lift a b h).left.app _ t)).edge =
      V.left.σ 0 (f.left.app _ (a.left.app _ t)) := by
  rw [vertexPath_app]
  simp only [componentEdge, homotopyEdge, (lift_projections a b h).2.2]
  exact SSet.σ_naturality_apply (a.left ≫ f.left) 0 t

/-- **Edges to a point with constant path.**  Edges to the projections `x₁`, `w₁` of such a point,
the images of which form a triangle with a path, are the projections of an edge. -/
theorem exists_edge_of_triangle {R L : D} {ρ : R ⟶ L} {z : (pathFibreProduct f g).left _⦋0⦌}
    {x x₁ : X.left _⦋0⦌} {w w₁ : U.left _⦋0⦌} (h₁ : (fst f g).left.app _ z = x₁)
    (h₂ : (snd f g).left.app _ z = w₁) (h : f.left.app _ x₁ = g.left.app _ w₁)
    (hz : (vertexPath f g z).edge = V.left.σ 0 (f.left.app _ x₁))
    {path : Edge (f.left.app _ x) (g.left.app _ w)} (ξ : Edge x x₁) (η : Edge w w₁)
    (hξ : IsOverArrow Θ X.hom ρ ξ) (hη : IsOverArrow Θ U.hom ρ η)
    (hu : IsOverComposite Θ V.hom (𝟙 R) ρ path (mapEdge g η) ((mapEdge f ξ).ofEq rfl h)) :
    ∃ (z₀ : (pathFibreProduct f g).left _⦋0⦌) (e : Edge z₀ z),
      (pathFibreProduct f g).hom.app _ z₀ = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ R) ∧
      (snd f g).left.app _ z₀ = w ∧ (snd f g).left.app _ e.edge = η.edge := by
  subst h₁ h₂
  have hξ' : IsOverArrow Θ V.hom ρ (mapEdge f ξ) :=
    (congrArg (fun q : X.left ⟶ B => q.app (op ⦋1⦌) ξ.edge) (Over.w f)).trans hξ
  obtain ⟨t, ht⟩ := hξ'.comp_id
  obtain ⟨z₀, hz₀, rfl, rfl, hp⟩ := exists_vertex_of_path hξ.src hη.src path hu.first
  obtain rfl : vertexPath f g z₀ = path := Edge.ext hp
  obtain ⟨e, -, -, he⟩ := exists_edge_of_square f g Θ ξ η hξ hη
    ⟨t.ofEq (f₁₂ := vertexPath f g z) (f₀₂ := (mapEdge f ξ).ofEq rfl h) rfl hz.symm rfl, ht⟩ hu
  exact ⟨z₀, e, hz₀, rfl, he⟩

end InfinityCat.pathFibreProduct

namespace MainEquivalence

variable {k : Type u} [CommRing k] {L W X V U : Prestack k} {R T : CommAlgCat.{u} k} {φ : R ⟶ T}

/-- Every point is isomorphic to the image of a point under an equivalence. -/
theorem exists_edge_of_isEquivalence {E : L ⟶ W} (hE : InfinityCat.IsEquivalence (Hom.points E))
    (z : DiscretePoint W.proj) : ∃ (l : L.points _⦋0⦌) (w : Edge z.pt ((Hom.points E).app _ l)),
      W.proj.app _ w.edge = (discreteEdge (𝟙 z.R)).edge := by
  have hL : leftFibrations L.proj := L.property
  have hW : leftFibrations W.proj := W.property
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hL
  have := quasicategory_of_leftFibrations hW
  obtain ⟨-, G, hGp, -, -, H, h₀, h₁, hH, -⟩ := hE.isEquivalenceOver
    (isCoCartesianFibration_of_leftFibrations hL) (isCoCartesianFibration_of_leftFibrations hW)
    (Hom.points_proj E)
  have hv : L.proj.app _ (G.app _ z.pt) = discreteVertex z.R :=
    (congrArg (fun q : W.points ⟶ animatedAlgebras k => q.app _ z.pt) hGp).trans z.over
  let v : DiscretePoint W.proj := ⟨(Hom.points E).app _ (G.app _ z.pt), z.R,
    (congrArg (fun q : L.points ⟶ animatedAlgebras k => q.app _ _) (Hom.points_proj E)).trans hv⟩
  let e : Edge v.pt z.pt := MapEdge.component H h₀ h₁ z.pt
  have he : DiscretePoint.hom e = 𝟙 z.R := DiscretePoint.hom_eq_of_edge
    ((app_component_eq hH z.pt).trans
      ((congrArg ((animatedAlgebras k).σ 0) v.over).trans (discreteEdge_id_edge _).symm))
  obtain ⟨w, hw, -⟩ := DiscretePoint.exists_factor hW e (Edge.id v.pt) (φ := 𝟙 z.R)
    (by rw [he, DiscretePoint.hom_id]; exact Category.comp_id _)
  exact ⟨_, w, hw⟩

/-- **Points of an equivalent prestack over subalgebras.** -/
theorem factorsOver_of_isEquivalence {E : L ⟶ W} (hE : InfinityCat.IsEquivalence (Hom.points E)) :
    FactorsOver φ E := by
  intro z l e he
  have hL : leftFibrations L.proj := L.property
  have hW : leftFibrations W.proj := W.property
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hL
  have := quasicategory_of_leftFibrations hW
  have hz : W.proj.app _ z = discreteVertex R := by
    rw [← e.src_eq, δ_naturality_apply, he]
    exact (discreteEdge φ).src_eq
  have hl : L.proj.app _ l = discreteVertex T := by
    refine (congrArg (fun q : L.points ⟶ animatedAlgebras k => q.app _ _)
      (Hom.points_proj E)).symm.trans ?_
    refine (congrArg (W.proj.app _) e.tgt_eq.symm).trans ?_
    rw [δ_naturality_apply, he]
    exact (discreteEdge φ).tgt_eq
  obtain ⟨l', w, hw⟩ := exists_edge_of_isEquivalence hE ⟨z, R, hz⟩
  have hl' : W.proj.app _ ((Hom.points E).app _ l') = discreteVertex R := by
    rw [← w.tgt_eq, δ_naturality_apply, hw]
    exact (discreteEdge (𝟙 R)).tgt_eq
  let A : DiscretePoint W.proj := ⟨z, R, hz⟩
  let B : DiscretePoint W.proj := ⟨(Hom.points E).app _ l', R, hl'⟩
  let C : DiscretePoint W.proj := DiscretePoint.map ⟨l, T, hl⟩ (Hom.points E) (Hom.points_proj E)
  obtain ⟨v₀, hv₀, t⟩ := DiscretePoint.exists_factor hW (x := A) (y := B) (z := C) w e (φ := φ) (by
    rw [DiscretePoint.hom_eq_of_edge (x := A) (y := B) hw,
      DiscretePoint.hom_eq_of_edge (x := A) (y := C) he]
    exact Category.id_comp φ)
  obtain ⟨v₁, hv₁⟩ :=
    exists_homMk_map_eq_of_isFullyFaithful hE.isFullyFaithful_mapSpace.toQuasicategory v₀
  have hB : L.proj.app _ l' = discreteVertex R :=
    (congrArg (fun q : L.points ⟶ animatedAlgebras k => q.app _ _) (Hom.points_proj E)).symm.trans
      hl'
  let B₀ : DiscretePoint L.proj := ⟨l', R, hB⟩
  let C₀ : DiscretePoint L.proj := ⟨l, T, hl⟩
  obtain ⟨v, hv, hv'⟩ := DiscretePoint.exists_edge_over_homMk hL (x := B₀) (y := C₀) v₁
  have h₁ : DiscretePoint.hom (x := B₀) (y := C₀) v₁ = φ :=
    ((DiscretePoint.hom_map (x := B₀) (y := C₀) v₁ (Hom.points E) (Hom.points_proj E)).symm.trans
      (DiscretePoint.hom_eq_of_homMk_eq hv₁)).trans
        (DiscretePoint.hom_eq_of_edge (x := B) (y := C) hv₀)
  refine ⟨l', w, v, hw, hv.trans (congrArg (fun χ => (discreteEdge χ).edge) h₁), ?_⟩
  refine (TwoCells.nonempty_compStruct_iff _ _ _).2 (Eq.trans ?_
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 t))
  refine congrArg (_ ≫ ·) (Eq.trans ?_ hv₁)
  exact congrArg (Truncated.mapHomotopyCategory ((truncation 2).map (Hom.points E))).map hv'

/-- **Points of a zero locus over subalgebras.** -/
theorem factorsOver_of_zeroLocus {s : X ⟶ V} {f : V ⟶ X} {g : U ⟶ V} {a : L ⟶ X} {r : L ⟶ U}
    (hs : s ≫ f = 𝟙 X) (h : a.hom ≫ s.hom = r.hom ≫ g.hom)
    (hE : InfinityCat.IsEquivalence (pathFibreProduct.lift a.hom r.hom h).left)
    (hf : ∀ {v v' b : V.points _⦋0⦌} (c : Edge v b) (c' : Edge v' b),
      V.proj.app _ c.edge = (discreteEdge φ).edge → V.proj.app _ c'.edge = (discreteEdge φ).edge →
        (Hom.points f).app _ c.edge = (Hom.points f).app _ c'.edge →
          ∃ t : V.points _⦋2⦌, V.points.δ 0 t = c'.edge ∧ V.points.δ 1 t = c.edge ∧
            V.proj.app _ t = discreteTriangle (𝟙 R) φ) :
    FactorsOver φ r := by
  intro y l u hu
  have hL : leftFibrations L.proj := L.property
  have hU : leftFibrations U.proj := U.property
  have hV : leftFibrations V.proj := V.property
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hL
  have := quasicategory_of_leftFibrations hU
  have := quasicategory_of_leftFibrations hV
  -- the image of the edge in `X`, and the two edges of `V` over it
  have e₁ : ∀ {n : ℕ} (v : X.points _⦋n⦌), (Hom.points f).app _ ((Hom.points s).app _ v) = v :=
    fun v => congrArg (fun q : X ⟶ X => (Hom.points q).app _ v) hs
  have e₂ : ∀ {n : ℕ} (v : L.points _⦋n⦌), (Hom.points s).app _ ((Hom.points a).app _ v) =
      (Hom.points g).app _ ((Hom.points r).app _ v) :=
    fun v => congrArg (fun q : L.obj ⟶ V.obj => q.left.app _ v) h
  let ξ : Edge ((Hom.points (g ≫ f)).app _ y) ((Hom.points a).app _ l) :=
    (u.map (Hom.points (g ≫ f))).ofEq rfl
      ((congrArg ((Hom.points f).app _) (e₂ l).symm).trans (e₁ _))
  have pr : ∀ {A B : Prestack k} (q : A ⟶ B) {n : ℕ} (v : A.points _⦋n⦌),
      B.proj.app _ ((Hom.points q).app _ v) = A.proj.app _ v := fun q _ v =>
    congrArg (fun q : _ ⟶ animatedAlgebras k => q.app _ v) (Hom.points_proj q)
  obtain ⟨t, ht₀, ht₁, ht⟩ := hf ((ξ.map (Hom.points s)).ofEq rfl (e₂ l)) (u.map (Hom.points g))
    ((pr s _).trans ((pr (g ≫ f) _).trans hu)) ((pr g _).trans hu) (e₁ _)
  -- the third side is a path, so the two points over `R` form a point of the fibre product
  let path : Edge ((Hom.points s).app _ ((Hom.points (g ≫ f)).app _ y))
      ((Hom.points g).app _ y) := Edge.mk (V.points.δ 2 t)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).trans
      ((congrArg (V.points.δ 1) ht₁).trans (Edge.src_eq _)))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).trans
      ((congrArg (V.points.δ 1) ht₀).trans (Edge.src_eq _)))
  obtain ⟨q₁, q₂, -⟩ := pathFibreProduct.lift_projections a.hom r.hom h
  obtain ⟨z₀, e, hz₀, hz, he⟩ := pathFibreProduct.exists_edge_of_triangle (f := s.hom) (g := g.hom)
    (Θ := liftedAlgebras k) (ρ := ULiftHom.up.{u, u + 1, u + 1}.map φ) (path := path)
    (congrArg (fun q : L.points ⟶ X.points => q.app _ l) q₁)
    (congrArg (fun q : L.points ⟶ U.points => q.app _ l) q₂) (e₂ l)
    (pathFibreProduct.vertexPath_lift a.hom r.hom h l) ξ u
    (((pr (g ≫ f) _).trans hu).trans (liftedAlgebras_mk₁ φ).symm)
    (hu.trans (liftedAlgebras_mk₁ φ).symm)
    ⟨Edge.CompStruct.mk t rfl ht₀ ht₁, ht.trans (liftedAlgebras_mk₂ (𝟙 R) φ).symm⟩
  subst hz
  let E : L ⟶ fibreProduct s g := ObjectProperty.homMk (pathFibreProduct.lift a.hom r.hom h)
  obtain ⟨l', w, v, hw, hv, ⟨t'⟩⟩ := factorsOver_of_isEquivalence (φ := φ) (E := E) hE e
    (((pr (fibreProduct.snd s g) _).symm.trans (congrArg (U.proj.app _) he)).trans hu)
  refine ⟨l', (w.map (Hom.points (fibreProduct.snd s g))).ofEq rfl
    (congrArg (fun q : L.points ⟶ U.points => q.app _ l') q₂), v,
    (pr (fibreProduct.snd s g) _).trans hw, hv,
    ⟨(t'.map (Hom.points (fibreProduct.snd s g))).ofEq rfl
      (congrArg (fun q : L.points ⟶ U.points => q.app _ v.edge) q₂) he⟩⟩

end MainEquivalence
