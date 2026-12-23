import Canon.Lemmas.MainEquivalence.Separated.FactorsOver
import Canon.Lemmas.MainEquivalence.Slice.SliceCoproduct

/-!
# Classes of edges between points over discrete algebras

In a left fibration over animated algebras a class of edges between points over discrete algebras is
determined by its map of algebras and its composite with an edge from another point.  In a product
of prestacks it is a pair of classes with one map of algebras.

## Main results

* `MainEquivalence.homotopyHom_eq_of_comp_eq`
* `MainEquivalence.homotopyHom_eq_of_prod`, `MainEquivalence.exists_edge_prod`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k]

/-- Maps preserve composites of classes. -/
theorem homotopyHom_map_comp {P Q : SSet.{u}} (F : P ⟶ Q) {x y z : P _⦋0⦌} {a : Edge x y}
    {b : Edge y z} {c : Edge x z} (h : homotopyHom a ≫ homotopyHom b = homotopyHom c) :
    homotopyHom (a.map F) ≫ homotopyHom (b.map F) = homotopyHom (c.map F) := by
  let G := Truncated.mapHomotopyCategory ((truncation 2).map F)
  exact (G.map_comp (homotopyHom a) (homotopyHom b)).symm.trans (congrArg G.map h)

/-- **Classes of edges with one map of algebras and one composite with an edge** are equal. -/
theorem homotopyHom_eq_of_comp_eq {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}
    (hp : leftFibrations p) {x y z : DiscretePoint p} {a : Edge x.pt y.pt} {b b' : Edge y.pt z.pt}
    (h : DiscretePoint.hom b = DiscretePoint.hom b')
    (hab : homotopyHom a ≫ homotopyHom b = homotopyHom a ≫ homotopyHom b') :
    homotopyHom b = homotopyHom b' := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨a₁, ha, ea⟩ := DiscretePoint.exists_edge_over_homMk hp a
  obtain ⟨b₁, hb, eb⟩ := DiscretePoint.exists_edge_over_homMk hp b
  obtain ⟨b₂, hb', eb'⟩ := DiscretePoint.exists_edge_over_homMk hp b'
  obtain ⟨c, hc, ec⟩ := exists_comp_over hp a b
  obtain ⟨s, s₂, s₀, s₁, hs⟩ := exists_triangle_over_discrete hp ha hb hc
    ((congrArg₂ (· ≫ ·) ea eb).trans ec)
  rw [← h] at hb'
  obtain ⟨t, t₂, t₀, t₁, ht⟩ := exists_triangle_over_discrete hp ha hb' hc
    ((congrArg₂ (· ≫ ·) ea eb').trans (hab.symm.trans ec))
  let α := ULiftHom.up.{u, u + 1, u + 1}.map (DiscretePoint.hom a)
  let β := ULiftHom.up.{u, u + 1, u + 1}.map (DiscretePoint.hom b)
  have T₃ : IsOverComposite (liftedAlgebras k) p α β a₁ b₁ c :=
    ⟨Edge.CompStruct.mk s s₂ s₀ s₁, hs.trans (liftedAlgebras_mk₂ _ _).symm⟩
  have T₂ : IsOverComposite (liftedAlgebras k) p α β a₁ b₂ c :=
    ⟨Edge.CompStruct.mk t t₂ t₀ t₁, ht.trans (liftedAlgebras_mk₂ _ _).symm⟩
  have T₁ : IsOverComposite (liftedAlgebras k) p (α ≫ β) (𝟙 _) c (Edge.id _) c :=
    IsOverArrow.comp_id T₃.long
  obtain ⟨T, -⟩ := leftFibrations.overComposite_face₀ hp (Category.comp_id β) rfl T₃ T₂ T₁
  exact eb.symm.trans ((homotopyHom_eq_of_compStruct T).trans eb')

/-- The constant edge lies over the edge of the identity. -/
theorem id_edge_over {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k} (x : DiscretePoint p) :
    p.app _ (Edge.id x.pt).edge = (discreteEdge (𝟙 x.R)).edge := by
  rw [discreteEdge_id_edge, Edge.id_edge, σ_naturality_apply, x.over]

variable {S Y : Prestack k} {x y : DiscretePoint (Prestack.prod S Y).proj}

/-- A point of a product over an ordinary algebra, in the first factor. -/
abbrev prodFst (x : DiscretePoint (Prestack.prod S Y).proj) : DiscretePoint S.proj :=
  x.map (Hom.points (prod.fst S Y)) (Hom.points_proj _)

/-- A point of a product over an ordinary algebra, in the second factor. -/
abbrev prodSnd (x : DiscretePoint (Prestack.prod S Y).proj) : DiscretePoint Y.proj :=
  x.map (Hom.points (prod.snd S Y)) (Hom.points_proj _)

/-- **A class of edges of a product is determined by its components.** -/
theorem homotopyHom_eq_of_prod {e e' : Edge x.pt y.pt}
    (h₁ : homotopyHom (e.map (Hom.points (prod.fst S Y))) =
      homotopyHom (e'.map (Hom.points (prod.fst S Y))))
    (h₂ : homotopyHom (e.map (Hom.points (prod.snd S Y))) =
      homotopyHom (e'.map (Hom.points (prod.snd S Y)))) : homotopyHom e = homotopyHom e' := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations S.property
  have := quasicategory_of_leftFibrations Y.property
  have hV : leftFibrations (Prestack.prod S Y).proj := (Prestack.prod S Y).property
  have := quasicategory_of_leftFibrations hV
  -- maps over animated algebras keep classes
  have hm {W : Prestack k} [Quasicategory W.points] (f : Prestack.prod S Y ⟶ W)
      {a a' : Edge x.pt y.pt} (h : homotopyHom a = homotopyHom a') :
      homotopyHom (a.map (Hom.points f)) = homotopyHom (a'.map (Hom.points f)) :=
    congrArg (Truncated.mapHomotopyCategory ((truncation 2).map (Hom.points f))).map h
  have he : DiscretePoint.hom e = DiscretePoint.hom e' := by
    rw [← DiscretePoint.hom_map e _ (Hom.points_proj (prod.fst S Y)),
      ← DiscretePoint.hom_map e' _ (Hom.points_proj (prod.fst S Y))]
    exact DiscretePoint.hom_eq_of_homMk_eq h₁
  obtain ⟨e₁, h₁', c₁⟩ := DiscretePoint.exists_edge_over_homMk hV e
  obtain ⟨e₂, h₂', c₂⟩ := DiscretePoint.exists_edge_over_homMk hV e'
  rw [← he] at h₂'
  have key {W : Prestack k} [Quasicategory W.points] (f : Prestack.prod S Y ⟶ W)
      (h : homotopyHom (e.map (Hom.points f)) = homotopyHom (e'.map (Hom.points f))) :
      ∃ s : W.points _⦋2⦌, W.points.δ 2 s = (e₁.map (Hom.points f)).edge ∧
        W.points.δ 0 s = (Edge.id ((Hom.points f).app _ y.pt)).edge ∧
        W.points.δ 1 s = (e₂.map (Hom.points f)).edge ∧
        W.proj.app _ s = discreteTriangle (DiscretePoint.hom e) (𝟙 y.R) := by
    have hf : ∀ {n : ℕ} (a : (Prestack.prod S Y).points _⦋n⦌),
        W.proj.app _ ((Hom.points f).app _ a) = (Prestack.prod S Y).proj.app _ a := fun a =>
      congrArg (fun m : (Prestack.prod S Y).points ⟶ animatedAlgebras k => m.app _ a)
        (Hom.points_proj f)
    refine exists_triangle_over_discrete W.property ((hf _).trans h₁')
      (id_edge_over (y.map (Hom.points f) (Hom.points_proj f))) ?_ ?_
    · rw [Category.comp_id]
      exact (hf _).trans h₂'
    · exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
        ((Category.comp_id _).trans ((hm f c₁).trans (h.trans (hm f c₂).symm)))
  obtain ⟨s, s₂, s₀, s₁, hs⟩ := key (prod.fst S Y) h₁
  obtain ⟨t, t₂, t₀, t₁, ht⟩ := key (prod.snd S Y) h₂
  let T : (Prestack.prod S Y).points _⦋2⦌ := pullbackSimplex s t (hs.trans ht.symm)
  have hT₁ : (Hom.points (prod.fst S Y)).app _ T = s := fst_pullbackSimplex _ _ _
  have hT₂ : (Hom.points (prod.snd S Y)).app _ T = t := snd_pullbackSimplex _ _ _
  have face (i : Fin 3) (a : (Prestack.prod S Y).points _⦋1⦌)
      (h₁ : S.points.δ i s = (Hom.points (prod.fst S Y)).app _ a)
      (h₂ : Y.points.δ i t = (Hom.points (prod.snd S Y)).app _ a) :
      (Prestack.prod S Y).points.δ i T = a :=
    pullbackSimplex_ext ((δ_naturality_apply (Hom.points (prod.fst S Y)) i T).trans
      ((congrArg _ hT₁).trans h₁)) ((δ_naturality_apply (Hom.points (prod.snd S Y)) i T).trans
        ((congrArg _ hT₂).trans h₂))
  exact c₁.symm.trans ((homotopyHom_eq_of_compStruct (Edge.CompStruct.mk T (face 2 _ s₂ t₂)
    (face 0 _ (s₀.trans (σ_naturality_apply _ 0 _).symm) (t₀.trans (σ_naturality_apply _ 0 _).symm))
    (face 1 _ s₁ t₁))).trans c₂)

/-- **Edges of the factors with one map of algebras are the components of an edge** of the product.
-/
theorem exists_edge_prod (e₁ : Edge (prodFst x).pt (prodFst y).pt)
    (e₂ : Edge (prodSnd x).pt (prodSnd y).pt)
    (h : DiscretePoint.hom (x := prodFst x) (y := prodFst y) e₁ =
      DiscretePoint.hom (x := prodSnd x) (y := prodSnd y) e₂) :
    ∃ e : Edge x.pt y.pt, homotopyHom (e.map (Hom.points (prod.fst S Y))) = homotopyHom e₁ ∧
      homotopyHom (e.map (Hom.points (prod.snd S Y))) = homotopyHom e₂ := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations S.property
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨a, ha, ca⟩ := DiscretePoint.exists_edge_over_homMk S.property (x := prodFst x)
    (y := prodFst y) e₁
  obtain ⟨b, hb, cb⟩ := DiscretePoint.exists_edge_over_homMk Y.property (x := prodSnd x)
    (y := prodSnd y) e₂
  obtain ⟨e, h₁, h₂⟩ := exists_edge_pullback_of_eq (f := S.proj) (g := Y.proj) (x := x.pt)
    (x' := y.pt) a b (ha.trans ((congrArg (fun φ => (discreteEdge φ).edge) h).trans hb.symm))
  have e₁ : e.map (Hom.points (prod.fst S Y)) = a := Edge.ext h₁
  have e₂ : e.map (Hom.points (prod.snd S Y)) = b := Edge.ext h₂
  exact ⟨e, (congrArg homotopyHom e₁).trans ca, (congrArg homotopyHom e₂).trans cb⟩

end MainEquivalence
