import Canon.Lemmas.MainEquivalence.Slice.DiscreteClasses

/-!
# Coproducts in products with an affine

Let `S` be an affine prestack with initial point `x` over an ordinary algebra `R`.  A point of
`S × Y` over an ordinary algebra `T` is a point of `Y` with a map of algebras `R ⟶ T`, its
coordinate.  So a coproduct in the homotopy category of points of `S × Y` is one for the points of
`Y` and the edges with compatible coordinates.

## Main definitions and results

* `MainEquivalence.firstCoordinate`
* `MainEquivalence.existsUnique_snd`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {S Y : Prestack k} {x : DiscretePoint S.proj}
  (hx : IsStronglyInitial x.pt)

/-- The map of algebras of the first component of a point of `S × Y`, where `S` is affine. -/
def firstCoordinate (y : DiscretePoint (Prestack.prod S Y).proj) : x.R ⟶ y.R :=
  DiscretePoint.hom (x := x) (y := prodFst y) (hx.nonempty_edge _).some

/-- The coordinate of a point is the map of each edge to its first component. -/
theorem hom_eq_firstCoordinate (y : DiscretePoint (Prestack.prod S Y).proj)
    (e : Edge x.pt (prodFst y).pt) :
    DiscretePoint.hom (x := x) (y := prodFst y) e = firstCoordinate hx y :=
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations S.property
  DiscretePoint.hom_eq_of_isStronglyInitial (x := x) (y := prodFst y) hx _ _

/-- Edges carry coordinates to coordinates. -/
theorem firstCoordinate_comp {y z : DiscretePoint (Prestack.prod S Y).proj} (e : Edge y.pt z.pt) :
    firstCoordinate hx y ≫ DiscretePoint.hom e = firstCoordinate hx z := by
  obtain ⟨c, hc⟩ := DiscretePoint.exists_comp S.property (x := x) (y := prodFst y) (z := prodFst z)
    (hx.nonempty_edge _).some (e.map (Hom.points (prod.fst S Y)))
  rw [DiscretePoint.hom_map e] at hc
  exact hc.symm.trans (hom_eq_firstCoordinate hx z c)

/-- The components in `Y` of edges carry coordinates to coordinates. -/
theorem firstCoordinate_comp_snd {y z : DiscretePoint (Prestack.prod S Y).proj}
    (e : Edge y.pt z.pt) :
    firstCoordinate hx y ≫ DiscretePoint.hom (x := prodSnd y) (y := prodSnd z)
      (e.map (Hom.points (prod.snd S Y))) = firstCoordinate hx z :=
  (congrArg (firstCoordinate hx y ≫ ·) (DiscretePoint.hom_map e (Hom.points (prod.snd S Y))
    (Hom.points_proj (prod.snd S Y)))).trans (firstCoordinate_comp hx e)

include hx in
/-- A class of edges of `S × Y` is determined by its component in `Y`. -/
theorem homotopyHom_eq_of_snd {y z : DiscretePoint (Prestack.prod S Y).proj} {e e' : Edge y.pt z.pt}
    (h : homotopyHom (e.map (Hom.points (prod.snd S Y))) =
      homotopyHom (e'.map (Hom.points (prod.snd S Y)))) : homotopyHom e = homotopyHom e' := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations S.property
  have := quasicategory_of_leftFibrations Y.property
  refine homotopyHom_eq_of_prod ?_ h
  obtain ⟨u⟩ := nonempty_unique_hom_of_isStronglyInitial (y := (prodFst z).pt) hx
  refine homotopyHom_eq_of_comp_eq S.property (x := x) (y := prodFst y) (z := prodFst z)
    (a := (hx.nonempty_edge _).some) ?_ ((u.uniq _).trans (u.uniq _).symm)
  rw [DiscretePoint.hom_map e, DiscretePoint.hom_map e', ← DiscretePoint.hom_map e _
    (Hom.points_proj (prod.snd S Y)), ← DiscretePoint.hom_map e' _
    (Hom.points_proj (prod.snd S Y))]
  exact DiscretePoint.hom_eq_of_homMk_eq h

/-- An edge of `Y` that carries the coordinate to the coordinate is the component of an edge of
`S × Y`. -/
theorem exists_edge_of_snd {y z : DiscretePoint (Prestack.prod S Y).proj}
    (e : Edge (prodSnd y).pt (prodSnd z).pt)
    (h : firstCoordinate hx y ≫ DiscretePoint.hom (x := prodSnd y) (y := prodSnd z) e =
      firstCoordinate hx z) :
    ∃ e' : Edge y.pt z.pt, homotopyHom (e'.map (Hom.points (prod.snd S Y))) = homotopyHom e := by
  obtain ⟨e₁, h₁, -⟩ := DiscretePoint.exists_factor S.property (x := x) (y := prodFst y)
    (z := prodFst z) (hx.nonempty_edge _).some (hx.nonempty_edge _).some h
  obtain ⟨e', -, he⟩ := exists_edge_prod e₁ e
    (DiscretePoint.hom_eq_of_edge (x := prodFst y) (y := prodFst z) h₁)
  exact ⟨e', he⟩

/-- Every point of `Y` with a map of algebras is a point of `S × Y` with its coordinate. -/
theorem prod_induction {C : ∀ y : DiscretePoint Y.proj, (x.R ⟶ y.R) → Prop}
    (h : ∀ y, C (prodSnd y) (firstCoordinate hx y)) (y : DiscretePoint Y.proj) (r : x.R ⟶ y.R) :
    C y r := by
  obtain ⟨pt, R, hpt⟩ := y
  obtain ⟨z, hz, e, -, he⟩ := DiscretePoint.exists_lift S.property x r
  have hzp : S.proj.app _ z = Y.proj.app _ pt := hz.trans hpt.symm
  let y : DiscretePoint (Prestack.prod S Y).proj := ⟨pullbackSimplex z pt hzp, R,
    (congrArg (Y.proj.app _) (snd_pullbackSimplex _ _ hzp)).trans hpt⟩
  have h₁ : (Hom.points (prod.fst S Y)).app _ y.pt = z := fst_pullbackSimplex _ _ hzp
  have h₂ : (Hom.points (prod.snd S Y)).app _ y.pt = pt := snd_pullbackSimplex _ _ hzp
  have hr : firstCoordinate hx y = r := by
    refine (hom_eq_firstCoordinate hx y (e.ofEq rfl h₁.symm)).symm.trans (Eq.trans ?_ he)
    have key : ∀ (z' : S.points _⦋0⦌) (hz' : S.proj.app _ z' = discreteVertex R) (h : z' = z),
        DiscretePoint.hom (x := x) (y := ⟨z', R, hz'⟩) (e.ofEq rfl h.symm) =
          DiscretePoint.hom (x := x) (y := ⟨z, R, hz⟩) e := by
      rintro _ _ rfl
      rfl
    exact key _ _ h₁
  have key : ∀ (pt' : Y.points _⦋0⦌) (h' : Y.proj.app _ pt' = discreteVertex R) (_ : pt' = pt),
      C ⟨pt', R, h'⟩ r → C ⟨pt, R, hpt⟩ r := by
    rintro _ _ rfl h
    exact h
  exact key _ (prodSnd y).over h₂ (hr ▸ h y)

/-- **Coproducts of points of `S × Y`** are coproducts for the points of `Y` and the edges with
compatible coordinates. -/
theorem existsUnique_snd {v w υ : DiscretePoint (Prestack.prod S Y).proj} {a : Edge v.pt υ.pt}
    {b : Edge w.pt υ.pt}
    (hco : ∀ (y : DiscretePoint (Prestack.prod S Y).proj) (f : Edge v.pt y.pt) (g : Edge w.pt y.pt),
      ∃! t : homotopyObj υ.pt ⟶ homotopyObj y.pt,
        homotopyHom a ≫ t = homotopyHom f ∧ homotopyHom b ≫ t = homotopyHom g)
    (y : DiscretePoint Y.proj) (f : Edge (prodSnd v).pt y.pt) (g : Edge (prodSnd w).pt y.pt)
    (h : firstCoordinate hx v ≫ DiscretePoint.hom (x := prodSnd v) f =
      firstCoordinate hx w ≫ DiscretePoint.hom (x := prodSnd w) g) :
    ∃! t : homotopyObj (prodSnd υ).pt ⟶ homotopyObj y.pt,
      homotopyHom (a.map (Hom.points (prod.snd S Y))) ≫ t = homotopyHom f ∧
        homotopyHom (b.map (Hom.points (prod.snd S Y))) ≫ t = homotopyHom g := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations (Prestack.prod S Y).property
  generalize hr : firstCoordinate hx w ≫ DiscretePoint.hom (x := prodSnd w) g = r at h
  induction y, r using prod_induction hx with | h y => ?_
  obtain ⟨f', hf⟩ := exists_edge_of_snd hx (y := v) (z := y) f h
  obtain ⟨g', hg⟩ := exists_edge_of_snd hx (y := w) (z := y) g hr
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := hco y f' g'
  obtain ⟨τ, rfl⟩ := TwoCells.exists_homMk_eq t
  refine ⟨homotopyHom (τ.map (Hom.points (prod.snd S Y))), ⟨(homotopyHom_map_comp _ ht).trans hf,
    (homotopyHom_map_comp _ ht').trans hg⟩,
    fun s ⟨hs, hs'⟩ => ?_⟩
  obtain ⟨σ, rfl⟩ := TwoCells.exists_homMk_eq s
  have hσ : DiscretePoint.hom a ≫ DiscretePoint.hom (x := prodSnd υ) (y := prodSnd y) σ =
      DiscretePoint.hom (x := prodSnd v) (y := prodSnd y) f := by
    rw [← DiscretePoint.hom_map a _ (Hom.points_proj (prod.snd S Y))]
    exact DiscretePoint.hom_eq_of_comp_eq (x := prodSnd v) (y := prodSnd υ) (z := prodSnd y) hs
  obtain ⟨σ', hσ'⟩ := exists_edge_of_snd hx (y := υ) (z := y) σ
    ((congrArg (· ≫ _) (firstCoordinate_comp hx a).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (firstCoordinate hx v ≫ ·) hσ).trans h)))
  have key {x : DiscretePoint (Prestack.prod S Y).proj} {c : Edge x.pt υ.pt} {f : Edge x.pt y.pt}
      (h : homotopyHom (c.map (Hom.points (prod.snd S Y))) ≫ homotopyHom σ =
        homotopyHom (f.map (Hom.points (prod.snd S Y)))) :
      homotopyHom c ≫ homotopyHom σ' = homotopyHom f := by
    obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (homotopyHom c ≫ homotopyHom σ')
    exact hd.symm.trans (homotopyHom_eq_of_snd hx (y := x) (z := y)
      ((homotopyHom_map_comp _ hd.symm).symm.trans ((congrArg (_ ≫ ·) hσ').trans h)))
  have e := hu (homotopyHom σ') ⟨key (hs.trans hf.symm), key (hs'.trans hg.symm)⟩
  exact hσ'.symm.trans (congrArg
    (Truncated.mapHomotopyCategory ((truncation 2).map (Hom.points (prod.snd S Y)))).map e)

include hx in
/-- Classes of edges from the component in `Y` of a coproduct are determined by their composites
with the two edges to it. -/
theorem homotopyHom_ext_snd {v w υ : DiscretePoint (Prestack.prod S Y).proj} {a : Edge v.pt υ.pt}
    {b : Edge w.pt υ.pt}
    (hco : ∀ (y : DiscretePoint (Prestack.prod S Y).proj) (f : Edge v.pt y.pt) (g : Edge w.pt y.pt),
      ∃! t : homotopyObj υ.pt ⟶ homotopyObj y.pt,
        homotopyHom a ≫ t = homotopyHom f ∧ homotopyHom b ≫ t = homotopyHom g)
    {y : DiscretePoint Y.proj} {t t' : homotopyObj (prodSnd υ).pt ⟶ homotopyObj y.pt}
    (ha : homotopyHom (a.map (Hom.points (prod.snd S Y))) ≫ t =
      homotopyHom (a.map (Hom.points (prod.snd S Y))) ≫ t')
    (hb : homotopyHom (b.map (Hom.points (prod.snd S Y))) ≫ t =
      homotopyHom (b.map (Hom.points (prod.snd S Y))) ≫ t') : t = t' := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨τ, rfl⟩ := TwoCells.exists_homMk_eq t
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq
    (homotopyHom (a.map (Hom.points (prod.snd S Y))) ≫ homotopyHom τ)
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (homotopyHom (b.map (Hom.points (prod.snd S Y))) ≫ homotopyHom τ)
  refine (existsUnique_snd hx hco y f g ?_).unique ⟨hf.symm, hg.symm⟩
    ⟨ha.symm.trans hf.symm, hb.symm.trans hg.symm⟩
  have key {x : DiscretePoint (Prestack.prod S Y).proj} {c : Edge x.pt υ.pt}
      {f : Edge (prodSnd x).pt y.pt} (h : homotopyHom f =
        homotopyHom (c.map (Hom.points (prod.snd S Y))) ≫ homotopyHom τ) :
      firstCoordinate hx x ≫ DiscretePoint.hom (x := prodSnd x) f =
        firstCoordinate hx υ ≫ DiscretePoint.hom (x := prodSnd υ) τ := by
    rw [← DiscretePoint.hom_eq_of_comp_eq (x := prodSnd x) (y := prodSnd υ) h.symm]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (firstCoordinate_comp_snd hx c))
  exact (key hf).trans (key hg).symm

end MainEquivalence
