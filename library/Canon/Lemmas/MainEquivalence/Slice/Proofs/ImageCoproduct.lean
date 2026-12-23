import Canon.Lemmas.MainEquivalence.Slice.MapAction
import Canon.Lemmas.MainEquivalence.Slice.ProductCoproduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.Proofs.ClassicalInjections

/-!
# Coproducts with the image of a classical point

Let the points of a prestack in groupoids map to those of `Y`.  Let `S` be affine with algebra `R`.
A coproduct of points of `S × Y` over ordinary algebras, one of which is the image of a classical
point `A`, is the image of a classical point `υ`.  It classifies pairs of a map from `A` and an edge
from the other point with one map from `R`.  If a torus acts on the maps from `A` over `R`, it acts
on `υ`.

## Main definitions and results

* `MainEquivalence.IsImageCoproduct`
* `MainEquivalence.exists_isImageCoproduct`
* `MainEquivalence.IsImageCoproduct.existsUnique_moves`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {S Y : Prestack k} {P : ClassicalPrestack k}
  (η : P.animatedPoints ⟶ Y.obj)

/-- The composite of an edge to an image with the image of a map. -/
theorem exists_edge_image [Quasicategory Y.points] {w : DiscretePoint Y.proj} {A B : P.obj}
    (e : Edge w.pt (imagePoint η A)) (m : A ⟶ B) :
    ∃ e' : Edge w.pt (imagePoint η B),
      homotopyHom e' = homotopyHom e ≫ homotopyHom (imageEdge η m) ∧
        DiscretePoint.hom (y := discreteImage η B) e' =
          DiscretePoint.hom (y := discreteImage η A) e ≫ P.p.map m := by
  obtain ⟨e', he⟩ := TwoCells.exists_homMk_eq (homotopyHom e ≫ homotopyHom (imageEdge η m))
  refine ⟨e', he, ?_⟩
  rw [← hom_imageEdge η m]
  exact (DiscretePoint.hom_eq_of_comp_eq (y := discreteImage η A) (z := discreteImage η B)
    he.symm).symm

/-- The classical point `υ` classifies pairs of a map from `A` and an edge from `w` to the image
that have one map of algebras from `R`. -/
structure IsImageCoproduct {R : CommAlgCat.{u} k} {A : P.obj} (r : R ⟶ P.p.obj A)
    {w : DiscretePoint Y.proj} (s : R ⟶ w.R) {υ : P.obj} (α : A ⟶ υ)
    (β : Edge w.pt (imagePoint η υ)) : Prop where
  comp_eq : r ≫ P.p.map α = s ≫ DiscretePoint.hom (y := discreteImage η υ) β
  existsUnique ⦃ρ : P.obj⦄ (f : A ⟶ ρ) (g : Edge w.pt (imagePoint η ρ))
    (_ : r ≫ P.p.map f = s ≫ DiscretePoint.hom (y := discreteImage η ρ) g) :
    ∃! l : υ ⟶ ρ, α ≫ l = f ∧ homotopyHom β ≫ homotopyHom (imageEdge η l) = homotopyHom g

/-- **Coproducts with the image of a classical point** are images of classical points. -/
theorem exists_isImageCoproduct {x : DiscretePoint S.proj} (hx : IsStronglyInitial x.pt)
    {v w q : DiscretePoint (Prestack.prod S Y).proj} {a : Edge v.pt q.pt} {b : Edge w.pt q.pt}
    (hco : ∀ (y : DiscretePoint (Prestack.prod S Y).proj) (f : Edge v.pt y.pt) (g : Edge w.pt y.pt),
      ∃! t : homotopyObj q.pt ⟶ homotopyObj y.pt,
        homotopyHom a ≫ t = homotopyHom f ∧ homotopyHom b ≫ t = homotopyHom g)
    {A : P.obj} (γ : Edge (prodSnd v).pt (imagePoint η A))
    (hγ : IsIso (DiscretePoint.hom (x := prodSnd v) (y := discreteImage η A) γ)) :
    ∃ (υ : P.obj) (α : A ⟶ υ) (β : Edge (prodSnd w).pt (imagePoint η υ))
      (δ : Edge (prodSnd q).pt (imagePoint η υ)),
      IsImageCoproduct η (firstCoordinate hx v ≫
        DiscretePoint.hom (x := prodSnd v) (y := discreteImage η A) γ) (firstCoordinate hx w) α β ∧
      IsIso (DiscretePoint.hom (x := prodSnd q) (y := discreteImage η υ) δ) ∧
      homotopyHom (a.map (Hom.points (prod.snd S Y))) ≫ homotopyHom δ =
        homotopyHom γ ≫ homotopyHom (imageEdge η α) ∧
      homotopyHom (b.map (Hom.points (prod.snd S Y))) ≫ homotopyHom δ = homotopyHom β := by
  have := animatedAlgebras.quasicategory k
  have hq : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  have : Quasicategory Y.obj.left := hq
  let a₂ : Edge (prodSnd v).pt (prodSnd q).pt := a.map (Hom.points (prod.snd S Y))
  let b₂ : Edge (prodSnd w).pt (prodSnd q).pt := b.map (Hom.points (prod.snd S Y))
  let γ' : (prodSnd v).R ⟶ P.p.obj A :=
    DiscretePoint.hom (x := prodSnd v) (y := discreteImage η A) γ
  have : IsIso γ' := hγ
  let φ : P.p.obj A ⟶ (prodSnd q).R :=
    inv γ' ≫ DiscretePoint.hom (x := prodSnd v) (y := prodSnd q) a₂
  obtain ⟨υ, α, hα⟩ := P.exists_lift A φ
  have hυ : P.p.obj υ = (prodSnd q).R := IsHomLift.codomain_eq P.p φ α
  have hfac : γ' ≫ P.p.map α = DiscretePoint.hom (x := prodSnd v) (y := prodSnd q) a₂ ≫
      eqToHom hυ.symm := by
    rw [IsHomLift.fac' P.p φ α]
    simp [φ]
  obtain ⟨c, hc₁, hc₂⟩ := exists_edge_image η (w := prodSnd v) γ α
  obtain ⟨δ, hδ, ⟨T⟩⟩ := DiscretePoint.exists_factor Y.property (x := prodSnd v) (y := prodSnd q)
    (z := discreteImage η υ) a₂ c (hfac.symm.trans hc₂.symm)
  replace hδ := DiscretePoint.hom_eq_of_edge (x := prodSnd q) (y := discreteImage η υ) hδ
  have haδ : homotopyHom a₂ ≫ homotopyHom δ = homotopyHom γ ≫ homotopyHom (imageEdge η α) :=
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨T⟩).trans hc₁
  obtain ⟨β, hβ⟩ := TwoCells.exists_homMk_eq (homotopyHom b₂ ≫ homotopyHom δ)
  refine ⟨υ, α, β, δ, ⟨?_, fun ρ f g hfg => ?_⟩, by rw [hδ]; infer_instance, haδ, hβ.symm⟩
  · have hβ' : DiscretePoint.hom (x := prodSnd w) (y := discreteImage η υ) β =
        DiscretePoint.hom (x := prodSnd w) (y := prodSnd q) b₂ ≫ eqToHom hυ.symm :=
      (DiscretePoint.hom_eq_of_comp_eq (x := prodSnd w) (y := prodSnd q) (z := discreteImage η υ)
        hβ.symm).symm.trans (congrArg (_ ≫ ·) hδ)
    have h (z : DiscretePoint (Prestack.prod S Y).proj) (e : Edge z.pt q.pt) :
        firstCoordinate hx z ≫ DiscretePoint.hom (x := prodSnd z) (y := prodSnd q)
          (e.map (Hom.points (prod.snd S Y))) ≫ eqToHom hυ.symm =
            firstCoordinate hx q ≫ eqToHom hυ.symm :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ eqToHom hυ.symm) (firstCoordinate_comp_snd hx e))
    exact ((Category.assoc _ _ _).trans (congrArg (firstCoordinate hx v ≫ ·) hfac)).trans
      ((h v a).trans ((h w b).symm.trans (congrArg (firstCoordinate hx w ≫ ·) hβ').symm))
  obtain ⟨f', hf₁, hf₂⟩ := exists_edge_image η (w := prodSnd v) γ f
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := existsUnique_snd hx hco (discreteImage η ρ) f' g
    ((congrArg (firstCoordinate hx v ≫ ·) hf₂).trans ((Category.assoc _ _ _).symm.trans hfg))
  obtain ⟨τ, rfl⟩ := TwoCells.exists_homMk_eq t
  let ψ : P.p.obj υ ⟶ P.p.obj ρ :=
    eqToHom hυ ≫ DiscretePoint.hom (x := prodSnd q) (y := discreteImage η ρ) τ
  have hψ : P.p.map α ≫ ψ = P.p.map f := by
    refine (cancel_epi γ').1 (Eq.trans ?_ hf₂)
    refine Eq.trans ?_ (DiscretePoint.hom_eq_of_comp_eq (x := prodSnd v) (y := prodSnd q)
      (z := discreteImage η ρ) ht)
    rw [← Category.assoc, hfac]
    simp [ψ, a₂]
  have haf {l : υ ⟶ ρ} (hl : α ≫ l = f) :
      homotopyHom a₂ ≫ homotopyHom δ ≫ homotopyHom (imageEdge η l) = homotopyHom f' := by
    rw [← Category.assoc, haδ, Category.assoc, ← homotopyHom_imageEdge_comp, hl, hf₁]
  have hbβ (l : υ ⟶ ρ) : homotopyHom β ≫ homotopyHom (imageEdge η l) =
      homotopyHom b₂ ≫ homotopyHom δ ≫ homotopyHom (imageEdge η l) :=
    (congrArg (· ≫ _) hβ).trans (Category.assoc _ _ _)
  obtain ⟨l, ⟨hl, hl'⟩, hlu⟩ := P.existsUnique_factor α f ψ hψ
  obtain ⟨d, hd₁, hd₂⟩ := exists_edge_image η (w := prodSnd q) δ l
  have hdτ : homotopyHom d = homotopyHom τ := by
    refine homotopyHom_eq_of_comp_eq Y.property (x := prodSnd v) (y := prodSnd q)
      (z := discreteImage η ρ) (a := a₂) ?_ ?_
    · rw [hd₂, hδ, hl]
      simp [ψ]
    · rw [hd₁, haf hl']
      exact ht.symm
  refine ⟨l, ⟨hl', (hbβ l).trans ?_⟩, fun l' ⟨h₁, h₂⟩ => hlu l' ⟨?_, h₁⟩⟩
  · exact (congrArg (homotopyHom b₂ ≫ ·) (hd₁.symm.trans hdτ)).trans ht'
  · obtain ⟨d', hd₁', hd₂'⟩ := exists_edge_image η (w := prodSnd q) δ l'
    have h := DiscretePoint.hom_eq_of_homMk_eq (x := prodSnd q) (y := discreteImage η ρ)
      (hu (homotopyHom d') ⟨by rw [hd₁']; exact haf h₁,
        (congrArg (homotopyHom b₂ ≫ ·) hd₁').trans ((hbβ l').symm.trans h₂)⟩)
    rw [hd₂', hδ] at h
    simp [ψ, ← h]

/-- The classes of edges from a point of `Y` to the images of classical points. -/
def underImages (y : Y.points _⦋0⦌) : P.obj ⥤ Type (u + 1) where
  obj ρ := homotopyObj y ⟶ homotopyObj (imagePoint η ρ)
  map m := ↾fun β => β ≫ homotopyHom (imageEdge η m)
  map_id ρ := by
    ext β
    exact (congrArg (β ≫ ·) (homotopyHom_imageEdge_id η ρ)).trans (Category.comp_id β)
  map_comp m n := by
    have := animatedAlgebras.quasicategory k
    have hq : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
    have : Quasicategory Y.obj.left := hq
    ext β
    exact (congrArg (β ≫ ·) (homotopyHom_imageEdge_comp η m n)).trans (Category.assoc _ _ _).symm

/-- **A torus that acts on the maps from a classical point over `R` acts on the coproduct.** -/
theorem IsImageCoproduct.existsUnique_moves {R : CommAlgCat.{u} k} {A : P.obj} {r : R ⟶ P.p.obj A}
    {w : DiscretePoint Y.proj} {s : R ⟶ w.R} {υ : P.obj} {α : A ⟶ υ}
    {β : Edge w.pt (imagePoint η υ)} (h : IsImageCoproduct η r s α β) {Λ : Type u} [AddCommGroup Λ]
    (T : MapAction P A Λ) (hT : ∀ {ρ : P.obj} (t : Multiplicative Λ →* P.p.obj ρ) (m : A ⟶ ρ),
      r ≫ P.p.map (T.move t m) = r ≫ P.p.map m)
    ⦃ρ : P.obj⦄ (t : Multiplicative Λ →* P.p.obj ρ) (m : υ ⟶ ρ) :
    ∃! l, T.Moves (K := underImages η w.pt) α (homotopyHom β) t m l := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨g, hg, hg'⟩ := exists_edge_image η β m
  obtain ⟨l, ⟨h₁, h₂⟩, hu⟩ := h.existsUnique (T.move t (α ≫ m)) g (by
    rw [hT, hg', ← Category.assoc, ← h.comp_eq, P.p.map_comp, Category.assoc])
  exact ⟨l, ⟨h₁, h₂.trans hg⟩, fun l' hl => hu l' ⟨hl.left, hl.right.trans hg.symm⟩⟩

end MainEquivalence
