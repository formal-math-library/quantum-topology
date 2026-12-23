import Canon.Lemmas.InfinityCat.CoCartesianFibreClasses
import Canon.Lemmas.Supplements.PresentableMorita.Duals.GivenFaces
import Canon.Lemmas.Supplements.PresentableMorita.Duals.NamedSides
import Canon.Lemmas.Supplements.PresentableMorita.Duals.PointFamily
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointedAdjunctions

/-!
# Pushing points along morphisms of arrows

Let a map forget the points of arrows.  Then points are pushed along the morphisms of arrows, also
after composition with other arrows.

## Main results

* `Supplements.IsPointFamily.isStablePush_cell`
* `Supplements.IsPointFamily.exists_push`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
open Supplements.FamilyBicat
open SSet (Edge hoObj)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

variable {Ψ Φ : SimplicialObject SSet.{u}}

/-- Every morphism of the homotopy bicategory is an arrow. -/
theorem FamilyBicat.exists_arrow_eq {hΦ : IsSegalFamily Φ} {a b : Φ _⦋0⦌ _⦋0⦌}
    (f : (show FamilyBicat hΦ from a) ⟶ (show FamilyBicat hΦ from b)) :
    ∃ f₀ : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌, arrow hΦ f₀ = f :=
  HomotopyCategory.mk_surjective f

/-- Every 2-morphism of the homotopy bicategory is a morphism of arrows. -/
theorem FamilyBicat.exists_cell_eq {hΦ : IsSegalFamily Φ} {a b : Φ _⦋0⦌ _⦋0⦌}
    {f g : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌} (φ : arrow hΦ f ⟶ arrow hΦ g) :
    ∃ e : Edge f g, cell hΦ e = φ :=
  have := hΦ.quasicategory_arrowsBetween a b
  TwoCells.exists_homMk_eq (E := (arrowsBetween Φ a b : SSet.{u})) φ

/-- Morphisms of arrows are composed side by side. -/
theorem IsSegalFamily.exists_triangles_edge (hΦ : IsSegalFamily Φ) {a b c : Φ _⦋0⦌ _⦋0⦌}
    (e₁ : (arrowsBetween Φ a b : SSet.{u}) _⦋1⦌) (e₂ : (arrowsBetween Φ b c : SSet.{u}) _⦋1⦌) :
    ∃ E : (triangles a b c) _⦋1⦌, (firstSide a b c).app _ E = e₁ ∧
      (secondSide a b c).app _ E = e₂ := by
  let s := CobordismLurie.LabelledSimplex.triple a b c
  let v : ∀ j : Fin s.len, (Δ[1] : SSet.{u}) ⟶
      (simplicesWith Φ 1 ![s.vert j.castSucc, s.vert j.succ] : SSet.{u}) :=
    Fin.cons (SSet.yonedaEquiv.symm e₁) (Fin.cons (SSet.yonedaEquiv.symm e₂) fun j => Fin.elim0 j)
  obtain ⟨w, -, hw⟩ := hΦ.exists_lift_over s (⊥ : (Δ[1] : SSet.{u}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) v fun j => SSet.Subcomplex.isInitialBot.hom_ext _ _
  refine ⟨SSet.yonedaEquiv w, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv (hw 0)).trans
      (SSet.yonedaEquiv.apply_symm_apply e₁))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv (hw 1)).trans
      (SSet.yonedaEquiv.apply_symm_apply e₂))

section Sides

variable {a b c : Φ _⦋0⦌ _⦋0⦌} {n : ℕ} (E : (triangles a b c) _⦋n⦌)

/-- The first side is the last face. -/
theorem FamilyBicat.firstSide_val : ((firstSide a b c).app _ E).1 = (Φ.δ 2).app _ E.1 :=
  congrArg (fun f : triangles a b c ⟶ Φ _⦋1⦌ => f.app (op ⦋n⦌) E) firstSide_ι

/-- The second side is the first face. -/
theorem FamilyBicat.secondSide_val : ((secondSide a b c).app _ E).1 = (Φ.δ 0).app _ E.1 :=
  congrArg (fun f : triangles a b c ⟶ Φ _⦋1⦌ => f.app (op ⦋n⦌) E) secondSide_ι

/-- The long side is the middle face. -/
theorem FamilyBicat.longSide_val : ((longSide a b c).app _ E).1 = (Φ.δ 1).app _ E.1 :=
  congrArg (fun f : triangles a b c ⟶ Φ _⦋1⦌ => f.app (op ⦋n⦌) E) longSide_ι

/-- The sides of a triangle with given vertices. -/
theorem FamilyBicat.hasSides_triangles (t : (triangles a b c) _⦋0⦌) :
    HasSides t.1 ((firstSide a b c).app _ t) ((secondSide a b c).app _ t)
      ((longSide a b c).app _ t) :=
  ⟨(firstSide_val t).symm, (secondSide_val t).symm, (longSide_val t).symm⟩

end Sides

/-- A naturality square, solved for its first side. -/
theorem comp_eq_of_iso {C : Type*} [Category* C] {w x y z v : C} {f : w ⟶ x} {g : x ⟶ y}
    {i : w ≅ z} {e : z ⟶ v} {j : y ≅ v} (h : f ≫ g ≫ j.hom = i.hom ≫ e) :
    f ≫ g = i.hom ≫ e ≫ j.inv := by
  rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- Compositions of morphisms of arrows, in the homotopy bicategory. -/
theorem FamilyBicat.exists_sides (hΦ : IsSegalFamily Φ) {a b c : Φ _⦋0⦌ _⦋0⦌}
    {p p' : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌} {q q' : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌}
    (e₁ : Edge p p') (e₂ : Edge q q') :
    ∃ (r r' : (arrowsBetween Φ a c : SSet.{u}) _⦋0⦌) (e₃ : Edge r r')
      (i : arrow hΦ p ≫ arrow hΦ q ≅ arrow hΦ r) (i' : arrow hΦ p' ≫ arrow hΦ q' ≅ arrow hΦ r'),
      Bicategory.whiskerRight (cell hΦ e₁) (arrow hΦ q) ≫
        Bicategory.whiskerLeft (arrow hΦ p') (cell hΦ e₂) = i.hom ≫ cell hΦ e₃ ≫ i'.inv ∧
          ∃ E : (triangles a b c) _⦋1⦌, (firstSide a b c).app _ E = e₁.edge ∧
            (secondSide a b c).app _ E = e₂.edge ∧ (longSide a b c).app _ E = e₃.edge := by
  obtain ⟨E, h₁, h₂⟩ := hΦ.exists_triangles_edge e₁.edge e₂.edge
  let F : Edge ((triangles a b c).δ 1 E) ((triangles a b c).δ 0 E) := Edge.mk' E
  have side {X : SSet.{u}} (f : triangles a b c ⟶ X) (i : Fin 2) {e : X _⦋1⦌}
      (h : f.app _ E = e) : f.app _ ((triangles a b c).δ i E) = X.δ i e :=
    (SSet.δ_naturality_apply f i E).trans (congrArg (X.δ i) h)
  have hs {t : (triangles a b c) _⦋0⦌} {p : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌}
      {q : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌} (hp : (firstSide a b c).app _ t = p)
      (hq : (secondSide a b c).app _ t = q) : HasSides t.1 p q ((longSide a b c).app _ t) :=
    hp ▸ hq ▸ hasSides_triangles t
  have s := hs ((side _ 1 h₁).trans e₁.src_eq) ((side _ 1 h₂).trans e₂.src_eq)
  have s' := hs ((side _ 0 h₁).trans e₁.tgt_eq) ((side _ 0 h₂).trans e₂.tgt_eq)
  have key := sideIso_naturality (hΦ := hΦ) s s' (F.map (simplicesWith Φ 2 ![a, b, c]).ι) e₁ e₂
    (F.map (longSide a b c)) ((firstSide_val E).symm.trans (congrArg Subtype.val h₁))
    ((secondSide_val E).symm.trans (congrArg Subtype.val h₂)) (longSide_val E).symm
  refine ⟨_, _, F.map (longSide a b c), sideIso hΦ s, sideIso hΦ s',
    comp_eq_of_iso key, E, h₁, h₂, rfl⟩

/-- Composition with an arrow on the left. -/
theorem FamilyBicat.exists_whiskerLeft (hΦ : IsSegalFamily Φ) {a b c : Φ _⦋0⦌ _⦋0⦌}
    (m : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌) {q q' : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌}
    (e : Edge q q') :
    ∃ (r r' : (arrowsBetween Φ a c : SSet.{u}) _⦋0⦌) (e₃ : Edge r r')
      (i : arrow hΦ m ≫ arrow hΦ q ≅ arrow hΦ r) (i' : arrow hΦ m ≫ arrow hΦ q' ≅ arrow hΦ r'),
      Bicategory.whiskerLeft (arrow hΦ m) (cell hΦ e) = i.hom ≫ cell hΦ e₃ ≫ i'.inv ∧
        ∃ E : (triangles a b c) _⦋1⦌, (firstSide a b c).app _ E = (Edge.id m).edge ∧
          (secondSide a b c).app _ E = e.edge ∧ (longSide a b c).app _ E = e₃.edge := by
  obtain ⟨r, r', e₃, i, i', hi, h⟩ := exists_sides hΦ (Edge.id m) e
  rw [cell_id, Bicategory.id_whiskerRight, Category.id_comp] at hi
  exact ⟨r, r', e₃, i, i', hi, h⟩

/-- Composition with an arrow on the right. -/
theorem FamilyBicat.exists_whiskerRight (hΦ : IsSegalFamily Φ) {a b c : Φ _⦋0⦌ _⦋0⦌}
    {p p' : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌} (e : Edge p p')
    (n : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌) :
    ∃ (r r' : (arrowsBetween Φ a c : SSet.{u}) _⦋0⦌) (e₃ : Edge r r')
      (i : arrow hΦ p ≫ arrow hΦ n ≅ arrow hΦ r) (i' : arrow hΦ p' ≫ arrow hΦ n ≅ arrow hΦ r'),
      Bicategory.whiskerRight (cell hΦ e) (arrow hΦ n) = i.hom ≫ cell hΦ e₃ ≫ i'.inv ∧
        ∃ E : (triangles a b c) _⦋1⦌, (firstSide a b c).app _ E = e.edge ∧
          (secondSide a b c).app _ E = (Edge.id n).edge ∧ (longSide a b c).app _ E = e₃.edge := by
  obtain ⟨r, r', e₃, i, i', hi, h⟩ := exists_sides hΦ e (Edge.id n)
  rw [cell_id, Bicategory.whiskerLeft_id, Category.comp_id] at hi
  exact ⟨r, r', e₃, i, i', hi, h⟩

/-- Morphisms of arrows with one edge and equal ends. -/
theorem FamilyBicat.cell_comp_eqToIso {hΦ : IsSegalFamily Φ} {a b : Φ _⦋0⦌ _⦋0⦌}
    {x y z : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌} (hyz : y = z) (e : Edge x y) (k : Edge x z)
    (h : e.edge = k.edge) :
    cell hΦ e ≫ (eqToIso (congrArg (arrow hΦ) hyz)).hom = cell hΦ k := by
  subst hyz
  obtain rfl := Edge.ext h
  exact Category.comp_id _

/-- 2-morphisms that push points may be composed with isomorphisms. -/
theorem IsPush.iso_comp_iso {B C : Type*} [Bicategory B] [Bicategory C] {π : Pseudofunctor B C}
    {a b : B} {f f' g g' : a ⟶ b} {E : f ⟶ f'} (hE : IsPush π E) (i : g ≅ f) (j : f' ≅ g') :
    IsPush π (i.hom ≫ E ≫ j.hom) := by
  intro k γ κ hκ
  obtain ⟨γ', hγ', h⟩ := hE (i.inv ≫ γ) (π.map₂ j.hom ≫ κ) (by
    rw [π.map₂_comp, ← hκ]
    simp only [π.map₂_comp, Category.assoc]
    rw [← π.map₂_comp_assoc i.inv, Iso.inv_hom_id, π.map₂_id, Category.id_comp])
  refine ⟨j.inv ≫ γ', ?_, ?_⟩
  · simp [hγ']
  · rw [π.map₂_comp, h, ← π.map₂_comp_assoc, Iso.inv_hom_id, π.map₂_id, Category.id_comp]

section Images

variable {B C : Type*} [Bicategory B] [Bicategory C] {π : Pseudofunctor B C} {a b : B}
  {f g x : a ⟶ b} {M : π.obj a ⟶ π.obj b}

/-- The image of a composite, from that of its second factor. -/
theorem map₂_comp_comp {γ : f ⟶ g} {R : g ⟶ x} {o : π.map x ⟶ M} {k : π.map g ⟶ M}
    {j : π.map f ⟶ M} (hR : π.map₂ R ≫ o = k) (hk : π.map₂ γ ≫ k = j) :
    π.map₂ (γ ≫ R) ≫ o = j := by
  rw [π.map₂_comp, Category.assoc, hR, hk]

/-- A composite with a given inverse. -/
theorem map₂_comp_of_inverse {R : g ⟶ x} {o : π.map x ⟶ M} {k : π.map g ⟶ M}
    {j : M ⟶ π.map g} (hR : π.map₂ R ≫ o = k) (hk : k ≫ j = 𝟙 _) :
    π.map₂ R ≫ o ≫ j = π.map₂ (𝟙 g) := by
  rw [← Category.assoc, hR, hk, π.map₂_id]

end Images

/-- A morphism is invertible if it is so after an isomorphism. -/
theorem isIso_of_comp_iso {C : Type*} [Category* C] {x y z : C} {f : x ⟶ y} {i : y ≅ z} {k : x ≅ z}
    (h : f ≫ i.hom = k.hom) : IsIso f := by
  have : IsIso (f ≫ i.hom) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right f i.hom

/-- A morphism with a retraction can be cancelled. -/
theorem eq_of_comp_retraction {C : Type*} [Category* C] {w x y z : C} {i : w ⟶ x} {γ : x ⟶ y}
    {γ' : w ⟶ y} {R : y ⟶ z} {S : z ⟶ y} (hS : R ≫ S = 𝟙 y) (h : i ≫ γ ≫ R = γ' ≫ R) :
    i ≫ γ = γ' := by
  have := congrArg (· ≫ S) h
  simpa only [Category.assoc, hS, Category.comp_id] using this

/-- A 2-morphism that pushes points is invertible if its image is. -/
theorem IsStablePush.isIso {B C : Type*} [Bicategory B] [Bicategory C] {π : Pseudofunctor B C}
    {a b : B} {f f' : a ⟶ b} {E : f ⟶ f'} (hE : IsStablePush π E) (h : IsIso (π.map₂ E)) :
    IsIso E := by
  obtain ⟨R, hR, hπR⟩ := hE.isPush (𝟙 f) (inv (π.map₂ E)) (by
    rw [IsIso.hom_inv_id, π.map₂_id])
  have hRE : π.map₂ (R ≫ E) = 𝟙 _ := by
    rw [π.map₂_comp, hπR, IsIso.inv_hom_id]
  obtain ⟨i, hi⟩ := hE.exists_iso (γ := R ≫ E) (γ' := 𝟙 f') (by rw [hRE]; infer_instance)
    (by rw [hRE, π.map₂_id]) (by rw [reassoc_of% hR, Category.comp_id])
  have hL : i.hom ≫ R = R := by
    calc
      _ = (i.hom ≫ R ≫ E) ≫ R := by simp [hR]
      _ = R := by rw [hi, Category.id_comp]
  exact ⟨R, hR, by rw [← hL, Category.assoc, hi]⟩

namespace IsPointFamily

variable {π : Ψ ⟶ Φ} (h : IsPointFamily.{w} π) {a b c : Ψ _⦋0⦌ _⦋0⦌}

/-- The pseudofunctor that forgets points. -/
abbrev forget : Pseudofunctor (FamilyBicat h.source) (FamilyBicat h.target) :=
  FamilyBicat.map π h.source h.target

/-- CoCartesian morphisms push points. -/
theorem isPush_cell {f f' : (arrowsBetween Ψ a b : SSet.{u}) _⦋0⦌} {E : Edge f f'}
    (hE : IsCoCartesianEdge (arrowsMap π a b) E.edge) : IsPush h.forget (cell h.source E) := by
  have := h.source.quasicategory_arrowsBetween a b
  have := h.target.quasicategory_arrowsBetween ((π.app (op ⦋0⦌)).app _ a)
    ((π.app (op ⦋0⦌)).app _ b)
  intro g γ k hk
  obtain ⟨g, rfl⟩ := exists_arrow_eq (hΦ := h.source) g
  obtain ⟨γ, rfl⟩ := exists_cell_eq γ
  obtain ⟨k, rfl⟩ := exists_cell_eq (hΦ := h.target) (f := (arrowsMap π a b).app _ f')
    (g := (arrowsMap π a b).app _ g) k
  obtain ⟨γ', hγ', ⟨s⟩⟩ := hE.exists_compStruct_of_homMk γ k hk
  exact ⟨cell h.source γ', (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩,
    congrArg (cell h.target) hγ'⟩

include h in
/-- Degenerate morphisms are coCartesian. -/
theorem isCoCartesianEdge_id (p : (arrowsBetween Ψ a b : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge (arrowsMap π a b) (Edge.id p).edge :=
  Straightening.isCoCartesianEdge_degenerateEdge (h.isCoCartesianFibration a b) p

/-- The image of a point is its arrow. -/
def over
    {M : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b) : SSet.{u}) _⦋0⦌}
    (x : (pointsOver π a b M) _⦋0⦌) : h.forget.map (arrow h.source x.1) ≅ arrow h.target M :=
  eqToIso (congrArg (arrow h.target) ((vertex_mem_fibre_iff (arrowsMap π a b) M _).1 x.2))

section Vertical

variable
  {M : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b) : SSet.{u}) _⦋0⦌}
  {x y : (pointsOver π a b M) _⦋0⦌}

/-- The inclusion of the points. -/
abbrev pointsι : pointsOver π a b M ⟶ (arrowsBetween Ψ a b : SSet.{u}) :=
  (fibre (arrowsMap π a b) M).ι

/-- Morphisms of points lie over the identity. -/
theorem map₂_cell_comp_over (v : Edge x y) :
    h.forget.map₂ (cell h.source (v.map pointsι)) ≫ (h.over y).hom = (h.over x).hom :=
  (congrArg (fun e => cell h.target e ≫ (h.over y).hom) (map_fibre_edge v)).trans
    (homMk_baseEdge_comp x y)

/-- **2-morphisms over the identity** are morphisms of points. -/
theorem exists_edge_of_over (φ : arrow h.source x.1 ⟶ arrow h.source y.1)
    (hφ : h.forget.map₂ φ ≫ (h.over y).hom = (h.over x).hom) :
    ∃ v : Edge x y, cell h.source (v.map pointsι) = φ := by
  have := h.target.quasicategory_arrowsBetween ((π.app (op ⦋0⦌)).app _ a)
    ((π.app (op ⦋0⦌)).app _ b)
  obtain ⟨e, rfl⟩ := exists_cell_eq φ
  exact exists_edge_fibre (h.isCoCartesianFibration a b) e
    ((cancel_mono (h.over y).hom).1 ((homMk_baseEdge_comp x y).trans hφ.symm))

end Vertical

/-- Arrows are pushed to points along the morphisms of their images. -/
theorem exists_pushPoint (f : (arrowsBetween Ψ a b : SSet.{u}) _⦋0⦌)
    {M : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b) : SSet.{u}) _⦋0⦌}
    (k : h.forget.map (arrow h.source f) ⟶ arrow h.target M) :
    ∃ (x : (pointsOver π a b M) _⦋0⦌) (E : Edge f x.1),
      IsCoCartesianEdge (arrowsMap π a b) E.edge ∧
        h.forget.map₂ (cell h.source E) ≫ (h.over x).hom = k := by
  obtain ⟨k, rfl⟩ := exists_cell_eq (hΦ := h.target) (f := (arrowsMap π a b).app _ f) k
  obtain ⟨E, hx, hEk, hE⟩ := (h.isCoCartesianFibration a b).2 f k.edge k.src_eq
  let E' : Edge f ((arrowsBetween Ψ a b : SSet.{u}).δ 0 E) := Edge.mk E hx rfl
  have hM : (arrowsMap π a b).app _ ((arrowsBetween Ψ a b : SSet.{u}).δ 0 E) = M :=
    (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hEk).trans k.tgt_eq)
  exact ⟨⟨_, (vertex_mem_fibre_iff _ _ _).2 hM⟩, E', hE,
    cell_comp_eqToIso hM (E'.map (arrowsMap π a b)) k hEk⟩

/-- Factorisations through a coCartesian morphism, over one invertible 2-morphism, differ by an
automorphism. -/
theorem exists_iso_cell {f f' : (arrowsBetween Ψ a b : SSet.{u}) _⦋0⦌} {E : Edge f f'}
    (hE : IsCoCartesianEdge (arrowsMap π a b) E.edge)
    {g : (show FamilyBicat h.source from a) ⟶ (show FamilyBicat h.source from b)}
    {γ γ' : arrow h.source f' ⟶ g} (hγ : IsIso (h.forget.map₂ γ))
    (hγγ' : h.forget.map₂ γ = h.forget.map₂ γ')
    (hE' : cell h.source E ≫ γ = cell h.source E ≫ γ') :
    ∃ i : arrow h.source f' ≅ arrow h.source f', i.hom ≫ γ = γ' := by
  have := h.target.quasicategory_arrowsBetween ((π.app (op ⦋0⦌)).app _ a)
    ((π.app (op ⦋0⦌)).app _ b)
  obtain ⟨g, rfl⟩ := exists_arrow_eq (hΦ := h.source) g
  let y : (pointsOver π a b ((arrowsMap π a b).app _ f')) _⦋0⦌ :=
    ⟨f', (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  obtain ⟨k, hk, hk'⟩ := hγ.out
  obtain ⟨x, R, hR, hRγ⟩ := h.exists_pushPoint g (M := (arrowsMap π a b).app _ f') k
  obtain ⟨v, hv⟩ := h.exists_edge_of_over (x := y) (y := x) (γ ≫ cell h.source R)
    (map₂_comp_comp hRγ hk)
  obtain ⟨v', hv'⟩ := h.exists_edge_of_over (x := y) (y := x) (γ' ≫ cell h.source R)
    (map₂_comp_comp hRγ ((congrArg (· ≫ k) hγγ').symm.trans hk))
  obtain ⟨i, hi⟩ := IsCoCartesianEdge.exists_iso_fibre (h.isCoCartesianFibration a b).1
    (c := y) (d := x) (κ := E) hE (b := HomotopyCategory.homMk v.toTruncated)
    (b' := HomotopyCategory.homMk v'.toTruncated)
    ((congrArg (cell h.source E ≫ ·) hv).trans (((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ cell h.source R) hE').trans (Category.assoc _ _ _))).trans
        (congrArg (cell h.source E ≫ ·) hv').symm))
  let i' : arrow h.source f' ≅ arrow h.source f' := (SegalFibration.mapHo pointsι).mapIso i
  have hi' : i'.hom ≫ γ ≫ cell h.source R = γ' ≫ cell h.source R :=
    (congrArg (i'.hom ≫ ·) hv).symm.trans (((SegalFibration.mapHo pointsι).map_comp _ _).symm.trans
      ((congrArg (SegalFibration.mapHo pointsι).map hi).trans hv'))
  -- the push to the fibre has a retraction
  obtain ⟨S, hS, -⟩ := h.isPush_cell hR (𝟙 _) ((h.over x).hom ≫ h.forget.map₂ γ)
    (map₂_comp_of_inverse hRγ hk')
  exact ⟨i', eq_of_comp_retraction hS hi'⟩

/-- **CoCartesian morphisms push points**, also after composition with arrows. -/
theorem isStablePush_cell {f f' : (arrowsBetween Ψ a b : SSet.{u}) _⦋0⦌} {E : Edge f f'}
    (hE : IsCoCartesianEdge (arrowsMap π a b) E.edge) :
    IsStablePush h.forget (cell h.source E) where
  isPush := h.isPush_cell hE
  exists_iso := h.exists_iso_cell hE
  whiskerLeft {c} m := by
    obtain ⟨m, rfl⟩ := exists_arrow_eq (hΦ := h.source) m
    obtain ⟨r, r', e, i, i', hi, F, h₁, h₂, h₃⟩ := exists_whiskerLeft h.source m E
    exact (congrArg (IsPush h.forget) hi).mpr (IsPush.iso_comp_iso (h.isPush_cell
      (h₃ ▸ h.isCoCartesianEdge_longSide (by rw [h₁]; exact h.isCoCartesianEdge_id m)
        (by rw [h₂]; exact hE))) i i'.symm)
  whiskerRight {c} n := by
    obtain ⟨n, rfl⟩ := exists_arrow_eq (hΦ := h.source) n
    obtain ⟨r, r', e, i, i', hi, F, h₁, h₂, h₃⟩ := exists_whiskerRight h.source E n
    exact (congrArg (IsPush h.forget) hi).mpr (IsPush.iso_comp_iso (h.isPush_cell
      (h₃ ▸ h.isCoCartesianEdge_longSide (by rw [h₁]; exact hE)
        (by rw [h₂]; exact h.isCoCartesianEdge_id n))) i i'.symm)

/-- **Points can be pushed** along every morphism of arrows. -/
theorem exists_push (f : (show FamilyBicat h.source from a) ⟶ (show FamilyBicat h.source from b))
    {M : h.forget.obj a ⟶ h.forget.obj b} (k : h.forget.map f ⟶ M) :
    ∃ (f' : (show FamilyBicat h.source from a) ⟶ (show FamilyBicat h.source from b))
      (i : h.forget.map f' ≅ M) (E : f ⟶ f'), h.forget.map₂ E ≫ i.hom = k ∧
        IsStablePush h.forget E := by
  obtain ⟨f, rfl⟩ := exists_arrow_eq (hΦ := h.source) f
  obtain ⟨M, rfl⟩ := exists_arrow_eq (hΦ := h.target) M
  obtain ⟨x, E, hE, hk⟩ := h.exists_pushPoint f k
  exact ⟨_, h.over x, cell h.source E, hk, h.isStablePush_cell hE⟩

/-- **Arrows with an invertible comparison are points** up to isomorphism. -/
theorem exists_point (f : (show FamilyBicat h.source from a) ⟶ (show FamilyBicat h.source from b))
    {M : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b) : SSet.{u}) _⦋0⦌}
    (k : h.forget.map f ≅ arrow h.target M) :
    ∃ (x : (pointsOver π a b M) _⦋0⦌) (i : f ≅ arrow h.source x.1),
      h.forget.map₂ i.hom ≫ (h.over x).hom = k.hom := by
  obtain ⟨f, rfl⟩ := exists_arrow_eq (hΦ := h.source) f
  obtain ⟨x, E, hE, hk⟩ := h.exists_pushPoint f k.hom
  have := (h.isStablePush_cell hE).isIso (isIso_of_comp_iso hk)
  exact ⟨x, asIso (cell h.source E), hk⟩

end IsPointFamily

end Supplements

end
