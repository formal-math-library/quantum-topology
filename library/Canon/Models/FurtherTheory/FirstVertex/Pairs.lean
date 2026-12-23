import Canon.Lemmas.CobordismGeneral.Localisation.InvertibleExtension
import Canon.Lemmas.CobordismGeneral.Models.FirstVertex.Elements
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Maps out of the cylinder of the first vertex map

A pair over a simplicial set `X` with parameters in `K` is a map `X ⊗ K ⟶ E` and a homotopy with
invertible sides from its composite with the first vertex map to another map `nerve X.Elements ⊗ K
⟶ E`, the end of the pair. Pairs with parameters in `K ⊗ Δ[1]` and constant end are homotopies of
pairs; such homotopies, given on a family of pieces and ending in the restrictions of one pair,
extend.

## Main definitions and results

* `CobordismGeneral.FirstVertex.Pair`
* `CobordismGeneral.FirstVertex.exists_pair_extension`
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.LocalizationExistence CobordismGeneral.Localisation

noncomputable section

namespace CobordismGeneral.FirstVertex

/-- The degenerate edge at a vertex. -/
abbrev deg {Z : SSet.{u}} (z : Z _⦋0⦌) : Z _⦋1⦌ :=
  Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z

/-- A simplex of `Δ[1]` all whose vertices are `i` is constant. -/
theorem eq_stdSimplex_const {i : Fin 2} {l : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj l)
    (ht : ∀ k, stdSimplex.asOrderHom t k = i) : t = stdSimplex.const 1 i l :=
  SSet.stdSimplex.ext _ _ fun k => ht k

/-- The degenerate edge at a vertex is its image under the degeneracy `σ 0`. -/
theorem deg_eq_σ {Z : SSet.{u}} (z : Z _⦋0⦌) : deg z = Z.σ 0 z :=
  congrArg (fun g => Z.map (Quiver.Hom.op g) z)
    (show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) from
      Subsingleton.elim _ _)

/-- The degenerate edge at a vertex of `Δ[1]`. -/
theorem deg_vertex (v : Fin 2) :
    deg (stdSimplex.obj₀Equiv.symm v : (Δ[1] : SSet.{u}) _⦋0⦌) = stdSimplex.const 1 v _ :=
  SSet.stdSimplex.ext _ _ fun _ => rfl

/-- A map sends a degenerate edge to the degenerate edge at the image. -/
theorem deg_app {Z Z' : SSet.{u}} (g : Z ⟶ Z') (z : Z _⦋0⦌) :
    g.app _ (deg z) = deg (g.app _ z) :=
  NatTrans.naturality_apply g _ z

section Square

variable {E : SSet.{u}} (H : Δ[1] ⊗ Δ[1] ⟶ E)

/-- An edge of the square in the form of a pair of simplices. -/
theorem sqEdge_map_edge {a b a' b' : Fin 2} (ha : a ≤ a') (hb : b ≤ b')
    (s t : (Δ[1] : SSet.{u}) _⦋1⦌) (hs₀ : stdSimplex.asOrderHom s 0 = a)
    (hs₁ : stdSimplex.asOrderHom s 1 = a') (ht₀ : stdSimplex.asOrderHom t 0 = b)
    (ht₁ : stdSimplex.asOrderHom t 1 = b') :
    ((sqEdge ha hb).map H).edge = H.app _ (s, t) :=
  congrArg (H.app (op ⦋1⦌)) (Prod.ext
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; exacts [hs₀.symm, hs₁.symm])
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; exacts [ht₀.symm, ht₁.symm]))

variable [E.Quasicategory]

/-- In a square the side over `0` is invertible if the other three sides are. -/
theorem isInvertibleEdge_square_zero
    (h₀ : E.IsInvertibleEdge (H.app _ (interval, stdSimplex.const 1 0 _)))
    (h₁ : E.IsInvertibleEdge (H.app _ (stdSimplex.const 1 1 _, interval)))
    (h₂ : E.IsInvertibleEdge (H.app _ (interval, stdSimplex.const 1 1 _))) :
    E.IsInvertibleEdge (H.app _ (stdSimplex.const 1 0 _, interval)) := by
  rw [← sqEdge_map_edge H zero_le_one (le_refl 0) _ _ rfl rfl rfl rfl] at h₀
  rw [← sqEdge_map_edge H (le_refl 1) zero_le_one _ _ rfl rfl rfl rfl] at h₁
  rw [← sqEdge_map_edge H zero_le_one (le_refl 1) _ _ rfl rfl rfl rfl] at h₂
  rw [← sqEdge_map_edge H (le_refl 0) zero_le_one _ _ rfl rfl rfl rfl]
  exact isInvertibleEdge_newSide H h₀ h₁ h₂

/-- In a square the diagonal is invertible if the two sides before it are. -/
theorem isInvertibleEdge_diagonal
    (h₀ : E.IsInvertibleEdge (H.app _ (interval, stdSimplex.const 1 0 _)))
    (h₁ : E.IsInvertibleEdge (H.app _ (stdSimplex.const 1 1 _, interval))) :
    E.IsInvertibleEdge (H.app _ (interval, interval)) := by
  rw [← sqEdge_map_edge H zero_le_one (le_refl 0) _ _ rfl rfl rfl rfl,
    isInvertibleEdge_iff_isIso_homMk] at h₀
  rw [← sqEdge_map_edge H (le_refl 1) zero_le_one _ _ rfl rfl rfl rfl,
    isInvertibleEdge_iff_isIso_homMk] at h₁
  rw [← sqEdge_map_edge H zero_le_one zero_le_one _ _ rfl rfl rfl rfl,
    isInvertibleEdge_iff_isIso_homMk]
  exact (Truncated.HomotopyCategory.homMk_comp_homMk
    ((sqTriangle (zero_le_one (α := Fin 2)) (le_refl 1) (le_refl 0) zero_le_one).map H).toTruncated)
      ▸ IsIso.comp_isIso

/-- In a square the side over `1` is invertible if the other three sides are. -/
theorem isInvertibleEdge_square_one
    (h₀ : E.IsInvertibleEdge (H.app _ (interval, stdSimplex.const 1 0 _)))
    (h₁ : E.IsInvertibleEdge (H.app _ (stdSimplex.const 1 0 _, interval)))
    (h₂ : E.IsInvertibleEdge (H.app _ (interval, stdSimplex.const 1 1 _))) :
    E.IsInvertibleEdge (H.app _ (stdSimplex.const 1 1 _, interval)) := by
  rw [← sqEdge_map_edge H zero_le_one (le_refl 0) _ _ rfl rfl rfl rfl,
    isInvertibleEdge_iff_isIso_homMk] at h₀
  rw [← sqEdge_map_edge H (le_refl 0) zero_le_one _ _ rfl rfl rfl rfl,
    isInvertibleEdge_iff_isIso_homMk] at h₁
  rw [← sqEdge_map_edge H zero_le_one (le_refl 1) _ _ rfl rfl rfl rfl,
    isInvertibleEdge_iff_isIso_homMk] at h₂
  rw [← sqEdge_map_edge H (le_refl 1) zero_le_one _ _ rfl rfl rfl rfl,
    isInvertibleEdge_iff_isIso_homMk]
  have e₁ := Truncated.HomotopyCategory.homMk_comp_homMk
    ((sqTriangle (le_refl (0 : Fin 2)) zero_le_one zero_le_one (le_refl 1)).map H).toTruncated
  have e₂ := Truncated.HomotopyCategory.homMk_comp_homMk
    ((sqTriangle (zero_le_one (α := Fin 2)) (le_refl 1) (le_refl 0) zero_le_one).map H).toTruncated
  exact IsIso.of_isIso_fac_left (hh := inferInstanceAs (IsIso (_ ≫ _))) (e₂.trans e₁.symm)

end Square

/-- A pair over `X` with parameters in `K`: a map on `X ⊗ K` and a homotopy with invertible sides
from its composite with the first vertex map. -/
structure Pair (X K E : SSet.{u}) where
  /-- The map on `X`. -/
  base : X ⊗ K ⟶ E
  /-- The homotopy. -/
  path : (nerve X.Elements ⊗ Δ[1]) ⊗ K ⟶ E
  /-- The homotopy starts at the map on `X`. -/
  path_zero : ∀ l (y : (nerve X.Elements).obj l) (κ : K.obj l),
    path.app l ((y, stdSimplex.const 1 0 l), κ) = base.app l ((firstVertex X).app l y, κ)
  /-- The sides of the homotopy are invertible. -/
  invertible : ∀ (y : (nerve X.Elements) _⦋0⦌) (κ : K _⦋0⦌),
    E.IsInvertibleEdge (path.app _ ((deg y, interval), deg κ))

namespace Pair

variable {X Y Z K L M E : SSet.{u}}

/-- Pairs with the same two maps agree. -/
@[ext]
theorem ext' {p p' : Pair X K E}
    (hb : ∀ l (x : X.obj l) (κ : K.obj l), p.base.app l (x, κ) = p'.base.app l (x, κ))
    (hp : ∀ l (y : (nerve X.Elements ⊗ Δ[1]).obj l) (κ : K.obj l),
      p.path.app l (y, κ) = p'.path.app l (y, κ)) : p = p' := by
  obtain ⟨b, q, _, _⟩ := p
  obtain ⟨b', q', _, _⟩ := p'
  obtain rfl : b = b' := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨x, κ⟩ => hb l x κ
  obtain rfl : q = q' := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨y, κ⟩ => hp l y κ
  rfl

/-- The end of a pair. -/
def fin (p : Pair X K E) : nerve X.Elements ⊗ K ⟶ E := (ι₁ ▷ K) ≫ p.path

/-- The end of a pair is its homotopy over `1`. -/
theorem fin_app (p : Pair X K E) {l : SimplexCategoryᵒᵖ} (y : (nerve X.Elements).obj l)
    (κ : K.obj l) : p.fin.app l (y, κ) = p.path.app l ((y, stdSimplex.const 1 1 l), κ) :=
  congrArg (fun t => p.path.app l ((y, t), κ)) (eq_stdSimplex_const _ fun _ => rfl)

/-- Restriction of a pair along maps of the source and of the parameters. -/
def restrict (i : Y ⟶ X) (j : L ⟶ K) (p : Pair X K E) : Pair Y L E where
  base := (i ⊗ₘ j) ≫ p.base
  path := ((elementsMap i ▷ Δ[1]) ⊗ₘ j) ≫ p.path
  path_zero l y κ :=
    (p.path_zero l ((elementsMap i).app l y) (j.app l κ)).trans
      (congrArg (fun x => p.base.app l (x, j.app l κ))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (firstVertex_naturality i) l) y))
  invertible y κ := by
    have e := congrArg₂ (fun y' κ' => p.path.app (op ⦋1⦌) ((y', interval), κ'))
      (NatTrans.naturality_apply (elementsMap i) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)
      (NatTrans.naturality_apply j (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op κ)
    exact e ▸ p.invertible ((elementsMap i).app _ y) (j.app _ κ)

/-- Restriction is compatible with composition. -/
theorem restrict_restrict (i : Y ⟶ X) (j : L ⟶ K) (i' : Z ⟶ Y) (j' : M ⟶ L) (p : Pair X K E) :
    (p.restrict i j).restrict i' j' = p.restrict (i' ≫ i) (j' ≫ j) :=
  ext' (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Restriction along identities. -/
theorem restrict_id (p : Pair X K E) : p.restrict (𝟙 X) (𝟙 K) = p :=
  ext' (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- The end of a restricted pair. -/
theorem restrict_fin (i : Y ⟶ X) (j : L ⟶ K) (p : Pair X K E) {l : SimplexCategoryᵒᵖ}
    (y : (nerve Y.Elements).obj l) (κ : L.obj l) :
    (p.restrict i j).fin.app l (y, κ) = p.fin.app l ((elementsMap i).app l y, j.app l κ) :=
  rfl

/-- The square of a pair at an edge of parameters. -/
def square (p : Pair X K E) (y : (nerve X.Elements) _⦋0⦌) (κ : Δ[1] ⟶ K) : Δ[1] ⊗ Δ[1] ⟶ E :=
  lift (lift (const y) (fst _ _)) (snd _ _ ≫ κ) ≫ p.path

/-- The element of a vertex: it has that vertex as first vertex. -/
def vertexElement (x : X _⦋0⦌) : (nerve X.Elements) _⦋0⦌ :=
  ComposableArrows.mk₀ (X.elementsMk (op ⦋0⦌) x)

/-- The first vertex of the element of a vertex. -/
theorem firstVertex_vertexElement (x : X _⦋0⦌) :
    (firstVertex X).app _ (vertexElement x) = x := by
  change X.map (vertexMap (l := ⦋0⦌) (vertexElement x)).op x = x
  have : vertexMap (l := ⦋0⦌) (vertexElement x) = 𝟙 ⦋0⦌ :=
    Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => X.map g.op x) this).trans (by
    rw [op_id, Functor.map_id_apply])

/-- The value of the end on an edge that fixes first vertices is invertible. -/
theorem fin_invertible [E.Quasicategory] (p : Pair X K E) {e : (nerve X.Elements) _⦋1⦌}
    (he : FixesFirst X e) (κ : K _⦋0⦌) : E.IsInvertibleEdge (p.fin.app _ (e, deg κ)) := by
  obtain ⟨x, hx⟩ := firstVertex_app_of_fixesFirst he
  let H : Δ[1] ⊗ Δ[1] ⟶ E :=
    lift (lift (snd _ _ ≫ SSet.yonedaEquiv.symm e) (fst _ _)) (const κ) ≫ p.path
  have hside : ∀ v : Fin 2, H.app (op ⦋1⦌) (interval, stdSimplex.const 1 v _) =
      p.path.app _ ((deg ((nerve X.Elements).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op e),
        interval), deg κ) := fun v => by
    refine congrArg (fun y' => p.path.app (op ⦋1⦌) ((y', interval), deg κ)) ?_
    rw [deg, ← Functor.map_comp_apply]
    exact congrArg (fun g => (nerve X.Elements).map (Quiver.Hom.op g) e)
      (show SimplexCategory.const ⦋1⦌ ⦋1⦌ v =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v by ext; rfl)
  have he' : (SSet.yonedaEquiv.symm e).app (op ⦋1⦌) interval = e :=
    SSet.yonedaEquiv.apply_symm_apply e
  have := isInvertibleEdge_square_one H
    (by rw [hside]; exact p.invertible _ _)
    (by
      change E.IsInvertibleEdge (p.path.app _ (((SSet.yonedaEquiv.symm e).app _ interval,
        stdSimplex.const 1 0 _), deg κ))
      rw [he', p.path_zero, hx]
      have e' : p.base.app (op ⦋1⦌) (X.σ 0 x, deg κ) =
          deg (p.base.app (op ⦋0⦌) ((x, κ) : (X ⊗ K : SSet.{u}) _⦋0⦌)) :=
        (congrArg (fun x' => p.base.app (op ⦋1⦌) (x', deg κ)) (deg_eq_σ x).symm).trans
        (NatTrans.naturality_apply p.base (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          ((x, κ) : (X ⊗ K : SSet.{u}) _⦋0⦌))
      exact e' ▸ isInvertibleEdge_map_const E _)
    (by rw [hside]; exact p.invertible _ _)
  rw [fin_app]
  rwa [show H.app (op ⦋1⦌) (stdSimplex.const 1 1 _, interval) =
    p.path.app _ ((e, stdSimplex.const 1 1 _), deg κ) from
    congrArg (fun y' => p.path.app (op ⦋1⦌) ((y', stdSimplex.const 1 1 _), deg κ)) he'] at this

/-- A homotopy of pairs has an invertible side over `0` at every element. -/
theorem path_zero_side [E.Quasicategory] (p : Pair X (K ⊗ Δ[1]) E)
    (F : nerve X.Elements ⊗ K ⟶ E)
    (hF : ∀ l y κ t, p.fin.app l (y, (κ, t)) = F.app l (y, κ)) (y : (nerve X.Elements) _⦋0⦌)
    (κ : K _⦋0⦌) :
    E.IsInvertibleEdge (p.path.app _ ((deg y, stdSimplex.const 1 0 _), (deg κ, interval))) := by
  let H := p.square y (lift (const κ) (𝟙 _))
  have hH : ∀ s t : (Δ[1] : SSet.{u}) _⦋1⦌,
      H.app _ (s, t) = p.path.app _ ((deg y, s), (deg κ, t)) := fun _ _ => rfl
  have hside : ∀ v : Fin 2, E.IsInvertibleEdge (H.app _ (interval, stdSimplex.const 1 v _)) := by
    intro v
    have := p.invertible y
      ((κ, stdSimplex.obj₀Equiv.symm v) : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌)
    refine Eq.subst (motive := E.IsInvertibleEdge) ?_ this
    exact (congrArg (fun t => p.path.app (op ⦋1⦌) ((deg y, interval), (deg κ, t)))
      (deg_vertex v)).trans (hH _ _).symm
  refine Eq.subst (motive := E.IsInvertibleEdge) (hH _ _)
    (isInvertibleEdge_square_zero H (hside 0) ?_ (hside 1))
  refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (isInvertibleEdge_map_const E (F.app _ (y, κ)))
  exact ((hH _ _).trans ((p.fin_app (deg y) (deg κ, interval)).symm.trans
    ((hF _ (deg y) (deg κ) interval).trans
      (deg_app F ((y, κ) : (nerve X.Elements ⊗ K : SSet.{u}) _⦋0⦌))))).symm

/-- A homotopy of pairs has an invertible side at every vertex of `X`. -/
theorem base_side [E.Quasicategory] (p : Pair X (K ⊗ Δ[1]) E) (F : nerve X.Elements ⊗ K ⟶ E)
    (hF : ∀ l y κ t, p.fin.app l (y, (κ, t)) = F.app l (y, κ)) (x : X _⦋0⦌) (κ : K _⦋0⦌) :
    E.IsInvertibleEdge (p.base.app _ (deg x, (deg κ, interval))) := by
  refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (p.path_zero_side F hF (vertexElement x) κ)
  refine (p.path_zero _ (deg (vertexElement x)) (deg κ, interval)).trans ?_
  exact congrArg (fun x' => p.base.app (op ⦋1⦌) (x', (deg κ, interval)))
    ((deg_app _ _).trans (congrArg deg (firstVertex_vertexElement x)))

end Pair

variable {X E : SSet.{u}} {K : SSet.{u}}

/-- The exchange of the homotopy parameter with the others. -/
def exchange (Z K : SSet.{u}) : Z ⊗ (K ⊗ Δ[1]) ⟶ Δ[1] ⊗ (Z ⊗ K) :=
  lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _))

/-- The inverse exchange. -/
def exchangeInv (Z K : SSet.{u}) : Δ[1] ⊗ (Z ⊗ K) ⟶ Z ⊗ (K ⊗ Δ[1]) :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _))

/-- A homotopy of pairs at a simplex of parameters over `1` is the pair that it ends in. -/
theorem app_eq_restrict_one {Z : SSet.{u}} (q : Pair Z (K ⊗ Δ[1]) E) (l : SimplexCategoryᵒᵖ)
    (t : (Δ[1] : SSet.{u}).obj l) (ht : ∀ k, stdSimplex.asOrderHom t k = 1) :
    (∀ (z : Z.obj l) (κ : K.obj l),
      q.base.app l (z, (κ, t)) = (q.restrict (𝟙 _) ι₁).base.app l (z, κ)) ∧
    ∀ y (κ : K.obj l), q.path.app l (y, (κ, t)) = (q.restrict (𝟙 _) ι₁).path.app l (y, κ) := by
  obtain rfl : t = stdSimplex.const 1 1 l := eq_stdSimplex_const t ht
  exact ⟨fun z κ => congrArg (fun s => q.base.app l (z, (κ, s)))
      (eq_stdSimplex_const _ fun _ => rfl).symm,
    fun y κ => congrArg (fun s => q.path.app l (y, (κ, s)))
      (eq_stdSimplex_const _ fun _ => rfl).symm⟩

/-- The homotopy of a homotopy of pairs with constant end has an invertible side at every
vertex. -/
theorem isInvertibleEdge_path_side [E.Quasicategory] (q : Pair X (K ⊗ Δ[1]) E)
    (F : nerve X.Elements ⊗ K ⟶ E)
    (hF : ∀ l y κ t, q.fin.app l (y, (κ, t)) = F.app l (y, κ))
    (z : ((nerve X.Elements ⊗ Δ[1]) ⊗ K : SSet.{u}) _⦋0⦌) :
    E.IsInvertibleEdge (q.path.app _ ((deg z.1.1, deg z.1.2), (deg z.2, interval))) := by
  obtain ⟨⟨y, a⟩, κ⟩ := z
  obtain ⟨v', rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  have hv : v' = 0 ∨ v' = 1 := by fin_cases v' <;> simp
  rcases hv with rfl | rfl
  · refine Eq.subst (motive := E.IsInvertibleEdge) ?_
      (q.path_zero_side F hF y κ)
    exact congrArg (fun a => q.path.app (op ⦋1⦌) ((deg y, a), (deg κ, interval)))
      (deg_vertex 0).symm
  · refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (isInvertibleEdge_map_const E
      (F.app _ (y, κ)))
    refine (deg_app F (y, κ)).symm.trans
        ((hF _ (deg y) (deg κ) interval).symm.trans
          ((q.fin_app (deg y) (deg κ, interval)).trans ?_))
    exact congrArg (fun a => q.path.app (op ⦋1⦌) ((deg y, a), (deg κ, interval)))
      (deg_vertex 1).symm

/-- A homotopy with invertible sides that ends in the homotopy of a pair has invertible sides at
the vertices of the parameters. -/
theorem isInvertibleEdge_exchange [E.Quasicategory] (v : Pair X K E)
    (H : Δ[1] ⊗ ((nerve X.Elements ⊗ Δ[1]) ⊗ K) ⟶ E)
    (hH₁ : ∀ l (t : (Δ[1] : SSet.{u}).obj l)
      (z : ((nerve X.Elements ⊗ Δ[1]) ⊗ K : SSet.{u}).obj l),
      (∀ k, stdSimplex.asOrderHom t k = 1) → H.app l (t, z) = v.path.app l z)
    (hHinv : HasInvertibleSides H) (y : (nerve X.Elements) _⦋0⦌)
    (κ : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    E.IsInvertibleEdge ((exchange _ K ≫ H).app _ ((deg y, interval), deg κ)) := by
  obtain ⟨κ, t⟩ := κ
  obtain ⟨v', rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have hv : v' = 0 ∨ v' = 1 := by fin_cases v' <;> simp
  rcases hv with rfl | rfl
  · let S : Δ[1] ⊗ Δ[1] ⟶ E :=
      lift (fst _ _) (lift (lift (SSet.const y) (snd _ _)) (SSet.const κ)) ≫ H
    have hside : ∀ w : Fin 2, S.app (op ⦋1⦌) (interval, stdSimplex.const 1 w _) =
        H.app _ (interval, deg (((y,
          stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ w)), κ) :
            ((nerve X.Elements ⊗ Δ[1]) ⊗ K : SSet.{u}) _⦋0⦌)) :=
      fun w => congrArg (fun a => H.app (op ⦋1⦌) (interval, ((deg y, a), deg κ)))
        (SSet.stdSimplex.ext _ _ fun _ => rfl)
    have := isInvertibleEdge_square_zero S (by rw [hside]; exact hHinv _)
      (by
        refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (v.invertible y κ)
        exact (hH₁ _ (stdSimplex.const 1 1 _) ((deg y, interval), deg κ) fun _ => rfl).symm)
      (by rw [hside]; exact hHinv _)
    refine Eq.subst (motive := E.IsInvertibleEdge) ?_ this
    exact congrArg (fun t => H.app (op ⦋1⦌) (t, ((deg y, interval), deg κ)))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)
  · refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (v.invertible y κ)
    exact (hH₁ _ _ ((deg y, interval), deg κ) fun _ => rfl).symm

/-- The homotopy of a homotopy of pairs agrees at the start of the interval with the homotopy of
the maps on `X`. -/
theorem path_agree_zero {Y L : SSet.{u}} (i : Y ⟶ X) (f : L ⟶ K) (q : Pair Y (L ⊗ Δ[1]) E)
    (G : Δ[1] ⊗ (X ⊗ K) ⟶ E)
    (hG : ∀ l (x : Y.obj l) (κ : L.obj l) (t : (Δ[1] : SSet.{u}).obj l),
      G.app l (t, (i.app l x, f.app l κ)) = q.base.app l (x, (κ, t)))
    (l : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj l)
    (x : ((nerve Y.Elements ⊗ Δ[1]) ⊗ L : SSet.{u}).obj l)
    (y : (nerve X.Elements ⊗ K : SSet.{u}).obj l)
    (e : ((elementsMap i ▷ Δ[1]) ⊗ₘ f).app l x = (ι₀ ▷ K).app l y) :
    (exchangeInv _ _ ≫ q.path).app l (t, x) =
      ((Δ[1] ◁ (firstVertex X ▷ K)) ≫ G).app l (t, y) := by
  obtain ⟨⟨z, a⟩, κ⟩ := x
  obtain ⟨y, κ'⟩ := y
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
  obtain ⟨rfl, ha⟩ := Prod.mk.inj e₁
  obtain rfl : a = stdSimplex.const 1 0 l := ha.trans (eq_stdSimplex_const _ fun _ => rfl)
  refine (q.path_zero l z (κ, t)).trans ((hG l _ κ t).symm.trans ?_)
  exact congrArg (fun x' => G.app l (t, (x', f.app l κ)))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (firstVertex_naturality i) l) z).symm

/-- The homotopy of a homotopy of pairs with constant end agrees at the end of the interval with
this end. -/
theorem path_agree_one {Y L : SSet.{u}} (i : Y ⟶ X) (f : L ⟶ K) (q : Pair Y (L ⊗ Δ[1]) E)
    (F : nerve X.Elements ⊗ K ⟶ E)
    (hF : ∀ l y κ t, q.fin.app l (y, (κ, t)) = F.app l ((elementsMap i).app l y, f.app l κ))
    (l : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj l)
    (x : ((nerve Y.Elements ⊗ Δ[1]) ⊗ L : SSet.{u}).obj l)
    (y : (nerve X.Elements ⊗ K : SSet.{u}).obj l)
    (e : ((elementsMap i ▷ Δ[1]) ⊗ₘ f).app l x = (ι₁ ▷ K).app l y) :
    (exchangeInv _ _ ≫ q.path).app l (t, x) = (snd _ _ ≫ F).app l (t, y) := by
  obtain ⟨⟨z, a⟩, κ⟩ := x
  obtain ⟨y, κ'⟩ := y
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
  obtain ⟨rfl, ha⟩ := Prod.mk.inj e₁
  obtain rfl : a = stdSimplex.const 1 1 l := ha.trans (eq_stdSimplex_const _ fun _ => rfl)
  exact (q.fin_app z (κ, t)).symm.trans (hF l z κ t)

/-- The maps on `X` of homotopies of pairs on a family of pieces, agreeing where they meet,
extend to a homotopy on `X` and `K` with invertible sides that arrives at the map of `v`. -/
theorem exists_base_extension [E.Quasicategory] (v : Pair X K E) {ι : Type v}
    {Y L : ι → SSet.{u}} (i : ∀ j, Y j ⟶ X) (f : ∀ j, L j ⟶ K)
    (p : ∀ j, Pair (Y j) (L j ⊗ Δ[1]) E)
    (top : ∀ j, (p j).restrict (𝟙 _) ι₁ = v.restrict (i j) (f j))
    (const : ∀ j l y κ t,
      (p j).fin.app l (y, (κ, t)) = v.fin.app l ((elementsMap (i j)).app l y, (f j).app l κ))
    (agree : ∀ j j' l x x' κ κ' (t : (Δ[1] : SSet.{u}).obj l),
      (i j).app l x = (i j').app l x' → (f j).app l κ = (f j').app l κ' →
        (p j).base.app l (x, (κ, t)) = (p j').base.app l (x', (κ', t))) :
    ∃ G : Δ[1] ⊗ (X ⊗ K) ⟶ E,
      (∀ j l (x : (Y j).obj l) (κ : (L j).obj l) (t : (Δ[1] : SSet.{u}).obj l),
        G.app l (t, ((i j).app l x, (f j).app l κ)) = (p j).base.app l (x, (κ, t))) ∧
      (∀ l (t : (Δ[1] : SSet.{u}).obj l) (z : (X ⊗ K : SSet.{u}).obj l),
        (∀ k, stdSimplex.asOrderHom t k = 1) → G.app l (t, z) = v.base.app l z) ∧
      HasInvertibleSides G := by
  obtain ⟨G, hG, hG₁, hGinv⟩ := exists_homotopy_extension (fun j => i j ⊗ₘ f j)
    (fun j => exchangeInv _ _ ≫ (p j).base) v.base
    (fun j j' l t x y e => agree j j' l x.1 y.1 x.2 y.2 t (congrArg Prod.fst e)
      (congrArg Prod.snd e))
    (fun j l t x ht => ((app_eq_restrict_one (p j) l t ht).1 x.1 x.2).trans (by rw [top]; rfl))
    (fun j z => (p j).base_side ((elementsMap (i j) ⊗ₘ f j) ≫ v.fin) (const j) z.1 z.2)
  exact ⟨G, fun j l x κ t =>
    congrArg (fun φ : Δ[1] ⊗ (Y j ⊗ L j) ⟶ E => φ.app l (t, (x, κ))) (hG j), hG₁, hGinv⟩

/-- The two ends of `Δ[1]` differ. -/
theorem asOrderHom_ends_ne {l : SimplexCategoryᵒᵖ} {s s' : (Δ[1] : SSet.{u}).obj l} (e : s = s')
    (h₀ : stdSimplex.asOrderHom s 0 = 0) (h₁ : stdSimplex.asOrderHom s' 0 = 1) : False := by
  subst e; rw [h₀] at h₁; exact absurd h₁ (by decide)

/-- **Extension of homotopies of pairs.** Homotopies of pairs with constant ends on a family of
pieces of `X` and `K`, agreeing where they meet and arriving at the restrictions of a pair `v`,
extend to a homotopy with constant end on `X` and `K` that arrives at `v`. -/
theorem exists_pair_extension [E.Quasicategory] (v : Pair X K E) {ι : Type v}
    {Y L : ι → SSet.{u}} (i : ∀ j, Y j ⟶ X) (f : ∀ j, L j ⟶ K)
    (p : ∀ j, Pair (Y j) (L j ⊗ Δ[1]) E)
    (top : ∀ j, (p j).restrict (𝟙 _) ι₁ = v.restrict (i j) (f j))
    (const : ∀ j l y κ t,
      (p j).fin.app l (y, (κ, t)) = v.fin.app l ((elementsMap (i j)).app l y, (f j).app l κ))
    (agreeBase : ∀ j j' l x x' κ κ' (t : (Δ[1] : SSet.{u}).obj l),
      (i j).app l x = (i j').app l x' → (f j).app l κ = (f j').app l κ' →
        (p j).base.app l (x, (κ, t)) = (p j').base.app l (x', (κ', t)))
    (agreePath : ∀ j j' l y y' (a : (Δ[1] : SSet.{u}).obj l) κ κ' (t : (Δ[1] : SSet.{u}).obj l),
      (elementsMap (i j)).app l y = (elementsMap (i j')).app l y' →
        (f j).app l κ = (f j').app l κ' →
          (p j).path.app l ((y, a), (κ, t)) = (p j').path.app l ((y', a), (κ', t))) :
    ∃ P : Pair X (K ⊗ Δ[1]) E, P.restrict (𝟙 _) ι₁ = v ∧
      (∀ l y κ t, P.fin.app l (y, (κ, t)) = v.fin.app l (y, κ)) ∧
      ∀ j, P.restrict (i j) (f j ▷ Δ[1]) = p j := by
  -- the maps on `X`
  obtain ⟨G, hG', hG₁, hGinv⟩ := exists_base_extension v i f p top const agreeBase
  -- the homotopies
  let D : Option (Option ι) → SSet.{u} := fun a => match a with
    | none => nerve X.Elements ⊗ K
    | some none => nerve X.Elements ⊗ K
    | some (some j) => (nerve (Y j).Elements ⊗ Δ[1]) ⊗ L j
  let d : ∀ a, D a ⟶ (nerve X.Elements ⊗ Δ[1]) ⊗ K := fun a => match a with
    | some (some j) => (elementsMap (i j) ▷ Δ[1]) ⊗ₘ f j
    | some none => ι₀ ▷ K
    | none => ι₁ ▷ K
  let h : ∀ a, Δ[1] ⊗ D a ⟶ E := fun a => match a with
    | some (some j) => exchangeInv _ _ ≫ (p j).path
    | some none => (Δ[1] ◁ (firstVertex X ▷ K)) ≫ G
    | none => snd _ _ ≫ v.fin
  have agree : ∀ a b l t (x : (D a).obj l) (y : (D b).obj l),
      (d a).app l x = (d b).app l y → (h a).app l (t, x) = (h b).app l (t, y) := by
    have zeroPiece := fun j => path_agree_zero (i j) (f j) (p j) G (hG' j)
    have onePiece := fun j => path_agree_one (i j) (f j) (p j) v.fin (const j)
    rintro (_ | _ | j) (_ | _ | j') l t x y e
    · exact congrArg (fun w => v.fin.app l (w.1.1, w.2)) e
    · exact (asOrderHom_ends_ne (congrArg (·.1.2) e).symm rfl rfl).elim
    · exact (onePiece j' l t y x e.symm).symm
    · exact (asOrderHom_ends_ne (congrArg (·.1.2) e) rfl rfl).elim
    · exact congrArg (fun w => G.app l (t, ((firstVertex X).app l w.1.1, w.2))) e
    · exact (zeroPiece j' l t y x e.symm).symm
    · exact onePiece j l t x y e
    · exact zeroPiece j l t x y e
    · obtain ⟨⟨z, a⟩, κ⟩ := x
      obtain ⟨⟨z', a'⟩, κ'⟩ := y
      obtain ⟨e₁, hκ⟩ := Prod.mk.inj e
      obtain ⟨hz, rfl⟩ := Prod.mk.inj e₁
      exact agreePath j j' l z z' a κ κ' t hz hκ
  obtain ⟨H, hH, hH₁, hHinv⟩ := exists_homotopy_extension d h v.path agree
    (by
      rintro (_ | _ | j) l t x ht
      · rfl
      · obtain ⟨y, κ⟩ := x
        refine (hG₁ l t _ ht).trans ((v.path_zero l y κ).symm.trans ?_)
        exact congrArg (fun a => v.path.app l ((y, a), κ)) (eq_stdSimplex_const _ fun _ => rfl).symm
      · exact ((app_eq_restrict_one (p j) l t ht).2 x.1 x.2).trans (by rw [top]; rfl))
    (by
      rintro (_ | _ | j) z
      · exact (NatTrans.naturality_apply v.fin (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z).symm ▸
          isInvertibleEdge_map_const E _
      · exact (congrArg (fun x => G.app _ (interval, x))
          (NatTrans.naturality_apply (firstVertex X ▷ K) _ z)).symm ▸
            hGinv ((firstVertex X).app _ z.1, z.2)
      · exact isInvertibleEdge_path_side (p j) ((elementsMap (i j) ⊗ₘ f j) ≫ v.fin) (const j) z)
  have hH' : ∀ a l (t : (Δ[1] : SSet.{u}).obj l) (x : (D a).obj l),
      H.app l (t, (d a).app l x) = (h a).app l (t, x) :=
    fun a l t x => congrArg (fun φ : Δ[1] ⊗ D a ⟶ E => φ.app l (t, x)) (hH a)
  let P : Pair X (K ⊗ Δ[1]) E :=
    { base := exchange X K ≫ G
      path := exchange _ K ≫ H
      path_zero := fun l y κ => by
        refine Eq.trans ?_ (hH' (some none) l κ.2 (y, κ.1))
        exact congrArg (fun a => H.app l (κ.2, ((y, a), κ.1)))
          (eq_stdSimplex_const _ fun _ => rfl).symm
      invertible := isInvertibleEdge_exchange v H hH₁ hHinv }
  refine ⟨P, Pair.ext' (fun l x κ => hG₁ l _ (x, κ) fun _ => rfl)
    (fun l y κ => hH₁ l _ (y, κ) fun _ => rfl), fun l y κ t => ?_,
    fun j => Pair.ext' (fun l x κ => hG' j l x κ.1 κ.2)
      (fun l y κ => hH' (some (some j)) l κ.2 (y, κ.1))⟩
  refine (P.fin_app y (κ, t)).trans (Eq.trans ?_ (hH' none l t (y, κ)))
  exact congrArg (fun a => H.app l (t, ((y, a), κ))) (eq_stdSimplex_const _ fun _ => rfl).symm

end CobordismGeneral.FirstVertex
