import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Models.SimplicialThickeningHoms

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory

noncomputable section

namespace SSet

open SSet

/-- The simplicial category of Kan complexes (the objects of `S`). -/
abbrev Kan : Type (u + 1) :=
  ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})

/-- `S = N_Δ(Kan)`, the library's `SSet.infinityCategoryOfSpaces`. -/
abbrev Spc : SSet.{u + 1} := infinityCategoryOfSpaces.{u}

/-- The vertex `Δ⁰` of `S`: the library's `SSet.kanComplexNerve.point` (same simplicial set). -/
abbrev pt : Spc.{u} _⦋0⦌ := kanComplexNerve.point.{u}

/-- The Kan complex `Δ⁰`, the object of `pt`. -/
abbrev ptK : Kan.{u} := pt.{u}.obj ⟨⟨0⟩⟩

/-- The initial segment `[k] ⟶ [m]`, `i ↦ i`. -/
def initSeg {k m : ℕ} (h : k ≤ m) : ⦋k⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom ⟨Fin.castLE (by omega), fun _ _ hab => hab⟩

/-- `Δ⁰` has at most one simplex in each degree. -/
theorem _root_.FinalPoint.stdSimplex_zero_subsingleton (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj n) :=
  ⟨fun _ _ => yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- H1: every mapping space `Map(X, Δ⁰)` of `Kan` has at most one simplex in each degree. -/
theorem sHom_ptK_subsingleton (X : Kan.{u}) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((sHom X ptK.{u}).obj n) :=
  ⟨fun _ _ => Functor.functorHom_ext fun _ _ => by
    ext y
    exact (FinalPoint.stdSimplex_zero_subsingleton _).elim _ _⟩

/-- Two maps into `Map(X, Y)` agree when `Y = Δ⁰`. -/
theorem hom_ext_of_eq_ptK {A : SSet.{u}} {X Y : Kan.{u}} (hY : Y = ptK.{u})
    (f g : A ⟶ sHom X Y) : f = g := by
  subst hY
  ext n a
  exact (sHom_ptK_subsingleton X n).elim _ _

/-- Two maps out of the hom object `ℭ(i, j)` of a thickening agree when `j < i` (it is empty). -/
theorem hom_ext_of_lt {J : Type u} [LinearOrder J] {B : SSet.{u}} (i j : SimplicialThickening J)
    (h : j.as < i.as) (f g : (sHom i j : SSet.{u}) ⟶ B) : f = g := by
  ext n a
  exact ((Canon.Models.SimplicialThickeningHoms.sHom_isEmpty i j h n).false a).elim

/-- Equal enriched functors have equal hom components, up to the equality of objects. -/
theorem EnrichedFunctor.map_eqToHom_of_eq {C D : Type*} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] {F G : EnrichedFunctor SSet.{u} C D} (h : F = G) (X Y : C) :
    F.map X Y ≫ eqToHom (by rw [h]) = G.map X Y := by
  subst h
  exact Category.comp_id _

/-- The pullback of a path along an order-reflecting monotone map: a path from `a` to `b`. -/
def pathComap {J K : Type u} [LinearOrder J] [LinearOrder K] (f : J →o K)
    (hf : ∀ a b, f a ≤ f b → a ≤ b) {a b : J} (p : SimplicialThickening.Path (f a) (f b)) :
    SimplicialThickening.Path a b where
  I := f ⁻¹' p.I
  left := p.left
  right := p.right
  left_le _ hk := hf _ _ (p.left_le _ hk)
  le_right _ hk := hf _ _ (p.le_right _ hk)

/-- Pulling back paths along an order-reflecting monotone map, as a functor. -/
def pathComapFunctor {J K : Type u} [LinearOrder J] [LinearOrder K] (f : J →o K)
    (hf : ∀ a b, f a ≤ f b → a ≤ b) (a b : SimplicialThickening J) :
    (SimplicialThickening.mk (f a.as) ⟶ SimplicialThickening.mk (f b.as)) ⥤ (a ⟶ b) where
  obj := pathComap f hf
  map φ := InducedCategory.homMk (homOfLE (Set.preimage_mono φ.hom.1.1))

/-- Pulling back, then pushing forward, is the identity on paths from `f a` to `f b` when
`[f a, f b]` lies in the image of `f`. -/
theorem pathComapFunctor_comp_functorMap {J K : Type u} [LinearOrder J] [LinearOrder K]
    (f : J →o K) (hf : ∀ a b, f a ≤ f b → a ≤ b) (a b : SimplicialThickening J)
    (hr : ∀ k, f a.as ≤ k → k ≤ f b.as → k ∈ Set.range f) :
    pathComapFunctor f hf a b ⋙ SimplicialThickening.functorMap f a b = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun p => SimplicialThickening.Path.ext
    (Set.image_preimage_eq_of_subset fun k hk => hr k (p.left_le k hk) (p.le_right k hk)))
    (fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _))

/-- The map of hom objects of the thickening functor of `f` is an epimorphism when `f` reflects
the order and `[f a, f b]` lies in the image of `f`: it has a section. -/
theorem epi_functor_map {J K : Type u} [LinearOrder J] [LinearOrder K]
    (f : J →o K) (hf : ∀ a b, f a ≤ f b → a ≤ b) (a b : SimplicialThickening J)
    (hr : ∀ k, f a.as ≤ k → k ≤ f b.as → k ∈ Set.range f) :
    Epi ((SimplicialThickening.functor f).map a b) := by
  have hs : nerveMap (pathComapFunctor f hf a b) ≫ (SimplicialThickening.functor f).map a b =
      𝟙 _ := by
    change nerveMap (pathComapFunctor f hf a b ⋙ SimplicialThickening.functorMap f a b) = _
    rw [pathComapFunctor_comp_functorMap f hf a b hr]
    rfl
  refine ⟨fun g h e => ?_⟩
  have e' := congrArg (nerveMap (pathComapFunctor f hf a b) ≫ ·) e
  rw [← Category.assoc, ← Category.assoc, hs] at e'
  exact (Category.id_comp g).symm.trans (e'.trans (Category.id_comp h))

/-- The `m`-simplex of `S` at a simplex `q = (s, e)` of `Δ¹ ⊗ Δⁿ`, read off an `n`-simplex `a`
of `Map_S(x, y)`: the uncurried map `Δ¹ ⊗ Δⁿ ⟶ S` of `a`, evaluated at `q`. -/
def uncurryVal {x y : Spc.{u} _⦋0⦌} {n : ℕ} (a : (homSpace Spc.{u} x y) _⦋n⦌) {m : ℕ}
    (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) : Spc.{u} _⦋m⦌ :=
  (MonoidalClosed.uncurry (yonedaEquiv.symm a ≫ pullback.fst _ _)).app _ q

/-- The `Δ¹`-coordinate of a simplex `q = (s, e)` of `Δ¹ ⊗ Δⁿ` at the vertex `j`: `s j ∈ {0, 1}`. -/
def sVal {n m : ℕ} (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) (j : Fin (m + 1)) : Fin 2 :=
  (stdSimplex.objEquiv q.1).toOrderHom j

/-- The constant map `[k] ⟶ [0]`. -/
def toPt (k : ℕ) : ⦋k⦌ ⟶ ⦋0⦌ :=
  SimplexCategory.const _ _ 0

end SSet
