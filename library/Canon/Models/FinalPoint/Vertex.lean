import Canon.InfinityCat.CoherentNerve
import Canon.Models.FinalPoint.HomSpace

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory EnrichedCategory EnrichedOrdinaryCategory

noncomputable section

namespace SSet

open SSet

/-- The `n`-simplex of `S` of a chain `c` of maps of Kan complexes: objects `c i`, the hom
component from `i` to `j ≥ i` constant at `c (i ≤ j)` (the hom objects for `i > j` are empty). -/
def strictOfChain {n : ℕ} (c : ComposableArrows Kan.{u} n) : kanComplexNerve.{u} _⦋n⦌ :=
  (CoherentNerve.ofNerve Kan.{u}).app (Opposite.op ⦋n⦌) c

/-- The hom component of a simplex of `S` from `i` to itself is the identity: the hom object
`ℭ(i, i)` is a point. -/
theorem map_self {n : ℕ} (A : Spc.{u} _⦋n⦌) (i) :
    A.map i i = toUnit _ ≫ eId SSet.{u} (A.obj i) := by
  ext k s
  have hs : s = (eId SSet.{u} i).app k ((toUnit (i ⟶[SSet.{u}] i)).app k s) :=
    (Canon.Models.SimplicialThickeningHoms.sHom_subsingleton_of i i
      (Canon.Models.SimplicialThickeningHoms.path_self_subsingleton _) k).elim _ _
  conv_lhs => rw [hs]
  exact congrArg (fun φ => φ.app k ((toUnit (i ⟶[SSet.{u}] i)).app k s)) (A.map_id i)

/-- `eId` transported along an equality of objects. -/
theorem eId_eqToHom {X Y : Kan.{u}} (h : X = Y) :
    eId SSet.{u} X ≫ eqToHom (by rw [h]) = eId SSet.{u} Y := by
  subst h
  exact Category.comp_id _

/-- A vertex of `S` is determined by its Kan complex. -/
theorem vertex_ext (F G : Spc.{u} _⦋0⦌) (h : F.obj ⟨⟨0⟩⟩ = G.obj ⟨⟨0⟩⟩) : F = G := by
  have hobj : ∀ X, F.obj X = G.obj X := by
    rintro ⟨⟨x⟩⟩
    obtain rfl : x = 0 := Fin.fin_one_eq_zero x
    exact h
  refine EnrichedFunctor.ext _ hobj fun X Y => ?_
  obtain ⟨⟨x⟩⟩ := X
  obtain ⟨⟨y⟩⟩ := Y
  obtain rfl : x = 0 := Fin.fin_one_eq_zero x
  obtain rfl : y = 0 := Fin.fin_one_eq_zero y
  rw [map_self, map_self, Category.assoc, eId_eqToHom h]

/-- The map `X ⟶ Δ⁰` of Kan complexes. -/
def toPtK (X : Kan.{u}) : X ⟶ ptK.{u} :=
  ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from X.obj)

/-- The edge `w ⟶ Δ⁰` of `S`: the strict simplex of the map `w ⟶ Δ⁰`. -/
def edgeToPt (w : Spc.{u} _⦋0⦌) : Spc.{u} _⦋1⦌ :=
  strictOfChain (ComposableArrows.mk₁ (toPtK (w.obj ⟨⟨0⟩⟩)))

/-- The `0`-end of `edgeToPt w` is `w`. -/
theorem edgeToPt_zero (w : Spc.{u} _⦋0⦌) :
    (yonedaEquiv.symm (edgeToPt w)).app _ (stdSimplex.obj₀Equiv.symm 0) = w :=
  vertex_ext _ _ rfl

/-- The `1`-end of `edgeToPt w` is `Δ⁰`. -/
theorem edgeToPt_one (w : Spc.{u} _⦋0⦌) :
    (yonedaEquiv.symm (edgeToPt w)).app _ (stdSimplex.obj₀Equiv.symm 1) = pt.{u} :=
  vertex_ext _ _ rfl

/-- Evaluating a curried map at a vertex `v` of `Δ¹`. -/
theorem curry_evAt {X A : SSet.{u}} (e : Δ[1] ⊗ A ⟶ X) (v : Δ[1] _⦋0⦌) :
    MonoidalClosed.curry e ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      lift (const v) (𝟙 A) ≫ e := by
  have h : MonoidalClosed.curry e ≫ lift (const v) (𝟙 _) =
      lift (const v) (𝟙 A) ≫ (Δ[1] ◁ MonoidalClosed.curry e) :=
    CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, lift_fst, whiskerLeft_fst, comp_const])
      (by simp only [Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc,
        Category.comp_id, Category.id_comp])
  rw [← Category.assoc, h, Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry]

/-- The curried edge `Δ⁰ ⟶ S^{Δ¹}` of an `1`-simplex `E`, evaluated at a vertex `v`. -/
theorem curry_edge_evAt (E : Spc.{u} _⦋1⦌) (v : Δ[1] _⦋0⦌) :
    MonoidalClosed.curry (fst _ _ ≫ yonedaEquiv.symm E : Δ[1] ⊗ Δ[0] ⟶ Spc.{u}) ≫
      lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app Spc.{u} =
        const ((yonedaEquiv.symm E).app _ v) := by
  rw [curry_evAt, lift_fst_assoc, const_comp]

/-- Two maps into a product agree with a pair of given maps. -/
theorem lift_cond {A B C D : SSet.{u}} (h : A ⟶ B) (f₁ : B ⟶ C) (f₂ : B ⟶ D) (g₁ : A ⟶ C)
    (g₂ : A ⟶ D) (h1 : h ≫ f₁ = g₁) (h2 : h ≫ f₂ = g₂) :
    h ≫ lift f₁ f₂ = 𝟙 A ≫ lift g₁ g₂ := by
  rw [Category.id_comp, comp_lift, h1, h2]

/-- H4 BUILT (data, no choice): the vertex of `Map_S(w, Δ⁰)` of the edge `w ⟶ Δ⁰`. -/
def homSpacePointVertex : HomSpacePointVertexData.{u} := fun w =>
  yonedaEquiv (X := homSpace Spc.{u} w pt.{u})
    (pullback.lift (MonoidalClosed.curry (fst _ _ ≫ yonedaEquiv.symm (edgeToPt w))) (𝟙 _)
      (lift_cond _ _ _ _ _
        ((curry_edge_evAt _ _).trans (congrArg const (edgeToPt_zero w)))
        ((curry_edge_evAt _ _).trans (congrArg const (edgeToPt_one w)))))

/-- `Δ⁰` is a final vertex of `S`. -/
theorem isHomTerminal_pt : IsHomTerminal Spc.{u} pt.{u} :=
  isHomTerminal_pt_of homSpacePointSubsingleton homSpacePointVertex

end SSet
