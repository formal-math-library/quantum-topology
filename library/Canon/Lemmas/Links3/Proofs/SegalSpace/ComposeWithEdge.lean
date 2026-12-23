import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.Links3.Proofs.SegalSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.StrictSegal
import Canon.Published3.SegalSpace.Composition

/-!
# Composition with an edge of a simplicial space

In a fibrant Segal space the proofs compose with an edge `f` from `x` to `y` by a map from the space
of edges out of `y` to the space of edges out of `x`.  Its values are results of official
compositions, and up to homotopy there are no others.

## Main results

* `Published3.Links.ComposeWithEdge.nonempty_composition_iff`: compositions are triangles.
* `Published3.Links.ComposeWithEdge.nonempty_composition_compose`: the values are results of
  compositions.
* `Published3.Links.ComposeWithEdge.isHomotopic_compose`: they are unique up to homotopy.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open Canon (IsHomotopic)

namespace Published3.Links.ComposeWithEdge

variable {X : Canon.SimplicialSpace.{u}}

/-- A simplex with given vertices is a chain through them. -/
theorem mem_level {a : ℕ} {v : Fin (a + 1) → (X _⦋0⦌) _⦋0⦌} {s : (X _⦋a⦌) _⦋0⦌}
    (h : ∀ i, (X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op).app _ s = v i) :
    s ∈ (SegalSpace.chainSpace.level (ofSimplicial.obj X) v (op (zeroIndex 0))).obj (op ⦋0⦌) :=
  (SegalSpace.mem_level_zero_iff (X := ofSimplicial.obj X) _ _ _).2 fun i =>
    (h i).trans (MappingSpace.objectImage_ofSimplicial X (v i) _).symm

/-- The vertices of an edge are its faces. -/
theorem map_const_edge (e : (X _⦋1⦌) _⦋0⦌) :
    (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app _ e = (X.face₁ 1).app _ e ∧
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app _ e = (X.face₁ 0).app _ e := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide]
  exact ⟨rfl, rfl⟩

variable {x y z : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌}

/-- An edge from `x` to `y` as an arrow. -/
def arrow (e : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌) (hx : e ≫ X.face₁ 1 = x) (hy : e ≫ X.face₁ 0 = y) :
    (SegalSpace.mappingSpace (ofSimplicial.obj X) (SSet.yonedaEquiv x) (SSet.yonedaEquiv y)).Obj :=
  ⟨SSet.yonedaEquiv e, mem_level (v := ![SSet.yonedaEquiv x, SSet.yonedaEquiv y])
    (Fin.forall_fin_two.2 ⟨(map_const_edge _).1.trans (hx ▸ (SSet.yonedaEquiv_comp e _).symm),
      (map_const_edge _).2.trans (hy ▸ (SSet.yonedaEquiv_comp e _).symm)⟩)⟩

/-- **Compositions** are triangles with given sides. -/
theorem nonempty_composition_iff {f g h : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌}
    {hfx : f ≫ X.face₁ 1 = x} {hfy : f ≫ X.face₁ 0 = y} {hgy : g ≫ X.face₁ 1 = y}
    {hgz : g ≫ X.face₁ 0 = z} {hhx : h ≫ X.face₁ 1 = x} {hhz : h ≫ X.face₁ 0 = z} :
    Nonempty (SegalSpace.Composition (arrow f hfx hfy) (arrow g hgy hgz) (arrow h hhx hhz)) ↔
      ∃ t : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌,
        t ≫ X.face₂ 2 = f ∧ t ≫ X.face₂ 0 = g ∧ t ≫ X.face₂ 1 = h := by
  have hface : ∀ (t : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌) (i : Fin 3) (e : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌),
      t ≫ X.face₂ i = e ↔
        (X.face₂ i).app _ (SSet.yonedaEquiv t) = SSet.yonedaEquiv e := fun t i e => by
    rw [← SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨k, hf, hg, hh⟩
    obtain ⟨t, ht⟩ : ∃ t : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌, SSet.yonedaEquiv t = k.1 :=
      SSet.yonedaEquiv.surjective _
    refine ⟨t, (hface _ _ _).2 ?_, (hface _ _ _).2 ?_, (hface _ _ _).2 ?_⟩ <;> rw [ht]
    exacts [congrArg Subtype.val hf, congrArg Subtype.val hg, congrArg Subtype.val hh]
  · rintro ⟨t, hf, hg, hh⟩
    have key : ∀ (i : Fin 3) (j : Fin 2) (l : Fin 3), SimplexCategory.const ⦋0⦌ ⦋2⦌ l =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.δ i →
        (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ l).op).app (op ⦋0⦌) (SSet.yonedaEquiv t) =
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app _
            ((X.face₂ i).app _ (SSet.yonedaEquiv t)) := by
      intro i j l hl
      rw [hl, op_comp, X.map_comp]
      rfl
    rw [hface] at hf hg hh
    refine ⟨⟨⟨SSet.yonedaEquiv t, mem_level
      (v := ![SSet.yonedaEquiv x, SSet.yonedaEquiv y, SSet.yonedaEquiv z]) fun i => ?_⟩,
      Subtype.ext hf, Subtype.ext hg, Subtype.ext hh⟩⟩
    fin_cases i
    · refine (key 2 0 0 (by decide)).trans ((map_const_edge _).1.trans ?_)
      rw [hf, ← SSet.yonedaEquiv_comp, hfx]
      rfl
    · refine (key 2 1 1 (by decide)).trans ((map_const_edge _).2.trans ?_)
      rw [hf, ← SSet.yonedaEquiv_comp, hfy]
      rfl
    · refine (key 0 1 2 (by decide)).trans ((map_const_edge _).2.trans ?_)
      rw [hg, ← SSet.yonedaEquiv_comp, hgz]
      rfl

variable (hX : X.IsStrictSegal) {f : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌} (hx : f ≫ X.face₁ 1 = x)
  (hy : f ≫ X.face₁ 0 = y)

/-- The edge of a point of the space of edges out of `x` begins at `x`. -/
theorem fst_face (g : (Δ[0] : SSet.{u}) ⟶ X.edgesFrom x) :
    (g ≫ pullback.fst _ _) ≫ X.face₁ 1 = x := by
  rw [Category.assoc, pullback.condition, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (g ≫ pullback.snd _ _) (𝟙 _), Category.id_comp]

/-- The triangle on `f` of an edge out of `y`. -/
theorem exists_triangle (g : (Δ[0] : SSet.{u}) ⟶ X.edgesFrom y) :
    ∃ t : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌, t ≫ X.face₂ 2 = f ∧ t ≫ X.face₂ 0 = g ≫ pullback.fst _ _ ∧
      t ≫ X.face₂ 1 = (g ≫ hX.compose hy hx) ≫ pullback.fst _ _ := by
  have hs := (hX.exists_trianglesSection hy).choose_spec
  refine ⟨g ≫ (hX.exists_trianglesSection hy).choose ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ pullback.snd _ _) (𝟙 _), Category.id_comp]
  · have := g ≫= hs =≫ pullback.fst _ _
    simpa [Canon.SimplicialSpace.trianglesSecond, pullback.lift_fst] using this
  · simp [Canon.SimplicialSpace.IsStrictSegal.compose, Canon.SimplicialSpace.trianglesLong,
      pullback.lift_fst]

/-- Composition with `f` keeps the end of an edge. -/
theorem compose_face (g : (Δ[0] : SSet.{u}) ⟶ X.edgesFrom y) :
    ((g ≫ hX.compose hy hx) ≫ pullback.fst _ _) ≫ X.face₁ 0 =
      (g ≫ pullback.fst _ _) ≫ X.face₁ 0 := by
  obtain ⟨t, -, hg, hh⟩ := exists_triangle hX hx hy g
  rw [← hg, ← hh, Category.assoc, Category.assoc, Canon.SimplicialSpace.δ_one_δ_zero]

/-- **Composition with an edge.**  The value at an edge `g` is the result of a composition of `f`
and `g`. -/
theorem nonempty_composition_compose (g : (Δ[0] : SSet.{u}) ⟶ X.edgesFrom y) :
    Nonempty (SegalSpace.Composition (arrow f hx hy) (arrow (g ≫ pullback.fst _ _) (fst_face g) rfl)
      (arrow ((g ≫ hX.compose hy hx) ≫ pullback.fst _ _) (fst_face _)
        (compose_face hX hx hy g))) :=
  nonempty_composition_iff.2 (exists_triangle hX hx hy g)

/-- The result of any composition of `f` and `g` is homotopic to this value. -/
theorem isHomotopic_compose {g : (Δ[0] : SSet.{u}) ⟶ X.edgesFrom y}
    {h : (Δ[0] : SSet.{u}) ⟶ X.edgesFrom x} (hz : (g ≫ pullback.fst _ _) ≫ X.face₁ 0 = z)
    (hz' : (h ≫ pullback.fst _ _) ≫ X.face₁ 0 = z)
    (k : SegalSpace.Composition (arrow f hx hy) (arrow (g ≫ pullback.fst _ _) (fst_face g) hz)
      (arrow (h ≫ pullback.fst _ _) (fst_face h) hz')) :
    IsHomotopic h (g ≫ hX.compose hy hx) := by
  obtain ⟨t, hf, hg, hh⟩ := nonempty_composition_iff.1 ⟨k⟩
  let T : (Δ[0] : SSet.{u}) ⟶ Canon.SimplicialSpace.trianglesOn f :=
    pullback.lift t (𝟙 _) (by simpa using hf)
  have h0 : T ≫ Canon.SimplicialSpace.trianglesLong hx = h := pullback.hom_ext
    (by simpa [T, Canon.SimplicialSpace.trianglesLong, pullback.lift_fst, pullback.lift_fst_assoc]
      using hh) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h1 : T ≫ Canon.SimplicialSpace.trianglesSecond hy = g := pullback.hom_ext
    (by simpa [T, Canon.SimplicialSpace.trianglesSecond, pullback.lift_fst,
      pullback.lift_fst_assoc] using hg) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have := (hX.isHomotopic_trianglesLong hy hx).precomp T
  rwa [← Category.assoc, h0, h1] at this

end Published3.Links.ComposeWithEdge
