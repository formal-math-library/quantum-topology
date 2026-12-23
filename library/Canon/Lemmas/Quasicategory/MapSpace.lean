import Canon.AlgebraicTopology.Quasicategory.MapSpace
import Canon.Lemmas.Quasicategory.ArrowEval
import Canon.Lemmas.Quasicategory.NerveArrows
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Maps into the mapping space of two vertices of a simplicial set

A map `A ⟶ X(x, y)` is a map `Δ¹ × A ⟶ X` that is constant at `x` on `{0} × A` and constant at
`y` on `{1} × A`; in particular the vertices of `X(x, y)` are the edges of `X` from `x` to `y`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

namespace mapSpace

variable {X : SSet.{u}} {x y : X _⦋0⦌} {A : SSet.{u}}

/-- The family of arrows of `X` parametrised by a map `g : A ⟶ X(x, y)`, as a map
`Δ¹ × A ⟶ X`. -/
noncomputable def arrows (g : A ⟶ X.mapSpace x y) : Δ[1] ⊗ A ⟶ X :=
  MonoidalClosed.uncurry (g ≫ pullback.fst _ _)

/-- The arrows of a map into `X(x, y)` start at `x`. -/
theorem lift_const_zero_comp_arrows (g : A ⟶ X.mapSpace x y) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ arrows g = const x := by
  have h := pullback.condition
    (f := (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X) :
      (ihom Δ[1]).obj X ⟶ X ⊗ X))
    (g := (lift (const x) (const y) : Δ[0] ⟶ X ⊗ X)) =≫ fst X X
  rw [Category.assoc, Category.assoc, lift_fst, lift_fst, comp_const] at h
  rw [arrows, ← comp_lift_const_comp_ev]
  exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) h).trans (comp_const _ _))

/-- The arrows of a map into `X(x, y)` end at `y`. -/
theorem lift_const_one_comp_arrows (g : A ⟶ X.mapSpace x y) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ arrows g = const y := by
  have h := pullback.condition
    (f := (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X) :
      (ihom Δ[1]).obj X ⟶ X ⊗ X))
    (g := (lift (const x) (const y) : Δ[0] ⟶ X ⊗ X)) =≫ snd X X
  rw [Category.assoc, Category.assoc, lift_snd, lift_snd, comp_const] at h
  rw [arrows, ← comp_lift_const_comp_ev]
  exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) h).trans (comp_const _ _))

/-- The map into the mapping space with a given family of arrows from `x` to `y`. -/
noncomputable def ofArrows (h : Δ[1] ⊗ A ⟶ X)
    (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ h = const x)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ h = const y) :
    A ⟶ X.mapSpace x y :=
  pullback.lift (MonoidalClosed.curry h) (stdSimplex.isTerminalObj₀.from A) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, curry_comp_lift_const_comp_ev, h₀,
        comp_const]
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, curry_comp_lift_const_comp_ev, h₁,
        comp_const])

/-- The family of arrows of the map `ofArrows h h₀ h₁` into the mapping space is `h`. -/
@[simp]
theorem arrows_ofArrows (h : Δ[1] ⊗ A ⟶ X) (h₀ h₁) :
    arrows (ofArrows (x := x) (y := y) h h₀ h₁) = h :=
  (congrArg MonoidalClosed.uncurry (pullback.lift_fst _ _ _)).trans
    (MonoidalClosed.uncurry_curry h)

/-- A map into the mapping space is determined by its family of arrows. -/
theorem hom_ext {g g' : A ⟶ X.mapSpace x y} (h : arrows g = arrows g') : g = g' :=
  pullback.hom_ext (MonoidalClosed.uncurry_injective h) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Maps `A ⟶ X(x, y)` correspond to maps `Δ¹ × A ⟶ X` that are constant at `x` on `{0} × A`
and constant at `y` on `{1} × A`. -/
theorem existsUnique_arrows_eq (h : Δ[1] ⊗ A ⟶ X)
    (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ h = const x)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ h = const y) :
    ∃! g : A ⟶ X.mapSpace x y, arrows g = h :=
  ⟨ofArrows h h₀ h₁, arrows_ofArrows h h₀ h₁, fun _ hg =>
    hom_ext (hg.trans (arrows_ofArrows h h₀ h₁).symm)⟩

/-- The edge of `X` from `x` to `y` that a vertex of the mapping space `X(x, y)` names. -/
noncomputable def edge (g : Δ[0] ⟶ X.mapSpace x y) : X.Edge x y :=
  Edge.mk (yonedaEquiv (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ arrows g))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← Category.assoc,
        const_comp_lift_id_from, lift_const_zero_comp_arrows, yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc,
        const_comp_lift_id_from, lift_const_one_comp_arrows, yonedaEquiv_const])

/-- The vertices of the mapping space `X(x, y)` are the edges of `X` from `x` to `y`. -/
theorem edge_bijective : Function.Bijective (edge (X := X) (x := x) (y := y)) := by
  refine ⟨fun g g' h => ?_, fun e => ?_⟩
  · refine hom_ext ?_
    have h' : lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ arrows g =
        lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ arrows g' :=
      yonedaEquiv.injective (congrArg Edge.edge h)
    rw [← Category.id_comp (arrows g), ← Category.id_comp (arrows g'), ← fst_comp_lift_id_from,
      Category.assoc, Category.assoc, h']
  · have e₀ : (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ yonedaEquiv.symm e.edge =
        const x := by
      apply yonedaEquiv.injective
      rw [← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        yonedaEquiv_const, e.src_eq]
    have e₁ : (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ yonedaEquiv.symm e.edge =
        const y := by
      apply yonedaEquiv.injective
      rw [← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        yonedaEquiv_const, e.tgt_eq]
    refine ⟨ofArrows (fst _ _ ≫ yonedaEquiv.symm e.edge) ?_ ?_, ?_⟩
    · rw [← Category.assoc, lift_fst, e₀]
    · rw [← Category.assoc, lift_fst, e₁]
    · refine Edge.ext ?_
      change yonedaEquiv (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
        arrows (ofArrows _ _ _)) = e.edge
      rw [arrows_ofArrows, ← Category.assoc, lift_fst, Category.id_comp,
        Equiv.apply_symm_apply]

/-- The family of arrows of a composite `B ⟶ A ⟶ X(x, y)`. -/
theorem arrows_comp {B : SSet.{u}} (k : B ⟶ A) (g : A ⟶ X.mapSpace x y) :
    arrows (k ≫ g) = (Δ[1] ◁ k) ≫ arrows g :=
  (congrArg MonoidalClosed.uncurry (Category.assoc k g _)).trans
    (MonoidalClosed.uncurry_natural_left _ _)

/-! ### Standard simplices -/

section StdSimplex

variable {n : ℕ} {a b : Fin (n + 1)}

/-- For vertices `a ≤ b` of the standard simplex `Δⁿ`, the mapping space from `a` to `b` is a
point. -/
noncomputable def isTerminalStdSimplex (hab : a ≤ b) :
    IsTerminal ((Δ[n] : SSet.{u}).mapSpace (stdSimplex.obj₀Equiv.symm a)
      (stdSimplex.obj₀Equiv.symm b)) :=
  IsTerminal.ofUniqueHom
    (fun A => ofArrows (fst Δ[1] A ≫ yonedaEquiv.symm (stdSimplex.edge n a b hab))
      (by rw [← Category.assoc, lift_fst, stdSimplex.const_zero_comp_edge])
      (by rw [← Category.assoc, lift_fst, stdSimplex.const_one_comp_edge]))
    (fun A g => hom_ext (stdSimplex.hom_ext_of_ends
      (by rw [lift_const_zero_comp_arrows, lift_const_zero_comp_arrows])
      (by rw [lift_const_one_comp_arrows, lift_const_one_comp_arrows])))

/-- For vertices `a` and `b` of the standard simplex `Δⁿ` with `a ≤ b` false, the mapping space
from `a` to `b` is empty. -/
theorem isEmpty_hom_stdSimplex (hab : ¬ a ≤ b) (m : ℕ) :
    IsEmpty ((Δ[m] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}).mapSpace (stdSimplex.obj₀Equiv.symm a)
      (stdSimplex.obj₀Equiv.symm b)) := by
  refine ⟨fun g => hab ?_⟩
  let g₀ := (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[m]) ≫ g
  exact stdSimplex.le_of_comp_ev (g₀ ≫ pullback.fst _ _)
    ((comp_lift_const_comp_ev _ _).trans (lift_const_zero_comp_arrows g₀))
    ((comp_lift_const_comp_ev _ _).trans (lift_const_one_comp_arrows g₀))

end StdSimplex

/-! ### Nerves of categories -/

section Nerve

variable {C : Type u} [Category.{u} C]

/-- In the nerve of a category, each morphism `f : x ⟶ y` is the edge of exactly one vertex of
the mapping space from `x` to `y`. -/
theorem nerve_existsUnique_edge_eq {x y : C} (f : x ⟶ y) :
    ∃! g : Δ[0] ⟶ (nerve C).mapSpace (nerveEquiv.symm x) (nerveEquiv.symm y),
      edge g = nerve.edgeMk f :=
  edge_bijective.existsUnique _

/-- In the nerve of a category, every simplex of a mapping space is constant: it factors
through each of its vertices. -/
theorem nerve_eq_from_comp {n : ℕ} {x y : (nerve C) _⦋0⦌}
    (g : (Δ[n] : SSet.{u}) ⟶ (nerve C).mapSpace x y) (v : (Δ[n] : SSet.{u}) _⦋0⦌) :
    g = stdSimplex.isTerminalObj₀.from Δ[n] ≫ (const v : Δ[0] ⟶ Δ[n]) ≫ g := by
  refine hom_ext ?_
  have h := nerve.whiskerLeft_const_comp_of_ends (arrows g) (lift_const_zero_comp_arrows g)
    (lift_const_one_comp_arrows g) v
  rw [← Category.assoc, arrows_comp, comp_const, h]

end Nerve

end mapSpace

end SSet
