import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.ConstantSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FibrationBaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-!
# Finite products of Segal spaces and spaces determined by their vertices

A finite product of Segal spaces is a Segal space. So is a simplicial space whose level at `[m]` is
the power of a Kan complex over the vertices of `[m]`, its Segal squares being fibre products along
a projection.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

/-- The levels of a product of simplicial spaces with Kan levels are Kan complexes. -/
theorem kanComplex_pi_obj {I : Type} {F : I → SimplicialSpace.{u}}
    (hF : ∀ β a, SSet.KanComplex ((F β).obj a)) (a : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((∏ᶜ F).obj a) := by
  have := kanComplex_pi fun β ↦ hF β a
  exact isFibrant_of_fibration (piObjIso F a).hom

/-- A finite product of Segal spaces is a Segal space. -/
theorem isSegalSpace_pi {n : ℕ} {F : Fin n → SimplicialSpace.{u}}
    (hF : ∀ β, (F β).IsSegalSpace) : (∏ᶜ F).IsSegalSpace := by
  let T : SimplicialSpace.{u} := (Functor.const SimplexCategoryᵒᵖ).obj Δ[0]
  let toT : ∀ S : SimplicialSpace.{u}, S ⟶ T := fun S ↦
    { app := fun a ↦ SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hT : ∀ {S : SimplicialSpace.{u}} (f g : S ⟶ T), f = g := fun f g ↦
    NatTrans.ext (funext fun a ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have sT : T.IsSegalSpace := (isCompleteSegalSpace_const _ kanComplex_point).toIsSegalSpace
  induction n with
  | zero =>
    let e : T ≅ ∏ᶜ F :=
      { hom := Pi.lift fun β ↦ β.elim0
        inv := toT _
        hom_inv_id := hT _ _
        inv_hom_id := Pi.hom_ext _ _ fun β ↦ β.elim0 }
    exact sT.of_levelwise (F := e.hom) (fun a ↦ IsWeakEquivalence.of_isIso (e.app a).hom)
      (kanComplex_pi_obj fun β ↦ β.elim0)
  | succ n ih =>
    have sq : IsPullback (Pi.π F (Fin.last n)) (Pi.lift fun i : Fin n ↦ Pi.π F i.castSucc)
        (toT (F (Fin.last n))) (toT _) := by
      refine IsPullback.of_isLimit' ⟨hT _ _⟩ (PullbackCone.IsLimit.mk _
        (fun s ↦ Pi.lift (Fin.lastCases s.fst fun i ↦ s.snd ≫ Pi.π _ i)) (fun s ↦ ?_) (fun s ↦ ?_)
        fun s m h₁ h₂ ↦ ?_)
      · rw [Pi.lift_π, Fin.lastCases_last]
      · refine Pi.hom_ext _ _ fun i ↦ ?_
        rw [Category.assoc, Pi.lift_π, Pi.lift_π, Fin.lastCases_castSucc]
      · refine Pi.hom_ext _ _ fun i ↦ ?_
        induction i using Fin.lastCases with
        | last => rw [Pi.lift_π, Fin.lastCases_last, h₁]
        | cast i => rw [Pi.lift_π, Fin.lastCases_castSucc, ← h₂, Category.assoc, Pi.lift_π]
    refine IsSegalSpace.of_isPullback_fibration sq (fun a ↦ ?_) (hF _) (ih fun i ↦ hF _) sT
    have := (hF (Fin.last n)).isKan a
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    have : Fibration ((toT (F (Fin.last n))).app a) := by
      rw [show (toT (F (Fin.last n))).app a =
        terminal.from _ ≫ inv (terminal.from (Δ[0] : SSet.{u})) from
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
      infer_instance
    exact this

/-- A simplicial space whose level at every ordinal is the power of a Kan complex over the
vertices of the ordinal is a Segal space. -/
theorem isSegalSpace_of_isIso_vertices {S : SimplicialSpace.{u}}
    (h₀ : SSet.KanComplex (S.obj (op ⦋0⦌)))
    (hS : ∀ a : SimplexCategory, IsIso
      (Pi.lift fun j : Fin (a.len + 1) ↦ S.map (SimplexCategory.const ⦋0⦌ a j).op)) :
    S.IsSegalSpace := by
  let v (a : SimplexCategory) (j : Fin (a.len + 1)) : S.obj (op a) ⟶ S.obj (op ⦋0⦌) :=
    S.map (SimplexCategory.const ⦋0⦌ a j).op
  have ext : ∀ (a : SimplexCategory) {T : SSet.{u}} {u w : T ⟶ S.obj (op a)},
      (∀ j, u ≫ v a j = w ≫ v a j) → u = w := fun a T u w h ↦ by
    have := hS a
    exact (cancel_mono (Pi.lift (v a))).1 (Pi.hom_ext _ _ fun j ↦ by
      simp only [Category.assoc, Pi.lift_π]; exact h j)
  have hK : ∀ a, SSet.KanComplex (S.obj a) := fun a ↦ by
    have := hS a.unop
    have := kanComplex_pi fun _ : Fin (a.unop.len + 1) ↦ h₀
    exact isFibrant_of_fibration (Pi.lift (v a.unop))
  refine ⟨hK, fun m l ↦ ?_⟩
  have := hK
  have map_v : ∀ {a b : SimplexCategory} (f : a ⟶ b) (j : Fin (a.len + 1)),
      S.map f.op ≫ v a j = v b (f.toOrderHom j) := fun f j ↦ by
    rw [← S.map_comp, ← op_comp, SimplexCategory.const_comp]
  have hfib : Fibration (v ⦋m⦌ (Fin.last m)) := by
    have := hS ⦋m⦌
    have := isIso_piSucc fun _ : Fin (m + 1) ↦ S.obj (op ⦋0⦌)
    have := kanComplex_pi fun _ : Fin m ↦ h₀
    have := fibration_fst_of_kanComplex (S.obj (op ⦋0⦌)) (∏ᶜ fun _ : Fin m ↦ S.obj (op ⦋0⦌))
    rw [show v ⦋m⦌ (Fin.last m) = Pi.lift (v ⦋m⦌) ≫
      CartesianMonoidalCategory.lift (Pi.π (fun _ : Fin (m + 1) ↦ S.obj (op ⦋0⦌)) (Fin.last m))
        (Pi.lift fun i : Fin m ↦ Pi.π (fun _ : Fin (m + 1) ↦ S.obj (op ⦋0⦌)) i.castSucc) ≫
      CartesianMonoidalCategory.fst _ _ by rw [CartesianMonoidalCategory.lift_fst, Pi.lift_π]]
    infer_instance
  have hsplit : ∀ j : Fin (m + l + 1),
      (∃ i : Fin (m + 1), (frontIncl m l).toOrderHom i = j) ∨
        ∃ i : Fin (l + 1), (backIncl m l).toOrderHom i = j := fun j ↦ by
    by_cases h : (j : ℕ) ≤ m
    · exact .inl ⟨⟨j, by omega⟩, rfl⟩
    · exact .inr ⟨⟨j - m, by omega⟩, Fin.ext (show m + ((j : ℕ) - m) = j by omega)⟩
  have hv : ∀ {a : SimplexCategory} {j j' : Fin (a.len + 1)}, (j : ℕ) = (j' : ℕ) →
      v a j = v a j' := fun h ↦ congrArg (v _) (Fin.ext h)
  have hlast : ∀ i : Fin (l + 1), m + (i : ℕ) ≤ m → i = 0 := fun i h ↦
    Fin.ext (show (i : ℕ) = 0 by omega)
  have pb : IsPullback (S.map (frontIncl m l).op) (S.map (backIncl m l).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op) := by
    have := hS ⦋m + l⦌
    let c (s : PullbackCone (v ⦋m⦌ (Fin.last m)) (v ⦋l⦌ 0)) (j : Fin (m + l + 1)) :
        s.pt ⟶ S.obj (op ⦋0⦌) :=
      if h : (j : ℕ) ≤ m then s.fst ≫ v ⦋m⦌ (⟨j, Nat.lt_succ_of_le h⟩ : Fin (m + 1))
      else s.snd ≫ v ⦋l⦌ (⟨(j : ℕ) - m, by omega⟩ : Fin (l + 1))
    have hc₁ : ∀ s (i : Fin (m + 1)),
        c s ((frontIncl m l).toOrderHom i) = s.fst ≫ v ⦋m⦌ i := fun s i ↦
      dif_pos (Nat.lt_succ_iff.1 i.isLt)
    have hc₂ : ∀ s (i : Fin (l + 1)),
        c s ((backIncl m l).toOrderHom i) = s.snd ≫ v ⦋l⦌ i := fun s i ↦ by
      by_cases h : m + (i : ℕ) ≤ m
      · obtain rfl := hlast i h
        exact (dif_pos h).trans ((congrArg (s.fst ≫ ·) (hv (show m + 0 = m from rfl))).trans
          s.condition)
      · exact (dif_neg h).trans (congrArg (s.snd ≫ ·) (hv (show m + (i : ℕ) - m = i by omega)))
    have hc : ∀ s j, (Pi.lift (c s) ≫ inv (Pi.lift (v ⦋m + l⦌))) ≫ v ⦋m + l⦌ j = c s j :=
      fun s j ↦ by
        rw [Category.assoc, ← Pi.lift_π (v ⦋m + l⦌) j, IsIso.inv_hom_id_assoc, Pi.lift_π]
    refine IsPullback.of_isLimit' ⟨S.map_frontIncl_last m l⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ Pi.lift (c s) ≫ inv (Pi.lift (v ⦋m + l⦌))) (fun s ↦ ?_) (fun s ↦ ?_)
      fun s q h₁ h₂ ↦ ?_)
    · refine ext ⦋m⦌ fun i ↦ ?_
      rw [Category.assoc, map_v, hc]
      exact hc₁ s i
    · refine ext ⦋l⦌ fun i ↦ ?_
      rw [Category.assoc, map_v, hc]
      exact hc₂ s i
    · refine ext ⦋m + l⦌ fun j ↦ ?_
      rw [hc]
      rcases hsplit j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [← map_v, ← Category.assoc, h₁]
        exact (hc₁ s i).symm
      · rw [← map_v, ← Category.assoc, h₂]
        exact (hc₂ s i).symm
  refine isHomotopyPullback_of_lift _ pb ?_
  rw [show pb.lift (S.map (frontIncl m l).op) (S.map (backIncl m l).op) pb.w = 𝟙 _ from
    pb.hom_ext (by simp) (by simp)]
  exact IsWeakEquivalence.id _

end Canon.SimplicialSpace
