/-
Edges between images under a homotopy monomorphism.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.HomotopyMonomorphism
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Edges between images under a homotopy monomorphism

An edge between two images under a homotopy monomorphism of Kan complexes is homotopic to the image
of an edge.

## Main results

* `Supplements.exists_edge_of_diag`: the edge upstairs.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge SSet
open CartesianMonoidalCategory (fst)

noncomputable section

namespace Supplements

variable {A B X Y : SSet.{u}}

/-- Two sides of a square of a quasicategory are homotopic if the other two are constant. -/
theorem nonempty_compStruct_of_square [Quasicategory B] (G : X ⊗ Y ⟶ B) (s : X _⦋1⦌) (t : Y _⦋1⦌)
    {a b : B _⦋0⦌} {f e : Edge a b} (hf : G.app _ (s, Y.σ 0 (Y.δ 1 t)) = f.edge)
    (he : G.app _ (X.σ 0 (X.δ 1 s), t) = e.edge) (hs : G.app _ (s, Y.σ 0 (Y.δ 0 t)) = B.σ 0 b)
    (ht : G.app _ (X.σ 0 (X.δ 0 s), t) = B.σ 0 b) : Nonempty (Edge.CompStruct e (Edge.id _) f) := by
  have := quasicategory₂_truncation (E := B)
  have hδ : ∀ {n : ℕ} (i : Fin (n + 2)) (p : X _⦋n + 1⦌) (q : Y _⦋n + 1⦌),
      B.δ i (G.app _ (p, q)) = G.app _ (X.δ i p, Y.δ i q) := fun i p q =>
    (δ_naturality_apply G i (p, q)).symm
  have h₁ : ∀ {Z : SSet.{u}} (z : Z _⦋1⦌), Z.δ 2 (Z.σ 1 z) = z ∧
      Z.δ 0 (Z.σ 1 z) = Z.σ 0 (Z.δ 0 z) ∧ Z.δ 1 (Z.σ 1 z) = z := fun z =>
    ⟨δ_comp_σ_succ_apply 1 z, δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl z,
      δ_comp_σ_self_apply 1 z⟩
  have h₀ : ∀ {Z : SSet.{u}} (z : Z _⦋1⦌), Z.δ 2 (Z.σ 0 z) = Z.σ 0 (Z.δ 1 z) ∧
      Z.δ 0 (Z.σ 0 z) = z ∧ Z.δ 1 (Z.σ 0 z) = z := fun z =>
    ⟨δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) z, δ_comp_σ_self_apply 0 z,
      δ_comp_σ_succ_apply 0 z⟩
  let d : Edge a b := Edge.mk (G.app _ (s, t))
    (by
      rw [hδ, ← f.src_eq, ← hf, hδ]
      exact congrArg (fun y => G.app _ (X.δ 1 s, y)) (δ_comp_σ_succ_apply 0 _).symm)
    (by
      rw [hδ, ← δ_comp_σ_self_apply 0 b, ← hs]
      exact Eq.trans (congrArg (fun y => G.app _ (X.δ 0 s, y)) (δ_comp_σ_self_apply 0 _).symm)
        (hδ 0 _ _).symm)
  have c₁ : Edge.CompStruct f (Edge.id _) d := Edge.CompStruct.mk
    (G.app (op ⦋2⦌) (X.σ 1 s, Y.σ 0 t)) (by rw [hδ, (h₁ s).1, (h₀ t).1, hf])
      (by rw [hδ, (h₁ s).2.1, (h₀ t).2.1, ht]; rfl) (by rw [hδ, (h₁ s).2.2, (h₀ t).2.2]; rfl)
  have c₂ : Edge.CompStruct e (Edge.id _) d := Edge.CompStruct.mk
    (G.app (op ⦋2⦌) (X.σ 0 s, Y.σ 1 t)) (by rw [hδ, (h₀ s).1, (h₁ t).1, he])
      (by rw [hδ, (h₀ s).2.1, (h₁ t).2.1, hs]; rfl) (by rw [hδ, (h₀ s).2.2, (h₁ t).2.2]; rfl)
  obtain ⟨c⟩ := Truncated.HomotopicL.trans ⟨c₂.toTruncated⟩
    (Truncated.HomotopicL.symm ⟨c₁.toTruncated⟩)
  exact ⟨Edge.CompStruct.ofTruncated c⟩

/-- The path along a map, at the identity of the interval, is the edge of the map. -/
theorem ev_app_ofHom (γ : Δ[1] ⟶ B) :
    ((ihom.ev Δ[1]).app B).app _ (yonedaEquiv (𝟙 Δ[1]), (pathSpace B).σ 0
      (yonedaEquiv (pathSpace.ofHom γ))) = yonedaEquiv γ := by
  have h : Δ[1] ◁ pathSpace.ofHom γ ≫ (ihom.ev Δ[1]).app B = fst _ _ ≫ γ := by
    rw [← MonoidalClosed.uncurry_eq, pathSpace.ofHom, MonoidalClosed.uncurry_curry]
  let z : (Δ[1] ⊗ Δ[0] : SSet.{u}) _⦋1⦌ := (yonedaEquiv (𝟙 _), Δ[0].σ 0 (yonedaEquiv (𝟙 _)))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) z)
  rw [← Category.id_comp (pathSpace.ofHom γ), yonedaEquiv_comp, ← σ_naturality_apply]
  rfl

/-- An edge between images under a homotopy monomorphism of Kan complexes is homotopic to an
image. -/
theorem exists_edge_of_diag [KanComplex A] [KanComplex B] {F : A ⟶ B}
    (hF : IsHomotopyPullback (𝟙 A) (𝟙 A) F F) {a b : A _⦋0⦌} (e : Edge (F.app _ a) (F.app _ b)) :
    ∃ f : Edge a b, Nonempty (Edge.CompStruct (f.map F) (Edge.id _) e) := by
  let g : Δ[0] ⟶ B := SSet.const (F.app _ b)
  let p : ∀ {x : A _⦋0⦌}, Edge (F.app _ x) (F.app _ b) → (hoPullback F g) _⦋0⦌ := fun {x} d =>
    yonedaEquiv (hoPullback.mk (f := F) (g := g) (SSet.const x) (𝟙 _)
      (pathSpace.ofHom (yonedaEquiv.symm d.edge)) (by
        rw [pathSpace.ofHom_ev, const_comp]
        exact (intervalVertex_zero_comp_edge d).symm) (by
        rw [pathSpace.ofHom_ev, Category.id_comp]
        exact (intervalVertex_one_comp_edge d).symm))
  have hp : ∀ {x : A _⦋0⦌} (d : Edge (F.app _ x) (F.app _ b)),
      (hoPullback.fst F g).app _ (p d) = x ∧ (hoPullback.path F g).app _ (p d) =
        yonedaEquiv (pathSpace.ofHom (yonedaEquiv.symm d.edge)) := fun {x} d => ⟨by
    rw [← yonedaEquiv_comp, hoPullback.mk_fst, yonedaEquiv_const], by
    rw [← yonedaEquiv_comp, hoPullback.mk_path]⟩
  obtain ⟨ε⟩ := nonempty_edge_hoPullback_of_diag hF g (p e) (p (Edge.id _))
  have hσ : ∀ {X Y : SSet.{u}} (q : Y _⦋1⦌) (x : X _⦋0⦌),
      X.σ 0 x = (SSet.const x : Y ⟶ X).app (op ⦋1⦌) q := fun {X Y} q x =>
    congrArg (fun f => X.map (Quiver.Hom.op f) x) (Subsingleton.elim _ _)
  refine ⟨Edge.mk ((hoPullback.fst F g).app _ ε.edge)
    (by rw [← δ_naturality_apply, ε.src_eq, (hp e).1])
    (by rw [← δ_naturality_apply, ε.tgt_eq, (hp _).1]), nonempty_compStruct_of_square (B := B)
      ((ihom.ev Δ[1]).app B) (yonedaEquiv (𝟙 Δ[1])) ((hoPullback.path F g).app _ ε.edge)
      ?_ ?_ ?_ ?_⟩
  · rw [← δ_naturality_apply, ε.src_eq, (hp e).2]
    exact (ev_app_ofHom _).trans (Equiv.apply_symm_apply _ _)
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, Category.comp_id,
      yonedaEquiv_const, hσ ((hoPullback.path F g).app _ ε.edge)]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hoPullback.condition₀ F g) (op ⦋1⦌)) ε.edge).symm
  · rw [← δ_naturality_apply, ε.tgt_eq, (hp _).2]
    exact (ev_app_ofHom _).trans (Equiv.apply_symm_apply _ _)
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, Category.comp_id,
      yonedaEquiv_const, hσ ((hoPullback.path F g).app _ ε.edge),
      hσ ((hoPullback.snd F g).app _ ε.edge)]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hoPullback.condition₁ F g) (op ⦋1⦌)) ε.edge).symm

end Supplements
