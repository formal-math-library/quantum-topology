import Canon.Lemmas.Supplements.PresentableMorita.Duals.GivenFaces
import Canon.Lemmas.Supplements.PresentableMorita.Duals.TrianglesAfter

/-!
# Composites exist

In a simplicial infinity-category with the Segal condition simplices with given first and last faces
exist, and so do composites of 2-morphisms with arrows.

## Main results

* `Supplements.IsSegalFamily.exists_composite`: two arrows that follow each other can be composed.
* `Supplements.IsSegalFamily.exists_isWhiskering`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat SimplexCategory

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}} (hΦ : IsSegalFamily Φ)
include hΦ

/-- Simplices with given first and last faces exist. -/
theorem IsSegalFamily.exists_simplex_faces {n i j : ℕ} (hn : n = i + j) {p : ⦋i⦌ ⟶ ⦋n⦌}
    {q : ⦋j⦌ ⟶ ⦋n⦌} (hp : ∀ a, (p a : ℕ) = a) (hq : ∀ b, (q b : ℕ) = b + i) (x : Φ _⦋i⦌ _⦋0⦌)
    (y : Φ _⦋j⦌ _⦋0⦌) (h : (Φ.map (const ⦋0⦌ ⦋i⦌ (Fin.last i)).op).app _ x =
      (Φ.map (const ⦋0⦌ ⦋j⦌ 0).op).app _ y) :
    ∃ w : Φ _⦋n⦌ _⦋0⦌, (Φ.map p.op).app _ w = x ∧ (Φ.map q.op).app _ w = y := by
  obtain ⟨w, -, hx, hy⟩ := hΦ.exists_lift_faces hn hp hq (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h])
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨SSet.yonedaEquiv w, by rw [← SSet.yonedaEquiv_comp, hx, Equiv.apply_symm_apply],
    by rw [← SSet.yonedaEquiv_comp, hy, Equiv.apply_symm_apply]⟩

/-- Two arrows that follow each other can be composed. -/
theorem IsSegalFamily.exists_composite {f g : Φ _⦋1⦌ _⦋0⦌} (h : (Φ.δ 0).app _ f = (Φ.δ 1).app _ g) :
    ∃ T : Φ _⦋2⦌ _⦋0⦌, (Φ.δ 2).app _ T = f ∧ (Φ.δ 0).app _ T = g := by
  refine hΦ.exists_simplex_faces (i := 1) (j := 1) rfl (p := SimplexCategory.δ 2)
    (q := SimplexCategory.δ 0) (by decide) (by decide) f g ?_
  rwa [(by decide : const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ 0),
    (by decide : const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)]

/-- **Composites of 2-morphisms with arrows exist.** -/
theorem IsSegalFamily.exists_isWhiskering {f h : Φ _⦋1⦌ _⦋0⦌} {c d : Φ _⦋0⦌ _⦋0⦌}
    (hc : (Φ.δ 1).app _ h = c) (hd : (Φ.δ 0).app _ h = d)
    {x : (arrowsBetween Φ ((Φ.δ 1).app _ f) c : SSet.{u}) _⦋0⦌}
    {t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌} (e : SSet.Edge x ((composeAfter Φ f c).app _ t)) :
    ∃ (y : (arrowsBetween Φ ((Φ.δ 1).app _ f) d : SSet.{u}) _⦋0⦌)
      (t' : (trianglesAfter Φ f d : SSet.{u}) _⦋0⦌)
        (e' : SSet.Edge y ((composeAfter Φ f d).app _ t')),
      IsWhiskering h e.edge.1 t.1 e'.edge.1 t'.1 := by
  subst hc hd
  have hx := (vertex_mem_fibre_iff _ _ _).1 x.2
  have ht := trianglesAfter_sides t
  obtain ⟨w, hw, hwh⟩ := hΦ.exists_simplex_faces (n := 3) (i := 2) (j := 1) rfl
    (p := SimplexCategory.δ 3) (q := mkOfLe (n := 3) 2 3 (by decide)) (by decide) (by decide) t.1 h
    (ht.2.trans (congrArg (fun θ => (Φ.map (Quiver.Hom.op θ)).app _ h)
      (by decide : SimplexCategory.δ 1 = const ⦋0⦌ ⦋1⦌ 0)))
  obtain ⟨X, hX, hXh⟩ := hΦ.exists_composite (f := x.1) (g := h) (congrArg Prod.snd hx)
  have he₁ : (Φ _⦋1⦌).δ 1 e.edge.1 = x.1 := congrArg Subtype.val e.src_eq
  have he₀ : (Φ _⦋1⦌).δ 0 e.edge.1 = (Φ.δ 1).app _ t.1 := congrArg Subtype.val e.tgt_eq
  have hee : (Φ.δ 1).app _ e.edge.1 = (Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ f) ∧
      (Φ.δ 0).app _ e.edge.1 = (Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ h) := by
    obtain ⟨g, hg⟩ := e.edge.2
    have k (a : Φ _⦋0⦌ _⦋0⦌) : (Φ _⦋0⦌).map g a = (Φ _⦋0⦌).σ 0 a :=
      congrArg (fun g => (Φ _⦋0⦌).map (Quiver.Hom.op g) a)
        (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) g.unop (SimplexCategory.σ 0))
    exact ⟨(congrArg Prod.fst hg).symm.trans (k _), (congrArg Prod.snd hg).symm.trans (k _)⟩
  obtain ⟨E, hE₁, hE₀, hEe, hEh⟩ := hΦ.exists_edge (k := 0) X ((Φ.δ 1).app _ w) e.edge.1
    ((Φ _⦋1⦌).σ 0 h) (by
      rw [hee.2, (by decide : const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)]
      exact (SSet.σ_naturality_apply (Φ.δ 1) 0 h).symm)
    (he₁.trans (by rw [firstEdge_zero, hX])) (he₀.trans (by
      rw [firstEdge_zero, ← hw]
      exact app_map_map_eq (by decide) w))
    ((SSet.δ_comp_σ_succ_apply 0 h).trans hXh.symm) ((SSet.δ_comp_σ_self_apply 0 h).trans (by
      rw [← hwh]
      exact (app_map_map (by decide) w).symm))
  rw [firstEdge_zero] at hEe
  have h₁ : (Φ.δ 1).app _ ((Φ.δ 1).app _ E) = (Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ f) := by
    rw [← hee.1, ← hEe]
    exact app_map_map_eq (by decide) E
  have h₀ : (Φ.δ 0).app _ ((Φ.δ 1).app _ E) = (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ h) := by
    refine (app_map_map_eq (by decide) E).trans ((congrArg ((Φ.δ 0).app _) hEh).trans ?_)
    exact SSet.σ_naturality_apply (Φ.δ 0) 0 h
  have hf : (Φ.δ 2).app _ ((Φ.δ 2).app _ w) = f := by
    rw [← ht.1, ← hw]
    exact app_map_map_eq (by decide) w
  have hd : (vertexOf Φ 2 2).app _ ((Φ.δ 2).app _ w) = (Φ.δ 0).app _ h := by
    rw [← hwh]
    exact app_map_map_eq (by decide) w
  let t' : (trianglesAfter Φ f ((Φ.δ 0).app _ h) : SSet.{u}) _⦋0⦌ :=
    ⟨(Φ.δ 2).app _ w, (vertex_mem_fibre_iff _ _ _).2 (Prod.ext hf hd)⟩
  let E' : (arrowsBetween Φ ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ h) : SSet.{u}) _⦋1⦌ :=
    ⟨(Φ.δ 1).app _ E, (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.σ 0, Prod.ext h₁.symm h₀.symm⟩⟩
  refine ⟨_, t', SSet.Edge.mk E' rfl (Subtype.ext ?_),
    E, w, hEe, hEh, rfl, hE₀, hw, rfl⟩
  refine (SSet.δ_naturality_apply (Φ.δ 1) 0 E).symm.trans ((congrArg ((Φ.δ 1).app _) hE₀).trans ?_)
  exact app_map_map_eq (by decide) w

end Supplements
