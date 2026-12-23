import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.CycleTorsion
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.CycleFace
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LabelledRegions
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Dichotomy

/-!
# No Scharlemann cycle on a good level

The vertices of a Scharlemann cycle have one sign, so when every face of the drawing on a good
level has two corners the face of a cycle gives a cycle disc, which zero surgery does not have.
So every type is uniform on some region of the surgery sphere.

## Main results

* `Canon.LabelledGraph.sign_eq_of_cycle`
* `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing.not_scharlemannCycle`
* `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing.exists_uniform`
-/

noncomputable section

open Set Function

namespace Canon

/-- All vertices of a Scharlemann cycle have one sign. -/
theorem LabelledGraph.sign_eq_of_cycle {W G : Type*} {n : ℕ} {Γ : LabelledGraph W n}
    {reg : GraphDart W n → G} (hn : 1 < n)
    (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d))) {p : ℕ} [NeZero p]
    {v : ZMod p → W} {i : ZMod n} (hedge : ∀ k, Γ.edge (v k, i + 1) = (v (k + 1), i))
    (hface : ∀ c, reg c = reg (v 0, i) ↔ ∃ k, c = (v k, i)) (k : ZMod p) :
    Γ.sign (v k) = Γ.sign (v 0) := by
  have : Fact (1 < n) := ⟨hn⟩
  have hlabel : ∀ c k, reg c = reg (v k, i) → c.2 = i := fun c k h => by
    obtain ⟨j, rfl⟩ := (hface c).1 (h.trans ((hface _).2 ⟨k, rfl⟩))
    rfl
  have hstep : ∀ k, Γ.sign (v (k + 1)) = Γ.sign (v k) := fun k => by
    cases hk : Γ.sign (v k)
    · have h := hreg (v k, i + 1)
      rw [hedge, show Γ.after (v k, i + 1) = (v k, i) by simp [LabelledGraph.after, hk]] at h
      have := hlabel _ k h.symm
      cases hk' : Γ.sign (v (k + 1)) <;> simp_all [LabelledGraph.before]
    · have h := hreg (v (k + 1), i)
      rw [← hedge, Γ.edge_edge, show Γ.before (v k, i + 1) = (v k, i) by
        simp [LabelledGraph.before, hk], hedge] at h
      have := hlabel _ k h
      cases hk' : Γ.sign (v (k + 1)) <;> simp_all [LabelledGraph.after]
  have : ∀ l : ℕ, Γ.sign (v l) = Γ.sign (v 0) := fun l => by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.cast_succ, hstep, ih]
  simpa using this k.val

namespace PropertyR.SurgerySphere.GoodLevel.Drawing

variable {K : Knot} {S : SurgerySphere K} {L : S.GoodLevel} (D : L.Drawing)

/-- When every face on a good level has two corners there is no Scharlemann cycle. -/
theorem not_scharlemannCycle (hm : 1 < S.marks.card)
    (htwo : ∀ c, ∃ c', c' ≠ c ∧
      D.pointDraw.cornerRegion D.pointMap c' = D.pointDraw.cornerRegion D.pointMap c)
    {p : ℕ} [NeZero p] {v : ZMod p → ZMod L.points.card} {i : ZMod S.marks.card}
    (hv : Injective v) (hedge : ∀ k, D.pointMap.edge (v k, i + 1) = (v (k + 1), i)) :
    ¬ ∀ c, D.pointDraw.cornerRegion D.pointMap c =
      D.pointDraw.cornerRegion D.pointMap (v 0, i) ↔ ∃ k, c = (v k, i) := fun hface => by
  have hp : 1 < p := lt_of_le_of_ne (Nat.pos_of_neZero p) fun h => by
    subst h
    obtain ⟨c', hne, he⟩ := htwo (v 0, i)
    obtain ⟨k, rfl⟩ := (hface c').1 he
    exact hne (by rw [Subsingleton.elim k 0])
  have : NeZero L.points.card := ⟨L.points_nonempty.card_ne_zero⟩
  have : NeZero S.marks.card := ⟨by omega⟩
  have hreg : ∀ d, D.pointDraw.cornerRegion D.pointMap (D.pointMap.after d) =
      D.pointDraw.cornerRegion D.pointMap (D.pointMap.before (D.pointMap.edge d)) := fun d =>
    Subtype.ext <| by
      rw [D.pointDraw.cornerRegion_after, D.pointDraw.cornerRegion_before
        D.before_rotation_pointDraw]
      exact D.pointDraw.sector_side d
  obtain ⟨C⟩ := D.nonempty_cycleDisc hm hp hv
    (LabelledGraph.sign_eq_of_cycle hm hreg hedge hface) hedge hface
  exact (S.isEmpty_cycleDisc L.collar_isOpenEmbedding).false C

/-- The two drawings have the same edges. -/
def paired : D.markMap.Paired D.pointMap where
  dart := Equiv.prodComm _ _
  dart_edge d := by simp [D.flip_swap]
  label := id
  dart_fst _ := rfl
  sign_label _ := rfl
  shift := 0
  periodic_label i := by simp
  eq_add_of_label_eq i j h := ⟨0, by simpa using h.symm⟩

/-- When every face on a good level has two corners each type is uniform on some region of the
surgery sphere. -/
theorem exists_uniform [NeZero S.marks.card] [NeZero L.points.card] (hm : 1 < S.marks.card)
    (htwo : ∀ c, ∃ c', c' ≠ c ∧
      D.pointDraw.cornerRegion D.pointMap c' = D.pointDraw.cornerRegion D.pointMap c)
    {G : Type*} [Fintype G] (R : D.markMap.Regions Finset.univ G)
    (τ : ZMod L.points.card → Bool) : ∃ x, R.Uniform τ x := by
  by_contra hfail
  push Not at hfail
  have : Finite (range D.pointDraw.sector) := Finite.Set.finite_range _
  obtain ⟨p, _, v, i, hv, hedge, hface⟩ := D.paired.exists_scharlemann_cycle_of_not_uniform
    (n := S.marks.card) (le_of_eq (ZMod.card _)) R (fun j => by simp [paired]) hfail
    (D.pointDraw.cyclesSeparate D.before_rotation_pointDraw D.base_pointDraw fun _ => rfl)
    (fun d => Subtype.ext (by
      rw [D.pointDraw.cornerRegion_after, D.pointDraw.cornerRegion_before
        D.before_rotation_pointDraw]
      exact D.pointDraw.sector_side d))
    (D.pointDraw.reflTransGen_cross D.before_rotation_pointDraw D.base_pointDraw)
  exact D.not_scharlemannCycle hm htwo hv hedge hface

end PropertyR.SurgerySphere.GoodLevel.Drawing

end Canon

end
