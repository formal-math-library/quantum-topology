/-
Existence of the vertex product of 3-graphs.
-/
import Canon.Lemmas.RibbonThreeGraph.VertexMove
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice

/-!
# Existence of the vertex product

If a 3-graph has no bridge, the rest of it stays connected when a vertex is deleted, so the six
ways of joining two such 3-graphs give 3-graphs. Their signed sum is the same at the two ends of
every edge, hence at every choice of the two vertices, and so every two 3-graphs of positive
degree have exactly one vertex product.

## Main results

* `RibbonThreeGraph.exists_isVertexGluing`: bridgeless 3-graphs can be joined at every two
  vertices and through every permutation.
* `RibbonThreeGraph.signedSum_eq`: the signed sum does not depend on the two vertices.
* `RibbonThreeGraph.existsUnique_isVertexProduct`: two 3-graphs of positive degree have exactly
  one vertex product.
-/

open FockGoncharov

namespace RibbonThreeGraph

/-- A finite connected non-empty graph given by a rotation of order three without fixed point
and a fixed point free involution is isomorphic to a 3-graph. -/
theorem exists_isModel {Ω : Type*} [Finite Ω] {rot pair : Equiv.Perm Ω}
    (h3 : ∀ x, rot (rot (rot x)) = x) (hne : ∀ x, rot x ≠ x)
    (hinv : ∀ x, pair (pair x) = x) (hpne : ∀ x, pair x ≠ x)
    (hconn : ∀ x y, Reach rot pair x y) :
    ∃ (n : ℕ) (G : RibbonThreeGraph (Fin n)), IsModel rot pair G := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  let : LinearOrder Ω := LinearOrder.lift' _ (Fintype.equivFin Ω).injective
  let g : {x : Ω // x < pair x} × Bool → Ω := fun p => if p.2 then pair p.1.1 else p.1.1
  have hg : Function.Bijective g := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨⟨a, ha⟩, _ | _⟩ ⟨⟨b, hb⟩, _ | _⟩ h <;> simp [g] at h
      · simp [h]
      · exfalso
        rw [h, hinv] at ha
        exact lt_asymm ha hb
      · exfalso
        rw [← h, hinv] at hb
        exact lt_asymm hb ha
      · simp [h]
    · rcases lt_or_gt_of_ne (hpne x).symm with h | h
      · exact ⟨(⟨x, h⟩, false), rfl⟩
      · exact ⟨(⟨pair x, by rwa [hinv]⟩, true), by simp [g, hinv]⟩
  let f : Ω ≃ Fin (Fintype.card {x : Ω // x < pair x}) × Bool :=
    (Equiv.ofBijective g hg).symm.trans
      (Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl Bool))
  have hfp : ∀ x, f (pair x) = otherEnd (f x) := by
    intro x
    obtain ⟨⟨e, b⟩, rfl⟩ := f.symm.surjective x
    obtain ⟨s, rfl⟩ := (Fintype.equivFin {x : Ω // x < pair x}).surjective e
    rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
    cases b <;> simp [f, g, otherEnd, hinv]
  let Γ : TrivalentRibbonGraph (Fin (Fintype.card {x : Ω // x < pair x})) :=
    { rot := f.permCongr rot
      rot_rot_rot := fun d => by simp [Equiv.permCongr_apply, h3]
      rot_ne := fun d e => by
        apply hne (f.symm d)
        rw [Equiv.eq_symm_apply]
        exact e }
  refine ⟨_, ⟨Γ, fun hE => ⟨hE, fun d d' => ?_⟩⟩, f, hfp, fun x => by
    simp [Γ, Equiv.permCongr_apply]⟩
  have key : ∀ {x y}, Reach rot pair x y →
      Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) (f x) (f y) := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | @tail y z _ hyz ih =>
      refine ih.tail ?_
      rcases hyz with rfl | rfl
      · exact Or.inl (by simp [Γ, Equiv.permCongr_apply])
      · exact Or.inr (hfp y)
  have h := key (hconn (f.symm d) (f.symm d'))
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

section Deletion

variable {E : Type*} [Finite E] (G : RibbonThreeGraph E)

/-- Paths in the graph without the vertex of `d`. -/
def ReachWithout (d : E × Bool) : E × Bool → E × Bool → Prop :=
  Relation.ReflTransGen fun a b =>
    (b = G.rot a ∨ b = otherEnd a) ∧ ¬G.rot.SameCycle d a ∧ ¬G.rot.SameCycle d b

/-- Paths in the graph without a vertex can be reversed. -/
theorem ReachWithout.symm {d a b : E × Bool} (h : G.ReachWithout d a b) :
    G.ReachWithout d b a := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨hbc | hbc, hb, hc⟩ := hbc
    · subst hbc
      refine .head ⟨Or.inl rfl, hc, ?_⟩ (.head ⟨Or.inl (G.rot_rot_rot b).symm, ?_, hb⟩ ih)
      all_goals rw [Equiv.Perm.sameCycle_apply_right, Equiv.Perm.sameCycle_apply_right]; exact hb
    · subst hbc
      exact .head ⟨Or.inr (otherEnd_invol b).symm, hc, hb⟩ ih

/-- Without a bridge, every half-edge away from a vertex is joined to two of its free ends by
paths that avoid the vertex. -/
theorem exists_two_reachWithout (hb : ¬G.HasBridge) {d x : E × Bool}
    (hx : ¬G.rot.SameCycle d x) (i₀ : Fin 3) :
    ∃ i, i ≠ i₀ ∧ G.ReachWithout d x (G.freeEnd d i) := by
  by_contra hcon
  push Not at hcon
  refine hb ⟨((G.rot ^ (i₀ : ℕ)) d).1, fun hall => ?_⟩
  suffices h : ∀ y, Relation.ReflTransGen
      (fun a b => b = G.rot a ∨ (b = otherEnd a ∧ a.1 ≠ ((G.rot ^ (i₀ : ℕ)) d).1)) x y →
        G.ReachWithout d x y ∧ ¬G.rot.SameCycle d y from
    (h d (hall x d)).2 (Equiv.Perm.SameCycle.refl _ _)
  intro y hy
  induction hy with
  | refl => exact ⟨.refl, hx⟩
  | @tail y z _ hyz ih =>
    rcases hyz with rfl | ⟨rfl, hne⟩
    · have hz : ¬G.rot.SameCycle d (G.rot y) := by
        rw [Equiv.Perm.sameCycle_apply_right]
        exact ih.2
      exact ⟨ih.1.tail ⟨Or.inl rfl, ih.2, hz⟩, hz⟩
    · rcases G.exists_freeEnd_or_not_sameCycle d y with ⟨i, rfl⟩ | hy'
      · exfalso
        have hi : i = i₀ := by_contra fun h => hcon i h ih.1
        apply hne
        rw [hi]
        rfl
      · exact ⟨ih.1.tail ⟨Or.inr rfl, ih.2, hy'⟩, hy'⟩

/-- Without a bridge, deleting a vertex leaves a connected graph. -/
theorem reachWithout_of_not_hasBridge (hb : ¬G.HasBridge) {d x y : E × Bool}
    (hx : ¬G.rot.SameCycle d x) (hy : ¬G.rot.SameCycle d y) : G.ReachWithout d x y := by
  obtain ⟨i, -, hxi⟩ := G.exists_two_reachWithout hb hx 0
  obtain ⟨j, hji, hxj⟩ := G.exists_two_reachWithout hb hx i
  obtain ⟨k, hk, hyk⟩ := G.exists_two_reachWithout hb hy
    ((exists_third_fin_three i j hji.symm).choose)
  obtain ⟨hm1, hm2⟩ := (exists_third_fin_three i j hji.symm).choose_spec
  rcases eq_or_eq_of_ne_third i j _ k hji.symm hm1 hm2 hk with rfl | rfl
  exacts [hxi.trans (ReachWithout.symm G hyk), hxj.trans (ReachWithout.symm G hyk)]

end Deletion

variable {E₁ E₂ : Type*} [Finite E₁] [Finite E₂]
  {G₁ : RibbonThreeGraph E₁} {G₂ : RibbonThreeGraph E₂}

/-- Joining two bridgeless 3-graphs at any two vertices gives connected graphs, so the six
vertex gluings exist. -/
theorem exists_isVertexGluing (hb₁ : ¬G₁.HasBridge) (hb₂ : ¬G₂.HasBridge) (d₁ : E₁ × Bool)
    (d₂ : E₂ × Bool) (σ : Equiv.Perm (Fin 3)) :
    ∃ (n : ℕ) (Γ : RibbonThreeGraph (Fin n)), IsVertexGluing G₁ d₁ G₂ d₂ σ Γ := by
  have h₁ := G₁.isLoopFreeAt_of_not_hasBridge hb₁ d₁
  have h₂ := G₂.isLoopFreeAt_of_not_hasBridge hb₂ d₂
  set R := keptRot G₁ G₂ d₁ d₂
  set P := gluePair h₁ h₂ σ
  have hl : ∀ {a b : E₁ × Bool}, G₁.ReachWithout d₁ a b →
      ∀ (ha : ¬G₁.rot.SameCycle d₁ a) (hb : ¬G₁.rot.SameCycle d₁ b),
        Reach R P ⟨.inl a, ha⟩ ⟨.inl b, hb⟩ := by
    intro a b hab ha
    induction hab with
    | refl => exact fun _ => .refl
    | @tail b c _ hbc ih =>
      intro hc
      obtain ⟨hbc | hbc, hb, -⟩ := hbc
      · exact (ih hb).tail (Or.inl (Subtype.ext (congrArg Sum.inl hbc)))
      · subst hbc
        exact (ih hb).tail (Or.inr (Subtype.ext (glueMap_inl σ hc).symm))
  have hr : ∀ {a b : E₂ × Bool}, G₂.ReachWithout d₂ a b →
      ∀ (ha : ¬G₂.rot.SameCycle d₂ a) (hb : ¬G₂.rot.SameCycle d₂ b),
        Reach R P ⟨.inr a, ha⟩ ⟨.inr b, hb⟩ := by
    intro a b hab ha
    induction hab with
    | refl => exact fun _ => .refl
    | @tail b c _ hbc ih =>
      intro hc
      obtain ⟨hbc | hbc, hb, -⟩ := hbc
      · exact (ih hb).tail (Or.inl (Subtype.ext (congrArg Sum.inr hbc)))
      · subst hbc
        exact (ih hb).tail (Or.inr (Subtype.ext (glueMap_inr σ hc).symm))
  let p : Kept G₁ G₂ d₁ d₂ := ⟨.inl (G₁.freeEnd d₁ 0), h₁ 0⟩
  let q : Kept G₁ G₂ d₁ d₂ := ⟨.inr (G₂.freeEnd d₂ (σ 0)), h₂ _⟩
  have hpq : P p = q := Subtype.ext (glueMap_freeEnd_left σ 0)
  have hPinv : ∀ x, P (P x) = x := fun x => Subtype.ext (glueMap_spec h₁ h₂ σ x.2).2
  have hto : ∀ x, Reach R P p x ∧ Reach R P x p := by
    rintro ⟨a | b, hx⟩
    · exact ⟨hl (G₁.reachWithout_of_not_hasBridge hb₁ (h₁ 0) hx) _ _,
        hl (G₁.reachWithout_of_not_hasBridge hb₁ hx (h₁ 0)) _ _⟩
    · exact ⟨Relation.ReflTransGen.head (Or.inr hpq.symm)
          (hr (G₂.reachWithout_of_not_hasBridge hb₂ (h₂ _) hx) _ _),
        (hr (G₂.reachWithout_of_not_hasBridge hb₂ hx (h₂ (σ 0))) _ _).tail
          (Or.inr ((hPinv p).symm.trans (congrArg P hpq)))⟩
  obtain ⟨n, Γ, hΓ⟩ := exists_isModel (rot := R) (pair := P)
    (fun x => Subtype.ext (by
      obtain ⟨a | b, hx⟩ := x <;> simp [R, keptRot_val, G₁.rot_rot_rot, G₂.rot_rot_rot]))
    (fun x e => by
      obtain ⟨a | b, hx⟩ := x <;> have e' := congrArg Subtype.val e <;>
        simp [R, keptRot_val, G₁.rot_ne, G₂.rot_ne] at e')
    hPinv
    (fun x e => by
      have e' := congrArg Subtype.val e
      obtain ⟨a | b, hx⟩ := x
      · rcases G₁.exists_freeEnd_or_not_sameCycle d₁ a with ⟨i, rfl⟩ | ha
        · simp [P, gluePair_val, glueMap_freeEnd_left] at e'
        · simp [P, gluePair_val, glueMap_inl σ ha, otherEnd_ne] at e'
      · rcases G₂.exists_freeEnd_or_not_sameCycle d₂ b with ⟨i, rfl⟩ | hb
        · simp [P, gluePair_val, glueMap_freeEnd_right] at e'
        · simp [P, gluePair_val, glueMap_inr σ hb, otherEnd_ne] at e')
    fun x y => (hto x).2.trans (hto y).1
  exact ⟨n, Γ, hΓ.isVertexGluing⟩

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- In a 3-graph without bridge the signed sum does not depend on the vertex deleted from it. -/
theorem signedSum_eq_left (hb₁ : ¬G₁.HasBridge) {d₂ : E₂ × Bool} (h₂ : G₂.IsLoopFreeAt d₂)
    (d₁ d₁' : E₁ × Bool) :
    signedSum G₁ G₂ d₁' d₂ 𝕜 = signedSum G₁ G₂ d₁ d₂ 𝕜 := by
  classical
  induction (G₁.isConnected_of_nonempty ⟨d₁.1⟩).2 d₁ d₁' with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rcases hbc with rfl | rfl
    · rw [signedSum_rot, ih]
    · have hloop := G₁.isLoopFreeAt_of_not_hasBridge hb₁
      rw [signedSum_otherEnd (hloop b 0) (hloop _) (hloop _) h₂, ih]

/-- The signed sum does not depend on the two deleted vertices. -/
theorem signedSum_eq (hb₁ : ¬G₁.HasBridge) (hb₂ : ¬G₂.HasBridge) (d₁ d₁' : E₁ × Bool)
    (d₂ d₂' : E₂ × Bool) : signedSum G₁ G₂ d₁' d₂' 𝕜 = signedSum G₁ G₂ d₁ d₂ 𝕜 := by
  rw [signedSum_eq_left hb₁ (G₂.isLoopFreeAt_of_not_hasBridge hb₂ d₂') d₁ d₁', signedSum_comm,
    signedSum_eq_left hb₂ (G₁.isLoopFreeAt_of_not_hasBridge hb₁ d₁) d₂ d₂', signedSum_comm]

omit [Finite E₂] in
/-- A 3-graph of positive degree has a half-edge. -/
theorem nonempty_of_degree_pos (h : 0 < G₁.degree) : Nonempty E₁ := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  have : IsEmpty G₁.Vertex :=
    inferInstanceAs (IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid G₁.rot)))
  simp [degree] at h

/-- Two 3-graphs of positive degree have exactly one vertex product: at every two vertices the
six ways of joining give the same signed average. -/
theorem existsUnique_isVertexProduct (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (G₁ : RibbonThreeGraph E₁) (G₂ : RibbonThreeGraph E₂) (h₁ : 0 < G₁.degree)
    (h₂ : 0 < G₂.degree) : ∃! x : Space 𝕜, IsVertexProduct 𝕜 G₁ G₂ x := by
  by_cases hb : G₁.HasBridge ∨ G₂.HasBridge
  · exact ⟨0, ⟨h₁, h₂, fun _ => rfl, fun h => (h hb).elim⟩, fun x hx => hx.2.2.1 hb⟩
  obtain ⟨hb₁, hb₂⟩ := not_or.1 hb
  obtain ⟨e₁⟩ := nonempty_of_degree_pos h₁
  obtain ⟨e₂⟩ := nonempty_of_degree_pos h₂
  have hmk : ∀ (d₁ : E₁ × Bool) (d₂ : E₂ × Bool)
      (Γ : Equiv.Perm (Fin 3) → Σ n : ℕ, RibbonThreeGraph (Fin n)),
      (∀ σ, IsVertexGluing G₁ d₁ G₂ d₂ σ (Γ σ).2) →
      ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ σ).2 =
        signedSum G₁ G₂ (e₁, false) (e₂, false) 𝕜 := by
    intro d₁ d₂ Γ hΓ
    rw [← signedSum_eq hb₁ hb₂ (e₁, false) d₁ (e₂, false) d₂, signedSum]
    exact Finset.sum_congr rfl fun σ _ => by
      rw [(hΓ σ).mk_eq (G₁.isLoopFreeAt_of_not_hasBridge hb₁ d₁)
        (G₂.isLoopFreeAt_of_not_hasBridge hb₂ d₂)]
  choose n Γ hΓ using exists_isVertexGluing hb₁ hb₂ (e₁, false) (e₂, false)
  refine ⟨(1 / 6 : 𝕜) • signedSum G₁ G₂ (e₁, false) (e₂, false) 𝕜,
    ⟨h₁, h₂, fun h => (hb h).elim, fun _ => ⟨⟨_, _, fun σ => ⟨n σ, Γ σ⟩, hΓ⟩,
      fun d₁ d₂ Γ' hΓ' => by rw [hmk d₁ d₂ Γ' hΓ']⟩⟩, fun x hx => ?_⟩
  rw [(hx.2.2.2 hb).2 _ _ (fun σ => ⟨n σ, Γ σ⟩) hΓ, hmk _ _ (fun σ => ⟨n σ, Γ σ⟩) hΓ]

/-- The vertex product is the signed average at every two vertices. -/
theorem IsVertexProduct.eq_smul_signedSum {x : Space 𝕜} (h : IsVertexProduct 𝕜 G₁ G₂ x)
    (hb₁ : ¬G₁.HasBridge) (hb₂ : ¬G₂.HasBridge) (d₁ : E₁ × Bool) (d₂ : E₂ × Bool) :
    x = (1 / 6 : 𝕜) • signedSum G₁ G₂ d₁ d₂ 𝕜 := by
  choose n Γ hΓ using exists_isVertexGluing hb₁ hb₂ d₁ d₂
  rw [(h.2.2.2 (not_or.2 ⟨hb₁, hb₂⟩)).2 d₁ d₂ (fun σ => ⟨n σ, Γ σ⟩) hΓ, signedSum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by
    rw [(hΓ σ).mk_eq (G₁.isLoopFreeAt_of_not_hasBridge hb₁ d₁)
      (G₂.isLoopFreeAt_of_not_hasBridge hb₂ d₂)]

end RibbonThreeGraph
