/-
The vertex product as a bilinear map on the space of 3-graphs.
-/
import Canon.Lemmas.RibbonThreeGraph.ThetaGluing
import Canon.Lemmas.RibbonThreeGraph.VertexProductExists
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The vertex product on the space of 3-graphs

The signed sum at a vertex changes by the antisymmetry and IHX relations when such a relation
is applied to a graph away from this vertex, and it vanishes for a graph with a bridge. So the
vertex product does not depend on the representatives modulo these relations, and it extends to
a bilinear map on the space of 3-graphs.

## Main results

* `RibbonThreeGraph.glueClass_eq_zero_of_hasBridge`: joining a graph with a bridge at a vertex
  without a loop gives the class `0`.
* `RibbonThreeGraph.exists_bilinear_isVertexProduct`: a bilinear map whose value at two 3-graphs
  of positive degree is their vertex product.
-/

open FockGoncharov

namespace RibbonThreeGraph

section

variable {E E' E₂ : Type*} [Finite E] [Finite E'] [Finite E₂] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
  {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'} {G₂ : RibbonThreeGraph E₂} {d : E × Bool}
  {d₂ : E₂ × Bool}

/-- The two sides of a bridge: the other end of a half-edge on the bridge cannot be reached from
it by paths that avoid the bridge. -/
theorem not_reflTransGen_otherEnd_of_bridge (G : RibbonThreeGraph E) {e : E}
    (he : ¬∀ a b, Relation.ReflTransGen
      (fun a b => b = G.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)) a b) (q : E × Bool) (hq : q.1 = e) :
    ¬Relation.ReflTransGen (fun a b => b = G.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)) q
      (otherEnd q) := by
  classical
  let step : E × Bool → E × Bool → Prop := fun a b => b = G.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)
  have hsymm : ∀ {a b}, Relation.ReflTransGen step a b → Relation.ReflTransGen step b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      rcases hbc with rfl | ⟨rfl, hne⟩
      · exact .head (Or.inl rfl) (.head (Or.inl (G.rot_rot_rot b).symm) ih)
      · exact .head (Or.inr ⟨(otherEnd_invol b).symm, hne⟩) ih
  intro h
  refine he fun a b => ?_
  induction (G.isConnected_of_nonempty ⟨e⟩).2 a b with
  | refl => exact .refl
  | @tail y z _ hyz ih =>
    rcases hyz with rfl | rfl
    · exact ih.tail (Or.inl rfl)
    by_cases hy : y.1 = e
    · refine ih.trans ?_
      have : y = q ∨ y = otherEnd q := by
        rcases y with ⟨ey, _ | _⟩ <;> rcases q with ⟨eq, _ | _⟩ <;>
          simp_all [otherEnd]
      rcases this with rfl | rfl
      · exact h
      · rw [otherEnd_invol]
        exact hsymm h
    · exact ih.tail (Or.inr ⟨rfl, hy⟩)

/-- A 3-graph with a bridge is `0` in the space of 3-graphs over a field of characteristic zero,
which justifies the value of the vertex product of such a graph. -/
theorem Space.mk_eq_zero_of_hasBridge {n : ℕ} (G : RibbonThreeGraph (Fin n)) (hb : G.HasBridge) :
    Space.mk 𝕜 G = 0 := by
  classical
  obtain ⟨e, he⟩ := hb
  have hends := G.not_reflTransGen_otherEnd_of_bridge he
  rw [← modelClass_eq (isModel_self G)]
  refine modelClass_eq_zero_of_single_exit otherEnd_invol G.rot_rot_rot G.rot_ne
    (D := Finset.univ.filter fun a => Relation.ReflTransGen
      (fun a b => b = G.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)) (e, false) a)
    (q := (e, false)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl⟩) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.tail (Or.inl rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hends _ rfl
  · intro x hx hxq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hx.tail (Or.inr ⟨rfl, fun hxe => ?_⟩), otherEnd_ne x⟩
    rcases x with ⟨x, _ | _⟩
    · exact hxq (Prod.ext hxe rfl)
    · obtain rfl : x = e := hxe
      exact hends _ rfl hx

/-- Joining a graph with a bridge at a vertex without a loop gives graphs with the class `0`. -/
theorem glueClass_eq_zero_of_hasBridge (hb : G.HasBridge) (h₁ : G.IsLoopFreeAt d)
    (h₂ : G₂.IsLoopFreeAt d₂) (σ : Equiv.Perm (Fin 3)) : glueClass G G₂ d d₂ 𝕜 σ = 0 := by
  classical
  obtain ⟨e, he⟩ := hb
  let step : E × Bool → E × Bool → Prop := fun a b => b = G.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)
  have hsymm : ∀ {a b}, Relation.ReflTransGen step a b → Relation.ReflTransGen step b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      rcases hbc with rfl | ⟨rfl, hne⟩
      · exact .head (Or.inl rfl) (.head (Or.inl (G.rot_rot_rot b).symm) ih)
      · exact .head (Or.inr ⟨(otherEnd_invol b).symm, hne⟩) ih
  have hends := fun q hq => G.not_reflTransGen_otherEnd_of_bridge he q hq
  obtain ⟨q, hq, hqd⟩ : ∃ q : E × Bool, q.1 = e ∧ ¬Relation.ReflTransGen step q d := by
    by_contra hcon
    push Not at hcon
    exact hends (e, false) rfl ((hcon _ rfl).trans (hsymm (hcon (e, true) rfl)))
  have haway : ∀ a, Relation.ReflTransGen step q a → ¬G.rot.SameCycle d a := by
    intro a ha hda
    obtain ⟨i, hi⟩ := (G.sameCycle_iff_exists_pow d a).1 hda
    apply hqd
    refine ha.trans ?_
    rw [← hi]
    clear hi
    induction (i : ℕ) with
    | zero => exact .refl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact .head (Or.inl rfl) (.head (Or.inl (G.rot_rot_rot _).symm) ih)
  rw [glueClass, dif_pos ⟨h₁, h₂⟩]
  have : Fintype (Kept G G₂ d d₂) := Fintype.ofFinite _
  refine modelClass_eq_zero_of_single_exit
    (fun x => Subtype.ext (glueMap_spec h₁ h₂ σ x.2).2)
    (fun x => Subtype.ext (by
      obtain ⟨a | b, hx⟩ := x <;> simp [keptRot_val, G.rot_rot_rot, G₂.rot_rot_rot]))
    (fun x h => by
      obtain ⟨a | b, hx⟩ := x <;> have h' := congrArg Subtype.val h <;>
        simp [keptRot_val, G.rot_ne, G₂.rot_ne] at h')
    (D := Finset.univ.filter fun x => ∃ a, x.1 = .inl a ∧ Relation.ReflTransGen step q a)
    (q := ⟨.inl q, haway q .refl⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, q, rfl, .refl⟩)
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨a, ha, hqa⟩ := hx
    exact ⟨G.rot a, by rw [keptRot_val, ha]; rfl, hqa.tail (Or.inl rfl)⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, gluePair_val, not_exists, not_and]
    intro a ha hqa
    rcases G.exists_freeEnd_or_not_sameCycle d q with ⟨i, rfl⟩ | h
    · rw [glueMap_freeEnd_left] at ha
      simp at ha
    · rw [glueMap_inl σ h] at ha
      exact hends q hq (Sum.inl.inj ha ▸ hqa)
  · rintro ⟨x, hx⟩ hxD hxq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxD ⊢
    obtain ⟨a, ha, hqa⟩ := hxD
    subst ha
    have hae : a.1 ≠ e := by
      intro hae
      have : a = q ∨ a = otherEnd q := by
        rcases a with ⟨ea, _ | _⟩ <;> rcases q with ⟨eq, _ | _⟩ <;> simp_all [otherEnd]
      rcases this with rfl | rfl
      · exact hxq rfl
      · exact hends q hq hqa
    have hnext : Relation.ReflTransGen step q (otherEnd a) := hqa.tail (Or.inr ⟨rfl, hae⟩)
    refine ⟨⟨otherEnd a, glueMap_inl σ (haway _ hnext), hnext⟩, fun h => ?_⟩
    have h' := congrArg Subtype.val h
    simp [gluePair_val, glueMap_inl σ (haway _ hnext), otherEnd_ne] at h'

/-- If one of the two graphs has a bridge, the signed sum at vertices without loops is `0`. -/
theorem signedSum_eq_zero_of_hasBridge (hb : G.HasBridge ∨ G₂.HasBridge) (h₁ : G.IsLoopFreeAt d)
    (h₂ : G₂.IsLoopFreeAt d₂) : signedSum G G₂ d d₂ 𝕜 = 0 := by
  rw [signedSum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rcases hb with hb | hb
  · rw [glueClass_eq_zero_of_hasBridge hb h₁ h₂, smul_zero]
  · rw [glueClass_comm, glueClass_eq_zero_of_hasBridge hb h₂ h₁, smul_zero]

open Classical in
/-- The vertex product of two 3-graphs as a function, with the value `0` where it is not
defined. -/
noncomputable def vertexValue (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (G : RibbonThreeGraph E)
    (G₂ : RibbonThreeGraph E₂) : Space 𝕜 :=
  if h : ∃ x, IsVertexProduct 𝕜 G G₂ x then h.choose else 0

/-- The value of the function is the vertex product. -/
theorem isVertexProduct_vertexValue (h₁ : 0 < G.degree) (h₂ : 0 < G₂.degree) :
    IsVertexProduct 𝕜 G G₂ (vertexValue 𝕜 G G₂) := by
  have h := (existsUnique_isVertexProduct 𝕜 G G₂ h₁ h₂).exists
  rw [vertexValue, dif_pos h]
  exact h.choose_spec

/-- Without positive degrees the function is `0`. -/
theorem vertexValue_eq_zero_of_degree (h : ¬(0 < G.degree ∧ 0 < G₂.degree)) :
    vertexValue 𝕜 G G₂ = 0 :=
  dif_neg fun ⟨_, hx⟩ => h ⟨hx.1, hx.2.1⟩

/-- The vertex product with a graph that has a bridge is `0`. -/
theorem vertexValue_eq_zero_of_hasBridge (h : G.HasBridge ∨ G₂.HasBridge) :
    vertexValue 𝕜 G G₂ = 0 := by
  by_cases hd : 0 < G.degree ∧ 0 < G₂.degree
  · exact (isVertexProduct_vertexValue hd.1 hd.2).2.2.1 h
  · exact vertexValue_eq_zero_of_degree hd

/-- At every two vertices without loops the vertex product is the signed average, also for
graphs with bridges. -/
theorem vertexValue_eq (h₁ : 0 < G.degree) (h₂ : 0 < G₂.degree) (hl : G.IsLoopFreeAt d)
    (hl₂ : G₂.IsLoopFreeAt d₂) :
    vertexValue 𝕜 G G₂ = (1 / 6 : 𝕜) • signedSum G G₂ d d₂ 𝕜 := by
  by_cases hb : G.HasBridge ∨ G₂.HasBridge
  · rw [vertexValue_eq_zero_of_hasBridge hb, signedSum_eq_zero_of_hasBridge hb hl hl₂, smul_zero]
  · exact (isVertexProduct_vertexValue h₁ h₂).eq_smul_signedSum (not_or.1 hb).1 (not_or.1 hb).2
      d d₂

/-- The vertex product is commutative. -/
theorem vertexValue_comm : vertexValue 𝕜 G G₂ = vertexValue 𝕜 G₂ G := by
  by_cases hd : 0 < G.degree ∧ 0 < G₂.degree
  swap
  · rw [vertexValue_eq_zero_of_degree hd, vertexValue_eq_zero_of_degree fun h => hd h.symm]
  by_cases hb : G.HasBridge ∨ G₂.HasBridge
  · rw [vertexValue_eq_zero_of_hasBridge hb, vertexValue_eq_zero_of_hasBridge hb.symm]
  obtain ⟨hb₁, hb₂⟩ := not_or.1 hb
  obtain ⟨e⟩ := nonempty_of_degree_pos hd.1
  obtain ⟨e₂⟩ := nonempty_of_degree_pos hd.2
  have hl := G.isLoopFreeAt_of_not_hasBridge hb₁ (e, false)
  have hl₂ := G₂.isLoopFreeAt_of_not_hasBridge hb₂ (e₂, false)
  rw [vertexValue_eq hd.1 hd.2 hl hl₂, vertexValue_eq hd.2 hd.1 hl₂ hl, signedSum_comm]

omit [CharZero 𝕜] in
/-- An isomorphism carries glued graphs to glued graphs. -/
theorem glueClass_map (f : E × Bool ≃ E' × Bool) (hf : ∀ a, f (otherEnd a) = otherEnd (f a))
    (hfrot : ∀ a, f (G.rot a) = G'.rot (f a)) (h₁ : G.IsLoopFreeAt d)
    (h₂ : G₂.IsLoopFreeAt d₂) (h₁' : G'.IsLoopFreeAt (f d)) (σ : Equiv.Perm (Fin 3)) :
    glueClass G' G₂ (f d) d₂ 𝕜 σ = glueClass G G₂ d d₂ 𝕜 σ := by
  rw [glueClass, glueClass, dif_pos ⟨h₁', h₂⟩, dif_pos ⟨h₁, h₂⟩]
  let e : Kept G G₂ d d₂ ≃ Kept G' G₂ (f d) d₂ :=
    (Equiv.sumCongr f (Equiv.refl _)).subtypeEquiv fun x => by
      rcases x with a | b
      · simp only [IsKept, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
        rw [sameCycle_iff_of_semiconj f G.rot G'.rot hfrot]
      · rfl
  have hpow : ∀ i, f (G.freeEnd d i) = G'.freeEnd (f d) i := fun i => by
    rw [freeEnd, freeEnd, hf, ← zpow_natCast, ← zpow_natCast,
      apply_zpow_of_semiconj f G.rot G'.rot hfrot]
  refine (modelClass_congr e (fun x => Subtype.ext ?_) fun x => Subtype.ext ?_).symm
  · obtain ⟨a | b, hx⟩ := x <;>
      simp only [e, Equiv.subtypeEquiv_apply, Equiv.sumCongr_apply, gluePair_val]
    · rcases G.exists_freeEnd_or_not_sameCycle d a with ⟨i, rfl⟩ | ha
      · simp only [glueMap_freeEnd_left, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
        rw [hpow, glueMap_freeEnd_left]
      · have ha' : ¬G'.rot.SameCycle (f d) (otherEnd (f a)) := by
          rwa [← hf, sameCycle_iff_of_semiconj f G.rot G'.rot hfrot]
        simp [glueMap_inl σ ha, glueMap_inl σ ha', hf]
    · rcases G₂.exists_freeEnd_or_not_sameCycle d₂ b with ⟨i, rfl⟩ | hb
      · simp [glueMap_freeEnd_right, hpow]
      · simp [glueMap_inr σ hb]
  · obtain ⟨a | b, hx⟩ := x
    · exact congrArg Sum.inl (hfrot a)
    · rfl

/-- Isomorphic graphs have the same vertex product with any graph. -/
theorem vertexValue_eq_of_isIso (h : G.IsIso G') :
    vertexValue 𝕜 G G₂ = vertexValue 𝕜 G' G₂ := by
  obtain ⟨f, hf, hfrot⟩ := h
  have hdeg : G.degree = G'.degree := by
    rw [degree, degree, Vertex, Vertex,
      card_quotient_sameCycle_eq_of_semiconj f G.rot G'.rot hfrot]
  by_cases hd : 0 < G.degree ∧ 0 < G₂.degree
  swap
  · rw [vertexValue_eq_zero_of_degree hd, vertexValue_eq_zero_of_degree (hdeg ▸ hd)]
  by_cases hb₂ : G₂.HasBridge
  · rw [vertexValue_eq_zero_of_hasBridge (Or.inr hb₂),
      vertexValue_eq_zero_of_hasBridge (Or.inr hb₂)]
  obtain ⟨e⟩ := nonempty_of_degree_pos hd.1
  obtain ⟨e₂⟩ := nonempty_of_degree_pos hd.2
  have hl₂ := G₂.isLoopFreeAt_of_not_hasBridge hb₂ (e₂, false)
  have hiff : ∀ a, G'.IsLoopFreeAt (f a) ↔ G.IsLoopFreeAt a := fun a => by
    refine forall_congr' fun i => not_congr ?_
    rw [← sameCycle_iff_of_semiconj f G.rot G'.rot hfrot a (G.freeEnd a i), freeEnd, freeEnd, hf,
      ← zpow_natCast, ← zpow_natCast, apply_zpow_of_semiconj f G.rot G'.rot hfrot]
  by_cases hb : G.HasBridge ∧ G'.HasBridge
  · rw [vertexValue_eq_zero_of_hasBridge (Or.inl hb.1),
      vertexValue_eq_zero_of_hasBridge (Or.inl hb.2)]
  have hl : G.IsLoopFreeAt (e, false) := by
    rcases not_and_or.1 hb with hb | hb
    · exact G.isLoopFreeAt_of_not_hasBridge hb _
    · exact (hiff _).1 (G'.isLoopFreeAt_of_not_hasBridge hb _)
  rw [vertexValue_eq hd.1 hd.2 hl hl₂, vertexValue_eq (hdeg ▸ hd.1) hd.2 ((hiff _).2 hl) hl₂,
    signedSum, signedSum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by
    rw [glueClass_map f hf hfrot hl hl₂ ((hiff _).2 hl)]

end

section Moves

variable {E E₂ : Type*} [Finite E] [Finite E₂] [DecidableEq E] [DecidableEq E₂]
  {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
  {G H : RibbonThreeGraph E} {G₂ : RibbonThreeGraph E₂} {d : E × Bool} {d₂ : E₂ × Bool}

omit [DecidableEq E] in
/-- A reattachment that fixes the vertex of `d` keeps its half-edges and free ends. -/
theorem reattach_away (t : Equiv.Perm (E × Bool))
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reattach t)
    (hfix : ∀ a, G.rot.SameCycle d a → t a = a) :
    (∀ a, H.rot.SameCycle d a ↔ G.rot.SameCycle d a) ∧
      (∀ i, H.freeEnd d i = G.freeEnd d i) ∧ (∀ a, H.rot (t a) = t (G.rot a)) := by
  have hrot : ∀ a, t (G.rot a) = H.rot (t a) := fun a => by
    rw [hH]
    simp [TrivalentRibbonGraph.reattach]
  have hsc : ∀ a, H.rot.SameCycle d (t a) ↔ G.rot.SameCycle d a := fun a => by
    conv_lhs => rw [← hfix d (Equiv.Perm.SameCycle.refl _ _)]
    exact sameCycle_iff_of_semiconj t G.rot H.rot hrot d a
  refine ⟨fun a => ⟨fun h => ?_, fun h => ?_⟩, fun i => ?_, fun a => (hrot a).symm⟩
  · obtain ⟨b, rfl⟩ := t.surjective a
    rwa [hfix b ((hsc b).1 h), ← hsc b]
  · rw [← hfix a h]
    exact (hsc a).2 h
  · rw [freeEnd, freeEnd, ← hfix _ (G.toTrivalentRibbonGraph.sameCycle_rot_pow d i),
      ← zpow_natCast, ← zpow_natCast, apply_zpow_of_semiconj t G.rot H.rot hrot,
      hfix d (Equiv.Perm.SameCycle.refl _ _)]

omit [DecidableEq E] [DecidableEq E₂] [CharZero 𝕜] in
/-- Reattaching away from the vertex of `d` moves the glued graph through the same
permutation. -/
theorem glueClass_reattach (t : Equiv.Perm (E × Bool))
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reattach t)
    (hfix : ∀ a, G.rot.SameCycle d a → t a = a) (h₁ : G.IsLoopFreeAt d)
    (h₂ : G₂.IsLoopFreeAt d₂) (σ : Equiv.Perm (Fin 3)) (T : Equiv.Perm (Kept G G₂ d d₂))
    (hT : ∀ x, (T x).1 = Sum.map t id x.1) :
    glueClass H G₂ d d₂ 𝕜 σ =
      twistClass 𝕜 (keptRot G G₂ d d₂) (gluePair h₁ h₂ σ) T := by
  obtain ⟨hsc, hfree, hrot⟩ := reattach_away t hH hfix
  have h₁' : H.IsLoopFreeAt d := fun i h => h₁ i (by rwa [← hfree, ← hsc])
  rw [glueClass, dif_pos ⟨h₁', h₂⟩, twistClass]
  let e : Kept H G₂ d d₂ ≃ Kept G G₂ d d₂ :=
    (Equiv.refl _).subtypeEquiv fun x => by
      rcases x with a | b
      · simp [IsKept, hsc]
      · rfl
  refine modelClass_congr e (fun x => Subtype.ext ?_) fun x => Subtype.ext ?_
  · obtain ⟨a | b, hx⟩ := x <;>
      simp only [e, Equiv.subtypeEquiv_apply, Equiv.refl_apply, gluePair_val]
    · rcases G.exists_freeEnd_or_not_sameCycle d a with ⟨i, rfl⟩ | ha
      · rw [glueMap_freeEnd_left, ← hfree, glueMap_freeEnd_left]
      · rw [glueMap_inl σ ha, glueMap_inl σ (by rwa [hsc])]
    · rcases G₂.exists_freeEnd_or_not_sameCycle d₂ b with ⟨i, rfl⟩ | hb
      · rw [glueMap_freeEnd_right, glueMap_freeEnd_right, hfree]
      · rw [glueMap_inr σ hb, glueMap_inr σ hb]
  · obtain ⟨y, hy⟩ := T.surjective (e x)
    rw [← hy, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, hT, keptRot_val]
    change Sum.map H.rot G₂.rot x.1 = _
    have hx : x.1 = Sum.map t id y.1 := by rw [← hT, hy]; rfl
    rw [hx]
    obtain ⟨a | b, _⟩ := y
    · exact congrArg Sum.inl (hrot a)
    · rfl

omit [DecidableEq E] in
/-- The number of vertices does not change under reattaching. -/
theorem degree_reattach (t : Equiv.Perm (E × Bool))
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reattach t) :
    H.degree = G.degree := by
  rw [degree, degree, Vertex, Vertex, card_quotient_sameCycle_eq_of_semiconj t G.rot H.rot]
  intro a
  rw [hH]
  simp [TrivalentRibbonGraph.reattach]

/-- A swap of kept half-edges of the first graph. -/
theorem swap_kept_val {a b : E × Bool} (ha : ¬G.rot.SameCycle d a) (hb : ¬G.rot.SameCycle d b)
    (x : Kept G G₂ d d₂) :
    (Equiv.swap (⟨.inl a, ha⟩ : Kept G G₂ d d₂) ⟨.inl b, hb⟩ x).1 =
      Sum.map (Equiv.swap a b) id x.1 := by
  rw [Subtype.val_injective.map_swap]
  obtain ⟨c | c, _⟩ := x
  · exact (Sum.inl_injective.map_swap a b c).symm
  · exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

/-- Reversing the order at a vertex other than that of `d` changes the sign of the vertex
product. -/
theorem vertexValue_reverseAt_away (x : E × Bool) (hxd : ¬G.rot.SameCycle d x)
    (hl : G.IsLoopFreeAt d) (hl₂ : G₂.IsLoopFreeAt d₂) (h₁ : 0 < G.degree) (h₂ : 0 < G₂.degree)
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reverseAt x) :
    vertexValue 𝕜 G G₂ + vertexValue 𝕜 H G₂ = 0 := by
  classical
  set t := Equiv.swap (G.rot x) (G.rot (G.rot x)) with ht
  have hk1 : ¬G.rot.SameCycle d (G.rot x) := by rwa [Equiv.Perm.sameCycle_apply_right]
  have hk2 : ¬G.rot.SameCycle d (G.rot (G.rot x)) := by rwa [Equiv.Perm.sameCycle_apply_right]
  have hfix : ∀ a, G.rot.SameCycle d a → t a = a := fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hk1 (e ▸ ha)) (fun e => hk2 (e ▸ ha))
  obtain ⟨hsc, hfree, -⟩ := reattach_away t hH hfix
  have hl' : H.IsLoopFreeAt d := fun i h => hl i (by rwa [← hfree, ← hsc])
  rw [vertexValue_eq h₁ h₂ hl hl₂, vertexValue_eq (degree_reattach t hH ▸ h₁) h₂ hl' hl₂,
    signedSum, signedSum, ← smul_add, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun σ _ => ?_, smul_zero]
  set R := keptRot G G₂ d d₂
  let X : Kept G G₂ d d₂ := ⟨.inl x, hxd⟩
  have hT : ∀ y, (Equiv.swap (R X) (R (R X)) y).1 = Sum.map t id y.1 :=
    fun y => swap_kept_val hk1 hk2 y
  have key := twistClass_mul_swap (R := 𝕜) (rot := R) (pair := gluePair hl hl₂ σ) 1 X
  rw [one_mul] at key
  rw [← smul_add, glueClass_reattach t hH hfix hl hl₂ σ _ hT, key, glueClass,
    dif_pos ⟨hl, hl₂⟩, twistClass, one_mul, inv_one, mul_one, add_neg_cancel, smul_zero]

/-- The IHX relation away from the vertex of `d` passes to the vertex product. -/
theorem vertexValue_ihx_away {X : RibbonThreeGraph E} (x : E × Bool)
    (hne : ¬G.rot.SameCycle x (otherEnd x)) (hxd : ¬G.rot.SameCycle d x)
    (hyd : ¬G.rot.SameCycle d (otherEnd x)) (hl : G.IsLoopFreeAt d)
    (hl₂ : G₂.IsLoopFreeAt d₂) (h₁ : 0 < G.degree) (h₂ : 0 < G₂.degree)
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxH x)
    (hX : X.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxX x) :
    vertexValue 𝕜 G G₂ - vertexValue 𝕜 H G₂ + vertexValue 𝕜 X G₂ = 0 := by
  classical
  set a := G.rot x with ha
  set b := G.rot a with hb
  set c := G.rot (otherEnd x) with hc
  set e := G.rot c with he
  have ka : ¬G.rot.SameCycle d a := by rwa [ha, Equiv.Perm.sameCycle_apply_right]
  have kb : ¬G.rot.SameCycle d b := by rwa [hb, Equiv.Perm.sameCycle_apply_right]
  have kc : ¬G.rot.SameCycle d c := by rwa [hc, Equiv.Perm.sameCycle_apply_right]
  have ke : ¬G.rot.SameCycle d e := by rwa [he, Equiv.Perm.sameCycle_apply_right]
  set tH := Equiv.swap a b * Equiv.swap b c * Equiv.swap c e with htH
  set tX := Equiv.swap b c * Equiv.swap c e with htX
  have away : ∀ {z w}, G.rot.SameCycle d z → ¬G.rot.SameCycle d w → z ≠ w :=
    fun hz hw h => hw (by rwa [← h])
  have hfixX : ∀ z, G.rot.SameCycle d z → tX z = z := fun z hz => by
    simp [htX, Equiv.swap_apply_of_ne_of_ne (away hz kc) (away hz ke),
      Equiv.swap_apply_of_ne_of_ne (away hz kb) (away hz kc)]
  have hfixH : ∀ z, G.rot.SameCycle d z → tH z = z := fun z hz => by
    rw [htH, mul_assoc, ← htX, Equiv.Perm.mul_apply, hfixX z hz,
      Equiv.swap_apply_of_ne_of_ne (away hz ka) (away hz kb)]
  obtain ⟨hscH, hfreeH, -⟩ := reattach_away tH hH hfixH
  obtain ⟨hscX, hfreeX, -⟩ := reattach_away tX hX hfixX
  have hlH : H.IsLoopFreeAt d := fun i h => hl i (by rwa [← hfreeH, ← hscH])
  have hlX : X.IsLoopFreeAt d := fun i h => hl i (by rwa [← hfreeX, ← hscX])
  rw [vertexValue_eq h₁ h₂ hl hl₂, vertexValue_eq (degree_reattach tH hH ▸ h₁) h₂ hlH hl₂,
    vertexValue_eq (degree_reattach tX hX ▸ h₁) h₂ hlX hl₂, signedSum, signedSum, signedSum,
    ← smul_sub, ← smul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun σ _ => ?_, smul_zero]
  rw [← smul_sub, ← smul_add]
  set R := keptRot G G₂ d d₂
  let U : Kept G G₂ d d₂ := ⟨.inl x, hxd⟩
  let V : Kept G G₂ d d₂ := ⟨.inl (otherEnd x), hyd⟩
  have hUV : gluePair hl hl₂ σ U = V := Subtype.ext (glueMap_inl σ hyd)
  have hsame : ¬R.SameCycle U V := by
    intro hs
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    have key : ∀ m : ℕ, ((R ^ m) U).1 = .inl ((G.rot ^ m) x) := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, keptRot_val, ih]
        rfl
    exact hne ⟨n, Sum.inl.inj ((key n).symm.trans (congrArg Subtype.val hn))⟩
  have key := twistClass_ihx (R := 𝕜) (rot := R) (pair := gluePair hl hl₂ σ) 1 U V hUV hsame
  have hTX : ∀ y, ((Equiv.swap (R (R U)) (R V) * Equiv.swap (R V) (R (R V))) y).1 =
      Sum.map tX id y.1 := fun y => by
    rw [Equiv.Perm.mul_apply]
    refine (swap_kept_val kb kc _).trans ?_
    rw [show (Equiv.swap (R V) (R (R V)) y).1 = _ from swap_kept_val kc ke y, Sum.map_map]
    obtain ⟨z | z, _⟩ := y <;> rfl
  have hTH : ∀ y, ((Equiv.swap (R U) (R (R U)) * Equiv.swap (R (R U)) (R V) *
      Equiv.swap (R V) (R (R V))) y).1 = Sum.map tH id y.1 := fun y => by
    rw [mul_assoc, Equiv.Perm.mul_apply]
    refine (swap_kept_val ka kb _).trans ?_
    rw [hTX, Sum.map_map]
    obtain ⟨z | z, _⟩ := y <;> rfl
  rw [one_mul, one_mul] at key
  rw [glueClass_reattach tH hH hfixH hl hl₂ σ _ hTH, glueClass_reattach tX hX hfixX hl hl₂ σ _ hTX,
    glueClass, dif_pos ⟨hl, hl₂⟩]
  rw [twistClass, one_mul, inv_one, mul_one] at key
  rw [key, smul_zero]

end Moves

section Space

variable {E₂ : Type*} [Finite E₂] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {G₂ : RibbonThreeGraph E₂}
  {n : ℕ}

/-- A 3-graph on `Fin n` whose half-edges all lie among those of two given vertices has at most
three edges. -/
theorem le_three_of_forall_sameCycle (G : RibbonThreeGraph (Fin n)) (x y : Fin n × Bool)
    (h : ∀ a, G.rot.SameCycle x a ∨ G.rot.SameCycle y a) : n ≤ 3 := by
  classical
  have hsub : (Finset.univ : Finset (Fin n × Bool)) ⊆
      Finset.univ.image (fun p : Fin 3 × Bool =>
        (G.rot ^ (p.1 : ℕ)) (if p.2 then y else x)) := fun a _ => by
    rcases h a with ha | ha <;> obtain ⟨i, hi⟩ := (G.sameCycle_iff_exists_pow _ _).1 ha
    · exact Finset.mem_image.2 ⟨(i, false), Finset.mem_univ _, by simpa using hi⟩
    · exact Finset.mem_image.2 ⟨(i, true), Finset.mem_univ _, by simpa using hi⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp at this
  omega

/-- A non-empty 3-graph has at least three edges: the rotation and the edges divide the number
of half-edges by three and by two. -/
theorem three_le_of_pos (G : RibbonThreeGraph (Fin n)) (hn : 0 < n) : 3 ≤ n := by
  classical
  by_contra h
  obtain ⟨x, hx⟩ : ∃ x : Fin n × Bool, x = (⟨0, hn⟩, false) := ⟨_, rfl⟩
  have hinj : Function.Injective fun i : Fin 3 => (G.rot ^ (i : ℕ)) x :=
    fun _ _ => G.toTrivalentRibbonGraph.rot_pow_injective x
  have h3 := Fintype.card_le_of_injective _ hinj
  simp at h3
  obtain rfl : n = 2 := by omega
  obtain ⟨y, -, hy⟩ : ∃ y ∈ (Finset.univ : Finset (Fin 2 × Bool)),
      y ∉ Finset.univ.image fun i : Fin 3 => (G.rot ^ (i : ℕ)) x :=
    Finset.exists_mem_notMem_of_card_lt_card (by
      rw [Finset.card_image_of_injective _ hinj]
      simp)
  have hy' : ¬G.rot.SameCycle x y := fun hs => by
    obtain ⟨i, hi⟩ := (G.sameCycle_iff_exists_pow x y).1 hs
    exact hy (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have hinj' : Function.Injective fun p : Fin 3 × Bool =>
      (G.rot ^ (p.1 : ℕ)) (if p.2 then y else x) := by
    rintro ⟨i, bi⟩ ⟨j, bj⟩ hij
    have hb : bi = bj := by
      have h1 : ∀ (z : Fin 2 × Bool) (k : Fin 3), G.rot.SameCycle z ((G.rot ^ (k : ℕ)) z) :=
        fun z k => G.toTrivalentRibbonGraph.sameCycle_rot_pow z k
      cases bi <;> cases bj <;> simp only [Bool.false_eq_true, if_false, if_true] at hij <;>
        first | rfl | exact (hy' ((h1 x _).trans (by rw [hij]; exact (h1 y _).symm))).elim |
          exact (hy' ((h1 x _).trans (by rw [← hij]; exact (h1 y _).symm))).elim
    subst hb
    exact Prod.ext (G.toTrivalentRibbonGraph.rot_pow_injective _ hij) rfl
  have h6 := Fintype.card_le_of_injective _ hinj'
  simp at h6

/-- A 3-graph of positive degree has a vertex apart from a given one. -/
theorem exists_not_sameCycle (G : RibbonThreeGraph (Fin n)) (h : 0 < G.degree) (x : Fin n × Bool) :
    ∃ y, ¬G.rot.SameCycle x y := by
  by_contra hcon
  push Not at hcon
  have : Subsingleton G.Vertex := ⟨fun u v => by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep u
    obtain ⟨v, rfl⟩ := Quotient.exists_rep v
    exact Quotient.sound ((hcon u).symm.trans (hcon v))⟩
  have hle : Nat.card G.Vertex ≤ 1 := Finite.card_le_one_iff_subsingleton.2 this
  rw [degree] at h
  omega

/-- Reversing the order at a vertex is an involution. -/
theorem eq_reverseAt_of_eq_reverseAt {G H : RibbonThreeGraph (Fin n)} {x : Fin n × Bool}
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reverseAt x) :
    G.toTrivalentRibbonGraph = H.toTrivalentRibbonGraph.reverseAt x := by
  have hx1 : Equiv.swap (G.rot x) (G.rot (G.rot x)) x = x :=
    Equiv.swap_apply_of_ne_of_ne (G.rot_ne x).symm (G.toTrivalentRibbonGraph.rot_rot_ne x).symm
  have e1 : H.rot x = G.rot (G.rot x) := by
    rw [hH]
    simp [TrivalentRibbonGraph.reverseAt, TrivalentRibbonGraph.reattach, hx1]
  have e2 : H.rot (G.rot (G.rot x)) = G.rot x := by
    rw [hH]
    simp [TrivalentRibbonGraph.reverseAt, TrivalentRibbonGraph.reattach]
  have hext : ∀ Γ Γ' : TrivalentRibbonGraph (Fin n), Γ.rot = Γ'.rot → Γ = Γ' := by
    rintro ⟨r, _, _⟩ ⟨r', _, _⟩ h
    cases h
    rfl
  refine hext _ _ (Equiv.ext fun z => ?_)
  change G.rot z = Equiv.swap (H.rot x) (H.rot (H.rot x))
    (H.rot ((Equiv.swap (H.rot x) (H.rot (H.rot x))).symm z))
  rw [e1, e2, Equiv.swap_comm (G.rot (G.rot x)) (G.rot x), hH]
  simp [TrivalentRibbonGraph.reverseAt, TrivalentRibbonGraph.reattach]

/-- Reversing the order at a vertex changes the sign of the vertex product with any graph. -/
theorem vertexValue_reverseAt {G H : RibbonThreeGraph (Fin n)} (x : Fin n × Bool)
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reverseAt x) :
    vertexValue 𝕜 G G₂ + vertexValue 𝕜 H G₂ = 0 := by
  classical
  have hdeg : H.degree = G.degree := degree_reattach _ hH
  by_cases hd : 0 < G.degree ∧ 0 < G₂.degree
  swap
  · rw [vertexValue_eq_zero_of_degree hd, vertexValue_eq_zero_of_degree (hdeg.symm ▸ hd),
      add_zero]
  by_cases hb₂ : G₂.HasBridge
  · rw [vertexValue_eq_zero_of_hasBridge (Or.inr hb₂),
      vertexValue_eq_zero_of_hasBridge (Or.inr hb₂), add_zero]
  obtain ⟨e₂⟩ := nonempty_of_degree_pos hd.2
  have hl₂ := G₂.isLoopFreeAt_of_not_hasBridge hb₂ (e₂, false)
  have main : ∀ G H : RibbonThreeGraph (Fin n),
      H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reverseAt x → 0 < G.degree →
      ¬G.HasBridge → vertexValue 𝕜 G G₂ + vertexValue 𝕜 H G₂ = 0 := by
    intro G H hH hG hb
    obtain ⟨y, hy⟩ := exists_not_sameCycle G hG x
    exact vertexValue_reverseAt_away x (fun h => hy h.symm)
      (G.isLoopFreeAt_of_not_hasBridge hb y) hl₂ hG hd.2 hH
  by_cases hb : G.HasBridge
  · by_cases hbH : H.HasBridge
    · rw [vertexValue_eq_zero_of_hasBridge (Or.inl hb),
        vertexValue_eq_zero_of_hasBridge (Or.inl hbH), add_zero]
    · rw [add_comm]
      exact main H G (eq_reverseAt_of_eq_reverseAt hH) (hdeg ▸ hd.1) hbH
  · exact main G H hH hd.1 hb

/-- The vertex products of the 3-graphs with three edges are multiples of that of the planar
theta graph by their cross product weights. -/
theorem six_smul_vertexValue_fin_three (G : RibbonThreeGraph (Fin 3)) :
    (6 : 𝕜) • vertexValue 𝕜 G G₂ = -((G.toTrivalentRibbonGraph.penrose : ℤ) : 𝕜) •
      vertexValue 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta) G₂ := by
  rcases G.toTrivalentRibbonGraph.penrose_fin_three with h | h | h
  · rw [vertexValue_eq_of_isIso (isIso_of_penrose_eq G (ofFinThree TrivalentRibbonGraph.planarTheta)
      (h.trans TrivalentRibbonGraph.penrose_planarTheta.symm)), h]
    norm_num
  · rw [vertexValue_eq_of_isIso (isIso_of_penrose_eq G
      (ofFinThree TrivalentRibbonGraph.twistedTheta)
      (h.trans TrivalentRibbonGraph.penrose_twistedTheta.symm)), h,
      eq_neg_of_add_eq_zero_right (vertexValue_reverseAt (𝕜 := 𝕜) (G₂ := G₂)
        (G := ofFinThree TrivalentRibbonGraph.planarTheta)
        (H := ofFinThree TrivalentRibbonGraph.twistedTheta) (0, true)
        TrivalentRibbonGraph.planarTheta_reverseAt.symm)]
    norm_num
  · have hb : (ofFinThree TrivalentRibbonGraph.dumbbell).HasBridge :=
      ⟨1, TrivalentRibbonGraph.dumbbell_bridge⟩
    rw [vertexValue_eq_of_isIso (isIso_of_penrose_eq G (ofFinThree TrivalentRibbonGraph.dumbbell)
      (h.trans TrivalentRibbonGraph.penrose_dumbbell.symm)), h,
      vertexValue_eq_zero_of_hasBridge (Or.inl hb)]
    simp

/-- The IHX relation passes to the vertex product with any graph. -/
theorem vertexValue_ihx {G H X : RibbonThreeGraph (Fin n)} (x : Fin n × Bool)
    (hne : ¬G.rot.SameCycle x (otherEnd x))
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxH x)
    (hX : X.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxX x) :
    vertexValue 𝕜 G G₂ - vertexValue 𝕜 H G₂ + vertexValue 𝕜 X G₂ = 0 := by
  classical
  by_cases hn : n ≤ 3
  · obtain rfl : n = 3 := le_antisymm hn (three_le_of_pos G (Fin.pos x.1))
    apply (smul_right_injective (Space 𝕜) (by norm_num : (6 : 𝕜) ≠ 0))
    simp only [smul_add, smul_sub, smul_zero, six_smul_vertexValue_fin_three]
    rw [← sub_smul, ← add_smul, hH, hX]
    have hw : ((G.toTrivalentRibbonGraph.penrose : ℤ) : 𝕜) -
        ((G.toTrivalentRibbonGraph.ihxH x).penrose : ℤ) +
        ((G.toTrivalentRibbonGraph.ihxX x).penrose : ℤ) = 0 := by
      exact_mod_cast G.toTrivalentRibbonGraph.penrose_ihx x hne
    rw [← neg_eq_zero, ← neg_smul]
    convert zero_smul 𝕜 _ using 2
    rw [← hw]
    ring
  have hdH : H.degree = G.degree := degree_reattach _ hH
  have hdX : X.degree = G.degree := degree_reattach _ hX
  by_cases hd : 0 < G.degree ∧ 0 < G₂.degree
  swap
  · rw [vertexValue_eq_zero_of_degree hd, vertexValue_eq_zero_of_degree (hdH.symm ▸ hd),
      vertexValue_eq_zero_of_degree (hdX.symm ▸ hd), sub_zero, add_zero]
  by_cases hb₂ : G₂.HasBridge
  · simp only [vertexValue_eq_zero_of_hasBridge (Or.inr hb₂), sub_zero, add_zero]
  by_cases hb : G.HasBridge ∧ H.HasBridge ∧ X.HasBridge
  · rw [vertexValue_eq_zero_of_hasBridge (Or.inl hb.1),
      vertexValue_eq_zero_of_hasBridge (Or.inl hb.2.1),
      vertexValue_eq_zero_of_hasBridge (Or.inl hb.2.2), sub_zero, add_zero]
  obtain ⟨e₂⟩ := nonempty_of_degree_pos hd.2
  obtain ⟨d, hxd, hyd⟩ : ∃ d, ¬G.rot.SameCycle d x ∧ ¬G.rot.SameCycle d (otherEnd x) := by
    by_contra hcon
    push Not at hcon
    exact hn (le_three_of_forall_sameCycle G x (otherEnd x) fun a => by
      by_cases h : G.rot.SameCycle x a
      exacts [Or.inl h, Or.inr (hcon a fun h' => h h'.symm).symm])
  set a := G.rot x with ha
  set b := G.rot a with hb'
  set c := G.rot (otherEnd x) with hc
  set e := G.rot c with he
  have away : ∀ {z w}, G.rot.SameCycle d z → ¬G.rot.SameCycle d w → z ≠ w :=
    fun hz hw h => hw (by rwa [← h])
  have ka : ¬G.rot.SameCycle d a := by rwa [ha, Equiv.Perm.sameCycle_apply_right]
  have kb : ¬G.rot.SameCycle d b := by rwa [hb', Equiv.Perm.sameCycle_apply_right]
  have kc : ¬G.rot.SameCycle d c := by rwa [hc, Equiv.Perm.sameCycle_apply_right]
  have ke : ¬G.rot.SameCycle d e := by rwa [he, Equiv.Perm.sameCycle_apply_right]
  have hfixX : ∀ z, G.rot.SameCycle d z → (Equiv.swap b c * Equiv.swap c e) z = z :=
    fun z hz => by
      simp [Equiv.swap_apply_of_ne_of_ne (away hz kc) (away hz ke),
        Equiv.swap_apply_of_ne_of_ne (away hz kb) (away hz kc)]
  have hfixH : ∀ z, G.rot.SameCycle d z →
      (Equiv.swap a b * Equiv.swap b c * Equiv.swap c e) z = z := fun z hz => by
    rw [mul_assoc, Equiv.Perm.mul_apply, hfixX z hz,
      Equiv.swap_apply_of_ne_of_ne (away hz ka) (away hz kb)]
  obtain ⟨hscH, hfreeH, -⟩ := reattach_away _ hH hfixH
  obtain ⟨hscX, hfreeX, -⟩ := reattach_away _ hX hfixX
  have hl : G.IsLoopFreeAt d := by
    rcases not_and_or.1 hb with hb | hb
    · exact G.isLoopFreeAt_of_not_hasBridge hb d
    rcases not_and_or.1 hb with hb | hb
    · exact fun i h => H.isLoopFreeAt_of_not_hasBridge hb d i (by rwa [hfreeH, hscH])
    · exact fun i h => X.isLoopFreeAt_of_not_hasBridge hb d i (by rwa [hfreeX, hscX])
  exact vertexValue_ihx_away x hne hxd hyd hl
    (G₂.isLoopFreeAt_of_not_hasBridge hb₂ (e₂, false)) hd.1 hd.2 hH hX

variable (𝕜) in
/-- The vertex product with a fixed graph on the right, as a linear map on the free module on
the 3-graphs, vanishes on the relations. -/
theorem linearCombination_vertexValue_relator (G₂ : RibbonThreeGraph E₂)
    (r : (Σ n : ℕ, RibbonThreeGraph (Fin n)) →₀ 𝕜) (hr : r ∈ spaceRelators 𝕜) :
    Finsupp.linearCombination 𝕜 (fun p => vertexValue 𝕜 p.2 G₂) r = 0 := by
  rcases hr with ⟨n, n', G, G', h, rfl⟩ | ⟨n, G, G', d, h, rfl⟩ | ⟨n, G, H, X, d, hd, hH, hX, rfl⟩
  · simp [vertexValue_eq_of_isIso (𝕜 := 𝕜) (G₂ := G₂) h]
  · simpa using vertexValue_reverseAt (𝕜 := 𝕜) (G₂ := G₂) d h
  · simpa using vertexValue_ihx (𝕜 := 𝕜) (G₂ := G₂) d hd hH hX

variable (𝕜) in
/-- The vertex product extends to a bilinear map on the space of 3-graphs: there is a bilinear
map whose value at the classes of two 3-graphs of positive degree is their vertex product. In
particular the vertex product respects the antisymmetry and IHX relations in either argument. -/
theorem exists_bilinear_isVertexProduct :
    ∃ L : Space 𝕜 →ₗ[𝕜] Space 𝕜 →ₗ[𝕜] Space 𝕜,
      ∀ (n₁ n₂ : ℕ) (G₁ : RibbonThreeGraph (Fin n₁)) (G₂ : RibbonThreeGraph (Fin n₂)),
        0 < G₁.degree → 0 < G₂.degree →
          IsVertexProduct 𝕜 G₁ G₂ (L (Space.mk 𝕜 G₁) (Space.mk 𝕜 G₂)) := by
  let row : (Σ n : ℕ, RibbonThreeGraph (Fin n)) → (Space 𝕜 →ₗ[𝕜] Space 𝕜) := fun q =>
    (Submodule.span 𝕜 (spaceRelators 𝕜)).liftQ
      (Finsupp.linearCombination 𝕜 fun p => vertexValue 𝕜 p.2 q.2)
      (Submodule.span_le.2 fun r hr =>
        LinearMap.mem_ker.2 (linearCombination_vertexValue_relator 𝕜 q.2 r hr))
  have hrow : ∀ q n (G : RibbonThreeGraph (Fin n)),
      row q (Space.mk 𝕜 G) = vertexValue 𝕜 G q.2 := fun q n G => by
    simp [row, Space.mk]
  have hker : ∀ r ∈ spaceRelators 𝕜, Finsupp.linearCombination 𝕜 row r = 0 := by
    intro r hr
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun p c => ?_)
    have h := linearCombination_vertexValue_relator 𝕜 p.2 r hr
    have e : (Finsupp.linearCombination 𝕜 row r) (Space.mk 𝕜 p.2) =
        Finsupp.linearCombination 𝕜 (fun q => vertexValue 𝕜 q.2 p.2) r := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun q _ => by rw [hrow, vertexValue_comm]
    rw [h, Space.mk] at e
    have hs : (Finsupp.single p c : (Σ n : ℕ, RibbonThreeGraph (Fin n)) →₀ 𝕜) =
        c • Finsupp.single p 1 := by rw [Finsupp.smul_single', mul_one]
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply]
    rw [hs, Submodule.Quotient.mk_smul, map_smul, e, smul_zero]
  refine ⟨(Submodule.span 𝕜 (spaceRelators 𝕜)).liftQ (Finsupp.linearCombination 𝕜 row)
    (Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 (hker r hr)),
    fun n₁ n₂ G₁ G₂ h₁ h₂ => ?_⟩
  have hval : (Submodule.span 𝕜 (spaceRelators 𝕜)).liftQ (Finsupp.linearCombination 𝕜 row)
      (Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 (hker r hr)) (Space.mk 𝕜 G₁)
      (Space.mk 𝕜 G₂) = vertexValue 𝕜 G₁ G₂ := by
    simp only [Space.mk, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
    exact (hrow ⟨n₁, G₁⟩ n₂ G₂).trans vertexValue_comm
  rw [hval]
  exact isVertexProduct_vertexValue h₁ h₂

end Space

end RibbonThreeGraph
