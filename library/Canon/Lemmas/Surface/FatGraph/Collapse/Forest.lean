/-
Collapsing a forest and subdividing is induced by a homeomorphism of the thickenings.
-/
import Canon.Lemmas.Surface.FatGraph.Collapse.EdgeWalk
import Canon.Lemmas.Surface.FatGraph.SubdivisionHomeomorph

/-!
# Collapsing forests

A map of graphs which collapses the edges of a forest and cuts the other edges into the darts of
the target, keeping the boundary cycles, is induced by a homeomorphism of the thickenings.  The
forest is given by a height on the vertices: every collapsed edge climbs, and from one vertex at
most one of them climbs.

* `Surface.FatGraph.WalkMap.IsInducedBy.of_comp`: a map whose composite with an induced one is
  induced is induced.
* `Surface.FatGraph.WalkMap.IsForestCollapse`: such maps.
* `Surface.FatGraph.WalkMap.IsForestCollapse.exists_isInducedBy`: they are induced.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {X Y Z : FatGraph}

namespace WalkMap

/-- If a map after `p` is induced and so is the composite, then `p` is induced. -/
theorem IsInducedBy.of_comp {p : WalkMap X Y} {q : WalkMap Y Z} {r : WalkMap X Z}
    {Ψ : Y.Thickening ≃ₜ Z.Thickening} {Φ : X.Thickening ≃ₜ Z.Thickening}
    (hq : q.IsInducedBy Ψ) (hr : r.IsInducedBy Φ) {P : C(X.Space, Y.Space)}
    {Q : C(Y.Space, Z.Space)} {R : C(X.Space, Z.Space)} (hP : p.IsSpaceMap P)
    (hQ : q.IsSpaceMap Q) (hR : r.IsSpaceMap R) (hh : R.Homotopic (Q.comp P)) :
    p.IsInducedBy (Φ.trans Ψ.symm) := by
  set Ψi : C(Z.Thickening, Y.Thickening) := (Ψ.symm : C(Z.Thickening, Y.Thickening))
  have hinv : Ψi.comp (Ψ : C(Y.Thickening, Z.Thickening)) = ContinuousMap.id _ :=
    ContinuousMap.ext fun b => Ψ.symm_apply_apply b
  have h₀ : ((Z.toThickening.comp Q).comp P).Homotopic (Z.toThickening.comp R) :=
    ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl Z.toThickening) hh.symm
  have h₁ : (((Ψ : C(Y.Thickening, Z.Thickening)).comp Y.toThickening).comp P).Homotopic
      ((Φ : C(X.Thickening, Z.Thickening)).comp X.toThickening) :=
    ((ContinuousMap.Homotopic.comp (hq.homotopic hQ).symm (.refl P)).trans h₀).trans
      (hr.homotopic hR)
  have h₂ : (((Ψi.comp (Ψ : C(Y.Thickening, Z.Thickening))).comp Y.toThickening).comp P).Homotopic
      ((Ψi.comp (Φ : C(X.Thickening, Z.Thickening))).comp X.toThickening) :=
    ContinuousMap.Homotopic.comp (.refl Ψi) h₁
  rw [hinv, ContinuousMap.id_comp] at h₂
  exact ⟨P, hP, h₂⟩

/-- The map of graphs collapses a forest, which the height `φ` of the vertices describes, and
cuts the other edges into those of the target, keeping the boundary cycles. -/
structure IsForestCollapse (w : WalkMap X Y) (φ : X.Dart → ℕ) : Prop where
  /-- No vertex is marked. -/
  notMem : ∀ d, d ∉ X.marked
  /-- The height belongs to the vertices. -/
  height_eq : ∀ {c d}, X.SameVertex c d → φ c = φ d
  /-- Collapsed edges climb or descend. -/
  height_ne : ∀ d, w.word d = [] → φ d ≠ φ (X.τ d)
  /-- From one vertex only one collapsed edge climbs. -/
  unique : ∀ c d, w.word c = [] → w.word d = [] → X.SameVertex c d → φ c < φ (X.τ c) →
    φ d < φ (X.τ d) → c = d
  /-- Each dart of the target is in one place of one image. -/
  bijective : Function.Bijective (Strand.over : Strand w.word → Y.Dart)
  /-- The parts of a dart follow each other along the boundary. -/
  next_inner : ∀ d i, (h : i + 1 < (w.word d).length) →
    Y.next ((w.word d)[i]'(i.lt_succ_self.trans h)) = (w.word d)[i + 1]
  /-- The last part of a dart is followed by the first one of the next dart not collapsed. -/
  next_last : ∀ d (h : w.word d ≠ []), ∃ n, 0 < n ∧
    (∀ i, 0 < i → i < n → w.word (X.next^[i] d) = []) ∧
    (w.word (X.next^[n] d)).head? = some (Y.next ((w.word d).getLast h))
  /-- Every boundary cycle through a collapsed edge has a kept dart. -/
  follows : ∀ d, w.word d = [] → ∃ n, w.word (X.next^[n] d) ≠ []

namespace IsForestCollapse

variable {w : WalkMap X Y} {φ : X.Dart → ℕ} (hw : w.IsForestCollapse φ)

include hw

/-- An edge collapsed upwards can be collapsed. -/
theorem isCollapsibleEdge {e : X.Dart} (he : w.word e = []) : X.IsCollapsibleEdge e := by
  refine ⟨fun k => hw.height_ne e he (hw.height_eq k), hw.notMem e, ?_⟩
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.1 h
  obtain ⟨n, hn⟩ := hw.follows e he
  have hcyc : ∀ m, X.next^[m] e = e ∨ X.next^[m] e = X.τ e := fun m => by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with k | k <;> rw [k, next]
      · exact Or.inr (not_not.1 h₂)
      · exact Or.inl (by rw [X.τ_τ, not_not.1 h₁])
  refine hn ?_
  rcases hcyc n with k | k <;> rw [k]
  · exact he
  · rw [w.word_τ, he]
    rfl

end IsForestCollapse

end WalkMap

namespace IsCollapsibleEdge

variable {e : X.Dart} (he : X.IsCollapsibleEdge e)

include he

/-- The iterates of the boundary successor which stay are iterates in the collapsed graph. -/
theorem exists_next_iterate (n : ℕ) : ∀ x : (X.collapseEdge he).Dart,
    ¬ X.OnEdge e (X.next^[n] x.1) → ∃ m, ((X.collapseEdge he).next^[m] x).1 = X.next^[n] x.1 ∧
      (0 < n → 0 < m) ∧
      ∀ i, 0 < i → i < m → ∃ j, 0 < j ∧ j < n ∧
        ((X.collapseEdge he).next^[i] x).1 = X.next^[j] x.1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn
    rcases n.eq_zero_or_pos with rfl | h0
    · exact ⟨0, rfl, fun k => k, fun i h h' => by omega⟩
    -- the first dart after `x` which stays
    obtain ⟨k, hk0, hk, hkn⟩ : ∃ k, 0 < k ∧ ((X.collapseEdge he).next x).1 = X.next^[k] x.1 ∧
        k ≤ n := by
      show ∃ k, 0 < k ∧ skipEdge X e X.σ (X.τ x.1) = _ ∧ k ≤ n
      unfold skipEdge
      split_ifs with h₁ h₂
      · refine ⟨3, by omega, rfl, ?_⟩
        by_contra h
        rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
        exacts [hn h₁, hn h₂]
      · refine ⟨2, by omega, rfl, ?_⟩
        by_contra h
        rcases (show n = 1 by omega) with rfl
        exact hn h₁
      · exact ⟨1, Nat.one_pos, rfl, h0⟩
    rcases hkn.eq_or_lt with rfl | hlt
    · exact ⟨1, hk, fun _ => Nat.one_pos, fun i h h' => by omega⟩
    have hsplit : ∀ j, X.next^[j] ((X.collapseEdge he).next x).1 = X.next^[j + k] x.1 := fun j => by
      rw [hk, ← Function.iterate_add_apply]
    obtain ⟨m, hm, hm0, hmi⟩ := ih (n - k) (by omega) ((X.collapseEdge he).next x) (by
      rwa [hsplit, Nat.sub_add_cancel hkn])
    refine ⟨m + 1, ?_, fun _ => m.succ_pos, fun i hi hi' => ?_⟩
    · rw [Function.iterate_succ_apply, hm, hsplit, Nat.sub_add_cancel hkn]
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      rcases i.eq_zero_or_pos with rfl | hi0
      · exact ⟨k, hk0, hlt, hk⟩
      · obtain ⟨j, hj₀, hj, e'⟩ := hmi i hi0 (by omega)
        exact ⟨j + k, by omega, by omega, e'.trans (hsplit j)⟩

end IsCollapsibleEdge

namespace WalkMap

namespace IsForestCollapse

variable {w : WalkMap X Y} {φ : X.Dart → ℕ} (hw : w.IsForestCollapse φ)

include hw

/-- One edge is collapsed first. -/
theorem exists_step {e : X.Dart} (he₀ : w.word e = []) (hup : φ e < φ (X.τ e)) :
    ∃ (he : X.IsCollapsibleEdge e) (v : WalkMap (X.collapseEdge he) Y)
      (ψ : (X.collapseEdge he).Dart → ℕ),
      v.IsForestCollapse ψ ∧ v.word = (fun x => w.word x.1) ∧ v.base = fun x => w.base x.1 := by
  have he := hw.isCollapsibleEdge he₀
  have hnil : ∀ {d}, X.OnEdge e d → w.word d = [] := fun {d} hd => by
    rcases hd with rfl | rfl
    · exact he₀
    · rw [w.word_τ, he₀]
      rfl
  have hbase : ∀ {c d : X.Dart}, X.AtEnds e c → X.AtEnds e d →
      Y.SameVertex (w.base c) (w.base d) := by
    have key : ∀ {c}, X.AtEnds e c → Y.SameVertex (w.base e) (w.base c) := by
      rintro c (k | k)
      · exact w.sameVertex_base k
      · have := w.isWalk e
        rw [he₀] at this
        exact SameVertex.trans this (w.sameVertex_base k)
    exact fun {c d} hc hd => (key hc).symm.trans (key hd)
  let v : WalkMap (X.collapseEdge he) Y :=
    { base := fun x => w.base x.1
      word := fun x => w.word x.1
      base_σ := fun x => by
        rcases he.sameVertex_iff.1 (sameVertex_σ x) with k | ⟨k₁, k₂⟩
        · exact w.sameVertex_base k
        · exact hbase k₁ k₂
      word_τ := fun x => w.word_τ x.1
      isWalk := fun x => w.isWalk x.1 }
  let ψ : (X.collapseEdge he).Dart → ℕ := fun x =>
    if X.SameVertex e x.1 then φ (X.τ e) else φ x.1
  refine ⟨he, v, ψ, ?_, rfl, rfl⟩
  have hends : ∀ {x : (X.collapseEdge he).Dart}, X.AtEnds e x.1 → ψ x = φ (X.τ e) := fun {x} k => by
    by_cases hx : X.SameVertex e x.1
    · exact if_pos hx
    · exact (if_neg hx).trans (hw.height_eq (k.resolve_left hx)).symm
  -- an edge which climbs after the collapse climbed before
  have hclimb : ∀ x : (X.collapseEdge he).Dart, w.word x.1 = [] →
      ψ x < ψ ((X.collapseEdge he).τ x) →
        ¬ X.SameVertex e x.1 ∧ φ x.1 < φ (X.τ x.1) := by
    intro x hx hlt
    have hτ : w.word (X.τ x.1) = [] := by
      rw [w.word_τ, hx]
      rfl
    by_cases k₁ : X.SameVertex e x.1
    · exfalso
      have h₁ := hw.height_eq k₁
      have k₂ : ¬ X.SameVertex e (X.τ x.1) := fun k₂ =>
        hw.height_ne x.1 hx (h₁.symm.trans (hw.height_eq k₂))
      have hlt' : φ (X.τ e) < φ (X.τ x.1) := by
        simpa [ψ, k₁, k₂] using hlt
      exact x.2 (Or.inl (hw.unique e x.1 he₀ hx k₁ hup (by omega)).symm)
    refine ⟨k₁, ?_⟩
    by_cases k₂ : X.SameVertex e (X.τ x.1)
    · by_contra h
      have h₃ : φ (X.τ x.1) < φ x.1 := lt_of_le_of_ne (not_lt.1 h) (hw.height_ne x.1 hx).symm
      have := hw.unique e (X.τ x.1) he₀ hτ k₂ hup (by rwa [X.τ_τ])
      exact x.2 (Or.inr ((X.τ_τ x.1).symm.trans (congrArg X.τ this.symm)))
    · simpa [ψ, k₁, k₂] using hlt
  refine ⟨fun x k => k.elim (hw.notMem _) fun k => hw.notMem _ k.2, fun {c d} k => ?_,
    fun x hx hxe => ?_, fun c d hc hd k h₁ h₂ => ?_, ?_, fun x i hi => hw.next_inner x.1 i hi,
    fun x hx => ?_, fun x hx => ?_⟩
  · rcases he.sameVertex_iff.1 k with k | ⟨k₁, k₂⟩
    · simp only [ψ]
      rw [hw.height_eq k]
      exact if_congr ⟨fun h => SameVertex.trans h k, fun h => SameVertex.trans h k.symm⟩ rfl rfl
    · exact (hends k₁).trans (hends k₂).symm
  · have hτx : w.word (X.τ x.1) = [] := by
      rw [w.word_τ, show w.word x.1 = [] from hx]
      rfl
    have key : ∀ y : (X.collapseEdge he).Dart, w.word y.1 = [] → X.SameVertex e y.1 →
        ψ y ≠ ψ ((X.collapseEdge he).τ y) := fun y hy k₁ k => by
      have h₁ := hw.height_eq k₁
      have k₂ : ¬ X.SameVertex e (X.τ y.1) := fun k₂ =>
        hw.height_ne y.1 hy (h₁.symm.trans (hw.height_eq k₂))
      have hk : φ (X.τ e) = φ (X.τ y.1) := by simpa [ψ, k₁, k₂] using k
      exact y.2 (Or.inl (hw.unique e y.1 he₀ hy k₁ hup (by omega)).symm)
    by_cases k₁ : X.SameVertex e x.1
    · exact key x hx k₁ hxe
    by_cases k₂ : X.SameVertex e (X.τ x.1)
    · exact key ((X.collapseEdge he).τ x) hτx k₂ (by
        rw [(X.collapseEdge he).τ_τ]
        exact hxe.symm)
    · exact hw.height_ne x.1 hx (by simpa [ψ, k₁, k₂] using hxe)
  · obtain ⟨n₁, l₁⟩ := hclimb c hc h₁
    obtain ⟨n₂, l₂⟩ := hclimb d hd h₂
    refine Subtype.ext (hw.unique c.1 d.1 hc hd ?_ l₁ l₂)
    rcases he.sameVertex_iff.1 k with k | ⟨k₁, k₂⟩
    · exact k
    · exact (k₁.resolve_left n₁).symm.trans (k₂.resolve_left n₂)
  · constructor
    · rintro ⟨x, i⟩ ⟨y, j⟩ h
      have h' := hw.bijective.1 (a₁ := ⟨x.1, i⟩) (a₂ := ⟨y.1, j⟩) h
      obtain rfl : x = y := Subtype.ext (congrArg Sigma.fst h')
      exact congrArg (Sigma.mk x)
        (Fin.ext (congrArg (fun s : Strand w.word => (s.2 : ℕ)) h'))
    · intro b
      obtain ⟨⟨d, i⟩, hd⟩ := hw.bijective.2 b
      have hk : ¬ X.OnEdge e d := fun k => by
        exact Nat.not_lt_zero _ (lt_of_lt_of_eq i.2 (congrArg List.length (hnil k)))
      exact ⟨⟨⟨d, hk⟩, i⟩, hd⟩
  · obtain ⟨n, hn, hni, hh⟩ := hw.next_last x.1 hx
    have hk : ¬ X.OnEdge e (X.next^[n] x.1) := fun k => by
      rw [hnil k] at hh
      cases hh
    obtain ⟨m, hm, hm0, hmi⟩ := he.exists_next_iterate n x hk
    refine ⟨m, hm0 hn, fun i hi hi' => ?_, ?_⟩
    · obtain ⟨j, hj, hj', hij⟩ := hmi i hi hi'
      show w.word _ = []
      rw [hij]
      exact hni j hj hj'
    · show (w.word _).head? = _
      rw [hm]
      exact hh
  · obtain ⟨n, hn⟩ := hw.follows x.1 hx
    obtain ⟨m, hm, -, -⟩ := he.exists_next_iterate n x fun k => hn (hnil k)
    exact ⟨m, show w.word _ ≠ [] by rw [hm]; exact hn⟩

omit hw

/-- **Collapsing a forest and subdividing is induced by a homeomorphism.** -/
theorem exists_isInducedBy (hw : w.IsForestCollapse φ) : ∃ Φ, w.IsInducedBy Φ := by
  obtain ⟨N, hN⟩ : ∃ N, Nat.card X.Dart = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing X with
  | _ N ih =>
  by_cases hnil : ∀ d, w.word d ≠ []
  · refine IsSubdivision.exists_isInducedBy ⟨hnil, hw.bijective, hw.next_inner, fun d => ?_⟩
    obtain ⟨n, hn, hni, hh⟩ := hw.next_last d (hnil d)
    obtain rfl : n = 1 := by
      by_contra h
      exact hnil _ (hni 1 Nat.one_pos (by omega))
    rw [List.head?_eq_some_head (hnil _)] at hh
    exact (Option.some.inj hh).symm
  obtain ⟨d, hd⟩ := not_forall.1 hnil
  obtain ⟨e, he₀, hup⟩ : ∃ e, w.word e = [] ∧ φ e < φ (X.τ e) := by
    have hd' : w.word d = [] := not_not.1 hd
    rcases lt_or_gt_of_ne (hw.height_ne d hd') with h | h
    · exact ⟨d, hd', h⟩
    · refine ⟨X.τ d, ?_, by rwa [X.τ_τ]⟩
      rw [w.word_τ, hd']
      rfl
  obtain ⟨he, v, ψ, hv, hvw, hvb⟩ := hw.exists_step he₀ hup
  have hcard : Nat.card (X.collapseEdge he).Dart < N := by
    rw [← hN]
    exact Finite.card_subtype_lt (x := e) fun k => k (Or.inl rfl)
  obtain ⟨Φ₂, h₂⟩ := ih _ hcard hv rfl
  obtain ⟨q, hq, hqk, hqn⟩ := he.exists_collapseWalk
  obtain ⟨Φ₁, h₁⟩ := hq.exists_isInducedBy
  obtain ⟨Q, hQ⟩ := q.exists_isSpaceMap
  obtain ⟨V, hV⟩ := v.exists_isSpaceMap
  obtain ⟨W, hW⟩ := w.exists_isSpaceMap
  have hwe : Y.SameVertex (w.base e) (w.base (X.τ e)) := by
    have := w.isWalk e
    rwa [he₀] at this
  refine ⟨_, h₁.comp h₂ hQ hV hW (homotopic_comp (g := q) (g' := v) (w := w) (fun d => ?_)
    (fun d => ?_) hQ hV hW)⟩
  · by_cases k : X.OnEdge e d
    · rw [hvb]
      show Y.SameVertex (w.base d) (w.base (q.base d).1)
      have key : ∀ {c}, X.AtEnds e c → Y.SameVertex (w.base e) (w.base c) := fun hc =>
        hc.elim w.sameVertex_base fun hc => hwe.trans (w.sameVertex_base hc)
      exact (key (atEnds_of_onEdge k)).symm.trans (key (hqn d k).2)
    · rw [hvb, (hqk d k).2]
  · refine PathEquiv.of_eq ?_
    by_cases k : X.OnEdge e d
    · rw [(hqn d k).1]
      rcases k with rfl | rfl
      · exact he₀
      · rw [w.word_τ, he₀]
        rfl
    · rw [(hqk d k).1, wordImage_cons, wordImage_nil, List.append_nil, hvw]

end IsForestCollapse

end WalkMap

end FatGraph

end Surface

end
