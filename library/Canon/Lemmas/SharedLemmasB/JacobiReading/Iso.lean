/-
Isomorphic Jacobi diagrams have the same readings.
-/
import Canon.Lemmas.SharedLemmasB.JacobiReading.Basic
import Canon.Lemmas.SharedLemmasB.JacobiReading.CyclicOrder
import Canon.Lemmas.Jacobi.Turn
import Mathlib.Logic.Equiv.Fintype

/-!
# Readings and isomorphisms

A diagram with numbered half-edges and a diagram with lists of legs determine each other, up to the
isomorphisms of each kind, when one is a reading of the other.

## Main results

* `SharedLemmasB.JacobiReading.isIso_of_isReading`: two readings of one diagram are isomorphic.
* `SharedLemmasB.JacobiReading.exists_isReading_of_isIso`: a diagram isomorphic to a reading is a
  reading.
-/

noncomputable section

namespace SharedLemmasB.JacobiReading

open Jacobi

variable {X : TangleSkeleton} {Y : Type} {D D' : JacobiDiagram X Y}
  {E E' : ListedDiagram (Site X Y)} {f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y}
  {f' : Jacobi.HalfEdge E'.V E'.L → JacobiDiagram.HalfEdge X Y}

namespace IsReading

variable {τ : Equiv.Perm (JacobiDiagram.HalfEdge X Y)}
  {σ : Jacobi.HalfEdge E.V E.L ≃ Jacobi.HalfEdge E'.V E'.L}

/-- A renumber of the half-edges carries a reading to a reading. -/
theorem of_isRelabel (h : IsReading D E f) (hD : D.IsRelabel τ D') (hf : ∀ x, f' (σ x) = τ (f x))
    (hE : ∀ x, E'.graph.pair (σ x) = σ (E.graph.pair x)) : IsReading D' E' f' where
  mem_ends e := by
    rw [← not_iff_not, ← D'.pair_eq_self, ← τ.apply_symm_apply e, hD, τ.apply_eq_iff_eq,
      D.pair_eq_self, not_iff_not, h.mem_ends]
    refine ⟨fun ⟨x, hx⟩ => ⟨σ x, by rw [hf, hx]⟩, fun ⟨y, hy⟩ => ⟨σ.symm y, τ.injective ?_⟩⟩
    rw [← hf, σ.apply_symm_apply, hy]
  pair y := by
    obtain ⟨x, rfl⟩ := σ.surjective y
    rw [hf, hD, h.pair, hE, hf]

/-- Two readings differ by every renumber of the half-edges that carries one placement to the
other. -/
theorem isRelabel (h : IsReading D E f) (h' : IsReading D' E' f') (hf : ∀ x, f' (σ x) = τ (f x))
    (hE : ∀ x, E'.graph.pair (σ x) = σ (E.graph.pair x)) : D.IsRelabel τ D' := fun e => by
  by_cases he : ∃ x, f x = e
  · obtain ⟨x, rfl⟩ := he
    rw [← hf, h'.pair, hE, hf, h.pair]
  · rw [(D.pair_eq_self e).2 (by rwa [h.mem_ends]), D'.pair_eq_self, h'.mem_ends]
    rintro ⟨y, hy⟩
    refine he ⟨σ.symm y, τ.injective ?_⟩
    rw [← hf, σ.apply_symm_apply, hy]

end IsReading

/-- The renaming of the half-edges that renames the vertices by `ν`, turns the half-edges at the
vertex `n` by `ρ n` and renumbers the points of the site `s` by `π s`. -/
def renumber (ν : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (π : Site X Y → Equiv.Perm ℕ) :
    Equiv.Perm (JacobiDiagram.HalfEdge X Y) where
  toFun
    | .inner n k => .inner (ν n) (k + ρ n)
    | .leg y n => .leg y (π (.inr y) n)
    | .foot j t => .foot j (π (.inl j) t)
  invFun
    | .inner n k => .inner (ν.symm n) (k - ρ (ν.symm n))
    | .leg y n => .leg y ((π (.inr y)).symm n)
    | .foot j t => .foot j ((π (.inl j)).symm t)
  left_inv := by rintro (⟨n, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> simp
  right_inv := by rintro (⟨n, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> simp

/-- The renaming takes the half-edges at the vertex `n` to those at the vertex `ν n`, turned by `ρ
n`. -/
theorem renumber_inner (ν : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (π : Site X Y → Equiv.Perm ℕ) (n : ℕ)
    (k : Fin 3) : renumber ν ρ π (.inner n k) = .inner (ν n) (k + ρ n) :=
  rfl

/-- The renaming renumbers the points of each site. -/
theorem renumber_point (ν : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (π : Site X Y → Equiv.Perm ℕ)
    (s : Site X Y) (t : ℕ) : renumber ν ρ π (point s t) = point s (π s t) := by
  rcases s with j | y <;> rfl

/-- A half-edge in use at a point of a site is the image of a leg at this site. -/
theorem IsReading.exists_leg (h : IsReading D E f) (hf : IsPlacement E f) {s : Site X Y} {t : ℕ}
    (ht : point s t ∈ D.ends) : ∃ a ∈ E.legs s, f (.inr a) = point s t := by
  obtain ⟨⟨v, i⟩ | a, hx⟩ := (h.mem_ends _).1 ht
  · obtain ⟨n, r, hn⟩ := hf.vertex v
    exact absurd (hx.symm.trans (hn i)) (point_ne_inner _ _ _ _)
  · obtain ⟨s', hs'⟩ := E.legs_cover a
    obtain ⟨t', ht'⟩ := hf.exists_leg hs'
    obtain ⟨rfl, -⟩ := point_inj.1 (ht'.symm.trans hx)
    exact ⟨a, hs', hx⟩

/-- Different vertices go to different vertices. -/
theorem IsPlacement.vertex_inj (hf : IsPlacement E f) {v w : E.V} {n : ℕ} {r r' : Fin 3}
    (hv : ∀ i, f (.inl (v, i)) = .inner n (i + r)) (hw : ∀ i, f (.inl (w, i)) = .inner n (i + r')) :
    v = w :=
  congrArg Prod.fst <| Sum.inl_injective <| hf.injective (a₁ := .inl (v, 0))
    (a₂ := .inl (w, r - r')) <| by rw [hv, hw, zero_add, sub_add_cancel]

/-- On a component of the skeleton two lists with the same legs are rotations of each other. -/
theorem isRotated_of_sameLegs {α : Type*} {j : Fin X.circles ⊕ Fin X.arcs} {l l' : List α}
    (h : (kind X Y (.inl j)).SameLegs l l') : l.IsRotated l' := by
  rcases j with c | a
  · exact h
  · exact (show l = l' from h) ▸ .refl _

/-- Two readings of one diagram are isomorphic. -/
theorem isIso_of_isReading {g : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y}
    (hf : IsPlacement E f) (hg : IsPlacement E g) (h : IsReading D E f) (h' : IsReading D' E g) :
    D.IsIso D' := by
  choose n r hn using hf.vertex
  choose m q hm using hg.vertex
  choose t l hl ht hlt using hf.leg
  choose u k hk hu hku using hg.leg
  have hninj : Function.Injective n := fun v w hvw => hf.vertex_inj (hn v) fun i => hvw ▸ hn w i
  have hminj : Function.Injective m := fun v w hvw => hg.vertex_inj (hm v) fun i => hvw ▸ hm w i
  replace ht : ∀ s, ∀ a ∈ E.legs s, f (.inr a) = point s (t s a) := fun s a ha =>
    ht s a ((hl s).perm.mem_iff.2 ha)
  replace hu : ∀ s, ∀ a ∈ E.legs s, g (.inr a) = point s (u s a) := fun s a ha =>
    hu s a ((hk s).perm.mem_iff.2 ha)
  obtain ⟨ν, hν⟩ := Equiv.Perm.exists_extending_pair n m hninj hminj
  have hπ : ∀ s, ∃ π : Equiv.Perm ℕ, ∀ a : {a // a ∈ E.legs s}, π (t s a) = u s a := fun s =>
    Equiv.Perm.exists_extending_pair _ _ (fun a b hab => Subtype.ext <| Sum.inr_injective <|
      hf.injective <| by rw [ht s a a.2, ht s b b.2, hab]) fun a b hab => Subtype.ext <|
        Sum.inr_injective <| hg.injective <| by rw [hu s a a.2, hu s b b.2, hab]
  choose π hπ using hπ
  have key : ∀ x, g x = renumber ν (Function.extend n (fun v => q v - r v) 0) π (f x) := by
    rintro (⟨v, i⟩ | a)
    · rw [hn, hm, renumber_inner, hν, hninj.extend_apply, add_add_sub_cancel]
    · obtain ⟨s, hs⟩ := E.legs_cover a
      rw [ht s a hs, hu s a hs, renumber_point, hπ s ⟨a, hs⟩]
  have hend : ∀ {j p}, .foot j p ∈ D.ends → ∃ a ∈ E.legs (.inl j), t (.inl j) a = p ∧
      π (.inl j) p = u (.inl j) a := by
    intro j p hp
    obtain ⟨a, ha, hap⟩ := h.exists_leg hf (s := .inl j) hp
    obtain ⟨-, rfl⟩ := point_inj.1 ((ht _ a ha).symm.trans hap)
    exact ⟨a, ha, rfl, hπ _ ⟨a, ha⟩⟩
  refine ⟨_, h.isRelabel (σ := Equiv.refl _) h' key fun _ => rfl, fun v => ⟨_, _, fun _ => rfl⟩,
    fun y p => ⟨_, rfl⟩, fun j => π (.inl j), fun _ _ => rfl, fun c s₁ s₂ h₁ h₂ h₁₂ => ?_,
    fun j s₁ s₂ s₃ h₁ h₂ h₃ h₁₂ h₂₃ => ?_⟩
  · obtain ⟨a, ha, rfl, hap⟩ := hend h₁
    obtain ⟨b, hb, rfl, hbp⟩ := hend h₂
    dsimp only
    rw [hap, hbp]
    have hl' : l (.inl (.inr c)) = E.legs (.inl (.inr c)) := hl (.inl (.inr c))
    have hk' : k (.inl (.inr c)) = E.legs (.inl (.inr c)) := hk (.inl (.inr c))
    exact lt_of_pairwise (hl' ▸ hlt _) (hk' ▸ hku _) ha hb h₁₂
  · obtain ⟨a, ha, rfl, hap⟩ := hend h₁
    obtain ⟨b, hb, rfl, hbp⟩ := hend h₂
    obtain ⟨c, hc, rfl, hcp⟩ := hend h₃
    dsimp only
    rw [hap, hbp, hcp]
    have hm := (hl (.inl j)).perm
    exact sbtw_of_isRotated (hlt _) (hku _) ((isRotated_of_sameLegs (hk _)).trans
      (isRotated_of_sameLegs (hl _)).symm) (hm.mem_iff.2 ha) (hm.mem_iff.2 hb) (hm.mem_iff.2 hc)
      h₁₂ h₂₃

/-- A diagram isomorphic to a reading is a reading. -/
theorem exists_isReading_of_isIso (hf : IsPlacement E f) (h : IsReading D E f) (hD : D.IsIso D') :
    ∃ g, IsPlacement E g ∧ IsReading D' E g := by
  obtain ⟨σ, hσ, hv, hy, φ, hφ, harc, hcyc⟩ := hD
  refine ⟨σ ∘ f, ⟨σ.injective.comp hf.injective, fun v => ?_, fun s => ?_⟩,
    h.of_isRelabel (σ := Equiv.refl _) hσ (fun _ => rfl) fun _ => rfl⟩
  · obtain ⟨n, r, hn⟩ := hf.vertex v
    obtain ⟨m, q, hm⟩ := hv n
    exact ⟨m, r + q, fun i => by rw [Function.comp_apply, hn, hm, add_assoc]⟩
  obtain ⟨t, l, hl, ht, hlt⟩ := hf.leg s
  have hmem : ∀ a ∈ l, point s (t a) ∈ D.ends := fun a ha => (h.mem_ends _).2 ⟨_, ht a ha⟩
  have hnodup {t' : E.L → ℕ} (ht' : ∀ a ∈ l, σ (point s (t a)) = point s (t' a)) :
      (l.map t').Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => Sum.inr_injective (hf.injective ?_))
      (hl.perm.nodup_iff.2 (E.legs_nodup s))
    rw [ht a ha, ht b hb, σ.injective (a₁ := point s (t a)) (a₂ := point s (t b))]
    rw [ht' a ha, ht' b hb, hab]
  rcases s with (c | c) | y
  · obtain ⟨l', hl', hlt'⟩ := exists_isRotated (b := fun a => φ (.inl c) (t a)) hlt
      (hnodup fun a _ => hφ _ _) fun x hx y hy z hz =>
        hcyc _ _ _ _ (hmem x hx) (hmem y hy) (hmem z hz)
    exact ⟨_, l', SiteKind.SameLegs.trans (c := .circle) hl' hl, fun a ha => by
      rw [Function.comp_apply, ht a (hl'.mem_iff.1 ha)]; exact hφ _ _, hlt'⟩
  · refine ⟨fun a => φ (.inr c) (t a), l, hl, fun a ha => by
      rw [Function.comp_apply, ht a ha]; exact hφ _ _, ?_⟩
    rw [List.pairwise_map] at hlt ⊢
    exact hlt.imp_of_mem fun ha hb => harc _ _ _ (hmem _ ha) (hmem _ hb)
  · choose m hm using hy
    obtain ⟨l', hl', hlt'⟩ := exists_perm (b := fun a => m y (t a)) (hnodup fun a _ => hm _ _)
    exact ⟨_, l', SiteKind.SameLegs.trans (c := .asterisk) hl' hl, fun a ha => by
      rw [Function.comp_apply, ht a (hl'.mem_iff.1 ha)]; exact hm _ _, hlt'⟩

open TangleDiagram (turnMap)

/-- A bijection of half-edges that keeps the cyclic orders at the vertices comes from bijections of
the vertices and the legs. -/
theorem exists_eq_turnMap {V W L M : Type*} (σ : Jacobi.HalfEdge V L ≃ Jacobi.HalfEdge W M)
    (hv : ∀ v, ∃ w r, ∀ i, σ (.inl (v, i)) = .inl (w, i + r)) (hl : ∀ a, ∃ b, σ (.inr a) = .inr b) :
    ∃ (φ : V ≃ W) (g : L ≃ M) (r : V → Fin 3), ∀ x, σ x = turnMap φ g r x := by
  choose w r hw using hv
  choose b hb using hl
  have hwb : Function.Bijective w := by
    refine ⟨fun v v' h => ?_, fun u => ?_⟩
    · have := σ.injective (a₁ := .inl (v, 0)) (a₂ := .inl (v', r v - r v'))
        (by rw [hw, hw, h, zero_add, sub_add_cancel])
      exact congrArg Prod.fst (Sum.inl_injective this)
    · obtain ⟨⟨v, i⟩ | a, h⟩ := σ.surjective (.inl (u, 0))
      · exact ⟨v, congrArg Prod.fst (Sum.inl_injective ((hw v i).symm.trans h))⟩
      · exact absurd ((hb a).symm.trans h) Sum.inr_ne_inl
  have hbb : Function.Bijective b := by
    refine ⟨fun a a' h => Sum.inr_injective (σ.injective (by rw [hb, hb, h])), fun m => ?_⟩
    obtain ⟨⟨v, i⟩ | a, h⟩ := σ.surjective (.inr m)
    · exact absurd ((hw v i).symm.trans h) Sum.inl_ne_inr
    · exact ⟨a, Sum.inr_injective ((hb a).symm.trans h)⟩
  refine ⟨.ofBijective w hwb, .ofBijective b hbb, r, ?_⟩
  rintro (⟨v, i⟩ | a)
  exacts [hw v i, hb a]

/-- Two diagrams with lists of legs are the same up to the names of the vertices and legs, the slots
at the vertices in their cyclic order, and the way in which the legs at a site are listed. -/
def Same (E E' : ListedDiagram (Site X Y)) (φ : E.V ≃ E'.V) (g : E.L ≃ E'.L) (r : E.V → Fin 3) :
    Prop :=
  (∀ x, E'.graph.pair (turnMap φ g r x) = turnMap φ g r (E.graph.pair x)) ∧
    ∀ s, (kind X Y s).SameLegs (E'.legs s) ((E.legs s).map g)

/-- Two diagrams with the same reading are the same. -/
theorem exists_same (hf : IsPlacement E f) (hf' : IsPlacement E' f') (h : IsReading D E f)
    (h' : IsReading D E' f') : ∃ φ g r, Same E E' φ g r := by
  have hr : Set.range f = Set.range f' := Set.ext fun e => (h.mem_ends e).symm.trans (h'.mem_ends e)
  let σ := (Equiv.ofInjective f hf.injective).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective f' hf'.injective).symm)
  have hσ (x) : f' (σ x) = f x :=
    congrArg Subtype.val ((Equiv.ofInjective f' hf'.injective).apply_symm_apply _)
  obtain ⟨φ, g, r, hσ'⟩ := exists_eq_turnMap σ (fun v => by
    obtain ⟨n, r, hn⟩ := hf.vertex v
    have h0 := hσ (.inl (v, 0))
    rcases e : σ (.inl (v, 0)) with ⟨w, j⟩ | a <;> rw [e] at h0
    · obtain ⟨m, q, hm⟩ := hf'.vertex w
      obtain ⟨rfl, -⟩ := JacobiDiagram.HalfEdge.inner.inj ((hm j).symm.trans (h0.trans (hn 0)))
      exact ⟨w, r - q, fun i => hf'.injective (by rw [hσ, hn, hm, add_assoc, sub_add_cancel])⟩
    · obtain ⟨s, hs⟩ := E'.legs_cover a
      obtain ⟨t, ht⟩ := hf'.exists_leg hs
      exact absurd (ht.symm.trans (h0.trans (hn 0))) (point_ne_inner _ _ _ _)) fun a => by
    obtain ⟨s, hs⟩ := E.legs_cover a
    obtain ⟨t, ht⟩ := hf.exists_leg hs
    have h0 := hσ (.inr a)
    rcases e : σ (.inr a) with ⟨w, j⟩ | b <;> rw [e] at h0
    · obtain ⟨m, q, hm⟩ := hf'.vertex w
      exact absurd (ht.symm.trans (h0.symm.trans (hm j))) (point_ne_inner _ _ _ _)
    · exact ⟨b, rfl⟩
  refine ⟨φ, g, r, fun x => hf'.injective ?_, fun s => ?_⟩
  · rw [← hσ', ← hσ', hσ, ← h'.pair, hσ, h.pair]
  obtain ⟨t, l, hl, ht, hlt⟩ := hf.leg s
  obtain ⟨t', l', hl', ht', hlt'⟩ := hf'.leg s
  have hg (a) : f' (.inr (g a)) = f (.inr a) := by rw [← hσ, hσ']; rfl
  have key : ∀ a ∈ l, g a ∈ l' ∧ t' (g a) = t a := fun a ha => by
    obtain ⟨b, hb, hbt⟩ := h'.exists_leg hf' ((h.mem_ends _).2 ⟨_, ht a ha⟩)
    obtain rfl : g a = b := Sum.inr_injective (hf'.injective (by rw [hg, ht a ha, hbt]))
    rw [hl'.perm.mem_iff.symm] at hb
    exact ⟨hb, (point_inj.1 ((ht' _ hb).symm.trans hbt)).2⟩
  have hmap : l' = l.map g := by
    refine List.Perm.eq_of_pairwise (le := fun a b => t' a < t' b)
      (fun _ _ _ _ hab hba => absurd hba hab.asymm) (List.pairwise_map.1 hlt') ?_
      ((List.perm_ext_iff_of_nodup (hl'.perm.nodup_iff.2 (E'.legs_nodup s))
        ((hl.perm.nodup_iff.2 (E.legs_nodup s)).map g.injective)).2 fun b => ⟨fun hb => ?_, ?_⟩)
    · rw [List.pairwise_map] at hlt ⊢
      exact hlt.imp_of_mem fun ha hb hab => by rwa [(key _ ha).2, (key _ hb).2]
    · obtain ⟨a, ha, hat⟩ := h.exists_leg hf ((h'.mem_ends _).2 ⟨_, ht' b hb⟩)
      exact List.mem_map.2 ⟨a, hl.perm.mem_iff.2 ha, Sum.inr_injective (hf'.injective
        (by rw [hg, hat, ht' b hb]))⟩
    · rintro hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      exact (key a ha).1
  exact hl'.symm.trans (hmap ▸ hl.map g)

/-- Readings of diagrams that are the same are isomorphic. -/
theorem isIso_of_same {φ : E.V ≃ E'.V} {g : E.L ≃ E'.L} {r : E.V → Fin 3} (hE : Same E E' φ g r)
    (hf : IsPlacement E f) (hf' : IsPlacement E' f') (h : IsReading D E f)
    (h' : IsReading D' E' f') : D.IsIso D' := by
  refine isIso_of_isReading (g := f' ∘ turnMap φ g r) hf ⟨hf'.injective.comp ?_, fun v => ?_,
    fun s => ?_⟩ h ⟨fun e => ?_, fun x => ?_⟩
  · exact Function.LeftInverse.injective (TangleDiagram.turnMap_symm_turnMap φ g r)
  · obtain ⟨n, q, hn⟩ := hf'.vertex (φ v)
    exact ⟨n, r v + q, fun i => (hn _).trans (by rw [add_assoc])⟩
  · obtain ⟨t, l, hl, ht, hlt⟩ := hf'.leg s
    refine ⟨t ∘ g, l.map g.symm, ?_, fun a ha => ?_, ?_⟩
    · have := (hl.trans (hE.2 s)).map g.symm
      rwa [List.map_map, g.symm_comp_self, List.map_id] at this
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (congrArg (fun b => f' (.inr b)) (g.apply_symm_apply b)).trans
        ((ht b hb).trans (by rw [Function.comp_apply, g.apply_symm_apply]))
    · rwa [List.map_map, Function.comp_assoc, g.self_comp_symm, Function.comp_id]
  · rw [h'.mem_ends]
    exact ⟨fun ⟨y, hy⟩ => ⟨_, (congrArg f' (TangleDiagram.turnMap_turnMap_symm φ g r y)).trans hy⟩,
      fun ⟨x, hx⟩ => ⟨_, hx⟩⟩
  · rw [Function.comp_apply, h'.pair, hE.1, Function.comp_apply]

end SharedLemmasB.JacobiReading
