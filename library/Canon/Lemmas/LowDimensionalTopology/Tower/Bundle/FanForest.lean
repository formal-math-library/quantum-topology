/-
Charts of the trees of a forest of fans.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.OrbitChart
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.TreeChart

/-!
# Forests of fans

At each node stands the fan of an orbit of flags, linked with its parent in a chord over an inner
joint or in a side along a joint.  The fans of a tree are charted, and a bit can be carried down
from the roots.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FanForest`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FanForest.exists_chart`, `exists_potential`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {V Φ N : Type*}

/-- A vertex of a triangle of a flag. -/
def FanData.Touches (D : FanData V Φ) (φ : Φ) (u : V) : Prop :=
  u = D.apex ∨ u = D.c φ ∨ u = D.j φ ∨ D.q φ = some u

theorem FanData.mem_vertsOf_flagTriangles [DecidableEq V] (D : FanData V Φ) (φ : Φ) (u : V) :
    u ∈ vertsOf (D.flagTriangles φ) ↔ D.Touches φ u := by
  rcases h : D.q φ with _ | w <;>
    simp [vertsOf, FanData.flagTriangles, FanData.Touches, h, eq_comm] <;> tauto

/-- Fans at the nodes, with links to parents. -/
structure FanForest (V Φ N : Type*) where
  /-- The fan of a node. -/
  fan : N → FanData V Φ
  /-- The node of a flag. -/
  key : Φ → N
  /-- The height. -/
  rank : N → ℕ
  /-- The parent and the side with it. -/
  link : N → Option (N × V × Option V × V)

namespace FanForest

variable (D : FanForest V Φ N)

/-- The flags of a node. -/
def flags (n : N) : Set Φ :=
  {φ | D.key φ = n}

/-- The flag carries the side with the named middle. -/
def CarriesSide (χ : Φ) (a : V) (e : Option V) (b : V) : Prop :=
  match e with
  | some m => (D.fan (D.key χ)).inner χ ∧ (D.fan (D.key χ)).q χ = some a ∧
      (D.fan (D.key χ)).j χ = m ∧ (D.fan (D.key χ)).q ((D.fan (D.key χ)).b χ) = some b
  | none => ¬(D.fan (D.key χ)).inner χ ∧ (D.fan (D.key χ)).j χ = a ∧
      (D.fan (D.key χ)).q χ = some b

/-- The laws of a forest of fans. -/
structure IsValid : Prop where
  valid : ∀ n, (D.fan n).IsValidOn (D.flags n)
  orbit : ∀ n, ∃ fs, IsOrbitList (D.fan n).a (D.fan n).b fs ∧
    ∀ φ, φ ∈ D.flags n ↔ φ ∈ pairFlags (D.fan n).a fs
  rank_lt : ∀ n p a e b, D.link n = some (p, a, e, b) → D.rank p < D.rank n
  linked : ∀ n p a e b, D.link n = some (p, a, e, b) →
    ∀ k, k = n ∨ k = p → ∃ χ, D.key χ = k ∧ D.CarriesSide χ a e b
  overlap : ∀ φ ψ, D.key φ ≠ D.key ψ → ∀ u, (D.fan (D.key φ)).Touches φ u →
    (D.fan (D.key ψ)).Touches ψ u →
      (∃ a e b, D.link (D.key φ) = some (D.key ψ, a, e, b) ∧ (u = a ∨ u = b ∨ some u = e)) ∨
      ∃ a e b, D.link (D.key ψ) = some (D.key φ, a, e, b) ∧ (u = a ∨ u = b ∨ some u = e)

variable {D}

/-- A bit carried down from the roots. -/
theorem exists_potential (hD : D.IsValid) (g : N → N → Bool) :
    ∃ β : N → Bool, ∀ n p a e b, D.link n = some (p, a, e, b) → β n = xor (β p) (g n p) := by
  classical
  let step : ∀ n : N, (∀ p, D.rank p < D.rank n → Bool) → Bool := fun n rec =>
    if h : ∃ p, ∃ a e b, D.link n = some (p, a, e, b) then
      xor (rec h.choose (hD.rank_lt n _ _ _ _ h.choose_spec.choose_spec.choose_spec.choose_spec))
        (g n h.choose)
    else false
  let wf := InvImage.wf D.rank Nat.lt_wfRel.wf
  refine ⟨wf.fix step, fun n p a e b hl => ?_⟩
  have h : ∃ p, ∃ a e b, D.link n = some (p, a, e, b) := ⟨p, a, e, b, hl⟩
  have hp : h.choose = p := by
    obtain ⟨a', e', b', h'⟩ := h.choose_spec
    exact (congrArg Prod.fst (Option.some_inj.1 (hl.symm.trans h'))).symm
  conv_lhs => rw [wf.fix_eq]
  refine (dif_pos h).trans ?_
  show xor (wf.fix step h.choose) (g n h.choose) = _
  rw [hp]

/-- **The trees are charted.** -/
theorem exists_chart [Fintype V] [DecidableEq V] (hD : D.IsValid) {S : Finset N} {r : N}
    (hr : r ∈ S) (hpar : ∀ n ∈ S, n ≠ r → ∃ p a e b, D.link n = some (p, a, e, b) ∧ p ∈ S)
    (hroot : ∀ p a e b, D.link r = some (p, a, e, b) → p ∉ S) :
    ∃ l : List V, l.Nodup ∧ 3 ≤ l.length ∧
      cyclicSides l = (⋃ n ∈ S, (D.fan n).sides (D.flags n)) \ linkChords D.link S ∧
      (∀ u, u ∈ l ↔ ∃ n ∈ S, u ∈ (D.fan n).points (D.flags n)) ∧
      (∀ u ∈ l, u ∈ vertsOf (⋃ n ∈ S, ⋃ φ ∈ D.flags n, (D.fan n).flagTriangles φ)) ∧
      IsPolygonChart (⋃ n ∈ S, ⋃ φ ∈ D.flags n, (D.fan n).flagTriangles φ) l ∅ := by
  classical
  choose fs hfs hmem using hD.orbit
  have hex := fun n => FanData.exists_chart (hD.valid n) (hfs n) (hmem n)
  choose lst hnd hlen hsides hpts hchart using hex
  let C : ChordTree V N :=
    { tri := fun n => ⋃ φ ∈ D.flags n, (D.fan n).flagTriangles φ
      list := lst
      mids := fun n => (D.fan n).middles (D.flags n)
      rank := D.rank
      link := D.link }
  have hverts : ∀ {n u}, u ∈ vertsOf (C.tri n) ↔
      ∃ φ, D.key φ = n ∧ (D.fan n).Touches φ u := fun {n u} => by
    constructor
    · rintro ⟨σ, hσ, hu⟩
      obtain ⟨φ, hφ, hσ⟩ := mem_iUnion₂.1 hσ
      exact ⟨φ, hφ, ((D.fan n).mem_vertsOf_flagTriangles φ u).1 ⟨σ, hσ, hu⟩⟩
    · rintro ⟨φ, hφ, hu⟩
      obtain ⟨σ, hσ, hu⟩ := ((D.fan n).mem_vertsOf_flagTriangles φ u).2 hu
      exact ⟨σ, mem_iUnion₂.2 ⟨φ, hφ, hσ⟩, hu⟩
  have hb : ∀ n φ, D.key φ = n → D.key ((D.fan n).b φ) = n := fun n φ hφ => by
    have h1 := (hmem n φ).1 hφ
    exact (hmem n _).2 (((hfs n).mem_iff (hD.valid n).a_invol (hD.valid n).b_invol h1).2
      (.rel _ _ (.inr rfl)))
  have hlist : ∀ n, ∀ u ∈ lst n, ∃ φ, D.key φ = n ∧ (D.fan n).Touches φ u := fun n u hu => by
    obtain ⟨φ, hφ, e | e | ⟨-, e⟩ | ⟨-, e⟩⟩ := (hpts n u).1 hu
    exacts [⟨φ, hφ, .inr (.inl e)⟩, ⟨φ, hφ, .inr (.inr (.inr e))⟩,
      ⟨φ, hφ, .inr (.inr (.inl e))⟩, ⟨φ, hφ, .inl e⟩]
  have hC : C.IsValid :=
    { chart := hchart
      nodup := hnd
      three_le := hlen
      list_verts := fun n u hu => hverts.2 (hlist n u hu)
      mids_verts := fun n m ⟨φ, hφ, _, h1, h2, h3⟩ =>
        ⟨hverts.2 ⟨φ, hφ, .inr (.inr (.inr h1))⟩, hverts.2 ⟨φ, hφ, .inr (.inr (.inl h2.symm))⟩,
          hverts.2 ⟨_, hb n φ hφ, .inr (.inr (.inr h3))⟩⟩
      mids_notMem := fun n m ⟨φ, hφ, hi, _, h2, _⟩ hm => by
        have h := hD.valid n
        obtain ⟨ψ, hψ, e | e | ⟨hni, e⟩ | ⟨-, e⟩⟩ := (hpts n _).1 hm <;> rw [← h2] at e
        · exact h.c_ne_j ψ hψ φ hφ e.symm
        · exact h.j_ne_q φ hφ ψ hψ e
        · rcases h.j_inj φ hφ ψ hψ e with rfl | rfl
          exacts [hni hi, hni (h.inner_b φ hi)]
        · exact (h.apex_ne φ hφ).2.1 e
      mids_symm := fun n m ⟨φ, hφ, hi, h1, h2, h3⟩ =>
        ⟨_, hb n φ hφ, (hD.valid n).inner_b φ hi, h3, by rw [(hD.valid n).j_b]; exact h2,
          by rw [(hD.valid n).b_invol]; exact h1⟩
      rank_lt := hD.rank_lt
      side := fun n p a e b hl => by
        suffices ∀ k, k = n ∨ k = p → s(a, b) ∈ cyclicSides (lst k) from
          ⟨this n (.inl rfl), this p (.inr rfl)⟩
        intro k hk
        obtain ⟨χ, rfl, hχ⟩ := hD.linked n p a e b hl k hk
        rw [hsides]
        rcases e with _ | m
        · exact ⟨χ, rfl, .inr (.inl ⟨b, hχ.2.2, .inr (.inl ⟨hχ.1, by rw [hχ.2.1]⟩)⟩)⟩
        · exact ⟨χ, rfl, .inr (.inl ⟨a, hχ.2.1, .inr (.inr ⟨hχ.1, b, hχ.2.2.2, rfl⟩)⟩)⟩
      middle := fun n p a e b hl k hk => by
        obtain ⟨χ, rfl, hi, ha, hj, hb'⟩ := hD.linked n p a (some e) b hl k hk
        refine ⟨⟨χ, rfl, hi, ha, hj, hb'⟩, ?_, ?_⟩
        · exact ⟨{(D.fan (D.key χ)).apex, (D.fan (D.key χ)).j χ, a},
            mem_iUnion₂.2 ⟨χ, rfl, by simp [FanData.flagTriangles, ha]⟩, by simp, by simp [hj]⟩
        · exact ⟨{(D.fan (D.key χ)).apex, (D.fan (D.key χ)).j χ, b},
            mem_iUnion₂.2 ⟨(D.fan (D.key χ)).b χ, hb _ χ rfl, by
              simp [FanData.flagTriangles, hb', (hD.valid _).j_b]⟩, by simp, by simp [hj]⟩
      edge := fun n p a b hl k hk => by
        obtain ⟨χ, rfl, -, ha, hb'⟩ := hD.linked n p a none b hl k hk
        exact ⟨{(D.fan (D.key χ)).apex, (D.fan (D.key χ)).j χ, b},
          mem_iUnion₂.2 ⟨χ, rfl, by simp [FanData.flagTriangles, hb']⟩, by simp [ha], by simp⟩
      overlap := fun n m hnm u hu hu' => by
        obtain ⟨φ, rfl, hφ⟩ := hverts.1 hu
        obtain ⟨ψ, rfl, hψ⟩ := hverts.1 hu'
        exact hD.overlap φ ψ hnm u hφ hψ }
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := C.exists_chart hC S r hr hpar hroot
  refine ⟨l, h1, h2, ?_, fun u => ?_, fun u hu => ?_, h5.mono (empty_subset _)⟩
  · rw [h3]
    simp only [C, hsides]
  · rw [h4]
    simp only [C, hpts]
  · obtain ⟨n, hn, hu'⟩ := (h4 u).1 hu
    obtain ⟨σ, hσ, hu⟩ := hC.list_verts n u hu'
    exact ⟨σ, mem_iUnion₂.2 ⟨n, hn, hσ⟩, hu⟩

end FanForest

end LowDimensionalTopology.Tower.Bundle
