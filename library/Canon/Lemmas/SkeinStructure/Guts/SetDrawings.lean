/-
Drawings of the two forbidden graphs by connected sets.
-/
import Canon.Lemmas.SkeinStructure.Guts.PlaneGraphs
import Canon.Lemmas.SkeinStructure.Guts.SphereCaps

/-!
# Drawings by connected sets

In the plane or the sphere let the edges of the complete graph on five points, or of the utility
graph, be closed connected sets holding their ends, those without common end being disjoint.
This is impossible: each set can in turn be replaced by a path near it, with the same properties.

## Main results

* `SkeinStructure.Guts.exists_paths_of_sets`: sets give paths.
* `SkeinStructure.Guts.false_of_sets_k5`, `SkeinStructure.Guts.false_of_sets_k33`: no drawings
  by sets in the sphere less a point.
-/

open Set Metric Topology

noncomputable section

namespace SkeinStructure.Guts

variable {n k : ℕ}

/-- The edges without common end. -/
def Apart (ends : Fin k → Fin n × Fin n) (s t : Fin k) : Prop :=
  (ends s).1 ≠ (ends t).1 ∧ (ends s).1 ≠ (ends t).2 ∧ (ends s).2 ≠ (ends t).1 ∧
    (ends s).2 ≠ (ends t).2

instance (ends : Fin k → Fin n × Fin n) (s t : Fin k) : Decidable (Apart ends s t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Sets give paths.**  Closed connected sets holding the ends of the edges, disjoint for edges
without common end, give paths with the same disjointness. -/
theorem exists_paths_of_sets (ends : Fin k → Fin n × Fin n) (p : Fin n → ℂ)
    (S : Fin k → Set ℂ) (hc : ∀ s, IsClosed (S s)) (hp : ∀ s, IsPreconnected (S s))
    (h₁ : ∀ s, p (ends s).1 ∈ S s) (h₂ : ∀ s, p (ends s).2 ∈ S s)
    (hd : ∀ s t, Apart ends s t → Disjoint (S s) (S t)) :
    ∃ e : ∀ s, Path (p (ends s).1) (p (ends s).2),
      ∀ s t, Apart ends s t → Disjoint (range (e s)) (range (e t)) := by
  classical
  suffices key : ∀ j : ℕ, j ≤ k → ∃ T : Fin k → Set ℂ,
      (∀ s, IsClosed (T s) ∧ IsPreconnected (T s) ∧ p (ends s).1 ∈ T s ∧ p (ends s).2 ∈ T s) ∧
      (∀ s t, Apart ends s t → Disjoint (T s) (T t)) ∧
      ∀ s : Fin k, (s : ℕ) < j → ∃ γ : Path (p (ends s).1) (p (ends s).2), range γ = T s by
    obtain ⟨T, -, hT, hγ⟩ := key k le_rfl
    choose e he using fun s : Fin k => hγ s s.2
    exact ⟨e, fun s t h => by simpa [he] using hT s t h⟩
  intro j hj
  induction j with
  | zero => exact ⟨S, fun s => ⟨hc s, hp s, h₁ s, h₂ s⟩, hd, fun s h => absurd h (by simp)⟩
  | succ j ih =>
    obtain ⟨T, hT, hTd, hTγ⟩ := ih (Nat.le_of_succ_le hj)
    set q : Fin k := ⟨j, hj⟩
    have hO : IsClosed (⋃ t ∈ {t | Apart ends q t}, T t) :=
      (Set.toFinite _).isClosed_biUnion fun t _ => (hT t).1
    have hKU : T q ⊆ (⋃ t ∈ {t | Apart ends q t}, T t)ᶜ := fun x hx hxU => by
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hxU
      exact disjoint_left.1 (hTd q t ht) hx hxt
    obtain ⟨hqc, hqp, hq₁, hq₂⟩ := hT q
    have hU := hO.isOpen_compl.connectedComponentIn (x := p (ends q).1)
    have hsub := hqp.subset_connectedComponentIn hq₁ hKU
    obtain ⟨γ, hγ⟩ := ((hU.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 (hKU hq₁))).joinedIn _ (hsub hq₁) _ (hsub hq₂)
    have hγd : ∀ t, Apart ends q t → Disjoint (range γ) (T t) := fun t ht => by
      rw [disjoint_left]
      rintro _ ⟨u, rfl⟩ hu
      exact connectedComponentIn_subset _ _ (hγ u) (mem_biUnion (show t ∈ {t | _} from ht) hu)
    refine ⟨Function.update T q (range γ), fun s => ?_, fun s t h => ?_, fun s hs => ?_⟩
    · rcases eq_or_ne s q with rfl | hs
      · rw [Function.update_self]
        exact ⟨(isCompact_range γ.continuous).isClosed, isPreconnected_range γ.continuous,
          ⟨0, γ.source⟩, ⟨1, γ.target⟩⟩
      · rw [Function.update_of_ne hs]
        exact hT s
    · have hne : s ≠ t := fun e => h.1 (by rw [e])
      rcases eq_or_ne s q with rfl | hs
      · rw [Function.update_self, Function.update_of_ne hne.symm]
        exact hγd t h
      rcases eq_or_ne t q with rfl | ht
      · rw [Function.update_self, Function.update_of_ne hne]
        exact (hγd s ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩).symm
      rw [Function.update_of_ne hs, Function.update_of_ne ht]
      exact hTd s t h
    · rcases eq_or_ne s q with rfl | hsq
      · exact ⟨γ, (Function.update_self (β := fun _ => Set ℂ) q (range γ) T).symm⟩
      · obtain ⟨δ, hδ⟩ := hTγ s (by have := Fin.val_ne_iff.2 hsq; simp [q] at this; omega)
        exact ⟨δ, hδ.trans (Function.update_of_ne hsq _ _).symm⟩

/-- A drawing by paths with disjointness for edges without common end keeps vertices off the
edges they do not end, when every vertex off an edge ends an edge apart from it. -/
theorem path_ne_vertex {ends : Fin k → Fin n × Fin n} {p : Fin n → ℂ}
    {e : ∀ s, Path (p (ends s).1) (p (ends s).2)}
    (he : ∀ s t, Apart ends s t → Disjoint (range (e s)) (range (e t)))
    (hcov : ∀ s v, v ≠ (ends s).1 → v ≠ (ends s).2 →
      ∃ t, Apart ends s t ∧ (v = (ends t).1 ∨ v = (ends t).2))
    (s : Fin k) (v : Fin n) (h1 : v ≠ (ends s).1) (h2 : v ≠ (ends s).2) (x : unitInterval) :
    e s x ≠ p v := fun h => by
  obtain ⟨t, hst, rfl | rfl⟩ := hcov s v h1 h2
  · exact disjoint_left.1 (he s t hst) ⟨x, h⟩ ⟨0, (e t).source⟩
  · exact disjoint_left.1 (he s t hst) ⟨x, h⟩ ⟨1, (e t).target⟩

/-- Closed connected sets in the sphere less a point, read in the plane. -/
theorem exists_planar_sets {o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (p : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hinj : Function.Injective p)
    (ends : Fin k → Fin n × Fin n)
    (S : Fin k → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hc : ∀ s, IsClosed (S s))
    (hp : ∀ s, IsPreconnected (S s)) (h₁ : ∀ s, p (ends s).1 ∈ S s)
    (h₂ : ∀ s, p (ends s).2 ∈ S s) (hd : ∀ s t, Apart ends s t → Disjoint (S s) (S t))
    (ho : ∀ s, o ∉ S s) (hov : ∀ v, p v ≠ o) :
    ∃ (q : Fin n → ℂ) (e : ∀ s, Path (q (ends s).1) (q (ends s).2)), Function.Injective q ∧
      ∀ s t, Apart ends s t → Disjoint (range (e s)) (range (e t)) := by
  obtain ⟨Φ, hΦs, -⟩ := exists_planeChart o
  have hsrc : ∀ s, S s ⊆ Φ.source := fun s x hx => by
    rw [hΦs]
    exact fun e => ho s ((mem_singleton_iff.1 e) ▸ hx)
  obtain ⟨e, he⟩ := exists_paths_of_sets ends (fun v => Φ (p v)) (fun s => Φ '' S s)
    (fun s => ((hc s).isCompact.image_of_continuousOn (Φ.continuousOn.mono (hsrc s))).isClosed)
    (fun s => (hp s).image _ (Φ.continuousOn.mono (hsrc s)))
    (fun s => mem_image_of_mem Φ (h₁ s)) (fun s => mem_image_of_mem Φ (h₂ s))
    fun s t h => disjoint_image_image fun x hx y hy hxy =>
      disjoint_left.1 (hd s t h) hx (Φ.injOn (hsrc s hx) (hsrc t hy) hxy ▸ hy)
  refine ⟨_, e, fun u v h => hinj (Φ.injOn ?_ ?_ h), he⟩ <;> rw [hΦs] <;> exact hov _

/-- The complete graph on five points has no drawing by sets in the sphere less a point. -/
theorem false_of_sets_k5 {o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (p : Fin 5 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hinj : Function.Injective p)
    (S : Fin 10 → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hc : ∀ s, IsClosed (S s))
    (hp : ∀ s, IsPreconnected (S s)) (h₁ : ∀ s, p (endsK5 s).1 ∈ S s)
    (h₂ : ∀ s, p (endsK5 s).2 ∈ S s) (hd : ∀ s t, Apart endsK5 s t → Disjoint (S s) (S t))
    (ho : ∀ s, o ∉ S s) (hov : ∀ v, p v ≠ o) : False := by
  obtain ⟨q, e, hq, he⟩ := exists_planar_sets p hinj endsK5 S hc hp h₁ h₂ hd ho hov
  exact false_of_paths_k5 q hq e (path_ne_vertex he (by decide)) fun s t a b c d x y h =>
    disjoint_left.1 (he s t ⟨a, b, c, d⟩) ⟨x, h⟩ ⟨y, rfl⟩

/-- The utility graph has no drawing by sets in the sphere less a point. -/
theorem false_of_sets_k33 {o : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (p : Fin 6 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hinj : Function.Injective p)
    (S : Fin 9 → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hc : ∀ s, IsClosed (S s))
    (hp : ∀ s, IsPreconnected (S s)) (h₁ : ∀ s, p (endsK33 s).1 ∈ S s)
    (h₂ : ∀ s, p (endsK33 s).2 ∈ S s) (hd : ∀ s t, Apart endsK33 s t → Disjoint (S s) (S t))
    (ho : ∀ s, o ∉ S s) (hov : ∀ v, p v ≠ o) : False := by
  obtain ⟨q, e, hq, he⟩ := exists_planar_sets p hinj endsK33 S hc hp h₁ h₂ hd ho hov
  exact false_of_paths_k33 q hq e (path_ne_vertex he (by decide)) fun s t a b c d x y h =>
    disjoint_left.1 (he s t ⟨a, b, c, d⟩) ⟨x, h⟩ ⟨y, rfl⟩

end SkeinStructure.Guts

end
