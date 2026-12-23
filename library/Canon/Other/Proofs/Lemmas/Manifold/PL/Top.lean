import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Circuit
import Canon.Other.Proofs.Lemmas.Manifold.PL.FullDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.Push
import Canon.Other.Proofs.Lemmas.Manifold.PL.RimLabel

/-!
# The top of the tower

In a three-manifold complex with all mod 2 edge cocycles coboundaries, a closed walk in an open
part of the boundary with non-trivial product of labels yields a properly embedded disc whose rim
is essential: a cycle in the walk keeps the non-trivial product, bounds a full disc in the boundary
of a subdivision, and that disc is pushed off the boundary.
-/

open Set Topology
open Canon.TriangleSurface

namespace Canon

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
  {R : Set E} {y₀ : Y}

/-- A constant step has trivial label. -/
theorem rimLabel_self (ρ : C(R, Y)) (u : E) : rimLabel y₀ ρ u u = 1 := by
  by_cases h : ∃ h : segment ℝ u u ⊆ R, Joined y₀ (ρ ⟨u, h (left_mem_segment ℝ u u)⟩)
  · obtain ⟨h, -⟩ := h
    exact mul_eq_left.1
      (rimLabel_mul ρ (convex_segment u u) h (left_mem_segment ℝ u u) (left_mem_segment ℝ u u)
        (left_mem_segment ℝ u u))
  · rw [rimLabel, dif_neg h]

variable [FiniteDimensional ℝ E] [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] in
/-- A closed walk in the complex and in `R` with non-trivial product of labels contains a cycle of
edges on which the map is essential. -/
theorem exists_essential_cycle (ρ : C(R, Y)) (l : List E)
    (hl : ∀ p ∈ cyclicPairs l, (∃ s ∈ K.faces, p.1 ∈ s ∧ p.2 ∈ s) ∧ segment ℝ p.1 p.2 ⊆ R)
    (hne : rimProd (rimLabel y₀ ρ) l ≠ 1) :
    ∃ l' : List E, l'.Nodup ∧ 3 ≤ l'.length ∧
      (∀ p ∈ cyclicPairs l', ({p.1, p.2} : Finset E) ∈ K.faces ∧
        convexHull ℝ (({p.1, p.2} : Finset E) : Set E) ⊆ R) ∧
      IsEssential R ρ (⋃ e ∈ ((cyclicPairs l').map fun p ↦ ({p.1, p.2} : Finset E)).toFinset,
        convexHull ℝ (e : Set E)) := by
  classical
  cases l with
  | nil => simp [rimProd, cyclicPairs] at hne
  | cons x t =>
  rw [rimProd_cons] at hne
  obtain ⟨a, u, hnd, hlen, hchain, hne'⟩ := exists_nodup_cycle (rimLabel y₀ ρ)
    (fun a b ↦ rimLabel_symm y₀ ρ a b) (rimLabel_self ρ) x t
    ((forall_mem_cyclicPairs_iff
      (P := fun a b ↦ (∃ s ∈ K.faces, a ∈ s ∧ b ∈ s) ∧ segment ℝ a b ⊆ R) x t).1 hl) hne
  have hpairs := (forall_mem_cyclicPairs_iff a u).2 hchain
  rw [← rimProd_cons] at hne'
  have h3 : 3 ≤ (a :: u).length := by simp; omega
  have hcirc := isCircuit_of_nodup hnd h3
  set Z := ((cyclicPairs (a :: u)).map fun p ↦ ({p.1, p.2} : Finset E)).toFinset with hZ
  have hmem : ∀ {e}, e ∈ Z ↔ ∃ p ∈ cyclicPairs (a :: u), ({p.1, p.2} : Finset E) = e := by
    simp [hZ]
  have hface : ∀ p ∈ cyclicPairs (a :: u), ({p.1, p.2} : Finset E) ∈ K.faces := fun p hp ↦ by
    obtain ⟨⟨s, hs, h1, h2⟩, -⟩ := hpairs p hp
    exact K.down_closed hs (by simp [Finset.insert_subset_iff, h1, h2]) (Finset.insert_nonempty _ _)
  have hhull : ∀ p : E × E,
      convexHull ℝ (({p.1, p.2} : Finset E) : Set E) = segment ℝ p.1 p.2 := fun p ↦ by
    rw [Finset.coe_pair, convexHull_pair]
  -- all the vertices lie over the component of the base point
  let V : E → Prop := fun v ↦ ∃ h : v ∈ R, Joined y₀ (ρ ⟨v, h⟩)
  have hstep : ∀ p ∈ cyclicPairs (a :: u), V p.1 ↔ V p.2 := fun p hp ↦ by
    have h := (hpairs p hp).2
    exact ⟨fun ⟨_, hj⟩ ↦ ⟨h (right_mem_segment ℝ p.1 p.2), hj.trans ⟨(segPath h).map ρ.continuous⟩⟩,
      fun ⟨_, hj⟩ ↦ ⟨h (left_mem_segment ℝ p.1 p.2),
        hj.trans ⟨((segPath h).map ρ.continuous).symm⟩⟩⟩
  obtain ⟨p₀, hp₀, hp₀1⟩ : ∃ p ∈ cyclicPairs (a :: u), rimLabel y₀ ρ p.1 p.2 ≠ 1 := by
    by_contra! h
    exact hne' (List.prod_eq_one fun g hg ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
      exact h p hp)
  have hV₀ : V p₀.2 := by
    by_contra hn
    refine hp₀1 ?_
    rw [rimLabel, dif_neg fun ⟨h, hj⟩ ↦ hn ⟨h (left_mem_segment ℝ _ _), hj⟩]
  have hall : Z.filter (fun e : Finset E ↦ ∃ v ∈ e, V v) = Z :=
    hcirc.eq_of_closed _ (Finset.filter_subset _ _)
      ⟨_, Finset.mem_filter.2 ⟨hmem.2 ⟨p₀, hp₀, rfl⟩, p₀.2, by simp, hV₀⟩⟩
      fun e he f hf ⟨v, hv⟩ ↦ by
        obtain ⟨he, w, hwe, hw⟩ := Finset.mem_filter.1 he
        rw [Finset.mem_inter] at hv
        refine Finset.mem_filter.2 ⟨hf, v, hv.2, ?_⟩
        obtain ⟨p, hp, rfl⟩ := hmem.1 he
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwe hv
        rcases hwe with rfl | rfl <;> rcases hv.1 with rfl | rfl
        exacts [hw, (hstep p hp).1 hw, (hstep p hp).2 hw, hw]
  obtain ⟨p₁, hp₁, hp₁a⟩ : ∃ p ∈ cyclicPairs (a :: u), p.1 = a := by
    have : a ∈ (cyclicPairs (a :: u)).map Prod.fst := by
      rw [cyclicPairs, List.map_fst_zip (by simp)]; exact List.mem_cons_self
    simpa using this
  obtain ⟨-, v, hv, hVv⟩ := Finset.mem_filter.1 (hall.symm ▸ hmem.2 ⟨p₁, hp₁, rfl⟩ :
    ({p₁.1, p₁.2} : Finset E) ∈ Z.filter fun e : Finset E ↦ ∃ v ∈ e, V v)
  obtain ⟨haR, hja⟩ : V a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    exacts [hp₁a ▸ hVv, hp₁a ▸ (hstep p₁ hp₁).2 hVv]
  have hess := (rimProd_ne_one_iff_isEssential ρ hnd hlen (fun p hp ↦ (hpairs p hp).2)
    (fun p hp q hq hpq ↦ ?_) haR hja).1 hne'
  · refine ⟨a :: u, hnd, h3, fun p hp ↦ ⟨hface p hp, hhull p ▸ (hpairs p hp).2⟩, ?_⟩
    convert hess using 1
    ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e, he, hy⟩
      obtain ⟨p, hp, rfl⟩ := hmem.1 he
      exact ⟨p, hp, hhull p ▸ hy⟩
    · rintro ⟨p, hp, hy⟩; exact ⟨_, hmem.2 ⟨p, hp, rfl⟩, (hhull p).symm ▸ hy⟩
  · intro y hy
    rw [← hhull p, ← hhull q] at hy
    have h := K.inter_subset_convexHull (hface p hp) (hface q hq) hy
    have hsub : (({p.1, p.2} : Finset E) ∩ {q.1, q.2}).card ≤ 1 := by
      by_contra hlt
      refine hpq (eq_of_pair_eq hnd h3 hp hq ?_)
      have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left
        (s₁ := ({p.1, p.2} : Finset E)) (s₂ := {q.1, q.2})) (Finset.card_le_two.trans (by omega))
      have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right
        (s₁ := ({p.1, p.2} : Finset E)) (s₂ := {q.1, q.2})) (Finset.card_le_two.trans (by omega))
      exact h1.symm.trans h2
    rw [← Finset.coe_inter] at h
    rw [(Set.Subsingleton.convex fun a ha b hb ↦
      Finset.card_le_one.1 hsub a ha b hb).convexHull_eq] at h
    simpa using h

/-- The top of the tower: when all edge cocycles of all subdivisions are coboundaries, a closed
walk in an open part `R` of the boundary with non-trivial product of labels gives a properly
embedded disc with essential rim in `R`. -/
theorem exists_disc_of_walk (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hcob : ∀ K' : Geometry.SimplicialComplex ℝ E, K'.faces.Finite → IsSubdivision K' K →
      ∀ c, IsEdgeCocycle K' c → ∃ φ : E → ZMod 2,
        ∀ s ∈ K'.faces, ∀ a ∈ s, ∀ b ∈ s, c a b = φ a + φ b)
    (hR : ∃ U, IsOpen U ∧ R = plBoundary 3 K.space ∩ U) (ρ : C(R, Y)) (l : List E)
    (hl : ∀ p ∈ cyclicPairs l, (∃ s ∈ K.faces, p.1 ∈ s ∧ p.2 ∈ s) ∧ segment ℝ p.1 p.2 ⊆ R)
    (hne : rimProd (rimLabel y₀ ρ) l ≠ 1) :
    ∃ j, IsPLDiscIn K.space R j ∧ IsEssential R ρ (j '' plSphere 1) := by
  classical
  obtain ⟨l', hnd, h3, hseg, hess⟩ := exists_essential_cycle ρ l hl hne
  set Z := ((cyclicPairs l').map fun p ↦ ({p.1, p.2} : Finset E)).toFinset with hZ
  have hRb : R ⊆ plBoundary 3 K.space := by
    obtain ⟨U, -, rfl⟩ := hR
    exact inter_subset_left
  have hcirc : IsCircuit Z := isCircuit_of_nodup hnd h3
  have hZe : Z ⊆ edges (boundaryTriangles (topFaces hK 3)) := fun e he ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    exact mem_edges_boundaryTriangles hK hX (hseg p hp).1 (hcirc.card_eq _ he)
      ((hseg p hp).2.trans hRb)
  obtain ⟨-, -, hac⟩ := boundaryTriangles_topFaces_spec hK hX
    (hcob K hK ⟨rfl, fun s hs ↦ ⟨s, hs, subset_convexHull ℝ _⟩⟩)
  obtain ⟨R₀, hR₀⟩ := hac _ fun v ↦ edgeSum_cycle_eq_zero hnd h3 hZe v
  obtain ⟨K', hK', hspace, D, hD, hDK, hfull, hDb, hDZ⟩ :=
    exists_full_boundary_disc hK hX hcob hcirc (fun e he ↦ hZe he) hR₀
  rw [← hspace] at hX hR ⊢
  obtain ⟨ε, hε, hpush⟩ :=
    exists_pushed_disc hK' hX hD hDK hfull (.inr hDb) hR ρ (hDZ.symm ▸ hess)
  obtain ⟨j, hj, hje, -⟩ := hpush (fun v ↦ if v ∈ vertices D then ε / 2 else -1)
    (fun v hv ↦ by simp [hv, hε]) (fun b _ hb ↦ by simp [hb])
    (fun v hv b _ hb ↦ by simp [hv, hb, hε])
  exact ⟨j, hj, hje⟩

end Canon
