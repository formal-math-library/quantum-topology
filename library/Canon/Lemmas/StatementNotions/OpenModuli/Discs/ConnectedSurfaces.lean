/-
The classification of connected surfaces with open boundaries and without free circles.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.ConnectedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Classification

/-!
# Connected surfaces with open boundaries

Connected thick surfaces with an open boundary on each boundary circle are classified by the order
of the open boundaries along the free boundary and by the Euler characteristic.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_isSmoothIso_of_eulerCharacteristic`
-/

open AlgebraicTopology ChainFactorization Set Function Topology Manifold OpenClosedTFT
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {X Y : SurfaceFamily α β 0}

/-- Diffeomorphisms that preserve the orientation and the ends are smooth isomorphisms of surfaces
with an open boundary on each boundary circle. -/
theorem isSmoothIso_of_diffeomorph {b : ExtendedSimplex 0}
    {o : Manifold.Orientation (𝓡∂ 2) X.carrier} {o' : Manifold.Orientation (𝓡∂ 2) Y.carrier}
    (ho : IsComplexOrientation o (X.J b)) (ho' : IsComplexOrientation o' (Y.J b))
    {Φ : X.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier} (hΦ : o.Preserves o' Φ)
    (hends : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → Φ (X.ends b k z) = Y.ends b k z)
    (hX : ∀ x, ∃ k, ConnectedComponents.mk x = X.side k k.isRight) :
    IsSmoothIso X Y fun _ => Φ := by
  have hcol : ∀ b k z, (Y.collarStrip b k).toFun z = Φ ((X.collarStrip b k).toFun z) := by
    intro b' k z
    obtain rfl := Subsingleton.elim b b'
    have h3 : toHalfAnnulus z.1 = z := Subtype.ext (coe_toHalfAnnulus z.2)
    rcases k with k | k
    · have h4 := hends (.inl k) z.1 z.2.1 z.2.2
      simp only [ends, Sum.elim_inl, comp_apply, h3] at h4
      exact h4.symm
    · have h4 := hends (.inr k) (halfTurn z.1) (halfTurn_mem z.2.1 z.2.2).1
        (halfTurn_mem z.2.1 z.2.2).2
      simp only [ends, Sum.elim_inr, comp_apply,
        halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans z.2.1)), h3] at h4
      exact h4.symm
  have hφ : IsEmbeddingFamily fun _ : ExtendedSimplex 0 => (Φ : X.carrier → Y.carrier) :=
    .const 0 Φ.isLocalDiffeomorph Φ.injective
  refine ⟨⟨hφ, fun b' x v => ?_, fun b x y hxy => ?_⟩, fun _ => Φ.surjective,
    fun k b z => (hcol b (.inl k) z).symm, fun k b z => (hcol b (.inr k) z).symm⟩
  · obtain rfl := Subsingleton.elim b b'
    exact ho.exists_eq ho' (X.isComplexFamily.comp_self b) (Y.isComplexFamily.comp_self b) (hΦ x) v
  · obtain ⟨k, hk⟩ := hX x
    rw [label_eq_of_mk_eq_side hk, label_eq_of_mk_eq_side (X := Y) (x := y) (e := k)
      (s := k.isRight)]
    rw [← mapParts_side hφ (fun b z => hcol b k z), ← hk, hφ.mapParts_mk b hxy]

/-- Every part of the boundary begins at a wider end if it is a side of an open boundary. -/
theorem exists_mem_connectedComponentIn {b : ExtendedSimplex 0} {R : ℝ}
    {o : Manifold.Orientation (𝓡∂ 2) X.carrier}
    {e : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → X.carrier} (hR : 8 < R)
    (he : IsEnds R o e) (h : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → X.ends b k z = e k z)
    (hX : ∀ x, ∃ k, ConnectedComponents.mk x = X.side k k.isRight) :
    ∀ x ∈ (𝓡∂ 2).boundary X.carrier, ∃ k,
      x ∈ connectedComponentIn ((𝓡∂ 2).boundary X.carrier) (e k (edgePoint (-8))) := by
  intro x hx
  have h1 : |(-8 : ℝ)| = 8 := by norm_num
  obtain ⟨k, hk⟩ := hX ⟨x, hx⟩
  refine ⟨k, (mem_connectedComponentIn_iff (x := ⟨_, he.edge_mem_boundary k (u := -8)
    (by norm_num) (h1.trans_lt hR)⟩) (y := ⟨x, hx⟩)).2 ?_⟩
  rw [mk_wide_edgePoint hR he h k h1 rfl, if_neg (by norm_num), hk]

/-- **Surfaces of genus zero without free boundary circles**: the Euler characteristic and the
number of cycles of open boundaries tell that each part of the free boundary is a side of an open
boundary. -/
theorem IsThick.exists_mk_eq_side (hX : X.IsThick) [PathConnectedSpace X.carrier]
    (hχ : 2 ≤ eulerCharacteristic X.carrier +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid X.next))) (x : (𝓡∂ 2).boundary X.carrier) :
    ∃ k, ConnectedComponents.mk x = X.side k k.isRight := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  obtain ⟨R, e, hR, he, hXe⟩ := hX.exists_isEnds ho
  have h8 : (1 : ℝ) < 8 := by norm_num
  have h1 : |(-8 : ℝ)| = 8 := by norm_num
  have h2 : |(8 : ℝ)| = 8 := by norm_num
  have hb : ∀ k u, |u| = 8 → e k (edgePoint u) ∈ (𝓡∂ 2).boundary X.carrier := fun k u hu =>
    he.edge_mem_boundary k (hu ▸ h8) (hu ▸ hR)
  obtain ⟨i, hi⟩ := he.exists_mem_of_le_eulerCharacteristic h8 hR (fun i k => by
    rw [mem_connectedComponentIn_iff (x := ⟨_, hb i _ h1⟩) (y := ⟨_, hb k _ h2⟩),
      mk_wide_edgePoint hR he hXe i h1 rfl, mk_wide_edgePoint hR he hXe k h2 rfl,
      if_neg (by norm_num), if_pos (by norm_num), ← next_eq_iff]) hχ x.2
  refine ⟨i, ?_⟩
  rw [mem_connectedComponentIn_iff (x := ⟨_, hb i _ h1⟩) (y := x),
    mk_wide_edgePoint hR he hXe i h1 rfl, if_neg (by norm_num)] at hi
  exact hi.symm

/-- **The classification** of connected surfaces with an open boundary on each boundary circle. -/
theorem IsThick.exists_isSmoothIso_of_eulerCharacteristic (hX : X.IsThick) (hY : Y.IsThick)
    [PathConnectedSpace X.carrier] [PathConnectedSpace Y.carrier] (h : X.next = Y.next)
    (hXs : ∀ x, ∃ k, ConnectedComponents.mk x = X.side k k.isRight)
    (hYs : ∀ x, ∃ k, ConnectedComponents.mk x = Y.side k k.isRight)
    (hχ : eulerCharacteristic X.carrier = eulerCharacteristic Y.carrier) :
    ∃ φ, IsSmoothIso X Y φ := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  obtain ⟨o', ho'⟩ := Y.exists_isComplexOrientation b
  obtain ⟨R, e, hR, he, hXe⟩ := hX.exists_isEnds ho
  obtain ⟨R', e', hR', he', hYe⟩ := hY.exists_isEnds ho'
  have h8 : (1 : ℝ) < 8 := by norm_num
  have h1 : |(-8 : ℝ)| = 8 := by norm_num
  have h2 : |(8 : ℝ)| = 8 := by norm_num
  have hb : ∀ k u, |u| = 8 → e k (edgePoint u) ∈ (𝓡∂ 2).boundary X.carrier := fun k u hu =>
    he.edge_mem_boundary k (hu ▸ h8) (hu ▸ hR)
  have hb' : ∀ k u, |u| = 8 → e' k (edgePoint u) ∈ (𝓡∂ 2).boundary Y.carrier := fun k u hu =>
    he'.edge_mem_boundary k (hu ▸ h8) (hu ▸ hR')
  obtain ⟨Φ, hΦ, hΦe⟩ := he.exists_diffeomorph_of_eulerCharacteristic he' h8 hR hR'
    (exists_mem_connectedComponentIn hR he hXe hXs)
    (exists_mem_connectedComponentIn hR' he' hYe hYs) (fun i k => by
      rw [mem_connectedComponentIn_iff (x := ⟨_, hb i _ h1⟩) (y := ⟨_, hb k _ h2⟩),
        mk_wide_edgePoint hR he hXe i h1 rfl, mk_wide_edgePoint hR he hXe k h2 rfl,
        mem_connectedComponentIn_iff (x := ⟨_, hb' i _ h1⟩) (y := ⟨_, hb' k _ h2⟩),
        mk_wide_edgePoint hR' he' hYe i h1 rfl, mk_wide_edgePoint hR' he' hYe k h2 rfl,
        if_neg (by norm_num), if_pos (by norm_num), ← next_eq_iff, ← next_eq_iff, h]
      exact id) hχ
  have hends : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → Φ (X.ends b k z) = Y.ends b k z :=
    fun k z hz hz' => by rw [hXe k z hz hz', hYe k z hz hz', hΦe k z hz hz'.le]
  exact ⟨_, isSmoothIso_of_diffeomorph ho ho' hΦ hends hXs⟩

end StatementNotions.OpenModuli.SurfaceFamily
