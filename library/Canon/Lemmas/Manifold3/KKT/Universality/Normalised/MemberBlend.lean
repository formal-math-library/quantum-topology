/-
The blend of the pairs of one member, carried to the subfamilies containing it.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.FamilyPieces
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ChangedExtension
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PairTransport

/-!
# The blend of a member in every subfamily

A form and a direction map blended on the closed new tori of a member in the manifold of the
member alone are pulled back to the piece of the member in the manifold of every subfamily
containing it.  They are closed and antisymmetric there, agree with the given ones off the
blended region, and have decompositions near the diagonal for the carried framing.

## Main definitions and results

* `Manifold3.KKT.GluedFamily.blendRegion`: the blended region.
* `Manifold3.KKT.GluedFamily.memberBlend_spec`: the pulled-back blend.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.GluedFamily

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {U O : Fin d → Set M.carrier}
  (P : GluedFamily κ O)

/-- The closed region of a member in which its pairs are blended. -/
def blendRegion (s : Finset (Fin d)) (i : Fin d) : Set (P.manifold s).carrier :=
  ⋃ c ∈ memberSet S {i}, (P.gluing s).closedTorus c (19 / 20)

/-- The components of a member are components of every subfamily containing it. -/
theorem memberSet_singleton_subset {s : Finset (Fin d)} {i : Fin d} (hi : i ∈ s) :
    memberSet S {i} ⊆ memberSet S s := fun _ hc =>
  mem_memberSet.2 (Finset.mem_singleton.1 (mem_memberSet.1 hc) ▸ hi)

/-- It is closed. -/
theorem isClosed_blendRegion {s : Finset (Fin d)} {i : Fin d} (hi : i ∈ s) :
    IsClosed (P.blendRegion s i) :=
  (toFinite (memberSet S {i})).isClosed_biUnion fun _ hc =>
    (P.gluing s).isClosed_closedTorus (memberSet_singleton_subset hi hc) _

/-- It lies in the piece of the member. -/
theorem blendRegion_subset_piece {s : Finset (Fin d)} {i : Fin d} (hi : i ∈ s) :
    P.blendRegion s i ⊆ P.piece s (some i) := by
  refine iUnion₂_subset fun c hc => ?_
  rintro _ ⟨⟨t, w⟩, hw, rfl⟩
  have hci : c.1 = i := Finset.mem_singleton.1 (mem_memberSet.1 hc)
  have hmem : ∀ (θ : ℝ) (z : ℂ), ‖z‖ ≤ 1 → memberTubes κ c (θ, z) ∈ O i := fun θ z hz =>
    hci ▸ P.support_subset c.1 (P.tube_mem c θ z hz)
  exact (P.gluing s).tube_mem_piece (memberSet_singleton_subset hi hc)
    (fun θ _ z hz => hmem θ z hz.le) (range_subset_iff.2 fun θ => hmem θ 0 (by simp)) t
    (lt_of_le_of_lt hw (by norm_num : (19 / 20 : ℝ) < 1))

/-- A member in a subfamily is in the same state as alone. -/
theorem sameState_singleton {s : Finset (Fin d)} {i : Fin d} (hi : i ∈ s) :
    SameState (some i) s {i} := fun j hj => by
  cases Option.some.inj hj; simp [hi]

/-- The identification with the member alone carries the blended region onto that of the member
alone. -/
theorem change_mem_blendRegion_iff {s : Finset (Fin d)} {i : Fin d} (hi : i ∈ s)
    {x : (P.manifold s).carrier} (hx : x ∈ P.piece s (some i)) :
    P.change s {i} (some i) (sameState_singleton hi) x ∈ P.blendRegion {i} i ↔
      x ∈ P.blendRegion s i := by
  have htube : ∀ c ∈ memberSet S {i}, ∀ (t : ℝ) (w : ℂ),
      P.change s {i} (some i) (sameState_singleton hi) ((P.gluing s).tube c (t, w)) =
        (P.gluing {i}).tube c (t, w) := fun c hc t w =>
    (P.gluing s).transfer_tube (P.gluing {i}) (memberSet_singleton_subset hi hc) hc t w
  constructor
  · intro h
    obtain ⟨c, hc, ⟨t, w⟩, hw, e⟩ := mem_iUnion₂.1 h
    have hmem : (P.gluing s).tube c (t, w) ∈ P.blendRegion s i :=
      mem_iUnion₂.2 ⟨c, hc, mem_image_of_mem _ hw⟩
    rwa [(P.change s {i} (some i) (sameState_singleton hi)).toPartialEquiv.injOn hx
      (P.blendRegion_subset_piece hi hmem) (((htube c hc t w).trans e).symm)]
  · intro h
    obtain ⟨c, hc, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion₂.1 h
    rw [htube c hc t w]
    exact mem_iUnion₂.2 ⟨c, hc, mem_image_of_mem _ hw⟩

variable {τ : (p : M.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The blend of a member in every subfamily containing it**: pulled back from the member
alone. -/
theorem memberBlend_spec (D : MemberTurns κ U τ) (hD : D.support = P.support)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) {p : M.carrier} (hp : ∀ i, p ∉ O i)
    {s : Finset (Fin d)} {i : Fin d} (hi : i ∈ s)
    {θ : ∀ t, (q : (P.manifold t).carrier × (P.manifold t).carrier) →
      TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    {Dir : ∀ t, (P.manifold t).carrier × (P.manifold t).carrier → E₃}
    (hθc : ∀ x ∈ P.piece s (some i), ∀ y ∈ P.piece s (some i), x ≠ y →
      (x, y) ∉ P.blendRegion s i ×ˢ P.blendRegion s i → ∀ A B : E₃ × E₃,
      θ {i} (P.change s {i} (some i) (sameState_singleton hi) x,
          P.change s {i} (some i) (sameState_singleton hi) y)
        ![(mfderiv (𝓡 3) (𝓡 3) (P.change s {i} (some i) (sameState_singleton hi)) x A.1,
            mfderiv (𝓡 3) (𝓡 3) (P.change s {i} (some i) (sameState_singleton hi)) y A.2),
          (mfderiv (𝓡 3) (𝓡 3) (P.change s {i} (some i) (sameState_singleton hi)) x B.1,
            mfderiv (𝓡 3) (𝓡 3) (P.change s {i} (some i) (sameState_singleton hi)) y B.2)] =
        θ s (x, y) ![A, B])
    (hDc : ∀ x ∈ P.piece s (some i), ∀ y ∈ P.piece s (some i),
      Dir {i} (P.change s {i} (some i) (sameState_singleton hi) x,
          P.change s {i} (some i) (sameState_singleton hi) y) = Dir s (x, y))
    {ν : (q : (P.manifold {i}).carrier × (P.manifold {i}).carrier) →
      TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    {D₁ : (P.manifold {i}).carrier × (P.manifold {i}).carrier → E₃}
    (hν : IsSmoothFormOn I₂
      {q | q.1 ≠ q.2 ∧ q.1 ≠ (P.gluing {i}).map p ∧ q.2 ≠ (P.gluing {i}).map p} ν)
    (hdν : ∀ q : (P.manifold {i}).carrier × (P.manifold {i}).carrier, q.1 ≠ q.2 →
      q.1 ≠ (P.gluing {i}).map p → q.2 ≠ (P.gluing {i}).map p → extDeriv I₂ ν q = 0)
    (hsν : ∀ q : (P.manifold {i}).carrier × (P.manifold {i}).carrier, q.1 ≠ q.2 →
      q.1 ≠ (P.gluing {i}).map p → q.2 ≠ (P.gluing {i}).map p →
      pullback I₂ I₂ Prod.swap ν q = -ν q)
    (hoff : ∀ q, (∀ c ∈ memberSet S {i},
        q ∉ (P.gluing {i}).closedTorus c (19 / 20) ×ˢ (P.gluing {i}).closedTorus c (19 / 20)) →
      ν q = θ {i} q ∧ D₁ q = Dir {i} q)
    (hD₁ : ∀ q, D₁ q.swap = -D₁ q)
    (hd₁ : ∀ x, x ≠ (P.gluing {i}).map p → ∀ v : E₃,
      mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => D₁ (x, y)) x (D.framing (P.gluing {i}) x v) = v)
    (hloc : ∀ x, ∃ (W : Set ((P.manifold {i}).carrier × (P.manifold {i}).carrier))
        (β : (q : (P.manifold {i}).carrier × (P.manifold {i}).carrier) →
          TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
      IsOpen W ∧ (x, x) ∈ W ∧ IsSmoothFormOn I₂ W β ∧
      (∀ z ∈ W, z.1 ≠ (P.gluing {i}).map p → z.2 ≠ (P.gluing {i}).map p →
        ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ D₁ z) ∧
      (∀ z ∈ W, z.1 ≠ z.2 → z.1 ≠ (P.gluing {i}).map p → z.2 ≠ (P.gluing {i}).map p →
        ν z = directionAngle I₂ D₁ z + β z) ∧
      ∀ y, (y, y) ∈ W → pullback (𝓡 3) I₂ (fun y => (y, y)) β y = 0) :
    let g := P.change s {i} (some i) (sameState_singleton hi)
    let ν' := pullback I₂ I₂ (Prod.map g g) ν
    let D' := D₁ ∘ Prod.map g g
    let Q := P.piece s (some i) ×ˢ P.piece s (some i) \ {q | q.1 = q.2}
    IsSmoothFormOn I₂ Q ν' ∧
    (∀ q ∈ Q, extDeriv I₂ ν' q = 0) ∧
    (∀ q ∈ Q, pullback I₂ I₂ Prod.swap ν' q = -ν' q) ∧
    (∀ q ∈ Q, q ∉ P.blendRegion s i ×ˢ P.blendRegion s i → ν' q = θ s q) ∧
    (∀ q ∈ P.piece s (some i) ×ˢ P.piece s (some i),
      q ∉ P.blendRegion s i ×ˢ P.blendRegion s i → D' q = Dir s q) ∧
    (∀ q : (P.manifold s).carrier × (P.manifold s).carrier, D' q.swap = -D' q) ∧
    (∀ x ∈ P.piece s (some i), ∀ v : E₃,
      mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => D' (x, y)) x (D.framing (P.gluing s) x v) = v) ∧
    ∀ x ∈ P.piece s (some i),
      ∃ (W : Set ((P.manifold s).carrier × (P.manifold s).carrier))
        (β : (q : (P.manifold s).carrier × (P.manifold s).carrier) →
          TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
        IsOpen W ∧ (x, x) ∈ W ∧ W ⊆ P.piece s (some i) ×ˢ P.piece s (some i) ∧
        IsSmoothFormOn I₂ W β ∧
        (∀ z ∈ W, ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ D' z) ∧
        (∀ z ∈ W, z.1 ≠ z.2 → ν' z = directionAngle I₂ D' z + β z) ∧
        ∀ y, (y, y) ∈ W → pullback (𝓡 3) I₂ (fun y => (y, y)) β y = 0 := by
  intro g ν' D' Q
  have hopen : IsOpen (P.piece s (some i)) := (P.gluing s).isOpen_piece (P.isOpen_nbhd i)
  have hg : ∀ x ∈ P.piece s (some i), ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x := fun x hx =>
    g.contMDiffOn_toFun.contMDiffAt (hopen.mem_nhds hx)
  have hne : ∀ x ∈ P.piece s (some i), g x ≠ (P.gluing {i}).map p := by
    intro x hx e
    have h₁ : g x ∈ P.piece {i} (some i) := g.map_source hx
    exact P.mem_piece_none.2 ⟨p, hp, rfl⟩ (mem_iUnion.2 ⟨i, e ▸ h₁⟩)
  have hQ : IsOpen Q := (hopen.prod hopen).sdiff (isClosed_eq continuous_fst continuous_snd)
  have hmap : MapsTo (Prod.map g g) Q
      {q | q.1 ≠ q.2 ∧ q.1 ≠ (P.gluing {i}).map p ∧ q.2 ≠ (P.gluing {i}).map p} := fun q hq =>
    ⟨fun e => hq.2 (g.toPartialEquiv.injOn hq.1.1 hq.1.2 e), hne _ hq.1.1, hne _ hq.1.2⟩
  have hout : ∀ q ∈ P.piece s (some i) ×ˢ P.piece s (some i),
      q ∉ P.blendRegion s i ×ˢ P.blendRegion s i → ν (Prod.map g g q) = θ {i} (Prod.map g g q) ∧
        D₁ (Prod.map g g q) = Dir {i} (Prod.map g g q) := fun q hq hqB => hoff _ fun c hc hmem =>
    hqB ⟨(P.change_mem_blendRegion_iff hi hq.1).1 (mem_iUnion₂.2 ⟨c, hc, hmem.1⟩),
      (P.change_mem_blendRegion_iff hi hq.2).1 (mem_iUnion₂.2 ⟨c, hc, hmem.2⟩)⟩
  refine ⟨isSmoothFormOn_pullback_pairs hg hν hQ sdiff_subset hmap, fun q hq => ?_, ?_, ?_,
    fun q hq hqB => (hout q hq hqB).2.trans (hDc q.1 hq.1 q.2 hq.2), fun q => hD₁ (Prod.map g g q),
    fun x hx v => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hmap hq
    exact extDeriv_pullback_pairs hg hν hQ sdiff_subset hmap hq (hdν _ h1 h2 h3)
  · rintro ⟨x, y⟩ hq
    obtain ⟨h1, h2, h3⟩ := hmap hq
    exact pullback_swap_pullback_pairs hg hq.1.1 hq.1.2 (hsν _ h1 h2 h3)
  · rintro ⟨x, y⟩ hq hqB
    refine ext_pairs fun a b a' b' => ?_
    rw [pullback_pairs_apply hg hq.1.1 hq.1.2]
    exact (congrArg (fun F : TangentSpace I₂ (g x, g y) [⋀^Fin 2]→L[ℝ] ℝ =>
      F ![(mfderiv (𝓡 3) (𝓡 3) g x a, mfderiv (𝓡 3) (𝓡 3) g y b),
        (mfderiv (𝓡 3) (𝓡 3) g x a', mfderiv (𝓡 3) (𝓡 3) g y b')])
      (hout _ hq.1 hqB).1).trans (hθc x hq.1.1 y hq.1.2 hq.2 hqB (a, b) (a', b'))
  · obtain ⟨W, β, -, hxW, -, hsm, -, -⟩ := hloc (g x)
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₃) (fun z => D₁ (g x, z)) (g x) :=
      ((hsm _ hxW (hne x hx) (hne x hx)).comp (g x)
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    refine (mfderiv_comp_pairs hg hx hd _).trans ?_
    rw [P.framing_change D hD hU s {i} (some i) (sameState_singleton hi) hx v]
    exact hd₁ (g x) (hne x hx) v
  · obtain ⟨W, β, hW, hxW, hβ, hsm, hdec, hdiag⟩ := hloc (g x)
    have hW' : IsOpen (P.piece s (some i) ×ˢ P.piece s (some i) ∩ Prod.map g g ⁻¹' W) :=
      (g.contMDiffOn_toFun.continuousOn.prodMap
        g.contMDiffOn_toFun.continuousOn).isOpen_inter_preimage (hopen.prod hopen) hW
    have hD' : ∀ z ∈ P.piece s (some i) ×ˢ P.piece s (some i) ∩ Prod.map g g ⁻¹' W,
        ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ D₁ (Prod.map g g z) := fun z hz =>
      hsm _ hz.2 (hne _ hz.1.1) (hne _ hz.1.2)
    refine ⟨_, pullback I₂ I₂ (Prod.map g g) β, hW', ⟨⟨hx, hx⟩, hxW⟩, inter_subset_left,
      isSmoothFormOn_pullback_pairs hg hβ hW' inter_subset_left fun z hz => hz.2,
      fun z hz => (hD' z hz).comp z ((hg _ hz.1.1).prodMap' (hg _ hz.1.2)), fun z hz hz12 => ?_,
      fun y hy => pullback_diag_pullback_pairs hg hy.1.1 (hdiag _ hy.2)⟩
    exact pullback_pairs_eq_add hg hz.1 ((hD' z hz).mdifferentiableAt (by simp))
      (hdec _ hz.2 (fun e => hz12 (g.toPartialEquiv.injOn hz.1.1 hz.1.2 e)) (hne _ hz.1.1)
        (hne _ hz.1.2))
end Manifold3.KKT.GluedFamily

end
