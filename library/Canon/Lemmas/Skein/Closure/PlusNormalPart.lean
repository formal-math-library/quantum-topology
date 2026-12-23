/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.Leading
import Canon.Lemmas.QuantumTrace.LiftGluing
import Canon.Lemmas.Skein.EdgeStateSum
import Canon.Lemmas.Skein.FaceLiftStates

/-!
# The parts of a plus normal tangle

Let `J : S₁ → S` be a map of triangulated surfaces which carries the faces of `S₁` to faces of
`S`: the characteristic map of the face `f` of `S₁`, followed by `J`, is the characteristic map
of the face `φ f` of `S`.  (Examples are the projection of a surface cut along some of its
edges, the inclusion of a union of faces, and their composites.)  Let `K` be a plus normal
stated tangle of `S` (`Skein.IsPlusNormal`) and `K₁` a stated tangle of `S₁` whose bands are the
preimage of the bands of `K`, with any states on its ends, which is vertically transverse to the
inner edges of `S₁` at once.  Then `K₁` is plus normal: its pieces in the faces have the bands
of the pieces of `K`, so after their states are replaced by `+` they are the same families of
corner arcs.  The type of `K₁` has the same total number of points on every side of every face
as the type of `K`, and on a boundary edge it is given by the state sum of `K₁` there.

## Main statement

* `Skein.IsPlusNormal.of_eq_preimage`: a part of a plus normal tangle is plus normal.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v v₁ t t₁

namespace Skein

variable {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] {F : Type v} {E : Type t} {F₁ : Type v₁} {E₁ : Type t₁}
  {lam : IdealTriangulation S F E} {lam₁ : IdealTriangulation S₁ F₁ E₁}
  {χ : F → ModelTriangle.{u} → S} {χ₁ : F₁ → ModelTriangle.{u} → S₁}

open Classical in
/-- The number of the ends of a system of rectangles over a set is the number of those with
the label `1` plus the number of those with the label `-1`, for any labels `±1` of the ends. -/
theorem paramStateSum_one_eq_card_add_card {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ)
    (σ : Fin m → Bool → ℤˣ) (C : Set M) :
    paramStateSum a (fun _ _ => 1) C =
      (Nat.card {e : Fin m × Bool // σ e.1 e.2 = 1 ∧ (a e.1 (endParam e.2, 0)).1 ∈ C} : ℤ) +
        Nat.card {e : Fin m × Bool // σ e.1 e.2 = -1 ∧ (a e.1 (endParam e.2, 0)).1 ∈ C} := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_add_distrib]
  unfold paramStateSum
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hC : (a e.1 (endParam e.2, 0)).1 ∈ C
  · rcases Int.units_eq_one_or (σ e.1 e.2) with h1 | h1
    · simp [hC, h1]
    · simp [hC, h1]
  · simp [hC]

/-- **A part of a plus normal tangle is plus normal.**  Let the map `J : S₁ → S` of triangulated
surfaces carry the face `f` of `S₁` to the face `φ f` of `S`, characteristic maps being kept,
and let `ψ` be the corresponding map of the labels of the edges.  Let `K` be a plus normal
stated tangle of `S` of type `ν`, and `K₁` a stated tangle of `S₁` whose bands are the preimage
of the bands of `K` and which is vertically transverse to the inner edges of `S₁` at once.  Then
`K₁` is plus normal of a type `ν₁` with the same total numbers of points on the edges as `ν`;
on a boundary edge the difference of the two numbers of `ν₁` is the state sum of `K₁`. -/
theorem IsPlusNormal.of_eq_preimage
    (hχ₁ : lam₁.IsFaceMapFamily ModelTriangle.triangulation.{u} χ₁)
    {J : S₁ → S} {φ : F₁ → F} {ψ : E₁ → E} (hJ : ∀ f d, J (χ₁ f d) = χ (φ f) d)
    (hψ : ∀ f i, ψ (lam₁.side f i) = lam.side (φ f) i)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {ν : E → ℕ × ℕ} (hK : IsPlusNormal lam χ K ν)
    {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁} (hB : K₁.1.1 = Prod.map J id ⁻¹' K.1.1)
    (htr : K₁.IsJointlyVerticallyTransverse
      fun e : {e : E₁ // ¬ lam₁.IsBoundaryEdge e} => lam₁.edgeSet e.1) :
    ∃ ν₁ : E₁ → ℕ × ℕ, IsPlusNormal lam₁ χ₁ K₁ ν₁ ∧
      (∀ e, (ν₁ e).1 + (ν₁ e).2 = (ν (ψ e)).1 + (ν (ψ e)).2) ∧
      ∀ e, lam₁.IsBoundaryEdge e →
        K₁.stateSum (lam₁.edgeSet e) = ((ν₁ e).1 : ℤ) - (ν₁ e).2 := by
  classical
  have := lam₁.t2Space
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτ
  obtain ⟨-, K₀, P, m, α, η, hK₀, hP, hfam, hab, htrans, hsum, -⟩ := hK
  -- the parametrisations of the pieces of `K`
  have hpar : ∀ f, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u})
      (fun i : Fin 0 => i.elim0) fun j => verticalBand (α f j) (η f j) 1 :=
    fun f => (hfam f).2.2.2.2.2.choose
  have hPeq : ∀ f, P f = StatedTangle.ofParam (hpar f) fun _ _ => 1 :=
    fun f => (hfam f).2.2.2.2.2.choose_spec
  -- they are the pieces of `K₁`
  have hbands : ∀ f₁ : F₁, bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun j => verticalBand (α (φ f₁) j) (η (φ f₁) j) 1) =
        Prod.map (χ₁ f₁) id ⁻¹' K₁.1.1 := by
    intro f₁
    have h1 : (P (φ f₁)).1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
        (fun j => verticalBand (α (φ f₁) j) (η (φ f₁) j) 1) := by
      rw [hPeq]
      rfl
    rw [← h1, hP, hK₀.1 (φ f₁), hB, preimage_prodMap_comp,
      show χ (φ f₁) = J ∘ χ₁ f₁ from funext fun d => (hJ f₁ d).symm]
  obtain ⟨σ, hσ, hσ1⟩ := StatedTangle.exists_labels_isFaceLift (I := 𝓡∂ 2) (χ₁ := χ₁)
    (fun _ _ hd => hχ₁.mem_boundary_of_mem_boundary hd)
    (fun _ _ _ _ hxy => hχ₁.eq_or_mem_boundary hxy) K₁ (fun f₁ => hpar (φ f₁)) hbands (1 : ℤˣ)
  -- the numbers of the ends of the pieces of `K₁` on the sides, with the states `+` and `-`
  set pl : F₁ → Fin 3 → ℕ := fun f₁ i => Nat.card {e : Fin (m (φ f₁)) × Bool //
    σ f₁ e.1 e.2 = 1 ∧ (verticalBand (α (φ f₁) e.1) (η (φ f₁) e.1) 1 (endParam e.2, 0)).1 ∈
      τ.edgeSet i} with hpl
  set mi : F₁ → Fin 3 → ℕ := fun f₁ i => Nat.card {e : Fin (m (φ f₁)) × Bool //
    σ f₁ e.1 e.2 = -1 ∧ (verticalBand (α (φ f₁) e.1) (η (φ f₁) e.1) 1 (endParam e.2, 0)).1 ∈
      τ.edgeSet i} with hmi
  have hsumK : ∀ f₁ i, (StatedTangle.ofParam (hpar (φ f₁)) (σ f₁)).stateSum (τ.edgeSet i) =
      (pl f₁ i : ℤ) - mi f₁ i := fun f₁ i => by
    rw [StatedTangle.stateSum_eq _ (hpar (φ f₁)) (σ := σ f₁) rfl,
      paramStateSum_eq_card_sub_card]
  have hsumP : ∀ f₁ i, (P (φ f₁)).stateSum (τ.edgeSet i) = (pl f₁ i : ℤ) + mi f₁ i :=
    fun f₁ i => by
    rw [hPeq, StatedTangle.stateSum_eq _ (hpar (φ f₁)) (σ := fun _ _ => 1) rfl,
      paramStateSum_one_eq_card_add_card _ (σ f₁)]
  -- a side over an inner edge carries no end with the state `-`
  have hside : ∀ f₁ i (d : ModelTriangle.{u}), d ∈ τ.edgeSet i →
      χ₁ f₁ d ∈ lam₁.edgeSet (lam₁.side f₁ i) := fun f₁ i d hd =>
    hχ₁.image_edgeSet f₁ i ▸ mem_image_of_mem _ hd
  have hmi0 : ∀ f₁ i, ¬ lam₁.IsBoundaryEdge (lam₁.side f₁ i) → mi f₁ i = 0 := by
    intro f₁ i hb
    rw [hmi]
    refine Nat.card_eq_zero.2 (Or.inl ⟨fun e => ?_⟩)
    have hnb : χ₁ f₁ (verticalBand (α (φ f₁) e.1.1) (η (φ f₁) e.1.1) 1
        (endParam e.1.2, 0)).1 ∉ (𝓡∂ 2).boundary S₁ := by
      intro hbd
      obtain ⟨e', he', hs⟩ := IdealTriangulation.mem_boundary_iff.1 hbd
      have : e' = lam₁.side f₁ i := by
        by_contra hne
        exact Set.disjoint_left.1 (lam₁.edgeSet_disjoint hne) hs (hside f₁ i _ e.2.2)
      exact hb (this ▸ he')
    have h1 := hσ1 f₁ e.1.1 e.1.2 hnb
    rw [e.2.1] at h1
    exact absurd h1 (by decide)
  have htot : ∀ f₁ i, pl f₁ i + mi f₁ i =
      (ν (lam.side (φ f₁) i)).1 + (ν (lam.side (φ f₁) i)).2 := fun f₁ i => by
    have h1 := (hsum (φ f₁) i).1
    rw [hsumP] at h1
    exact_mod_cast h1
  -- the type of `K₁`
  choose fe ie hfi using lam₁.side_surjective
  set ν₁ : E₁ → ℕ × ℕ := fun e => (pl (fe e) (ie e), mi (fe e) (ie e)) with hν₁
  have hν₁side : ∀ f₁ i, ν₁ (lam₁.side f₁ i) = (pl f₁ i, mi f₁ i) := by
    intro f₁ i
    set e := lam₁.side f₁ i with he
    by_cases hb : lam₁.IsBoundaryEdge e
    · have h1 : (fe e, ie e) = (f₁, i) := hb.unique (hfi e) rfl
      rw [hν₁]
      simp only
      rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
    · have h1 := htot (fe e) (ie e)
      have h2 := htot f₁ i
      rw [hmi0 _ _ (by rw [hfi e]; exact hb), ← hψ, hfi e] at h1
      rw [hmi0 _ _ hb, ← hψ] at h2
      rw [hν₁]
      simp only
      rw [hmi0 _ _ (by rw [hfi e]; exact hb), hmi0 _ _ hb]
      exact Prod.ext (by simpa using h1.trans h2.symm) rfl
  refine ⟨ν₁, ⟨htr, fun f₁ => StatedTangle.ofParam (hpar (φ f₁)) (σ f₁), fun f₁ => P (φ f₁),
    fun f₁ => m (φ f₁), fun f₁ => α (φ f₁), fun f₁ => η (φ f₁), hσ, fun f₁ => ?_,
    fun f₁ => hfam (φ f₁), fun f₁ j => hab (φ f₁) j, fun f₁ j => htrans (φ f₁) j,
    fun f₁ i => ?_, fun e he => ?_⟩, fun e => ?_, fun e he => ?_⟩
  · change (P (φ f₁)).1.1 = _
    rw [hPeq]
    rfl
  · rw [hν₁side f₁ i]
    exact ⟨hsumP f₁ i, hsumK f₁ i⟩
  · exact hmi0 (fe e) (ie e) (by rw [hfi e]; exact he)
  · have h1 := htot (fe e) (ie e)
    rwa [← hψ, hfi e] at h1
  · -- the state sum of `K₁` on a boundary edge is that of its piece
    rw [← hsumK (fe e) (ie e)]
    symm
    refine StatedTangle.stateSum_eq_of_image_eq _ K₁
      (IdealTriangulation.edgeSet_subset_boundary (IdealTriangulation.isBoundaryEdge_unit τ _))
      (IdealTriangulation.edgeSet_subset_boundary he) (j := χ₁ (fe e)) (j₂ := id)
      (hχ₁.injOn_edgeSet (fe e) (ie e)) (injOn_id _) ?_ ?_
    · ext y
      constructor
      · rintro ⟨p, ⟨hp, hpi⟩, rfl⟩
        have hp' : p ∈ Prod.map (χ₁ (fe e)) id ⁻¹' K₁.1.1 := (hσ.1 (fe e)) ▸ hp
        have hpe := hside (fe e) (ie e) p.1 hpi
        rw [hfi e] at hpe
        exact ⟨_, ⟨hp', hpe⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hqe⟩, rfl⟩
        rw [← hfi e, ← hχ₁.image_edgeSet (fe e) (ie e)] at hqe
        obtain ⟨x, hx, hxq⟩ := hqe
        refine ⟨(x, q.2), ⟨?_, hx⟩, Prod.ext hxq rfl⟩
        rw [hσ.1 (fe e)]
        change (χ₁ (fe e) x, q.2) ∈ K₁.1.1
        rw [hxq]
        exact hq
    · intro l p q _ hqe hpq h2 hp
      have hb : χ₁ (fe e) p.1 ∈ (𝓡∂ 2).boundary S₁ :=
        IdealTriangulation.edgeSet_subset_boundary he (hpq ▸ hqe)
      have := (hσ.2.1 (fe e) l p hb).1 hp
      rwa [show (χ₁ (fe e) p.1, p.2) = q from Prod.ext hpq h2] at this

end Skein
