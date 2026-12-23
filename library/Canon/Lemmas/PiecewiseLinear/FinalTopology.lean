/-
Compact sets of maps in the finest topology for which given families are continuous.
-/
import Canon.Lemmas.PiecewiseLinear.AffinePieces
import Mathlib.Topology.DiscreteSubset

/-!
# Compact sets of piecewise-linear maps

A set `G` of piecewise-linear maps carries the finest topology for which certain piecewise-linear
families are continuous. Then the maps in a compact set have, on a convex part of their domain,
finitely many linear parts and boundedly many affine pieces *together*.

For what takes finitely many values on each family takes finitely many values on a compact set:
otherwise the set would have an infinite closed discrete subset.

* `PiecewiseLinear.finite_image_of_isCompact`: the argument.
* `PiecewiseLinear.exists_linearParts_of_isCompact`: **the linear parts on a compact set of maps.**
-/

open Function Set

namespace PiecewiseLinear

variable {G ι : Type*} [TopologicalSpace G] {P : ι → Type*} [∀ i, TopologicalSpace (P i)]
  {f : ∀ i, P i → G} {K : Set G}

/-- In the finest topology for which the families `f i` are continuous, a function that takes
finitely many values on each family takes finitely many values on each compact set. -/
theorem finite_image_of_isCompact {Z : Type*} (hG : ∀ s : Set G, (∀ i, IsClosed (f i ⁻¹' s)) →
    IsClosed s) (hf : ∀ i g, IsClosed (f i ⁻¹' {g})) {φ : G → Z}
    (hφ : ∀ i, (range (φ ∘ f i)).Finite) (hK : IsCompact K) : (φ '' K).Finite := by
  obtain ⟨s, hs, hbij⟩ := (surjOn_image φ K).exists_bijOn_subset
  have hc (u : Set G) (hu : u ⊆ s) : IsClosed u := hG u fun i => by
    have : f i ⁻¹' u = ⋃ g ∈ u ∩ range (f i), f i ⁻¹' {g} := by
      ext p
      simp
    rw [this]
    refine Set.Finite.isClosed_biUnion (Set.Finite.of_finite_image ((hφ i).subset ?_)
      (hbij.injOn.mono (inter_subset_left.trans hu))) fun g _ => hf i g
    rintro _ ⟨g, ⟨-, p, rfl⟩, rfl⟩
    exact ⟨p, rfl⟩
  have : s.Finite := (hK.of_isClosed_subset (hc s subset_rfl) hs).finite
    ⟨discreteTopology_iff_forall_isClosed.2 fun u => preimage_image_eq u Subtype.val_injective ▸
      (hc _ (Subtype.coe_image_subset s u)).preimage continuous_subtype_val⟩
  exact hbij.image_eq ▸ this.image φ

variable {U : ι → Type*} [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)]
  {T : ∀ i, Set (U i)} {f : ∀ i, T i → G} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {C : Set V} {e : G → C → W}

/-- **The linear parts on a compact set of maps.** The topology of `G` is the finest one for which
the families `f i` are continuous, and on the compact convex set `C` the members `g` of `G` give
continuous maps `e g`. On each family these are a selection among finitely many affine maps in
parameter and point together. Then on a compact set all `e g` are selections among affine maps with
the same finitely many linear parts, at most `N` with each of them. -/
theorem exists_linearParts_of_isCompact [CompactSpace C] (hC : Convex ℝ C)
    (hG : ∀ s : Set G, (∀ i, IsClosed (f i ⁻¹' s)) → IsClosed s)
    (hf : ∀ i g, IsClosed (f i ⁻¹' {g})) (he : ∀ g, Continuous (e g))
    (hB : ∀ i, ∃ B : Finset (U i × V →ᵃ[ℝ] W), ∀ t x, ∃ b ∈ B, e (f i t) x = b (t, x))
    (hs : ∀ g, ∃ i t, f i t = g) (hK : IsCompact K) :
    ∃ (A : Finset (V →ₗ[ℝ] W)) (N : ℕ), ∀ g ∈ K, ∃ c : A × Fin N → W, ∀ x : C, ∃ i,
      e g x = i.1.1 x + c i := by
  classical
  choose B hB using hB
  -- the affine maps of a member
  let b' (i : ι) (t : T i) (b : U i × V →ᵃ[ℝ] W) : V →ᵃ[ℝ] W :=
    b.comp ((AffineMap.const ℝ V (t : U i)).prod (AffineMap.id ℝ V))
  have hsel (i t) (x : C) : ∃ b ∈ b' i t '' (B i : Set _), e (f i t) x = b x := by
    obtain ⟨b, hb, h⟩ := hB i t x
    exact ⟨_, ⟨b, hb, rfl⟩, h⟩
  have hp (i t) : pieces (e (f i t)) ⊆
      (fun (b : U i × V →ᵃ[ℝ] W) (x : C) => b (t.1, x.1)) '' (B i : Set _) := fun a ha => by
    obtain ⟨_, ⟨b, hb, rfl⟩, h⟩ := exists_of_mem_pieces hC (he _)
      ((B i).finite_toSet.image (b' i t)) (hsel i t) ha
    exact ⟨b, hb, funext fun x => (h x).symm⟩
  -- the linear parts and the number of the pieces take finitely many values on each family
  let δ (a : C → W) (x y : C) : W := a x - a y
  let φ (g : G) : Set (C → C → W) × ℕ := (δ '' pieces (e g), (pieces (e g)).ncard)
  have hφ (i) : (range (φ ∘ f i)).Finite := by
    let D (b : U i × V →ᵃ[ℝ] W) (x y : C) : W := b.linear (0, x.1 - y.1)
    refine ((((B i).finite_toSet.image D).finite_subsets).prod (finite_Iic (B i).card)).subset ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, rfl⟩ := hp i t ha
      refine ⟨b, hb, funext fun x => funext fun y => ?_⟩
      simp only [D, δ]
      rw [← vsub_eq_sub (b _), ← AffineMap.linearMap_vsub]
      simp
    · exact (ncard_le_ncard (hp i t) ((B i).finite_toSet.image _)).trans
        ((ncard_image_le (B i).finite_toSet).trans_eq (ncard_coe_finset _))
  have hfinK := finite_image_of_isCompact hG hf hφ hK
  have hpf (g) : (pieces (e g)).Finite := by
    obtain ⟨i, t, rfl⟩ := hs g
    exact ((B i).finite_toSet.image _).subset (hp i t)
  obtain ⟨N, hN⟩ := (hfinK.image Prod.snd).bddAbove
  have hD : (⋃ z ∈ φ '' K, z.1).Finite := hfinK.biUnion fun z hz => by
    obtain ⟨g, -, rfl⟩ := hz
    exact (hpf g).image δ
  let lin (d : C → C → W) : V →ₗ[ℝ] W :=
    if h : ∃ l : V →ₗ[ℝ] W, ∀ x y, d x y = l (x - y) then h.choose else 0
  refine ⟨hD.toFinset.image lin, N, fun g hg => ?_⟩
  have hl {a} (ha : a ∈ pieces (e g)) (x y : C) : a x - a y = lin (δ a) (x - y) := by
    have h : ∃ l : V →ₗ[ℝ] W, ∀ x y, δ a x y = l (x - y) := by
      obtain ⟨⟨α, hα⟩, -⟩ := ha
      exact ⟨α.linear, fun x y => by simp only [δ, hα]; exact (α.linearMap_vsub _ _).symm⟩
    exact (h.choose_spec x y).trans (by rw [show lin (δ a) = h.choose from dif_pos h])
  rcases isEmpty_or_nonempty C with _ | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => isEmptyElim x⟩
  have := (hpf g).fintype
  obtain ⟨num⟩ : Nonempty (pieces (e g) ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact hN ⟨_, ⟨g, hg, rfl⟩, rfl⟩)
  refine ⟨fun i => if h : ∃ a : pieces (e g), lin (δ a) = i.1 ∧ num a = i.2 then
    h.choose.1 x₀ - i.1.1 x₀ else 0, fun x => ?_⟩
  obtain ⟨a, ha, hx⟩ : ∃ a ∈ pieces (e g), e g x = a x := by
    obtain ⟨i, t, rfl⟩ := hs g
    exact exists_mem_pieces (he _) ((B i).finite_toSet.image (b' i t)) (hsel i t) x
  have hm : lin (δ a) ∈ hD.toFinset.image lin := Finset.mem_image_of_mem _ <|
    hD.mem_toFinset.2 <| mem_biUnion ⟨g, hg, rfl⟩ ⟨a, ha, rfl⟩
  have h : ∃ a' : pieces (e g), lin (δ a') = lin (δ a) ∧ num a' = num ⟨a, ha⟩ :=
    ⟨⟨a, ha⟩, rfl, rfl⟩
  refine ⟨(⟨_, hm⟩, num ⟨a, ha⟩), hx.trans
    (.trans ?_ (congrArg (lin (δ a) x + ·) (dif_pos h)).symm)⟩
  have := hl ha x x₀
  rw [map_sub] at this
  rw [num.injective h.choose_spec.2, add_sub_left_comm, ← this, add_sub_cancel]

end PiecewiseLinear
