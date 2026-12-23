import Canon.Lemmas.Links3.Proofs.ThreeDIndex.FiniteFlips
import Canon.Lemmas.SpineCalculus.Filling.FlipStep
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Steps

/-!
# Flips of triangulated cones

The proofs on the 3D index describe a triangulated polyhedron by the cone over it, and write out the
vectors of the simplices that a flip exchanges.  The official flips are those on a circuit of a
configuration of points.  The points of the vectors are those where their rays meet a hyperplane
off the origin, on which a linear form `h` is one.

## Main results

* `Published3.Links.ConeFlip.isCircuit_iff`: circuits in terms of the vectors.
* `Published3.Links.ConeFlip.isTwoThree_iff`: the 2–3 flip.
* `Published3.Links.ConeFlip.exists_isTwoTwo_iff`: the 2–2 flip.
-/

open Finset SpineCalculus.Filling SpineCalculus.CellFlips

namespace Published3.Links.ConeFlip

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {w : ι → V} {h : V →ₗ[ℝ] ℝ}

/-- Points on the rays of vectors, in a hyperplane off the origin, are affinely independent exactly
when the vectors are linearly independent. -/
theorem affineIndependent_iff {v : ι → V} (hv : ∀ i, 0 < h (v i)) :
    AffineIndependent ℝ (fun i => (h (v i))⁻¹ • v i) ↔ LinearIndependent ℝ v := by
  constructor
  · refine fun H => linearIndependent_iff'.2 fun s g hg i hi => ?_
    have h₁ : ∑ i ∈ s, g i * h (v i) = 0 := by simpa using congrArg h hg
    have h₂ : ∑ i ∈ s, (g i * h (v i)) • (h (v i))⁻¹ • v i = 0 := by
      rw [← hg]
      exact sum_congr rfl fun i _ => by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hv i).ne', mul_one]
    exact (mul_eq_zero.1 (H.eq_zero_of_sum_eq_zero h₁ h₂ i hi)).resolve_right (hv i).ne'
  · exact fun H => (H.units_smul fun i => Units.mk0 _ (inv_ne_zero (hv i).ne')).affineIndependent

variable [DecidableEq ι] {A P N : Finset ι} {T T' : Finset (Finset ι)}

/-- **Circuits** of the points of vectors in a hyperplane: there is a linear relation with positive
coefficients between the vectors of the two parts, and it is the only one. -/
theorem isCircuit_iff (hpos : ∀ i ∈ P ∪ N, 0 < h (w i)) :
    PointConfiguration.IsCircuit (fun i => (h (w i))⁻¹ • w i) (P : Set ι) N ↔
      Disjoint P N ∧ (∃ c : ι → ℝ, (∀ i ∈ P ∪ N, 0 < c i) ∧
        ∑ i ∈ P, c i • w i = ∑ i ∈ N, c i • w i) ∧
      ∃ x ∈ P ∪ N, LinearIndepOn ℝ w ((P ∪ N).erase x : Finset ι) := by
  have hind (x : ι) : (AffineIndependent ℝ fun y : ↥(((P : Set ι) ∪ N) \ {x}) =>
      (h (w y))⁻¹ • w y) ↔ LinearIndepOn ℝ w ((P ∪ N).erase x : Finset ι) := by
    rw [affineIndependent_iff (v := fun y : ↥(((P : Set ι) ∪ N) \ {x}) => w y)
      fun y => hpos y (by simpa using y.2.1), coe_erase, coe_union, LinearIndepOn]
  constructor
  · intro H
    have hd := disjoint_coe.1 H.disjoint
    have hcone {Q : Finset ι} (hQ : Q ⊆ P ∪ N) :
        convexHull ℝ ((fun i => (h (w i))⁻¹ • w i) '' (Q : Set ι)) ⊆
          {z | InCone w Q z ∧ h z = 1} := by
      refine convexHull_min ?_ fun x hx y hy a b ha hb hab =>
        ⟨(hx.1.smul ha).add (hy.1.smul hb), by simp [hx.2, hy.2, hab]⟩
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨(InCone.vertex hi).smul (inv_nonneg.2 (hpos i (hQ hi)).le), by
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hpos i (hQ hi)).ne']⟩
    obtain ⟨z, hzP, hzN⟩ := H.nonempty_inter
    obtain ⟨⟨c, hc, rfl⟩, hz⟩ := hcone subset_union_left hzP
    obtain ⟨⟨c', hc', e⟩, -⟩ := hcone subset_union_right hzN
    have hne (i : ι) (hi : i ∈ P ∪ N) : c i - c' i ≠ 0 := by
      intro h0
      have h₁ := linearIndepOn_iff.1 ((hind i).1 (H.affineIndependent i (by simpa using hi)))
        (c - c') (fun j hj => mem_coe.2 (mem_erase.2 ⟨?_, ?_⟩)) (by rw [map_sub, e, sub_self])
      · have h₂ : c = 0 := by
          ext j
          by_cases hj : j ∈ P
          · rw [sub_eq_zero.1 h₁]
            exact hc'.eq_zero (disjoint_left.1 hd hj)
          · exact hc.eq_zero hj
        simp [h₂] at hz
      · rintro rfl
        exact Finsupp.mem_support_iff.1 (mem_coe.1 hj) h0
      · exact (union_subset_union hc.support_subset hc'.support_subset)
          (Finsupp.support_sub (mem_coe.1 hj))
    refine ⟨hd, ⟨fun i => c i + c' i, fun i hi => ?_, ?_⟩, ?_⟩
    · have h₁ := hc.nonneg i
      have h₂ := hc'.nonneg i
      refine (add_nonneg h₁ h₂).lt_of_ne' fun h0 => hne i hi ?_
      linarith
    · have hlc {Q : Finset ι} {d : ι →₀ ℝ} (hQ : IsWeights Q d) :
          ∑ i ∈ Q, d i • w i = Finsupp.linearCombination ℝ w d :=
        (Finsupp.sum_of_support_subset d hQ.support_subset (fun i r => r • w i)
          fun i _ => zero_smul ℝ (w i)).symm
      calc ∑ i ∈ P, (c i + c' i) • w i = ∑ i ∈ P, c i • w i :=
            sum_congr rfl fun i hi => by rw [hc'.eq_zero (disjoint_left.1 hd hi), add_zero]
        _ = ∑ i ∈ N, c' i • w i := by rw [hlc hc, ← e, hlc hc']
        _ = ∑ i ∈ N, (c i + c' i) • w i :=
            sum_congr rfl fun i hi => by rw [hc.eq_zero (disjoint_right.1 hd hi), zero_add]
    · have h₁ := H.nonempty_inter.mono Set.inter_subset_left
      rw [convexHull_nonempty_iff, Set.image_nonempty, coe_nonempty] at h₁
      obtain ⟨x, hx⟩ := h₁
      exact ⟨x, mem_union_left _ hx, (hind x).1 (H.affineIndependent x (Or.inl hx))⟩
  · rintro ⟨hd, ⟨c, hc, e⟩, x, hx, hli⟩
    have e' : ∑ i ∈ P, c i * h (w i) = ∑ i ∈ N, c i * h (w i) := by simpa using congrArg h e
    refine ⟨disjoint_coe.2 hd, ?_, fun y hy => (hind y).2 (linearIndepOn_finset_iff.2 ?_)⟩
    · set s := ∑ i ∈ P, c i * h (w i) with hs
      have hterm (i : ι) (hi : i ∈ P ∪ N) : 0 < c i * h (w i) := mul_pos (hc i hi) (hpos i hi)
      have hs0 : 0 < s := by
        rcases mem_union.1 hx with hx | hx
        · exact sum_pos (fun i hi => hterm i (mem_union_left _ hi)) ⟨x, hx⟩
        · exact e' ▸ sum_pos (fun i hi => hterm i (mem_union_right _ hi)) ⟨x, hx⟩
      have hmem {Q : Finset ι} (hQ : Q ⊆ P ∪ N) (hQs : ∑ i ∈ Q, c i * h (w i) = s) :
          s⁻¹ • ∑ i ∈ Q, c i • w i ∈
            convexHull ℝ ((fun i => (h (w i))⁻¹ • w i) '' (Q : Set ι)) := by
        have h₁ : s⁻¹ • ∑ i ∈ Q, c i • w i =
            ∑ i ∈ Q, (s⁻¹ * (c i * h (w i))) • (h (w i))⁻¹ • w i := by
          rw [smul_sum]
          refine sum_congr rfl fun i hi => ?_
          rw [smul_smul, smul_smul, mul_assoc s⁻¹, mul_assoc (c i),
            mul_inv_cancel₀ (hpos i (hQ hi)).ne', mul_one]
        rw [h₁]
        refine (convex_convexHull ℝ _).sum_mem (fun i hi => ?_) ?_ fun i hi =>
          subset_convexHull ℝ _ ⟨i, hi, rfl⟩
        · exact (mul_pos (inv_pos.2 hs0) (hterm i (hQ hi))).le
        · rw [← mul_sum, hQs, inv_mul_cancel₀ hs0.ne']
      exact ⟨_, hmem subset_union_left rfl, e ▸ hmem subset_union_right e'.symm⟩
    · intro f hf i hi
      replace hy : y ∈ P ∪ N := by simpa using hy
      -- the relation is the only one
      let g : ι → ℝ := fun i => if i ∈ P then c i else -c i
      have hg : ∑ i ∈ P ∪ N, g i • w i = 0 := by
        rw [sum_union hd, sum_congr rfl fun i hi => by rw [show g i = c i from if_pos hi], e,
          ← sum_add_distrib]
        exact sum_eq_zero fun i hi => by
          rw [show g i = -c i from if_neg (disjoint_right.1 hd hi), neg_smul, add_neg_cancel]
      have hg0 (i : ι) (hi : i ∈ P ∪ N) : g i ≠ 0 := by
        have := (hc i hi).ne'
        simp only [g]
        split_ifs <;> simpa
      let f' : ι → ℝ := fun i => if i = y then 0 else f i
      have hf' : ∑ i ∈ P ∪ N, f' i • w i = 0 := by
        rw [← add_sum_erase _ _ hy, show f' y = 0 from if_pos rfl, zero_smul, zero_add, ← hf]
        exact sum_congr rfl fun i hi => by rw [show f' i = f i from if_neg (ne_of_mem_erase hi)]
      have h₁ := linearIndepOn_finset_iff.1 hli (fun i => g x * f' i - f' x * g i) (by
        have : ∑ i ∈ P ∪ N, (g x * f' i - f' x * g i) • w i = 0 := by
          simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hf', hg, smul_zero, sub_zero]
        rwa [← add_sum_erase _ _ hx, mul_comm, sub_self, zero_smul, zero_add] at this)
      have hfx : f' x = 0 := by
        by_cases hxy : x = y
        · exact if_pos hxy
        · have := h₁ y (mem_erase.2 ⟨Ne.symm hxy, hy⟩)
          simpa [show f' y = 0 from if_pos rfl, hg0 y hy] using this
      have hfi : f' i = 0 := by
        by_cases hix : i = x
        · exact hix ▸ hfx
        · have := h₁ i (mem_erase.2 ⟨hix, mem_of_mem_erase hi⟩)
          simpa [hfx, hg0 x hx] using this
      rwa [show f' i = f i from if_neg (ne_of_mem_erase hi)] at hfi

/-- The two parts of a circuit do not both belong to simplices of a triangulated cone. -/
theorem not_subset (hT : IsConeTriangulation w A T) (hd : Disjoint P N) {c : ι → ℝ}
    (hc : ∀ i ∈ P ∪ N, 0 < c i) (e : ∑ i ∈ P, c i • w i = ∑ i ∈ N, c i • w i) (hP : P.Nonempty)
    {s s' : Finset ι} (hs : s ∈ T) (hs' : s' ∈ T) (hPs : P ⊆ s) : ¬N ⊆ s' := by
  intro hNs
  have hw {Q s : Finset ι} (hQ : Q ⊆ P ∪ N) (hQs : Q ⊆ s) :
      IsWeights s (∑ i ∈ Q, Finsupp.single i (c i)) :=
    sum_induction _ (IsWeights s) (fun _ _ => IsWeights.add) ⟨fun _ => le_rfl, by simp⟩
      fun i hi => isWeights_single (hQs hi) (hc i (hQ hi)).le
  have h₁ := hT.unique s hs s' hs' _ _ (hw subset_union_left hPs) (hw subset_union_right hNs)
    (by simpa using e)
  obtain ⟨x, hx⟩ := hP
  have h₂ := congrArg (fun f : ι →₀ ℝ => f x) h₁
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq', hx, if_true,
    disjoint_left.1 hd hx, if_false] at h₂
  exact (hc x (mem_union_left _ hx)).ne' h₂

/-- **Flips of a triangulated cone** on a circuit in which the part `P` has at least two members. -/
theorem isFlip_iff (hT : IsConeTriangulation w A T) (hpos : ∀ i ∈ A, 0 < h (w i))
    (hP : 1 < P.card) :
    PointConfiguration.IsFlip (fun i => (h (w i))⁻¹ • w i) (P : Set ι) N
        ((↑) '' (T : Set (Finset ι))) ((↑) '' (T' : Set (Finset ι))) ↔
      Disjoint P N ∧ ∃ (c : ι → ℝ) (L S : Finset (Finset ι)), (∀ i ∈ P ∪ N, 0 < c i) ∧
        ∑ i ∈ P, c i • w i = ∑ i ∈ N, c i • w i ∧ L.Nonempty ∧ (∀ τ ∈ L, Disjoint τ (P ∪ N)) ∧
        (∀ σ ∈ S, ∀ x ∈ P, ¬(P ∪ N).erase x ⊆ σ) ∧
        T = S ∪ P.biUnion (fun x => L.image ((P ∪ N).erase x ∪ ·)) ∧
        T' = S ∪ N.biUnion (fun x => L.image ((P ∪ N).erase x ∪ ·)) ∧
        Disjoint S (N.biUnion fun x => L.image ((P ∪ N).erase x ∪ ·)) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hP
  have hmem {L S : Finset (Finset ι)}
      (e : T = S ∪ P.biUnion (fun x => L.image ((P ∪ N).erase x ∪ ·))) {x : ι} (hx : x ∈ P)
      {τ : Finset ι} (hτ : τ ∈ L) : (P ∪ N).erase x ∪ τ ∈ T :=
    e ▸ mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ hτ⟩)
  have hsub {L S : Finset (Finset ι)} (hL : L.Nonempty)
      (e : T = S ∪ P.biUnion (fun x => L.image ((P ∪ N).erase x ∪ ·))) : P ∪ N ⊆ A := by
    obtain ⟨τ, hτ⟩ := hL
    intro i hi
    by_cases hix : i = x
    · exact hT.subset _ (hmem e hy hτ) (mem_union_left _ (mem_erase.2 ⟨hix ▸ hxy, hi⟩))
    · exact hT.subset _ (hmem e hx hτ) (mem_union_left _ (mem_erase.2 ⟨hix, hi⟩))
  rw [FiniteFlip.isFlip_iff]
  constructor
  · rintro ⟨hc, L, S, hL, hd, hS, e, e'⟩
    obtain ⟨hPN, ⟨c, hc, hrel⟩, -⟩ := (isCircuit_iff fun i hi => hpos i (hsub hL e hi)).1 hc
    refine ⟨hPN, c, L, S, hc, hrel, hL, hd, hS, e, e', disjoint_left.2 fun σ hσ hσ' => ?_⟩
    simp only [mem_biUnion, mem_image] at hσ'
    obtain ⟨z, hz, τ, hτ, rfl⟩ := hσ'
    refine not_subset hT hPN hc hrel ⟨x, hx⟩ (e ▸ mem_union_left _ hσ) (hmem e hx hτ)
      (fun p hp => mem_union_left _ (mem_erase.2 ⟨?_, mem_union_left _ hp⟩))
      fun p hp => mem_union_left _ (mem_erase.2 ⟨?_, mem_union_right _ hp⟩)
    · rintro rfl
      exact disjoint_left.1 hPN hp hz
    · rintro rfl
      exact disjoint_left.1 hPN hx hp
  · rintro ⟨hPN, c, L, S, hc, hrel, hL, hd, hS, e, e', -⟩
    refine ⟨(isCircuit_iff fun i hi => hpos i (hsub hL e hi)).2
      ⟨hPN, ⟨c, hc, hrel⟩, x, mem_union_left _ hx, ?_⟩, L, S, hL, hd, hS, e, e'⟩
    obtain ⟨τ, hτ⟩ := hL
    exact (hT.indep _ (hmem e hx hτ)).mono (coe_subset.2 subset_union_left)

/-- **The 2–3 flip** of a triangulated cone of dimension four is the official one, on the section of
the cone by a hyperplane. -/
theorem isTwoThree_iff (hT : IsConeTriangulation w A T)
    (h4 : Module.finrank ℝ (Submodule.span ℝ (w '' (A : Set ι))) = 4)
    (hpos : ∀ i ∈ A, 0 < h (w i)) :
    IsTwoThree w T T' ↔ PointConfiguration.IsTwoThreeFlip (fun i => (h (w i))⁻¹ • w i)
      ((↑) '' (T : Set (Finset ι))) ((↑) '' (T' : Set (Finset ι))) := by
  have hcard {σ : Finset ι} (hσ : σ ∈ T) : σ.card = 4 := (hT.card_eq hσ).trans h4
  have key {a b c₀ c₁ c₂ : ι} (hnd : [a, b, c₀, c₁, c₂].Nodup) :
      ({a, b} : Finset ι).biUnion (fun x => ({∅} : Finset (Finset ι)).image
        (({a, b} ∪ {c₀, c₁, c₂} : Finset ι).erase x ∪ ·)) =
          {{a, c₀, c₁, c₂}, {b, c₀, c₁, c₂}} ∧
      ({c₀, c₁, c₂} : Finset ι).biUnion (fun x => ({∅} : Finset (Finset ι)).image
        (({a, b} ∪ {c₀, c₁, c₂} : Finset ι).erase x ∪ ·)) =
          {{a, b, c₁, c₂}, {a, b, c₀, c₂}, {a, b, c₀, c₁}} := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h₁ (x : ι) (s : Finset ι) : ({∅} : Finset (Finset ι)).image (s.erase x ∪ ·) =
      {s.erase x} := by simp
    have ea : ({a, b} ∪ {c₀, c₁, c₂} : Finset ι).erase a = {b, c₀, c₁, c₂} := by
      ext; simp; grind
    have eb : ({a, b} ∪ {c₀, c₁, c₂} : Finset ι).erase b = {a, c₀, c₁, c₂} := by
      ext; simp; grind
    have e0 : ({a, b} ∪ {c₀, c₁, c₂} : Finset ι).erase c₀ = {a, b, c₁, c₂} := by
      ext; simp; grind
    have e1 : ({a, b} ∪ {c₀, c₁, c₂} : Finset ι).erase c₁ = {a, b, c₀, c₂} := by
      ext; simp; grind
    have e2 : ({a, b} ∪ {c₀, c₁, c₂} : Finset ι).erase c₂ = {a, b, c₀, c₁} := by
      ext; simp; grind
    simp only [h₁, biUnion_insert, singleton_biUnion, ea, eb, e0, e1, e2]
    exact ⟨union_comm _ _, rfl⟩
  constructor
  · rintro ⟨a, b, c₀, c₁, c₂, α, β, γ₀, γ₁, γ₂, S, hnd, hα, hβ, h0, h1, h2, hrel, e, e', h₁, h₂⟩
    obtain ⟨k₁, k₂⟩ := key hnd
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
    have hP : ({a, b} : Finset ι).card = 2 := card_pair hnd'.1.1
    have hN : ({c₀, c₁, c₂} : Finset ι).card = 3 :=
      card_eq_three.2 ⟨c₀, c₁, c₂, hnd'.2.2.1.1, hnd'.2.2.1.2, hnd'.2.2.2.1, rfl⟩
    refine ⟨({a, b} : Finset ι), ({c₀, c₁, c₂} : Finset ι), by rw [Set.ncard_coe_finset, hP],
      by rw [Set.ncard_coe_finset, hN], (isFlip_iff hT hpos (by omega)).2 ⟨?_,
        fun i => if i = a then α else if i = b then β else if i = c₀ then γ₀ else
          if i = c₁ then γ₁ else γ₂, {∅}, S, ?_, ?_, singleton_nonempty _, by simp, ?_,
          by rw [k₁, e], by rw [k₂, e'], by rwa [k₂]⟩⟩
    · simp
      grind
    · intro i _
      dsimp only
      split_ifs <;> assumption
    · rw [sum_pair hnd'.1.1, sum_insert (by simp [hnd'.2.2.1]), sum_pair hnd'.2.2.2.1]
      simpa [hnd', Ne.symm hnd'.1.1, Ne.symm hnd'.1.2.1, Ne.symm hnd'.1.2.2.1, Ne.symm hnd'.1.2.2.2,
        Ne.symm hnd'.2.1.1, Ne.symm hnd'.2.1.2.1, Ne.symm hnd'.2.1.2.2, Ne.symm hnd'.2.2.1.1,
        Ne.symm hnd'.2.2.1.2, Ne.symm hnd'.2.2.2.1, add_assoc] using hrel
    · intro σ hσ x hx hs
      have hx' : ({a, b} ∪ {c₀, c₁, c₂} : Finset ι).erase x ∈
          ({{a, c₀, c₁, c₂}, {b, c₀, c₁, c₂}} : Finset (Finset ι)) :=
        k₁ ▸ mem_biUnion.2 ⟨x, hx, by simp⟩
      exact disjoint_left.1 h₁ hσ
        (hT.eq_of_subset (e ▸ mem_union_right _ hx') (e ▸ mem_union_left _ hσ) hs ▸ hx')
  · rintro ⟨P, N, hP, hN, hflip⟩
    obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 hP
    obtain ⟨c₀, c₁, c₂, h01, h02, h12, rfl⟩ := Set.ncard_eq_three.1 hN
    rw [← coe_pair, show ({c₀, c₁, c₂} : Set ι) = ({c₀, c₁, c₂} : Finset ι) by simp,
      isFlip_iff hT hpos (by rw [card_pair hab]; omega)] at hflip
    obtain ⟨hd, c, L, S, hc, hrel, hL, hLd, hS, e, e', h₂⟩ := hflip
    have hnd : [a, b, c₀, c₁, c₂].Nodup := by
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
        not_or] at hd
      simp [hab, h01, h02, h12, hd]
    obtain ⟨k₁, k₂⟩ := key hnd
    obtain rfl : L = {∅} := by
      refine eq_singleton_iff_nonempty_unique_mem.2 ⟨hL, fun τ hτ => card_eq_zero.1 ?_⟩
      have h₁ := hcard (e ▸ mem_union_right _ (mem_biUnion.2
        ⟨a, mem_insert_self a _, mem_image_of_mem _ hτ⟩))
      rw [card_union_of_disjoint ((hLd τ hτ).symm.mono_left (erase_subset _ _)),
        card_erase_of_mem (by simp), card_union_of_disjoint hd, card_pair hab,
        card_eq_three.2 ⟨c₀, c₁, c₂, h01, h02, h12, rfl⟩] at h₁
      omega
    rw [k₁] at e
    rw [k₂] at e' h₂
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
    rw [sum_pair hab, sum_insert (by simp [hnd'.2.2.1]), sum_pair h12, ← add_assoc] at hrel
    refine ⟨a, b, c₀, c₁, c₂, c a, c b, c c₀, c c₁, c c₂, S, hnd, hc a (by simp), hc b (by simp),
      hc c₀ (by simp), hc c₁ (by simp), hc c₂ (by simp), hrel, e, e',
      k₁ ▸ disjoint_left.2 fun σ hσ hσ' => ?_, h₂⟩
    simp only [mem_biUnion, mem_image] at hσ'
    obtain ⟨x, hx, τ, -, rfl⟩ := hσ'
    exact hS _ hσ x hx subset_union_left

omit [DecidableEq ι] in
/-- A form that vanishes on a simplex vanishes on all the vectors. -/
theorem apply_eq_zero (hT : IsConeTriangulation w A T) {s : Finset ι} (hs : s ∈ T) {φ : V →ₗ[ℝ] ℝ}
    (hφ : ∀ i ∈ s, φ (w i) = 0) {i : ι} (hi : i ∈ A) : φ (w i) = 0 := by
  have h₁ : Submodule.span ℝ (w '' (A : Set ι)) ≤ LinearMap.ker φ := by
    rw [← hT.span_eq s hs, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hφ i hi
  exact h₁ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- Two simplices with a common facet and apexes on the same side of it are equal. -/
theorem eq_of_mul_pos (hT : IsConeTriangulation w A T) {t : Finset ι} {a b : ι} (hat : a ∉ t)
    (hbt : b ∉ t) (ha : insert a t ∈ T) (hb : insert b t ∈ T) {φ : V →ₗ[ℝ] ℝ}
    (hφ : ∀ i ∈ t, φ (w i) = 0) (hab : 0 < φ (w a) * φ (w b)) : a = b := by
  rcases mul_pos_iff.1 hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hT.eq_of_same_side hat hbt ha hb hφ h₁ h₂
  · exact hT.eq_of_same_side hat hbt ha hb (φ := -φ) (fun i hi => by simp [hφ i hi]) (by simpa)
      (by simpa)

/-- **The 2–2 flip** of a triangulated cone of dimension four is the official one, on the section of
the cone by a hyperplane. -/
theorem exists_isTwoTwo_iff (hT : IsConeTriangulation w A T)
    (h4 : Module.finrank ℝ (Submodule.span ℝ (w '' (A : Set ι))) = 4)
    (hpos : ∀ i ∈ A, 0 < h (w i)) :
    (∃ q Q, IsTwoTwo w A q Q T T') ↔
      PointConfiguration.IsTwoTwoFlip (fun i => (h (w i))⁻¹ • w i)
        ((↑) '' (T : Set (Finset ι))) ((↑) '' (T' : Set (Finset ι))) := by
  have hcard {σ : Finset ι} (hσ : σ ∈ T) : σ.card = 4 := (hT.card_eq hσ).trans h4
  have hun (s : Finset ι) (r : ι) : s ∪ {r} = insert r s := by rw [insert_eq, union_comm]
  have key {q : Fin 4 → ι} (hq : Function.Injective q) (Q : Finset ι) :
      ({q 1, q 3} : Finset ι).biUnion (fun x => (Q.image singleton).image
        (({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase x ∪ ·)) = coneOn Q (oldPair q) ∧
      ({q 0, q 2} : Finset ι).biUnion (fun x => (Q.image singleton).image
        (({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase x ∪ ·)) = coneOn Q (newPair q) := by
    have hq' (i j : Fin 4) (hij : i ≠ j) : q i ≠ q j := hq.ne hij
    have e0 : ({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase (q 0) = {q 1, q 2, q 3} := by
      ext; simp; grind
    have e1 : ({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase (q 1) = {q 0, q 2, q 3} := by
      ext; simp; grind
    have e2 : ({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase (q 2) = {q 0, q 1, q 3} := by
      ext; simp; grind
    have e3 : ({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase (q 3) = {q 0, q 1, q 2} := by
      ext; simp; grind
    constructor <;> ext σ <;>
      simp only [coneOn, oldPair, newPair, biUnion_insert, singleton_biUnion, mem_union,
        mem_biUnion, mem_image, mem_insert, mem_singleton, exists_exists_and_eq_and,
        exists_eq_or_imp, exists_eq_left, e0, e1, e2, e3, hun, ← exists_or, ← and_or_left]
    · exact exists_congr fun r => and_congr_right fun _ => or_comm
    · exact exists_congr fun r => and_congr_right fun _ => or_comm
  constructor
  · rintro ⟨q, Q, hf⟩
    obtain ⟨α, β, γ, hα, hβ, hγ, hrel⟩ := hf.ratio
    obtain ⟨φ, hφ, hQ⟩ := hf.apexes
    obtain ⟨S, h₁, h₂, e, e'⟩ := hf.rest
    obtain ⟨k₁, k₂⟩ := key hf.injective Q
    have hne (i j : Fin 4) (hij : i ≠ j) : q i ≠ q j := hf.injective.ne hij
    have hφZ (i : ι) (hi : i ∈ ({q 1, q 3} ∪ {q 0, q 2} : Finset ι)) : φ (w i) = 0 := by
      simp only [mem_union, mem_insert, mem_singleton] at hi
      rcases hi with (rfl | rfl) | rfl | rfl <;> exact hφ _
    have hφQ (r : ι) (hr : r ∈ Q) : φ (w r) ≠ 0 := by
      rcases hQ with ⟨r, rfl, h₁, -⟩ | ⟨r, r', rfl, h₁, h₂⟩
      · simpa [mem_singleton.1 hr] using h₁.ne'
      · rcases mem_insert.1 hr with rfl | hr
        · exact h₁.ne'
        · exact mem_singleton.1 hr ▸ h₂.ne
    have hQne : Q.Nonempty := by
      rcases hQ with ⟨r, rfl, -⟩ | ⟨r, r', rfl, -⟩ <;> simp
    have hP : ({q 1, q 3} : Finset ι).card = 2 := card_pair (hne 1 3 (by decide))
    have hN : ({q 0, q 2} : Finset ι).card = 2 := card_pair (hne 0 2 (by decide))
    refine ⟨({q 1, q 3} : Finset ι), ({q 0, q 2} : Finset ι), by rw [Set.ncard_coe_finset, hP],
      by rw [Set.ncard_coe_finset, hN], (isFlip_iff hT hpos (by omega)).2 ⟨?_,
        fun i => if i = q 0 then α else if i = q 1 then β else if i = q 2 then γ else 1,
        Q.image singleton, S, ?_, ?_, ?_, ?_, ?_, by rw [k₁, e], by rw [k₂, e'], by rwa [k₂]⟩⟩
    · simp [hf.injective.eq_iff]
    · intro i _
      dsimp only
      split_ifs
      exacts [hα, hβ, hγ, one_pos]
    · rw [sum_pair (hne 1 3 (by decide)), sum_pair (hne 0 2 (by decide)), hrel]
      simp only [hf.injective.eq_iff, Fin.reduceEq, if_true, if_false, one_smul]
      abel
    · exact hQne.image _
    · intro τ hτ
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hτ
      exact disjoint_singleton_left.2 fun h => hφQ r hr (hφZ r h)
    · intro σ hσ x hx hs
      have hσT : σ ∈ T := e ▸ mem_union_left _ hσ
      have hmem (r : ι) (hr : r ∈ Q) :
          insert r (({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase x) ∈ coneOn Q (oldPair q) := by
        rw [← k₁, ← hun _ r]
        exact mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ (mem_image_of_mem _ hr)⟩
      have hφt : ∀ i ∈ ({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase x, φ (w i) = 0 := fun i hi =>
        hφZ i (mem_of_mem_erase hi)
      obtain ⟨r', hr'⟩ : ∃ r', σ \ ({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase x = {r'} := by
        refine card_eq_one.1 ?_
        rw [card_sdiff_of_subset hs, hcard hσT, card_erase_of_mem (mem_union_left _ hx),
          card_union_of_disjoint (by simp [hf.injective.eq_iff]), hP, hN]
      have hr't := (mem_sdiff.1 (hr' ▸ mem_singleton_self r')).2
      have hσ' : insert r' (({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase x) = σ := by
        rw [insert_eq, ← hr', sdiff_union_of_subset hs]
      obtain ⟨r₀, hr₀⟩ := hQne
      have hr'0 : φ (w r') ≠ 0 := fun h0 => hφQ r₀ hr₀ (apply_eq_zero hT hσT (fun i hi => by
        rcases mem_insert.1 (hσ' ▸ hi) with rfl | hi
        exacts [h0, hφt i hi]) (hT.subset _ (e ▸ mem_union_right _ (hmem r₀ hr₀))
          (mem_insert_self r₀ _)))
      obtain ⟨r, hr, hrr'⟩ : ∃ r ∈ Q, 0 < φ (w r) * φ (w r') := by
        rcases hQ with ⟨r, rfl, h₁, hA⟩ | ⟨r, s, rfl, h₁, h₂⟩
        · exact ⟨r, by simp, mul_pos h₁ ((hA r' (hT.subset σ hσT
            (hσ' ▸ mem_insert_self r' _))).lt_of_ne' hr'0)⟩
        · rcases hr'0.lt_or_gt with h | h
          · exact ⟨s, by simp, mul_pos_of_neg_of_neg h₂ h⟩
          · exact ⟨r, by simp, mul_pos h₁ h⟩
      have hrt : r ∉ ({q 1, q 3} ∪ {q 0, q 2} : Finset ι).erase x := fun h => hφQ r hr (hφt r h)
      obtain rfl := eq_of_mul_pos hT hrt hr't (e ▸ mem_union_right _ (hmem r hr)) (hσ' ▸ hσT) hφt
        hrr'
      exact disjoint_left.1 h₁ hσ (hσ' ▸ hmem r hr)
  · rintro ⟨P, N, hP, hN, hflip⟩
    obtain ⟨b, d, hbd, rfl⟩ := Set.ncard_eq_two.1 hP
    obtain ⟨a, c, hac, rfl⟩ := Set.ncard_eq_two.1 hN
    obtain ⟨q, rfl, rfl, rfl, rfl⟩ : ∃ q : Fin 4 → ι, q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d :=
      ⟨![a, b, c, d], rfl, rfl, rfl, rfl⟩
    rw [← coe_pair, ← coe_pair, isFlip_iff hT hpos (by rw [card_pair hbd]; omega)] at hflip
    obtain ⟨hd, c, L, S, hc, hrel, hL, hLd, hS, e, e', h₂⟩ := hflip
    have hq : Function.Injective q := by
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
        not_or] at hd
      obtain ⟨⟨h10, h12⟩, h30, h32⟩ := hd
      refine List.nodup_ofFn.1 ?_
      simp [List.ofFn_succ, Ne.symm h10, h12, Ne.symm h30, Ne.symm h32, hbd, hac,
        show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
    set Z : Finset ι := {q 1, q 3} ∪ {q 0, q 2} with hZ
    have hZcard : (Z.erase (q 1)).card = 3 := by
      rw [card_erase_of_mem (by simp [hZ]), hZ, card_union_of_disjoint hd, card_pair hbd,
        card_pair hac]
    have hmem {τ : Finset ι} (hτ : τ ∈ L) : Z.erase (q 1) ∪ τ ∈ T :=
      e ▸ mem_union_right _ (mem_biUnion.2 ⟨q 1, by simp, mem_image_of_mem _ hτ⟩)
    -- the members of the link are points
    have hpoint (τ : Finset ι) (hτ : τ ∈ L) : ∃ r, τ = {r} := by
      have h₁ := hcard (hmem hτ)
      rw [card_union_of_disjoint ((hLd τ hτ).symm.mono_left (erase_subset _ _)), hZcard] at h₁
      exact card_eq_one.1 (by omega)
    obtain ⟨Q, rfl⟩ : ∃ Q : Finset ι, L = Q.image singleton := by
      refine ⟨A.filter fun r => {r} ∈ L, Finset.ext fun τ => ⟨fun hτ => ?_, fun hτ => ?_⟩⟩
      · obtain ⟨r, rfl⟩ := hpoint τ hτ
        exact mem_image_of_mem _ (mem_filter.2 ⟨hT.subset _ (hmem hτ) (by simp), hτ⟩)
      · obtain ⟨r, hr, rfl⟩ := mem_image.1 hτ
        exact (mem_filter.1 hr).2
    obtain ⟨k₁, k₂⟩ := key hq Q
    obtain ⟨r₀, hr₀⟩ := image_nonempty.1 hL
    have hmem' (r : ι) (hr : r ∈ Q) : insert r (Z.erase (q 1)) ∈ T := by
      rw [← hun _ r]
      exact hmem (mem_image_of_mem _ hr)
    have hQZ (r : ι) (hr : r ∈ Q) : r ∉ Z :=
      disjoint_singleton_left.1 (hLd {r} (mem_image_of_mem _ hr))
    obtain ⟨φ, hφ₀, hφt⟩ := hT.exists_form (hmem' r₀ hr₀) (subset_insert _ _) (mem_insert_self _ _)
      fun h => hQZ r₀ hr₀ (mem_of_mem_erase h)
    have hqmem (i : Fin 4) : q i ∈ Z := by fin_cases i <;> simp [hZ]
    have hq1 (i : Fin 4) (hi : i ≠ 1) : q i ∈ Z.erase (q 1) := mem_erase.2 ⟨hq.ne hi, hqmem i⟩
    have hqZ (i : Fin 4) : φ (w (q i)) = 0 := by
      by_cases hi : i = 1
      · have h₁ := congrArg φ hrel
        rw [sum_pair hbd, sum_pair hac] at h₁
        simp only [map_add, map_smul, hφt _ (hq1 0 (by decide)), hφt _ (hq1 2 (by decide)),
          hφt _ (hq1 3 (by decide)), smul_zero, add_zero] at h₁
        exact hi ▸ (smul_eq_zero.1 h₁).resolve_left (hc (q 1) (hqmem 1)).ne'
      · exact hφt _ (hq1 i hi)
    have hφQ (r : ι) (hr : r ∈ Q) : φ (w r) ≠ 0 := fun h0 => by
      have h₁ := apply_eq_zero hT (hmem' r hr) (fun i hi => by
        rcases mem_insert.1 hi with rfl | hi
        exacts [h0, hφt i hi]) (hT.subset _ (hmem' r₀ hr₀) (mem_insert_self r₀ _))
      exact one_ne_zero (hφ₀.symm.trans h₁)
    have hQt (r : ι) (hr : r ∈ Q) : r ∉ Z.erase (q 1) := fun h => hφQ r hr (hφt r h)
    have hsame {r s : ι} (hr : r ∈ Q) (hs : s ∈ Q) (h : 0 < φ (w r) * φ (w s)) : r = s :=
      eq_of_mul_pos hT (hQt r hr) (hQt s hs) (hmem' r hr) (hmem' s hs) hφt h
    have h3 := hc (q 3) (hqmem 3)
    refine ⟨q, Q, hq, ⟨c (q 0) / c (q 3), c (q 1) / c (q 3), c (q 2) / c (q 3),
      div_pos (hc _ (hqmem 0)) h3, div_pos (hc _ (hqmem 1)) h3, div_pos (hc _ (hqmem 2)) h3, ?_⟩,
      ⟨φ, hqZ, ?_⟩, S, ?_, k₂ ▸ h₂, by rw [e, k₁], by rw [e', k₂]⟩
    · rw [sum_pair hbd, sum_pair hac] at hrel
      rw [← inv_smul_smul₀ h3.ne' (w (q 3)), eq_sub_of_add_eq' hrel]
      simp only [smul_sub, smul_add, smul_smul, div_eq_inv_mul]
      abel
    · by_cases hneg : ∃ g ∈ A, φ (w g) < 0
      · obtain ⟨g, hg, hφg⟩ := hneg
        obtain ⟨r, hr, hφr, hrT⟩ := hT.exists_neighbour (hQt r₀ hr₀) (hmem' r₀ hr₀) hφt hg hφg
        have hrQ : r ∈ Q := by
          rw [e, mem_union] at hrT
          rcases hrT with h | h
          · exact absurd (subset_insert _ _) (hS _ h (q 1) (by simp))
          · simp only [mem_biUnion, mem_image] at h
            obtain ⟨x, -, _, ⟨s, hs, rfl⟩, he⟩ := h
            rcases mem_union.1 (he ▸ mem_insert_self r _) with h | h
            · by_cases hr1 : r = q 1
              · exact absurd (hr1 ▸ hqZ 1) hφr.ne
              · exact absurd (hφt r (mem_erase.2 ⟨hr1, mem_of_mem_erase h⟩)) hφr.ne
            · exact mem_singleton.1 h ▸ hs
        refine Or.inr ⟨r₀, r, Finset.ext fun s => ⟨fun hs => ?_, fun hs => ?_⟩, ?_, hφr⟩
        · rcases (hφQ s hs).lt_or_gt with h | h
          · simp [hsame hs hrQ (mul_pos_of_neg_of_neg h hφr)]
          · simp [hsame hs hr₀ (by rwa [hφ₀, mul_one])]
        · rcases mem_insert.1 hs with rfl | hs
          exacts [hr₀, mem_singleton.1 hs ▸ hrQ]
        · rw [hφ₀]
          exact one_pos
      · push Not at hneg
        refine Or.inl ⟨r₀, eq_singleton_iff_unique_mem.2 ⟨hr₀, fun r hr => hsame hr hr₀ ?_⟩, ?_,
          hneg⟩
        · rw [hφ₀, mul_one]
          exact (hneg r (hT.subset _ (hmem' r hr) (mem_insert_self r _))).lt_of_ne' (hφQ r hr)
        · rw [hφ₀]
          exact one_pos
    · rw [← k₁]
      refine disjoint_left.2 fun σ hσ hσ' => ?_
      simp only [mem_biUnion, mem_image] at hσ'
      obtain ⟨x, hx, τ, -, rfl⟩ := hσ'
      exact hS _ hσ x hx subset_union_left

end Published3.Links.ConeFlip
