/-
The fields of all structures on a manifold with ends are countably many up to conjugation.
-/
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Countably many fields up to conjugation

On a manifold with a proper function `τ`, an end field has the direction of the model field
where `τ` exceeds some whole number `m`.  For each `m` the directions of these fields form a
separable space in the uniform distance on the compact set `τ ≤ m`, and two directions at
distance less than one are nowhere antipodal, so a map to the unit quaternions which is one where
`τ > m` conjugates one to the other.  So countably many end fields represent all of them up to
such conjugations.

## Main results

* `SeibergWitten.Cylinder.exists_countable_endFields`: the representatives.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Quaternion Manifold Topology

noncomputable section

namespace SeibergWitten.Cylinder

/-- Two unit vectors at uniform distance less than one are not antipodal. -/
theorem one_add_dotProduct_pos_of_dist_lt_one {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1)
    (hb : b ⬝ᵥ b = 1) (h : dist a b < 1) : 0 < 1 + a ⬝ᵥ b := by
  have hi : ∀ i, (a i - b i) ^ 2 < 1 := fun i =>
    (sq_lt_one_iff_abs_lt_one _).2 ((dist_le_pi_dist a b i).trans_lt h)
  simp only [dotProduct, Fin.sum_univ_three] at ha hb ⊢
  linarith [hi 0, hi 1, hi 2, sq (a 0 - b 0), sq (a 1 - b 1), sq (a 2 - b 2)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The end fields are countably many up to conjugation**: there is a countable set of them such
that each is conjugate to one of the set by a map to the unit quaternions which is one where `τ`
exceeds a whole number beyond which both have the direction of the model field. -/
theorem exists_countable_endFields (he : IsLocalFrameOn I E ∞ e univ)
    (u₀ : (x : M) → TangentSpace I x) {τ : M → ℝ} (hτ : Continuous τ)
    (hτc : ∀ T, IsCompact {x | τ x ≤ T}) :
    ∃ S : Set ((x : M) → TangentSpace I x), S.Countable ∧ (∀ v ∈ S, IsEndField he u₀ v) ∧
      ∀ u, IsEndField he u₀ u → ∃ v ∈ S, ∃ (m : ℕ) (g : M → ℍ[ℝ]),
        ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
        (∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x) ∧
        ∀ x, (m : ℝ) < τ x → g x = 1 ∧ direction he u x = direction he u₀ x ∧
          direction he v x = direction he u₀ x := by
  classical
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let F : ℕ → Set ((x : M) → TangentSpace I x) := fun m =>
    {u | IsEndField he u₀ u ∧ ∀ x, (m : ℝ) < τ x → direction he u x = direction he u₀ x}
  have key : ∀ m : ℕ, ∃ S ⊆ F m, S.Countable ∧ ∀ u ∈ F m, ∃ v ∈ S, ∀ x, τ x ≤ m →
      dist (direction he u x) (direction he v x) < 1 := by
    intro m
    have : CompactSpace {x | τ x ≤ (m : ℝ)} := isCompact_iff_compactSpace.1 (hτc m)
    let Φ : F m → C({x | τ x ≤ (m : ℝ)}, Fin 3 → ℝ) := fun u =>
      ⟨fun x => direction he (u : (x : M) → TangentSpace I x) x,
        (contMDiff_direction he u.1 u.2.1.contMDiff u.2.1.ne_zero).continuous.comp
          continuous_subtype_val⟩
    obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (range Φ)
    choose p hp using fun d : range Φ => d.2
    refine ⟨Subtype.val '' (p '' D), by rintro _ ⟨q, -, rfl⟩; exact q.2,
      (hDc.image p).image _, fun u hu => ?_⟩
    obtain ⟨d, hd, hdD⟩ := Metric.mem_closure_iff.1 (hD ⟨Φ ⟨u, hu⟩, mem_range_self _⟩) 1 one_pos
    refine ⟨p d, ⟨p d, ⟨d, hd, rfl⟩, rfl⟩, fun x hx => ?_⟩
    rw [Subtype.dist_eq, ← hp d] at hdD
    exact (ContinuousMap.dist_apply_le_dist (f := Φ ⟨u, hu⟩) (g := Φ (p d)) ⟨x, hx⟩).trans_lt hdD
  choose S hSF hSc hS using key
  refine ⟨⋃ m, S m, countable_iUnion hSc, fun v hv => ?_, fun u hu => ?_⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hv
    exact (hSF m hm).1
  obtain ⟨K, hK, hKu⟩ := hu.exists_compact
  obtain ⟨B, hB⟩ := (hK.image hτ).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_ge B
  have huF : u ∈ F m := ⟨hu, fun x hx => hKu x fun hxK => by
    linarith [hB (mem_image_of_mem _ hxK)]⟩
  obtain ⟨v, hvS, hv⟩ := hS m u huF
  obtain ⟨hv', hvm⟩ := hSF m hvS
  have hu1 := fun x => dotProduct_direction_self he u (hu.ne_zero x)
  have hv1 := fun x => dotProduct_direction_self he v (hv'.ne_zero x)
  let G : ℕ → M → Fin 3 → ℝ := fun k => if k = 0 then direction he u else direction he v
  obtain ⟨g, hg, hgW, hgo⟩ := exists_conjugating_of_chain_eq_one (I := I) (W := univ) (m := 1)
    (G := G) (fun k _ => by
      rcases eq_or_ne k 0 with rfl | hk
      · exact ⟨(contMDiff_direction he u hu.contMDiff hu.ne_zero).contMDiffOn, fun y _ => hu1 y⟩
      · simp only [G, if_neg hk]
        exact ⟨(contMDiff_direction he v hv'.contMDiff hv'.ne_zero).contMDiffOn, fun y _ => hv1 y⟩)
    (fun k hk y _ => by
      obtain rfl : k = 0 := by omega
      by_cases hy : τ y ≤ m
      · simpa [G] using one_add_dotProduct_pos_of_dist_lt_one (hu1 y) (hv1 y) (hv y hy)
      · have heq : direction he v y = direction he u y :=
          (hvm y (not_le.1 hy)).trans (huF.2 y (not_le.1 hy)).symm
        simp [G, heq, hu1 y])
    1 le_rfl
  refine ⟨v, mem_iUnion.2 ⟨m, hvS⟩, m, g, contMDiffOn_univ.1 hg,
    fun x => (hgW x (mem_univ x)).1, fun x => by simpa [G] using (hgW x (mem_univ x)).2,
    fun x hx => ⟨hgo x (mem_univ x) fun i hi => ?_, huF.2 x hx, hvm x hx⟩⟩
  obtain rfl : i = 0 := by omega
  simpa [G] using (huF.2 x hx).trans (hvm x hx).symm

end SeibergWitten.Cylinder

end
