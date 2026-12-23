/-
Making a disc constant on thin annuli.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscClass
import Mathlib.Topology.UrysohnsLemma

/-!
# Pinching the necks of a disc

Where a disc is near a constant `p` on an open subset of the plane, the short paths towards `p`,
cut off near the frontier, deform it to a disc that is `p` on a given closed subset.  This is done
at finitely many disjoint places at once, and the class of the disc stays the same.

## Main result

* `Symplectic.GromovCompactness.exists_pinched`: the pinched disc.
-/

open Set Metric Filter Topology JHolomorphic
open scoped unitInterval

noncomputable section

universe u

namespace Symplectic.GromovCompactness

variable {M : Type u} [TopologicalSpace M] {L : Set M} {V : Set (M × M)} {Γ : M × M → I → M}

/-- **One place**: a deformation supported in `T` to a disc that is `p` on `F`. -/
theorem exists_pinched_one (hΓ : ContinuousOn (fun p : (M × M) × I => Γ p.1 p.2) (V ×ˢ univ))
    (h0 : ∀ p, Γ p 0 = p.1) (h1 : ∀ p, Γ p 1 = p.2)
    (hΓL : ∀ p ∈ V, p.1 ∈ L → p.2 ∈ L → ∀ t, Γ p t ∈ L)
    {u : ℂ → M} (hu : ContinuousOn u (closedBall 0 1)) (hub : MapsTo u (sphere 0 1) L)
    {p : M} {T F : Set ℂ} (hT : IsOpen T) (hF : IsClosed F) (hFT : F ⊆ T)
    (hV : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ T → (u z, p) ∈ V)
    (hp : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ T → p ∈ L) :
    ∃ w : ℂ → M, ContinuousOn w (closedBall 0 1) ∧ MapsTo w (sphere 0 1) L ∧
      discClass L w = discClass L u ∧ (∀ z, z ∉ T → w z = u z) ∧
      (∀ z ∈ T, ∃ t, w z = Γ (u z, p) t) ∧ ∀ z ∈ F, w z = p := by
  classical
  obtain ⟨O, hO, hFO, hOT⟩ := normal_exists_closure_subset hF hT hFT
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl hF
    (disjoint_left.2 fun z hz hz' => hz (hFO hz'))
  let H : I → ℂ → M := fun s z => if z ∈ T then Γ (u z, p) (s * ⟨χ z, hχ z⟩) else u z
  have hH : ContinuousOn (fun x : I × ℂ => H x.1 x.2) (univ ×ˢ closedBall 0 1) := by
    have hin : ContinuousOn (fun x : I × ℂ => H x.1 x.2)
        ((univ ×ˢ closedBall 0 1) ∩ Prod.snd ⁻¹' T) := by
      have hs : ContinuousOn (fun x : I × ℂ => (x.1 * ⟨χ x.2, hχ x.2⟩ : I))
          ((univ ×ˢ closedBall 0 1) ∩ Prod.snd ⁻¹' T) :=
        ((continuous_subtype_val.comp continuous_fst).mul (χ.continuous.comp continuous_snd)
          |>.subtype_mk fun x => (x.1 * ⟨χ x.2, hχ x.2⟩ : I).2).continuousOn
      refine (hΓ.comp ((((hu.comp continuousOn_snd fun _ hx => hx.1.2).prodMk
        continuousOn_const)).prodMk hs) fun x hx => ⟨hV _ hx.1.2 hx.2, mem_univ _⟩).congr
        fun x hx => if_pos hx.2
    intro x hx
    by_cases hxT : x.2 ∈ T
    · exact (continuousWithinAt_inter ((hT.preimage continuous_snd).mem_nhds hxT)).1
        (hin x ⟨hx, hxT⟩)
    · have hmem : Prod.snd ⁻¹' (closure O)ᶜ ∈ 𝓝 x :=
        (isClosed_closure.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hxT (hOT h)
      have heq : ∀ y : I × ℂ, y.2 ∉ closure O → H y.1 y.2 = u y.2 := fun y hy => by
        simp only [H]
        split_ifs with h
        · have : χ y.2 = 0 := hχ0 fun h' => hy (subset_closure h')
          rw [show (y.1 * ⟨χ y.2, hχ y.2⟩ : I) = 0 from Subtype.ext (by simp [this]), h0]
        · rfl
      exact ((hu.comp continuousOn_snd fun _ hy => hy.2) x hx).congr_of_eventuallyEq
        (eventually_of_mem (mem_nhdsWithin_of_mem_nhds hmem) heq) (if_neg hxT)
  have hHb : ∀ s, MapsTo (H s) (sphere 0 1) L := fun s z hz => by
    simp only [H]
    split_ifs with h
    · exact hΓL _ (hV z (sphere_subset_closedBall hz) h) (hub hz) (hp z hz h) _
    · exact hub hz
  refine ⟨H 1, hH.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨mem_univ _, hz⟩,
    hHb 1, (discClass_eq_of_homotopy hH hHb (fun z _ => ?_) fun _ _ => rfl).symm,
    fun z hz => if_neg hz, fun z hz => ⟨_, if_pos hz⟩, fun z hz => ?_⟩
  · simp only [H, zero_mul, h0, ite_self]
  · simp only [H, if_pos (hFT hz)]
    rw [show ((1 : I) * ⟨χ z, hχ z⟩ : I) = 1 from Subtype.ext (by simp [hχ1 hz]), h1]

/-- **Finitely many disjoint places.** -/
theorem exists_pinched (hΓ : ContinuousOn (fun p : (M × M) × I => Γ p.1 p.2) (V ×ˢ univ))
    (h0 : ∀ p, Γ p 0 = p.1) (h1 : ∀ p, Γ p 1 = p.2)
    (hΓL : ∀ p ∈ V, p.1 ∈ L → p.2 ∈ L → ∀ t, Γ p t ∈ L)
    {u : ℂ → M} (hu : ContinuousOn u (closedBall 0 1)) (hub : MapsTo u (sphere 0 1) L)
    {ι : Type*} (s : Finset ι) {p : ι → M} {T F : ι → Set ℂ} (hT : ∀ i ∈ s, IsOpen (T i))
    (hF : ∀ i ∈ s, IsClosed (F i)) (hFT : ∀ i ∈ s, F i ⊆ T i)
    (hd : (s : Set ι).PairwiseDisjoint T)
    (hV : ∀ i ∈ s, ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ T i → (u z, p i) ∈ V)
    (hp : ∀ i ∈ s, ∀ z ∈ sphere (0 : ℂ) 1, z ∈ T i → p i ∈ L) :
    ∃ w : ℂ → M, ContinuousOn w (closedBall 0 1) ∧ MapsTo w (sphere 0 1) L ∧
      discClass L w = discClass L u ∧ (∀ z, (∀ i ∈ s, z ∉ T i) → w z = u z) ∧
      (∀ i ∈ s, ∀ z ∈ T i, ∃ t, w z = Γ (u z, p i) t) ∧ ∀ i ∈ s, ∀ z ∈ F i, w z = p i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨u, hu, hub, rfl, fun _ _ => rfl, by simp, by simp⟩
  | @insert i s hi ih =>
    have his := Finset.mem_insert_self i s
    obtain ⟨v, hv, hvb, hcl, hoff, hon, hval⟩ := ih (fun j hj => hT j (Finset.mem_insert_of_mem hj))
      (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      (fun j hj => hFT j (Finset.mem_insert_of_mem hj))
      (hd.subset (Finset.coe_subset.2 (Finset.subset_insert _ _)))
      (fun j hj => hV j (Finset.mem_insert_of_mem hj))
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    have hne : ∀ j ∈ s, ∀ z ∈ T i, z ∉ T j := fun j hj z hz =>
      disjoint_left.1 (hd his (Finset.mem_insert_of_mem hj) fun e => hi (e ▸ hj)) hz
    have hvu : ∀ z ∈ T i, v z = u z := fun z hz => hoff z fun j hj => hne j hj z hz
    obtain ⟨w, hw, hwb, hcl', hoff', hon', hval'⟩ := exists_pinched_one hΓ h0 h1 hΓL hv hvb
      (hT i his) (hF i his) (hFT i his) (fun z hz hzT => hvu z hzT ▸ hV i his z hz hzT)
      (hp i his)
    have hkeep : ∀ j ∈ s, ∀ z ∈ T j, w z = v z := fun j hj z hz =>
      hoff' z fun h => hne j hj z h hz
    refine ⟨w, hw, hwb, hcl'.trans hcl, fun z hz => ?_, fun j hj z hz => ?_, fun j hj z hz => ?_⟩
    · rw [hoff' z (hz i his), hoff z fun j hj => hz j (Finset.mem_insert_of_mem hj)]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact (hon' z hz).imp fun t ht => ht.trans (by rw [hvu z hz])
      · exact hkeep j hj z hz ▸ hon j hj z hz
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hval' z hz
      · exact (hkeep j hj z (hFT j (Finset.mem_insert_of_mem hj) hz)).trans (hval j hj z hz)

end Symplectic.GromovCompactness
