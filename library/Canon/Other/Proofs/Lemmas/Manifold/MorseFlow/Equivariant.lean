import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic

/-!
# Maps commuting with two flows, defined piece by piece

A map commuting with two flows is determined by its values on a set meeting every orbit. If it is
given on an invariant open set and on finitely or infinitely many further open pieces, the given
maps agree where they must, and commute with the flows there, it extends to the saturation of the
pieces, and is a local diffeomorphism there if the given maps are.

## Main results

* `IsFlowOf.timeDiffeo`: the time maps of a flow are diffeomorphisms;
* `exists_equivariant_extension`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {X : M → EuclideanSpace ℝ (Fin n)} {Y : N → EuclideanSpace ℝ (Fin n)}
  {fM : ℝ → M → M} {fN : ℝ → N → N}

namespace IsFlowOf

/-- Flowing forward and then back returns every point. -/
theorem neg_apply (hM : IsFlowOf fM X) (t : ℝ) (x : M) : fM (-t) (fM t x) = x := by
  rw [← hM.map_add, neg_add_cancel, hM.map_zero]

/-- Flowing back and then forward returns every point. -/
theorem apply_neg (hM : IsFlowOf fM X) (t : ℝ) (x : M) : fM t (fM (-t) x) = x := by
  rw [← hM.map_add, add_neg_cancel, hM.map_zero]

/-- A time map of a flow is smooth. -/
theorem contMDiff_time (hM : IsFlowOf fM X) (t : ℝ) : ContMDiff (𝓡 n) (𝓡 n) ∞ (fM t) :=
  hM.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The time map of a flow, as a diffeomorphism. -/
def timeDiffeo (hM : IsFlowOf fM X) (t : ℝ) : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M where
  toFun := fM t
  invFun := fM (-t)
  left_inv := hM.neg_apply t
  right_inv := hM.apply_neg t
  contMDiff_toFun := hM.contMDiff_time t
  contMDiff_invFun := hM.contMDiff_time (-t)

/-- A time map of a flow is a local diffeomorphism. -/
theorem isLocalDiffeomorph_time (hM : IsFlowOf fM X) (t : ℝ) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (fM t) :=
  (hM.timeDiffeo t).isLocalDiffeomorph

end IsFlowOf

open scoped Classical in
/-- Given a map `g` on an invariant open set `W` and maps `l i` on open pieces `B i`, commuting
with the flows, agreeing on the overlaps with `W`, and consistent outside `W` along every orbit
through two pieces, one map commuting with the flows on the saturation of all pieces extends them
all, and it is a local diffeomorphism there if they are. -/
theorem exists_equivariant_extension (hM : IsFlowOf fM X) (hN : IsFlowOf fN Y) {ι : Type*}
    {W : Set M} {g : M → N} {B : ι → Set M} {l : ι → M → N}
    (hW : IsOpen W) (hB : ∀ i, IsOpen (B i))
    (hinv : ∀ x t, x ∈ W → fM t x ∈ W) (hg : ∀ x t, x ∈ W → g (fM t x) = fN t (g x))
    (hgl : ∀ i, ∀ x ∈ B i, x ∈ W → l i x = g x)
    (hll : ∀ i j x t, x ∉ W → x ∈ B i → fM t x ∈ B j → l j (fM t x) = fN t (l i x))
    (hgd : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ g x)
    (hld : ∀ i, ∀ x ∈ B i, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (l i) x) :
    ∃ h : M → N, EqOn h g W ∧ (∀ i, EqOn h (l i) (B i)) ∧
      (∀ x ∈ W ∪ ⋃ i, {x | ∃ t, fM t x ∈ B i}, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ h x ∧
        ∀ t, h (fM t x) = fN t (h x)) := by
  let U : ι → Set M := fun i => {x | ∃ t, fM t x ∈ B i}
  let h : M → N := fun x => if x ∈ W then g x else
    if e : ∃ i t, fM t x ∈ B i then
      fN (-e.choose_spec.choose) (l e.choose (fM e.choose_spec.choose x))
    else g x
  have key : ∀ x i t, fM t x ∈ B i → h x = fN (-t) (l i (fM t x)) := fun x i t hx => by
    by_cases hw : x ∈ W
    · simp only [h, if_pos hw, hgl i _ hx (hinv x t hw), hg x t hw, hN.neg_apply]
    · have e : ∃ i t, fM t x ∈ B i := ⟨i, t, hx⟩
      simp only [h, if_neg hw, dif_pos e]
      set j := e.choose
      set s := e.choose_spec.choose
      have hs : fM s x ∈ B j := e.choose_spec.choose_spec
      have hw' : fM s x ∉ W := fun hh => hw (hM.neg_apply s x ▸ hinv _ (-s) hh)
      have hts : fM (t - s) (fM s x) = fM t x := by rw [← hM.map_add, sub_add_cancel]
      have := hll j i (fM s x) (t - s) hw' hs (hts.symm ▸ hx)
      rw [hts] at this
      rw [this, ← hN.map_add, neg_add_eq_sub, sub_sub_cancel_left]
  have hcomm : ∀ x, x ∈ W ∪ ⋃ i, U i → ∀ t, h (fM t x) = fN t (h x) := by
    rintro x (hx | hx) t
    · simp only [h, if_pos hx, if_pos (hinv x t hx), hg x t hx]
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
      have hs' : fM (s - t) (fM t x) ∈ B i := by rwa [← hM.map_add, sub_add_cancel]
      rw [key x i s hs, key _ i _ hs', ← hM.map_add, sub_add_cancel, ← hN.map_add]
      ring_nf
  refine ⟨h, fun x hx => by simp [h, hx], fun i x hx => ?_, fun x hx => ⟨?_, hcomm x hx⟩⟩
  · have := key x i 0 (by rwa [hM.map_zero])
    rwa [neg_zero, hN.map_zero, hM.map_zero] at this
  · rcases hx with hx | hx
    · exact (hgd x hx).congr_of_eventuallyEq
        (eventually_of_mem (hW.mem_nhds hx) fun y hy => by simp [h, hy])
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
      refine ((((hM.isLocalDiffeomorph_time t) x).comp (𝓡 n) N (hld i _ ht)).comp (𝓡 n) N
        ((hN.isLocalDiffeomorph_time (-t)) _)).congr_of_eventuallyEq ?_
      exact eventually_of_mem (((hB i).preimage (hM.contMDiff_time t).continuous).mem_nhds ht)
        fun y hy => key y i t hy

end Canon
