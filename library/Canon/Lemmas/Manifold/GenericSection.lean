/-
Sections of a vector bundle with a property that holds after generic local changes.
-/
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Generic sections

A vector bundle is given by its changes of frames on an open cover.  Let a property of sections at
the points hold, on the set where a function is not zero, after the subtraction of a suitable
multiple of this function, and let it be kept by changes which vanish to first order.  Then there is
a section which has the property at every point: it is made by such changes on the sets of a locally
finite cover, one after the other.

## Main results

* `Manifold.exists_section_forall`: the section.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Generic sections.**  Let `T k l` be the changes of frames, from `l` to `k`, of a vector
bundle, and `Q k s x` a property at the point `x` of a section with the values `s` in the frame `k`.
Let it hold, where the function `β` is not zero, after the subtraction of `β y` for some vector `y`,
and let it be kept where a function `β ≥ 0` with a factor is subtracted at a zero of `β`.  Then
there is a section, given by its values `s k` in the frames, which has the property at every point
in some frame. -/
theorem exists_section_forall {κ : Type*} {O : κ → Set M} (hO : ∀ k, IsOpen (O k))
    (hcov : ∀ x, ∃ k, x ∈ O k) {T : κ → κ → M → V →ₗ[ℝ] V}
    (hT1 : ∀ k, ∀ x ∈ O k, T k k x = LinearMap.id)
    (hT : ∀ k l m, ∀ x ∈ O k, x ∈ O l → x ∈ O m → ∀ v, T k l x (T l m x v) = T k m x v)
    (hTs : ∀ k l v, ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => T k l x v) (O k ∩ O l))
    {Q : κ → (M → V) → M → Prop}
    (hcongr : ∀ k s s' x, s =ᶠ[𝓝 x] s' → Q k s x → Q k s' x)
    (hgen : ∀ k s (β : M → ℝ), ContMDiffOn I 𝓘(ℝ, V) ∞ s (O k) → ContMDiff I 𝓘(ℝ) ∞ β →
      Function.support β ⊆ O k → ∃ y, ∀ x, β x ≠ 0 → Q k (fun z => s z - β z • y) x)
    (hzero : ∀ k s t (β : M → ℝ), ∀ x ∈ O k, ContMDiffAt I 𝓘(ℝ, V) ∞ s x →
      ContMDiffAt I 𝓘(ℝ, V) ∞ t x → ContMDiff I 𝓘(ℝ) ∞ β → (∀ z, 0 ≤ β z) → β x = 0 → Q k s x →
        Q k (fun z => s z - β z • t z) x) :
    ∃ s : κ → M → V, (∀ k, ContMDiffOn I 𝓘(ℝ, V) ∞ (s k) (O k)) ∧
      (∀ k l, ∀ x ∈ O k, x ∈ O l → T k l x (s l x) = s k x) ∧ ∀ x, ∃ k, x ∈ O k ∧ Q k (s k) x := by
  classical
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  choose c hc using hcov
  obtain ⟨ι, β, hβO⟩ := SmoothBumpCovering.exists_isSubordinate I (isClosed_univ (X := M))
    (U := fun x => O (c x)) fun x _ => (hO (c x)).mem_nhds (hc x)
  have : Countable ι := countable_univ_iff.1 (β.locallyFinite.countable_univ fun i =>
    ⟨β.c i, (β i).c_mem_support⟩)
  have := Encodable.ofCountable ι
  let Sec := {s : M → κ → V // (∀ k, ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => s x k) (O k)) ∧
    ∀ k l, ∀ x ∈ O k, x ∈ O l → T k l x (s x l) = s x k}
  -- a section changes within the support of a bump function, where it gets the property
  have key : ∀ (s : Sec) (a : ι), ∃ s' : Sec, (∀ x, β a x = 0 → s'.1 x = s.1 x) ∧
      (∀ x, β a x ≠ 0 → Q (c (β.c a)) (fun z => s'.1 z (c (β.c a))) x) ∧
      ∀ k, ∀ x ∈ O k, β a x = 0 → Q k (fun z => s.1 z k) x → Q k (fun z => s'.1 z k) x := by
    rintro ⟨s, hs, hsT⟩ a
    have hβa : ContMDiff I 𝓘(ℝ) ∞ (β a) := (β a).contMDiff
    have hsub : Function.support (β a) ⊆ O (c (β.c a)) := (subset_tsupport _).trans (hβO a)
    obtain ⟨y, hy⟩ := hgen _ (fun z => s z (c (β.c a))) (β a) (hs _) hβa hsub
    refine ⟨⟨fun x k => s x k - β a x • T k (c (β.c a)) x y, fun k x hx => ?_,
      fun k l x hk hl => ?_⟩, fun x hx => funext fun k => ?_,
      fun x hx => hcongr _ _ _ x ?_ (hy x hx), fun k x hk hx h => ?_⟩
    · refine (((hs k).contMDiffAt ((hO k).mem_nhds hx)).sub ?_).contMDiffWithinAt
      by_cases hxa : x ∈ tsupport (β a)
      · exact (hβa x).smul ((hTs k (c (β.c a)) y).contMDiffAt
          (((hO k).inter (hO _)).mem_nhds ⟨hx, hβO a hxa⟩))
      · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxa] with z hz
        rw [hz, Pi.zero_apply, zero_smul]
    · by_cases hxa : β a x = 0
      · simpa [hxa] using hsT k l x hk hl
      · simp only [map_sub, map_smul, hsT k l x hk hl, hT k l (c (β.c a)) x hk hl (hsub hxa)]
    · show s x k - β a x • T k (c (β.c a)) x y = s x k
      rw [hx, zero_smul, sub_zero]
    · filter_upwards [(hO _).mem_nhds (hsub hx)] with z hz
      rw [hT1 _ z hz, LinearMap.id_apply]
    · by_cases hxa : x ∈ tsupport (β a)
      · exact hzero k _ _ _ x hk ((hs k).contMDiffAt ((hO k).mem_nhds hk))
          ((hTs k (c (β.c a)) y).contMDiffAt (((hO k).inter (hO _)).mem_nhds ⟨hk, hβO a hxa⟩))
          hβa (fun _ => (β a).nonneg) hx h
      · refine hcongr k _ _ x ?_ h
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxa] with z hz
        simp [hz]
  choose step hstep hstepQ hstep0 using key
  -- all the changes one after the other, of which finitely many matter near each point
  let s : ℕ → Sec := Nat.rec ⟨fun _ _ => 0, fun _ => contMDiffOn_const, by simp⟩
    fun n s => (Encodable.decode₂ ι n).elim s (step s)
  have hs : ∀ a, s (Encodable.encode a + 1) = step (s (Encodable.encode a)) a := fun a => by
    show (Encodable.decode₂ ι (Encodable.encode a)).elim _ _ = _
    rw [Encodable.decode₂_encode, Option.elim_some]
  have hs0 : ∀ n, Encodable.decode₂ ι n = none → s (n + 1) = s n := fun n e => by
    show (Encodable.decode₂ ι n).elim (s n) (step (s n)) = _
    rw [e, Option.elim_none]
  have hfin : LocallyFinite fun n => {x | (s (n + 1)).1 x ≠ (s n).1 x} := fun x => by
    obtain ⟨W, hW, hWf⟩ := β.locallyFinite x
    refine ⟨W, hW, (hWf.image Encodable.encode).subset ?_⟩
    rintro n ⟨z, hz, hzW⟩
    rcases e : Encodable.decode₂ ι n with _ | a
    · exact absurd (congrArg (fun t : Sec => t.1 z) (hs0 n e)) hz
    · obtain rfl := Encodable.mem_decode₂.1 e
      exact ⟨a, ⟨z, fun h => hz (by rw [hs, hstep _ _ _ h]), hzW⟩, rfl⟩
  obtain ⟨F, hF⟩ := hfin.exists_forall_eventually_atTop_eventuallyEq (f := fun n => (s n).1)
  refine ⟨fun k x => F x k, fun k x hx => ?_, fun k l x hk hl => ?_, fun x => ?_⟩
  · obtain ⟨n, hn⟩ := (hF x).exists
    refine (((s n).2.1 k).contMDiffAt ((hO k).mem_nhds hx)).congr_of_eventuallyEq ?_
      |>.contMDiffWithinAt
    filter_upwards [hn] with z hz
    rw [hz]
  · obtain ⟨n, hn⟩ := (hF x).exists
    show T k l x (F x l) = F x k
    rw [← hn.self_of_nhds]
    exact (s n).2.2 k l x hk hl
  · -- the property holds after the change for a bump function around the point
    have hsub : ∀ a, β a x ≠ 0 → x ∈ O (c (β.c a)) := fun a ha => hβO a (subset_tsupport _ ha)
    have hall : ∀ n > Encodable.encode (β.ind x (mem_univ x)),
        ∃ k, x ∈ O k ∧ Q k (fun z => (s n).1 z k) x := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have ha := β.mem_support_ind x (mem_univ x)
        rw [Nat.succ_eq_add_one, hs]
        exact ⟨_, hsub _ ha, hstepQ _ _ _ ha⟩
      | succ n _ ih =>
        rcases e : Encodable.decode₂ ι n with _ | b
        · rwa [hs0 n e]
        · obtain rfl := Encodable.mem_decode₂.1 e
          rw [hs]
          by_cases hb : β b x = 0
          · obtain ⟨k, hk, h⟩ := ih
            exact ⟨k, hk, hstep0 _ _ _ _ hk hb h⟩
          · exact ⟨_, hsub b hb, hstepQ _ _ _ hb⟩
    obtain ⟨n, hn, hn'⟩ := ((hF x).and (Filter.eventually_gt_atTop _)).exists
    obtain ⟨k, hk, h⟩ := hall n hn'
    refine ⟨k, hk, hcongr k _ _ x ?_ h⟩
    filter_upwards [hn] with z hz
    rw [hz]

end Manifold
