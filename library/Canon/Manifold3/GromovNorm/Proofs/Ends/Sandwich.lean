/-
Interleaved product ends have homotopy equivalent cross-sections.
-/
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Interleaved product ends

Let `e : A × ℝ → X` and `c : B × ℝ → X` be embeddings whose upper parts interleave.  Pushing a
level of each end into the other one and projecting gives maps `A → B` and `B → A`.  The straight
segments in the heights show that they are inverse up to homotopy.

Route: the homotopies are written down, no fundamental groups are used.

## Main results

* `Manifold3.GromovThurston.nonempty_homotopyEquiv_of_interleaved`: the cross-sections of
  interleaved product ends are homotopy equivalent.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Manifold3.GromovThurston

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  {e : A × ℝ → X} {c : B × ℝ → X}

/-- Let the part of `c` above `s` lie in the end `e` and contain the level `t` of `e`.  If `f`
pushes this level of `e` into `c` and `g` pushes a level of `c` above `s` into `e`, then `g ∘ f` is
homotopic to the identity. -/
theorem homotopic_id_of_push (he : IsEmbedding e) (hc : IsEmbedding c) {s s' t : ℝ}
    (hs' : s < s') (hce : c '' {q | s < q.2} ⊆ range e)
    (hec : ∀ a, e (a, t) ∈ c '' {q | s < q.2}) {f : C(A, B)} {g : C(B, A)}
    (hf : ∀ a, ∃ r, c (f a, r) = e (a, t)) (hg : ∀ b, ∃ r, e (g b, r) = c (b, s')) :
    (g.comp f).Homotopic (ContinuousMap.id A) := by
  choose r hr using hf
  have hrs : ∀ a, s < r a := fun a => by
    obtain ⟨q, hq, hqe⟩ := hec a
    rw [← hr a] at hqe
    rw [hc.injective hqe] at hq
    exact hq
  have hrc : Continuous r := by
    have : Continuous fun a => (f a, r a) := by
      rw [hc.continuous_iff]
      exact (he.continuous.comp (continuous_id.prodMk continuous_const)).congr
        fun a => (hr a).symm
    exact continuous_snd.comp this
  have hmem : ∀ p : I × A, c (f p.2, (1 - (p.1 : ℝ)) * s' + p.1 * r p.2) ∈ range e := by
    refine fun p => hce ⟨_, ?_, rfl⟩
    show s < (1 - (p.1 : ℝ)) * s' + p.1 * r p.2
    rcases p.1.2.1.lt_or_eq with h | h
    · nlinarith [mul_pos h (sub_pos.2 (hrs p.2)),
        mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_nonneg.2 hs'.le)]
    · rw [← h]
      linarith
  let H : C(I × A, A × ℝ) :=
    ⟨fun p => he.toHomeomorph.symm ⟨_, hmem p⟩,
      he.toHomeomorph.symm.continuous.comp ((hc.continuous.comp
        ((f.continuous.comp continuous_snd).prodMk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul
              (hrc.comp continuous_snd))))).subtype_mk _)⟩
  have hH : ∀ p, e (H p) = c (f p.2, (1 - (p.1 : ℝ)) * s' + p.1 * r p.2) := fun p =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨_, hmem p⟩)
  refine ⟨⟨⟨fun p => (H p).1, continuous_fst.comp H.continuous⟩, fun a => ?_, fun a => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hg (f a)
    refine congrArg Prod.fst (he.injective ((hH (0, a)).trans ?_))
      |>.trans (show (g (f a), u).1 = _ from rfl)
    simpa using hu.symm
  · refine congrArg Prod.fst (he.injective ((hH (1, a)).trans ?_))
      |>.trans (show (a, t).1 = _ from rfl)
    simpa using hr a

/-- Two product ends whose upper parts interleave have homotopy equivalent cross-sections. -/
theorem nonempty_homotopyEquiv_of_interleaved (he : IsEmbedding e) (hc : IsEmbedding c)
    {t₁ s₁ t₂ : ℝ} (h₁ : e '' {q | t₁ < q.2} ⊆ range c)
    (h₂ : c '' {q | s₁ < q.2} ⊆ e '' {q | t₁ < q.2})
    (h₃ : e '' {q | t₂ < q.2} ⊆ c '' {q | s₁ < q.2}) :
    Nonempty (ContinuousMap.HomotopyEquiv A B) := by
  set t := max t₁ t₂ + 1 with ht
  have hta : ∀ a, e (a, t) ∈ c '' {q | s₁ < q.2} := fun a =>
    h₃ ⟨(a, t), show t₂ < t from (le_max_right t₁ t₂).trans_lt (lt_add_one _), rfl⟩
  have hsb : ∀ b, c (b, s₁ + 1) ∈ e '' {q | t₁ < q.2} := fun b =>
    h₂ ⟨(b, s₁ + 1), lt_add_one s₁, rfl⟩
  have hF : Continuous fun a => hc.toHomeomorph.symm ⟨e (a, t), image_subset_range _ _ (hta a)⟩ :=
    hc.toHomeomorph.symm.continuous.comp
      ((he.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  have hG : Continuous fun b =>
      he.toHomeomorph.symm ⟨c (b, s₁ + 1), image_subset_range _ _ (hsb b)⟩ :=
    he.toHomeomorph.symm.continuous.comp
      ((hc.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  let f : C(A, B) := ⟨_, continuous_fst.comp hF⟩
  let g : C(B, A) := ⟨_, continuous_fst.comp hG⟩
  have hf : ∀ a, ∃ r, c (f a, r) = e (a, t) := fun a =>
    ⟨_, congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply _)⟩
  have hg : ∀ b, ∃ r, e (g b, r) = c (b, s₁ + 1) := fun b =>
    ⟨_, congrArg Subtype.val (he.toHomeomorph.apply_symm_apply _)⟩
  exact ⟨⟨f, g,
    homotopic_id_of_push he hc (lt_add_one s₁) (h₂.trans (image_subset_range _ _)) hta hf hg,
    homotopic_id_of_push hc he (show t₁ < t from (le_max_left t₁ t₂).trans_lt (lt_add_one _)) h₁
      hsb hg hf⟩⟩

end Manifold3.GromovThurston

end
