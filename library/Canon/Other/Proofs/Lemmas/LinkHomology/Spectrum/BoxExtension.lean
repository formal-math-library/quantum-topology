import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Configuration
import Canon.Other.Proofs.LinkHomology.Spectrum.Box
import Mathlib.Topology.Order.Lattice

/-!
# Extending families of boxes

The spaces of labelled disjoint boxes are highly connected: a family on a closed subset of a
cube of dimension less than `k` extends to the cube. Only the centres need general position;
the side lengths are extended and then shrunk by a continuous factor.
-/

namespace Canon

namespace LinkHomology

open scoped unitInterval
open Set

variable {k : ℕ}

namespace Box

theorem disjoint_iff (B B' : Box k) :
    Disjoint B.toSet B'.toSet ↔ ∃ i, B.upper i < B'.lower i ∨ B'.upper i < B.lower i := by
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => disjoint_left.2 fun p hp hp' => ?_⟩
  · by_contra hn
    simp only [not_exists, not_or, not_lt] at hn
    refine disjoint_left.1 h
      (show (fun i => max (B.lower i) (B'.lower i)) ∈ B.toSet from fun i => ?_) fun i => ?_
    · exact ⟨le_max_left _ _, max_le (B.lower_lt_upper i).le (hn i).1⟩
    · exact ⟨le_max_right _ _, max_le (hn i).2 (B'.lower_lt_upper i).le⟩
  · have := hp i
    have := hp' i
    rcases hi with hi | hi <;> linarith

/-- The box with the given centre and half side lengths. -/
def ofCenter (c r : Fin k → ℝ) (hr : ∀ i, 0 < r i) : Box k :=
  ⟨fun i => c i - r i, fun i => c i + r i, fun i => by linarith [hr i]⟩

end Box

variable {l : ℕ} {A X : Type*} [Finite A] {s : A → X}

/-- A continuous family of labelled disjoint boxes on a closed subset of a cube of dimension
less than `k` extends to the whole cube. -/
theorem exists_boxSpace_extension (hl : l < k) {K : Set (Fin l → I)} (hK : IsClosed K)
    (f : C(K, BoxSpace k s)) : ∃ g : C(Fin l → I, BoxSpace k s), ∀ t : K, g t = f t := by
  classical
  cases nonempty_fintype A
  have : Nonempty (Fin k) := ⟨⟨l, hl⟩⟩
  have hlo : ∀ a i, Continuous fun t : K => ((f t).box a).lower i := fun a i =>
    (continuous_apply i).comp (Box.continuous_lower.comp
      ((BoxSpace.continuous_box a).comp f.continuous))
  have hup : ∀ a i, Continuous fun t : K => ((f t).box a).upper i := fun a i =>
    (continuous_apply i).comp (Box.continuous_upper.comp
      ((BoxSpace.continuous_box a).comp f.continuous))
  let fc : C(K, A → Fin k → ℝ) :=
    ⟨fun t a i => (((f t).box a).lower i + ((f t).box a).upper i) / 2,
      continuous_pi fun a => continuous_pi fun i => ((hlo a i).add (hup a i)).div_const 2⟩
  let fr : C(K, A → Fin k → ℝ) :=
    ⟨fun t a i => (((f t).box a).upper i - ((f t).box a).lower i) / 2,
      continuous_pi fun a => continuous_pi fun i => ((hup a i).sub (hlo a i)).div_const 2⟩
  have hfc : ∀ (t : K) a i, fc t a i = (((f t).box a).lower i + ((f t).box a).upper i) / 2 :=
    fun _ _ _ => rfl
  have hfr : ∀ (t : K) a i, fr t a i = (((f t).box a).upper i - ((f t).box a).lower i) / 2 :=
    fun _ _ _ => rfl
  have hsep : ∀ (t : K) a a', a ≠ a' → s a = s a' →
      ∃ i, fr t a i + fr t a' i < |fc t a i - fc t a' i| := by
    intro t a a' hne hs
    obtain ⟨i, hi⟩ := (Box.disjoint_iff _ _).1 ((f t).disjoint a a' hne hs)
    refine ⟨i, ?_⟩
    simp only [hfc, hfr, lt_abs]
    rcases hi with hi | hi
    · right; linarith
    · left; linarith
  obtain ⟨c, hcmem, hcinj, hceq⟩ := exists_configuration_extension s hl hK fc
    (fun t a i => by
      have h := (Box.toSet_subset_unit_iff _).1 ((f t).subset_unit a) i
      have h' := ((f t).box a).lower_lt_upper i
      rw [hfc]
      constructor <;> linarith)
    (fun t a a' hne hs h => by
      obtain ⟨i, hi⟩ := hsep t a a' hne hs
      rw [h, sub_self, abs_zero, hfr, hfr] at hi
      linarith [((f t).box a).lower_lt_upper i, ((f t).box a').lower_lt_upper i])
  obtain ⟨r₀, hr₀⟩ := ContinuousMap.exists_restrict_eq hK fr
  have hr₀K : ∀ t : K, r₀ t = fr t := fun t => DFunLike.congr_fun hr₀ t
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_forall_le hK.isCompact
    (f := fun (q : A × Fin k) t => r₀ t q.1 q.2) (fun q => by fun_prop) fun q t ht => by
      rw [hr₀K ⟨t, ht⟩, hfr]
      linarith [((f ⟨t, ht⟩).box q.1).lower_lt_upper q.2]
  let r : A → Fin k → (Fin l → I) → ℝ := fun a i t => max (r₀ t a i) ρ
  have hrpos : ∀ a i t, 0 < r a i t := fun a i t => lt_max_of_lt_right hρ
  have hrK : ∀ a i (t : K), r a i t = fr t a i := fun a i t =>
    (max_eq_left (hρle (a, i) t t.2)).trans (congrFun (congrFun (hr₀K t) a) i)
  have hrc : ∀ a i, Continuous (r a i) := fun a i => by fun_prop
  have hcc : ∀ a i, Continuous fun t => c t a i := fun a i => by fun_prop
  let Pairs := {q : A × A // q.1 ≠ q.2 ∧ s q.1 = s q.2}
  let ratio : Pairs → (Fin l → I) → ℝ := fun q t => Finset.univ.sup' Finset.univ_nonempty
    fun i => |c t q.1.1 i - c t q.1.2 i| / (r q.1.1 i t + r q.1.2 i t)
  have hratio : ∀ q, Continuous (ratio q) := fun q =>
    Continuous.finset_sup'_apply _ fun i _ => ((hcc _ i).sub (hcc _ i)).abs.div
      ((hrc _ i).add (hrc _ i)) fun t => (add_pos (hrpos _ _ t) (hrpos _ _ t)).ne'
  obtain ⟨η, hη, hηle⟩ := exists_pos_forall_le hK.isCompact
    (f := fun (q : Pairs) t => ratio q t - 1) (fun q => (hratio q).sub continuous_const)
    fun q t ht => by
      obtain ⟨i, hi⟩ := hsep ⟨t, ht⟩ _ _ q.2.1 q.2.2
      refine sub_pos.2 ((Finset.lt_sup'_iff _).2 ⟨i, Finset.mem_univ i, ?_⟩)
      rw [one_lt_div (add_pos (hrpos _ _ t) (hrpos _ _ t)), hrK _ _ ⟨t, ht⟩, hrK _ _ ⟨t, ht⟩,
        hceq ⟨t, ht⟩]
      exact hi
  let bound : Option ((A × Fin k) ⊕ (A × Fin k) ⊕ Pairs) → (Fin l → I) → ℝ := fun o t =>
    o.elim 1 (Sum.elim (fun q => c t q.1 q.2 / r q.1 q.2 t)
      (Sum.elim (fun q => (1 - c t q.1 q.2) / r q.1 q.2 t) fun q => ratio q t / (1 + η)))
  have hbound : ∀ o, Continuous (bound o) := by
    rintro (_ | q | q | q)
    · exact continuous_const
    · exact (hcc _ _).div (hrc _ _) fun t => (hrpos _ _ t).ne'
    · exact (continuous_const.sub (hcc _ _)).div (hrc _ _) fun t => (hrpos _ _ t).ne'
    · exact (hratio q).div_const _
  let lam : (Fin l → I) → ℝ := fun t =>
    Finset.univ.inf' Finset.univ_nonempty fun o => bound o t
  have hlamc : Continuous lam :=
    Continuous.finset_inf'_apply _ fun o _ => hbound o
  have hratiopos : ∀ q t, 0 < ratio q t := fun q t => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hcinj t _ _ q.2.1 q.2.2)
    exact (Finset.lt_sup'_iff _).2 ⟨i, Finset.mem_univ i,
      div_pos (abs_pos.2 (sub_ne_zero.2 hi)) (add_pos (hrpos _ _ t) (hrpos _ _ t))⟩
  have hlam : ∀ t, 0 < lam t := fun t => by
    refine (Finset.lt_inf'_iff _).2 ?_
    rintro (_ | q | q | q) -
    · exact one_pos
    · exact div_pos (hcmem t _ _).1 (hrpos _ _ t)
    · exact div_pos (sub_pos.2 (hcmem t _ _).2) (hrpos _ _ t)
    · exact div_pos (hratiopos q t) (by linarith)
  have hle : ∀ o t, lam t ≤ bound o t := fun o t => Finset.inf'_le _ (Finset.mem_univ o)
  let box : (Fin l → I) → A → Box k := fun t a =>
    Box.ofCenter (c t a) (fun i => lam t * r a i t) fun i => mul_pos (hlam t) (hrpos a i t)
  have hsub : ∀ t a, (box t a).toSet ⊆ (Box.unit k).toSet := fun t a => by
    refine (Box.toSet_subset_unit_iff _).2 fun i => ?_
    have h1 := (le_div_iff₀ (hrpos a i t)).1 (hle (some (.inl (a, i))) t)
    have h2 := (le_div_iff₀ (hrpos a i t)).1 (hle (some (.inr (.inl (a, i)))) t)
    simp only [box, Box.ofCenter]
    constructor <;> linarith
  have hdisj : ∀ t a a', a ≠ a' → s a = s a' → Disjoint (box t a).toSet (box t a').toSet := by
    intro t a a' hne hs
    let q : Pairs := ⟨(a, a'), hne, hs⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun i => |c t a i - c t a' i| / (r a i t + r a' i t)
    have h := hle (some (.inr (.inr q))) t
    have h' : lam t < ratio q t :=
      lt_of_le_of_lt h (div_lt_self (hratiopos q t) (by linarith))
    rw [show ratio q t = |c t a i - c t a' i| / (r a i t + r a' i t) from hi,
      lt_div_iff₀ (add_pos (hrpos _ _ t) (hrpos _ _ t)), lt_abs] at h'
    refine (Box.disjoint_iff _ _).2 ⟨i, ?_⟩
    simp only [box, Box.ofCenter]
    rcases h' with h' | h'
    · right; linarith
    · left; linarith
  refine ⟨⟨fun t => ⟨box t, hsub t, hdisj t⟩,
    BoxSpace.isInducing_box.continuous_iff.2 <| continuous_pi fun a => continuous_induced_rng.2
      (Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_))⟩, fun t => ?_⟩
  · exact (hcc a i).sub (hlamc.mul (hrc a i))
  · exact (hcc a i).add (hlamc.mul (hrc a i))
  · have hlam1 : lam t = 1 := le_antisymm (hle none t) <| by
      refine Finset.le_inf' _ _ ?_
      rintro (_ | ⟨a, i⟩ | ⟨a, i⟩ | q) -
      · exact le_rfl
      all_goals simp only [bound, Option.elim, Sum.elim_inl, Sum.elim_inr]
      · rw [one_le_div (hrpos _ _ _), hrK, hceq, hfr, hfc]
        linarith [((Box.toSet_subset_unit_iff _).1 ((f t).subset_unit a) i).1]
      · rw [one_le_div (hrpos _ _ _), hrK, hceq, hfr, hfc]
        linarith [((Box.toSet_subset_unit_iff _).1 ((f t).subset_unit a) i).2]
      · rw [one_le_div (by linarith)]
        linarith [hηle q t t.2]
    refine BoxSpace.ext (funext fun a => ?_)
    show box t a = (f t).box a
    refine Box.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [box, Box.ofCenter, hlam1, one_mul, hrK, hceq, hfr, hfc] <;> ring

end LinkHomology

end Canon
