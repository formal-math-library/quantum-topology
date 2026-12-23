import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.ContinuousOn

/-!
# Changing heights in disjoint ends

Finitely many disjoint ends of a space are given as an open embedding of products with half-lines.
Functions of the height that are the identity near the bottom of each end give maps of the space
that are the identity elsewhere.

## Main results

* `Canon.changeHeight`
* `Canon.continuousOn_changeHeight`
-/

noncomputable section

open Set Topology

namespace Canon

variable {ι T Q : Type*} {η : ι → ℝ} {E : ι → T × ℝ → Q}

/-- The disjoint union of the parts of height above `η i` of the ends. -/
abbrev EndDomain (T : Type*) {ι : Type*} (η : ι → ℝ) : Type _ :=
  (i : ι) × {p : T × ℝ // η i < p.2}

/-- The map of `Q` which changes the height in the `i`-th end by `f i`. -/
def changeHeight (η : ι → ℝ) (E : ι → T × ℝ → Q) (f : ι → ℝ → ℝ) : Q → Q :=
  Function.extend (fun x : EndDomain T η => E x.1 x.2.1)
    (fun x => E x.1 (x.2.1.1, f x.1 x.2.1.2)) id

/-- The value of a height change in an end. -/
theorem changeHeight_apply (f : ι → ℝ → ℝ)
    (hinj : Function.Injective fun x : EndDomain T η => E x.1 x.2.1) {i : ι} {p : T × ℝ}
    (hp : η i < p.2) : changeHeight η E f (E i p) = E i (p.1, f i p.2) :=
  hinj.extend_apply (fun x => E x.1 (x.2.1.1, f x.1 x.2.1.2)) id ⟨i, p, hp⟩

/-- Outside the ends a height change is the identity. -/
theorem changeHeight_of_notMem (f : ι → ℝ → ℝ) {q : Q}
    (hq : ∀ i p, η i < p.2 → E i p ≠ q) : changeHeight η E f q = q :=
  Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hq x.1 x.2.1 x.2.2 hx

/-- Successive height changes compose. -/
theorem changeHeight_comp {f f' : ι → ℝ → ℝ}
    (hinj : Function.Injective fun x : EndDomain T η => E x.1 x.2.1) {q : Q}
    (hf : ∀ i p, η i < p.2 → E i p = q → η i < f i p.2)
    (hff : ∀ i p, η i < p.2 → E i p = q → f' i (f i p.2) = p.2) :
    changeHeight η E f' (changeHeight η E f q) = q := by
  by_cases h : ∃ i p, η i < p.2 ∧ E i p = q
  · obtain ⟨i, p, hp, rfl⟩ := h
    rw [changeHeight_apply f hinj hp, changeHeight_apply f' hinj (p := (p.1, f i p.2))
      (hf i p hp rfl), hff i p hp rfl]
  · simp only [not_exists, not_and] at h
    rw [changeHeight_of_notMem f h, changeHeight_of_notMem f' h]

variable [TopologicalSpace T] [TopologicalSpace Q] [Finite ι]

/-- A family of height changes is jointly continuous on a set where the height functions are,
if they are the identity near the bottom of each end and the parts of height at least `c i` are
closed. -/
theorem continuousOn_changeHeight_family {P : Type*} [TopologicalSpace P] {f : P → ι → ℝ → ℝ}
    (hE : IsOpenEmbedding fun x : EndDomain T η => E x.1 x.2.1) {c : ι → ℝ} (hc : ∀ i, η i < c i)
    (hcl : ∀ i, IsClosed (E i '' {p | c i ≤ p.2}))
    (hid : ∀ s i t, η i < t → t ≤ c i → f s i t = t) {S : Set (P × Q)}
    (hf : ∀ s i p, η i < p.2 → (s, E i p) ∈ S →
      ContinuousAt (fun x : P × ℝ => f x.1 i x.2) (s, p.2))
    (hη : ∀ s i p, η i < p.2 → (s, E i p) ∈ S → η i < f s i p.2) :
    ContinuousOn (fun x : P × Q => changeHeight η E (f x.1) x.2) S := by
  rintro ⟨s, q⟩ hq
  by_cases h : ∃ i p, c i ≤ p.2 ∧ E i p = q
  · obtain ⟨i, p, hp, rfl⟩ := h
    have hp' : η i < p.2 := (hc i).trans_le hp
    refine ContinuousAt.continuousWithinAt ?_
    show ContinuousAt _ (Prod.map id (fun x : EndDomain T η => E x.1 x.2.1) (s, ⟨i, p, hp'⟩))
    rw [← (IsOpenEmbedding.id.prodMap hE).continuousAt_iff]
    have hcomp : (fun x : P × Q => changeHeight η E (f x.1) x.2) ∘
        Prod.map id (fun x : EndDomain T η => E x.1 x.2.1) =
        fun x : P × EndDomain T η => E x.2.1 (x.2.2.1.1, f x.1 x.2.1 x.2.2.1.2) :=
      funext fun x => changeHeight_apply (f x.1) hE.injective x.2.2.2
    rw [hcomp]
    refine ((IsOpenEmbedding.id.prodMap IsOpenEmbedding.sigmaMk).continuousAt_iff
      (g := fun x : P × EndDomain T η => E x.2.1 (x.2.2.1.1, f x.1 x.2.1 x.2.2.1.2))
      (x := (s, (⟨p, hp'⟩ : {p : T × ℝ // η i < p.2})))).1 ?_
    have hpq : η i < (p.1, f s i p.2).2 := hη s i p hp' hq
    have hEi : ContinuousAt (E i) (p.1, f s i p.2) := by
      have ho : IsOpen {r : T × ℝ | η i < r.2} := isOpen_lt continuous_const continuous_snd
      refine ContinuousOn.continuousAt (s := {r : T × ℝ | η i < r.2}) ?_ (ho.mem_nhds hpq)
      rw [continuousOn_iff_continuous_domRestrict]
      exact hE.continuous.comp (continuous_sigmaMk (i := i))
    refine ContinuousAt.comp (x := (s, (⟨p, hp'⟩ : {p : T × ℝ // η i < p.2})))
      (f := fun x : P × {p : T × ℝ // η i < p.2} => (x.2.1.1, f x.1 i x.2.1.2))
      hEi (ContinuousAt.prodMk ?_ ?_)
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
    · exact ContinuousAt.comp (x := (s, (⟨p, hp'⟩ : {p : T × ℝ // η i < p.2})))
        (f := fun x : P × {p : T × ℝ // η i < p.2} => (x.1, x.2.1.2))
        (hf s i p hp' hq) (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).continuousAt
  · simp only [not_exists, not_and] at h
    have hsame : ∀ s' r, (∀ i p, c i ≤ p.2 → E i p ≠ r) → changeHeight η E (f s') r = r := by
      intro s' r hr
      by_cases hr' : ∃ i p, η i < p.2 ∧ E i p = r
      · obtain ⟨i, p, hp, rfl⟩ := hr'
        rw [changeHeight_apply (f s') hE.injective hp,
          hid s' i p.2 hp (le_of_lt (lt_of_not_ge fun hge => hr i p hge rfl))]
      · simp only [not_exists, not_and] at hr'
        exact changeHeight_of_notMem (f s') hr'
    have ho : IsOpen (univ ×ˢ (⋃ i, E i '' {p | c i ≤ p.2})ᶜ : Set (P × Q)) :=
      isOpen_univ.prod (isClosed_iUnion_of_finite hcl).isOpen_compl
    have hq' : (s, q) ∈ (univ ×ˢ (⋃ i, E i '' {p | c i ≤ p.2})ᶜ : Set (P × Q)) := by
      simp only [mem_prod, mem_univ, true_and, mem_compl_iff, mem_iUnion, mem_image,
        mem_ofPred_eq, not_exists, not_and]
      exact h
    refine continuous_snd.continuousWithinAt.congr_of_eventuallyEq ?_ (hsame s q h)
    filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hq')] with r hr
    exact hsame r.1 r.2 fun i p hp he => hr.2 (mem_iUnion.2 ⟨i, p, hp, he⟩)

/-- A height change is continuous on a set where the height functions are continuous, if they are
the identity near the bottom of each end and the parts of height at least `c i` are closed. -/
theorem continuousOn_changeHeight {f : ι → ℝ → ℝ}
    (hE : IsOpenEmbedding fun x : EndDomain T η => E x.1 x.2.1) {c : ι → ℝ} (hc : ∀ i, η i < c i)
    (hcl : ∀ i, IsClosed (E i '' {p | c i ≤ p.2}))
    (hid : ∀ i t, η i < t → t ≤ c i → f i t = t) {S : Set Q}
    (hf : ∀ i p, η i < p.2 → E i p ∈ S → ContinuousAt (f i) p.2)
    (hη : ∀ i p, η i < p.2 → E i p ∈ S → η i < f i p.2) :
    ContinuousOn (changeHeight η E f) S :=
  (continuousOn_changeHeight_family (P := Unit) (f := fun _ => f) (S := Prod.snd ⁻¹' S) hE hc hcl
    (fun _ => hid) (fun u i p hp hS => ContinuousAt.comp (f := Prod.snd) (x := (u, p.2))
      (hf i p hp hS) continuous_snd.continuousAt)
    (fun _ => hη)).comp (f := fun q => ((), q)) (by fun_prop) fun _ hq => hq

end Canon

end
