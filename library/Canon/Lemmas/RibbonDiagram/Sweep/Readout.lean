import Canon.Lemmas.RibbonDiagram.Sweep.Code
import Mathlib.Algebra.BigOperators.Fin

/-!
# The read-out as a sum over lists of corners

The read-out of the label model is the sum, over the lists of corners, of the product of the
weights of the corners, counted as many times as the list occurs with all labels `false`.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

variable {R : Type*} [CommRing R]

/-- A list of length `n` is the list of the values of a function on `Fin n`. -/
theorem exists_ofFn_eq_of_length {α : Type*} {n : ℕ} (l : List α) (hl : l.length = n) :
    ∃ f : Fin n → α, List.ofFn f = l := by
  subst hl
  exact ⟨l.get, List.ofFn_get l⟩

/-- The weight of the list of corners `List.ofFn f` is the product of the weights `wt c (f c)`
over the crossings `c`. -/
theorem histWeight_ofFn (wt : ℕ → ZMod 4 → R) {n : ℕ} (f : Fin n → ZMod 4) :
    histWeight wt (List.ofFn f) = ∏ c : Fin n, wt c (f c) := by
  have h : ((List.ofFn f).zipIdx.map fun x => wt x.2 x.1) =
      List.ofFn fun c : Fin n => wt c (f c) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  rw [histWeight, h, List.prod_ofFn]

/-- The sum of a function of the corners over the histories of a list with a given labelling,
all lists of corners having the length `n`, is a sum over the functions on `Fin n`: a list of
corners counts as many times as it occurs with this labelling. -/
theorem sum_map_filter_eq_sum_count (g : List (ZMod 4) → R) (l : List Bool) {n : ℕ}
    (st : List LabelHist) (hn : ∀ h ∈ st, h.2.length = n) :
    ((st.filter fun x => x.1 = l).map fun x => g x.2).sum =
      ∑ f : Fin n → ZMod 4, (st.count (l, List.ofFn f) : R) * g (List.ofFn f) := by
  induction st with
  | nil => simp
  | cons h st ih =>
    have ih' := ih fun x hx => hn x (List.mem_cons_of_mem _ hx)
    obtain ⟨f₀, hf₀⟩ := exists_ofFn_eq_of_length h.2 (hn h List.mem_cons_self)
    by_cases hl : h.1 = l
    · have hh : h = (l, List.ofFn f₀) := Prod.ext hl hf₀.symm
      have key : ∀ f : Fin n → ZMod 4,
          (((h :: st).count (l, List.ofFn f) : ℕ) : R) * g (List.ofFn f) =
            (st.count (l, List.ofFn f) : R) * g (List.ofFn f) +
              if f = f₀ then g (List.ofFn f₀) else 0 := by
        intro f
        by_cases hf : f = f₀
        · subst hf
          simp [hh, add_mul]
        · have : ¬ (l, List.ofFn f₀) = (l, List.ofFn f) := fun h' =>
            hf (List.ofFn_injective (Prod.mk.inj h').2).symm
          simp [hh, hf, this]
      simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← ih', List.filter_cons_of_pos (by simpa using hl), List.map_cons, List.sum_cons, hf₀,
        add_comm]
    · have key : ∀ f : Fin n → ZMod 4, (h :: st).count (l, List.ofFn f) =
          st.count (l, List.ofFn f) := by
        intro f
        rw [List.count_cons_of_ne]
        intro h'
        exact hl (by rw [h'])
      simp only [key]
      rw [← ih', List.filter_cons_of_neg (by simpa using hl)]

/-- The read-out is a sum over the lists of corners: a list counts as many times as it occurs
with all labels `false`. -/
theorem readout_eq_sum (wt : ℕ → ZMod 4 → R) (es : List (SweepEvent C)) (t q n : ℕ)
    (hn : ∀ h ∈ labelRun (es.drop t) (labelCut q (labelRun (es.take t) [([true], [])])),
      h.2.length = n) :
    readout wt es t q = ∑ f : Fin n → ZMod 4,
      ((labelRun (es.drop t) (labelCut q (labelRun (es.take t) [([true], [])]))).count
        ([false, false, false], List.ofFn f) : R) * ∏ c : Fin n, wt c (f c) := by
  rw [readout, sum_map_filter_eq_sum_count (histWeight wt) [false, false, false] _ hn]
  exact Finset.sum_congr rfl fun f _ => by rw [histWeight_ofFn]

end RibbonDiagramB
