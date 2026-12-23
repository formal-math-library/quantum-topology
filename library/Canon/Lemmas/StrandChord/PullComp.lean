/-
Composition of the cabling maps of chord diagrams on strands.
-/
import Canon.StrandChord.Completion

/-!
# Cabling maps compose

Lifting a chord diagram along a map of strands `f : κ → Option ι` and then along
`g : μ → Option κ` amounts to lifting it along the composite `fun c => (g c).bind f`.  Hence
`ChordAlgebra.pull R g ∘ ChordAlgebra.pull R f = ChordAlgebra.pull R (fun c => (g c).bind f)`.
-/

namespace StrandChord

namespace Diagram

variable {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype κ] [Fintype μ]

omit [DecidableEq μ] in
/-- Summing over the strands over the strands over `i` amounts to summing over the strands over
`i` for the composite map of strands. -/
theorem sum_filter_sum_filter_eq_bind {M : Type*} [AddCommMonoid M] (f : κ → Option ι)
    (g : μ → Option κ) (i : ι) (H : μ → M) :
    ∑ a ∈ Finset.univ.filter (fun a => f a = some i),
        ∑ a' ∈ Finset.univ.filter (fun a' => g a' = some a), H a' =
      ∑ a' ∈ Finset.univ.filter (fun a' => (g a').bind f = some i), H a' := by
  have key : ∀ a' : μ, (∑ a : κ, if f a = some i ∧ g a' = some a then H a' else 0) =
      if (g a').bind f = some i then H a' else 0 := by
    intro a'
    cases hg : g a' with
    | none => simp
    | some a₀ =>
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro b _ hb
        have : some a₀ ≠ some b := fun h => hb (Option.some_injective _ h).symm
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ _) h
  calc ∑ a ∈ Finset.univ.filter (fun a => f a = some i),
        ∑ a' ∈ Finset.univ.filter (fun a' => g a' = some a), H a'
      = ∑ a : κ, ∑ a' : μ, if f a = some i ∧ g a' = some a then H a' else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_filter]
        by_cases h : f a = some i
        · simp [h]
        · simp [h]
    _ = ∑ a' : μ, ∑ a : κ, if f a = some i ∧ g a' = some a then H a' else 0 := Finset.sum_comm
    _ = ∑ a' ∈ Finset.univ.filter (fun a' => (g a').bind f = some i), H a' := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun a' _ => key a')

/-- The sets of chords lying over the sets of chords lying over a single chord are the sets of
chords lying over that chord for the composite map of strands. -/
theorem sum_rawLifts_rawLifts_singleton {M : Type*} [AddCommMonoid M] (f : κ → Option ι)
    (g : μ → Option κ) {u v : ι × ℕ} (huv : u ≠ v) (F : Finset (Sym2 (μ × ℕ)) → M) :
    ∑ S ∈ rawLifts f {s(u, v)}, ∑ U ∈ rawLifts g S, F U =
      ∑ U ∈ rawLifts (fun c => (g c).bind f) {s(u, v)}, F U := by
  rw [sum_rawLifts_singleton f huv, sum_rawLifts_singleton _ huv]
  have step : ∀ a ∈ Finset.univ.filter (fun a => f a = some u.1),
      ∀ b ∈ Finset.univ.filter (fun b => f b = some v.1),
      ∑ U ∈ rawLifts g {s((a, u.2), (b, v.2))}, F U =
        ∑ a' ∈ Finset.univ.filter (fun a' => g a' = some a),
          ∑ b' ∈ Finset.univ.filter (fun b' => g b' = some b), F {s((a', u.2), (b', v.2))} := by
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    refine sum_rawLifts_singleton g (u := (a, u.2)) (v := (b, v.2)) ?_ F
    intro h
    have h1 : a = b := (Prod.mk.inj h).1
    have h2 : u.2 = v.2 := (Prod.mk.inj h).2
    have h3 : some u.1 = some v.1 := by rw [← ha.2, ← hb.2, h1]
    exact huv (Prod.ext (Option.some_injective ι h3) h2)
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => step a ha b hb))]
  have swap : ∀ a ∈ Finset.univ.filter (fun a => f a = some u.1),
      ∑ b ∈ Finset.univ.filter (fun b => f b = some v.1),
        ∑ a' ∈ Finset.univ.filter (fun a' => g a' = some a),
          ∑ b' ∈ Finset.univ.filter (fun b' => g b' = some b), F {s((a', u.2), (b', v.2))} =
      ∑ a' ∈ Finset.univ.filter (fun a' => g a' = some a),
        ∑ b' ∈ Finset.univ.filter (fun b' => (g b').bind f = some v.1),
          F {s((a', u.2), (b', v.2))} := by
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a' _
    exact sum_filter_sum_filter_eq_bind f g v.1 (fun b' => F {s((a', u.2), (b', v.2))})
  rw [Finset.sum_congr rfl swap]
  exact sum_filter_sum_filter_eq_bind f g u.1
    (fun a' => ∑ b' ∈ Finset.univ.filter (fun b' => (g b').bind f = some v.1),
      F {s((a', u.2), (b', v.2))})

/-- The sets of chords lying over the sets of chords lying over a raw chord set are the sets of
chords lying over it for the composite map of strands. -/
theorem sum_rawLifts_rawLifts {M : Type*} [AddCommMonoid M] (f : κ → Option ι)
    (g : μ → Option κ) {T : Finset (Sym2 (ι × ℕ))} (hT : ∀ c ∈ T, ¬ c.IsDiag)
    (F : Finset (Sym2 (μ × ℕ)) → M) :
    ∑ S ∈ rawLifts f T, ∑ U ∈ rawLifts g S, F U =
      ∑ U ∈ rawLifts (fun c => (g c).bind f) T, F U := by
  induction T using Finset.induction_on generalizing F with
  | empty =>
    rw [rawLifts_empty, rawLifts_empty, Finset.sum_singleton, rawLifts_empty]
  | insert c T' hc ih =>
    have hdisj : Disjoint ({c} : Finset (Sym2 (ι × ℕ))) T' := Finset.disjoint_singleton_left.mpr hc
    have hT' : ∀ d ∈ T', ¬ d.IsDiag := fun d hd => hT d (Finset.mem_insert_of_mem hd)
    have hcd : ¬ c.IsDiag := hT c (Finset.mem_insert_self c T')
    rw [Finset.insert_eq, sum_rawLifts_union f hdisj, sum_rawLifts_union _ hdisj]
    have step : ∀ S₁ ∈ rawLifts f {c}, ∑ S₂ ∈ rawLifts f T', ∑ U ∈ rawLifts g (S₁ ∪ S₂), F U =
        ∑ U₁ ∈ rawLifts g S₁, ∑ U₂ ∈ rawLifts (fun c => (g c).bind f) T', F (U₁ ∪ U₂) := by
      intro S₁ hS₁
      have inner : ∀ S₂ ∈ rawLifts f T', ∑ U ∈ rawLifts g (S₁ ∪ S₂), F U =
          ∑ U₁ ∈ rawLifts g S₁, ∑ U₂ ∈ rawLifts g S₂, F (U₁ ∪ U₂) := by
        intro S₂ hS₂
        refine sum_rawLifts_union g ?_ F
        rw [Finset.disjoint_left]
        intro d hd hd'
        refine disjoint_of_mem_rawLifts f hdisj hS₁ hd ?_
        rw [← ((mem_rawLifts f).mp hS₂).2]
        exact Finset.mem_image_of_mem _ hd'
      rw [Finset.sum_congr rfl inner, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U₁ _
      exact ih hT' (fun U₂ => F (U₁ ∪ U₂))
    rw [Finset.sum_congr rfl step]
    induction c using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hcd (Sym2.mk_isDiag_iff.mpr h)
      exact sum_rawLifts_rawLifts_singleton f g huv _

/-- Over a raw chord set, along the identity map of strands, lies only the set itself. -/
theorem rawLifts_some [Fintype ι] (T : Finset (Sym2 (ι × ℕ))) :
    rawLifts (some : ι → Option ι) T = {T} := by
  ext S
  rw [mem_rawLifts, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h2⟩
    exact Finset.image_injective map_some_id_injective h2
  · rintro rfl
    exact ⟨rfl, rfl⟩

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  [Fintype κ] [Fintype μ]

/-- Cabling along `f` and then along `g` is cabling along the composite map of strands. -/
theorem pull_comp (f : κ → Option ι) (g : μ → Option κ) :
    (pull R g).comp (pull R f) = pull R (fun c => (g c).bind f) := by
  apply algHom_ext
  intro D
  rw [AlgHom.comp_apply, pull_of, pull_of, sum_map_lifts, sum_map_lifts, map_sum,
    ← sum_rawLifts_rawLifts f g D.not_isDiag]
  apply Finset.sum_congr rfl
  intro S hS
  rw [pull_of, sum_map_lifts]
  exact sum_rawLifts_chords_ofRaw g (isValid_of_mem_rawLifts f D.isValid_chords hS) _

/-- Cabling along `f` and then along `g`, applied to an element. -/
theorem pull_pull (f : κ → Option ι) (g : μ → Option κ) (x : ChordAlgebra R ι) :
    pull R g (pull R f x) = pull R (fun c => (g c).bind f) x :=
  DFunLike.congr_fun (pull_comp R f g) x

/-- Cabling along the identity map of strands is the identity. -/
theorem pull_some [Fintype ι] : pull R (some : ι → Option ι) = AlgHom.id R (ChordAlgebra R ι) := by
  apply algHom_ext
  intro D
  rw [pull_of, sum_map_lifts, rawLifts_some, Finset.sum_singleton, ofRaw_chords]
  rfl

end ChordAlgebra

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  [Fintype κ] [Fintype μ]

/-- The terms of the image of a formal sum under a cabling map. -/
theorem component_pull (f : κ → Option ι) (d : ℕ) (x : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) d (pull R f x) =
      ChordAlgebra.pull R f (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) :=
  GradedCompletion.component_map _ _ d x

/-- On the completed algebras, cabling along `f` and then along `g` is cabling along the
composite map of strands. -/
theorem pull_pull (f : κ → Option ι) (g : μ → Option κ) (x : CompletedChordAlgebra R ι) :
    pull R g (pull R f x) = pull R (fun c => (g c).bind f) x := by
  apply GradedCompletion.ext
  intro d
  rw [component_pull, component_pull, component_pull, ChordAlgebra.pull_pull]

/-- On the completed algebras, cabling along the identity map of strands is the identity. -/
theorem pull_some [Fintype ι] (x : CompletedChordAlgebra R ι) :
    pull R (some : ι → Option ι) x = x := by
  apply GradedCompletion.ext
  intro d
  rw [component_pull, ChordAlgebra.pull_some]
  rfl

/-- Permuting the strands by `τ` and then by `σ` is permuting them by `σ * τ`. -/
theorem permute_permute [Fintype ι] (σ τ : Equiv.Perm ι) (x : CompletedChordAlgebra R ι) :
    permute R σ (permute R τ x) = permute R (σ * τ) x :=
  pull_pull R _ _ x

/-- The identity permutation of the strands acts as the identity. -/
theorem permute_one [Fintype ι] (x : CompletedChordAlgebra R ι) : permute R 1 x = x :=
  pull_some R x

/-- Deleting a strand that was inserted without end points gives back the element. -/
theorem delete_addStrand {n : ℕ} (i : Fin (n + 1)) (x : CompletedChordAlgebra R (Fin n)) :
    delete R i (addStrand R i x) = x := by
  unfold delete addStrand
  rw [pull_pull]
  have h : (fun c : Fin n => (some (i.succAbove c)).bind (Fin.insertNth i none fun a => some a)) =
      some := by
    funext c
    exact Fin.insertNth_apply_succAbove (α := fun _ => Option (Fin n)) i none (fun a => some a) c
  rw [h, pull_some]

/-- Deleting the first copy of a doubled strand gives back the element. -/
theorem delete_castSucc_double {n : ℕ} (i : Fin n) (x : CompletedChordAlgebra R (Fin n)) :
    delete R i.castSucc (double R i x) = x := by
  unfold delete double
  rw [pull_pull]
  have h : (fun c : Fin n => (some (i.castSucc.succAbove c)).bind fun a => some (i.predAbove a)) =
      some := by
    funext c
    exact congrArg some (Fin.predAbove_succAbove i c)
  rw [h, pull_some]

/-- Deleting the second copy of a doubled strand gives back the element. -/
theorem delete_succ_double {n : ℕ} (i : Fin n) (x : CompletedChordAlgebra R (Fin n)) :
    delete R i.succ (double R i x) = x := by
  unfold delete double
  rw [pull_pull]
  have h : (fun c : Fin n => (some (i.succ.succAbove c)).bind fun a => some (i.predAbove a)) =
      some := by
    funext c
    refine congrArg some ?_
    rcases le_or_gt c i with hc | hc
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hc),
        Fin.predAbove_castSucc_of_le _ _ hc]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hc),
        Fin.predAbove_succ_of_le _ _ hc.le]
  rw [h, pull_some]

end CompletedChordAlgebra

end StrandChord
