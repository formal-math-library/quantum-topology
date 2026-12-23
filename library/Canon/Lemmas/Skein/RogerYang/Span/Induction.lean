/-
The skein module of arcs and links is spanned by links with straight ends at distinct punctures.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.RogerYang.Span.Straighten

/-!
# Spanning by links with simple ends

The classes of the links with straight ends span the skein module, by straightening.  If the
class of a straight link with two ends at one puncture is a combination of classes of links with
fewer arcs, induction on the number of arcs shows that the straight links with at most one end at
every puncture span.

## Main definitions

* `Skein.RogerYang.Span.HasSimpleEnds a`: at most one end of the arcs lies at each puncture.

## Main statements

* `Skein.RogerYang.Span.eq_top_of_mk_mem`: a submodule with all classes of links is everything.
* `Skein.RogerYang.Span.span_simpleEnds_eq_top`: the induction on the number of arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Span

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- At most one end of the arcs lies at each puncture. -/
def HasSimpleEnds {m : ℕ} (a : Fin m → ℝ × ℝ → Sbar × ℝ) : Prop :=
  Function.Injective fun q : Fin m × Bool => endPoint (a q.1) q.2

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- With simple ends every arc joins two different punctures. -/
theorem HasSimpleEnds.ne {m : ℕ} {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : HasSimpleEnds a)
    (j : Fin m) : (a j (0, 0)).1 ≠ (a j (1, 0)).1 := by
  intro e
  have := @h (j, false) (j, true) (by simpa [endPoint, endFlip] using e)
  simp at this

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R] {s : Rˣ} {u : V → Rˣ}

/-- A submodule which contains the class of every link is the whole skein module. -/
theorem eq_top_of_mk_mem {N : Submodule R (SkeinModule o R s u)}
    (h : ∀ L : Link V, SkeinModule.mk o R s u L ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction f using Finsupp.induction_linear with
  | zero => exact N.zero_mem
  | add f g hf hg => exact N.add_mem hf hg
  | single q r =>
    induction q using Quot.ind with
    | mk L =>
      exact (congrArg (fun g => (Submodule.Quotient.mk g : SkeinModule o R s u) ∈ N)
        (Finsupp.smul_single_one (LinkClass.mk L) r)).mp (N.smul_mem r (h L))

/-- Isotopic links have one class in the skein module. -/
theorem mk_eq_of_linkClass_eq {L L' : Link V} (h : LinkClass.mk L = LinkClass.mk L') :
    SkeinModule.mk o R s u L = SkeinModule.mk o R s u L' :=
  congrArg (fun q => (Submodule.Quotient.mk (Finsupp.single q (1 : R)) : SkeinModule o R s u)) h

/-- The classes of the links with straight ends in the given charts and at most one end at every
puncture. -/
def simpleEndsSet (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ)
    (u : V → Rˣ) (χ : Sbar → OpenPartialHomeomorph Sbar ℂ) : Set (SkeinModule o R s u) :=
  {x | ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
    (h : IsLinkParam V c a), (∀ j e, HasStraightEnd χ a j e) ∧ HasSimpleEnds a ∧
      x = SkeinModule.mk o R s u (linkOf h)}

/-- The classes of the links with fewer than `k` arcs. -/
def fewerArcsSet (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ)
    (u : V → Rˣ) (k : ℕ) : Set (SkeinModule o R s u) :=
  {x | ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
    (h : IsLinkParam V c a), m < k ∧ x = SkeinModule.mk o R s u (linkOf h)}

/-- **Induction on the number of arcs.**  If a straight link with two ends at one puncture is a
combination of links with fewer arcs, the straight links with simple ends span. -/
theorem span_simpleEnds_eq_top {χ : Sbar → OpenPartialHomeomorph Sbar ℂ}
    (hχ : ∀ v ∈ V, IsEndChart V (χ v) v)
    (hmerge : ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
      (h : IsLinkParam V c a), (∀ j e, HasStraightEnd χ a j e) → ¬ HasSimpleEnds a →
      SkeinModule.mk o R s u (linkOf h) ∈ Submodule.span R (fewerArcsSet o R s u m)) :
    Submodule.span R (simpleEndsSet o R s u χ) = ⊤ := by
  refine eq_top_of_mk_mem fun L => ?_
  obtain ⟨n, m, c, a, h, e⟩ := L.2
  rw [show L = linkOf h from Subtype.ext e]
  clear e L
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    obtain ⟨a', h', hmk, -, hst⟩ := exists_forall_hasStraightEnd h hχ
    rw [← mk_eq_of_linkClass_eq hmk]
    by_cases hs : HasSimpleEnds a'
    · exact Submodule.subset_span ⟨n, m, c, a', h', hst, hs, rfl⟩
    · refine Submodule.span_le.2 ?_ (hmerge n m c a' h' hst hs)
      rintro _ ⟨n', m', c', a'', h'', hlt, rfl⟩
      exact ih m' hlt n' c' a'' h''

end Skein.RogerYang.Span
