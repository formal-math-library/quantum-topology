/-
An invariant of ribbon diagrams that survives the erasure of a mark is constant along smooth
families, once it is constant along the families without annuli.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.DiagramFamily
import Canon.Lemmas.RibbonGraph.TangleBridge.Tangle

/-!
# Constancy along families, by induction on the number of annuli

Let `ev` be a function of ribbon diagrams. Suppose that `ev` is constant along every smooth
family of diagrams without annuli over an open interval, and that every family with an annulus
can be cut near each of its times: near the time there is a family with fewer annuli whose
diagrams have the same values of `ev`. Then `ev` is constant along every smooth family over an
open interval.

* `IsPreconnected.exists_forall_mem_of_eventually_mem`: the chain lemma. Sets of values with at
  most one element each, over a preconnected set of times, which locally have a common element,
  have a common element.
* `RibbonGraphB.Diagram.Family.apply_eq_of_forall_cut`: the induction on the number of annuli.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

/-- **Chain lemma.** Let `S t` be a set of values attached to every point `t` of a preconnected
set `s`, with at most one element for every `t ∈ s`. If every point of `s` has a neighbourhood
in `s` on which one value belongs to all the sets `S t`, then one value belongs to `S t` for all
`t ∈ s` at once. -/
theorem IsPreconnected.exists_forall_mem_of_eventually_mem {T X : Type*} [TopologicalSpace T]
    {s : Set T} (hs : IsPreconnected s) (hne : s.Nonempty) {S : T → Set X}
    (hsub : ∀ t ∈ s, (S t).Subsingleton)
    (hloc : ∀ t₀ ∈ s, ∃ v, ∀ᶠ t in 𝓝[s] t₀, v ∈ S t) : ∃ v, ∀ t ∈ s, v ∈ S t := by
  obtain ⟨t₁, ht₁⟩ := hne
  obtain ⟨v, hv⟩ := hloc t₁ ht₁
  have hv₁ : v ∈ S t₁ := hv.self_of_nhdsWithin ht₁
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  have hev : ∀ (t : s) (w : X), (∀ᶠ x in 𝓝[s] (t : T), w ∈ S x) →
      ∀ᶠ t' : s in 𝓝 t, w ∈ S t' := by
    intro t w hw
    rw [← map_nhds_subtype_val t] at hw
    exact hw
  -- the points of `s` at which `v` is a value form a set that is open and closed in `s`
  have hclopen : IsClopen {t : s | v ∈ S t} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨w, hw⟩ := hloc t t.2
      have hwt : w ∈ S t := hw.self_of_nhdsWithin t.2
      filter_upwards [hev t w hw] with t' ht' hvt'
      exact ht (hsub t' t'.2 ht' hvt' ▸ hwt)
    · rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨w, hw⟩ := hloc t t.2
      have hwt : w ∈ S t := hw.self_of_nhdsWithin t.2
      obtain rfl : w = v := hsub t t.2 hwt ht
      exact hev t w hw
  have huniv : {t : s | v ∈ S t} = univ := hclopen.eq_univ ⟨⟨t₁, ht₁⟩, hv₁⟩
  exact ⟨v, fun t ht => (huniv ▸ mem_univ (⟨t, ht⟩ : s) : (⟨t, ht⟩ : s) ∈ {t : s | v ∈ S t})⟩

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A ribbon graph without annuli in the count has no annular ribbon. -/
theorem annular_eq_false_of_numCircles_eq_zero {Γ : RibbonGraphB} (h : Γ.numCircles = 0)
    (r : Fin Γ.ribbons) : Γ.annular r = false := by
  by_contra hr
  have hr' : Γ.annular r = true := by simpa using hr
  have : IsEmpty {r : Fin Γ.ribbons // Γ.annular r = true} := Fintype.card_eq_zero_iff.1 h
  exact this.false ⟨r, hr'⟩

namespace Diagram

variable {A B : Boundary C}

/-- **Constancy along families, by induction on the number of annuli.** Let `ev` be a function
of ribbon diagrams with bottom `A` and top `B` such that

* `ev` is constant along every smooth family of diagrams without annuli over an open interval;
* for every smooth family `F` over an open set with an annulus and every time `t₀` of it,
  there are a smaller open interval around `t₀` and a family `G` over it with fewer annuli,
  whose diagram at each time has the same value of `ev` as the diagram of `F`.

Then `ev` is constant along every smooth family over an open interval. -/
theorem Family.apply_eq_of_forall_cut {X : Type*} (ev : Diagram A B → X)
    (h0 : ∀ (I : Set ℝ) (F : Family A B I), IsOpen I → I.OrdConnected →
      (∀ r, F.graph.annular r = false) →
        ∀ (t t' : ℝ) (ht : t ∈ I) (ht' : t' ∈ I), ev (F.diagram t ht) = ev (F.diagram t' ht'))
    (hcut : ∀ (I : Set ℝ) (F : Family A B I), IsOpen I → ∀ t₀ ∈ I,
      0 < F.graph.numCircles →
      ∃ ε > 0, ∃ hε : Ioo (t₀ - ε) (t₀ + ε) ⊆ I, ∃ G : Family A B (Ioo (t₀ - ε) (t₀ + ε)),
        G.graph.numCircles < F.graph.numCircles ∧
          ∀ (t : ℝ) (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)),
            ev (G.diagram t ht) = ev (F.diagram t (hε ht)))
    {I : Set ℝ} (F : Family A B I) (hI : IsOpen I) (hc : I.OrdConnected)
    {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) : ev (F.diagram t ht) = ev (F.diagram t' ht') := by
  induction hn : F.graph.numCircles using Nat.strong_induction_on generalizing I t t' with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · exact h0 I F hI hc (annular_eq_false_of_numCircles_eq_zero (hn.trans h)) t t' ht ht'
    · -- the values along the family, as sets with one element
      set S : ℝ → Set X := fun u => {v | ∃ hu : u ∈ I, v = ev (F.diagram u hu)} with hS
      have hsub : ∀ u ∈ I, (S u).Subsingleton := by
        rintro u - v ⟨hu, rfl⟩ w ⟨-, rfl⟩
        rfl
      have hloc : ∀ t₀ ∈ I, ∃ v, ∀ᶠ u in 𝓝[I] t₀, v ∈ S u := by
        intro t₀ ht₀
        obtain ⟨ε, hε, hεI, G, hG, hev⟩ := hcut I F hI t₀ ht₀ (hn ▸ h)
        have ht₀' : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
        refine ⟨ev (F.diagram t₀ ht₀), ?_⟩
        have hmem : Ioo (t₀ - ε) (t₀ + ε) ∈ 𝓝[I] t₀ :=
          mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht₀'.1 ht₀'.2)
        filter_upwards [hmem] with u hu
        refine ⟨hεI hu, ?_⟩
        rw [← hev u hu, ← hev t₀ ht₀']
        exact ih G.graph.numCircles (hn ▸ hG) G isOpen_Ioo ordConnected_Ioo ht₀' hu rfl
      obtain ⟨v, hv⟩ := hc.isPreconnected.exists_forall_mem_of_eventually_mem ⟨t, ht⟩ hsub hloc
      obtain ⟨_, h1⟩ := hv t ht
      obtain ⟨_, h2⟩ := hv t' ht'
      exact h1.symm.trans h2

end Diagram

end RibbonGraphB
