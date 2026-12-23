/-
The graph of simple axes is seventeen-hyperbolic when boundary chains have axes.
-/
import Canon.Combinatorics.SimpleGraph.Hyperbolic
import Canon.Lemmas.FareySet.Unicorn.Retraction
import Canon.Lemmas.Surface.CurveGraph.ChainAxis

/-!
# Hyperbolicity of the graph of simple axes

Send an arc to the class of the axis of one of its boundary chains. It is equal or adjacent to
every class avoided by the arc. Two compatible arcs either have a chain with an axis together, or
each has, with one further arc, the chain already chosen; in both cases their images have distance
at most two. Unicorn paths then make the graph seventeen-hyperbolic.

* `Surface.IsModularSurfaceGroup.axisGraph_isCentredHyperbolic`.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular

namespace Surface

variable {Γ : Subgroup SL(2, ℤ)}

/-- Two vertices equal or adjacent to a third have distance at most two. -/
theorem edist_le_two_of_common {V : Type*} {G : SimpleGraph V} {u v c : V}
    (hu : u = c ∨ G.Adj u c) (hv : v = c ∨ G.Adj v c) : G.edist u v ≤ 2 := by
  have h1 : ∀ w, w = c ∨ G.Adj w c → G.edist w c ≤ 1 := by
    rintro w (rfl | h)
    · simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.2 h).le
  refine SimpleGraph.edist_triangle.trans ((add_le_add (h1 u hu) ?_).trans_eq one_add_one_eq_two)
  rw [SimpleGraph.edist_comm]
  exact h1 v hv

/-- The graph of simple axes of a surface group is seventeen-hyperbolic, given that every arc has
a boundary chain with an axis and that two compatible arcs have one together, unless a third arc
can be put into the chains of both. -/
theorem IsModularSurfaceGroup.axisGraph_isCentredHyperbolic (hΓ : IsModularSurfaceGroup Γ)
    (hsingle : ∀ a : ArcOrbit Cusp (deckGroup Γ), ∃ (z : ℤ → Cusp) (γ : SL(2, ℤ)) (m : ℤ),
      IsBoundaryChain {a} z ∧ γ ∈ Γ ∧ 2 < |γ 0 0 + γ 1 1| ∧ m ≠ 0 ∧ ∀ i, z (i + m) = γ • z i)
    (hpair : ∀ a b : ArcOrbit Cusp (deckGroup Γ), ArcOrbit.Compatible a b →
      (∃ (z : ℤ → Cusp) (γ : SL(2, ℤ)) (m : ℤ),
        IsBoundaryChain {a, b} z ∧ γ ∈ Γ ∧ 2 < |γ 0 0 + γ 1 1| ∧ m ≠ 0 ∧
          ∀ i, z (i + m) = γ • z i) ∨
      ∀ z w, IsBoundaryChain {a} z → IsBoundaryChain {b} w →
        ∃ e, ArcOrbit.Compatible a e ∧ ArcOrbit.Compatible b e ∧
          IsBoundaryChain {a, e} z ∧ IsBoundaryChain {b, e} w) :
    (axisGraph Γ).IsCentredHyperbolic (17 : ℝ) := by
  have := hΓ.isFareyAction
  obtain ⟨q₀, -⟩ := exists_arcAvoids_all (S := (∅ : Set (AxisClass Γ))) (s := (infty, ofRat 0)) hΓ
    Development.infty_ne_ofRat_zero fun c hc => hc.elim
  have : Nonempty (ArcOrbit Cusp (deckGroup Γ)) := ⟨q₀⟩
  choose z γ m hz hγ htr hm hshift using hsingle
  have hfam : ∀ {a b : ArcOrbit Cusp (deckGroup Γ)}, ArcOrbit.Compatible a b →
      ∀ x ∈ ({a, b} : Set (ArcOrbit Cusp (deckGroup Γ))),
      ∀ y ∈ ({a, b} : Set (ArcOrbit Cusp (deckGroup Γ))), ArcOrbit.Compatible x y := by
    rintro a b h x (rfl | rfl) y (rfl | rfl)
    exacts [ArcOrbit.compatible_self _, h, h.symm, ArcOrbit.compatible_self _]
  -- the class of an arc
  choose r hr hr' hret using fun a => exists_axisClass_of_chain (A := {a}) (htr a) (hm a)
    (hshift a) (by rintro _ rfl _ rfl; exact ArcOrbit.compatible_self _) (hz a) (hγ a)
  simp only [Set.mem_singleton_iff, forall_eq] at hr' hret
  -- with a further arc the class is avoided by both
  have hboth : ∀ a e, ArcOrbit.Compatible a e → IsBoundaryChain {a, e} (z a) →
      ArcAvoids e (r a) := fun a e hae hze => by
    obtain ⟨c, hc, hav, -⟩ :=
      exists_axisClass_of_chain (htr a) (hm a) (hshift a) (hfam hae) hze (hγ a)
    obtain ⟨h, rfl⟩ := hc
    obtain ⟨h', e'⟩ := hr a
    exact e' ▸ hav e (by simp)
  have hlip : ∀ a b, ArcOrbit.Compatible a b → (axisGraph Γ).edist (r a) (r b) ≤ 2 := by
    intro a b hab
    rcases hpair a b hab with ⟨w, δ, k, hw, hδ, hδtr, hk, hws⟩ | hex
    · obtain ⟨c, -, hav, -⟩ := exists_axisClass_of_chain hδtr hk hws (hfam hab) hw hδ
      exact edist_le_two_of_common (hret a c (hav a (by simp))) (hret b c (hav b (by simp)))
    · obtain ⟨e, hae, hbe, hza, hzb⟩ := hex _ _ (hz a) (hz b)
      have near : ∀ d, ArcAvoids e d → d = r e ∨ (axisGraph Γ).Adj d (r e) := fun d hd =>
        (hret e d hd).imp Eq.symm fun h => h.symm
      exact edist_le_two_of_common (near _ (hboth a e hae hza)) (near _ (hboth b e hbe hzb))
  have hfin : ∀ s t : Cusp × Cusp, IsSimplePair (deckGroup Γ) s(s.1, s.2) →
      IsSimplePair (deckGroup Γ) s(t.1, t.2) → {g : deckGroup Γ | Cr s (g • t)}.Finite :=
    fun s t _ _ => hΓ.finite_cr_smul s t
  have hconn := FareySet.connected_of_arc_retraction (avoids := ArcAvoids) (modularPlacement Γ)
    isInnerPair_cusp hfin hlip hret (exists_arcAvoids hΓ)
  refine ⟨hconn, fun x y w p q s hp hq hs => ?_⟩
  obtain ⟨c, ⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩, ⟨t, ht, hct⟩⟩ :=
    FareySet.exists_centre_le_seventeen (modularPlacement Γ) isInnerPair_cusp hfin hlip hret
      (exists_arcAvoids hΓ)
      (fun a b c ha hb f hf => arcAvoids_of_mem_unicornSet (modularPlacement Γ) ha hb hf)
      (fun c d h => exists_arcAvoids_of_adj hΓ h) p s.reverse q hp
      (by rw [SimpleGraph.Walk.length_reverse, hs, SimpleGraph.dist_comm]) hq
  refine ⟨c, ⟨u, hu, by exact_mod_cast hcu⟩, ⟨t, ht, by exact_mod_cast hct⟩,
    ⟨v, ?_, by exact_mod_cast hcv⟩⟩
  simpa using hv

end Surface
