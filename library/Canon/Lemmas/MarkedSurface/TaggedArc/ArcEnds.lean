/-
The end points of arcs through their pairs of cusps.
-/
import Canon.Lemmas.FareySet.ArcSystem
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcDictionary

/-!
# End points of arcs and orbits of cusps

Under the cusps of a universal cover of `S \ M` lie the marked points, one for each orbit of
cusps, and the end points of an arc lie under the end points of its orbit of pairs of cusps.

## Main definitions and results

* `MarkedSurface.markedPoint`: the marked point under an orbit of cusps; `markedPoint_injective`,
  `exists_markedPoint_eq`.
* `MarkedSurface.ends_eq_image_markedPoint`: the end points of an arc.
-/

open Filter Topology Set
open scoped Manifold unitInterval

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) 1 S]
  {M : Finset S} {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  (T : FareySet.IdealTriangulation G p cusp ι)

/-- The marked point under an orbit of cusps. -/
noncomputable def markedPoint : FareySet.CuspOrbit C G → S :=
  Quotient.lift (T.cuspPoint M.finite_toSet) fun c d h => by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff |>.mp h
    exact T.cuspPoint_smul _ g d

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] in
/-- The marked point under the orbit of a cusp is the point under the cusp. -/
theorem markedPoint_mk (c : C) :
    markedPoint T (FareySet.CuspOrbit.mk c) = T.cuspPoint M.finite_toSet c :=
  rfl

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- Different orbits of cusps lie over different marked points. -/
theorem markedPoint_injective : Function.Injective (markedPoint T) := by
  obtain ⟨n, T₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts T
  intro q r h
  induction q using Quotient.inductionOn with
  | _ c =>
    induction r using Quotient.inductionOn with
    | _ d =>
      exact FareySet.CuspOrbit.mk_eq_mk_iff.2
        (T.exists_smul_eq_of_cuspPoint_eq M.finite_toSet hπ hL h)

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- Every marked point lies under a cusp. -/
theorem exists_markedPoint_eq {m : S} (hm : m ∈ M) : ∃ q, markedPoint T q = m := by
  obtain ⟨n, T₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts T
  obtain ⟨c, hc⟩ := T.exists_cuspPoint_eq M.finite_toSet hπ hL hm
  exact ⟨FareySet.CuspOrbit.mk c, hc⟩

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- The marked points on a curve with pair of cusps `{a, b}` are under `a` and `b`. -/
theorem HasCuspPair.inter_marked {X : Set S} {a b : C} (h : HasCuspPair p cusp X s(a, b)) :
    X ∩ ↑M = {T.cuspPoint M.finite_toSet a, T.cuspPoint M.finite_toSet b} := by
  obtain ⟨γ, hγ, rfl, h0, h1, -, hint, u, a', b', hu, hab⟩ := h
  obtain ⟨e0, e1⟩ := T.cuspPoint_eq_of_isLiftedArc M.finite_toSet hγ hu
  have : range γ ∩ ↑M = {γ 0, γ 1} := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, hx⟩
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact (hint t (fun e => hne.1 (e ▸ rfl)) fun e => hne.2 (e ▸ rfl)).1 hx
    · rintro (rfl | rfl)
      exacts [⟨mem_range_self _, h0⟩, ⟨mem_range_self _, h1⟩]
  rw [this, ← e0, ← e1]
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact pair_comm _ _

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- **The end points of an arc lie under the end points of its orbit.** -/
theorem ends_eq_image_markedPoint (a : Arc (𝓡∂ 2) M) :
    a.ends = markedPoint T '' (arcOrbit T a).ends := by
  have := T.isFareyAction
  obtain ⟨⟨X, hX⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨s, hs, -, -⟩ := exists_hasCuspPair_of_isSimpleArcCurve T hX
  induction s using Sym2.ind with
  | _ x y =>
    obtain ⟨hi, hsim, e⟩ := arcOrbit_eq_mk T (a := Arc.mk X hX) ⟨hX, rfl⟩ hs
    change X ∩ ↑M = markedPoint T '' (arcOrbit T (Arc.mk X hX)).ends
    rw [e, FareySet.ArcOrbit.ends_mk, image_pair, markedPoint_mk, markedPoint_mk,
      hs.inter_marked T]

end MarkedSurface
