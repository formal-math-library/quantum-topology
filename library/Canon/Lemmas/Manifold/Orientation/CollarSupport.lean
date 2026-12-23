/-
A local diffeomorphism which moves only points of the lower part of a collar preserves
orientation.
-/
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Maps supported in the lower part of a collar preserve orientation

Let `c : [0, ∞) × C → X` be a continuous injective map into an oriented manifold, with `C`
compact, and let `e` be a local diffeomorphism of `X` which fixes every point outside the part
`c ([0, r] × C)` of the image of `c`.  Then `e` preserves orientation: it does so where it is
the identity, the set of points where it does is open and closed, and every point `c (t, x)` is
joined inside the image of `c` to the point `c (r + 1, x)`, where `e` is the identity.

The same argument along the collar lines shows that a local diffeomorphism `[0, ∞) × S → X`
which preserves orientation at the points of the end `{0} × S` preserves orientation everywhere.

## Main results

* `Manifold.Orientation.preserves_of_eq_id_off_collar`: the statement above.
* `Manifold.Orientation.preserves_of_preservesAt_zero`: a collar which preserves orientation
  along its end preserves orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [T2Space X]
  {C : Type*} [TopologicalSpace C] [CompactSpace C]

/-- **A local diffeomorphism supported in the lower part of a collar preserves orientation.**
If `c : [0, ∞) × C → X` is continuous and injective, `C` is compact, and the local
diffeomorphism `e` of `X` fixes every point outside `c ([0, r] × C)`, then `e` preserves every
orientation of `X`. -/
theorem Orientation.preserves_of_eq_id_off_collar (o : Orientation I X) {n : WithTop ℕ∞}
    (hn : 1 ≤ n) {e : X → X} (he : IsLocalDiffeomorph I I n e)
    {c : EuclideanHalfSpace 1 × C → X} (hc : Continuous c) (hinj : Injective c) {r : ℝ}
    (hoff : ∀ y, y ∉ c '' {q | halfLineCoord q.1 ≤ r} → e y = y) : o.Preserves o e := by
  have hKc : IsClosed (c '' {q | halfLineCoord q.1 ≤ r}) := by
    have hset : {q : EuclideanHalfSpace 1 × C | halfLineCoord q.1 ≤ r} =
        {p : EuclideanHalfSpace 1 | halfLineCoord p ≤ r} ×ˢ (univ : Set C) := by
      ext q
      simp
    rw [hset]
    exact (((isCompact_halfLineCoord_le r).prod isCompact_univ).image hc).isClosed
  have hopen : IsOpen {x | o.PreservesAt o e x} :=
    isOpen_iff_eventually.2 fun x hx => hx.eventually ((he x).contMDiffAt.of_le hn)
  have hclosed : IsClosed {x | o.PreservesAt o e x} :=
    isClosed_of_closure_subset fun x hx =>
      Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt hn (he x) hx
  have hid : ∀ y, y ∉ c '' {q | halfLineCoord q.1 ≤ r} → o.PreservesAt o e y := fun y hy =>
    (o.preservesAt_id y).congr_of_eventuallyEq (by
      filter_upwards [hKc.isOpen_compl.mem_nhds hy] with z hz using (hoff z hz).symm)
  intro y
  by_cases hy : y ∈ c '' {q | halfLineCoord q.1 ≤ r}
  · obtain ⟨q, hq, rfl⟩ := hy
    have hq : halfLineCoord q.1 ≤ r := hq
    have hr : 0 ≤ r := (halfLineCoord_nonneg q.1).trans hq
    have hγ : Continuous fun s : ℝ => c (halfLineMk s, q.2) :=
      hc.comp (continuous_halfLineMk.prodMk continuous_const)
    have hz : c (halfLineMk (r + 1), q.2) ∉ c '' {q | halfLineCoord q.1 ≤ r} := by
      rintro ⟨q', hq', h⟩
      rw [hinj h] at hq'
      have h1 : halfLineCoord (halfLineMk (r + 1)) = r + 1 :=
        halfLineCoord_mk_of_nonneg (by linarith)
      have h2 : r + 1 ≤ r := h1 ▸ hq'
      linarith
    have hconn : IsPreconnected
        ((fun s : ℝ => c (halfLineMk s, q.2)) '' Icc (halfLineCoord q.1) (r + 1)) :=
      isPreconnected_Icc.image _ hγ.continuousOn
    have hmem : c q ∈ connectedComponent (c (halfLineMk (r + 1), q.2)) :=
      hconn.subset_connectedComponent ⟨r + 1, ⟨by linarith, le_rfl⟩, rfl⟩
        ⟨halfLineCoord q.1, ⟨le_rfl, by linarith⟩, by simp⟩
    exact IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ (hid _ hz) hmem
  · exact hid y hy

section Collar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J 1 S]

omit [T2Space X] [FiniteDimensional ℝ E] in
/-- **A collar which preserves orientation along its end preserves orientation.**  If the local
diffeomorphism `c : [0, ∞) × S → X` preserves orientation at the points `(0, s)`, then it
preserves orientation: the set of points where it does is open and closed, and every point
`(t, s)` is joined to `(0, s)` by a segment. -/
theorem Orientation.preserves_of_preservesAt_zero
    {oP : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × S)} {oX : Orientation I X}
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {c : EuclideanHalfSpace 1 × S → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I n c)
    (h0 : ∀ s, oP.PreservesAt oX c (halfLineMk 0, s)) : oP.Preserves oX c := by
  have hopen : IsOpen {p | oP.PreservesAt oX c p} :=
    isOpen_iff_eventually.2 fun x hx => hx.eventually ((hc x).contMDiffAt.of_le hn)
  have hclosed : IsClosed {p | oP.PreservesAt oX c p} :=
    isClosed_of_closure_subset fun x hx =>
      Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt hn (hc x) hx
  intro p
  have hγ : Continuous fun r : ℝ => ((halfLineMk r, p.2) : EuclideanHalfSpace 1 × S) :=
    continuous_halfLineMk.prodMk continuous_const
  have hconn : IsPreconnected
      ((fun r : ℝ => ((halfLineMk r, p.2) : EuclideanHalfSpace 1 × S)) ''
        Icc 0 (halfLineCoord p.1)) :=
    isPreconnected_Icc.image _ hγ.continuousOn
  have hmem : p ∈ connectedComponent ((halfLineMk 0, p.2) : EuclideanHalfSpace 1 × S) :=
    hconn.subset_connectedComponent ⟨0, ⟨le_rfl, halfLineCoord_nonneg _⟩, rfl⟩
      ⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _, le_rfl⟩, by simp⟩
  exact IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ (h0 p.2) hmem

end Collar

end Manifold
