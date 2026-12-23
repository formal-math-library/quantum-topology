import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedSetup
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.CurveSubcomplex

/-!
# The cores at a setup of a surgery as graphs

At a setup of a surgery the vertex sets of the shifted cores are disjoint, no face spanned in the
cores meets two of them, and each is a circle of edges: two at every vertex, connecting any two.

## Main results

* `Canon.Link.IsShiftedSetup.disjoint_vertices`
* `Canon.Link.IsShiftedSetup.subset_of_inter_nonempty`
* `Canon.Link.IsShiftedSetup.card_edges_eq_two`
* `Canon.Link.IsShiftedSetup.reflTransGen_edges`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon.SolidTorusCore

namespace Canon.Link.IsShiftedSetup

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L U : Link} {δ : Fin L.numComponents → ℝ} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {T : SmoothTriangulation 3 M}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {c : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}

private theorem image_range_core (S : IsShiftedSetup δ ψ σ τU T Q f c h g)
    (a : Fin L.numComponents ⊕ Fin U.numComponents) :
    h '' range (fun t => coresLinkTubes δ ψ σ τU a (t, 0)) = T.simplex (Q a) := by
  rcases a with i | j
  · rw [← S.image_core i]
    simp only [coresLinkTubes, Sum.elim_inl, squeeze_zero]
  · rw [← S.image_link j]
    simp only [coresLinkTubes, Sum.elim_inr, S.isOpenTubeFamily.core]

/-- The vertex sets of two shifted cores are disjoint. -/
theorem disjoint_vertices (S : IsShiftedSetup δ ψ σ τU T Q f c h g)
    {a b : Fin L.numComponents ⊕ Fin U.numComponents} (hab : a ≠ b) :
    Disjoint (Q a) (Q b) := by
  classical
  refine Finset.disjoint_left.2 fun v hva hvb => hab ?_
  have hm : (Pi.single v 1 : Fin T.numVertices → ℝ) ∈ closedSimplex {v} :=
    ⟨single_mem_stdSimplex _ v, fun w hw => by simp [Finset.mem_singleton.not.1 hw]⟩
  let q : M := T.homeo ⟨_, mem_iUnion₂.2 ⟨_, T.complex.singleton_mem v, hm⟩⟩
  have hq : ∀ {P : Finset (Fin T.numVertices)}, v ∈ P → q ∈ T.simplex P := fun hv =>
    ⟨_, closedSimplex_mono (Finset.singleton_subset_iff.2 hv) hm, rfl⟩
  obtain ⟨_, ⟨t, rfl⟩, hx⟩ := (S.image_range_core a).symm.subset (hq hva)
  obtain ⟨_, ⟨t', rfl⟩, hy⟩ := (S.image_range_core b).symm.subset (hq hvb)
  exact (S.eq_imp a b _ _ (h.injective (hx.trans hy.symm))).1

/-- A face spanned in the shifted cores of the tori that meets one of them is spanned in it. -/
theorem subset_of_inter_nonempty (S : IsShiftedSetup δ ψ σ τU T Q f c h g)
    {C : Finset (Fin T.numVertices)} (hC : C = Finset.univ.biUnion fun i => Q (Sum.inl i))
    (i : Fin L.numComponents) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (hsC : s ⊆ C) (hne : (s ∩ Q (Sum.inl i)).Nonempty) : s ⊆ Q (Sum.inl i) := by
  classical
  obtain ⟨a, ha⟩ := S.exists_subset s hs (hsC.trans (hC ▸ Finset.biUnion_subset.2 fun j _ =>
    Finset.subset_biUnion_of_mem Q (Finset.mem_univ _)))
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_inter] at hx
  obtain rfl : a = Sum.inl i := by
    by_contra hai
    exact Finset.disjoint_left.1 (S.disjoint_vertices hai) (ha hx.1) hx.2
  exact ha

variable [T2Space M]

open Classical in
/-- Each vertex of the shifted core of a torus has exactly two edges in the cores. -/
theorem card_edges_eq_two (S : IsShiftedSetup δ ψ σ τU T Q f c h g)
    {C : Finset (Fin T.numVertices)} (hC : C = Finset.univ.biUnion fun i => Q (Sum.inl i))
    (hcont : ∀ i, Continuous fun t => σ i (t, 0))
    (hper : ∀ i, Periodic (fun t => σ i (t, 0)) 1) (i : Fin L.numComponents)
    (v : {s // s ∈ T.complex.faces}) (hv1 : v.1.card = 1) (hvQ : v.1 ⊆ Q (Sum.inl i)) :
    (Finset.univ.filter fun e : {s // s ∈ T.complex.faces} => v.1 ⊂ e.1 ∧ e.1 ⊆ C).card = 2 := by
  have hinj : ∀ s t, h (σ i (s, 0)) = h (σ i (t, 0)) → ∃ k : ℤ, t = s + k := fun s t e =>
    (S.eq_imp (Sum.inl i) (Sum.inl i) (s, 0) (t, 0)
      (by simpa [coresLinkTubes, squeeze_zero] using h.injective e)).2.2
  refine Eq.trans ?_ (T.card_cofaces_eq_two_of_simplex_eq_range (h.continuous.comp (hcont i))
    ((hper i).comp h) hinj ((S.image_core i).symm.trans (range_comp _ _).symm) v hv1 hvQ)
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  refine fun hve => ⟨fun heC => S.subset_of_inter_nonempty hC i e.2 heC ?_, fun he => ?_⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 (hv1 ▸ Nat.one_pos)
    exact ⟨x, Finset.mem_inter.2 ⟨hve.1 hx, hvQ hx⟩⟩
  · exact he.trans (hC ▸ Finset.subset_biUnion_of_mem (fun i => Q (Sum.inl i)) (Finset.mem_univ i))

omit [T2Space M] in
/-- The vertices of the shifted core of a torus are connected by its edges. -/
theorem reflTransGen_edges (S : IsShiftedSetup δ ψ σ τU T Q f c h g)
    {C : Finset (Fin T.numVertices)} (hC : C = Finset.univ.biUnion fun i => Q (Sum.inl i))
    (hcont : ∀ i, Continuous fun t => σ i (t, 0)) (i : Fin L.numComponents)
    (v v' : {s // s ∈ T.complex.faces}) (hv1 : v.1.card = 1) (hvQ : v.1 ⊆ Q (Sum.inl i))
    (hv'1 : v'.1.card = 1) (hv'Q : v'.1 ⊆ Q (Sum.inl i)) :
    Relation.ReflTransGen (fun a b : {s // s ∈ T.complex.faces} =>
      ∃ e : {s // s ∈ T.complex.faces}, e.1 ⊆ C ∧ a.1 ⊂ e.1 ∧ b.1 ⊂ e.1) v v' :=
  Relation.ReflTransGen.mono
    (fun _ _ ⟨e, he, h₁, h₂⟩ => ⟨e, he.trans (hC ▸
      Finset.subset_biUnion_of_mem (fun i => Q (Sum.inl i)) (Finset.mem_univ i)), h₁, h₂⟩)
    v v' (T.reflTransGen_edges_of_simplex_eq_range (h.continuous.comp (hcont i))
      ((S.image_core i).symm.trans (range_comp _ _).symm) v v' hv1 hvQ hv'1 hv'Q)

end Canon.Link.IsShiftedSetup
