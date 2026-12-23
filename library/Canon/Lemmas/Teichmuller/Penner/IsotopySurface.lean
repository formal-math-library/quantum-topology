/-
The cusps of a triangulated punctured surface: punctures under them and their stabilisers.
-/
import Canon.Lemmas.FareySet.CuspPoint
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Stabilizer
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.TypeCompact

/-!
# An ideal triangulation on the Farey set of a punctured surface

Let `T` be an ideal triangulation on a Farey set of a surface `S` of type `(g, 0, k)`.  All edges
are inner, every cusp is fixed by an infinite cyclic group of deck transformations, so a
homeomorphism of the universal cover commuting with the deck group covers a homeomorphism
isotopic to the identity.  If `j : S → Sbar` presents `S` as a punctured surface, the projection
converges at every cusp to a puncture, every puncture is met and the cusps over one puncture are
one orbit.  The last two facts come from counting: the vertices of the triangulation are as many
as the punctures.

## Main results

* `FareySet.IdealTriangulation.exists_ne_one_smul_eq_of_isOfType`: the stabilisers of the cusps.
* `FareySet.IdealTriangulation.exists_punctureMap`: the punctures under the cusps.
-/

open Filter Topology Set Surface

namespace FareySet

namespace IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {g k : ℕ}

/-- Every edge of a triangulation of a surface without boundary is inner. -/
theorem isInnerEdge_of_isOfType (T : IdealTriangulation G p cusp ι) (hS : IsOfType S g 0 k)
    (i : ι) : T.IsInnerEdge i := by
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  exact h.isInnerEdge i

/-- Every cusp of a surface without boundary is fixed by a deck transformation other than the
identity. -/
theorem exists_ne_one_smul_eq_of_isOfType (T : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g 0 k) (c : C) : ∃ a : G, a ≠ 1 ∧ a • c = c := by
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  obtain ⟨a, ha, ha'⟩ := h.exists_stabilizer_eq_zpowers c
  refine ⟨a, fun h1 => ?_, ?_⟩
  · exact one_ne_zero (ha' 1 (by rw [zpow_one, h1]))
  · rw [← MulAction.mem_stabilizer_iff, ha]
    exact Subgroup.mem_zpowers a

/-- A triangulation of a surface of genus `g` with `k` punctures has `6 g - 6 + 3 k` edges. -/
theorem card_edges_add_six_of_isOfType (T : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g 0 k) : Nat.card ι + 6 = 6 * g + 3 * k := by
  obtain ⟨n, T₀, -⟩ := T.exists_surface
  exact T₀.card_edges_add_six_of_isOfType hS

omit [SimplyConnectedSpace E] in
/-- Face lifts are carried along a homeomorphism of the surface. -/
theorem hasFaceLifts_congr {label : Sym2 C → Option ι} {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (h : HasFaceLifts p cusp label T₀ π) {S' : Type*} [TopologicalSpace S'] (e : S ≃ₜ S') :
    HasFaceLifts (fun x => e (p x)) cusp label (T₀.congr e) π := by
  intro v x y hc
  obtain ⟨L, hLc, hLp, a, b, c⟩ := h v x y hc
  exact ⟨L, hLc, fun z => by simp only [hLp, Surface.IdealTriangulation.congr_faceMap], a, b, c⟩

/-- The triangulation on the same Farey set over a homeomorphic surface. -/
def congrSurface (T : IdealTriangulation G p cusp ι) {S' : Type*} [TopologicalSpace S']
    (e : S ≃ₜ S') :
    IdealTriangulation G (fun x => e (p x)) cusp ι :=
  { T with
    tendsto_cusp := fun c => e.isClosedEmbedding.tendsto_cocompact.comp (T.tendsto_cusp c)
    exists_le_cusp := fun F hF ht hc => T.exists_le_cusp F hF
      ((e.symm.isClosedEmbedding.tendsto_cocompact.comp ht).congr fun x =>
        e.symm_apply_apply (p x)) hc
    isQuotientCoveringMap := T.isQuotientCoveringMap.homeomorph_comp e
    exists_surface := by
      obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
      exact ⟨n, T₀.congr e, π, h1, h2, h3, h4, hasFaceLifts_congr h5 e⟩ }

variable {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar}

/-- A punctured surface is dense in its completion. -/
theorem _root_.Surface.IsPuncturedSurface.denseRange (hS : IsPuncturedSurface j g k) :
    DenseRange j := by
  have : T2Space Sbar := hS.1.t2Space
  have : ConnectedSpace Sbar := hS.1.connectedSpace
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  intro x
  rw [mem_closure_iff]
  intro W hW hx
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
  have hWf : W.Finite := hS.2.2.1.subset fun y hy => fun hy' => disjoint_left.1 hne hy hy'
  have hWu := IsClopen.eq_univ ⟨hWf.isClosed, hW⟩ ⟨x, hx⟩
  obtain ⟨s⟩ := ‹ConnectedSpace S›.toNonempty
  exact disjoint_left.1 hne (hWu ▸ mem_univ (j s)) ⟨s, rfl⟩

/-- **The punctures under the cusps.**  Near every cusp the projection converges to one puncture;
every puncture is reached, and the cusps over one puncture form one orbit of the deck group. -/
theorem exists_punctureMap (T : IdealTriangulation G p cusp ι) (hS : IsPuncturedSurface j g k) :
    ∃ pt : C → Sbar, (∀ c, Tendsto (fun e => j (p e)) (cusp c) (𝓝 (pt c))) ∧
      range pt = (range j)ᶜ ∧ ∀ c d, pt c = pt d ↔ ∃ a : G, a • c = d := by
  classical
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  set P : Set Sbar := (range j)ᶜ with hPdef
  have hP : P.Finite := hS.2.2.1
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  -- the surface as the complement of the punctures
  let e : S ≃ₜ {x : Sbar // x ∉ P} := hS.2.1.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (s := range j) (t := {x | x ∉ P}) (by ext; simp [hPdef]))
  have he : ∀ s, (e s : Sbar) = j s := fun s => rfl
  let T₀' := T₀.congr e
  have hL : HasFaceLifts (fun x => e (p x)) cusp T.label T₀' π := hasFaceLifts_congr h5 e
  let T' := T.congrSurface e
  have hπ : IsCornerMap G T'.label T₀'.side π := ⟨h1, h2, h3, h4⟩
  refine ⟨T'.cuspPoint hP, T'.tendsto_cuspPoint hP, ?_, fun c d => ?_⟩
  all_goals
    -- the limits of the corners give a bijection from the vertices onto the punctures
    have hj := isOpenEmbedding_val_toHomeomorph hP T₀'
    have hr := range_val_toHomeomorph T₀'
    let F : Quot (CornerGlued T₀'.side) → P := Quot.lift
      (fun q => ⟨_, IdealRealization.cornerLimit_mem hP hj hr q⟩)
      fun a b hab => Subtype.ext (IdealRealization.cornerLimit_eq_of_cornerGlued hP hj hr hab)
    have hFs : Function.Surjective F := by
      rintro ⟨m, hm⟩
      have hd : Dense (range (Subtype.val ∘ T₀'.toHomeomorph)) := by
        rw [hr, hPdef, compl_compl]
        exact hS.denseRange
      obtain ⟨q, hq⟩ := IdealRealization.exists_cornerLimit_eq hP hj hr hd hm
      exact ⟨Quot.mk _ q, Subtype.ext hq⟩
  · refine Subset.antisymm (range_subset_iff.2 (T'.cuspPoint_mem hP)) fun m hm => ?_
    obtain ⟨q, hq⟩ := hFs ⟨m, hm⟩
    obtain ⟨q, rfl⟩ := Quot.exists_rep q
    obtain ⟨v, x, y, hc, hq'⟩ := h3 q
    exact ⟨v, by rw [T'.cuspPoint_eq_cornerLimit hP hL hc, hq']; exact congrArg Subtype.val hq⟩
  · constructor
    · intro hcd
      have hFb : Function.Bijective F := by
        have : Finite (Quot (CornerGlued T₀'.side)) := Finite.of_surjective _ Quot.exists_rep
        refine hFs.bijective_of_nat_card_le ?_
        rw [T₀'.card_vertices_of_isOfType (hS.isOfType.of_homeomorph e), Nat.card_coe_set_eq]
        exact hS.2.2.2.ge
      have := T'.isFareyAction
      have hcor : ∀ v : C, ∃ x y, IsCorner T'.label v x y := fun v => by
        obtain ⟨a, b, c, hc, rfl | rfl | rfl⟩ := exists_isCorner_of_cusp T'.not_crosses
          T'.finite_crosses T'.exists_crosses T'.exists_three v
        exacts [⟨b, c, hc⟩, ⟨c, a, hc.rotate⟩, ⟨a, b, hc.rotate.rotate⟩]
      obtain ⟨x, y, hc⟩ := hcor c
      obtain ⟨x', y', hd⟩ := hcor d
      refine T'.exists_smul_eq_of_quot_eq hπ (hFb.1 (Subtype.ext ?_)) hd hc rfl rfl
      change IdealRealization.cornerLimit hP hj hr _ = IdealRealization.cornerLimit hP hj hr _
      rw [← T'.cuspPoint_eq_cornerLimit hP hL hd, ← T'.cuspPoint_eq_cornerLimit hP hL hc, hcd]
    · rintro ⟨a, rfl⟩
      exact (T'.cuspPoint_smul hP a c).symm

end IdealTriangulation

end FareySet
