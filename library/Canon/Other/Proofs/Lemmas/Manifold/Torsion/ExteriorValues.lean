import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorFlags
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LinkingExponents
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TriangulationExactness
import Mathlib.Analysis.Convex.Contractible

/-!
# Linking values on the simplices off a subcomplex

A simplex less a full subcomplex is convex in barycentric coordinates, so on a copy of the
complement of a link there are minus the linking values of paths in the simplices, changed by any
potential, between any marked points. The incidences of a closed oriented triangulated manifold
are those that the torsion off the subcomplex asks for.

## Main results

* `Canon.SmoothTriangulation.exists_linkingValues_off`
* `Canon.SmoothTriangulation.exists_centres_off`
* `Canon.SmoothTriangulation.exists_faces_isExactAbove`
* `Canon.SmoothTriangulation.linkingValues_add_marks`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon

/-- The points of a closed simplex off a face of some vertices form a convex set. -/
theorem convex_closedSimplex_diff {V : Type*} [Fintype V] (s C : Finset V) :
    Convex ℝ (closedSimplex s \ closedSimplex C) := by
  intro x hx y hy a b ha hb hab
  have hs : a • x + b • y ∈ closedSimplex s :=
    ⟨convex_stdSimplex ℝ V hx.1.1 hy.1.1 ha hb hab, fun v hv => by
      simp [hx.1.2 v hv, hy.1.2 v hv]⟩
  refine ⟨hs, fun hC => ?_⟩
  have key : ∀ {z : V → ℝ}, z ∈ closedSimplex s → z ∉ closedSimplex C →
      ∃ v ∉ C, 0 < z v := fun {z} hz hzC => by
    by_contra h0
    exact hzC ⟨hz.1, fun v hv =>
      (hz.1.1 v).antisymm' (not_lt.1 fun hlt => h0 ⟨v, hv, hlt⟩)⟩
  rcases ha.eq_or_lt with rfl | ha'
  · obtain ⟨v, hv, hpos⟩ := key hy.1 hy.2
    rw [zero_add] at hab
    have := hC.2 v hv
    simp [hab] at this
    linarith
  · obtain ⟨v, hv, hpos⟩ := key hx.1 hx.2
    have := hC.2 v hv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    nlinarith [mul_pos ha' hpos, mul_nonneg hb (hy.1.1.1 v)]

namespace SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {T : SmoothTriangulation 3 M} {C : Finset (Fin T.numVertices)}

/-- A simplex less the subcomplex on some vertices is simply connected. -/
theorem isSimplyConnected_simplex_off {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) {p : ↥(T.simplex C)ᶜ} (hp : (p : M) ∈ T.simplex s) :
    IsSimplyConnected {y : ↥(T.simplex C)ᶜ | (y : M) ∈ T.simplex s} := by
  set R : Set ↥(T.simplex C)ᶜ := {y | (y : M) ∈ T.simplex s}
  let f : R → Fin T.numVertices → ℝ := fun y => T.weights y.1.1
  have hf : IsEmbedding f :=
    IsEmbedding.subtypeVal.comp (T.homeo.symm.isEmbedding.comp
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal))
  have hrange : range f = closedSimplex s \ closedSimplex C := by
    refine Subset.antisymm (range_subset_iff.2 fun y =>
      ⟨(Triangulation.mem_simplex_iff_weights _).1 y.2,
        fun h => y.1.2 ((Triangulation.mem_simplex_iff_weights _).2 h)⟩) fun z hz => ?_
    let q : M := T.homeo ⟨z, mem_iUnion₂.2 ⟨s, hs, hz.1⟩⟩
    have hq : T.weights q = z := by simp [q, Triangulation.weights]
    have hqC : q ∉ T.simplex C := fun h => hz.2 (hq ▸ (Triangulation.mem_simplex_iff_weights _).1 h)
    exact ⟨⟨⟨q, hqC⟩, (Triangulation.mem_simplex_iff_weights _).2 (hq.symm ▸ hz.1)⟩, hq⟩
  have : ContractibleSpace ↥(closedSimplex s \ closedSimplex C) :=
    (convex_closedSimplex_diff s C).contractibleSpace ⟨f ⟨p, hp⟩, hrange ▸ ⟨_, rfl⟩⟩
  have : ContractibleSpace R :=
    (hf.toHomeomorph.trans (Homeomorph.setCongr hrange)).contractibleSpace
  exact (inferInstance : SimplyConnectedSpace R)

open Classical in
/-- Minus the linking values of paths in the simplices off a subcomplex, changed by a given
potential. -/
theorem exists_linkingValues_off {L : Link} (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    (θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ) :
    ∃ W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ,
      ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
        (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i,
          W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
            θ y i - θ x i := by
  let κ := {s : Finset (Fin T.numVertices) //
    s ∈ T.complex.faces ∧ ∃ p : ↥(T.simplex C)ᶜ, (p : M) ∈ T.simplex s}
  obtain ⟨W₀, hW₀, -⟩ := L.exists_linkingValues
    (⟨e.symm, e.symm.continuous⟩ : C(↥(T.simplex C)ᶜ, ↥(L.sphereImage)ᶜ))
    (fun f : κ => {y : ↥(T.simplex C)ᶜ | (y : M) ∈ T.simplex f.1})
    (fun f => isSimplyConnected_simplex_off f.2.1 f.2.2.choose_spec)
    fun f f' x hx y hy => by
      have hw : ∀ (z : ↥(T.simplex C)ᶜ) (u v : Finset (Fin T.numVertices)),
          (z : M) ∈ T.simplex (u ∩ v) ↔ (z : M) ∈ T.simplex u ∧ (z : M) ∈ T.simplex v := by
        intro z u v
        simp only [Triangulation.mem_simplex_iff_weights]
        exact ⟨fun h => ⟨closedSimplex_mono Finset.inter_subset_left h,
          closedSimplex_mono Finset.inter_subset_right h⟩, fun h => ⟨h.1.1, fun w hw => by
            rcases not_and_or.1 (Finset.mem_inter.not.1 hw) with hw | hw
            exacts [h.1.2 w hw, h.2.2 w hw]⟩⟩
      have hx' := (hw x f.1 f'.1).2 hx
      have hne : (f.1 ∩ f'.1).Nonempty := by
        by_contra h0
        have hm := (Triangulation.mem_simplex_iff_weights _).1 hx'
        rw [Finset.not_nonempty_iff_eq_empty.1 h0] at hm
        simpa [funext fun v => hm.2 v (Finset.notMem_empty v)] using hm.1.2
      obtain ⟨γ, hγ⟩ := IsFlagSubdivision.exists_path_off
        ((T.complex.isRelLowerSet_faces f.2.1).2 Finset.inter_subset_left hne) hx'
        ((hw y f.1 f'.1).2 hy)
      exact ⟨γ, fun t => (hw (γ t) f.1 f'.1).1 (hγ t)⟩
  refine ⟨fun x y => W₀ x y + θ y - θ x, fun s hs x y γ hγ i => ?_⟩
  have h := hW₀ ⟨s, hs, x, by simpa using hγ 0⟩ γ (range_subset_iff.2 hγ) i
  simp only [Pi.add_apply, Pi.sub_apply, h]

/-- Between points of a simplex the values at the marks of nested faces off the subcomplex add. -/
theorem linkingValues_add_marks {L : Link} {e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ}
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i,
        W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
          θ y i - θ x i)
    {pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ}
    (hpt : ∀ f : {s // s ∈ T.complex.faces}, ¬f.1 ⊆ C → (pt f : M) ∈ T.simplex f.1)
    {r t s : {s // s ∈ T.complex.faces}} (hr : ¬r.1 ⊆ C) (hrt : r.1 ⊆ t.1) (hts : t.1 ⊆ s.1) :
    W (pt s) (pt t) + W (pt t) (pt r) = W (pt s) (pt r) := by
  have ht : ¬t.1 ⊆ C := fun h => hr (hrt.trans h)
  have hmono : ∀ {u : {s // s ∈ T.complex.faces}}, ¬u.1 ⊆ C → u.1 ⊆ s.1 →
      (pt u : M) ∈ T.simplex s.1 := fun hu hus => (Triangulation.mem_simplex_iff_weights _).2
    (closedSimplex_mono hus ((Triangulation.mem_simplex_iff_weights _).1 (hpt _ hu)))
  exact IsFlagSubdivision.linkingValues_add hW s.2 (hmono (fun h => ht (hts.trans h)) subset_rfl)
    (hmono ht hts) (hmono hr (hrt.trans hts))

variable [CWComplex (univ : Set M)]

/-- For a barycentric cell structure the centres of the cells off the subcomplex are marks of
their simplices. -/
theorem exists_centres_off (hT : T.IsBarycentricCellStructure)
    (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
    (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
    (p₀ : ↥(T.simplex C)ᶜ) :
    ∃ pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ,
      (∀ b, ¬(cell b).1 ⊆ C → (pt (cell b) : M) = cellCenter b.1 b.2 ∧
        T.weights (pt (cell b)) = simplexBarycentre (cell b).1) ∧
      ∀ f : {s // s ∈ T.complex.faces}, ¬f.1 ⊆ C → (pt f : M) ∈ T.simplex f.1 := by
  classical
  have hbar : ∀ b : Σ n, Cell M n,
      T.weights (cellCenter b.1 b.2) = simplexBarycentre (cell b).1 := fun b => by
    obtain ⟨x, ⟨s, hs, hxs⟩, hx⟩ := hT.2 b
    have hc : T.weights (cellCenter b.1 b.2) = simplexBarycentre s := by
      rw [show cellCenter b.1 b.2 = T.homeo x from hx.symm]
      simpa [Triangulation.weights] using hxs
    obtain ⟨z, hz, hzb⟩ := (hcell b).2.subset (cellCenter_mem_openCell b)
    have hzw : T.weights (cellCenter b.1 b.2) = z.1 := by simp [← hzb, Triangulation.weights]
    have hmem : simplexBarycentre s ∈ openSimplex (cell b).1 := hc.symm.trans hzw ▸ hz
    rw [hc, eq_of_mem_openSimplex
      (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces hs).1) hmem]
  have hoff : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C → cellCenter b.1 b.2 ∉ T.simplex C :=
    fun b hb h => by
      rw [Triangulation.mem_simplex_iff_weights, hbar] at h
      obtain ⟨v, hv, hvC⟩ := Finset.not_subset.1 hb
      exact (((simplexBarycentre_mem_openSimplex ⟨v, hv⟩).2 v hv).ne' (h.2 v hvC))
  refine ⟨fun f => if hf : ¬(cell (cell.symm f)).1 ⊆ C then
      ⟨cellCenter (cell.symm f).1 (cell.symm f).2, hoff _ hf⟩ else p₀, fun b hb => ?_,
    fun f hf => ?_⟩
  · have h : ¬(cell (cell.symm (cell b))).1 ⊆ C := by rwa [cell.apply_symm_apply]
    simp only [dif_pos h]
    refine ⟨by rw [cell.symm_apply_apply], ?_⟩
    rw [← cell.symm_apply_apply b, hbar, cell.apply_symm_apply]
  · have h : ¬(cell (cell.symm f)).1 ⊆ C := by rwa [cell.apply_symm_apply]
    simp only [dif_pos h]
    rw [Triangulation.mem_simplex_iff_weights, hbar, cell.apply_symm_apply]
    exact (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces f.2).1).1

omit [CWComplex (univ : Set M)] in
open Classical in
/-- The incidences of the simplices of a closed oriented manifold are exact above each simplex,
are units on facets and are augmented. -/
theorem exists_faces_isExactAbove [T2Space M] [CompactSpace M] (o : ManifoldOrientation (𝓡 3) M) :
    (∃ o' : {s // s ∈ T.complex.faces} → ℤ,
      IsExactAbove (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
        (fun s => s.1.card - 1) 3 (fun r s => simplexIncidence r.1 s.1) o') ∧
    (∀ r s : {s // s ∈ T.complex.faces}, r.1 ⊆ s.1 → s.1.card - 1 = r.1.card - 1 + 1 →
      simplexIncidence r.1 s.1 * simplexIncidence r.1 s.1 = 1) ∧
    ∀ s : {s // s ∈ T.complex.faces},
      ∑ r : {s // s ∈ T.complex.faces},
        simplexIncidence r.1 s.1 * (if r.1.card - 1 = 0 then 1 else 0) = 0 := by
  classical
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hcard : ∀ s : {s // s ∈ T.complex.faces}, s.1.card = s.1.card - 1 + 1 := fun s => by
    have := Finset.card_pos.2 (T.complex.isRelLowerSet_faces s.2).1
    omega
  refine ⟨T.toTriangulation.exists_isExactAbove (isOrientableManifold_of_manifoldOrientation o)
      (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace) _ _
      Subtype.val_injective hcard fun A => ⟨fun ⟨q, hq⟩ => hq ▸ q.2, fun hA => ⟨⟨A, hA⟩, rfl⟩⟩,
    fun r s hrs hd => simplexIncidence_mul_self (face := fun s : {s // s ∈ T.complex.faces} => s.1)
      hcard hrs hd, fun s => ?_⟩
  by_cases hs : s.1.card = 2
  swap
  · refine Finset.sum_eq_zero fun r _ => of_not_not fun h => hs ?_
    have h1 := (subset_of_simplexIncidence_ne_zero (face := fun s : {s // s ∈ T.complex.faces} =>
      s.1) hcard (left_ne_zero_of_mul h)).2
    have h2 := (ite_ne_right_iff.1 (right_ne_zero_of_mul h)).1
    have := hcard s
    omega
  obtain ⟨a, b, hab, he⟩ : ∃ a b, a < b ∧ s.1 = {a, b} := by
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hs
    rcases hab.lt_or_gt with h | h
    exacts [⟨a, b, h, he⟩, ⟨b, a, h, he.trans (Finset.pair_comm a b)⟩]
  let single : ∀ v ∈ s.1, {s // s ∈ T.complex.faces} := fun v hv =>
    ⟨{v}, (T.complex.isRelLowerSet_faces s.2).2 (Finset.singleton_subset_iff.2 hv) (by simp)⟩
  rw [Finset.sum_eq_add (single a (by simp [he])) (single b (by simp [he]))]
  · have ha : simplexIncidence ({a} : Finset _) s.1 = -1 := by
      rw [he, show ({a} : Finset (Fin T.numVertices)) = ({a, b} : Finset _).erase b by
        ext; simp; grind, simplexIncidence_erase (by simp),
        show ({a, b} : Finset (Fin T.numVertices)).filter (· < b) = {a} by ext; simp; grind]
      simp
    have hb : simplexIncidence ({b} : Finset _) s.1 = 1 := by
      have h := simplexIncidence_erase
        (s := ({a, b} : Finset (Fin T.numVertices))) (w := a) (by simp)
      rw [show ({a, b} : Finset (Fin T.numVertices)).erase a = {b} by ext; simp; grind,
        show ({a, b} : Finset (Fin T.numVertices)).filter (· < a) = ∅ by ext; simp; grind] at h
      simpa [he] using h
    simp [single, ha, hb]
  · intro h
    exact hab.ne (Finset.singleton_injective (congrArg Subtype.val h))
  · intro r _ hr
    by_contra h
    obtain ⟨v, hv, hvr⟩ := exists_erase_of_simplexIncidence_ne_zero (left_ne_zero_of_mul h)
    rw [he] at hv hvr
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hr.2 (Subtype.ext (hvr.symm.trans (by ext; simp [single]; grind)))
    · rw [Finset.mem_singleton] at hv
      subst hv
      exact hr.1 (Subtype.ext (hvr.symm.trans (by ext; simp [single]; grind)))
  · simp
  · simp

end SmoothTriangulation

end Canon

end
