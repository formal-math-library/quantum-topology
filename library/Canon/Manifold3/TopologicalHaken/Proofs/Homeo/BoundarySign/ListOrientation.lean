/-
The orientation of the interior of a signed listed manifold.
-/
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.InteriorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.SignChain
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.InteriorMaps

/-!
# The orientation of a signed listed manifold

Inside a tetrahedron the chain of the signed tetrahedra is that tetrahedron with its sign, and it
generates the local homology there.  Its boundary lies on the sides, which make up the boundary of
the manifold, so on a connected manifold it orients the interior.

## Main results

* `LowDimensionalTopology.BoundarySign.exists_point_signChain`.
* `LowDimensionalTopology.BoundarySign.exists_isOrientation_signChain`.
-/

open AlgebraicTopology CategoryTheory Simplicial Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList)
open NormalSurfaces.Conjugacy (labelPoint labelPoint_mem faceSet faceSet_subset mem_faceSet
  convex_faceSet mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.BoundarySign

variable {n m : ℕ} {w : List ℕ}

/-- The weight at a label. -/
theorem simplexPoint_apply (hw : w.length = m + 1) (hnd : w.Nodup) (hle : ∀ a ∈ w, a ≤ n)
    (t : stdSimplex ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    simplexPoint n w t ⟨w.getD i 0, Nat.lt_succ_of_le (hle _ (by
      rw [List.getD_eq_getElem _ _ (by omega : (i : ℕ) < w.length)]
      exact List.getElem_mem _))⟩ = t i := by
  rw [simplexPoint, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [labelPoint]
  · intro j _ hji
    have hne : ¬ w.getD i 0 = w.getD j 0 := fun h => hji (Fin.ext (by
      rw [List.getD_eq_getElem _ _ (by omega : (i : ℕ) < w.length),
        List.getD_eq_getElem _ _ (by omega : (j : ℕ) < w.length)] at h
      exact (hnd.getElem_inj_iff.1 h).symm))
    show t j * (if w.getD i 0 = w.getD j 0 then (1 : ℝ) else 0) = 0
    rw [if_neg hne, mul_zero]
  · simp

variable {c : ℕ × List (List ℕ)}

/-- A member that carries all labels of a tetrahedron is the tetrahedron. -/
theorem eq_of_subset_tetraList (hd : IsTetrahedronList c) {l l' : List ℕ} (hl : l ∈ tetraList c)
    (hl' : l' ∈ tetraList c) (h : l ⊆ l') : l' = l := by
  obtain ⟨-, -, -, hs, h4⟩ := exists_member_of_mem_tetraList hd hl
  obtain ⟨-, -, -, hs', h4'⟩ := exists_member_of_mem_tetraList hd hl'
  exact ((show l.Nodup from hs.imp fun h => h.ne).subperm h).perm_of_length_le
      (by omega) |>.symm.eq_of_pairwise'
    (hs'.imp le_of_lt) (hs.imp le_of_lt)

/-- Where a tetrahedron has all weights, the chain is that tetrahedron with its sign. -/
theorem homologousRel_signChain (hd : IsTetrahedronList c) {l : List ℕ} (hl : l ∈ tetraList c)
    (s : List Bool) {p : tetrahedraSpace c} (hpos : ∀ v : Fin (c.1 + 1), (v : ℕ) ∈ l →
      0 < (p : Fin (c.1 + 1) → ℝ) v) :
    HomologousRel {p}ᶜ (signChain c s) (signOf (s.getD ((tetraList c).idxOf l) false) •
      labelSimplex 3 (tetrahedraSpace c) l) := by
  classical
  have hoff : ∀ k : List ℕ, (p : Fin (c.1 + 1) → ℝ) ∈ faceSet c.1 k → l ⊆ k :=
    fun k hk a ha => by
      by_contra hak
      obtain ⟨k₀, hk₀, hmem, -, -⟩ := exists_member_of_mem_tetraList hd hl
      exact (hpos ⟨a, Nat.lt_succ_of_le ((hd k₀ hk₀).2.2 a ((hmem a).1 ha)).2⟩ ha).ne'
        ((mem_faceSet.1 hk).2 _ hak)
  have hidx := List.idxOf_lt_length_of_mem hl
  rw [signChain, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hidx),
    show (tetraList c).getD ((tetraList c).idxOf l) [] = l by
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]]
  refine (HomologousRel.add (HomologousRel.refl _ _) (HomologousRel.of_mem ?_)).trans
    (by rw [add_zero]; exact HomologousRel.refl _ _)
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  obtain ⟨hine, hi⟩ := Finset.mem_erase.1 hi
  have hi' := Finset.mem_range.1 hi
  rw [List.getD_eq_getElem _ _ hi']
  have hli := List.getElem_mem hi'
  obtain ⟨k', hk', hmem', hinc', h4'⟩ := exists_member_of_mem_tetraList hd hli
  rw [labelSimplex, dif_pos (simplexPoint_mem_space hd hli (List.Subset.refl _) h4')]
  refine (mem_singularChainsIn_iff _).2 fun τ hτ t ht => hine ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ), SingularSimplex.toMap_ofMap,
    mem_singleton_iff] at ht
  have hsub : l ⊆ (tetraList c)[i] := hoff _ (congrArg Subtype.val ht ▸
    simplexPoint_mem_faceSet h4' (fun a ha => ((hd k' hk').2.2 a ((hmem' a).1 ha)).2)
      (List.Subset.refl _) t)
  rw [← eq_of_subset_tetraList hd hl hli hsub]
  exact ((NormalSurfaces.nodup_tetraList c).idxOf_getElem i hi').symm

/-- **Inside a tetrahedron the chain is that tetrahedron with its sign, and generates.** -/
theorem exists_point_signChain (hd : IsTetrahedronList c) {l : List ℕ} (hl : l ∈ tetraList c)
    (s : List Bool) :
    ∃ p : tetrahedraSpace c, (∀ v : Fin (c.1 + 1), (v : ℕ) ∈ l →
        0 < (p : Fin (c.1 + 1) → ℝ) v) ∧
      HomologousRel {p}ᶜ (signChain c s) (signOf (s.getD ((tetraList c).idxOf l) false) •
        labelSimplex 3 (tetrahedraSpace c) l) ∧
      ∀ z : singularChain (tetrahedraSpace c) 3, singularChainBoundary _ 3 z ∈
        singularChainsIn _ {p}ᶜ 2 → ∃ k : ℤ, HomologousRel {p}ᶜ z (k • signChain c s) := by
  classical
  obtain ⟨k₀, hk₀, hmem, hinc, h4⟩ := exists_member_of_mem_tetraList hd hl
  have hle : ∀ a ∈ l, a ≤ c.1 := fun a ha => ((hd k₀ hk₀).2.2 a ((hmem a).1 ha)).2
  have hnd : l.Nodup := hinc.imp fun a => a.ne
  obtain ⟨b, hb, hgen⟩ := exists_stdSimplex_point_forall_homologousRel 2
  have hspace : ∀ t : stdSimplex ℝ (Fin 4), simplexPoint c.1 l t ∈ tetrahedraSpace c :=
    simplexPoint_mem_space hd hl (List.Subset.refl l) h4
  let σ : C(stdSimplex ℝ (Fin 4), tetrahedraSpace c) := ⟨fun t => ⟨simplexPoint c.1 l t, hspace t⟩,
    Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _⟩
  have hσl : labelSimplex 3 (tetrahedraSpace c) l =
      Finsupp.single (SingularSimplex.ofMap σ) 1 := by
    rw [labelSimplex, dif_pos hspace]
  have hpos : ∀ v : Fin (c.1 + 1), (v : ℕ) ∈ l → 0 < simplexPoint c.1 l b v := fun v hv => by
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
    have := simplexPoint_apply h4 hnd hle b ⟨i, by omega⟩
    simp only [List.getD_eq_getElem _ _ hi, he, Fin.eta] at this
    rw [this]
    exact hb _
  have hoff : ∀ k : List ℕ, (σ b : Fin (c.1 + 1) → ℝ) ∈ faceSet c.1 k → l ⊆ k :=
    fun k hk a ha => by
      by_contra hak
      exact (hpos ⟨a, Nat.lt_succ_of_le (hle a ha)⟩ ha).ne' ((mem_faceSet.1 hk).2 _ hak)
  have hchain := homologousRel_signChain hd hl s (p := σ b) hpos
  refine ⟨σ b, hpos, hchain, fun z hz => ?_⟩
  have hinj : Function.Injective σ := fun t t' h => Subtype.ext (funext fun i => by
    have h' := congrFun (congrArg Subtype.val h) ⟨l.getD i 0, Nat.lt_succ_of_le (hle _ (by
      rw [List.getD_eq_getElem _ _ (by omega : (i : ℕ) < l.length)]; exact List.getElem_mem _))⟩
    exact (simplexPoint_apply h4 hnd hle t i).symm.trans
      (h'.trans (simplexPoint_apply h4 hnd hle t' i)))
  have hnhds : range σ ∈ 𝓝 (σ b) := by
    let B : Set (tetrahedraSpace c) :=
      ⋃ k ∈ {k | k ∈ c.2 ∧ ¬ k ⊆ l}, Subtype.val ⁻¹' faceSet c.1 k
    have hB : IsClosed B := (c.2.finite_toSet.subset fun k hk => hk.1).isClosed_biUnion fun k _ =>
      (AbstractSimplicialComplex.isCompact_closedFace _).isClosed.preimage continuous_subtype_val
    refine Filter.mem_of_superset (hB.isOpen_compl.mem_nhds ?_) fun x hx => ?_
    · simp only [B, mem_compl_iff, mem_iUnion, not_exists]
      intro k hk h
      obtain ⟨hk4, hknd, -⟩ := hd k hk.1
      exact hk.2 ((hnd.subperm (hoff k h)).perm_of_length_le (by omega)).symm.subset
    · obtain ⟨k, hk, hxk⟩ := mem_tetrahedraSpace.1 x.2
      by_cases hkl : k ⊆ l
      · obtain ⟨hxs, hz⟩ := hxk
        let ι : Fin 4 → Fin (c.1 + 1) := fun i => ⟨l.getD i 0, Nat.lt_succ_of_le (hle _ (by
          rw [List.getD_eq_getElem _ _ (by omega : (i : ℕ) < l.length)]
          exact List.getElem_mem _))⟩
        have hι : Function.Injective ι := fun i j h => Fin.ext (by
          have h' := Fin.mk.inj_iff.1 h
          rw [List.getD_eq_getElem _ _ (by omega : (i : ℕ) < l.length),
            List.getD_eq_getElem _ _ (by omega : (j : ℕ) < l.length)] at h'
          exact hnd.getElem_inj_iff.1 h')
        have hrange : ∀ v, v ∉ Set.range ι → (x : Fin (c.1 + 1) → ℝ) v = 0 := fun v hv =>
          hz v fun hmk => hv (by
            obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem (hkl hmk)
            exact ⟨⟨i, h4 ▸ hi⟩, Fin.ext ((List.getD_eq_getElem _ _ hi).trans hiv)⟩)
        let t : stdSimplex ℝ (Fin 4) := ⟨fun i => (x : Fin (c.1 + 1) → ℝ) (ι i),
          fun i => hxs.1 _,
          (Fintype.sum_of_injective ι hι _ _ hrange fun _ => rfl).trans hxs.2⟩
        refine ⟨t, Subtype.ext (funext fun v => ?_)⟩
        by_cases hv : v ∈ Set.range ι
        · obtain ⟨i, rfl⟩ := hv
          exact simplexPoint_apply h4 hnd hle t i
        · rw [hrange v hv]
          exact (mem_faceSet.1 (simplexPoint_mem_faceSet h4 hle (List.Subset.refl l) t)).2 v
            fun hvl => hv (by
              obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hvl
              exact ⟨⟨i, h4 ▸ hi⟩, Fin.ext ((List.getD_eq_getElem _ _ hi).trans hiv)⟩)
      · exact absurd (mem_iUnion₂.2 ⟨k, ⟨hk, hkl⟩, mem_faceSet.2 hxk⟩) hx
  obtain ⟨-, hmul⟩ := hgen σ (σ.continuous.isClosedEmbedding hinj).isEmbedding hnhds
  obtain ⟨a, ha⟩ := hmul z hz
  set e := signOf (s.getD ((tetraList c).idxOf l) false) with he
  refine ⟨a * e, ha.trans (HomologousRel.symm ?_)⟩
  have he' : e * e = 1 := by rw [he]; cases s.getD ((tetraList c).idxOf l) false <;> rfl
  have h1 := hchain.zsmul (a * e)
  rwa [hσl, smul_smul, mul_assoc, he', mul_one, Finsupp.smul_single, smul_eq_mul, mul_one] at h1

/-- A point with positive weights at all labels of a tetrahedron is in the interior. -/
theorem mem_manifoldInterior_of_pos (hd : IsTetrahedronList c)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) {l : List ℕ}
    (hl : l ∈ tetraList c) {p : tetrahedraSpace c}
    (hpos : ∀ v : Fin (c.1 + 1), (v : ℕ) ∈ l → 0 < (p : Fin (c.1 + 1) → ℝ) v) :
    p ∈ Canon.manifoldInterior 3 (tetrahedraSpace c) := by
  obtain ⟨k₀, hk₀, hmem, hinc, h4⟩ := exists_member_of_mem_tetraList hd hl
  by_contra hp'
  have hp'' : p ∈ Canon.manifoldBoundary 3 (tetrahedraSpace c) := hp'
  rw [← hM.boundary_eq_other, ← Subtype.val_injective.mem_set_image (s := TopManifold.boundary 3
    (tetrahedraSpace c)), ← tetrahedraSpace_sideList hM] at hp''
  obtain ⟨u, hu, hpu⟩ := mem_tetrahedraSpace.1 hp''
  obtain ⟨a, b, e, -, -, rfl⟩ := mem_sideList.1 hu
  have hsub : l ⊆ [a, b, e] := fun v hv => by
    have hv' := ((hd k₀ hk₀).2.2 v ((hmem v).1 hv)).2
    by_contra hno
    exact (hpos ⟨v, Nat.lt_succ_of_le hv'⟩ hv).ne' (hpu.2 _ hno)
  have := (List.Nodup.subperm (hinc.imp fun a => a.ne) hsub).length_le
  simp [h4] at this

/-- **Inside a tetrahedron is inside the manifold.** -/
theorem exists_point_mem_interior (hd : IsTetrahedronList c)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) {l : List ℕ}
    (hl : l ∈ tetraList c) (s : List Bool) :
    ∃ p : tetrahedraSpace c, (∀ v : Fin (c.1 + 1), (v : ℕ) ∈ l →
        0 < (p : Fin (c.1 + 1) → ℝ) v) ∧
      p ∈ Canon.manifoldInterior 3 (tetrahedraSpace c) := by
  obtain ⟨p, hpos, -, -⟩ := exists_point_signChain hd hl s
  exact ⟨p, hpos, mem_manifoldInterior_of_pos hd hM hl hpos⟩

/-- **The chain of the signed tetrahedra orients the interior.** -/
theorem exists_isOrientation_signChain (hd : IsTetrahedronList c)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c))
    [PreconnectedSpace (tetrahedraSpace c)] (hne : tetraList c ≠ []) {s : List Bool}
    (hb : boundsTest (tetraList c) s (sideList c) = true) :
    ∃ O, IsOrientation O ∧ MapsOrientation
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldInterior 3 (tetrahedraSpace c), tetrahedraSpace c)) O
      fun z x => HomologousRel {x}ᶜ z (signChain c s) := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨p, hpos, -, hp⟩ := exists_point_signChain hd hl s
  have hside : ∀ x : Canon.manifoldInterior 3 (tetrahedraSpace c),
      (x.1 : Fin (c.1 + 1) → ℝ) ∉ tetrahedraSpace (c.1, sideList c) := fun x hx => by
    rw [tetrahedraSpace_sideList hM, Subtype.val_injective.mem_set_image,
      hM.boundary_eq_other] at hx
    exact hx x.2
  have hpi : p ∈ Canon.manifoldInterior 3 (tetrahedraSpace c) :=
    mem_manifoldInterior_of_pos hd hM hl hpos
  let ι : C(Canon.manifoldInterior 3 (tetrahedraSpace c), tetrahedraSpace c) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have : PreconnectedSpace (Canon.manifoldInterior 3 (tetrahedraSpace c)) :=
    isPreconnected_iff_preconnectedSpace.1
      hM.toOther.isPreconnected_manifoldInterior
  have := hM.t2Space
  refine exists_isOrientation_of_relativeCycle three_ne_zero (ι := ι)
    Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal ?_ (fun y => ?_) (p := ⟨p, hpi⟩)
    fun z hz => hp z hz
  · exact LowDimensionalTopology.exists_chart_manifoldInterior
  · have hsub : tetrahedraSpace (c.1, sideList c) ⊆ tetrahedraSpace c := fun q hq => by
      rw [tetrahedraSpace_sideList hM] at hq
      obtain ⟨r, -, rfl⟩ := hq
      exact r.2
    rw [boundary_signChain hd hb ⟨Set.inclusion hsub, continuous_inclusion hsub⟩ fun _ => rfl]
    refine singularChainPush_mem_singularChainsIn_of_forall 2
      (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C(tetrahedraSpace (c.1, sideList c), tetrahedraSpace c)) (fun q => ?_) _
    show Set.inclusion hsub q ≠ ι y
    exact fun hq => hside y (by
      rw [show y.1 = Set.inclusion hsub q from hq.symm]
      exact q.2)

end LowDimensionalTopology.BoundarySign
