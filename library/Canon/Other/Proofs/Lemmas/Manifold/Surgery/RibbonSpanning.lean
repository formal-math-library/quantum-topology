import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertShells
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeBoundaryChain
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShift
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCurve
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSurface

/-!
# Seifert chains made of ribbons

Space off a link is embedded in a triangulated manifold off a subcomplex. If loops of ribbon
cycles generate the cycles of a thin shell about the subcomplex, those that bound there left
aside, every component bounds the sum of a combination of the surfaces of the others, a chain of
high weight off the subcomplex and off given points, and a chain near the subcomplex. In thin
tubes the last one can be changed so that the boundary is a longitude with meridians.

## Main results

* `Canon.pushChain_injective_of_isEmbedding`, `Canon.exists_pushChain_eq_of_subset_range`;
* `Canon.SmoothTriangulation.exists_spanning_of_ribbons`;
* `Canon.FieldDegree.exists_completion_tubeBoundary`;
* `Canon.SmoothTriangulation.exists_seifert_of_ribbons`.
-/

noncomputable section

open Set Function Module
open scoped Manifold

namespace Canon

section Lift

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {g : C(Y, X)}

/-- An embedding is injective on chains. -/
theorem pushChain_injective_of_isEmbedding (hg : Topology.IsEmbedding g) (n : ℕ) :
    Injective (pushChain g n) := by
  let e : Y ≃ₜ range g := hg.toHomeomorph
  let ge : C(Y, range g) := ⟨e, e.continuous⟩
  let es : C(range g, Y) := ⟨e.symm, e.symm.continuous⟩
  have key : ∀ p, pushChain es n (pushChain ge n p) = p := fun p => by
    rw [← pushChain_comp, show es.comp ge = ContinuousMap.id Y from
      ContinuousMap.ext fun y => e.symm_apply_apply y, pushChain_id]
  intro p p' hp
  rw [← key p, ← key p']
  refine congrArg _ (pushChain_subtypeInclusion_injective (range g) ?_)
  rw [← pushChain_comp, ← pushChain_comp]
  exact hp

/-- A chain in the range of an embedding is the image of a chain over it. -/
theorem exists_pushChain_eq_of_subset_range (hg : Topology.IsEmbedding g) {V : Set X}
    (hV : V ⊆ range g) {c : singularChains X n} (hc : c ∈ chainsWithin V n) :
    ∃ r ∈ chainsWithin (g ⁻¹' V) n, pushChain g n r = c := by
  let e : Y ≃ₜ range g := hg.toHomeomorph
  let back : C(↥V, Y) := (⟨e.symm, e.symm.continuous⟩ : C(range g, Y)).comp
    ⟨inclusion hV, continuous_inclusion hV⟩
  have hback : g.comp back = subtypeInclusion V := ContinuousMap.ext fun p =>
    congrArg Subtype.val (e.apply_symm_apply (inclusion hV p))
  obtain ⟨c', rfl⟩ := exists_pushChain_eq hc
  refine ⟨pushChain back n c', pushChain_mem back (fun p => ?_) c', ?_⟩
  · change g (back p) ∈ V
    rw [show g (back p) = (p : X) from DFunLike.congr_fun hback p]
    exact p.2
  · rw [← pushChain_comp, hback]

end Lift

namespace SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [Nonempty M]
  {T T' : SmoothTriangulation 3 M} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)} {δ : ℝ} {Z : Set (EuclideanSpace ℝ (Fin 3))} {g : C(↥Z, M)}
  {κ : Type} [Fintype κ] {R : κ → RibbonCycle F C δ} {P : κ → Prop} {ε a b l₀ lam : ℝ}

open FieldDegree

/-- Ribbon cycles whose loops generate the thin shell give every component of a link off the
domain a spanning chain: a combination of their surfaces, without those whose loops bound in the
shell, a chain of high weight off the given points and a chain of low weight. -/
theorem exists_spanning_of_ribbons (L : Link) (hZ : IsOpen Z) (hg : Topology.IsEmbedding g)
    (hpos : ∀ x, 0 < (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g x))
        (hLZ : ∀ j t, L.curve j t ∉ Z)
    (hclosed : IsClosed (Subtype.val '' {x : ↥Z | ε ≤
        (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g x)}))
    (hεrange : (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹' Ioo 0 ε ⊆ range g)
    (ha : 0 ≤ a) (hlam : lam ∈ Ioo a b) (hb : b ≤ 1)
        (habrange : (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹' Ioo a b ⊆ range g)
    (hl : l₀ ∈ Icc (0 : ℝ) 1) (hlam' : lam ∈ Icc (0 : ℝ) 1)
    (hgen : ∀ c ∈ chainsWithin ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹' Ioo 0 ε)
        1, singularBoundary M 0 c = 0 →
      ∃ n : κ → ℤ, ∃ d ∈ chainsWithin ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹'
          Ioo 0 ε) 2,
        singularBoundary M 1 d = c - ∑ k, n k • (pathSimplex ((R k).loopEdge hl)).toChain)
    (hnull : ∀ k, ¬P k → ∃ d ∈ chainsWithin ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C))
        ⁻¹' Ioo 0 ε) 2,
      singularBoundary M 1 d = (pathSimplex ((R k).loopEdge hl)).toChain)
    (hrange : ∀ k, P k → image2 (R k).loop (uIcc l₀ lam) (Icc 0 1) ⊆ range g)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Q.Finite)
    (hQloop : ∀ k, P k → ∀ x : ↥Z, (x : (EuclideanSpace ℝ (Fin 3))) ∈ Q → ∀ t ∈ Icc (0 : ℝ) 1, g x
        ≠ (R k).loop lam t)
    (i : Fin L.numComponents) :
    ∃ n : κ → ℤ, (∀ k, ¬P k → n k = 0) ∧
      ∃ rib : κ → singularChains ↥Z 2,
        (∀ k, rib k ∈ chainsWithin (g ⁻¹' image2 (R k).loop (uIcc l₀ lam) (Icc 0 1)) 2 ∧
          (P k → pushChain g 2 (rib k) = (R k).surface hl hlam')) ∧
      ∃ S ∈ chainsWithin (Subtype.val '' {x : ↥Z | a <
          (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g x)} \ Q) 2,
      ∃ D ∈ chainsWithin (Subtype.val '' {x : ↥Z | ε ≤
          (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g x)})ᶜ 2,
        singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
            ((∑ k, n k • pushChain (subtypeInclusion Z) 2 (rib k)) + S + D) =
          (curveEdge (L.curve i) (L.smooth i).continuous).toChain := by
  classical
  let κ' := {k // P k}
  choose r hr hrs using fun k : κ' => exists_pushChain_eq_of_subset_range hg (hrange k k.2)
    ((R k).surface_mem_chainsWithin hl hlam')
  have hz : ∀ l (hl' : l ∈ Icc (0 : ℝ) 1), l ∈ uIcc l₀ lam → ∀ k : κ', ∃ z : singularChains ↥Z 1,
      z ∈ chainsWithin (g ⁻¹' ((R k).loop l '' Icc 0 1)) 1 ∧
        pushChain g 1 z = (pathSimplex ((R k).loopEdge hl')).toChain := fun l hl' hu k =>
    exists_pushChain_eq_of_subset_range hg
      ((image_subset_image2_right hu).trans (hrange k k.2)) (toChain_mem_chainsOf (by
        rintro _ ⟨t, rfl⟩
        exact mem_image_of_mem _ (Subtype.coe_prop _)))
  choose z' hz' hz'g using hz l₀ hl left_mem_uIcc
  choose z hzm hzg using hz lam hlam' right_mem_uIcc
  have hbd : ∀ k, singularBoundary ↥Z 1 (r k) = z k - z' k := fun k =>
    pushChain_injective_of_isEmbedding hg 1 (by
      rw [pushChain_singularBoundary, hrs, RibbonCycle.singularBoundary_surface, map_sub, hzg,
        hz'g])
  have hgen' : ∀ c ∈ chainsWithin (T'.weightShell (Finset.univ.filter fun v => ¬F v ⊆ C) 0 ε) 1,
      singularBoundary M 0 c = 0 →
      ∃ m : κ' → ℤ, ∃ d ∈ chainsWithin (T'.weightShell (Finset.univ.filter fun v => ¬F v ⊆ C) 0 ε)
          2,
        singularBoundary M 1 d = c - ∑ k, m k • pushChain g 1 (z' k) := by
    intro c hc hc0
    obtain ⟨m, d, hd, hdb⟩ := hgen c hc hc0
    choose e he heb using hnull
    refine ⟨fun k => m k, d + ∑ k : {k // ¬P k}, m k • e k k.2,
      add_mem hd (sum_mem fun k _ => zsmul_mem (he k k.2) _), ?_⟩
    rw [← Fintype.sum_subtype_add_sum_subtype P
      fun k => m k • (pathSimplex ((R k).loopEdge hl)).toChain] at hdb
    simp only [map_add, map_sum, map_zsmul, heb, hdb, hz'g]
    abel
  have hW : IsOpen (Subtype.val '' {x : ↥Z | a < (T'.offWeight
      (Finset.univ.filter fun v => ¬F v ⊆ C)) (g x)}) :=
    hZ.isOpenMap_subtype_val _ (isOpen_lt continuous_const
      ((continuous_offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)).comp g.continuous))
  have hzQ : ∀ k, pushChain (subtypeInclusion Z) 1 (z k) ∈
      chainsWithin (Subtype.val '' {x : ↥Z | a < (T'.offWeight
          (Finset.univ.filter fun v => ¬F v ⊆ C)) (g x)} \ Q) 1 := fun k =>
    pushChain_mem_chainsWithin (subtypeInclusion Z) (fun x hx => by
      obtain ⟨t, ht, e⟩ := hx
      refine ⟨mem_image_of_mem _ (?_ : a < (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C))
          (g x)), fun hxQ => hQloop k k.2 x hxQ t ht e.symm⟩
      rw [← e, (R k).offWeight_loop hlam']
      exact hlam.1) (hzm k)
  have hz₀ : ∀ k, pushChain (subtypeInclusion Z) 1 (z k) ∈ chainsWithin (Subtype.val ''
      {x : ↥Z | a < ∑ v ∈ (Finset.univ.filter fun v => ¬F v ⊆ C), T'.weights (g x) v} \ ⋃ s ∈
          (∅ : Finset κ'), (∅ : Set (EuclideanSpace ℝ (Fin 3)))) 1 :=
    fun k => by
      refine chainsWithin_mono ?_ (hzQ k)
      exact fun x hx => ⟨hx.1, by simp⟩
  obtain ⟨n, S, hS, D, hD, hSb, -, htot⟩ := FieldDegree.exists_spanning_of_shells
    T'.toTriangulation (Finset.univ.filter fun v => ¬F v ⊆ C) L (κ := κ') (ι := κ') (I := ∅)
        (R := fun _ => ∅) (K := fun _ => ∅)
    (ε := ε) (a := a) (b := b) (z' := z') (z := z) (ribbon := r) hZ hg hpos hclosed
    (fun j t h => (hLZ j t h).elim) hεrange ha (hlam.1.trans hlam.2) hb habrange hbd hgen'
    (fun s hs => absurd hs (Finset.notMem_empty s)) (by simp [Set.PairwiseDisjoint, Set.Pairwise])
    hz₀ i
  have hzn : -∑ k, n k • pushChain (subtypeInclusion Z) 1 (z k) ∈
      chainsWithin (Subtype.val '' {x : ↥Z | a < (T'.offWeight
          (Finset.univ.filter fun v => ¬F v ⊆ C)) (g x)} \ Q) 1 :=
    neg_mem (sum_mem fun k _ => zsmul_mem (hzQ k) _)
  obtain ⟨S', hS', hS'b⟩ := exists_boundary_eq_off_finite (n := 0) hW hQ
    (by rw [finrank_euclideanSpace_fin]; omega) hzn
    (chainsWithin_mono sdiff_subset hS) hSb
  refine ⟨fun k => if h : P k then n ⟨k, h⟩ else 0, fun k hk => dif_neg hk,
    fun k => if h : P k then r ⟨k, h⟩ else 0, fun k => ⟨?_, fun h => ?_⟩, S', hS', D, hD, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [hr ⟨k, h⟩, zero_mem _]
  · dsimp only
    rw [dif_pos h]
    exact hrs ⟨k, h⟩
  · rw [← Fintype.sum_subtype_add_sum_subtype P, Finset.sum_eq_zero (s := Finset.univ)
      (f := fun k : {k // ¬P k} => _) fun k _ => by dsimp only; rw [dif_neg k.2, zero_smul],
      add_zero]
    have e : ∀ k : κ', (if h : P k.1 then n ⟨k, h⟩ else 0) • pushChain (subtypeInclusion Z) 2
        (if h : P k.1 then r ⟨k, h⟩ else 0) = n k • pushChain (subtypeInclusion Z) 2 (r k) :=
      fun k => by rw [dif_pos k.2, dif_pos k.2]
    rw [Finset.sum_congr rfl fun k _ => e k]
    rw [map_add, map_add, hS'b, ← hSb, ← map_add, ← map_add]
    exact htot

end SmoothTriangulation

namespace FieldDegree

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}

/-- A completion in the open tubes and an open set of the complement apart from them becomes one
in the collars and that set that makes the boundary a longitude with meridians, if this cycle
bounds in the complement. -/
theorem exists_completion_tubeBoundary (hτ : L.IsOpenTubeFamily τ) {i : Fin L.numComponents}
    {c : Fin L.numComponents → ℤ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h₀ : ∃ S₀ ∈ chainsWithin L.complement 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S₀ =
        tubeBoundary hτ i c r)
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hWL : W ⊆ L.complement)
        (hdis : Disjoint (openTubes τ) W)
    {S D : singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hS : S ∈ chainsWithin L.complement 2)
    (hD : D ∈ chainsWithin (openTubes τ ∪ W) 2)
    (hSD : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S + D) =
      (curveEdge (L.curve i) (L.smooth i).continuous).toChain) :
    ∃ D' ∈ chainsWithin (tubeCollars τ ∪ W) 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S + D') = tubeBoundary hτ i c r := by
  obtain ⟨S₀, hS₀, h₀⟩ := h₀
  obtain ⟨d, hd, w', hw', rfl⟩ : ∃ d ∈ chainsWithin (openTubes τ) 2,
      ∃ w' ∈ chainsWithin W 2, d + w' = D := by
    refine AddSubgroup.mem_sup.1 (chainsOf_le (fun σ hσ => ?_) hD :
      D ∈ chainsWithin (openTubes τ) 2 ⊔ chainsWithin W 2)
    rcases (isPreconnected_range σ.continuous).subset_or_subset (isOpen_openTubes hτ) hW hdis hσ
      with h | h
    exacts [AddSubgroup.mem_sup_left (toChain_mem_chainsOf h),
      AddSubgroup.mem_sup_right (toChain_mem_chainsOf h)]
  obtain ⟨w, hw, hwb⟩ := exists_boundary_eq_sub_tubeBoundary hτ hr hr1 hS₀ h₀
    (add_mem hS (chainsWithin_mono hWL hw')) hd (by rw [← hSD]; congr 1; abel)
  refine ⟨w' - w, sub_mem (chainsWithin_mono subset_union_right hw')
    (chainsWithin_mono subset_union_left hw), ?_⟩
  rw [← add_sub_assoc, map_sub, hwb, add_sub_cancel_right]

end FieldDegree

namespace SmoothTriangulation

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [Nonempty M]
  {T T' : SmoothTriangulation 3 M} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)} {δ : ℝ} {Z : Set (EuclideanSpace ℝ (Fin 3))} {g : C(↥Z, M)}
  {κ : Type} [Fintype κ] {R : κ → RibbonCycle F C δ} {P : κ → Prop} {ε a b l₀ lam : ℝ}

/-- If the points of low weight lie in thin tubes of the link and an open set apart from them,
ribbon cycles that generate the thin shell give every component a Seifert chain with boundary
exactly a longitude with meridians: surfaces of ribbons, a chain of high weight off the given
points and a chain in the collars and that open set. -/
theorem exists_seifert_of_ribbons {L : Link} {τ : Fin L.numComponents → ℝ × ℂ →
    (EuclideanSpace ℝ (Fin 3))}
    (hτ : L.IsOpenTubeFamily τ) {c : Fin L.numComponents → Fin L.numComponents → ℤ} {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (h₀ : ∀ i, ∃ S₀ ∈ chainsWithin L.complement 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S₀ = tubeBoundary hτ i (c i) r)
    (hZ : IsOpen Z) (hg : Topology.IsEmbedding g) (hpos : ∀ x, 0 <
        (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g x))
    (hZL : Z ⊆ L.complement) (hclosed : IsClosed (Subtype.val ''
        {x : ↥Z | ε ≤ (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g x)}))
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hWL : W ⊆ L.complement)
        (hdis : Disjoint (openTubes τ) W)
    (hlow : (Subtype.val '' {x : ↥Z | ε ≤ (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C))
        (g x)})ᶜ ⊆ openTubes τ ∪ W)
    (hεrange : (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹' Ioo 0 ε ⊆ range g)
    (ha : 0 ≤ a) (hlam : lam ∈ Ioo a b) (hb : b ≤ 1)
        (habrange : (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹' Ioo a b ⊆ range g)
    (hl : l₀ ∈ Icc (0 : ℝ) 1) (hlam' : lam ∈ Icc (0 : ℝ) 1)
    (hgen : ∀ c ∈ chainsWithin ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹' Ioo 0 ε)
        1, singularBoundary M 0 c = 0 →
      ∃ n : κ → ℤ, ∃ d ∈ chainsWithin ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹'
          Ioo 0 ε) 2,
        singularBoundary M 1 d = c - ∑ k, n k • (pathSimplex ((R k).loopEdge hl)).toChain)
    (hnull : ∀ k, ¬P k → ∃ d ∈ chainsWithin ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C))
        ⁻¹' Ioo 0 ε) 2,
      singularBoundary M 1 d = (pathSimplex ((R k).loopEdge hl)).toChain)
    (hrange : ∀ k, P k → image2 (R k).loop (uIcc l₀ lam) (Icc 0 1) ⊆ range g)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Q.Finite)
    (hQloop : ∀ k, P k → ∀ x : ↥Z, (x : (EuclideanSpace ℝ (Fin 3))) ∈ Q → ∀ t ∈ Icc (0 : ℝ) 1, g x
        ≠ (R k).loop lam t)
    (i : Fin L.numComponents) :
    ∃ n : κ → ℤ, (∀ k, ¬P k → n k = 0) ∧
      ∃ rib : κ → singularChains ↥Z 2,
        (∀ k, rib k ∈ chainsWithin (g ⁻¹' image2 (R k).loop (uIcc l₀ lam) (Icc 0 1)) 2 ∧
          (P k → pushChain g 2 (rib k) = (R k).surface hl hlam')) ∧
      ∃ S ∈ chainsWithin (Subtype.val '' {x : ↥Z | a <
          (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g x)} \ Q) 2,
      ∃ D ∈ chainsWithin (tubeCollars τ ∪ W) 2,
        singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
            ((∑ k, n k • pushChain (subtypeInclusion Z) 2 (rib k)) + S + D) =
          tubeBoundary hτ i (c i) r := by
  obtain ⟨n, hn, rib, hrib, S, hS, D, hD, hSD⟩ := exists_spanning_of_ribbons L hZ hg hpos
    (fun j t h => hZL h (mem_iUnion.2 ⟨j, t, rfl⟩)) hclosed hεrange ha hlam hb habrange hl hlam'
    hgen hnull hrange hQ hQloop i
  have hSL : (∑ k, n k • pushChain (subtypeInclusion Z) 2 (rib k)) + S ∈
      chainsWithin L.complement 2 :=
    add_mem (sum_mem fun k _ => zsmul_mem (chainsWithin_mono hZL
      (pushChain_mem (subtypeInclusion Z) (fun p => p.2) _)) _)
      (chainsWithin_mono (fun x hx => by
        obtain ⟨⟨x, hxZ⟩, -, rfl⟩ := hx.1
        exact hZL hxZ) hS)
  obtain ⟨D', hD', hb'⟩ := exists_completion_tubeBoundary hτ hr hr1 (h₀ i) hW hWL hdis hSL
    (chainsWithin_mono hlow hD) hSD
  exact ⟨n, hn, rib, hrib, S, hS, D', hD', hb'⟩

end SmoothTriangulation

end Canon

end
