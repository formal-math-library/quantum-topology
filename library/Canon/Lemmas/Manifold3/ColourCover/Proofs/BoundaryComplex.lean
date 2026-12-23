/-
A triangulation of the boundary components of a compact three-manifold that are not tori.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.Triangulation.Subcomplex
import Canon.Manifold3.VirtualFibringCriterion.Proofs.EulerCount

/-!
# The boundary is a subcomplex

In a triangulation of a compact three-manifold a boundary point is positive on at most three
vertices, an open triangle with one boundary point consists of boundary points, and every boundary
point is in the closure of such a triangle, all by invariance of domain.  So the boundary, and the
union of its components of any kind, is the union of triangles.

## Main results

* `Manifold3.BoundaryComplex.exists_complex`.
-/

noncomputable section

open Set Topology TopManifold
open AbstractSimplicialComplex (closedFace)

namespace Manifold3.BoundaryComplex

variable {N : Type} [TopologicalSpace N] (hN : IsTopologicalManifold 3 N) (T : TriangulationB N)

include hN

/-- The boundary is closed. -/
theorem isClosed_boundary : IsClosed (boundary 3 N) :=
  isClosed_boundary_of_forall_exists_chart fun x => hN.exists_halfSpace_chart x

omit hN in
/-- A boundary point is positive on at most three vertices. -/
theorem card_le_three {x : N} (hx : x ∈ boundary 3 N) {s : Finset (Fin T.numVertices)}
    (hs : ∀ i ∈ s, 0 < (T.toHomeomorph.symm x).1 i) : s.card ≤ 3 := by
  classical
  by_contra hlt
  obtain ⟨u, hu, hu4⟩ := Finset.exists_subset_card_eq (s := s) (show 4 ≤ s.card by omega)
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (show 0 < u.card by omega)
  have hu3 : (u.erase d).card = 3 := by rw [Finset.card_erase_of_mem hd, hu4]
  obtain ⟨Φ, hΦ, hΦ0⟩ := hx
  let y := T.toHomeomorph.symm x
  obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 y.2
  have huf : ∀ i ∈ u, i ∈ f := fun i hi =>
    AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hyf (hs i (hu hi)).ne'
  -- move within the simplex in three directions
  let σ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (↥(u.erase d) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_coe, hu3])
  let P : (↥(u.erase d) → ℝ) → Fin T.numVertices → ℝ := fun q i =>
    if h : i ∈ u.erase d then y.1 i + q ⟨i, h⟩
    else if i = d then y.1 i - ∑ j, q j else y.1 i
  have hPc : Continuous P := continuous_pi fun i => by
    simp only [P]
    split_ifs <;> fun_prop
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := {w | ∀ i ∈ u, 0 < P (σ w) i}
  have hΩ : IsOpen Ω := by
    simp only [Ω, ofPred_forall]
    exact isOpen_biInter_finset fun i _ =>
      isOpen_lt continuous_const ((continuous_apply i).comp (hPc.comp σ.continuous))
  have hP : ∀ w ∈ Ω, P (σ w) ∈ closedFace f := fun w hw => by
    have hout : ∀ i, i ∉ u → P (σ w) i = y.1 i := fun i hi => by
      simp only [P]
      rw [dif_neg fun h => hi (Finset.mem_of_mem_erase h), if_neg fun h : i = d => hi (h ▸ hd)]
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · by_cases hi : i ∈ u
      · exact (hw i hi).le
      · rw [hout i hi]
        exact hyf.1.1 i
    · rw [← Finset.sum_add_sum_compl u, Finset.sum_congr rfl fun i hi =>
        hout i (Finset.mem_compl.1 hi), ← Finset.add_sum_erase u _ hd,
        ← Finset.sum_coe_sort (u.erase d)]
      have e1 : P (σ w) d = y.1 d - ∑ j, σ w j := by simp [P]
      have e2 : ∀ j : ↥(u.erase d), P (σ w) j = y.1 j + σ w j := fun j => dif_pos j.2
      simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_coe_sort (u.erase d) y.1]
      have h1 := hyf.1.2
      rw [← Finset.sum_add_sum_compl u, ← Finset.add_sum_erase u _ hd] at h1
      linarith
    · rw [hout i fun h => hi (huf i h)]
      exact hyf.2 i hi
  let G : EuclideanSpace ℝ (Fin 3) → N := fun w => if hw : w ∈ Ω then
    T.toHomeomorph ⟨P (σ w), mem_biUnion hf (hP w hw)⟩ else x
  have hG : ∀ w ∈ Ω, (T.toHomeomorph.symm (G w)).1 = P (σ w) := fun w hw => by simp [G, hw]
  have hGc : ContinuousOn G Ω := by
    have h : ContinuousOn (fun w => T.toHomeomorph.symm (G w)) Ω :=
      IsInducing.subtypeVal.continuousOn_iff.2 ((hPc.comp σ.continuous).continuousOn.congr hG)
    exact (T.toHomeomorph.continuous.comp_continuousOn h).congr fun w _ => by simp
  have hP0 : P (σ 0) = y.1 := funext fun i => by
    simp only [P, map_zero]
    split_ifs <;> simp
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω := fun i hi => by
    rw [hP0]
    exact hs i (hu hi)
  have hG0 : G 0 = x := by
    apply T.toHomeomorph.symm.injective
    exact Subtype.ext ((hG 0 h0).trans hP0)
  -- an open set of space inside the half-space, about a point of its edge
  have hO : IsOpen (Ω ∩ G ⁻¹' Φ.source) := hGc.isOpen_inter_preimage hΩ Φ.open_source
  let H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w => (Φ (G w)).1
  have hHc : ContinuousOn H (Ω ∩ G ⁻¹' Φ.source) :=
    continuous_subtype_val.comp_continuousOn
      (Φ.continuousOn.comp (hGc.mono inter_subset_left) fun w hw => hw.2)
  have hHi : InjOn H (Ω ∩ G ⁻¹' Φ.source) := fun w hw w' hw' e => by
    have e' := congrArg (fun z => (T.toHomeomorph.symm z).1) (Φ.injOn hw.2 hw'.2 (Subtype.ext e))
    simp only [hG w hw.1, hG w' hw'.1] at e'
    refine σ.injective (funext fun j => ?_)
    have := congrFun e' j.1
    simp only [P, dif_pos j.2] at this
    linarith
  have hmem : (Φ x).1 ∈ H '' (Ω ∩ G ⁻¹' Φ.source) :=
    ⟨0, ⟨h0, by rw [mem_preimage, hG0]; exact hΦ⟩, by simp [H, hG0]⟩
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 (Brouwer.isOpen_image_of_injOn hO hHc hHi) _ hmem
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  obtain ⟨w, -, hw⟩ := hball (show (Φ x).1 - (r / 2) • e₀ ∈ Metric.ball (Φ x).1 r by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith)
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hw
  simp only [H, e₀, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
    smul_eq_mul, mul_one, hΦ0] at h
  linarith [(Φ (G w)).2]

/-- An open triangle with a boundary point lies, with its sides, in the boundary. -/
theorem simplex_subset_boundary {x : N} (hx : x ∈ boundary 3 N) {t : Finset (Fin T.numVertices)}
    (ht : t ∈ T.faces) (h3 : t.card = 3) (hpos : ∀ i ∈ t, 0 < (T.toHomeomorph.symm x).1 i) :
    T.simplex t ⊆ boundary 3 N := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  set R := ↥(⋃ s ∈ T.faces, closedFace s)
  set coord : N → Fin T.numVertices → ℝ := fun z => (T.toHomeomorph.symm z).1
  have hcc : Continuous coord := continuous_subtype_val.comp T.toHomeomorph.symm.continuous
  -- a boundary point positive on the triangle vanishes elsewhere
  have hzero : ∀ z ∈ boundary 3 N, (∀ i ∈ ({a, b, c} : Finset _), 0 < coord z i) →
      ∀ i, i ∉ ({a, b, c} : Finset _) → coord z i = 0 := fun z hz hzp i hi => by
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm z).2
    by_contra hne
    have := card_le_three T hz (s := insert i {a, b, c}) fun j hj => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact (hzs.1.1 j).lt_of_ne (Ne.symm hne)
      · exact hzp j hj
    rw [Finset.card_insert_of_notMem hi, h3] at this
    omega
  have hsum : ∀ z : N, (∀ i, i ∉ ({a, b, c} : Finset _) → coord z i = 0) →
      coord z a + coord z b + coord z c = 1 := fun z hz => by
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm z).2
    rw [← hzs.1.2, ← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun i _ hi => hz i hi,
      Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  let Ω : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  let A : ℝ × ℝ → Fin T.numVertices → ℝ := fun p i =>
    if i = a then p.1 else if i = b then p.2 else if i = c then 1 - p.1 - p.2 else 0
  have hA : ∀ p, p ∈ closure Ω → A p ∈ closedFace ({a, b, c} : Finset _) := fun p hp => by
    have hp' : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := by
      refine closure_minimal (s := Ω) (t := {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1})
        (fun q ⟨h1, h2, h3⟩ => ⟨h1.le, h2.le, h3.le⟩) ?_ hp
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have hz : ∀ i, i ∉ ({a, b, c} : Finset _) → A p i = 0 := fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [A, hi.1, hi.2.1, hi.2.2]
    refine ⟨⟨fun i => ?_, ?_⟩, hz⟩
    · simp only [A]
      split_ifs <;> linarith
    · rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun i _ hi => hz i hi,
        Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
      simp [A, hab.symm, hac.symm, hbc.symm]
  let G : ℝ × ℝ → N := fun p => if hp : p ∈ closure Ω then
    T.toHomeomorph ⟨A p, mem_biUnion ht (hA p hp)⟩ else x
  have hG : ∀ p ∈ closure Ω, coord (G p) = A p := fun p hp => by simp [coord, G, hp]
  have hGc : ContinuousOn G (closure Ω) := by
    have h : ContinuousOn (fun p => T.toHomeomorph.symm (G p)) (closure Ω) :=
      IsInducing.subtypeVal.continuousOn_iff.2
        ((show Continuous A from continuous_pi fun i => by
          simp only [A]
          split_ifs <;> fun_prop).continuousOn.congr hG)
    exact (T.toHomeomorph.continuous.comp_continuousOn h).congr fun p _ => by simp
  have hGΩ : ∀ p ∈ Ω, ∀ i ∈ ({a, b, c} : Finset _), 0 < coord (G p) i := fun p hp i hi => by
    rw [hG p (subset_closure hp)]
    obtain ⟨h1, h2, h3⟩ := hp
    simp only [A]
    split_ifs with k1 k2 k3
    · exact h1
    · exact h2
    · linarith
    · simp [k1, k2, k3] at hi
  have hinv : ∀ z : N, (∀ i, i ∉ ({a, b, c} : Finset _) → coord z i = 0) →
      (coord z a, coord z b) ∈ closure Ω → G (coord z a, coord z b) = z := fun z hz hzΩ => by
    refine T.toHomeomorph.symm.injective (Subtype.ext (funext fun i => ?_))
    show coord (G _) i = coord z i
    rw [hG _ hzΩ]
    simp only [A]
    split_ifs with k1 k2 k3
    · rw [k1]
    · rw [k2]
    · rw [k3]; linarith [hsum z hz]
    · exact (hz i (by simp [k1, k2, k3])).symm
  -- the boundary points of the open triangle
  have hopen : IsOpen (Ω ∩ G ⁻¹' boundary 3 N) := by
    refine isOpen_iff_mem_nhds.2 fun p ⟨hp, hpb⟩ => ?_
    obtain ⟨ψ, hψ⟩ := exists_chart_boundary (n := 2) (⟨G p, hpb⟩ : boundary 3 N)
    let V : Set (boundary 3 N) := {z | ∀ i ∈ ({a, b, c} : Finset _), 0 < coord z i}
    have hV : IsOpen V := by
      simp only [V, ofPred_forall]
      exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const
        ((continuous_apply i).comp (hcc.comp continuous_subtype_val))
    let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
    let D : Set (ℝ × ℝ) := L '' (ψ '' (ψ.source ∩ V))
    have hD : IsOpen D := L.toHomeomorph.isOpenMap _
      (ψ.isOpen_image_of_subset_source (ψ.open_source.inter hV) inter_subset_left)
    let g : ℝ × ℝ → ℝ × ℝ := fun q =>
      (coord (ψ.symm (L.symm q)).1 a, coord (ψ.symm (L.symm q)).1 b)
    have hmaps : ∀ q ∈ D, L.symm q ∈ ψ.target ∧ ψ.symm (L.symm q) ∈ V := by
      rintro _ ⟨_, ⟨z, ⟨hz, hzV⟩, rfl⟩, rfl⟩
      rw [L.symm_apply_apply, ψ.left_inv hz]
      exact ⟨ψ.map_source hz, hzV⟩
    have hgc : ContinuousOn g D := by
      have h : ContinuousOn (fun q => coord (ψ.symm (L.symm q)).1) D :=
        (hcc.comp continuous_subtype_val).comp_continuousOn
          (ψ.continuousOn_symm.comp L.symm.continuous.continuousOn fun q hq => (hmaps q hq).1)
      exact ((continuous_apply a).comp_continuousOn h).prodMk
        ((continuous_apply b).comp_continuousOn h)
    have hmemΩ : ∀ z : boundary 3 N, z ∈ V → (coord z.1 a, coord z.1 b) ∈ Ω := fun z hz => by
      have hs := hsum z.1 (hzero z.1 z.2 hz)
      exact ⟨hz a (by simp), hz b (by simp), by linarith [hz c (by simp)]⟩
    have hgi : InjOn g D := fun q hq q' hq' e => by
      refine L.symm.injective (ψ.symm.injOn (hmaps q hq).1 (hmaps q' hq').1 (Subtype.ext ?_))
      have h1 := hinv _ (hzero _ (ψ.symm (L.symm q)).2 (hmaps q hq).2)
        (subset_closure (hmemΩ _ (hmaps q hq).2))
      have h2 := hinv _ (hzero _ (ψ.symm (L.symm q')).2 (hmaps q' hq').2)
        (subset_closure (hmemΩ _ (hmaps q' hq').2))
      exact h1.symm.trans ((congrArg G e).trans h2)
    have hpV : (⟨G p, hpb⟩ : boundary 3 N) ∈ V := hGΩ p hp
    refine Filter.mem_of_superset ((Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hD hgc hgi).mem_nhds
      ⟨L (ψ ⟨G p, hpb⟩), ⟨_, ⟨_, ⟨hψ, hpV⟩, rfl⟩, rfl⟩, ?_⟩) ?_
    · simp only [g, L.symm_apply_apply, ψ.left_inv hψ, hG p (subset_closure hp)]
      simp [A, hab.symm]
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨hmemΩ _ (hmaps q hq).2, ?_⟩
      rw [mem_preimage, hinv _ (hzero _ (ψ.symm (L.symm q)).2 (hmaps q hq).2)
        (subset_closure (hmemΩ _ (hmaps q hq).2))]
      exact (ψ.symm (L.symm q)).2
  have hclopen : Ω ⊆ G ⁻¹' boundary 3 N := by
    have hΩc : IsPreconnected Ω := by
      refine Convex.isPreconnected fun p hp q hq s r hs hr hsr => ?_
      obtain ⟨p1, p2, p3⟩ := hp
      obtain ⟨q1, q2, q3⟩ := hq
      simp only [Ω, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      rcases hs.lt_or_eq with hs' | rfl
      · refine ⟨?_, ?_, ?_⟩ <;> nlinarith
      · obtain rfl : r = 1 := by linarith
        simp [q1, q2, q3]
    have hxΩ : (coord x a, coord x b) ∈ Ω ∩ G ⁻¹' boundary 3 N := by
      have hz := hzero x hx hpos
      have hs := hsum x hz
      have hmem : (coord x a, coord x b) ∈ Ω :=
        ⟨hpos a (by simp), hpos b (by simp), by linarith [hpos c (by simp)]⟩
      exact ⟨hmem, by rw [mem_preimage, hinv x hz (subset_closure hmem)]; exact hx⟩
    intro p hp
    by_contra hpb
    have hc : IsOpen (Ω ∩ G ⁻¹' (boundary 3 N)ᶜ) :=
      (hGc.mono subset_closure).isOpen_inter_preimage hΩ (isClosed_boundary hN).isOpen_compl
    obtain ⟨q, -, hq1, hq2⟩ := hΩc _ _ hopen hc
      (fun q hq => (em (G q ∈ boundary 3 N)).imp (fun h => ⟨hq, h⟩) fun h => ⟨hq, h⟩)
      ⟨_, hxΩ.1, hxΩ⟩ ⟨p, hp, hp, hpb⟩
    exact hq2.2 hq1.2
  rintro _ ⟨w, hw, rfl⟩
  have hz : ∀ i, i ∉ ({a, b, c} : Finset _) → coord (T.toHomeomorph w) i = 0 := fun i hi => by
    simpa [coord] using hw.2 i hi
  have hwΩ : (coord (T.toHomeomorph w) a, coord (T.toHomeomorph w) b) ∈ closure Ω := by
    have hs := hsum _ hz
    have hn : ∀ i, 0 ≤ coord (T.toHomeomorph w) i := fun i => by simpa [coord] using hw.1.1 i
    set u := coord (T.toHomeomorph w) a
    set v := coord (T.toHomeomorph w) b
    let k : ℝ → ℝ × ℝ := fun s => (u + s * (1 / 3 - u), v + s * (1 / 3 - v))
    have hk : (u, v) = k 0 := by simp [k]
    rw [hk]
    have hk0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
      rw [closure_Ioc (by norm_num)]
      simp
    refine closure_mono ?_ (map_mem_closure (by fun_prop) hk0 (mapsTo_image k _))
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [k] <;>
      nlinarith [hn a, hn b, hn c, mul_nonneg (sub_nonneg.2 hs1) (hn a),
        mul_nonneg (sub_nonneg.2 hs1) (hn b), mul_nonneg (sub_nonneg.2 hs1) (hn c)]
  rw [← hinv _ hz hwΩ]
  exact closure_minimal (image_subset_iff.2 hclopen) (isClosed_boundary hN)
    (((hGc _ hwΩ).mono subset_closure).mem_closure_image hwΩ)

/-- Every boundary point is in a triangle of the boundary. -/
theorem exists_triangle_subset {x : N} (hx : x ∈ boundary 3 N) :
    ∃ t ∈ T.faces, x ∈ T.simplex t ∧ T.simplex t ⊆ boundary 3 N := by
  classical
  set coord : N → Fin T.numVertices → ℝ := fun z => (T.toHomeomorph.symm z).1
  have hcc : Continuous coord := continuous_subtype_val.comp T.toHomeomorph.symm.continuous
  have hnn : ∀ z i, 0 ≤ coord z i := fun z i => by
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm z).2
    exact hzs.1.1 i
  let supp : N → Finset (Fin T.numVertices) := fun z => Finset.univ.filter fun i => 0 < coord z i
  let V : Set (boundary 3 N) := {z | ∀ i ∈ supp x, 0 < coord z i}
  have hV : IsOpen V := by
    simp only [V, ofPred_forall]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const
      ((continuous_apply i).comp (hcc.comp continuous_subtype_val))
  have hxV : (⟨x, hx⟩ : boundary 3 N) ∈ V := fun i hi => (Finset.mem_filter.1 hi).2
  obtain ⟨k, hk, hmax⟩ :=
    ((Finset.range 4).filter fun k => ∃ z ∈ V, (supp z.1).card = k).exists_max_image id
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
      (card_le_three T hx fun i hi => (Finset.mem_filter.1 hi).2)), ⟨_, hxV, rfl⟩⟩⟩
  obtain ⟨-, z, hzV, hzk⟩ := Finset.mem_filter.1 hk
  have hz3 := card_le_three T z.2 (s := supp z.1) fun i hi => (Finset.mem_filter.1 hi).2
  have hsub : supp x ⊆ supp z.1 := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hzV i hi⟩
  obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm z.1).2
  have hne : (supp z.1).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have h1 := hzf.1.2
    rw [Finset.sum_eq_zero fun i hi => le_antisymm (not_lt.1 (h hi)) (hnn z i)] at h1
    exact zero_ne_one h1
  have hst : supp z.1 ∈ T.faces := T.down_closed f hf _ (fun i hi =>
    AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hzf
      (Finset.mem_filter.1 hi).2.ne') hne
  have h3 : (supp z.1).card = 3 := by
    by_contra hne3
    obtain ⟨a, ha⟩ := hne
    -- an open part of the surface would have one coordinate
    let W : Set (boundary 3 N) := V ∩ {w | ∀ i ∈ supp z.1, 0 < coord w i}
    have hW : IsOpen W := hV.inter (by
      simp only [ofPred_forall]
      exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const
        ((continuous_apply i).comp (hcc.comp continuous_subtype_val)))
    have hWz : z ∈ W := ⟨hzV, fun i hi => (Finset.mem_filter.1 hi).2⟩
    have hsupp : ∀ w ∈ W, supp w.1 = supp z.1 := fun w hw => by
      refine (Finset.eq_of_subset_of_card_le (fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ i, hw.2 i hi⟩) ?_).symm
      rw [hzk]
      exact hmax _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
        (card_le_three T w.2 fun i hi => (Finset.mem_filter.1 hi).2)), ⟨w, hw.1, rfl⟩⟩)
    obtain ⟨ψ, hψ⟩ := exists_chart_boundary (n := 2) z
    let D := ψ '' (ψ.source ∩ W)
    have hD : IsOpen D :=
      ψ.isOpen_image_of_subset_source (ψ.open_source.inter hW) inter_subset_left
    have hmaps : ∀ q ∈ D, q ∈ ψ.target ∧ ψ.symm q ∈ W := by
      rintro _ ⟨w, ⟨hw, hwW⟩, rfl⟩
      rw [ψ.left_inv hw]
      exact ⟨ψ.map_source hw, hwW⟩
    have hle := Brouwer.finrank_le_of_continuousOn_injOn hD ⟨_, _, ⟨hψ, hWz⟩, rfl⟩
      (f := fun q => coord (ψ.symm q).1 a)
      ((continuous_apply a).comp_continuousOn ((hcc.comp continuous_subtype_val).comp_continuousOn
        (ψ.continuousOn_symm.mono fun q hq => (hmaps q hq).1)))
      fun q hq q' hq' e => by
        refine ψ.symm.injOn (hmaps q hq).1 (hmaps q' hq').1 (Subtype.ext
          (T.toHomeomorph.symm.injective (Subtype.ext (funext fun i => ?_))))
        show coord (ψ.symm q).1 i = coord (ψ.symm q').1 i
        have hzero : ∀ w ∈ W, ∀ j ∉ supp z.1, coord w.1 j = 0 := fun w hw j hj =>
          le_antisymm (not_lt.1 fun h =>
            hj (hsupp w hw ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)) (hnn w j)
        have h2 : (supp z.1).card ≤ 2 := by omega
        have hrest : ∀ j, j ≠ a → ∀ w ∈ W, j ∈ supp z.1 → coord w.1 j = 1 - coord w.1 a :=
          fun j hja w hw hj => by
          have hpair : ({a, j} : Finset _) = supp z.1 := Finset.eq_of_subset_of_card_le
            (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hj))
            (by rw [Finset.card_pair hja.symm]; exact h2)
          obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm w.1).2
          have h1 : ∑ l, coord w.1 l = 1 := hws.1.2
          rw [← Finset.sum_subset (Finset.subset_univ {a, j}) fun l _ hl =>
            hzero w hw l (hpair ▸ hl), Finset.sum_pair hja.symm] at h1
          linarith
        rcases eq_or_ne i a with rfl | hia
        · exact e
        · by_cases hi : i ∈ supp z.1
          · rw [hrest i hia _ (hmaps q hq).2 hi, hrest i hia _ (hmaps q' hq').2 hi]
            exact congrArg (1 - ·) e
          · rw [hzero _ (hmaps q hq).2 i hi, hzero _ (hmaps q' hq').2 i hi]
    rw [finrank_euclideanSpace_fin, Module.finrank_self] at hle
    omega
  refine ⟨_, hst, ⟨T.toHomeomorph.symm x, ⟨?_, fun i hi => ?_⟩, T.toHomeomorph.apply_symm_apply x⟩,
    simplex_subset_boundary hN T z.2 hst h3 fun i hi => (Finset.mem_filter.1 hi).2⟩
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
    exact hxs.1
  · exact le_antisymm
      (not_lt.1 fun h => hi (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩))) (hnn x i)

omit hN in
/-- A simplex is connected. -/
theorem isPreconnected_simplex {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    IsPreconnected (T.simplex s) := by
  refine IsPreconnected.image ?_ _ T.toHomeomorph.continuous.continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 (subset_biUnion_of_mem (u := fun t => closedFace t) hs)]
  exact (AbstractSimplicialComplex.convex_closedFace s).isPreconnected

omit T in
/-- **A triangulated union of boundary components**: the components of the boundary that are not
tori are a subcomplex, open in the boundary, and a closed surface. -/
theorem exists_complex [CompactSpace N] :
    ∃ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)) (h : K.stdRealization → N) (O : Set N),
      IsEmbedding h ∧ IsOpen O ∧ O ∩ boundary 3 N = range h ∧
      range h = {x ∈ boundary 3 N |
        IsEmpty (connectedComponentIn (boundary 3 N) x ≃ₜ Circle × Circle)} ∧
      IsTopologicalManifold 2 K.stdRealization ∧ boundary 2 K.stdRealization = ∅ := by
  classical
  obtain ⟨T⟩ := nonempty_triangulationB hN
  have := hN.t2Space
  set Y := boundary 3 N with hY
  let good : N → Prop := fun x => IsEmpty (connectedComponentIn Y x ≃ₜ Circle × Circle)
  set B : Set N := {x ∈ Y | good x}
  have hsame : ∀ {x y}, y ∈ connectedComponentIn Y x → (good y ↔ good x) := fun {x y} h => by
    simp only [good]
    rw [connectedComponentIn_eq h]
  let L : Set (Finset (Fin T.numVertices)) := {s ∈ T.faces | T.simplex s ⊆ B}
  have hmono : ∀ {s t : Finset (Fin T.numVertices)}, t ⊆ s → T.simplex t ⊆ T.simplex s :=
    fun hts => image_mono (preimage_mono (AbstractSimplicialComplex.closedFace_mono hts))
  have hB : (⋃ s ∈ L, T.simplex s) = B := by
    refine subset_antisymm (iUnion₂_subset fun s hs => hs.2) fun x hx => ?_
    obtain ⟨t, ht, hxt, htY⟩ := exists_triangle_subset hN T hx.1
    refine mem_biUnion ⟨ht, fun y hy => ⟨htY hy, (hsame ?_).2 hx.2⟩⟩ hxt
    exact (isPreconnected_simplex T ht).subset_connectedComponentIn hxt htY hy
  obtain ⟨S, -⟩ := T.exists_subTriangulation (L := L) (fun s hs => hs.1)
    fun s hs t hts ht => ⟨T.down_closed s hs.1 t hts ht, (hmono hts).trans hs.2⟩
  -- a kind of components is open in the boundary
  have hYman : IsTopologicalManifold 2 Y ∧ boundary 2 Y = ∅ :=
    IsTopologicalManifold.boundary (n := 2) hN
  choose ψ hψ using fun z : Y => exists_chart_boundary (n := 2) z
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y :=
    { atlas := range ψ, chartAt := ψ, mem_chart_source := hψ,
      chart_mem_atlas := fun z => mem_range_self z }
  have : LocallyConnectedSpace Y :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) Y
  have hopenB : IsOpen (Subtype.val ⁻¹' B : Set Y) := by
    refine isOpen_iff_mem_nhds.2 fun z hz => Filter.mem_of_superset
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun w hw => ⟨w.2, ?_⟩
    refine (hsame ?_).2 hz.2
    rw [connectedComponentIn_eq_image z.2]
    exact ⟨w, hw, rfl⟩
  obtain ⟨O, hO, hOB⟩ := isOpen_induced_iff.1 hopenB
  let h : S.complex.stdRealization → N := fun y => (S.toHomeomorph y).1
  have hr : range h = B := by
    rw [show h = Subtype.val ∘ S.toHomeomorph from rfl, range_comp, S.toHomeomorph.range_coe,
      image_univ, Subtype.range_coe, hB]
  have hOr : O ∩ Y = range h := by
    rw [hr]
    ext x
    exact ⟨fun ⟨hxO, hxY⟩ => (Set.ext_iff.1 hOB ⟨x, hxY⟩).1 hxO,
      fun hx => ⟨(Set.ext_iff.1 hOB ⟨x, hx.1⟩).2 hx, hx.1⟩⟩
  have hemb : IsEmbedding h := IsEmbedding.subtypeVal.comp S.toHomeomorph.isEmbedding
  let j : S.complex.stdRealization → Y := fun y => ⟨h y, (hOr.symm.subset (mem_range_self y)).2⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨hemb.codRestrict Y fun y => (hOr.symm.subset (mem_range_self y)).2, ?_⟩
    convert hopenB using 1
    ext z
    rw [mem_preimage, ← hr]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  refine ⟨_, S.complex, h, O, hemb, hO, hOr, hr, hYman.1.of_isOpenEmbedding hj, ?_⟩
  ext y
  rw [← mem_boundary_iff_of_isOpenEmbedding hj, hYman.2]
  simp

end Manifold3.BoundaryComplex
