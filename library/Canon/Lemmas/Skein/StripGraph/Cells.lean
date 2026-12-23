/-
The discs and strips of a banded graph as closed cells.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Topology.BallGluing
import Canon.Skein.StripGraph
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The cells of a banded graph

Each disc and each strip of a banded graph in a surface is the image of the closed unit disc of
`ℂ` under a map which is continuous and injective on it.  The open disc goes onto an open subset
of the surface, which contains every open subset of the cell; the ends of the strips lie on the
circle.  The cables of the half-edges at a vertex arrive at this circle in separate intervals.

## Main results

* `Skein.isOpen_image_ball`, `Skein.subset_image_ball_of_isOpen`: the open cell of a closed cell
  of a surface is its interior.
* `Skein.StripGraph.exists_disc_param`, `Skein.StripGraph.exists_strip_param`: the parameters of
  the discs and of the strips.
* `Skein.StripGraph.eq_endPoint_of_mem_strip_inter_disc`: a state meets the common part of a strip
  and a disc in points of the cable.
* `Skein.StripGraph.exists_vertex_key`: the ends of the strands at a vertex, read on the circle
  from a cut, form one interval for each half-edge.
-/

open scoped Manifold ContDiff
open Set Metric Topology

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A continuous injective image of the open unit disc in a surface is open. -/
theorem isOpen_image_ball {φ : ℂ → F} (hφ : ContinuousOn φ (closedBall 0 1))
    (hinj : InjOn φ (closedBall 0 1)) : IsOpen (φ '' ball 0 1) := by
  have hN : ∀ p : ball (0 : ℂ) 1, ∃ χ : OpenPartialHomeomorph (ball (0 : ℂ) 1) ℂ,
      p ∈ χ.source := by
    intro p
    have : Nonempty (ball (0 : ℂ) 1) := ⟨p⟩
    exact ⟨IsOpenEmbedding.toOpenPartialHomeomorph _ isOpen_ball.isOpenEmbedding_subtypeVal,
      by simp⟩
  have h := (Brouwer.isOpenMap_of_continuous_of_injective
    (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm) continuous_id
    Function.injective_id hN (fun q : F => ⟨chartAt _ q, mem_chart_source _ q⟩)
    (g := fun x : ball (0 : ℂ) 1 => φ x)
    (hφ.comp_continuous continuous_subtype_val fun x => ball_subset_closedBall x.2)
    fun x y hxy => Subtype.ext
      (hinj (ball_subset_closedBall x.2) (ball_subset_closedBall y.2) hxy)).isOpen_range
  rwa [image_eq_range]

/-- An open subset of a closed cell of a surface lies in the open cell. -/
theorem subset_image_ball_of_isOpen [T2Space F] {φ : ℂ → F}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1)) {W : Set F}
    (hW : IsOpen W) (hsub : W ⊆ φ '' closedBall 0 1) : W ⊆ φ '' ball 0 1 := by
  intro x hx
  set χ := Function.invFunOn φ (closedBall (0 : ℂ) 1)
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hU : IsOpen (c '' (W ∩ c.source)) :=
    c.isOpen_image_of_subset_source (hW.inter c.open_source) inter_subset_right
  have hsymm : ∀ y ∈ c '' (W ∩ c.source), c.symm y ∈ W := by
    rintro _ ⟨y, hy, rfl⟩
    rw [c.left_inv hy.2]
    exact hy.1
  have hcont : ContinuousOn (fun y => χ (c.symm y)) (c '' (W ∩ c.source)) :=
    (Jordan.continuousOn_invFunOn (isCompact_closedBall 0 1) hφ hinj).comp
      (c.continuousOn_symm.mono (image_subset_iff.2 fun y hy => c.map_source hy.2))
      fun y hy => hsub (hsymm y hy)
  have hinj' : InjOn (fun y => χ (c.symm y)) (c '' (W ∩ c.source)) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hyz
    simp only [c.left_inv hy.2, c.left_inv hz.2] at hyz
    rw [← Function.invFunOn_eq (hsub hy.1), ← Function.invFunOn_eq (hsub hz.1)]
    exact congrArg (fun w => c (φ w)) hyz
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (finrank_euclideanSpace_fin.trans Complex.finrank_real_complex.symm) hU hcont hinj'
  have hball : (fun y => χ (c.symm y)) '' (c '' (W ∩ c.source)) ⊆ ball (0 : ℂ) 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    refine interior_maximal ?_ hopen
    rintro _ ⟨y, hy, rfl⟩
    exact Function.invFunOn_mem (hsub (hsymm y hy))
  have h := hball ⟨c x, ⟨x, ⟨hx, mem_chart_source _ x⟩, rfl⟩, rfl⟩
  simp only [c, (chartAt _ x).left_inv (mem_chart_source _ x)] at h
  exact ⟨χ x, h, Function.invFunOn_eq (hsub hx)⟩

/-- The centres of the strands of a cable lie strictly between `-1` and `1`. -/
theorem cableCentre_mem_Ioo {n : ℕ} (k : Fin n) : cableCentre n k ∈ Ioo (-1 : ℝ) 1 := by
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos k
  unfold cableCentre
  constructor
  · have : (0 : ℝ) < (2 * (k : ℝ) + 1) / n := by positivity
    linarith
  · have : (2 * (k : ℝ) + 1) / n < 2 := by rw [div_lt_iff₀ hn]; linarith
    linarith

/-- The centres of the strands of a cable increase with their number. -/
theorem strictMono_cableCentre (n : ℕ) : StrictMono (cableCentre n) := fun j k h => by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos k
  have h' : (j : ℝ) < k := by exact_mod_cast h
  unfold cableCentre
  gcongr

namespace StripGraph

variable {nV nE : ℕ} (G : StripGraph F nV nE)

/-- A point of a strip in a disc is on an end of the strip at that vertex. -/
theorem exists_end_of_strip_mem_disc {e : Fin nE} {v : Fin nV} {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h : G.strip e q ∈ G.disc v) :
    ∃ b : Bool, G.ends e b = v ∧ q.1 = if b then 1 else 0 := by
  obtain ⟨b, hb, s, hs, hsq⟩ : G.strip e q ∈
      {x | ∃ b, G.ends e b = v ∧ ∃ s ∈ Icc (-1 : ℝ) 1, G.strip e (if b then 1 else 0, s) = x} :=
    G.strip_inter_disc e v ▸ ⟨mem_image_of_mem _ hq, h⟩
  exact ⟨b, hb, by rw [← (G.strip_injective e e _ ⟨by cases b <;> simp, hs⟩ _ hq hsq).2]⟩

/-- The end of a strip lies in the disc of its vertex. -/
theorem strip_end_mem_disc (e : Fin nE) (b : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    G.strip e (if b then 1 else 0, s) ∈ G.disc (G.ends e b) := by
  have h : G.strip e (if b then 1 else 0, s) ∈
      {x | ∃ b', G.ends e b' = G.ends e b ∧
        ∃ s ∈ Icc (-1 : ℝ) 1, G.strip e (if b' then 1 else 0, s) = x} := ⟨b, rfl, s, hs, rfl⟩
  rw [← G.strip_inter_disc] at h
  exact h.2

/-- The strand `k` on an end of an edge lies in the strip of the edge. -/
theorem endPoint_mem_strip (colour : Fin nE → ℕ) (e : Fin nE) (b : Bool) (k : Fin (colour e)) :
    G.endPoint colour e b k ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
  mem_image_of_mem _ ⟨by cases b <;> simp, Ioo_subset_Icc_self (cableCentre_mem_Ioo k)⟩

/-- Two ends of strands are equal only for the same edge, end and strand. -/
theorem endPoint_eq_iff (colour : Fin nE → ℕ) {e e' : Fin nE} {b b' : Bool}
    {k : Fin (colour e)} {k' : Fin (colour e')} :
    G.endPoint colour e b k = G.endPoint colour e' b' k' ↔
      (e, b) = (e', b') ∧ (k : ℕ) = k' := by
  constructor
  · intro h
    obtain ⟨rfl, hq⟩ := G.strip_injective e e' _
      ⟨by cases b <;> simp, Ioo_subset_Icc_self (cableCentre_mem_Ioo k)⟩ _
      ⟨by cases b' <;> simp, Ioo_subset_Icc_self (cableCentre_mem_Ioo k')⟩ h
    obtain ⟨hb, hk⟩ := Prod.ext_iff.1 hq
    refine ⟨?_, congrArg Fin.val ((strictMono_cableCentre _).injective hk)⟩
    cases b <;> cases b' <;> simp at hb ⊢
  · rintro ⟨h, hk⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    obtain rfl := Fin.ext hk
    rfl

/-- The boundary points of the diagram of an edge are distinct. -/
theorem diagramPoint_injective (colour : Fin nE → ℕ) (e : Fin nE) :
    Function.Injective (G.diagramPoint colour e) := by
  rintro (k | k) (k' | k') h <;>
    simp only [diagramPoint, Sum.elim_inl, Sum.elim_inr, endPoint_eq_iff] at h <;>
    first
      | exact congrArg _ (Fin.ext h.2)
      | simp at h

/-- A strip is a closed cell, whose open cell is the image of the open rectangle. -/
theorem exists_strip_param [T2Space F] (e : Fin nE) : ∃ φ : ℂ → F,
    ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      φ '' closedBall 0 1 = G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      φ '' ball 0 1 = G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_rectangle_closedBall (zero_lt_one' ℝ)
    (show (-1 : ℝ) < 1 by norm_num)
  classical
  let g : ℂ → ℝ × ℝ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then h.symm ⟨z, hz⟩ else 0
  have hg : ∀ z : closedBall (0 : ℂ) 1, g z = h.symm z := fun z => dif_pos z.2
  have hgc : ContinuousOn g (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp h.symm.continuous).congr fun z => (hg z).symm
  have hgi : InjOn g (closedBall 0 1) := fun z hz w hw hzw => by
    rw [hg ⟨z, hz⟩, hg ⟨w, hw⟩] at hzw
    exact congrArg Subtype.val (h.symm.injective (Subtype.ext hzw))
  have hgm : MapsTo g (closedBall 0 1) (Icc 0 1 ×ˢ Icc (-1) 1) := fun z hz => by
    rw [hg ⟨z, hz⟩]
    exact (h.symm ⟨z, hz⟩).2
  have hside : ∀ q : (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)),
      (q : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ↔ ‖(h q : ℂ)‖ < 1 := by
    intro q
    have h1 := hh q
    have h2 : ‖(h q : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (h q).2
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := q.2
    simp only [mem_prod, mem_Ioo]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3, a4⟩
      refine lt_of_le_of_ne h2 fun he => ?_
      rcases h1.2 he with h3 | h3 | h3 | h3 <;> linarith
    · intro hlt
      refine ⟨⟨lt_of_le_of_ne q1 fun he => ?_, lt_of_le_of_ne q2 fun he => ?_⟩,
        lt_of_le_of_ne q3 fun he => ?_, lt_of_le_of_ne q4 fun he => ?_⟩
      · exact hlt.ne (h1.1 (Or.inl he.symm))
      · exact hlt.ne (h1.1 (Or.inr (Or.inl he)))
      · exact hlt.ne (h1.1 (Or.inr (Or.inr (Or.inl he.symm))))
      · exact hlt.ne (h1.1 (Or.inr (Or.inr (Or.inr he))))
  refine ⟨fun z => G.strip e (g z), (G.contMDiffOn_strip e).continuousOn.comp hgc hgm,
    fun z hz w hw hzw => hgi hz hw (G.strip_injective e e _ (hgm hz) _ (hgm hw) hzw).2, ?_, ?_⟩
  · rw [← image_image (G.strip e) g]
    congr 1
    refine hgm.image_subset.antisymm fun q hq => ⟨h ⟨q, hq⟩, (h ⟨q, hq⟩).2, ?_⟩
    rw [hg (h ⟨q, hq⟩), h.symm_apply_apply]
  · rw [← image_image (G.strip e) g]
    congr 1
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := ball_subset_closedBall hz
      rw [hg ⟨z, hz'⟩, hside, h.apply_symm_apply]
      exact mem_ball_zero_iff.1 hz
    · intro hq
      have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq
      refine ⟨h ⟨q, hq'⟩, mem_ball_zero_iff.2 ((hside ⟨q, hq'⟩).1 hq), ?_⟩
      rw [hg (h ⟨q, hq'⟩), h.symm_apply_apply]

/-- A disc is a closed cell, and the ends of the strips avoid its open cell. -/
theorem exists_disc_param [T2Space F] (v : Fin nV) : ∃ φ : ℂ → F,
    ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      φ '' closedBall 0 1 = G.disc v ∧
      ∀ e, Disjoint (φ '' ball 0 1) (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  obtain ⟨h⟩ := G.disc_homeomorph v
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  classical
  let φ : ℂ → F := fun z =>
    if hz : L z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then h.symm ⟨L z, hz⟩
    else h.symm ⟨0, mem_closedBall_self zero_le_one⟩
  have hmem : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 ↔
      L z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    simp [L.norm_map]
  have hφ : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), φ z = h.symm ⟨L z, (hmem z).1 hz⟩ :=
    fun z hz => dif_pos _
  have hc : ContinuousOn φ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hl : Continuous fun z : closedBall (0 : ℂ) 1 =>
        (⟨L z, (hmem z).1 z.2⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (L.continuous.comp continuous_subtype_val).subtype_mk _
    have hs : Continuous fun z : closedBall (0 : ℂ) 1 => (h.symm ⟨L z, (hmem z).1 z.2⟩ : F) :=
      continuous_subtype_val.comp (h.symm.continuous.comp hl)
    exact hs.congr fun z => (hφ z z.2).symm
  have hi : InjOn φ (closedBall 0 1) := fun z hz w hw hzw => by
    rw [hφ z hz, hφ w hw] at hzw
    exact L.injective (congrArg Subtype.val (h.symm.injective (Subtype.ext hzw)))
  have him : φ '' closedBall 0 1 = G.disc v := by
    refine Subset.antisymm ?_ fun x hx => ⟨L.symm (h ⟨x, hx⟩), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hφ z hz]
      exact (h.symm _).2
    · rw [hmem, L.apply_symm_apply]
      exact (h ⟨x, hx⟩).2
    · rw [hφ _ (by rw [hmem, L.apply_symm_apply]; exact (h ⟨x, hx⟩).2)]
      simp
  refine ⟨φ, hc, hi, him, fun e => Set.disjoint_left.2 ?_⟩
  rintro x hx ⟨q, hq, rfl⟩
  have hball : φ '' ball 0 1 ⊆ G.disc v := him ▸ image_mono ball_subset_closedBall
  obtain ⟨b, -, hqb⟩ := G.exists_end_of_strip_mem_disc hq (hball hx)
  -- the points of the strip next to its end would lie in the disc
  have hnhds : G.strip e ⁻¹' (φ '' ball 0 1) ∈
      𝓝[Icc 0 1 ×ˢ Icc (-1) 1] q :=
    (G.contMDiffOn_strip e).continuousOn q hq ((isOpen_image_ball hc hi).mem_nhds hx)
  have hcl : q ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact hq
  have hne : (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨q', hq', hq''⟩ := Filter.nonempty_of_mem (f := 𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1] q)
    (Filter.inter_mem (nhdsWithin_mono q (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hnhds)
      self_mem_nhdsWithin)
  obtain ⟨b', -, hb'⟩ := G.exists_end_of_strip_mem_disc
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq'') (hball hq')
  obtain ⟨⟨h1, h2⟩, -⟩ := hq''
  cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at hb' <;> linarith

/-- The circle of a disc and the ends of its strips. -/
theorem norm_invFunOn_eq_one {φ : ℂ → F} {v : Fin nV}
    (him : φ '' closedBall 0 1 = G.disc v)
    (hd : ∀ e, Disjoint (φ '' ball 0 1) (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))) {x : F}
    {e : Fin nE} (hx : x ∈ G.disc v) (hxe : x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ‖Function.invFunOn φ (closedBall 0 1) x‖ = 1 := by
  have hx' : x ∈ φ '' closedBall 0 1 := him ▸ hx
  refine le_antisymm (mem_closedBall_zero_iff.1 (Function.invFunOn_mem hx')) (not_lt.1 fun h => ?_)
  exact Set.disjoint_left.1 (hd e)
    ⟨_, mem_ball_zero_iff.2 h, Function.invFunOn_eq hx'⟩ hxe

/-- The ends of the strands at a vertex lie on the circle of its disc. -/
theorem norm_endPoint_eq_one (colour : Fin nE → ℕ) {φ : ℂ → F} {v : Fin nV}
    (him : φ '' closedBall 0 1 = G.disc v)
    (hd : ∀ e, Disjoint (φ '' ball 0 1) (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))) :
    ∀ h ∈ G.halfEdges v, ∀ k,
      ‖Function.invFunOn φ (closedBall 0 1) (G.endPoint colour h.1 h.2 k)‖ = 1 := fun h hh k =>
  G.norm_invFunOn_eq_one him hd ((Finset.mem_filter.1 hh).2 ▸
    G.strip_end_mem_disc h.1 h.2 (Ioo_subset_Icc_self (cableCentre_mem_Ioo k)))
    (G.endPoint_mem_strip colour h.1 h.2 k)

/-- A state meets the common part of a strip and a disc in points of the cable. -/
theorem eq_endPoint_of_mem_strip_inter_disc {colour : Fin nE → ℕ}
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
    (hC : G.IsState colour D C) {e : Fin nE} {v : Fin nV} {x : F} (hx : x ∈ C)
    (hxe : x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (hxv : x ∈ G.disc v) :
    ∃ b k, G.ends e b = v ∧ G.endPoint colour e b k = x := by
  obtain ⟨b, hb, s, hs, rfl⟩ : x ∈
      {x | ∃ b, G.ends e b = v ∧ ∃ s ∈ Icc (-1 : ℝ) 1, G.strip e (if b then 1 else 0, s) = x} :=
    G.strip_inter_disc e v ▸ ⟨hxe, hxv⟩
  have h : G.strip e (if b then 1 else 0, s) ∈ range (G.endPoint colour e b) :=
    hC.2.1 e b ▸ ⟨hx, mem_image_of_mem (fun s => G.strip e (if b then 1 else 0, s)) hs⟩
  exact h.elim fun k hk => ⟨b, k, hb, hk⟩

/-- An arc on the circle leaves out a point of the circle. -/
theorem exists_norm_eq_one_notMem_image {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Icc (-1) 1))
    (hinj : InjOn σ (Icc (-1) 1)) (hnorm : ∀ t ∈ Icc (-1 : ℝ) 1, ‖σ t‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ∉ σ '' Icc (-1) 1 := by
  by_contra hcov
  push Not at hcov
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  set θ := (σ 0).arg
  have hθ : Complex.exp (θ * Complex.I) = σ 0 := by
    simpa [θ, hnorm 0 h0] using Complex.norm_mul_exp_arg_mul_I (σ 0)
  set c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  -- the circle without `σ 0` is connected, the interval without `0` is not
  set χ := Function.invFunOn σ (Icc (-1 : ℝ) 1)
  have hS : IsPreconnected (χ '' (c '' Ioo θ (θ + 2 * Real.pi))) := by
    refine (isPreconnected_Ioo.image _ (by fun_prop : Continuous c).continuousOn).image _
      ((Jordan.continuousOn_invFunOn isCompact_Icc hσ hinj).mono ?_)
    rintro _ ⟨u, -, rfl⟩
    exact hcov _ (Complex.norm_exp_ofReal_mul_I u)
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → t ∈ χ '' (c '' Ioo θ (θ + 2 * Real.pi)) := by
    intro t ht ht0
    refine ⟨σ t, ?_, hinj.leftInvOn_invFunOn ht⟩
    have hu₀ : c (σ t).arg = σ t := by
      simpa [c, hnorm t ht] using Complex.norm_mul_exp_arg_mul_I (σ t)
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (σ t).arg θ
    have hck : c ((σ t).arg + k • (2 * Real.pi)) = σ t := by
      refine Eq.trans ?_ hu₀
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by simp [zsmul_eq_mul]; ring⟩
    refine ⟨_, ⟨lt_of_le_of_ne hk.1 fun he => ?_, hk.2⟩, hck⟩
    exact ht0 (hinj ht h0 (by rw [← hck, ← he, ← hθ]))
  have hnot : (0 : ℝ) ∉ χ '' (c '' Ioo θ (θ + 2 * Real.pi)) := by
    rintro ⟨_, ⟨u, hu, rfl⟩, hu0⟩
    have h1 : c u = σ 0 := by
      rw [← hu0]
      exact (Function.invFunOn_eq (hcov _ (Complex.norm_exp_ofReal_mul_I u))).symm
    rw [← hθ] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have hk' : u = θ + k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
    have h2 : (0 : ℝ) < k := by nlinarith [hu.1, Real.pi_pos]
    have h3 : (k : ℝ) < 1 := by nlinarith [hu.2, Real.pi_pos]
    have h2' : (0 : ℤ) < k := by exact_mod_cast h2
    have h3' : k < 1 := by exact_mod_cast h3
    omega
  exact hnot (hS.Icc_subset (hmem (-1) (by norm_num) (by norm_num))
    (hmem 1 (by norm_num) one_ne_zero) h0)

/-- The ends of the strands at a vertex, read on the circle of its disc from a suitable cut,
have distinct arguments, and those of each half-edge are consecutive. -/
theorem exists_vertex_key [T2Space F] (colour : Fin nE → ℕ) {v : Fin nV} {φ : ℂ → F}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1))
    (him : φ '' closedBall 0 1 = G.disc v)
    (hd : ∀ e, Disjoint (φ '' ball 0 1) (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      Function.Injective (fun i : Σ h : G.halfEdges v, Fin (colour h.1.1) =>
        (u * Function.invFunOn φ (closedBall 0 1)
          (G.endPoint colour i.1.1.1 i.1.1.2 i.2)).arg) ∧
      (∀ a b c : Σ h : G.halfEdges v, Fin (colour h.1.1),
        (u * Function.invFunOn φ (closedBall 0 1)
            (G.endPoint colour a.1.1.1 a.1.1.2 a.2)).arg <
          (u * Function.invFunOn φ (closedBall 0 1)
            (G.endPoint colour b.1.1.1 b.1.1.2 b.2)).arg →
        (u * Function.invFunOn φ (closedBall 0 1)
            (G.endPoint colour b.1.1.1 b.1.1.2 b.2)).arg <
          (u * Function.invFunOn φ (closedBall 0 1)
            (G.endPoint colour c.1.1.1 c.1.1.2 c.2)).arg →
        a.1 = c.1 → b.1 = a.1) ∧
      (∀ h ∈ G.halfEdges v, ContinuousOn (fun s => (u * Function.invFunOn φ (closedBall 0 1)
        (G.strip h.1 (if h.2 then 1 else 0, s))).arg) (Icc (-1) 1)) ∧
      ∀ h ∈ G.halfEdges v, ∀ h' ∈ G.halfEdges v, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
        (u * Function.invFunOn φ (closedBall 0 1) (G.strip h.1 (if h.2 then 1 else 0, s))).arg =
          (u * Function.invFunOn φ (closedBall 0 1)
            (G.strip h'.1 (if h'.2 then 1 else 0, s'))).arg → h = h' ∧ s = s' := by
  set χ := Function.invFunOn φ (closedBall (0 : ℂ) 1) with hχdef
  -- the end of a half-edge, read on the circle
  let σ : Fin nE × Bool → ℝ → ℂ := fun h s => χ (G.strip h.1 (if h.2 then 1 else 0, s))
  have hsd : ∀ h ∈ G.halfEdges v, ∀ s ∈ Icc (-1 : ℝ) 1,
      G.strip h.1 (if h.2 then 1 else 0, s) ∈ φ '' closedBall 0 1 := by
    intro h hh s hs
    rw [him, ← (Finset.mem_filter.1 hh).2]
    exact G.strip_end_mem_disc h.1 h.2 hs
  have hpar : ∀ b : Bool, ∀ s ∈ Icc (-1 : ℝ) 1,
      ((if b then 1 else 0 : ℝ), s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun b s hs =>
    ⟨by cases b <;> simp, hs⟩
  have hσc : ∀ h ∈ G.halfEdges v, ContinuousOn (σ h) (Icc (-1) 1) := fun h hh =>
    (Jordan.continuousOn_invFunOn (isCompact_closedBall 0 1) hφ hinj).comp
      ((G.contMDiffOn_strip h.1).continuousOn.comp (by fun_prop) (hpar h.2)) (hsd h hh)
  have hσn : ∀ h ∈ G.halfEdges v, ∀ s ∈ Icc (-1 : ℝ) 1, ‖σ h s‖ = 1 := fun h hh s hs =>
    G.norm_invFunOn_eq_one him hd (him ▸ hsd h hh s hs) (mem_image_of_mem _ (hpar h.2 s hs))
  have hσe : ∀ h ∈ G.halfEdges v, ∀ h' ∈ G.halfEdges v, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ s' ∈ Icc (-1 : ℝ) 1, σ h s = σ h' s' → h = h' ∧ s = s' := by
    intro h hh h' hh' s hs s' hs' he
    have h1 := congrArg φ he
    simp only [σ, χ, Function.invFunOn_eq (hsd h hh s hs),
      Function.invFunOn_eq (hsd h' hh' s' hs')] at h1
    obtain ⟨he1, he2⟩ := G.strip_injective _ _ _ (hpar h.2 s hs) _ (hpar h'.2 s' hs') h1
    obtain ⟨hb, hs2⟩ := Prod.ext_iff.1 he2
    refine ⟨Prod.ext he1 ?_, hs2⟩
    cases hbool : h.2 <;> cases hbool' : h'.2 <;> simp [hbool, hbool'] at hb ⊢
  -- a cut off all the ends
  obtain ⟨w, hw, hwout⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ h ∈ G.halfEdges v, w ∉ σ h '' Icc (-1) 1 := by
    by_contra hcov
    push Not at hcov
    obtain ⟨h₀, hh₀, -⟩ := hcov 1 norm_one
    let B := ⋃ h ∈ (G.halfEdges v).erase h₀, σ h '' Icc (-1 : ℝ) 1
    have hclosed : ∀ h ∈ G.halfEdges v, IsClosed (σ h '' Icc (-1 : ℝ) 1) := fun h hh =>
      (isCompact_Icc.image_of_continuousOn (hσc h hh)).isClosed
    have hB : IsClosed B := isClosed_biUnion_finset fun h hh =>
      hclosed h (Finset.mem_of_mem_erase hh)
    have hsub : sphere (0 : ℂ) 1 ⊆ σ h₀ '' Icc (-1) 1 ∪ B := by
      intro z hz
      obtain ⟨h, hh, hzh⟩ := hcov z (mem_sphere_zero_iff_norm.1 hz)
      by_cases hh0 : h = h₀
      · exact Or.inl (hh0 ▸ hzh)
      · exact Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨hh0, hh⟩) hzh)
    rcases ((G.halfEdges v).erase h₀).eq_empty_or_nonempty with hemp | ⟨h₁, hh₁⟩
    · obtain ⟨z, hz, hzn⟩ := exists_norm_eq_one_notMem_image (hσc h₀ hh₀)
        (fun s hs s' hs' he => (hσe _ hh₀ _ hh₀ s hs s' hs' he).2) (hσn h₀ hh₀)
      obtain ⟨h, hh, hzh⟩ := hcov z hz
      have : h = h₀ := by
        by_contra hne
        have hmem := Finset.mem_erase.2 ⟨hne, hh⟩
        rw [hemp] at hmem
        simp at hmem
      exact hzn (this ▸ hzh)
    · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      obtain ⟨z, -, ⟨s, hs, hsz⟩, hzB⟩ := isPreconnected_closed_iff.1
        (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) 1) _ _
        (hclosed h₀ hh₀) hB hsub
        ⟨σ h₀ 0, mem_sphere_zero_iff_norm.2 (hσn _ hh₀ _ h0), mem_image_of_mem _ h0⟩
        ⟨σ h₁ 0, mem_sphere_zero_iff_norm.2 (hσn _ (Finset.mem_of_mem_erase hh₁) _ h0),
          mem_biUnion hh₁ (mem_image_of_mem _ h0)⟩
      obtain ⟨h, hh, s', hs', hsz'⟩ : ∃ h ∈ (G.halfEdges v).erase h₀,
          z ∈ σ h '' Icc (-1 : ℝ) 1 := by simpa [B] using hzB
      exact Finset.ne_of_mem_erase hh (hσe h₀ hh₀ h (Finset.mem_of_mem_erase hh) s hs s' hs'
        (hsz.trans hsz'.symm)).1.symm
  -- the arguments measured from the cut
  set u := -(starRingEnd ℂ) w with hu
  have hun : ‖u‖ = 1 := by simp [hu, hw]
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hun]; exact one_ne_zero
  have hslit : ∀ h ∈ G.halfEdges v, ∀ s ∈ Icc (-1 : ℝ) 1, u * σ h s ∈ Complex.slitPlane := by
    intro h hh s hs
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => hwout h hh ⟨s, hs, ?_⟩,
      mul_ne_zero hu0 fun h0 => by simpa [h0] using hσn h hh s hs⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I (u * σ h s)
    simp [hun, hσn h hh s hs, harg] at h1
    have h2 : w * (starRingEnd ℂ) w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
      simp
    linear_combination (-(σ h s)) * h2 + w * h1
  have harg : ∀ h ∈ G.halfEdges v, ContinuousOn (fun s => (u * σ h s).arg) (Icc (-1) 1) :=
    fun h hh s hs => (Complex.continuousAt_arg (hslit h hh s hs)).comp_continuousWithinAt
      (f := fun s => u * σ h s) ((hσc h hh s hs).const_smul u)
  have hkey : ∀ h ∈ G.halfEdges v, ∀ h' ∈ G.halfEdges v, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ s' ∈ Icc (-1 : ℝ) 1, (u * σ h s).arg = (u * σ h' s').arg → h = h' ∧ s = s' := by
    intro h hh h' hh' s hs s' hs' he
    refine hσe h hh h' hh' s hs s' hs' (mul_left_cancel₀ hu0 ?_)
    rw [← Complex.norm_mul_exp_arg_mul_I (u * σ h s),
      ← Complex.norm_mul_exp_arg_mul_I (u * σ h' s'), he, norm_mul, norm_mul, hσn h hh s hs,
      hσn h' hh' s' hs']
  have hc : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  refine ⟨u, hun, ?_, ?_, harg, hkey⟩
  · rintro ⟨⟨h, hh⟩, k⟩ ⟨⟨h', hh'⟩, k'⟩ he
    obtain ⟨rfl, hk⟩ := hkey h hh h' hh' _ (hc k) _ (hc k') he
    obtain rfl := (strictMono_cableCentre _).injective hk
    rfl
  · rintro ⟨⟨h, hh⟩, k⟩ ⟨⟨h', hh'⟩, k'⟩ ⟨⟨h'', hh''⟩, k''⟩ hab hbc he
    obtain rfl : h = h'' := congrArg Subtype.val he
    obtain ⟨s, hs, hsb⟩ :=
      (isPreconnected_Icc.image _ (harg h hh)).Icc_subset
        (mem_image_of_mem _ (hc k)) (mem_image_of_mem _ (hc k''))
        (show (u * σ h' (cableCentre _ k')).arg ∈
          Icc (u * σ h (cableCentre _ k)).arg (u * σ h (cableCentre _ k'')).arg from
          ⟨hab.le, hbc.le⟩)
    exact Subtype.ext (hkey h hh h' hh' s hs _ (hc k') hsb).1.symm

end StripGraph

end Skein
