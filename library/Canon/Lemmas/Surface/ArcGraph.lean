/-
Graphs on surfaces with star-shaped neighbourhoods, and their Euler count.
-/
import Canon.Lemmas.Surface.EulerArcCut
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UnitInterval

/-!
# Graphs on surfaces

A fan of order `k` at a point of a set in a surface is an embedded plane in which the set is the
`k` rays in the directions of the `k`-th roots of unity.  A graph of arcs between finitely many
vertices is one that has fans at all its points, of order two off the vertices.  Cut into short
pieces it is a system of points and bands, so its complement has the Euler characteristic of the
surface less the number of vertices, plus the number of arcs.

## Main definitions

* `Surface.IsFan`, `Surface.IsArcGraph`

## Main results

* `Surface.IsArcGraph.eulerCharacteristic_compl`: the count.
-/

open Set Function Topology Filter AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S]

/-- The `k` rays from the origin in the directions of the `k`-th roots of unity. -/
def star (k : ℕ) : Set ℂ :=
  {z | (z ^ k).im = 0 ∧ 0 ≤ (z ^ k).re}

/-- An embedded plane in which the set `G` is a star of `k` rays. -/
structure IsFan (G : Set S) (e : ℂ → S) (k : ℕ) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  two_le : 2 ≤ k
  mem_iff : ∀ z, e z ∈ G ↔ z ∈ star k

/-- The union of the vertices and of the arcs. -/
def graph {ι : Type*} (P : Finset S) (c : ι → C(I, S)) : Set S :=
  ↑P ∪ ⋃ l, range (c l)

/-- Finitely many arcs between vertices, disjoint off them, with fans at all points of their
union, of order two off the vertices. -/
structure IsArcGraph {ι : Type*} (P : Finset S) (c : ι → C(I, S)) : Prop where
  ends : ∀ l, c l 0 ∈ P ∧ c l 1 ∈ P
  interior_notMem : ∀ l, ∀ s : I, 0 < s → s < 1 → c l s ∉ P
  interior_injective : ∀ l l', ∀ s s' : I, 0 < s → s < 1 → c l s = c l' s' → l = l' ∧ s = s'
  fan : ∀ x ∈ graph P c, ∃ (e : ℂ → S) (k : ℕ), IsFan (graph P c) e k ∧ e 0 = x ∧
    (x ∉ P → k = 2) ∧ ∀ z, e z ∈ P → z = 0

theorem zero_mem_star {k : ℕ} (hk : k ≠ 0) : (0 : ℂ) ∈ star k := by
  simp [star, zero_pow hk]

/-- With two rays the star is the real line. -/
theorem star_two : star 2 = {z : ℂ | z.im = 0} := by
  ext z
  simp only [star, pow_two, Complex.mul_im, Complex.mul_re, mem_ofPred_eq]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨by rw [h]; ring, by rw [h]; nlinarith⟩⟩
  rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with h | h
  · rw [h] at h2
    nlinarith
  · exact h

/-- A non-zero point of the star lies on the ray of a root of unity. -/
theorem exists_ray {k : ℕ} {z : ℂ} (hz : z ∈ star k) (h0 : z ≠ 0) :
    ∃ (u : ℂ) (x : ℝ), u ^ k = 1 ∧ ‖u‖ = 1 ∧ 0 < x ∧ z = x * u := by
  have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 h0
  refine ⟨z / ‖z‖, ‖z‖, ?_, by simp [h0], hn, ?_⟩
  swap
  · rw [mul_div_cancel₀]
    exact_mod_cast hn.ne'
  have hre : (z ^ k) = ((z ^ k).re : ℂ) := Complex.ext (by simp) (by simp [hz.1])
  have h : ((z ^ k).re : ℝ) = ‖z‖ ^ k := by
    rw [← norm_pow, hre, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re,
      abs_of_nonneg hz.2]
  rw [div_pow, hre, h, Complex.ofReal_pow]
  exact div_self (pow_ne_zero _ (by exact_mod_cast hn.ne'))

/-- A connected set of non-zero points of the star lies on one ray. -/
theorem exists_ray_of_isPreconnected {k : ℕ} {J : Set ℂ} (hJ : IsPreconnected J)
    (hne : J.Nonempty) (hk : 0 < k) (hJs : J ⊆ star k) (h0 : (0 : ℂ) ∉ J) :
    ∃ u : ℂ, u ^ k = 1 ∧ ‖u‖ = 1 ∧ ∀ z ∈ J, ∃ x : ℝ, 0 < x ∧ z = x * u := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨u, x₀, hu, hu1, hx₀, rfl⟩ := exists_ray (hJs hz₀) fun h => h0 (h ▸ hz₀)
  refine ⟨u, hu, hu1, fun z hz => ?_⟩
  -- the direction takes finitely many values on `J`
  have hc : ContinuousOn (fun z : ℂ => z / ‖z‖) J := fun z hz =>
    (continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
      (by simpa using fun h : z = 0 => h0 (h ▸ hz))).continuousWithinAt
  have hfin : ((fun z : ℂ => z / ‖z‖) '' J).Finite := by
    refine ((Polynomial.nthRoots k (1 : ℂ)).toFinset.finite_toSet).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, x, hv, hv1, hx, rfl⟩ := exists_ray (hJs hw) fun h => h0 (h ▸ hw)
    simp [Polynomial.mem_nthRoots hk, hv1, abs_of_pos hx, hx.ne', hv]
  have hsub : ((fun z : ℂ => z / ‖z‖) '' J).Subsingleton :=
    not_nontrivial_iff.1 fun h => (hJ.image _ hc).infinite_of_nontrivial h hfin
  have heq := hsub (mem_image_of_mem _ hz) (mem_image_of_mem _ hz₀)
  have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
  simp only [norm_mul, Complex.norm_real, hu1, mul_one, Real.norm_eq_abs, abs_of_pos hx₀] at heq
  rw [mul_div_cancel_left₀ u (by exact_mod_cast hx₀.ne' : (x₀ : ℂ) ≠ 0)] at heq
  refine ⟨‖z‖, norm_pos_iff.2 hz0, ?_⟩
  rw [← heq, mul_div_cancel₀]
  exact_mod_cast norm_ne_zero_iff.2 hz0

/-- An open interval on a ray, away from the other rays, is the axis of a band inside the
embedded plane which meets the star in that interval alone. -/
theorem exists_band_ray {k : ℕ} (hk : 2 ≤ k) {u : ℂ} (hu : u ^ k = 1) {a b : ℝ} (hab : a < b)
    (h : 0 ≤ a ∨ k = 2) :
    ∃ B : ℂ → ℂ, IsOpenEmbedding B ∧
      B '' {z | z.im = 0} = (fun x : ℝ => (x : ℂ) * u) '' Ioo a b ∧
      range B ∩ star k = B '' {z | z.im = 0} := by
  set φ : ℝ → ℝ := ⇑(OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2)) with hφdef
  set ψ : ℝ → ℝ := ⇑(OpenPartialHomeomorph.univBall (0 : ℝ) 1) with hψdef
  have hr : 0 < (b - a) / 2 := by linarith
  have hφ : IsOpenEmbedding φ := OpenPartialHomeomorph.isOpenEmbedding _ (by simp)
  have hψ : IsOpenEmbedding ψ := OpenPartialHomeomorph.isOpenEmbedding _ (by simp)
  have hφr : range φ = Ioo a b := by
    rw [hφdef, ← image_univ, ← OpenPartialHomeomorph.univBall_source ((a + b) / 2) ((b - a) / 2),
      OpenPartialHomeomorph.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ hr,
      Real.ball_eq_Ioo]
    congr 1 <;> ring
  have hψ0 : ψ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  -- the rectangle
  let R : ℂ → ℂ := fun z => ⟨φ z.re, ψ z.im⟩
  have hR : IsOpenEmbedding R := Complex.equivRealProdCLM.toHomeomorph.symm.isOpenEmbedding.comp
    ((hφ.prodMap hψ).comp Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding)
  have hu0 : u ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hu
    exact zero_ne_one hu
  let rot : ℂ ≃ₜ ℂ := Homeomorph.mulRight₀ u hu0
  have haxis : ∀ (L : ℂ → ℂ), (∀ w : ℂ, w.im = 0 → L w = w) →
      (fun z => L (R z) * u) '' {z | z.im = 0} = (fun x : ℝ => (x : ℂ) * u) '' Ioo a b := by
    intro L hL
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨φ z.re, hφr ▸ mem_range_self _, ?_⟩
      simp only [R, show z.im = 0 from hz, hψ0]
      rw [hL _ rfl]
      rfl
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, rfl⟩ := hφr ▸ hx
      refine ⟨t, Complex.ofReal_im t, ?_⟩
      simp only [R, Complex.ofReal_re, Complex.ofReal_im, hψ0]
      rw [hL _ rfl]
      rfl
  have hstar : ∀ w, w * u ∈ star k ↔ w ∈ star k := fun w => by
    simp [star, mul_pow, hu]
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨fun z => R z * u, rot.isOpenEmbedding.comp hR, haxis id fun _ _ => rfl, ?_⟩
    ext w
    constructor
    · rintro ⟨⟨z, rfl⟩, hw⟩
      refine ⟨z, hψ.injective ?_, rfl⟩
      rw [hψ0]
      simpa [R] using (star_two ▸ (hstar (R z)).1 hw : R z ∈ {z : ℂ | z.im = 0})
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_range_self z, (hstar (R z)).2 ?_⟩
      rw [star_two]
      simp [R, show z.im = 0 from hz, hψ0]
  -- a thin wedge about the ray
  have ha : 0 ≤ a := h.resolve_right hk2
  obtain ⟨δ, hδ, hroots⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ v : ℂ, v ^ k = 1 → v ≠ 1 → 0 < v.re → δ * v.re < |v.im| := by
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ (Polynomial.nthRoots k (1 : ℂ)).toFinset,
        v ≠ 1 → 0 < v.re → δ * v.re < |v.im| := by
      refine (Finset.eventually_all _).2 fun v hv => ?_
      by_cases hv1 : v = 1
      · exact .of_forall fun δ h => absurd hv1 h
      by_cases hvi : v.im = 0
      · refine .of_forall fun δ _ hre => absurd ?_ hv1
        have hn : ‖v‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
          ((Polynomial.mem_nthRoots (by omega)).1 (Multiset.mem_toFinset.1 hv)) (by omega)
        have hv' : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [hvi])
        rw [hv', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre] at hn
        rw [hv', hn, Complex.ofReal_one]
      · have hlim : Tendsto (fun δ : ℝ => δ * v.re) (𝓝[>] 0) (𝓝 0) :=
          ((continuous_mul_const v.re).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
        filter_upwards [hlim.eventually (gt_mem_nhds (abs_pos.2 hvi))] with δ h _ _ using h
    obtain ⟨δ, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, fun v hv => h1 v (Multiset.mem_toFinset.2
      ((Polynomial.mem_nthRoots (by omega)).2 hv))⟩
  let W : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := fun z => ⟨z.re, δ * (z.re * z.im)⟩
      invFun := fun z => ⟨z.re, z.im / (δ * z.re)⟩
      source := {z | 0 < z.re}
      target := {z | 0 < z.re}
      map_source' := fun _ hz => hz
      map_target' := fun _ hz => hz
      left_inv' := fun z hz => Complex.ext rfl (by
        have : (z.re : ℝ) ≠ 0 := ne_of_gt hz
        show δ * (z.re * z.im) / (δ * z.re) = z.im
        field_simp)
      right_inv' := fun z hz => Complex.ext rfl (by
        have : (z.re : ℝ) ≠ 0 := ne_of_gt hz
        show δ * (z.re * (z.im / (δ * z.re))) = z.im
        field_simp)
      open_source := isOpen_lt continuous_const Complex.continuous_re
      open_target := isOpen_lt continuous_const Complex.continuous_re
      continuousOn_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
        (Complex.continuous_re.prodMk (continuous_const.mul
          (Complex.continuous_re.mul Complex.continuous_im)))).continuousOn
      continuousOn_invFun := by
        refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
          (Complex.continuous_re.continuousOn.prodMk (Complex.continuous_im.continuousOn.div
            (continuous_const.mul Complex.continuous_re).continuousOn fun z hz => ?_))
        exact mul_ne_zero hδ.ne' (ne_of_gt hz) }
  have hRpos : ∀ z, R z ∈ W.source := fun z => by
    show 0 < φ z.re
    exact ha.trans_lt (hφr ▸ mem_range_self z.re : φ z.re ∈ Ioo a b).1
  have hRres : IsOpenEmbedding fun z => (⟨R z, hRpos z⟩ : W.source) :=
    IsOpenEmbedding.of_isEmbedding_isOpenMap (hR.isEmbedding.codRestrict _ hRpos)
      (hR.isOpenMap.codRestrict hRpos)
  refine ⟨fun z => W (R z) * u,
    rot.isOpenEmbedding.comp (W.isOpenEmbedding_restrict.comp hRres), haxis W fun w hw => ?_, ?_⟩
  · show (⟨w.re, δ * (w.re * w.im)⟩ : ℂ) = w
    exact Complex.ext rfl (by simp [hw])
  ext w
  constructor
  · rintro ⟨⟨z, rfl⟩, hw⟩
    refine ⟨z, hψ.injective ?_, rfl⟩
    rw [hψ0]
    have hwk := (hstar _).1 hw
    have hxpos : 0 < φ z.re := hRpos z
    have hne : W (R z) ≠ 0 := fun h0 => hxpos.ne' (congrArg Complex.re h0)
    obtain ⟨v, r, hv, -, hrpos, hvr⟩ := exists_ray hwk hne
    have e1 : φ z.re = r * v.re :=
      (show φ z.re = ((r : ℂ) * v).re from congrArg Complex.re hvr).trans (Complex.re_ofReal_mul r v)
    have e2 : δ * (φ z.re * ψ z.im) = r * v.im :=
      (show δ * (φ z.re * ψ z.im) = ((r : ℂ) * v).im from congrArg Complex.im hvr).trans
        (Complex.im_ofReal_mul r v)
    have hvre : 0 < v.re := pos_of_mul_pos_right (e1 ▸ hxpos) hrpos.le
    by_contra hne0
    have hv1 : v ≠ 1 := fun h1 => by
      rw [h1, Complex.one_im, mul_zero] at e2
      rcases mul_eq_zero.1 e2 with h' | h'
      · exact hδ.ne' h'
      · exact hne0 ((mul_eq_zero.1 h').resolve_left hxpos.ne')
    have hlt := hroots v hv hv1 hvre
    have hψ1 : |ψ z.im| < 1 := by
      have : ψ z.im ∈ Metric.ball (0 : ℝ) 1 := by
        rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) one_pos]
        exact OpenPartialHomeomorph.map_source _ (by simp)
      simpa using this
    rw [e1] at e2
    have e3 : δ * v.re * ψ z.im = v.im := mul_left_cancel₀ hrpos.ne' (by linear_combination e2)
    rw [← e3, abs_mul, abs_of_pos (mul_pos hδ hvre)] at hlt
    nlinarith [mul_lt_mul_of_pos_left hψ1 (mul_pos hδ hvre)]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨mem_range_self z, (hstar _).2 ?_⟩
    have : W (R z) = ((φ z.re : ℝ) : ℂ) := by
      show (⟨_, _⟩ : ℂ) = _
      exact Complex.ext (by simp [R]) (by simp [R, show z.im = 0 from hz, hψ0])
    rw [this, star, mem_ofPred_eq, ← Complex.ofReal_pow]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact pow_nonneg (hRpos z).le k⟩

/-- A chart at a point of a surface inside a given neighbourhood. -/
theorem exists_planeChart [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {x : S} {U : Set S}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ e : ℂ → S, IsOpenEmbedding e ∧ e 0 = x ∧ range e ⊆ U := by
  let χ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (χ.isOpen_inter_preimage_symm hU) (χ x)
    ⟨χ.map_source (mem_chart_source _ x), by
      rw [mem_preimage, χ.left_inv (mem_chart_source _ x)]; exact hx⟩
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  set b := OpenPartialHomeomorph.univBall (χ x) ρ
  let P : OpenPartialHomeomorph ℂ S :=
    (L.toHomeomorph.toOpenPartialHomeomorph.trans b).trans χ.symm
  have hsrc : P.source = univ := by
    refine eq_univ_of_forall fun z => ⟨⟨mem_univ z, by simp [b]⟩, ?_⟩
    show b (L z) ∈ χ.target
    exact (hball (OpenPartialHomeomorph.univBall_target (χ x) hρ ▸ b.map_source (by simp [b]))).1
  refine ⟨P, P.isOpenEmbedding hsrc, ?_, ?_⟩
  · show χ.symm (b (L 0)) = x
    simp only [map_zero, b, OpenPartialHomeomorph.univBall_apply_zero]
    exact χ.left_inv (mem_chart_source _ x)
  · rintro _ ⟨z, rfl⟩
    exact (hball (OpenPartialHomeomorph.univBall_target (χ x) hρ ▸
      b.map_source (x := L z) (by simp [b]))).2

/-- A continuous injection of an interval carries the open interval onto an open interval. -/
theorem exists_image_Ioo_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) : ∃ c d, c < d ∧ f '' Ioo a b = Ioo c d := by
  rcases hf.strictMonoOn_of_injOn_Icc' hab.le hi with h | h
  · refine ⟨f a, f b, h (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab,
      Subset.antisymm ?_ (intermediate_value_Ioo hab.le hf)⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨h (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht) ht.1,
      h (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hab.le) ht.2⟩
  · refine ⟨f b, f a, h (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab,
      Subset.antisymm ?_ (intermediate_value_Ioo' hab.le hf)⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨h (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hab.le) ht.2,
      h (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht) ht.1⟩

variable {G : Set S} {e : ℂ → S} {k : ℕ}

/-- A short open piece of an arc inside a fan is the axis of a band which meets the graph in that
piece alone. -/
theorem IsFan.exists_band (h : IsFan G e k) {γ : ℝ → S} {a b : ℝ} (hab : a < b)
    (hγ : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Ioo a b)) (hG : γ '' Icc a b ⊆ G ∩ range e)
    (h0 : e 0 ∉ γ '' Ioo a b ∨ k = 2) (hne : γ a ≠ γ b)
    (ha : γ a ∉ γ '' Ioo a b) (hb : γ b ∉ γ '' Ioo a b) :
    ∃ B : ℂ → S, IsOpenEmbedding B ∧ B '' {z | z.im = 0} = γ '' Ioo a b ∧
      range B ∩ G = γ '' Ioo a b := by
  have he := h.isOpenEmbedding
  set J : Set ℂ := e ⁻¹' (γ '' Ioo a b) with hJdef
  have hJim : e '' J = γ '' Ioo a b :=
    image_preimage_eq_of_subset fun x hx => (hG (image_mono Ioo_subset_Icc_self hx)).2
  have hJc : IsPreconnected J := he.isInducing.isPreconnected_image.1 (hJim ▸
    isPreconnected_Ioo.image _ (hγ.mono Ioo_subset_Icc_self))
  have hJne : J.Nonempty := image_nonempty.1 (hJim ▸ (nonempty_Ioo.2 hab).image γ)
  have hJs : J ⊆ star k := fun z hz => (h.mem_iff z).1 (hG (image_mono Ioo_subset_Icc_self hz)).1
  obtain ⟨u, hu, hu0, hray⟩ : ∃ u : ℂ, u ^ k = 1 ∧ u ≠ 0 ∧
      ∀ z ∈ J, ∃ x : ℝ, z = x * u ∧ (0 < x ∨ k = 2) := by
    by_cases h2 : k = 2
    · refine ⟨1, one_pow k, one_ne_zero, fun z hz => ⟨z.re, ?_, Or.inr h2⟩⟩
      have : z.im = 0 := by
        have := hJs hz
        rwa [h2, star_two] at this
      exact Complex.ext (by simp) (by simp [this])
    · obtain ⟨u, hu, hu1, hr⟩ := exists_ray_of_isPreconnected hJc hJne
        (lt_of_lt_of_le two_pos h.two_le) hJs (h0.resolve_right h2)
      exact ⟨u, hu, fun h => by simp [h] at hu1, fun z hz =>
        (hr z hz).imp fun x hx => ⟨hx.2, Or.inl hx.1⟩⟩
  -- the coordinate along the ray
  set P := he.toOpenPartialHomeomorph e with hP
  set f : ℝ → ℝ := fun t => (P.symm (γ t) / u).re with hfdef
  have hback : ∀ t ∈ Icc a b, e (P.symm (γ t)) = γ t := fun t ht => by
    obtain ⟨z, hz⟩ := (hG (mem_image_of_mem γ ht)).2
    rw [← hz, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hval : ∀ t ∈ Ioo a b, P.symm (γ t) = (f t : ℂ) * u ∧ (0 < f t ∨ k = 2) := fun t ht => by
    obtain ⟨x, hx, hx'⟩ := hray (P.symm (γ t)) (by
      rw [hJdef, mem_preimage, hback t (Ioo_subset_Icc_self ht)]
      exact mem_image_of_mem γ ht)
    have hfx : f t = x := by
      simp only [hfdef, hx, mul_div_cancel_right₀ _ hu0, Complex.ofReal_re]
    exact ⟨by rw [hfx]; exact hx, hfx ▸ hx'⟩
  have hfc : ContinuousOn f (Icc a b) := by
    refine Complex.continuous_re.comp_continuousOn ((ContinuousOn.comp P.continuousOn_symm hγ
      fun t ht => ?_).div_const u)
    rw [hP, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact (hG (mem_image_of_mem γ ht)).2
  have hval' : ∀ t ∈ Icc a b, P.symm (γ t) = (f t : ℂ) * u := by
    have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
    have h1 : ContinuousOn (fun t => P.symm (γ t)) (Icc a b) :=
      ContinuousOn.comp P.continuousOn_symm hγ fun t ht => by
        rw [hP, IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact (hG (mem_image_of_mem γ ht)).2
    refine fun t ht => EqOn.of_subset_closure (fun t ht => (hval t ht).1) h1
      ((Complex.continuous_ofReal.comp_continuousOn hfc).mul continuousOn_const)
      Ioo_subset_Icc_self hcl.ge ht
  have hfi : InjOn f (Icc a b) := fun t ht t' ht' hft => by
    have hγe : γ t = γ t' := by
      rw [← hback t ht, ← hback t' ht', hval' t ht, hval' t' ht', hft]
    by_contra hne'
    rcases ht.1.eq_or_lt with rfl | hta
    · rcases ht'.2.eq_or_lt with rfl | htb
      · exact hne hγe
      · exact ha ⟨t', ⟨ht'.1.lt_of_ne hne', htb⟩, hγe.symm⟩
    rcases ht.2.eq_or_lt with rfl | htb
    · rcases ht'.1.eq_or_lt with rfl | hta'
      · exact hne hγe.symm
      · exact hb ⟨t', ⟨hta', ht'.2.lt_of_ne (Ne.symm hne')⟩, hγe.symm⟩
    rcases ht'.1.eq_or_lt with rfl | hta'
    · exact ha ⟨t, ⟨hta, htb⟩, hγe⟩
    rcases ht'.2.eq_or_lt with rfl | htb'
    · exact hb ⟨t, ⟨hta, htb⟩, hγe⟩
    exact hne' (hi ⟨hta, htb⟩ ⟨hta', htb'⟩ hγe)
  obtain ⟨c, d, hcd, himg⟩ := exists_image_Ioo_eq hab hfc hfi
  have hc : 0 ≤ c ∨ k = 2 := by
    by_cases h2 : k = 2
    · exact Or.inr h2
    refine Or.inl (le_of_forall_gt_imp_ge_of_dense fun x hx => ?_)
    have hmin : c < min x d := lt_min hx hcd
    have hmem : (c + min x d) / 2 ∈ Ioo c d :=
      ⟨by linarith, by linarith [min_le_right x d]⟩
    obtain ⟨t, ht, htx⟩ := himg.ge hmem
    have := (hval t ht).2.resolve_right h2
    rw [htx] at this
    linarith [min_le_left x d]
  obtain ⟨B, hB, hBax, hBstar⟩ := exists_band_ray h.two_le hu hcd hc
  have heq : (e ∘ B) '' {z | z.im = 0} = γ '' Ioo a b := by
    rw [image_comp, hBax, ← himg, image_image, image_image]
    refine image_congr fun t ht => ?_
    rw [← (hval t ht).1, hback t (Ioo_subset_Icc_self ht)]
  refine ⟨e ∘ B, he.comp hB, heq, ?_⟩
  rw [← heq, image_comp]
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact ⟨B z, hBstar ▸ ⟨mem_range_self z, (h.mem_iff _).1 hz⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' : w ∈ range B ∩ star k := hBstar ▸ hw
    obtain ⟨z, rfl⟩ := hw'.1
    exact ⟨mem_range_self z, (h.mem_iff _).2 hw'.2⟩

variable {ι : Type*} {P : Finset S} {c : ι → C(I, S)}

/-- **The complement of a graph of arcs on a closed surface.** -/
theorem IsArcGraph.eulerCharacteristic_compl [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [Fintype ι] (h : IsArcGraph P c)
    {N : ℕ} (hS : IsHomologyFinite S N) :
    (∃ N', IsHomologyFinite ↥((graph P c)ᶜ) N') ∧ eulerCharacteristic ↥((graph P c)ᶜ) =
      eulerCharacteristic S - P.card + Fintype.card ι := by
  classical
  set γ : ι → ℝ → S := fun l => IccExtend zero_le_one (c l) with hγdef
  have hγI : ∀ l (t : I), γ l t = c l t := fun l t => IccExtend_val zero_le_one (c l) t
  have hγc : ∀ l, Continuous (γ l) := fun l => (c l).continuous.Icc_extend'
  have hγG : ∀ l t, γ l t ∈ graph P c := fun l t => Or.inr (mem_iUnion.2 ⟨l, mem_range_self _⟩)
  have hint : ∀ l t, 0 < t → t < 1 → γ l t ∉ P := fun l t h0 h1 => by
    rw [show γ l t = c l ⟨t, h0.le, h1.le⟩ from hγI l ⟨t, h0.le, h1.le⟩]
    exact h.interior_notMem l _ h0 h1
  have hinj : ∀ l l', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ l t = γ l' t' →
      l = l' ∧ t = t' := fun l l' t ht t' ht' he => by
    obtain ⟨h1, h2⟩ := h.interior_injective l l' ⟨t, ht.1.le, ht.2.le⟩ ⟨t', ht'⟩ ht.1 ht.2
      ((hγI l ⟨t, ht.1.le, ht.2.le⟩).symm.trans (he.trans (hγI l' ⟨t', ht'⟩)))
    exact ⟨h1, congrArg Subtype.val h2⟩
  choose e k hfan he0 hk2 hP0 using fun l (t : ℝ) => h.fan (γ l t) (hγG l t)
  -- a common mesh
  obtain ⟨M, hM2, hM⟩ : ∃ M : ℕ, 2 ≤ M ∧ ∀ l (i : ℕ), i < M → ∃ t : ℝ,
      γ l '' Icc ((i : ℝ) / M) ((i + 1 : ℝ) / M) ⊆ range (e l t) := by
    have hl : ∀ l, ∀ᶠ M : ℕ in atTop, ∀ i : ℕ, i < M → ∃ t : ℝ,
        γ l '' Icc ((i : ℝ) / M) ((i + 1 : ℝ) / M) ⊆ range (e l t) := fun l => by
      obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1) isCompact_Icc
        (c := fun t : ℝ => γ l ⁻¹' range (e l t))
        (fun t => (hfan l t).isOpenEmbedding.isOpen_range.preimage (hγc l))
        fun t _ => mem_iUnion.2 ⟨t, ⟨0, he0 l t⟩⟩
      filter_upwards [eventually_gt_atTop ⌈1 / δ⌉₊] with M hM i hi
      have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
      obtain ⟨t, ht⟩ := hcov ((i : ℝ) / M) ⟨by positivity,
        (div_le_one hM').2 (by exact_mod_cast hi.le)⟩
      refine ⟨t, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      refine ht (show s ∈ Metric.ball _ δ from ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : 1 / (M : ℝ) < δ := by
        have : 1 / δ < M := (Nat.le_ceil _).trans_lt (by exact_mod_cast hM)
        rw [div_lt_iff₀ hδ] at this
        rw [div_lt_iff₀ hM']
        linarith
      have h2 := hs.2
      rw [add_div] at h2
      exact ⟨by linarith [hs.1], by linarith⟩
    obtain ⟨M, hM⟩ := ((eventually_all.2 hl).and (eventually_gt_atTop 1)).exists
    exact ⟨M, by omega, fun l => hM.1 l⟩
  have hM0 : 0 < M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  have hIcc : ∀ i : ℕ, i < M → Icc ((i : ℝ) / M) ((i + 1 : ℝ) / M) ⊆ Icc 0 1 := fun i hi t ht =>
    ⟨le_trans (by positivity) ht.1,
      ht.2.trans ((div_le_one hMpos).2 (by exact_mod_cast hi))⟩
  have hIoo : ∀ i : ℕ, i < M → Ioo ((i : ℝ) / M) ((i + 1 : ℝ) / M) ⊆ Ioo 0 1 := fun i hi t ht =>
    ⟨lt_of_le_of_lt (by positivity) ht.1,
      ht.2.trans_le ((div_le_one hMpos).2 (by exact_mod_cast hi))⟩
  -- the points
  let p : ↥P ⊕ (ι × Fin (M - 1)) → S :=
    Sum.elim Subtype.val fun q => γ q.1 (((q.2 : ℕ) + 1 : ℝ) / M)
  have hq : ∀ i : Fin (M - 1), (((i : ℕ) + 1 : ℝ) / M) ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨by positivity, (div_lt_one hMpos).2 (by
      have := i.2
      exact_mod_cast (show (i : ℕ) + 1 < M by omega))⟩
  have hpi : Injective p := by
    rintro (x | ⟨l, i⟩) (y | ⟨l', j⟩) hxy
    · exact congrArg Sum.inl (Subtype.ext hxy)
    · exact absurd (show γ l' _ ∈ P from (show (x : S) = γ l' _ from hxy) ▸ x.2) (hint l' _ (hq j).1 (hq j).2)
    · exact absurd (show γ l _ ∈ P from (show γ l _ = y from hxy) ▸ y.2)
        (hint l _ (hq i).1 (hq i).2)
    · obtain ⟨rfl, ht⟩ := hinj l l' _ (hq i) _ (Ioo_subset_Icc_self (hq j)) hxy
      rw [div_left_inj' hMpos.ne', add_left_inj, Nat.cast_inj] at ht
      rw [Fin.ext ht]
  have hend : ∀ l (i : ℕ), i ≤ M → γ l ((i : ℝ) / M) ∈ range p := fun l i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine ⟨Sum.inl ⟨c l 0, (h.ends l).1⟩, ?_⟩
      rw [Nat.cast_zero, zero_div]
      exact (hγI l 0).symm
    rcases hi.eq_or_lt with rfl | hlt
    · refine ⟨Sum.inl ⟨c l 1, (h.ends l).2⟩, ?_⟩
      rw [div_self hMpos.ne']
      exact (hγI l 1).symm
    · refine ⟨Sum.inr (l, ⟨i - 1, by omega⟩), ?_⟩
      show γ l ((((i - 1 : ℕ) : ℝ) + 1) / M) = _
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hi0]
  have hoff : ∀ q l (i : Fin M),
      p q ∉ γ l '' Ioo ((i : ℝ) / M) ((i + 1 : ℝ) / M) := by
    rintro (x | ⟨l', j⟩) l i ⟨t, ht, he⟩
    · exact hint l t (hIoo i i.2 ht).1 (hIoo i i.2 ht).2
        (show γ l t ∈ P from (show γ l t = x from he) ▸ x.2)
    · obtain ⟨-, h2⟩ := hinj l l' t (hIoo i i.2 ht) _ (Ioo_subset_Icc_self (hq j)) he
      rw [h2, mem_Ioo, div_lt_div_iff_of_pos_right hMpos, div_lt_div_iff_of_pos_right hMpos] at ht
      have : (i : ℕ) < (j : ℕ) + 1 ∧ (j : ℕ) + 1 < (i : ℕ) + 1 := by exact_mod_cast ht
      omega
  choose E hE hE0 hEU using fun q => exists_planeChart (x := p q)
    ((toFinite (range p \ {p q})).isClosed.isOpen_compl) (fun hh => hh.2 rfl)
  -- the bands
  have hband : ∀ li : ι × Fin M, ∃ B : ℂ → S, IsOpenEmbedding B ∧
      B '' {z | z.im = 0} = γ li.1 '' Ioo ((li.2 : ℝ) / M) ((li.2 + 1 : ℝ) / M) ∧
      range B ∩ graph P c = γ li.1 '' Ioo ((li.2 : ℝ) / M) ((li.2 + 1 : ℝ) / M) := by
    rintro ⟨l, i⟩
    obtain ⟨t, ht⟩ := hM l i i.2
    have hab : (i : ℝ) / M < (i + 1 : ℝ) / M := div_lt_div_of_pos_right (lt_add_one _) hMpos
    refine (hfan l t).exists_band hab (hγc l).continuousOn ?_ (fun x hx => ⟨?_, ht hx⟩) ?_ ?_ ?_ ?_
    · exact fun s hs s' hs' hss => (hinj l l s (hIoo i i.2 hs) s'
        (Ioo_subset_Icc_self (hIoo i i.2 hs')) hss).2
    · obtain ⟨s, -, rfl⟩ := hx
      exact hγG l s
    · by_cases hP : γ l t ∈ P
      · refine Or.inl ?_
        rw [he0]
        exact hoff (Sum.inl ⟨_, hP⟩) l i
      · exact Or.inr (hk2 l t hP)
    · -- the ends differ
      intro heq
      rcases lt_or_ge 0 (i : ℕ) with hi | hi
      · exact hab.ne (hinj l l _ ⟨by positivity, hab.trans_le ((div_le_one hMpos).2
          (by exact_mod_cast i.2))⟩ _ (hIcc i i.2 ⟨hab.le, le_rfl⟩) heq).2
      rcases lt_or_ge ((i : ℕ) + 1) M with hi' | hi'
      · exact hab.ne' (hinj l l _ ⟨by positivity, (div_lt_one hMpos).2 (by exact_mod_cast hi')⟩ _
          (hIcc i i.2 ⟨le_rfl, hab.le⟩) heq.symm).2
      · have := i.2
        omega
    · rintro hx
      obtain ⟨q, hq'⟩ := hend l i i.2.le
      exact hoff q l i (hq' ▸ hx)
    · rintro hx
      obtain ⟨q, hq'⟩ := hend l ((i : ℕ) + 1) i.2
      rw [Nat.cast_add_one] at hq'
      exact hoff q l i (hq' ▸ hx)
  choose B hB hBax hBG using hband
  have hpG : ∀ q, p q ∈ graph P c := fun q => by
    rcases q with x | ⟨l, i⟩
    exacts [Or.inl x.2, hγG l _]
  have hclosed : ∀ li, IsClosed (B li '' {z | z.im = 0} ∪ range fun q => E q 0) := fun li => by
    have heq : B li '' {z | z.im = 0} ∪ range (fun q => E q 0) =
        γ li.1 '' Icc ((li.2 : ℝ) / M) ((li.2 + 1 : ℝ) / M) ∪ range p := by
      simp only [hE0, hBax li]
      refine Subset.antisymm (union_subset_union_left _ (image_mono Ioo_subset_Icc_self))
        (union_subset ?_ subset_union_right)
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | hs1
      · exact Or.inr (hend li.1 li.2 li.2.2.le)
      rcases hs.2.eq_or_lt with rfl | hs2
      · refine Or.inr ?_
        have := hend li.1 ((li.2 : ℕ) + 1) li.2.2
        rwa [Nat.cast_add_one] at this
      · exact Or.inl ⟨s, ⟨hs1, hs2⟩, rfl⟩
    rw [heq]
    exact (isCompact_Icc.image (hγc li.1)).isClosed.union (finite_range p).isClosed
  have hdis : ∀ li lj, li ≠ lj → Disjoint (range (B li)) (B lj '' {z | z.im = 0}) := by
    intro li lj hne
    rw [disjoint_left]
    intro x hx hx'
    rw [hBax lj] at hx'
    obtain ⟨s', hs', rfl⟩ := hx'
    obtain ⟨s, hs, hss⟩ := (hBG li).subset ⟨hx, hγG _ _⟩
    obtain ⟨hl, rfl⟩ := hinj li.1 lj.1 s (hIoo _ li.2.2 hs) s'
      (Ioo_subset_Icc_self (hIoo _ lj.2.2 hs')) hss
    refine hne (Prod.ext hl (Fin.ext ?_))
    have a1 := lt_trans hs.1 hs'.2
    have a2 := lt_trans hs'.1 hs.2
    rw [div_lt_div_iff_of_pos_right hMpos] at a1 a2
    have : (li.2 : ℕ) < (lj.2 : ℕ) + 1 ∧ (lj.2 : ℕ) < (li.2 : ℕ) + 1 := by exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    omega
  obtain ⟨h1, h2⟩ := eulerCharacteristic_compl_points_union_arcs E hE
    (fun q q' hqq hr => hEU q hr (show E q' 0 ∈ range p \ {p q} from
      ⟨⟨q', (hE0 q').symm⟩, fun hh => hqq (hpi ((hE0 q').symm.trans hh)).symm⟩))
    B hB (fun li q hr => hoff q li.1 li.2 (hBG li ▸ ⟨by rw [← hE0 q]; exact hr, hpG q⟩))
    hclosed hdis hS
  have hset : (range fun q => E q 0) ∪ ⋃ li, B li '' {z | z.im = 0} = graph P c := by
    simp only [hE0, hBax]
    refine Subset.antisymm (union_subset (range_subset_iff.2 hpG)
      (iUnion_subset fun li => image_subset_iff.2 fun s _ => hγG li.1 s)) ?_
    rintro x (hx | hx)
    · exact Or.inl ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    obtain ⟨l, ⟨t, rfl⟩⟩ := mem_iUnion.1 hx
    rw [← hγI l t]
    set i : ℕ := ⌊(t : ℝ) * M⌋₊
    have hi1 : (i : ℝ) ≤ (t : ℝ) * M := Nat.floor_le (mul_nonneg t.2.1 hMpos.le)
    have hi2 : (t : ℝ) * M < i + 1 := Nat.lt_floor_add_one _
    rcases hi1.eq_or_lt with heq | hlt
    · have hti : (t : ℝ) = (i : ℝ) / M := by rw [eq_div_iff hMpos.ne']; linarith
      rw [hti]
      refine Or.inl (hend l i ?_)
      exact Nat.cast_le.1 (heq.le.trans (mul_le_of_le_one_left hMpos.le t.2.2))
    · have hiM : i < M := Nat.cast_lt.1 (hlt.trans_le (mul_le_of_le_one_left hMpos.le t.2.2))
      exact Or.inr (mem_iUnion.2 ⟨(l, ⟨i, hiM⟩), ⟨t,
        ⟨(div_lt_iff₀ hMpos).2 hlt, (lt_div_iff₀ hMpos).2 hi2⟩, rfl⟩⟩)
  rw [hset] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
  push_cast [Nat.cast_sub (show 1 ≤ M by omega)]
  ring

end Surface

end
