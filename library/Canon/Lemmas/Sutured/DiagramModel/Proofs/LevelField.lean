/-
The gradient-like field of a sutured manifold from a field with a level.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CopyDiagram.PushedHeight
import Canon.Lemmas.Manifold.HalfSpaceBoundaryPaths
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardMinimum
import Canon.Lemmas.Sutured.BoundaryHeight
import Canon.Lemmas.Sutured.Decomposition.Move
import Canon.Lemmas.Sutured.DiagramOfField.Push

/-!
# Gradient-like fields from fields with a level

On a sutured manifold without tori let a field leave along `R₊` and enter along `R₋`, and let it
increase a level that is a multiple of the height on the annuli.  Blended near the annuli with a
vertical field, and with the level pushed to `±1` on `R±`, it is gradient-like, with the same zeros
and the same middle level.

## Main results

* `Sutured.SuturedManifold.exists_isGradientLike_of_level`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The derivative of a function along a vector. -/
private abbrev rate {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    (G : N → ℝ) (q : N) (v : TangentSpace (𝓡∂ 3) q) : ℝ :=
  mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q v

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The differential of a function constant on the boundary near a point of it is a multiple of
the first coordinate, not negative if the point is a minimum. -/
theorem exists_mfderiv_eq_coord {G : M → ℝ} {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (hG : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) G q)
    (hc : ∀ᶠ r in 𝓝 q, r ∈ (𝓡∂ 3).boundary M → G r = G q) :
    ∃ k : ℝ, (∀ v : E3, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q v) = k * v 0) ∧
      ((∀ r, G q ≤ G r) → 0 ≤ k) := by
  obtain ⟨l, hl⟩ : ∃ l : E3 →L[ℝ] ℝ, ∀ v : E3, l v = rate G q v :=
    ⟨mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q, fun _ => rfl⟩
  set u : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hu : u 0 = 1 := by simp [u]
  refine ⟨rate G q u, fun v => ?_, fun hmin => ?_⟩
  · have h := (hl (v - v 0 • u)).trans
      (Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary hq hG hc (v := v - v 0 • u)
        (by simp [PiLp.sub_apply, PiLp.smul_apply, hu]))
    show rate G q v = rate G q u * v 0
    rw [← hl, ← hl]
    rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h
    rw [h, mul_comm]
  · have hout : Manifold.IsOutwardPointing (𝓡∂ 3) q (show TangentSpace (𝓡∂ 3) q from -u) :=
      (Manifold.isOutwardPointing_iff_apply_zero_neg q (-u)).2 ⟨hq, by simp [PiLp.neg_apply, hu]⟩
    have h : l (-u) ≤ 0 := (hl (-u)).trans_le (hout.mfderiv_nonpos hG hmin)
    rw [map_neg, hl] at h
    linarith

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

namespace SuturedManifold

/-- **A gradient-like field from a field with a level.**  The field `w₀` leaves along `R₊`, enters
along `R₋` and increases the level `E` away from its zeros; on the annuli the level is a multiple of
the height.  Then there is a gradient-like field that is `w₀` off a given neighbourhood `U` of the
annuli, with a height that has the middle level of `E` and, at the zeros, its values. -/
theorem exists_isGradientLike_of_level (γ : SuturedManifold o) (hT : γ.tori = ∅)
    {w₀ : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw₀ : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w₀ q⟩ : TangentBundle (𝓡∂ 3) M))
    {E : M → ℝ} (hE : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ E) (hE1 : ∀ q, |E q| < 1)
    (hinc : ∀ q, w₀ q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) E q (w₀ q)))
    {d : ℕ} {a b : Fin d → M} (ha : Injective a) (hb : Injective b)
    (hab : Disjoint (range a) (range b)) (hz : ∀ q, w₀ q = 0 ↔ q ∈ range a ∪ range b)
    (hla : ∀ i, IsLowerSaddle w₀ E (a i)) (hub : ∀ j, IsUpperSaddle w₀ E (b j))
    (hP : ∀ q ∈ γ.rPlus, 0 < E q ∧ Manifold.IsOutwardPointing (𝓡∂ 3) q (w₀ q))
    (hM : ∀ q ∈ γ.rMinus, E q < 0 ∧ Manifold.IsOutwardPointing (𝓡∂ 3) q (-w₀ q))
    {c : ℝ} (hc : 0 < c) (hcol : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, E (γ.collar i (z, t)) = c * t)
    {U : Set M} (hU : IsOpen U) (hAU : γ.annuli ⊆ U) :
    ∃ (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ), IsGradientLike γ w f a b ∧
      (∀ q, f q = 0 ↔ E q = 0) ∧ (∀ q ∉ U, w q = w₀ q) ∧ (∀ i, f (a i) = E (a i)) ∧
      (∀ j, f (b j) = E (b j)) ∧
      ∀ q, w₀ q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) E q (w q)) := by
  classical
  obtain ⟨g, wb, Ub, hUbo, hUbb, hgs, hwbs, ⟨hgm, hgp, hgsut⟩, hgI, hgint, hbvb, -, hgpos⟩ :=
    γ.exists_boundaryHeight hT
  -- the zeros are in the interior
  have hne : ∀ q ∈ (𝓡∂ 3).boundary M, w₀ q ≠ 0 := fun q hq h0 => by
    have hi : (𝓡∂ 3).IsInteriorPoint q := by
      rcases (hz q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      exacts [(hla i).1.1, (hub j).1.1]
    exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint q).1 hq hi
  have hZc : IsClosed (range a ∪ range b) := ((finite_range a).union (finite_range b)).isClosed
  -- the annuli
  have hnotEdge : ∀ q, q ∉ γ.annuli → q ∉ γ.edges := fun q hq ⟨i, z, he⟩ => hq <| by
    rcases he with rfl | rfl <;> exact (collar_mem_annuli_iff _ _).2 (by norm_num)
  have hline : ∀ i z (t : ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => γ.collar i (z, r)) t := fun i z t =>
    (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
      (by simp)
  have hderiv : ∀ (G : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G → ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ r d : ℝ, 0 < r ∧ HasDerivAt (fun s => G (γ.collar i (z, s))) d t ∧
        rate G (γ.collar i (z, t)) (wb (γ.collar i (z, t))) = r * d := fun G hG i z t ht => by
    obtain ⟨r, hr, hreq⟩ := (hbvb _).2.2 i z t ht rfl
    refine ⟨r, rate G _ (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ)), hr,
      Manifold.hasDerivAt_comp_of_hasMFDerivAt
      ((hG _).mdifferentiableAt (by simp)) ?_, ?_⟩
    · exact (hline i z t).hasMFDerivAt.congr_mfderiv
        (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm)
    · refine (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G _) hreq).trans ?_
      exact map_smul (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G _) r _
  have hEA : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1,
      0 < rate E (γ.collar i (z, t)) (wb (γ.collar i (z, t))) := fun i z t ht => by
    obtain ⟨r, d, hr, hd, he⟩ := hderiv E hE i z t ht
    have hd' : d = c :=
      (uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) t ht).eq_deriv _ hd.hasDerivWithinAt
        ((((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt.congr_of_mem
          (fun s hs => hcol i z s hs) ht)
    rw [he, hd']
    exact mul_pos hr hc
  -- the blend near the annuli
  have hdE : Continuous fun q => rate E q (wb q) :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hE hwbs.contMDiffOn)).continuous
  set V : Set M := U ∩ (range a ∪ range b)ᶜ ∩ {q | 0 < rate E q (wb q)}
  have hVo : IsOpen V := (hU.inter hZc.isOpen_compl).inter (isOpen_lt continuous_const hdE)
  have hAc : IsClosed γ.annuli := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (isClosed_Icc.preimage continuous_snd) fun p hp => ⟨mem_univ _, hp⟩).image
      (γ.collar i).contMDiff.continuous |>.isClosed
  have hAV : γ.annuli ⊆ V := fun q hq => by
    refine ⟨⟨hAU hq, fun h => ?_⟩, ?_⟩
    all_goals obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hq
    · exact hne _ (γ.collar_subset i (mem_range_self _)) ((hz _).2 h)
    · exact hEA i z t ht
  obtain ⟨V₁, hV₁o, hAV₁, hV₁V⟩ := normal_exists_closure_subset hAc hVo hAV
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡∂ 3) (t := closure V₁) hAc (hAV₁.trans (interior_maximal subset_closure hV₁o))
  obtain ⟨O, hOo, hAO, hO1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  set w : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => χ q • wb q + (1 - χ q) • w₀ q
  have hws : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) :=
    (χ.contMDiff.smul_section hwbs).add_section
      ((contMDiff_const.sub χ.contMDiff).smul_section hw₀)
  have hoff : ∀ q ∉ closure V₁, w q = w₀ q := fun q hq => by simp [w, hχ0 q hq]
  have hrate : ∀ (G : M → ℝ) q,
      rate G q (w q) = χ q * rate G q (wb q) + (1 - χ q) * rate G q (w₀ q) := fun G q => by
    let L : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q
    show L (χ q • (show E3 from wb q) + (1 - χ q) • (show E3 from w₀ q)) = _
    rw [map_add, map_smul, map_smul]
    rfl
  have hEw : ∀ q, w₀ q ≠ 0 → 0 < rate E q (w q) := fun q hq => by
    obtain ⟨h0, h1⟩ := hχI q
    rw [hrate]
    rcases h0.eq_or_lt with hz | hz
    · rw [← hz, zero_mul, zero_add, sub_zero, one_mul]
      exact hinc q hq
    · exact add_pos_of_pos_of_nonneg
        (mul_pos hz (hV₁V (by_contra fun hn => hz.ne' (hχ0 q hn))).2)
        (mul_nonneg (sub_nonneg.2 h1) (hinc q hq).le)
  have hzV : ∀ {q}, w₀ q = 0 → q ∉ closure V₁ := fun h0 hq => (hV₁V hq).1.2 ((hz _).1 h0)
  have hwz : ∀ q, w q = 0 ↔ w₀ q = 0 := fun q => by
    refine ⟨fun h0 => by_contra fun hne => (hEw q hne).ne' ?_, fun h0 => ?_⟩
    · rw [h0]
      exact map_zero (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) E q)
    · rw [hoff q (hzV h0), h0]
  -- the two sides
  have hsides : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ γ.annuli →
      q ∈ γ.rPlus \ γ.annuli ∨ q ∈ γ.rMinus \ γ.annuli := fun q hq hqA =>
    ((mem_rPlus_or_rMinus_or_annuli hT hq).resolve_right hqA).imp (⟨·, hqA⟩) (⟨·, hqA⟩)
  have hw₀P : ∀ q ∈ γ.rPlus \ γ.annuli, (show E3 from w₀ q) 0 < 0 := fun q hq =>
    ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 (hP q hq.1).2).2
  have hw₀M : ∀ q ∈ γ.rMinus \ γ.annuli, 0 < (show E3 from w₀ q) 0 := fun q hq =>
    neg_lt_zero.1 ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 (hM q hq.1).2).2
  have hg₀ : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ γ.annuli → 0 < rate g q (w₀ q) := fun q hq hqA => by
    have key : (∀ᶠ r in 𝓝 q, r ∈ (𝓡∂ 3).boundary M → g r = g q) →
        0 < (show E3 from wb q) 0 * (show E3 from w₀ q) 0 → 0 < rate g q (w₀ q) := by
      intro hc hs
      obtain ⟨k, hk, -⟩ := exists_mfderiv_eq_coord hq ((hgs q).mdifferentiableAt (by simp)) hc
      have hv : 0 < k * (show E3 from wb q) 0 :=
        (hgpos q (hUbb hq) (hnotEdge q hqA)).trans_eq (hk _)
      refine lt_of_lt_of_eq ?_ (hk _).symm
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_pos (pos_of_mul_pos_left hv h1.le) h2
      · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hv h1.le) h2
    rcases hsides q hq hqA with h' | h'
    · refine key ?_ (mul_pos_of_neg_of_neg
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbvb q).1 h')).2 (hw₀P q h'))
      filter_upwards [(γ.isClosed_rMinus.union hAc).isOpen_compl.mem_nhds
        (show q ∉ γ.rMinus ∪ γ.annuli from fun hh' =>
          hh'.elim (disjoint_left.1 γ.disjoint_rPlus_rMinus h'.1) h'.2)] with r hr hrb
      rcases hsides r hrb (fun hA' => hr (Or.inr hA')) with h'' | h''
      · rw [hgp r h''.1, hgp q h'.1]
      · exact absurd (Or.inl h''.1) hr
    · refine key ?_ (mul_pos (neg_lt_zero.1
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbvb q).2.1 h')).2) (hw₀M q h'))
      filter_upwards [(γ.isClosed_rPlus.union hAc).isOpen_compl.mem_nhds
        (show q ∉ γ.rPlus ∪ γ.annuli from fun hh' =>
          hh'.elim (disjoint_right.1 γ.disjoint_rPlus_rMinus h'.1) h'.2)] with r hr hrb
      rcases hsides r hrb (fun hA' => hr (Or.inr hA')) with h'' | h''
      · exact absurd (Or.inl h''.1) hr
      · rw [hgm r h''.1, hgm q h'.1]
  -- inside the annuli the boundary height is not extreme
  have hsign : ∀ i z, ∀ t ∈ Ioo (-1 : ℝ) 1, |g (γ.collar i (z, t))| < 1 := fun i z t ht => by
    have hmono : StrictMonoOn (fun s => g (γ.collar i (z, s))) (Icc (-1 : ℝ) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hgs.continuous.comp ((γ.collar i).contMDiff.continuous.comp
          (Continuous.prodMk_right z))).continuousOn fun s hs => by
        rw [interior_Icc] at hs
        obtain ⟨r, d, hr, hd, he⟩ := hderiv g hgs i z s (Ioo_subset_Icc_self hs)
        rw [hd.deriv]
        have hne : γ.collar i (z, s) ∉ γ.edges := by
          rintro ⟨i', z', hq | hq⟩
          · have hmem := (γ.mem_rMinus_iff i' (z', -1)).2 le_rfl
            rw [← hq, γ.mem_rMinus_iff] at hmem
            exact hmem.not_gt hs.1
          · have hmem := (γ.mem_rPlus_iff i' (z', 1)).2 le_rfl
            rw [← hq, γ.mem_rPlus_iff] at hmem
            exact hmem.not_gt hs.2
        exact pos_of_mul_pos_right
          ((hgpos _ (hUbb (γ.collar_subset i (mem_range_self _))) hne).trans_eq he) hr.le
    have hI := Ioo_subset_Icc_self ht
    exact abs_lt.2 ⟨(hgI _).1.trans_lt (hmono (by norm_num) hI ht.1),
      (hmono hI (by norm_num) ht.2).trans_le (hgI _).2⟩
  -- where the boundary height increases
  have hdg : Continuous fun q => rate g q (w₀ q) :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hgs hw₀.contMDiffOn)).continuous
  set Ω : Set M := Ub ∩ (O ∪ {q | 0 < rate g q (w₀ q)})
  have hΩo : IsOpen Ω := hUbo.inter (hOo.union (isOpen_lt continuous_const hdg))
  have hΩb : (𝓡∂ 3).boundary M ⊆ Ω := fun q hq => ⟨hUbb hq, by
    by_cases hqA : q ∈ γ.annuli
    · exact Or.inl (hAO hqA)
    · exact Or.inr (hg₀ q hq hqA)⟩
  have hgΩ : ∀ q ∈ Ω, q ∉ γ.edges → 0 < rate g q (w q) := by
    intro q ⟨hqb, hq⟩ hqe
    rw [hrate]
    rcases hq with hq | hq
    · rw [hO1 q hq, one_mul, sub_self, zero_mul, add_zero]
      exact hgpos q hqb hqe
    · obtain ⟨h0, h1⟩ := hχI q
      rcases h1.eq_or_lt with hz | hz
      · rw [hz, one_mul, sub_self, zero_mul, add_zero]
        exact hgpos q hqb hqe
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h0 (hgpos q hqb hqe).le)
          (mul_pos (sub_pos.2 hz) hq)
  -- the pushed height
  set Z : Set M := Ωᶜ ∪ (range a ∪ range b) ∪ {q | g q * E q ≤ 0}
  have hZ : IsClosed Z := (hΩo.isClosed_compl.union hZc).union
    (isClosed_le (hgs.continuous.mul hE.continuous) continuous_const)
  have hZlt : ∀ q ∈ Z, |g q| < 1 := fun q hq => by
    by_cases hqi : q ∈ (𝓡∂ 3).interior M
    · exact abs_lt.2 (hgint q hqi)
    have hqb : q ∈ (𝓡∂ 3).boundary M := by
      rw [← (𝓡∂ 3).compl_interior]
      exact hqi
    rcases hq with (hq | hq) | hq
    · exact absurd (hΩb hqb) hq
    · exact absurd ((hz q).2 hq) (hne q hqb)
    rw [γ.boundary_eq, hT, union_empty] at hqb
    rcases hqb with (hp | hm) | hi'
    · exact absurd (show 0 < g q * E q by rw [hgp q hp, one_mul]; exact (hP q hp).1) hq.not_gt
    · exact absurd (show 0 < g q * E q by
        rw [hgm q hm, neg_one_mul, neg_pos]; exact (hM q hm).1) hq.not_gt
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hi'
      exact hsign i z t ht
  obtain ⟨f, hfs, hfI, hf0, hf1, hfm1, hfE, hfpos⟩ := FarFloer.Sutured.exists_pushedHeight hE hgs
    hE1 hgI hZ hZlt fun q hq => lt_of_not_ge fun hn => hq (Or.inr hn)
  have hfz : ∀ {q}, w₀ q = 0 → f q = E q := fun {q} hq =>
    hfE q (Or.inl (Or.inl (Or.inr ((hz q).1 hq))))
  have hza : ∀ i, w₀ (a i) = 0 := fun i => (hz _).2 (Or.inl ⟨i, rfl⟩)
  have hzb : ∀ j, w₀ (b j) = 0 := fun j => (hz _).2 (Or.inr ⟨j, rfl⟩)
  refine ⟨w, f, ⟨hws, hfs, ⟨ha, hb, hab⟩, fun q => (hwz q).trans (hz q), fun i => ?_,
    fun j => ?_, ⟨hfI, fun q hq => hfm1 q (hgm q hq), fun q hq => hf1 q (hgp q hq), fun i z => ?_⟩,
    fun q hqe hne' => ?_, fun q => ⟨fun hq => ?_, fun hq => ?_, fun i z t ht hq => ?_⟩⟩,
    hf0, fun q hq => hoff q fun h => hq (hV₁V h).1.1, fun i => hfz (hza i), fun j => hfz (hzb j),
    hEw⟩
  · exact ⟨(hla i).1.congr_on_open isClosed_closure.isOpen_compl (hzV (hza i)) fun r hr =>
      hoff r hr, (hfz (hza i)).trans_lt (hla i).2⟩
  · exact ⟨(hub j).1.congr_on_open isClosed_closure.isOpen_compl (hzV (hzb j)) fun r hr =>
      hoff r hr, (hub j).2.trans_eq (hfz (hzb j)).symm⟩
  · rw [hfE _ (Or.inr (hgsut i z))]
    exact (hcol i z 0 (by norm_num)).trans (mul_zero c)
  · exact hfpos q (w q) (hEw q fun h0 => hne' ((hwz q).2 h0)) fun hqZ =>
      hgΩ q (by_contra fun hn => hqZ (Or.inl (Or.inl hn))) hqe
  · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
      ⟨γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hq.1))), ?_⟩
    have h1 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbvb q).1 hq)).2
    show (χ q • (show E3 from wb q) + (1 - χ q) • (show E3 from w₀ q)) 0 < 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases (hχI q).2.eq_or_lt with hz' | hz'
    · rw [hz', one_mul, sub_self, zero_mul, add_zero]; exact h1
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (hχI q).1 h1.le)
        (mul_neg_of_pos_of_neg (sub_pos.2 hz') (hw₀P q hq))
  · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
      ⟨γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hq.1))), ?_⟩
    have h1 : 0 < (show E3 from wb q) 0 :=
      neg_lt_zero.1 ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbvb q).2.1 hq)).2
    show (-(χ q • (show E3 from wb q) + (1 - χ q) • (show E3 from w₀ q))) 0 < 0
    rw [PiLp.neg_apply, neg_lt_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul]
    rcases (hχI q).2.eq_or_lt with hz' | hz'
    · rw [hz', one_mul, sub_self, zero_mul, add_zero]; exact h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hχI q).1 h1.le)
        (mul_pos (sub_pos.2 hz') (hw₀M q hq))
  · obtain ⟨r, hr, hreq⟩ := (hbvb q).2.2 i z t ht hq
    refine ⟨r, hr, ?_⟩
    show χ q • (show E3 from wb q) + (1 - χ q) • (show E3 from w₀ q) = _
    rw [hO1 q (hAO (mem_iUnion.2 ⟨i, (z, t), ht, hq⟩)), one_smul, sub_self, zero_smul, add_zero]
    exact hreq

end SuturedManifold

end Sutured

end
