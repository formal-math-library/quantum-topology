/-
The class of the chain of a slide.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FootClass
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FootFamily
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelTransfer
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideChain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideCorners

/-!
# The class of a slid chain

Two joins from one corner to two copies of one point are the same class. So the classes of the
three arcs of a slide make one pushed chain between two joins. A knot in the band which agrees with
that of the band above a height moves no point of the chain pushed into the solid torus beside the
band, so the foot of the chain for this knot has the class of the three arcs.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.IsEdgeJoin.homotopic_of_coverMap_eq`
* `Manifold3.SeifertIsotopy.IsBandPushed.exists_slidClass`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

section Paths

variable {Y : Type*} [TopologicalSpace Y] {x y z : Y}

/-- The first half of a concatenation. -/
private theorem trans_apply_of_le (p : Path x y) (q : Path y z) {v : I} (hv : (v : ℝ) ≤ 1 / 2) :
    (p.trans q) v = p.extend (2 * v) := by
  rw [Path.trans_apply, dif_pos hv, Path.extend_apply _ (unitInterval.mul_pos_mem_iff two_pos
    |>.2 ⟨v.2.1, hv⟩)]

/-- The second half of a concatenation. -/
private theorem trans_apply_of_ge (p : Path x y) (q : Path y z) {v : I} (hv : 1 / 2 ≤ (v : ℝ)) :
    (p.trans q) v = q.extend (2 * v - 1) := by
  rcases hv.eq_or_lt with he | hlt
  · rw [trans_apply_of_le p q he.ge, ← he]
    norm_num
  · rw [Path.trans_apply, dif_neg hlt.not_ge,
      Path.extend_apply _ (unitInterval.two_mul_sub_one_mem_iff.2 ⟨hv, v.2.2⟩)]

/-- Three classes closed up by equal joins at the inner corners. -/
private theorem mk_chain {z₀ z₁ k₂ k₃ a₁ b₁ b₁' a₂ b₂ b₂' : Y} (KA : Path z₀ a₁)
    (KA' : Path k₂ b₁) (KL : Path k₂ b₁') (KL' : Path k₃ b₂') (KB : Path z₁ a₂)
    (KB' : Path k₃ b₂) (pA : Path a₁ b₁) (pL : Path b₁' b₂') (pB : Path a₂ b₂)
    (e₁ : b₁ = b₁') (e₂ : b₂ = b₂') (hA : KA'.Homotopic (KL.cast rfl e₁))
    (hB : KB'.Homotopic (KL'.cast rfl e₂)) :
    ((((Path.Homotopic.Quotient.mk KA).trans (Path.Homotopic.Quotient.mk pA)).trans
        (Path.Homotopic.Quotient.mk KA').symm).trans
        (((Path.Homotopic.Quotient.mk KL).trans (Path.Homotopic.Quotient.mk pL)).trans
          (Path.Homotopic.Quotient.mk KL').symm)).trans
        (((Path.Homotopic.Quotient.mk KB).trans (Path.Homotopic.Quotient.mk pB)).trans
          (Path.Homotopic.Quotient.mk KB').symm).symm =
      ((Path.Homotopic.Quotient.mk KA).trans (Path.Homotopic.Quotient.mk
        ((pA.trans (pL.cast e₁ e₂)).trans pB.symm))).trans
        (Path.Homotopic.Quotient.mk KB).symm := by
  subst e₁ e₂
  rw [show Path.Homotopic.Quotient.mk KA' = Path.Homotopic.Quotient.mk KL from
      Path.Homotopic.Quotient.eq.2 hA,
    show Path.Homotopic.Quotient.mk KB' = Path.Homotopic.Quotient.mk KL' from
      Path.Homotopic.Quotient.eq.2 hB]
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm, Path.symm_symm, Path.cast_rfl_rfl]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  simp only [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)
    (Path.Homotopic.Quotient.mk _), Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

end Paths

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ γ₁ : ℝ → M} {Θ Θ₁ : ℝ → M → M} {α : ℕ} {a : ℝ × ℝ → M} {U : Set M} {Φ : C(SolidTorus, M)}
  {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ} {q κ : ℤ} {c c' d d' T : ℝ} {η : I}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A homotopy given by a square of points of a level. -/
private theorem isHomotopicOff_level {K : Set M} {x y : {y : M // h y = T}} {F : I × I → M}
    (hF : Continuous F) (hT : ∀ s, h (F s) = T) (p q : Path x y)
    (h0 : ∀ u, (p u : M) = F (0, u)) (h1 : ∀ u, (q u : M) = F (1, u))
    (hends : ∀ r, F (r, 0) = x ∧ F (r, 1) = y)
    (hoff : ∀ r u : I, 0 < u → u < 1 → F (r, u) ∉ K) :
    IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ K} p q := by
  refine ⟨{ toFun := fun s => ⟨F s, hT s⟩
            continuous_toFun := hF.subtype_mk _
            map_zero_left := fun u => Subtype.ext (h0 u).symm
            map_one_left := fun u => Subtype.ext (h1 u).symm
            prop' := fun r u hu => ?_ }, hoff⟩
  rcases hu with rfl | rfl <;> refine Subtype.ext ?_
  · exact (hends r).1.trans (congrArg Subtype.val p.source).symm
  · exact (hends r).2.trans (congrArg Subtype.val p.target).symm

namespace IsBandPushed

variable {hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η}

/-- A join is the push of a segment of the left edge. -/
private theorem IsEdgeJoin.exists_leftLine (hS : IsStripSide a U Φ ψ δ q κ)
    {k x : ↥(bandDomain (h ∘ a) c' d')} {p : Path (hp.push k) (hp.push x)}
    (hK : hp.IsEdgeJoin k x (Path.Homotopic.Quotient.mk p)) :
    ∃ (f : C(I, ℝ)) (hf : ∀ s, ((-1 : ℝ), f s) ∈ bandDomain (h ∘ a) c' d')
      (P : Path (hp.push k) (hp.push x)),
      coverMap (ψ (-1, f 0)) = coverMap (ψ k) ∧ coverMap (ψ (-1, f 1)) = coverMap (ψ x) ∧
      p.Homotopic P ∧ ∀ s, P s = hp.push ⟨_, hf s⟩ := by
  obtain ⟨z', Y, he, hz, hY, hp'⟩ := hK
  obtain ⟨r, hr⟩ : ∃ r, ∀ v : ℝ,
      coverMap (ψ (-1, v + r)) = coverMap (ψ ((x : ℝ × ℝ).1, v)) := by
    rcases (abs_eq zero_le_one).1 hz with h1 | h1
    · exact ⟨δ, fun v => by rw [h1, hS.seam, coverMap_shift]⟩
    · exact ⟨0, fun v => by rw [h1, add_zero]⟩
  have hcv : ∀ s, coverMap (ψ (-1, ((Y s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ).2 + r)) =
      coverMap (ψ (Y s : ℝ × ℝ)) := fun s => by
    rw [hr, ← hY s]
  let f : C(I, ℝ) := ⟨fun s => ((Y s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ).2 + r,
    (continuous_subtype_val.comp Y.continuous).snd.add continuous_const⟩
  refine ⟨f, fun s => mem_bandDomain_of_coverMap_eq hS (Y s).2 (by norm_num) (hcv s),
    (Y.map hp.push.continuous).cast (hp.push_congr he) rfl, ?_, ?_,
    Path.Homotopic.Quotient.exact hp', fun s => ?_⟩
  · refine (hcv 0).trans ?_
    simpa using he.symm
  · refine (hcv 1).trans ?_
    simp
  · exact hp.push_congr (hcv s).symm

/-- **Two joins from one corner to copies of one point are the same.** -/
theorem IsEdgeJoin.homotopic_of_coverMap_eq [T2Space M] (B : IsBandMap γ α a)
    (hS : IsStripSide a U Φ ψ δ q κ) (hfin : (range γ ∩ h ⁻¹' {T}).Finite)
    {k x y : ↥(bandDomain (h ∘ a) c' d')} {p : Path (hp.push k) (hp.push x)}
    {p' : Path (hp.push k) (hp.push y)} (hK : hp.IsEdgeJoin k x (Path.Homotopic.Quotient.mk p))
    (hK' : hp.IsEdgeJoin k y (Path.Homotopic.Quotient.mk p'))
    (he : coverMap (ψ x) = coverMap (ψ y)) : p.Homotopic (p'.cast rfl (hp.push_congr he)) := by
  obtain ⟨f, hf, P, hf0, hf1, hP, hPf⟩ := hK.exists_leftLine hS
  obtain ⟨g, hg, P', hg0, hg1, hP', hPg⟩ := hK'.exists_leftLine hS
  obtain ⟨m, hm⟩ := hS.injective _ _ (hf0.trans hg0.symm)
  obtain ⟨j, hj⟩ := hS.injective _ _ (hf1.trans (he.trans hg1.symm))
  set g' : I → ℝ := fun s => g s - m
  have hgc : ∀ s, coverMap (ψ (-1, g' s)) = coverMap (ψ (-1, g s)) := fun s => by
    have h1 := hS.coverMap_add_int (-1, g' s) m
    simp only [Prod.mk_add_mk, add_zero, g', sub_add_cancel] at h1
    exact h1.symm
  have hgm : ∀ s, ((-1 : ℝ), g' s) ∈ bandDomain (h ∘ a) c' d' := fun s =>
    mem_bandDomain_of_coverMap_eq hS (hg s) (by norm_num) (hgc s)
  set J := range f ∪ range g'
  have hg'c : Continuous g' := g.continuous.sub continuous_const
  have hJ : IsPreconnected J :=
    (isPreconnected_range f.continuous).union (f 0) (mem_range_self 0)
      ⟨0, by simp only [g']; linarith⟩ (isPreconnected_range hg'c)
  have hdom : ∀ v ∈ J, ((-1 : ℝ), v) ∈ bandDomain (h ∘ a) c' d' := by
    rintro v (⟨s, rfl⟩ | ⟨s, rfl⟩)
    exacts [hf s, hgm s]
  have hfoot : ∀ v ∈ J, ∀ w ∈ J,
      levelProj h Θ T (a (-1, v)) = levelProj h Θ T (a (-1, w)) := by
    set S := (fun v => levelProj h Θ T (a (-1, v))) '' J
    have hsub : S ⊆ range γ ∩ h ⁻¹' {T} := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨(hp.flow.levelProj_mem_range_iff hp.level ?_).2 (edge_mem_range B (by norm_num)),
        hp.height_foot ⟨_, hdom v hv⟩⟩
      rw [← hp.lift _ (hdom v hv).1]
      simpa [pushPoint, shrinkCover_zero] using hp.height _ (hdom v hv) 0 η.2.1
    have hSS : S.Subsingleton := by
      by_contra hne
      exact (hJ.image _ (((hp.flow.continuous_levelProj hp.continuous).comp
        (B.smooth.continuous.comp (by fun_prop : Continuous fun v : ℝ => ((-1 : ℝ), v)))
        ).continuousOn)).infinite_of_nontrivial (not_subsingleton_iff.1 hne) (hfin.subset hsub)
    exact fun v hv w hw => hSS (mem_image_of_mem _ hv) (mem_image_of_mem _ hw)
  -- the ends agree, as the pass is shorter than a period
  have hg'1 : g' 1 = f 1 := by
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i : ℤ, g' 1 = f 1 + i := ⟨j - m, by simp only [g']; push_cast; linarith⟩
    have hi0 : i ≠ 0 := fun h0 => hne (by simp [hi, h0])
    have hi1 : (1 : ℝ) ≤ |(i : ℝ)| := by exact_mod_cast Int.one_le_abs hi0
    set θ₀ := min (f 1) (g' 1)
    have hlong : θ₀ + 1 ≤ max (f 1) (g' 1) := by
      have h1 := max_sub_min_eq_abs (f 1) (g' 1)
      rw [show g' 1 - f 1 = (i : ℝ) by linarith] at h1
      linarith
    have hsub : Icc θ₀ (θ₀ + 1) ⊆ J := (Icc_subset_Icc le_rfl hlong).trans
      (hJ.ordConnected.uIcc_subset (Or.inl (mem_range_self 1)) (Or.inr (mem_range_self 1)))
    have hα : (2 : ℝ) ≤ α := by exact_mod_cast B.two_le
    set k₀ : ℝ → ℝ := fun u => h (γ (u + 1 / 2)) - h (γ u)
    have hk : Continuous k₀ :=
      ((hp.continuous.comp B.knot_smooth.continuous).comp (continuous_add_const _)).sub
        (hp.continuous.comp B.knot_smooth.continuous)
    have hanti : k₀ (α * θ₀ + 1 / 2) = -k₀ (α * θ₀) := by
      simp only [k₀]
      rw [add_assoc, add_halves, B.knot_period]
      ring
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ Icc (α * θ₀) (α * θ₀ + 1 / 2), k₀ u = 0 := by
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (a := (α : ℝ) * θ₀) (b := α * θ₀ + 1 / 2)
        hk.continuousOn (show (0 : ℝ) ∈ uIcc _ _ by
          rw [hanti, mem_uIcc]
          rcases le_total 0 (k₀ (α * θ₀)) with h1 | h1
          · exact Or.inr ⟨neg_nonpos.2 h1, h1⟩
          · exact Or.inl ⟨h1, neg_nonneg.2 h1⟩)
      exact ⟨u, by rwa [uIcc_of_le (by linarith)] at hu, hu0⟩
    have hmem : ∀ v ∈ Icc (α * θ₀) (α * θ₀ + 1), v / α ∈ J := fun v hv => hsub
      ⟨by rw [le_div_iff₀ (by linarith)]; linarith [hv.1],
        by rw [div_le_iff₀ (by linarith)]; linarith [hv.2]⟩
    have hγ : ∀ v, a (-1, v / α) = γ v := fun v => by
      rw [B.left_edge, mul_div_cancel₀ _ (by linarith : (α : ℝ) ≠ 0)]
    have he' := hfoot _ (hmem u ⟨hu.1, by linarith [hu.2]⟩) _
      (hmem (u + 1 / 2) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [hγ, hγ] at he'
    obtain ⟨l, hl⟩ := B.knot_injective _ _
      (hp.flow.eq_of_levelProj_eq (by simp only [k₀] at hu0; linarith) he')
    have : (2 * l : ℤ) = 1 := by
      exact_mod_cast (show (2 * l : ℝ) = 1 by linarith)
    omega
  let w : I × I → ℝ := fun s => (1 - (s.1 : ℝ)) * f s.2 + s.1 * g' s.2
  have hwJ : ∀ s, w s ∈ J := fun s => hJ.ordConnected.convex (Or.inl (mem_range_self s.2))
    (Or.inr (mem_range_self s.2)) (by linarith [s.1.2.2]) s.1.2.1 (by ring)
  have hH : P.Homotopic (P'.cast rfl (hp.push_congr he)) := by
    refine ⟨{ toFun := fun s => hp.push ⟨(-1, w s), hdom _ (hwJ s)⟩
              continuous_toFun := hp.push.continuous.comp
                ((continuous_const.prodMk (by fun_prop)).subtype_mk _)
              map_zero_left := fun u => ?_
              map_one_left := fun u => ?_
              prop' := fun r u hu => ?_ }⟩
    · have hw0 : w (0, u) = f u := by simp [w]
      exact Eq.trans (congrArg hp.push (Subtype.ext (by simp [hw0]))) (hPf u).symm
    · have hw1 : w (1, u) = g' u := by simp [w]
      have hc : coverMap (ψ ((⟨(-1, g' u), hgm u⟩ : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ)) =
          coverMap (ψ ((⟨(-1, g u), hg u⟩ : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ)) := hgc u
      exact Eq.trans (congrArg hp.push (Subtype.ext (by simp [hw1])))
        ((hp.push_congr hc).trans (hPg u).symm)
    · rcases hu with rfl | rfl
      · have hw0 : w (r, 0) = f 0 := by simp only [w, g']; rw [hm]; ring
        exact Eq.trans (congrArg hp.push (Subtype.ext (by simp [hw0]))) (hPf 0).symm
      · have hw1 : w (r, 1) = f 1 := by simp only [w]; rw [hg'1]; ring
        exact Eq.trans (congrArg hp.push (Subtype.ext (by simp [hw1]))) (hPf 1).symm
  exact hP.trans (hH.trans hP'.symm)

end IsBandPushed

namespace Thin

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A chart stays in the strip. -/
private theorem IsArcChart.mem_strip {g : ℝ × ℝ → ℝ} {t ε : ℝ} {C : ℝ × ℝ → ℝ × ℝ}
    (hC : IsArcChart g t C ε) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (τ : ℝ) : C (y, τ) ∈ strip := by
  show |(C (y, τ)).1| ≤ 1
  rcases hy.1.eq_or_lt with h1 | h1
  · rw [← h1, hC.fst_end _ _ (Or.inl rfl), hC.start]
  rcases hy.2.eq_or_lt with h2 | h2
  · rw [h2, hC.fst_end _ _ (Or.inr rfl), hC.finish]
  · exact (hC.inside y ⟨h1, h2⟩ τ).le

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A point of a layer of the chain is that of one of the charts, whatever they are carried by. -/
private theorem IsSlideCharts.exists_point {t₀ ε : ℝ} {wA wl wB : ℝ → ℝ × ℝ}
    {CA CL CB : ℝ × ℝ → ℝ × ℝ} (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε) {z τ : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) (hτ : |τ| ≤ ε) :
    ∃ v ∈ strip, h (a v) = t₀ + τ ∧
      ∀ {N : Type} (f : ℝ × ℝ → N), slideChain f CA CL CB (z, τ) = f v := by
  by_cases h1 : z < -1 / 3
  · exact ⟨_, Cs.first.mem_strip (chainStep_mem hz.1) τ,
      Cs.first.height _ (chainStep_mem hz.1) τ hτ, fun f => by simp [slideChain, h1]⟩
  by_cases h2 : z < 1 / 3
  · exact ⟨_, Cs.cap.mem_strip (edgeStep_mem _ _ _) τ,
      Cs.cap.height _ (edgeStep_mem _ _ _) τ hτ, fun f => (if_neg h1).trans (if_pos h2)⟩
  · have h3 : -1 ≤ -z := by linarith [hz.2]
    exact ⟨_, Cs.second.mem_strip (chainStep_mem h3) τ,
      Cs.second.height _ (chainStep_mem h3) τ hτ, fun f => (if_neg h1).trans (if_neg h2)⟩

end Thin

/-- Across the seam the ends of two charts at a corner are one point of the solid torus. -/
private theorem coverMap_corner_eq {g : ℝ × ℝ → ℝ} {t ε : ℝ} {C C' : ℝ × ℝ → ℝ × ℝ}
    (B : IsBandMap γ α a) (hS : IsStripSide a U Φ ψ δ q κ)
    (hseam : ∀ θ : ℝ, a (1, θ) = a (-1, θ + δ)) (hC : IsArcChart g t C ε)
    (hC' : IsArcChart g t C' ε) {y y' p : ℝ} (hy : y = -1 ∨ y = 1) (hy' : y' = -1 ∨ y' = 1)
    (h0 : C (y, 0) = (1, p - δ)) (h0' : C' (y', 0) = (-1, p))
    (he : ∀ τ, |τ| ≤ ε → a (C (y, τ)) = a (C' (y', τ))) {τ : ℝ} (hτ : |τ| ≤ ε) :
    coverMap (ψ (C (y, τ))) = coverMap (ψ (C' (y', τ))) := by
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have e1 : ∀ r, C (y, r) = (1, (C (y, r)).2) := fun r =>
    Prod.ext (by rw [hC.fst_end y r hy, h0]) rfl
  have e2 : ∀ r, C' (y', r) = (-1, (C' (y', r)).2) := fun r =>
    Prod.ext (by rw [hC'.fst_end y' r hy', h0']) rfl
  have hc := hC.smooth.continuous
  have hc' := hC'.smooth.continuous
  have h2 : (C (y, τ)).2 + δ = (C' (y', τ)).2 := by
    refine eq_seam_of_corner (lam := (α : ℝ)⁻¹) (f := fun r => (C (y, r)).2)
      (f' := fun r => (C' (y', r)).2) (inv_ne_zero hα) (by fun_prop) (by fun_prop)
      (by simp [h0, h0']) (fun r hr => ?_) (abs_le.1 hτ)
    have h3 := he r (abs_le.2 hr)
    rw [e1, e2, hseam, B.left_edge, B.left_edge] at h3
    obtain ⟨k, hk⟩ := B.knot_injective _ _ h3
    refine ⟨-k, ?_⟩
    push_cast
    field_simp
    linarith
  rw [e1, hS.seam, coverMap_shift, h2, ← e2]

namespace IsBandPushed

variable {t₀ ε pA pB p₀ q₀ : ℝ} {wA wl wB : ℝ → ℝ × ℝ} {CA CL CB : ℝ × ℝ → ℝ × ℝ}

/-- The pushed chain is continuous in the push, the position and the height. -/
private theorem continuous_pushChain (B : IsBandMap γ α a) (hS : IsStripSide a U Φ ψ δ q κ)
    (S : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB)
    (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε) {τ' : ℝ} (hτ'0 : 0 ≤ τ') (hτ'ε : τ' ≤ ε) :
    Continuous fun p : I × ℝ × ℝ =>
      slideChain (fun v => pushPoint Φ p.1 (ψ v)) CA CL CB (p.2.1, max 0 (min p.2.2 τ')) := by
  have hcl : ∀ r, |max 0 (min r τ')| ≤ ε := fun r =>
    abs_le.2 ⟨by linarith [le_max_left 0 (min r τ'), Cs.first.pos],
      (max_le hτ'0 (min_le_right _ _)).trans hτ'ε⟩
  have hsh : Continuous fun x : I × Cover => shrinkCover x.1 x.2 := by
    show Continuous fun x : I × Cover => ((x.2.1, _) : Cover)
    refine continuous_snd.fst.prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  have hpush : ∀ {C : ℝ × ℝ → ℝ × ℝ} {k : ℝ → ℝ}, Continuous C → Continuous k →
      Continuous fun p : I × ℝ × ℝ => pushPoint Φ p.1 (ψ (C (k p.2.1, max 0 (min p.2.2 τ')))) :=
    fun {C k} hC hk => Φ.continuous.comp (coverMap.continuous.comp
      (hsh.comp (f := fun p : I × ℝ × ℝ => (p.1, ψ (C (k p.2.1, max 0 (min p.2.2 τ')))))
        (continuous_fst.prodMk (ψ.continuous.comp (hC.comp
          ((hk.comp continuous_snd.fst).prodMk (by fun_prop)))))))
  have hpe : ∀ (s : I) {x y : ℝ × ℝ}, coverMap (ψ x) = coverMap (ψ y) →
      pushPoint Φ s (ψ x) = pushPoint Φ s (ψ y) := fun s x y he => by
    obtain ⟨k, hk⟩ := coverMap_eq_iff.1 he
    rw [hk, pushPoint_shift]
  have hA := hpush Cs.first.smooth.continuous contDiff_chainStep.continuous
  have hL := hpush Cs.cap.smooth.continuous (contDiff_edgeStep (-1 / 4) (1 / 4)).continuous
  have hB : Continuous fun p : I × ℝ × ℝ =>
      pushPoint Φ p.1 (ψ (CB (chainStep (-p.2.1), max 0 (min p.2.2 τ')))) :=
    hpush Cs.second.smooth.continuous (contDiff_chainStep.continuous.comp continuous_neg)
  have hLB := Continuous.if_le hB hL (continuous_const (y := (1 / 3 : ℝ)))
    continuous_snd.fst fun p hp' => by
    rw [← hp', edgeStep_of_ge (by norm_num) (by norm_num), chainStep_of_ge (by norm_num)]
    refine hpe _ (coverMap_corner_eq B hS S.seam Cs.second Cs.cap (Or.inr rfl) (Or.inr rfl)
      (by rw [Cs.second_arc, S.second_right]) (by rw [Cs.cap_arc, S.cap.right])
      Cs.second_corner (hcl _))
  have := Continuous.if_le hLB hA (continuous_const (y := (-1 / 3 : ℝ))) continuous_snd.fst
    fun p hp' => by
    rw [← hp', if_neg (by norm_num), edgeStep_of_le (by norm_num) (by norm_num),
      chainStep_of_ge (by norm_num)]
    exact (hpe _ (coverMap_corner_eq B hS S.seam Cs.first Cs.cap (Or.inr rfl) (Or.inl rfl)
      (by rw [Cs.first_arc, S.first_right]) (by rw [Cs.cap_arc, S.cap.left])
      Cs.first_corner (hcl _))).symm
  refine this.congr fun p => ?_
  simp only [slideChain]
  split_ifs <;> first | rfl | linarith

/-- At an end of the chain the feet for both knots stay at one crossing. -/
private theorem levelProj_chain_end [T2Space M] (B : IsBandMap γ α a)
    (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η) (hS : IsStripSide a U Φ ψ δ q κ)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite)
    (S : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB)
    (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε) (hct : c ≤ t₀) (hd : t₀ + ε ≤ d)
    {τ' t₆ : ℝ} (hτ'0 : 0 < τ') (hτ'ε : τ' ≤ ε) (hτ'6 : t₆ < t₀ + τ') (h6T : t₆ ≤ T)
    (hΘ₁ : IsKnotFlow h γ₁ Θ₁ c d) (hfin₁ : (range γ₁ ∩ h ⁻¹' {T}).Finite)
    (hagree : ∀ s x, h x ∈ Icc c d → h x + s ∈ Icc c d → t₆ ≤ h x → t₆ ≤ h x + s →
      Θ₁ s x = Θ s x)
    (hjoin : ∀ x ∈ range γ, h x ∈ Icc c d →
      (levelProj h Θ T x = levelProj h Θ T (a (-1, pA)) ∨
        levelProj h Θ T x = levelProj h Θ T (a (-1, pB))) → x ∈ range γ₁)
    {e p : ℝ} (hep : (e = -1 ∧ p = pA) ∨ (e = 1 ∧ p = pB)) :
    ∀ τ ∈ Icc 0 τ',
      levelProj h Θ T (slideChain a CA CL CB (e, τ)) = levelProj h Θ T (a (-1, p)) ∧
      levelProj h Θ₁ T (slideChain a CA CL CB (e, τ)) = levelProj h Θ T (a (-1, p)) := by
  have hdI : T ∈ Icc c d := hp.level
  have hτI : ∀ {τ}, τ ∈ Icc 0 τ' → |τ| ≤ ε := fun hτ =>
    abs_le.2 ⟨by linarith [hτ.1, Cs.first.pos], hτ.2.trans hτ'ε⟩
  have h00 : |(0 : ℝ)| ≤ ε := by simpa using Cs.first.pos.le
  have h0 : slideChain a CA CL CB (e, 0) = a (-1, p) := by
    rcases hep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Cs.slideChain_neg_one h00, Cs.first_arc, S.first_left]
    · rw [Cs.slideChain_one h00, Cs.second_arc, S.second_left]
  have heI : e ∈ Icc (-1 : ℝ) 1 := by rcases hep with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hmem : ∀ τ ∈ Icc 0 τ', slideChain a CA CL CB (e, τ) ∈ range γ ∧
      h (slideChain a CA CL CB (e, τ)) ∈ Icc c d := fun τ hτ => by
    refine ⟨Cs.slideChain_mem_range B (hτI hτ) ?_, ?_⟩
    · rcases hep with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · rw [Cs.height_slideChain (hτI hτ) heI]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2, hτ'ε]⟩
  have hcont : ContinuousOn (fun τ => slideChain a CA CL CB (e, τ)) (Icc 0 τ') := by
    have hh := (continuous_pushChain B hS S Cs hτ'0.le hτ'ε).comp
      (by fun_prop : Continuous fun τ : ℝ => ((0 : I), e, τ))
    refine hh.continuousOn.congr fun τ hτ => ?_
    obtain ⟨v, hv, -, hfv⟩ := Cs.exists_point heI (hτI hτ)
    rw [hfv a, ← hp.lift v hv]
    simp only [comp_apply, max_eq_right hτ.1, min_eq_left hτ.2, hfv, pushPoint, shrinkCover_zero,
      ContinuousMap.comp_apply]
  have hconst : ∀ {K : ℝ → M} {Θ' : ℝ → M → M}, IsKnotFlow h K Θ' c d →
      (range K ∩ h ⁻¹' {T}).Finite →
      (∀ τ ∈ Icc 0 τ', slideChain a CA CL CB (e, τ) ∈ range K) →
      ∀ τ ∈ Icc 0 τ', ∀ r ∈ Icc 0 τ',
        levelProj h Θ' T (slideChain a CA CL CB (e, τ)) =
          levelProj h Θ' T (slideChain a CA CL CB (e, r)) := by
    intro K Θ' hΘ' hf hKm τ hτ r hr
    set Z := (fun τ => levelProj h Θ' T (slideChain a CA CL CB (e, τ))) '' Icc 0 τ'
    have hsub : Z ⊆ range K ∩ h ⁻¹' {T} := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨(hΘ'.levelProj_mem_range_iff hdI (hmem r hr).2).2 (hKm r hr),
        hΘ'.height_levelProj hdI (hmem r hr).2⟩
    have hZ : Z.Subsingleton := by
      by_contra hne
      exact (isPreconnected_Icc.image _ ((hΘ'.continuous_levelProj hp.continuous).comp_continuousOn
          hcont)).infinite_of_nontrivial (not_subsingleton_iff.1 hne) (hf.subset hsub)
    exact hZ (mem_image_of_mem _ hτ) (mem_image_of_mem _ hr)
  have hΘc : ∀ τ ∈ Icc 0 τ',
      levelProj h Θ T (slideChain a CA CL CB (e, τ)) = levelProj h Θ T (a (-1, p)) :=
    fun τ hτ => by
      rw [← h0]
      exact hconst hp.flow hfin (fun r hr => (hmem r hr).1) τ hτ 0 (left_mem_Icc.2 hτ'0.le)
  have hm₁ : ∀ τ ∈ Icc 0 τ', slideChain a CA CL CB (e, τ) ∈ range γ₁ := fun τ hτ =>
    hjoin _ (hmem τ hτ).1 (hmem τ hτ).2 (by
      rcases hep with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [Or.inl (hΘc τ hτ), Or.inr (hΘc τ hτ)])
  refine fun τ hτ => ⟨hΘc τ hτ, ?_⟩
  rw [hconst hΘ₁ (hfin₁) hm₁ τ hτ τ' (right_mem_Icc.2 hτ'0.le),
    ← hΘc τ' (right_mem_Icc.2 hτ'0.le)]
  have hh' := Cs.height_slideChain (hτI (right_mem_Icc.2 hτ'0.le)) heI
  exact hagree _ _ (hmem τ' (right_mem_Icc.2 hτ'0.le)).2 (by rw [add_sub_cancel]; exact hdI)
    (by rw [hh']; exact hτ'6.le) (by rw [add_sub_cancel]; exact h6T)

/-- The pushed chain is the pushed arcs run through at another speed. -/
private theorem homotopic_pushedChain (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η)
    (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε)
    {za zb zc zd ze zf : ↥(bandDomain (h ∘ a) c' d')} {WA : Path za zb} {WL : Path zc zd}
    {WB : Path ze zf} (hWA : ∀ s : I, (WA s : ℝ × ℝ) = wA (2 * s - 1))
    (hWL : ∀ s : I, (WL s : ℝ × ℝ) = wl (2 * s - 1))
    (hWB : ∀ s : I, (WB s : ℝ × ℝ) = wB (2 * s - 1)) (eb : hp.push zb = hp.push zc)
    (ee : hp.push zf = hp.push zd) (Qc : Path (hp.push za) (hp.push ze))
    (hQ : ∀ u : I, ((Qc u : {y : M // h y = T}) : M) = levelProj h Θ T
      (slideChain (fun v => pushPoint Φ η (ψ v)) CA CL CB (2 * (u : ℝ) - 1, 0))) :
    Qc.Homotopic (((WA.map hp.push.continuous).trans
      ((WL.map hp.push.continuous).cast eb ee)).trans (WB.map hp.push.continuous).symm) := by
  set qc := ((WA.map hp.push.continuous).trans
    ((WL.map hp.push.continuous).cast eb ee)).trans (WB.map hp.push.continuous).symm
  set zz : I → ℝ := fun u => 2 * (u : ℝ) - 1
  have hzz : ∀ u, zz u ∈ Icc (-1 : ℝ) 1 := fun u =>
    ⟨by simp only [zz]; linarith [u.2.1], by simp only [zz]; linarith [u.2.2]⟩
  let φ : ℝ → ℝ := fun z => if z < -1 / 3 then (chainStep z + 1) / 8
    else if z < 1 / 3 then (edgeStep (-1 / 4) (1 / 4) z + 3) / 8
    else (3 - chainStep (-z)) / 4
  have hφc : Continuous φ := by
    have hc1 := contDiff_chainStep.continuous
    have hc2 := (contDiff_edgeStep (-1 / 4) (1 / 4)).continuous
    have h2 := Continuous.if_le (f' := fun z => (3 - chainStep (-z)) / 4)
      (g' := fun z => (edgeStep (-1 / 4) (1 / 4) z + 3) / 8) (by fun_prop) (by fun_prop)
      (continuous_const (y := (1 / 3 : ℝ))) continuous_id fun z hz => by
      rw [id] at hz
      rw [← hz, edgeStep_of_ge (by norm_num) (by norm_num), chainStep_of_ge (by norm_num)]
      norm_num
    have := Continuous.if_le h2 (g' := fun z => (chainStep z + 1) / 8) (by fun_prop)
      (continuous_const (y := (-1 / 3 : ℝ))) continuous_id fun z hz => by
      rw [id] at hz
      rw [← hz, if_neg (by norm_num), edgeStep_of_le (by norm_num) (by norm_num),
        chainStep_of_ge (by norm_num)]
      norm_num
    refine this.congr fun z => ?_
    simp only [φ, id]
    split_ifs <;> first | rfl | linarith
  let f : I → I := fun u => projIcc 0 1 zero_le_one (φ (zz u))
  have hf : Continuous f := continuous_projIcc.comp (hφc.comp (by fun_prop))
  have hf0 : f 0 = 0 := projIcc_of_le_left zero_le_one (by
    simp [φ, zz, chainStep_neg_one, show (-1 : ℝ) < -1 / 3 by norm_num])
  have hf1 : f 1 = 1 := projIcc_of_right_le zero_le_one (by
    simp only [φ, zz, Icc.coe_one]
    rw [if_neg (by norm_num), if_neg (by norm_num), show -((2 : ℝ) * 1 - 1) = -1 by norm_num,
      chainStep_neg_one]
    norm_num)
  have hre : Qc = qc.reparam f hf hf0 hf1 := by
    refine Path.ext (funext fun u => Subtype.ext (Subtype.ext ?_))
    rw [hQ, Path.coe_reparam, comp_apply]
    show levelProj h Θ T
      (slideChain (fun v => pushPoint Φ η (ψ v)) CA CL CB (zz u, 0)) = _
    simp only [slideChain]
    split_ifs with h1 h2
    · have hy := chainStep_mem (hzz u).1
      have hfu : (f u : ℝ) = (chainStep (zz u) + 1) / 8 := by
        simp only [f, φ, if_pos h1]
        rw [projIcc_of_mem zero_le_one ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      rw [trans_apply_of_le _ _ (by linarith [hy.2]), hfu,
        Path.extend_apply _ ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        trans_apply_of_le _ _ (by dsimp only; linarith [hy.2]),
        Path.extend_apply _ ⟨by dsimp only; linarith [hy.1], by dsimp only; linarith [hy.2]⟩]
      show _ = pushProj h Θ T Φ η (ψ (WA _ : ℝ × ℝ))
      rw [hWA, Cs.first_arc, show 2 * (2 * (2 * ((chainStep (zz u) + 1) / 8))) - 1 =
        chainStep (zz u) by ring]
      rfl
    · have hy := edgeStep_mem (-1 / 4) (1 / 4) (zz u)
      have hfu : (f u : ℝ) = (edgeStep (-1 / 4) (1 / 4) (zz u) + 3) / 8 := by
        simp only [f, φ, if_neg h1, if_pos h2]
        rw [projIcc_of_mem zero_le_one ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      rw [trans_apply_of_le _ _ (by linarith [hy.2]), hfu,
        Path.extend_apply _ ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        trans_apply_of_ge _ _ (by dsimp only; linarith [hy.1]),
        Path.extend_apply _ ⟨by dsimp only; linarith [hy.1], by dsimp only; linarith [hy.2]⟩]
      show _ = pushProj h Θ T Φ η (ψ (WL _ : ℝ × ℝ))
      rw [hWL, Cs.cap_arc,
        show 2 * (2 * (2 * ((edgeStep (-1 / 4) (1 / 4) (zz u) + 3) / 8)) - 1) - 1 =
          edgeStep (-1 / 4) (1 / 4) (zz u) by ring]
      rfl
    · have hy := chainStep_mem (show -1 ≤ -zz u by linarith [(hzz u).2])
      have hfu : (f u : ℝ) = (3 - chainStep (-zz u)) / 4 := by
        simp only [f, φ, if_neg h1, if_neg h2]
        rw [projIcc_of_mem zero_le_one ⟨by linarith [hy.2], by linarith [hy.1]⟩]
      rw [trans_apply_of_ge _ _ (by linarith [hy.2]), hfu,
        Path.extend_apply _ ⟨by linarith [hy.2], by linarith [hy.1]⟩, Path.symm_apply]
      show _ = pushProj h Θ T Φ η (ψ (WB _ : ℝ × ℝ))
      rw [hWB, unitInterval.coe_symm_eq, Cs.second_arc,
        show 2 * (1 - (2 * ((3 - chainStep (-zz u)) / 4) - 1)) - 1 = chainStep (-zz u) by ring]
      rfl
  rw [hre]
  exact ⟨(Path.Homotopy.reparam qc f hf hf0 hf1).symm⟩

/-- The foot of the chain is the pushed chain between the germs at its ends. -/
private theorem exists_slideFoot [T2Space M] (B : IsBandMap γ α a)
    (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η) (hS : IsStripSide a U Φ ψ δ q κ)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite)
    (S : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB)
    (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε) {t₆ : ℝ} (h6 : t₀ < t₆)
    (h6ε : t₆ < t₀ + ε) (h6T : t₆ ≤ T) (h6d : t₆ < d') (hd : t₀ + ε ≤ d)
    (hΘ₁ : IsKnotFlow h γ₁ Θ₁ c d) (hfin₁ : ∀ v ∈ Icc c d, (range γ₁ ∩ h ⁻¹' {v}).Finite)
    (hband : range γ₁ ⊆ a '' strip)
    (hagree : ∀ s x, h x ∈ Icc c d → h x + s ∈ Icc c d → t₆ ≤ h x → t₆ ≤ h x + s →
      Θ₁ s x = Θ s x)
    (hsame : ∀ x, t₆ ≤ h x → h x ≤ d → (x ∈ range γ₁ ↔ x ∈ range γ))
    (hjoin : ∀ x ∈ range γ, h x ∈ Icc c d →
      (levelProj h Θ T x = levelProj h Θ T (a (-1, pA)) ∨
        levelProj h Θ T x = levelProj h Θ T (a (-1, pB))) → x ∈ range γ₁)
    (hoff : ∀ z ∈ Ioo (-1 : ℝ) 1, slideChain a CA CL CB (z, 0) ∉ range γ₁)
    {W : ℝ → ℝ → M} (hW : IsFootFamily h γ₁ T univ (fun r z _ => W r z) 0)
    (hW0 : ∀ z ∈ Icc (-1 : ℝ) 1, W 0 z = levelProj h Θ₁ T (slideChain a CA CL CB (z, 0)))
    (hWend : ∀ r, W r (-1) = W 0 (-1) ∧ W r 1 = W 0 1)
    {za ze : ↥(bandDomain (h ∘ a) c' d')} (hza : (za : ℝ × ℝ) = wA (-1))
    (hze : (ze : ℝ × ℝ) = wB (-1)) :
    ∃ (X : Path (hp.foot za) (hp.foot ze)) (Qc : Path (hp.push za) (hp.push ze)),
      (∀ s : I, (X s : M) = W 1 (2 * s - 1)) ∧
      (∀ u : I, ((Qc u : {y : M // h y = T}) : M) = levelProj h Θ T
        (slideChain (fun v => pushPoint Φ η (ψ v)) CA CL CB (2 * (u : ℝ) - 1, 0))) ∧
      IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X
        (((hp.germ za).trans (Qc.map continuous_subtype_val)).trans (hp.germ ze).symm) := by
  -- heights
  have hη : (0 : ℝ) < η := hp.pos
  have hslab : ∀ {v}, v ∈ bandDomain (h ∘ a) c' d' → h (a v) ∈ Icc c d := fun {v} hv => by
    rw [← hp.lift v hv.1]
    simpa [pushPoint, shrinkCover_zero] using hp.height v hv 0 η.2.1
  have hza0 : h (a za) = t₀ := by rw [hza]; exact S.first.level _ (left_mem_Icc.2 (by norm_num))
  have hct : c ≤ t₀ := hza0 ▸ (hslab za.2).1
  have hct' : c' ≤ t₀ := by simpa [hza0] using za.2.2.1
  set τ' := (t₆ + min (t₀ + ε) d') / 2 - t₀
  have hτ'0 : 0 < τ' := by
    have := lt_min h6ε h6d
    simp only [τ']; linarith
  have hτ'6 : t₆ < t₀ + τ' := by
    have := lt_min h6ε h6d
    simp only [τ']; linarith
  have hτ'ε : τ' ≤ ε := by
    simp only [τ']; linarith [min_le_left (t₀ + ε) d', h6ε]
  have hτ'd : t₀ + τ' ≤ d' := by
    simp only [τ']; linarith [min_le_right (t₀ + ε) d', h6d]
  have hτI : ∀ {τ}, τ ∈ Icc 0 τ' → |τ| ≤ ε := fun hτ =>
    abs_le.2 ⟨by linarith [hτ.1, Cs.first.pos], hτ.2.trans hτ'ε⟩
  have hpoint : ∀ {z τ : ℝ}, z ∈ Icc (-1 : ℝ) 1 → τ ∈ Icc 0 τ' →
      ∃ v : ↥(bandDomain (h ∘ a) c' d'), h (a v) = t₀ + τ ∧
        ∀ {N : Type} (f : ℝ × ℝ → N), slideChain f CA CL CB (z, τ) = f v := fun {z τ} hz hτ => by
    obtain ⟨v, hv, hv', hfv⟩ := Cs.exists_point hz (hτI hτ)
    exact ⟨⟨v, hv, show h (a v) ∈ Icc c' d' by
      rw [hv']; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩, hv', hfv⟩
  -- the pushed chain
  let cl : ℝ → ℝ := fun r => max 0 (min r τ')
  have hcl : ∀ {r}, r ∈ Icc 0 τ' → cl r = r := fun {r} hr => by
    simp [cl, hr.1, hr.2]
  let P : I × ℝ × ℝ → M := fun p =>
    slideChain (fun v => pushPoint Φ p.1 (ψ v)) CA CL CB (p.2.1, cl p.2.2)
  have hPc : Continuous P := continuous_pushChain B hS S Cs hτ'0.le hτ'ε
  have hPv : ∀ (s : I) {z τ : ℝ}, z ∈ Icc (-1 : ℝ) 1 → τ ∈ Icc 0 τ' →
      ∃ v : ↥(bandDomain (h ∘ a) c' d'), h (a v) = t₀ + τ ∧
        slideChain a CA CL CB (z, τ) = a v ∧ P (s, z, τ) = pushPoint Φ s (ψ v) :=
    fun s z τ hz hτ => by
      obtain ⟨v, hv, hfv⟩ := hpoint hz hτ
      exact ⟨v, hv, hfv a, by simp only [P, hcl hτ]; exact hfv _⟩
  have hP0 : ∀ {z τ : ℝ}, z ∈ Icc (-1 : ℝ) 1 → τ ∈ Icc 0 τ' →
      P (0, z, τ) = slideChain a CA CL CB (z, τ) := fun {z τ} hz hτ => by
    obtain ⟨v, -, hv, hPv⟩ := hPv 0 hz hτ
    rw [hPv, hv, ← hp.lift v v.2.1]
    simp [pushPoint, shrinkCover_zero]
  have hPI : ∀ (s : I) {z τ : ℝ}, z ∈ Icc (-1 : ℝ) 1 → τ ∈ Icc 0 τ' →
      h (P (s * η, z, τ)) ∈ Icc c d := fun s z τ hz hτ => by
    obtain ⟨v, -, -, hPv⟩ := hPv (s * η) hz hτ
    rw [hPv]
    exact hp.height v v.2 _ (mul_le_of_le_one_left η.2.1 s.2.2)
  have hoff₁ : ∀ x ∈ openSolidTorus, Φ x ∉ range γ₁ := fun x hx hm => by
    obtain ⟨v, hv, he⟩ := hband hm
    refine hS.boundary_notMem _ (hS.boundary v hv) ?_
    rw [hS.lift v hv, he, ← hS.image_eq]
    exact mem_image_of_mem _ hx
  have hPoff : ∀ {K : ℝ → M}, (∀ x ∈ openSolidTorus, Φ x ∉ range K) → ∀ {s : I} {z τ : ℝ},
      0 < s → z ∈ Icc (-1 : ℝ) 1 → τ ∈ Icc 0 τ' → P (s * η, z, τ) ∉ range K :=
    fun {K} hK {s z τ} hs hz hτ => by
      obtain ⟨v, -, -, hPv⟩ := hPv (s * η) hz hτ
      rw [hPv]
      exact pushPoint_notMem hK (mul_pos (show (0 : ℝ) < s from hs) hη) _
  obtain ⟨s₁, hs₁, hhigh⟩ : ∃ s₁ : I, 0 < s₁ ∧ ∀ {s : I} {z : ℝ}, z ∈ Icc (-1 : ℝ) 1 →
      s ≤ s₁ → t₆ ≤ h (P (s * η, z, τ')) := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_height_pushPoint hp.continuous Φ (sub_pos.2 hτ'6))
    refine ⟨projIcc 0 1 zero_le_one (ρ / 2), lt_max_of_lt_right (lt_min one_pos (half_pos hρ)),
      fun {s z} hz hs => ?_⟩
    obtain ⟨v, hv, -, hPv⟩ := hPv (s * η) hz (right_mem_Icc.2 hτ'0.le)
    rw [hPv]
    have h1 := abs_lt.1 (hball (s * η) (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
        abs_of_nonneg (s * η).2.1]
      have h2 : (s : ℝ) ≤ max 0 (min 1 (ρ / 2)) := hs
      show (s : ℝ) * η < ρ
      nlinarith [η.2.2, s.2.1, h2.trans (max_le (half_pos hρ).le (min_le_right _ _))]) (ψ v))
    rw [hp.lift v v.2.1, hv] at h1
    linarith [h1.1]
  -- the two ends
  have hdI : T ∈ Icc c d := hp.level
  have hK : ∀ y, h y = T → (y ∈ range γ₁ ↔ y ∈ range γ) := fun y hy =>
    hsame y (hy ▸ h6T) (hy ▸ hdI.2)
  have hAend := hp.levelProj_chain_end B hS hfin S Cs hct hd hτ'0 hτ'ε hτ'6 h6T hΘ₁
    (hfin₁ T hdI) hagree hjoin (e := -1) (p := pA) (Or.inl ⟨rfl, rfl⟩)
  have hBend := hp.levelProj_chain_end B hS hfin S Cs hct hd hτ'0 hτ'ε hτ'6 h6T hΘ₁
    (hfin₁ T hdI) hagree hjoin (e := 1) (p := pB) (Or.inr ⟨rfl, rfl⟩)
  have hτ0 : (0 : ℝ) ∈ Icc 0 τ' := left_mem_Icc.2 hτ'0.le
  have hfa : ((hp.foot za : {y : M // h y = T}) : M) = levelProj h Θ T (a (-1, pA)) :=
    congrArg (fun v => levelProj h Θ T (a v)) (hza.trans S.first_left)
  have hfe : ((hp.foot ze : {y : M // h y = T}) : M) = levelProj h Θ T (a (-1, pB)) :=
    congrArg (fun v => levelProj h Θ T (a v)) (hze.trans S.second_left)
  -- paths and squares
  let zz : I → ℝ := fun u => 2 * (u : ℝ) - 1
  have hzz : ∀ u, zz u ∈ Icc (-1 : ℝ) 1 := fun u =>
    ⟨by simp only [zz]; linarith [u.2.1], by simp only [zz]; linarith [u.2.2]⟩
  have hzin : ∀ u : I, 0 < u → u < 1 → zz u ∈ Ioo (-1 : ℝ) 1 := fun u h0 h1 =>
    ⟨by simp only [zz]; linarith [show (0 : ℝ) < u from h0],
      by simp only [zz]; linarith [show (u : ℝ) < 1 from h1]⟩
  let b : I → I := fun u => projIcc 0 1 zero_le_one (min (4 * (u : ℝ)) (2 * (1 - u)))
  have hbc : Continuous b := continuous_projIcc.comp (by fun_prop)
  have hb0 : b 0 = 0 := projIcc_of_le_left zero_le_one (by simp)
  have hb1 : b 1 = 0 := projIcc_of_le_left zero_le_one (by simp)
  have hbpos : ∀ u : I, 0 < u → u < 1 → 0 < b u := fun u h0 h1 =>
    show (0 : ℝ) < max 0 (min 1 _) from lt_max_of_lt_right (lt_min one_pos (lt_min
      (by linarith [show (0 : ℝ) < u from h0]) (by linarith [show (u : ℝ) < 1 from h1])))
  let F : (ℝ → M → M) → I → ℝ → ℝ → M := fun Θ' s z τ => levelProj h Θ' T (P (s * η, z, τ))
  have hFT : ∀ {K : ℝ → M} {Θ' : ℝ → M → M}, IsKnotFlow h K Θ' c d → ∀ {s : I} {z τ : ℝ},
      z ∈ Icc (-1 : ℝ) 1 → τ ∈ Icc 0 τ' → h (F Θ' s z τ) = T :=
    fun {K Θ'} hΘ' {s z τ} hz hτ => hΘ'.height_levelProj hdI (hPI s hz hτ)
  have hFoff : ∀ {K : ℝ → M} {Θ' : ℝ → M → M}, IsKnotFlow h K Θ' c d →
      (∀ x ∈ openSolidTorus, Φ x ∉ range K) → ∀ {s : I} {z τ : ℝ}, 0 < s →
      z ∈ Icc (-1 : ℝ) 1 → τ ∈ Icc 0 τ' → F Θ' s z τ ∉ range K :=
    fun {K Θ'} hΘ' hK' {s z τ} hs hz hτ hm =>
      hPoff hK' hs hz hτ ((hΘ'.levelProj_mem_range_iff hdI (hPI s hz hτ)).1 hm)
  have hF0 : ∀ (Θ' : ℝ → M → M) {z τ : ℝ}, z ∈ Icc (-1 : ℝ) 1 → τ ∈ Icc 0 τ' →
      F Θ' 0 z τ = levelProj h Θ' T (slideChain a CA CL CB (z, τ)) := fun Θ' z τ hz hτ => by
    simp only [F, zero_mul, hP0 hz hτ]
  have hFA : ∀ τ ∈ Icc 0 τ', F Θ 0 (-1) τ = hp.foot za ∧ F Θ₁ 0 (-1) τ = hp.foot za :=
    fun τ hτ => by
      rw [hF0 _ (by norm_num) hτ, hF0 _ (by norm_num) hτ, hfa]
      exact hAend τ hτ
  have hFB : ∀ τ ∈ Icc 0 τ', F Θ 0 1 τ = hp.foot ze ∧ F Θ₁ 0 1 τ = hp.foot ze :=
    fun τ hτ => by
      rw [hF0 _ (by norm_num) hτ, hF0 _ (by norm_num) hτ, hfe]
      exact hBend τ hτ
  have hFc : ∀ {K : ℝ → M} {Θ' : ℝ → M → M}, IsKnotFlow h K Θ' c d →
      ∀ {N : Type} [TopologicalSpace N] {s : N → I} {z τ : N → ℝ}, Continuous s → Continuous z →
      Continuous τ → Continuous fun n => F Θ' (s n) (z n) (τ n) :=
    fun {K Θ'} hΘ' {N} _ {s z τ} hs hz hτ => (hΘ'.continuous_levelProj hp.continuous).comp
      (hPc.comp (f := fun n => (s n * η, z n, τ n))
        ((hs.mul continuous_const).prodMk (hz.prodMk hτ)))
  -- the given foot and its first stage
  have hlev : ∀ (r u : I), h (W r (zz u)) = T := fun r u =>
    hW.level r r.2 _ (hzz u) 0 (mem_univ _)
  have hWc : Continuous fun x : I × I => W x.1 (zz x.2) :=
    hW.smooth.continuousOn.comp_continuous
      (f := fun x : I × I => ((x.1 : ℝ), zz x.2, (0 : ℝ))) (by fun_prop)
      fun x => ⟨mem_univ _, mem_univ _, mem_univ _⟩
  have hW0A : W 0 (-1) = hp.foot za := by
    rw [hW0 _ (by norm_num), ← hF0 _ (by norm_num) hτ0]
    exact (hFA 0 hτ0).2
  have hW0B : W 0 1 = hp.foot ze := by
    rw [hW0 _ (by norm_num), ← hF0 _ (by norm_num) hτ0]
    exact (hFB 0 hτ0).2
  have hWA' : ∀ r : ℝ, W r (2 * ((0 : I) : ℝ) - 1) = hp.foot za := fun r => by
    simpa [(hWend r).1] using hW0A
  have hWB' : ∀ r : ℝ, W r (2 * ((1 : I) : ℝ) - 1) = hp.foot ze := fun r => by
    rw [Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, (hWend r).2, hW0B]
  let Xr : I → Path (hp.foot za) (hp.foot ze) := fun r =>
    ⟨⟨fun u => ⟨W r (zz u), hlev r u⟩, (hWc.comp (by fun_prop :
      Continuous fun u : I => (r, u))).subtype_mk _⟩,
      Subtype.ext (hWA' r), Subtype.ext (hWB' r)⟩
  set S' := {y : {y : M // h y = T} | (y : M) ∈ range γ}
  have st1 : IsHomotopicOff S' (Xr 1) (Xr 0) := by
    refine (isHomotopicOff_level hWc (fun x => hlev x.1 x.2) (Xr 0) (Xr 1) (fun u => rfl)
      (fun u => rfl) (fun r => ⟨hWA' r, hWB' r⟩) fun r u h0 h1 hm => ?_).symm
    exact hW.off r r.2 _ (hzin u h0 h1) 0 (mem_univ _) ((hK _ (hlev r u)).2 hm)
  -- up along the knot of the stretch
  let τr : I → ℝ := fun r => r * τ'
  have hτr : ∀ r : I, τr r ∈ Icc 0 τ' := fun r =>
    ⟨mul_nonneg r.2.1 hτ'0.le, mul_le_of_le_one_left hτ'0.le r.2.2⟩
  have hτr' : ∀ r : I, (1 - (r : ℝ)) * τ' ∈ Icc 0 τ' := fun r =>
    ⟨mul_nonneg (by linarith [r.2.2]) hτ'0.le,
      mul_le_of_le_one_left hτ'0.le (by linarith [r.2.1])⟩
  let up : I × I → M := fun x => F Θ₁ (x.1 * s₁ * b x.2) (zz x.2) (τr x.1)
  have hupc : Continuous up := hFc hΘ₁
    ((continuous_fst.mul continuous_const).mul (hbc.comp continuous_snd)) (by fun_prop)
    (by fun_prop)
  have hup0 : ∀ r, up (r, 0) = hp.foot za ∧ up (r, 1) = hp.foot ze := fun r => by
    refine ⟨?_, ?_⟩
    · simp only [up, hb0, mul_zero, zz, Icc.coe_zero, zero_sub]
      exact (hFA _ (hτr r)).2
    · simp only [up, hb1, mul_zero, zz, Icc.coe_one, mul_one,
        show (2 : ℝ) - 1 = 1 by norm_num]
      exact (hFB _ (hτr r)).2
  let Q₁ : Path (hp.foot za) (hp.foot ze) :=
    ⟨⟨fun u => ⟨up (1, u), hFT hΘ₁ (hzz u) (hτr 1)⟩,
      (hupc.comp (by fun_prop : Continuous fun u : I => ((1 : I), u))).subtype_mk _⟩,
      Subtype.ext (hup0 1).1, Subtype.ext (hup0 1).2⟩
  have st2 : IsHomotopicOff S' (Xr 0) Q₁ := by
    refine isHomotopicOff_level hupc (fun x => hFT hΘ₁ (hzz x.2) (hτr x.1)) _ _ (fun u => ?_)
      (fun u => rfl) hup0 fun r u h0 h1 hm => ?_
    · show W ((0 : I) : ℝ) (zz u) = up (0, u)
      simp only [up, τr, zero_mul, Icc.coe_zero]
      rw [hW0 _ (hzz u), hF0 _ (hzz u) hτ0]
    · replace hm := (hK _ (hFT hΘ₁ (hzz u) (hτr r))).2 hm
      rcases r.2.1.eq_or_lt with hr | hr
      · obtain rfl : r = 0 := Subtype.ext hr.symm
        simp only [τr, zero_mul, Icc.coe_zero, hF0 _ (hzz u) hτ0] at hm
        exact hoff _ (hzin u h0 h1) ((hΘ₁.levelProj_mem_range_iff hdI (by
          rw [← hP0 (hzz u) hτ0]
          simpa using hPI 0 (hzz u) hτ0)).1 hm)
      · exact hFoff hΘ₁ hoff₁ (mul_pos (mul_pos (show (0 : ℝ) < r from hr)
          (show (0 : ℝ) < s₁ from hs₁)) (show (0 : ℝ) < b u from hbpos u h0 h1)) (hzz u) (hτr r) hm
  -- down along the knot of the band
  let sd : I → I := fun r => projIcc 0 1 zero_le_one ((1 - (r : ℝ)) * s₁ + r)
  have hsdc : Continuous sd := continuous_projIcc.comp (by fun_prop)
  have hsd : ∀ r, 0 < sd r := fun r => show (0 : ℝ) < max 0 (min 1 _) from
    lt_max_of_lt_right (lt_min one_pos (by
      nlinarith [r.2.1, r.2.2, show (0 : ℝ) < s₁ from hs₁,
        mul_nonneg r.2.1 (sub_nonneg.2 s₁.2.2)]))
  have hsd0 : sd 0 = s₁ := Eq.trans (congrArg (projIcc 0 1 zero_le_one) (by simp))
    (projIcc_val zero_le_one s₁)
  have hsd1 : sd 1 = 1 := projIcc_of_right_le zero_le_one (by simp)
  let down : I × I → M := fun x => F Θ (sd x.1 * b x.2) (zz x.2) ((1 - (x.1 : ℝ)) * τ')
  have hdownc : Continuous down := hFc hp.flow
    ((hsdc.comp continuous_fst).mul (hbc.comp continuous_snd)) (by fun_prop) (by fun_prop)
  have hdown0 : ∀ r, down (r, 0) = hp.foot za ∧ down (r, 1) = hp.foot ze := fun r => by
    refine ⟨?_, ?_⟩
    · simp only [down, hb0, mul_zero, zz, Icc.coe_zero, zero_sub]
      exact (hFA _ (hτr' r)).1
    · simp only [down, hb1, mul_zero, zz, Icc.coe_one, mul_one,
        show (2 : ℝ) - 1 = 1 by norm_num]
      exact (hFB _ (hτr' r)).1
  let Q₂ : Path (hp.foot za) (hp.foot ze) :=
    ⟨⟨fun u => ⟨down (1, u), hFT hp.flow (hzz u) (hτr' 1)⟩,
      (hdownc.comp (by fun_prop : Continuous fun u : I => ((1 : I), u))).subtype_mk _⟩,
      Subtype.ext (hdown0 1).1, Subtype.ext (hdown0 1).2⟩
  have st3 : IsHomotopicOff S' Q₁ Q₂ := by
    refine isHomotopicOff_level hdownc (fun x => hFT hp.flow (hzz x.2) (hτr' x.1)) _ _ (fun u => ?_)
      (fun u => rfl) hdown0 fun r u h0 h1 => hFoff hp.flow hp.off
        (mul_pos (show (0 : ℝ) < sd r from hsd r) (show (0 : ℝ) < b u from hbpos u h0 h1))
        (hzz u) (hτr' r)
    show F Θ₁ (1 * s₁ * b u) (zz u) (((1 : I) : ℝ) * τ') =
      F Θ (sd 0 * b u) (zz u) ((1 - ((0 : I) : ℝ)) * τ')
    rw [hsd0, one_mul, Icc.coe_one, Icc.coe_zero, one_mul, sub_zero, one_mul]
    refine hagree _ _ (hPI _ (hzz u) (right_mem_Icc.2 hτ'0.le))
      (by rw [add_sub_cancel]; exact hdI) (hhigh (hzz u) ?_) (by rw [add_sub_cancel]; exact h6T)
    exact mul_le_of_le_one_right s₁.2.1 (b u).2.2
  -- the positions along the chain between germs
  let zR : I → ℝ := fun u => zz (projIcc 0 1 zero_le_one (4 * (u : ℝ) - 1))
  have hzRc : Continuous zR := by
    show Continuous fun u : I => 2 * ((projIcc (0 : ℝ) 1 zero_le_one (4 * (u : ℝ) - 1) : I) : ℝ) - 1
    fun_prop
  let lin : I × I → ℝ := fun x => (1 - (x.1 : ℝ)) * zz x.2 + x.1 * zR x.2
  have hlin : ∀ x, lin x ∈ Icc (-1 : ℝ) 1 := fun x => convex_Icc (-1 : ℝ) 1 (hzz x.2) (hzz _)
    (by linarith [x.1.2.2]) x.1.2.1 (by ring)
  let line : I × I → M := fun x => F Θ (b x.2) (lin x) 0
  have hlinec : Continuous line := hFc hp.flow (hbc.comp continuous_snd)
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (by fun_prop)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hzRc.comp continuous_snd))) (by fun_prop)
  -- the pushed chain
  let Qc : Path (hp.push za) (hp.push ze) :=
    ⟨⟨fun u => ⟨⟨F Θ 1 (zz u) 0, hFT hp.flow (hzz u) hτ0⟩,
        hFoff hp.flow hp.off zero_lt_one (hzz u) hτ0⟩,
      ((hFc hp.flow continuous_const (by fun_prop) continuous_const).subtype_mk _).subtype_mk _⟩,
      Subtype.ext (Subtype.ext (by
        show levelProj h Θ T (P (1 * η, zz 0, 0)) = pushProj h Θ T Φ η (ψ za)
        simp only [one_mul, P, hcl hτ0, zz, Icc.coe_zero, mul_zero, zero_sub, slideChain,
          show (-1 : ℝ) < -1 / 3 by norm_num, if_true, chainStep_neg_one, Cs.first_arc, ← hza]
        rfl)),
      Subtype.ext (Subtype.ext (by
        show levelProj h Θ T (P (1 * η, zz 1, 0)) = pushProj h Θ T Φ η (ψ ze)
        simp only [one_mul, P, hcl hτ0, zz, Icc.coe_one, slideChain,
          show ¬((2 : ℝ) * 1 - 1 < -1 / 3) by norm_num, show ¬((2 : ℝ) * 1 - 1 < 1 / 3) by norm_num,
          if_false, show -((2 : ℝ) * 1 - 1) = -1 by norm_num, chainStep_neg_one, Cs.second_arc,
          ← hze]
        rfl))⟩
  set R := ((hp.germ za).trans (Qc.map continuous_subtype_val)).trans (hp.germ ze).symm
  have st4 : IsHomotopicOff S' Q₂ R := by
    have hz0 : zR 0 = -1 := by
      simp only [zR, zz, Icc.coe_zero, mul_zero, zero_sub,
        projIcc_of_le_left zero_le_one (show (-1 : ℝ) ≤ 0 by norm_num)]
    have hz1 : zR 1 = 1 := by
      simp only [zR, zz, Icc.coe_one,
        projIcc_of_right_le zero_le_one (show (1 : ℝ) ≤ 4 * 1 - 1 by norm_num)]
      norm_num
    refine isHomotopicOff_level hlinec (fun x => hFT hp.flow (hlin x) hτ0) _ _ (fun u => ?_)
      (fun u => ?_) (fun r => ⟨?_, ?_⟩)
      fun r u h0 h1 => hFoff hp.flow hp.off (hbpos u h0 h1) (hlin _) hτ0
    · show F Θ (sd 1 * b u) (zz u) ((1 - ((1 : I) : ℝ)) * τ') = _
      simp [line, lin, hsd1]
    · have hline : line (1, u) = F Θ (b u) (zR u) 0 := by simp [line, lin]
      rw [hline]
      have hga : ∀ s : I, ((hp.germ za s : {y : M // h y = T}) : M) = F Θ s (-1) 0 := fun s => by
        rw [coe_germ]
        simp only [F, P, hcl hτ0, slideChain, show (-1 : ℝ) < -1 / 3 by norm_num, if_true,
          chainStep_neg_one, Cs.first_arc, ← hza]
        rfl
      have hge : ∀ s : I, ((hp.germ ze s : {y : M // h y = T}) : M) = F Θ s 1 0 := fun s => by
        rw [coe_germ]
        simp only [F, P, hcl hτ0, slideChain, show ¬((1 : ℝ) < -1 / 3) by norm_num,
          show ¬((1 : ℝ) < 1 / 3) by norm_num, if_false, chainStep_neg_one, Cs.second_arc, ← hze]
        rfl
      rcases le_or_gt (u : ℝ) (1 / 2) with hu | hu
      · rcases le_or_gt (u : ℝ) (1 / 4) with hu' | hu'
        · rw [trans_apply_of_le _ _ hu, Path.extend_apply _ ⟨by linarith [u.2.1], by linarith⟩,
            trans_apply_of_le _ _ (by dsimp only; linarith),
            Path.extend_apply _ ⟨by dsimp only; linarith [u.2.1], by dsimp only; linarith⟩, hga]
          congr 1
          · refine Subtype.ext ?_
            show 2 * (2 * (u : ℝ)) = max 0 (min 1 (min (4 * (u : ℝ)) (2 * (1 - u))))
            rw [min_eq_left (show 4 * (u : ℝ) ≤ 2 * (1 - u) by linarith),
              min_eq_right (show 4 * (u : ℝ) ≤ 1 by linarith),
              max_eq_right (by linarith [u.2.1])]
            ring
          · simp only [zR, zz, projIcc_of_le_left zero_le_one
              (show 4 * (u : ℝ) - 1 ≤ 0 by linarith)]
            norm_num
        · rw [trans_apply_of_le _ _ hu, Path.extend_apply _ ⟨by linarith [u.2.1], by linarith⟩,
            trans_apply_of_ge _ _ (by dsimp only; linarith),
            Path.extend_apply _ ⟨by dsimp only; linarith, by dsimp only; linarith⟩]
          show F Θ 1 _ 0 = _
          congr 1
          · refine Subtype.ext ?_
            show (1 : ℝ) = max 0 (min 1 (min (4 * (u : ℝ)) (2 * (1 - u))))
            rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
          · simp only [zR, zz]
            rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
            ring
      · rw [trans_apply_of_ge _ _ hu.le, Path.extend_apply _ ⟨by linarith, by linarith [u.2.2]⟩,
          Path.symm_apply, Function.comp_apply, hge]
        congr 1
        · refine Subtype.ext ?_
          show 1 - (2 * (u : ℝ) - 1) = max 0 (min 1 (min (4 * (u : ℝ)) (2 * (1 - u))))
          rw [min_eq_right (show 2 * (1 - (u : ℝ)) ≤ 4 * u by linarith),
            min_eq_right (show 2 * (1 - (u : ℝ)) ≤ 1 by linarith),
            max_eq_right (by linarith [u.2.2])]
          ring
        · simp only [zR, zz, projIcc_of_right_le zero_le_one
            (show (1 : ℝ) ≤ 4 * (u : ℝ) - 1 by linarith)]
          norm_num
    · simp only [line, lin, hb0, hz0, zz, Icc.coe_zero]
      rw [show (1 - (r : ℝ)) * (2 * 0 - 1) + r * -1 = -1 by ring]
      exact (hFA 0 hτ0).1
    · simp only [line, lin, hb1, hz1, zz, Icc.coe_one]
      rw [show (1 - (r : ℝ)) * (2 * 1 - 1) + r * 1 = 1 by ring]
      exact (hFB 0 hτ0).1
  refine ⟨Xr 1, Qc, fun s => ?_, fun u => ?_, st1.trans (st2.trans (st3.trans st4))⟩
  · show W ((1 : I) : ℝ) _ = _
    rw [Icc.coe_one]
  · show levelProj h Θ T (P (1 * η, zz u, 0)) = _
    simp only [one_mul, P, hcl hτ0, zz]

/-- **The class of the chain of a slide.** For a knot in the band which is the knot of the band
above `t₆` the embedded foot of the slid chain has the class of the three arcs. -/
theorem exists_slidClass [T2Space M] (B : IsBandMap γ α a)
    (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η) (hS : IsStripSide a U Φ ψ δ q κ)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite)
    (S : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB)
    (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε) {t₆ : ℝ} (h6 : t₀ < t₆)
    (h6ε : t₆ < t₀ + ε) (h6T : t₆ ≤ T) (h6d : t₆ < d') (hd : t₀ + ε ≤ d)
    (hΘ₁ : IsKnotFlow h γ₁ Θ₁ c d) (hfin₁ : ∀ v ∈ Icc c d, (range γ₁ ∩ h ⁻¹' {v}).Finite)
    (hband : range γ₁ ⊆ a '' strip)
    (hagree : ∀ s x, h x ∈ Icc c d → h x + s ∈ Icc c d → t₆ ≤ h x → t₆ ≤ h x + s →
      Θ₁ s x = Θ s x)
    (hsame : ∀ x, t₆ ≤ h x → h x ≤ d → (x ∈ range γ₁ ↔ x ∈ range γ))
    (hjoin : ∀ x ∈ range γ, h x ∈ Icc c d →
      (levelProj h Θ T x = levelProj h Θ T (a (-1, pA)) ∨
        levelProj h Θ T x = levelProj h Θ T (a (-1, pB))) → x ∈ range γ₁)
    (hoff : ∀ z ∈ Ioo (-1 : ℝ) 1, slideChain a CA CL CB (z, 0) ∉ range γ₁)
    {W : ℝ → ℝ → M} (hW : IsFootFamily h γ₁ T univ (fun r z _ => W r z) 0)
    (hW0 : ∀ z ∈ Icc (-1 : ℝ) 1, W 0 z = levelProj h Θ₁ T (slideChain a CA CL CB (z, 0)))
    (hWend : ∀ r, W r (-1) = W 0 (-1) ∧ W r 1 = W 0 1)
    {z z₁ k₂ k₃ : ↥(bandDomain (h ∘ a) c' d')}
    {A : Path.Homotopic.Quotient (hp.push z) (hp.push k₂)}
    {L : Path.Homotopic.Quotient (hp.push k₂) (hp.push k₃)}
    {Bc : Path.Homotopic.Quotient (hp.push z₁) (hp.push k₃)}
    (hcA : hp.IsArcClass wA z k₂ A) (hL : hp.IsArcClass wl k₂ k₃ L)
    (hcB : hp.IsArcClass wB z₁ k₃ Bc) :
    ∃ (pL : Path (hp.push z) (hp.push z₁)) (X : Path (hp.foot z) (hp.foot z₁)),
      Path.Homotopic.Quotient.mk pL = (A.trans L).trans Bc.symm ∧
      (∀ s : I, (X s : M) = W 1 (2 * s - 1)) ∧
      IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X
        (((hp.germ z).trans (pL.map continuous_subtype_val)).trans (hp.germ z₁).symm) := by
  obtain ⟨za, zb, WA, KA, KA', hWA, hKA, hKA', rfl⟩ := hcA
  obtain ⟨zc, zd, WL, KL, KL', hWL, hKL, hKL', rfl⟩ := hL
  obtain ⟨ze, zf, WB, KB, KB', hWB, hKB, hKB', rfl⟩ := hcB
  induction KA using Path.Homotopic.Quotient.ind with | mk KA =>
  induction KA' using Path.Homotopic.Quotient.ind with | mk KA' =>
  induction KL using Path.Homotopic.Quotient.ind with | mk KL =>
  induction KL' using Path.Homotopic.Quotient.ind with | mk KL' =>
  induction KB using Path.Homotopic.Quotient.ind with | mk KB =>
  induction KB' using Path.Homotopic.Quotient.ind with | mk KB' =>
  have hza : (za : ℝ × ℝ) = wA (-1) := by simpa using hWA 0
  have hzb : (zb : ℝ × ℝ) = wA 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hWA 1
  have hzc : (zc : ℝ × ℝ) = wl (-1) := by simpa using hWL 0
  have hzd : (zd : ℝ × ℝ) = wl 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hWL 1
  have hze : (ze : ℝ × ℝ) = wB (-1) := by simpa using hWB 0
  have hzf : (zf : ℝ × ℝ) = wB 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hWB 1
  have e₁ : coverMap (ψ zb) = coverMap (ψ zc) := by
    rw [hzb, hzc, S.first_right, S.cap.left, hS.seam, coverMap_shift, sub_add_cancel]
  have e₂ : coverMap (ψ zf) = coverMap (ψ zd) := by
    rw [hzf, hzd, S.second_right, S.cap.right, hS.seam, coverMap_shift, sub_add_cancel]
  set pA' := WA.map hp.push.continuous
  set pl := (WL.map hp.push.continuous).cast (hp.push_congr e₁) (hp.push_congr e₂)
  set pB' := WB.map hp.push.continuous
  set qc := (pA'.trans pl).trans pB'.symm
  have hclass := mk_chain KA KA' KL KL' KB KB' pA' (WL.map hp.push.continuous) pB'
    (hp.push_congr e₁) (hp.push_congr e₂) (hKA'.homotopic_of_coverMap_eq B hS hfin hKL e₁)
    (hKB'.homotopic_of_coverMap_eq B hS hfin hKL' e₂)
  obtain ⟨X, Qc, hX, hQc, hXoff⟩ := hp.exists_slideFoot B hS hfin S Cs h6 h6ε h6T h6d hd hΘ₁ hfin₁
    hband hagree hsame hjoin hoff hW hW0 hWend hza hze
  set S' := {y : {y : M // h y = T} | (y : M) ∈ range γ}
  have hgerm : ∀ v, IsOffInside S' (hp.germ v) := fun v s h0 _ => hp.germ_notMem v h0
  have hstep : IsHomotopicOff S' X
      (((hp.germ za).trans (qc.map continuous_subtype_val)).trans (hp.germ ze).symm) :=
    hXoff.trans (((IsHomotopicOff.refl (hgerm za)).trans_congr
      (IsHomotopicOff.of_homotopic_map ⟨Subtype.val, continuous_subtype_val⟩ (fun y => y.2)
        (hp.homotopic_pushedChain Cs hWA hWL hWB _ _ Qc hQc))
      (hp.push za).2).trans_congr (.refl (hgerm ze).symm) (hp.push ze).2)
  obtain ⟨pL, ea, eb, hpL, hX'⟩ := exists_foot_of_joins B hfin hKA hKB qc hstep
  exact ⟨pL, X.cast ea eb, hpL.trans hclass.symm, hX, hX'⟩

end IsBandPushed

end Manifold3.SeifertIsotopy
