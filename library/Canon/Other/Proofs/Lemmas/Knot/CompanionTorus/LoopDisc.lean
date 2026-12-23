import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.DiscUnknot
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.Taming
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusSide
import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianCircleMap
import Canon.Other.Proofs.Lemmas.Knot.Seifert.Twist
import Canon.Other.Proofs.Lemmas.Knot.SmoothTubeExamples
import Canon.Other.Proofs.Lemmas.Manifold.Collar.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition.MeridianBand
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition.MeridianDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Loops of a tube boundary that are null-homotopic in a side

A loop of the boundary torus that is not null-homotopic there can be null-homotopic off a pattern
in the solid torus only when the pattern lies in an open ball of the solid torus; and, outside a
smooth tube in the three-sphere, only when the core of the tube is an unknot.

## Main results

* `Canon.exists_ball_of_boundaryMap_nullhomotopic`
* `Canon.isUnknotInSphere_of_nullhomotopic`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

open SolidTorus SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace CompanionTorus

/-- The middle of the bicollar of a tube boundary is the boundary torus. -/
theorem range_collarPoint_middle {X : Type*} (f : Circle × ℂ → X) :
    (range fun x : Torus => f (collarPoint (x, 0))) = {y | ∃ p, ‖p.2‖ = 1 ∧ f p = y} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, by simp [collarPoint, Circle.norm_coe], rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩), congrArg f (by simp [collarPoint])⟩

/-- The parallel of the straight curve of slope `k` by half a turn has slope `k`. -/
theorem isRepresentedBy_parallel (k : ℤ) :
    (Slope.ofRat ((k : ℚ) : OnePoint ℚ)).IsRepresentedBy
      {x : Torus | x.2 = Circle.exp π * x.1 ^ k} := by
  let ψ : Torus ≃ₜ Torus :=
    (Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft (Circle.exp π))
  have hψ : AreIsotopic (Homeomorph.refl Torus) ψ :=
    ⟨{ toFun := fun q => (q.1, (q.2.1, Circle.exp ((q.1 : ℝ) * π) * q.2.2))
       invFun := fun q => (q.1, (q.2.1, (Circle.exp ((q.1 : ℝ) * π))⁻¹ * q.2.2))
       left_inv := fun q => by simp
       right_inv := fun q => by simp
       continuous_toFun := by fun_prop
       continuous_invFun := by fun_prop }, fun _ => rfl, fun x => by simp,
      fun x => by simp [ψ, Prod.map]⟩
  have h : (Slope.ofCoprime k 1 isCoprime_one_right).IsRepresentedBy (range (torusCurve k 1)) :=
    Slope.ofCoprime_isRepresentedBy isCoprime_one_right rfl
  rw [show Slope.ofRat ((k : ℚ) : OnePoint ℚ) = Slope.ofCoprime k 1 isCoprime_one_right from by
    simp [Slope.ofRat]]
  convert Slope.IsRepresentedBy.image h hψ using 1
  rw [← range_comp]
  ext ⟨u, v⟩
  constructor
  · intro h
    simp only [mem_ofPred_eq] at h
    exact ⟨u, by simp [ψ, torusCurve, h]⟩
  · rintro ⟨z, hz⟩
    simp [ψ, torusCurve] at hz
    obtain ⟨rfl, rfl⟩ := hz
    rfl

end CompanionTorus

open CompanionTorus

/-- A pattern in the solid torus off which some non-trivial loop of the boundary torus is
null-homotopic lies in an open ball of the solid torus. -/
theorem exists_ball_of_boundaryMap_nullhomotopic {P : Set SolidTorus} (hP : IsCompact P)
    (hPo : P ⊆ openPart) {γ : C(Circle, Torus)} (hγ : ¬ γ.Nullhomotopic) (γP : C(Circle, ↥Pᶜ))
    (hγP : ∀ z, (γP z : SolidTorus) = boundaryMap (γ z)) (hnull : γP.Nullhomotopic) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → SolidTorus, IsOpenEmbedding b ∧ P ⊆ range b := by
  classical
  obtain ⟨f, hf, hs, hd, -⟩ := isSmoothTube_standardTube
  obtain ⟨H₀, hH₀, hreg₀, hzero₀, hnn₀⟩ := exists_tubeLevel hf hs hd
  let e : Torus × ℝ → SphereThree := f ∘ collarPoint
  have he : IsOpenEmbedding e := hf.comp isOpenEmbedding_collarPoint
  have hmid : ∀ y, y ∈ (range fun x => e (x, 0)) ↔ ∃ p, ‖p.2‖ = 1 ∧ f p = y := fun y =>
    Set.ext_iff.1 (range_collarPoint_middle f) y
  let H : SphereThree → ℝ := fun y => -H₀ y
  have hzero : ∀ y, H y = 0 ↔ y ∈ range fun x => e (x, 0) := fun y =>
    neg_eq_zero.trans ((hzero₀ y).trans (hmid y).symm)
  have hreg : ∀ y, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0 := fun y hy h0 => by
    refine hreg₀ y (neg_eq_zero.1 hy) ?_
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-H₀) y = 0 := h0
    rw [mfderiv_neg] at h1
    exact neg_eq_zero.mp h1
  have hside : ∀ p, 0 ≤ H (f p) ↔ ‖p.2‖ ≤ 1 := fun p => by
    rw [neg_nonneg, le_iff_lt_or_eq, ← not_le, hnn₀, not_not, hzero₀, le_iff_lt_or_eq]
    exact or_congr ⟨fun ⟨q, hq, h⟩ => hf.injective h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
      ⟨fun ⟨q, hq, h⟩ => hf.injective h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  -- the loop is homotopic to a meridian power
  obtain ⟨p, q, hpq⟩ := exists_homotopic_torusCurve γ
  let bP : C(Torus, ↥Pᶜ) := ⟨fun x => ⟨boundaryMap x, fun h => boundaryMap_notMem_openPart x (hPo h)⟩,
    continuous_boundaryMap.subtype_mk _⟩
  have hnull' : (bP.comp (torusCurve p q)).Nullhomotopic := by
    obtain ⟨y, hy⟩ := hnull
    refine ⟨y, (((ContinuousMap.Homotopic.refl bP).comp hpq).symm).trans ?_⟩
    rwa [show bP.comp γ = γP from ContinuousMap.ext fun z => Subtype.ext (hγP z).symm]
  obtain rfl : q = 0 := Circle.eq_zero_of_nullhomotopic_zpow (fun z => rfl)
    (hnull'.comp_right ⟨fun x : ↥Pᶜ => x.1.1, by fun_prop⟩)
  have hγ' : ¬ (torusCurve p 0).Nullhomotopic := fun ⟨y, hy⟩ => hγ ⟨y, hpq.trans hy⟩
  -- a radius clear of the pattern
  obtain ⟨r, hr0, hr1, hrP⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ P, ‖(x.2 : ℂ)‖ < r := by
    obtain ⟨m, hm, hmax⟩ := (hP.insert (core 1)).exists_isMaxOn (insert_nonempty _ _)
      (f := fun x : SolidTorus => ‖(x.2 : ℂ)‖) (by fun_prop)
    have hm1 : ‖(m.2 : ℂ)‖ < 1 := by
      rcases hm with rfl | hm
      · simp [core]
      · exact hPo hm
    exact ⟨(‖(m.2 : ℂ)‖ + 1) / 2, by positivity, by linarith, fun x hx => by
      have : ‖(x.2 : ℂ)‖ ≤ ‖(m.2 : ℂ)‖ := hmax (mem_insert_of_mem _ hx)
      linarith⟩
  let inc : SolidTorus → Circle × ℂ := fun x => (x.1, x.2)
  have hinc : Continuous inc := by fun_prop
  have hinci : Injective inc := fun a b h =>
    Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  set L : Set Torus := {x | x.1 = Circle.exp π}
  set C : Set SphereThree := (f ∘ inc) '' P ∪ (fun x => e (x, 0)) '' L
  have hC : IsClosed C := ((hP.image (hf.continuous.comp hinc)).isClosed).union
    ((isClosed_eq continuous_fst continuous_const).isCompact.image
      (he.continuous.comp (by fun_prop))).isClosed
  -- a point of the solid torus off the pattern and the parallel
  have hmem : ∀ (u : Circle) (w : ℂ), ‖w‖ ≤ 1 → (∀ x ∈ P, inc x ≠ (u, w)) →
      (‖w‖ = 1 → u ≠ Circle.exp π) → f (u, w) ∉ C ∧ 0 ≤ H (f (u, w)) := fun u w hw hP' hL => by
    refine ⟨?_, (hside _).2 hw⟩
    rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact hP' x hx (hf.injective h)
    · have h' := hf.injective h
      simp only [collarPoint, Real.exp_zero, one_smul, Prod.mk.injEq] at h'
      exact hL (by rw [← h'.2, Circle.norm_coe]) (h'.1 ▸ hx)
  let X := {y // y ∉ C ∧ 0 ≤ H y}
  let push : C(↥Pᶜ, X) := ⟨fun x =>
    ⟨f (x.1.1, (r / max ‖(x.1.2 : ℂ)‖ r) • (x.1.2 : ℂ)), hmem _ _ (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
          div_le_one (lt_max_of_lt_right hr0)]
        rcases le_total ‖(x.1.2 : ℂ)‖ r with h | h
        · rw [max_eq_right h]; nlinarith [norm_nonneg (x.1.2 : ℂ)]
        · rw [max_eq_left h]; nlinarith [norm_nonneg (x.1.2 : ℂ)]) (by
        intro y hy h
        rcases le_total ‖(x.1.2 : ℂ)‖ r with hx | hx
        · rw [max_eq_right hx, div_self hr0.ne', one_smul] at h
          exact x.2 ((hinci h : y = x.1) ▸ hy)
        · rw [max_eq_left hx] at h
          have h2 := congrArg norm (Prod.mk.inj h).2
          rw [norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ (hr0.trans_le hx).ne'] at h2
          exact (hrP y hy).ne h2) (by
        intro h
        exfalso
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
          div_eq_one_iff_eq (lt_max_of_lt_right hr0).ne'] at h
        rcases le_total ‖(x.1.2 : ℂ)‖ r with hx | hx
        · rw [max_eq_right hx] at h; nlinarith [norm_nonneg (x.1.2 : ℂ)]
        · rw [max_eq_left hx] at h; nlinarith [norm_nonneg (x.1.2 : ℂ)])⟩,
    (hf.continuous.comp (Continuous.prodMk (by fun_prop) (Continuous.smul (continuous_const.div
      (by fun_prop) fun _ => (lt_max_of_lt_right hr0).ne') (by fun_prop)))).subtype_mk _⟩
  have hann : ∀ (t : unitInterval) (z : Circle),
      f (1, ((1 - t : ℝ) + t * r) • ((z ^ p : Circle) : ℂ)) ∉ C ∧
        0 ≤ H (f (1, ((1 - t : ℝ) + t * r) • ((z ^ p : Circle) : ℂ))) := fun t z => by
    have h0 : r ≤ (1 - t : ℝ) + t * r := by nlinarith [t.2.1, t.2.2]
    have hn : ‖((1 - t : ℝ) + t * r) • ((z ^ p : Circle) : ℂ)‖ = (1 - t : ℝ) + t * r := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hr0.le.trans h0)]
    refine hmem _ _ (by rw [hn]; nlinarith [t.2.1]) (fun x hx h => ?_)
      (fun _ => Circle.exp_pi_ne_one.symm)
    have := hrP x hx
    rw [show (x.2 : ℂ) = _ from (Prod.mk.inj h).2, hn] at this
    linarith
  have hzp : Continuous fun z : Circle => ((z ^ p : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_zpow p)
  let γX : C(Circle, X) := ⟨fun z => ⟨f (1, ((1 - (0 : unitInterval) : ℝ) +
    ((0 : unitInterval) : ℝ) * r) • ((z ^ p : Circle) : ℂ)), hann 0 z⟩,
    (hf.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hγX : γX.Nullhomotopic := by
    obtain ⟨y, hy⟩ := hnull'.comp_right push
    refine ⟨y, ContinuousMap.Homotopic.trans ⟨?_⟩ hy⟩
    exact
      { toFun := fun x => ⟨f (1, ((1 - x.1 : ℝ) + x.1 * r) • ((x.2 ^ p : Circle) : ℂ)),
          hann x.1 x.2⟩
        continuous_toFun := (hf.continuous.comp (continuous_const.prodMk
          ((by fun_prop : Continuous fun x : unitInterval × Circle =>
            (1 - x.1 : ℝ) + x.1 * r).smul (hzp.comp continuous_snd)))).subtype_mk _
        map_zero_left := fun z => rfl
        map_one_left := fun z => Subtype.ext (by
          show f _ = f _
          refine congrArg f (Prod.ext (by simp [bP, torusCurve, boundaryMap]) ?_)
          simp [bP, torusCurve, boundaryMap, Circle.norm_coe, max_eq_left hr1.le]) }
  obtain ⟨d, J, hdo, hdC, hmeet, hdH, hJ, hJd, hJc, -⟩ := exists_compressing_thickDisc
    (hH₀.neg) hreg he hzero hC hγ' γX
    (fun z => congrArg f (by simp [torusCurve, collarPoint])) hγX
  have hslope : Slope.meridian.IsRepresentedBy (range fun z => J (z, 0)) := by
    refine Slope.IsRepresentedBy.of_disjoint (r := OnePoint.infty)
      isRepresentedBy_meridian_antipode hJc (disjoint_left.2 ?_)
    rintro _ hxL ⟨z, rfl⟩
    exact hdC ((z : ℂ), 0) (.inr ⟨_, hxL, hJd z 0⟩)
  obtain ⟨g, hband⟩ := exists_homeomorph_meridianBand hJ hslope
  set c : ℝ := 1 / (2 * Real.pi)
  have hc : 0 < c := by positivity
  obtain ⟨σ, ⟨G, hG, hσG⟩, hσb, hσd⟩ := exists_tube_of_band he
    (hdo.comp ((Homeomorph.refl ℂ).prodCongr (Homeomorph.mulLeft₀ c hc.ne')).isOpenEmbedding)
    (fun x => hmeet _) g (half_pos Real.pi_pos) fun z s hs => by
      show d ((z : ℂ), c * s) = _
      rw [← hband z s hs, hJd]
  -- the two open solid tori are equal
  set U : Set SphereThree := G '' {x | ‖x.2‖ < 1}
  set O : Set SphereThree := f '' {x | ‖x.2‖ < 1}
  have hball : IsPreconnected {x : Circle × ℂ | ‖x.2‖ < 1} := by
    have h := isPreconnected_univ.prod (convex_ball (0 : ℂ) 1).isPreconnected (s := (univ : Set Circle))
    convert h using 1
    ext x
    simp
  have hopen : IsOpen {x : Circle × ℂ | ‖x.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have hGb : ∀ x : Circle × ℂ, ‖x.2‖ = 1 → G x ∈ range fun y => e (y, 0) := fun x hx => by
    refine ⟨g (x.1, ⟨x.2, mem_sphere_zero_iff_norm.2 hx⟩), ?_⟩
    exact ((hσb _).symm.trans (hσG _)).trans (congrArg G rfl)
  have hmidG : ∀ y ∈ (range fun x => e (x, 0)), ∃ x : Circle × ℂ, ‖x.2‖ = 1 ∧ G x = y := by
    rintro _ ⟨x, rfl⟩
    refine ⟨((g.symm x).1, (g.symm x).2), Circle.norm_coe _, ?_⟩
    exact ((hσG (boundaryMap (g.symm x))).symm.trans (hσb _)).trans (by rw [g.apply_symm_apply])
  have hOiff : ∀ y, y ∈ O ↔ 0 ≤ H y ∧ y ∉ range fun x => e (x, 0) := fun y => by
    rw [← hzero, show (0 ≤ H y ∧ ¬H y = 0) ↔ H₀ y < 0 by
      simp only [H, neg_nonneg, neg_eq_zero]; exact lt_iff_le_and_ne.symm, ← not_le, hnn₀, not_not]
  have hUout : ∀ y ∈ U, y ∉ range fun x => e (x, 0) := by
    rintro _ ⟨x, hx, rfl⟩ hy
    obtain ⟨x', hx', h⟩ := hmidG _ hy
    rw [hG.injective h] at hx'
    exact (hx : ‖x.2‖ < 1).ne hx'
  have hU : U ⊆ O := by
    have hpos : IsOpen {y | 0 < H y} := isOpen_lt continuous_const hH₀.neg.continuous
    have hneg : IsOpen {y | H y < 0} := isOpen_lt hH₀.neg.continuous continuous_const
    have hsub := (hball.image G hG.continuous.continuousOn).subset_left_of_subset_union hpos hneg
      (disjoint_left.2 fun y (h1 : 0 < H y) (h2 : H y < 0) => lt_irrefl _ (h1.trans h2))
      (fun y hy => by
        rcases lt_trichotomy (H y) 0 with h | h | h
        exacts [.inr h, absurd ((hzero y).1 h) (hUout y hy), .inl h])
      (by
        refine ⟨G (1, 0), ⟨(1, 0), by simp, rfl⟩, ?_⟩
        have h1 : G (1, 0) = d (0, c * 0) := ((hσG (core 1)).symm.trans (hσd _)).trans (by simp )
        show 0 < H _
        rw [h1]
        refine lt_of_le_of_ne ((hdH _).2 (by simp)) fun h => ?_
        have := (hmeet _).1 ((hzero _).1 h.symm)
        simp at this)
    exact fun y hy => (hOiff y).2 ⟨(hsub hy).le, hUout y hy⟩
  have hcl : IsClosed (G '' {x | ‖x.2‖ ≤ 1}) := by
    rw [show {x : Circle × ℂ | ‖x.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 by ext x; simp]
    exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image hG.continuous).isClosed
  have hOU : O ⊆ U := by
    refine (hball.image f hf.continuous.continuousOn).subset_left_of_subset_union
      (hG.isOpenMap _ hopen) hcl.isOpen_compl (disjoint_left.2 fun y hy hy' =>
        hy' (by obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, (le_of_lt (show ‖x.2‖ < 1 from hx) : ‖x.2‖ ≤ 1), rfl⟩)) (fun y hy => ?_) ?_
    · by_cases h : y ∈ G '' {x | ‖x.2‖ ≤ 1}
      · obtain ⟨x, hx, rfl⟩ := h
        rcases (show ‖x.2‖ ≤ 1 from hx).lt_or_eq with h | h
        · exact .inl ⟨x, h, rfl⟩
        · exact absurd (hGb x h) ((hOiff _).1 hy).2
      · exact .inr h
    · have h1 : G (1, 0) ∈ U := ⟨_, by simp, rfl⟩
      exact ⟨_, hU h1, h1⟩
  -- the open solid torus cut along the disc is a ball
  let inI : Ioo (0 : ℝ) (2 * π) → Circle := fun t => Circle.exp t
  have hinI : IsOpenEmbedding inI := by
    refine (Circle.isCoveringMap_exp.isLocalHomeomorph.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective ?_
    intro s t h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 : (-1 : ℝ) < m := by nlinarith [s.2.1, t.2.2, Real.pi_pos]
    have h2 : (m : ℝ) < 1 := by nlinarith [s.2.2, t.2.1, Real.pi_pos]
    have h1' : -1 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    obtain rfl : m = 0 := by omega
    exact Subtype.ext (by simpa using hm)
  let T : ℝ → Ioo (0 : ℝ) (2 * π) := fun x =>
    ⟨π + π * (orderIsoIooNegOneOne ℝ x : Ioo (-1 : ℝ) 1), by
      have h := (orderIsoIooNegOneOne ℝ x).2
      constructor <;> nlinarith [Real.pi_pos, h.1, h.2]⟩
  have hT : IsOpenEmbedding T := by
    refine IsOpenEmbedding.of_comp T isOpen_Ioo.isOpenEmbedding_subtypeVal ?_
    exact ((Homeomorph.mulLeft₀ π Real.pi_ne_zero).trans (Homeomorph.addLeft π)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  let sq := OpenPartialHomeomorph.univBall (0 : ℂ) 1
  have hsq : IsOpenEmbedding sq := sq.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hsq1 : ∀ w, ‖sq w‖ < 1 := fun w => by
    have h := sq.map_source (x := w) (by simp [sq])
    rw [OpenPartialHomeomorph.univBall_target _ one_pos] at h
    exact mem_ball_zero_iff.1 h
  let coord : E3 ≃ₜ ℝ × ℂ :=
    { toFun := fun w => (w 0, (w 1 : ℂ) + (w 2 : ℂ) * Complex.I)
      invFun := fun v => !₂[v.1, v.2.re, v.2.im]
      left_inv := fun w => by ext i; fin_cases i <;> simp
      right_inv := fun v => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let ι : E3 → Circle × ℂ := fun v => (inI (T (coord v).1), sq (coord v).2)
  have hι : IsOpenEmbedding ι :=
    ((hinI.comp hT).prodMap hsq).comp coord.isOpenEmbedding
  have hq : ∀ v, ∃ x : Circle × ℂ, ‖x.2‖ < 1 ∧ f x = G (ι v) := fun v => hU ⟨_, hsq1 _, rfl⟩
  choose b₀ hb₀1 hb₀ using hq
  have hb₀e : IsOpenEmbedding b₀ := by
    refine IsOpenEmbedding.of_comp b₀ hf ?_
    rw [show f ∘ b₀ = G ∘ ι from funext hb₀]
    exact hG.comp hι
  let incl : {x : Circle × ℂ // ‖x.2‖ < 1} → SolidTorus := fun x =>
    (x.1.1, ⟨x.1.2, mem_closedBall_zero_iff.2 x.2.le⟩)
  have hincl : IsOpenEmbedding incl := by
    refine .of_continuous_injective_isOpenMap (by fun_prop)
      (fun x y h => Subtype.ext (congrArg inc h)) fun V hV => ?_
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    convert (hW.inter hopen).preimage hinc using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨inc x, h2⟩, h1, rfl⟩
  refine ⟨fun v => incl ⟨b₀ v, hb₀1 v⟩, hincl.comp ?_, fun x hx => ?_⟩
  · exact IsOpenEmbedding.of_comp _ hopen.isOpenEmbedding_subtypeVal hb₀e
  obtain ⟨⟨u, w⟩, hw, hGx⟩ := hOU (mem_image_of_mem f (show inc x ∈ {x : Circle × ℂ | ‖x.2‖ < 1}
    from hPo hx))
  have hu : u ≠ 1 := by
    rintro rfl
    have h1 : G (1, w) = d (w, c * 0) :=
      ((hσG (1, ⟨w, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩)).symm.trans (hσd _)).trans (by simp)
    exact hdC _ (.inl ⟨x, hx, (h1.symm.trans hGx).symm⟩)
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo (0 : ℝ) (2 * π), Circle.exp t = u := by
    have h1 := Complex.arg_le_pi (u : ℂ)
    have h2 := Complex.neg_pi_lt_arg (u : ℂ)
    rcases lt_trichotomy (Complex.arg (u : ℂ)) 0 with h | h | h
    · exact ⟨Complex.arg (u : ℂ) + 2 * π, ⟨by linarith, by linarith [Real.pi_pos]⟩,
        (Circle.exp_add _ _).trans (by rw [Circle.exp_two_pi, mul_one, Circle.exp_arg]) ⟩
    · exact absurd (by rw [← Circle.exp_arg u, h, Circle.exp_zero]) hu
    · exact ⟨_, ⟨h, by linarith [Real.pi_pos]⟩, Circle.exp_arg u⟩
  have hsy : (t - π) / π ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨coord.symm ((orderIsoIooNegOneOne ℝ).symm ⟨_, hsy⟩, sq.symm w), ?_⟩
  refine hinci (hf.injective ((hb₀ _).trans ?_))
  rw [← hGx]
  refine congrArg G (Prod.ext ?_ ?_)
  · show Circle.exp (π + π * _) = Circle.exp t
    rw [coord.apply_symm_apply, OrderIso.apply_symm_apply]
    congr 1
    field_simp
    ring
  · show sq _ = w
    rw [coord.apply_symm_apply]
    exact sq.right_inv (by
      rw [OpenPartialHomeomorph.univBall_target _ one_pos]
      exact mem_ball_zero_iff.2 hw)

/-- The core of a smooth tube, outside of which some non-trivial loop of the boundary torus is
null-homotopic, is an unknot. -/
theorem isUnknotInSphere_of_nullhomotopic {τ : SolidTorus → SphereThree} (hτ : IsSmoothTube τ)
    {γ : C(Circle, Torus)} (hγ : ¬ γ.Nullhomotopic) (γE : C(Circle, ↥(τ '' openPart)ᶜ))
    (hγE : ∀ z, (γE z : SphereThree) = τ (boundaryMap (γ z))) (hnull : γE.Nullhomotopic) :
    IsUnknotInSphere (tubeCore τ) := by
  classical
  obtain ⟨f, hf, hs, hd, hfτ⟩ := hτ
  have hT : IsTube τ := ⟨f, hf, hfτ⟩
  have hopenPart : τ '' openPart = f '' {x | ‖x.2‖ < 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x.1, x.2), hx, (hfτ x).symm⟩
    · rintro ⟨⟨u, w⟩, hw, rfl⟩
      exact ⟨(u, ⟨w, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩), hw, hfτ _⟩
  let bE : C(Torus, ↥(τ '' openPart)ᶜ) := ⟨fun x => ⟨τ (boundaryMap x), fun ⟨y, hy, h⟩ =>
    boundaryMap_notMem_openPart x (hT.isEmbedding.injective h ▸ hy)⟩,
    (hT.isEmbedding.continuous.comp continuous_boundaryMap).subtype_mk _⟩
  have hcompl : (τ '' openPart)ᶜ ⊆ (tubeCore τ)ᶜ := compl_subset_compl.2 <| by
    rintro _ ⟨z, rfl⟩
    exact ⟨core z, by simp [openPart, core], rfl⟩
  let i : C(↥(τ '' openPart)ᶜ, ↥(tubeCore τ)ᶜ) :=
    ⟨Set.inclusion hcompl, continuous_inclusion hcompl⟩
  -- the loop is a multiple of the null-homologous straight loop
  obtain ⟨k, hk⟩ := hT.exists_isNullHomologousCurve_torusCurve
  obtain ⟨θ, L₀, hL₀, hL2⟩ := hT.exists_circleMap_meridian
  obtain ⟨ψ, a, b, hψ⟩ := exists_eq_exp_mul_torusCharacter (θ.comp hT.torusToCompl)
  have hχ : (θ.comp hT.torusToCompl).Homotopic (torusCharacter a b) :=
    ⟨⟨⟨fun x => Circle.exp ((1 - (x.1 : ℝ)) * ψ x.2) * torusCharacter a b x.2, by fun_prop⟩,
      fun x => by simp [← hψ], fun x => by simp⟩⟩
  obtain rfl : b = 1 := by
    have key : (fun t : ℝ => L₀ t) = fun t => ψ (1, Circle.exp t) + b * t + (L₀ 0 - ψ (1, 1)) := by
      have hc : Circle.exp (L₀ 0 - ψ (1, 1)) = 1 := by
        rw [Circle.exp_sub, hL₀ 0]
        have := hψ ((1 : Circle), (1 : Circle))
        simp [torusCharacter] at this
        simp [this]
      refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => ?_)
        0 (by simp)
      show Circle.exp (L₀ t) = Circle.exp _
      rw [hL₀, Circle.exp_add, Circle.exp_add, hc, mul_one, Circle.exp_intCast_mul]
      have := hψ ((1 : Circle), Circle.exp t)
      simpa [torusCharacter] using this
    have h2 := congrFun key (2 * π)
    simp only [Circle.exp_two_pi] at h2
    have h3 : (b : ℝ) * (2 * π) = 1 * (2 * π) := by linarith
    exact_mod_cast mul_right_cancel₀ (by positivity) h3
  have hexp : ∀ l m : ℤ, ((θ.comp hT.torusToCompl).comp (torusCurve l m)).Nullhomotopic →
      a * m + l = 0 := fun l m ⟨y, hy⟩ =>
    Circle.eq_zero_of_nullhomotopic_zpow
      (f := (torusCharacter a 1).comp (torusCurve l m))
      (fun z => by simp [torusCharacter, torusCurve, zpow_add, ← zpow_mul, mul_comm a m])
      ⟨y, ((hχ.comp (ContinuousMap.Homotopic.refl _)).symm).trans hy⟩
  have hak : a + k = 0 := by
    obtain ⟨l, hl⟩ := exists_lift_of_isNullHomologousCurve hk θ
    obtain ⟨c, hc⟩ := id_nullhomotopic ℝ
    simpa using hexp k 1 ⟨Circle.exp c, by
      rw [show (θ.comp hT.torusToCompl).comp (torusCurve k 1) =
        ((Circle.exp : C(ℝ, Circle)).comp (ContinuousMap.id ℝ)).comp l from
          ContinuousMap.ext fun z => (hl z).symm]
      exact ((ContinuousMap.Homotopic.refl _).comp hc).comp (ContinuousMap.Homotopic.refl l)⟩
  obtain ⟨l, m, hlm⟩ := exists_homotopic_torusCurve γ
  have hnull' : (bE.comp (torusCurve l m)).Nullhomotopic := by
    obtain ⟨y, hy⟩ := hnull
    refine ⟨y, (((ContinuousMap.Homotopic.refl bE).comp hlm).symm).trans ?_⟩
    rwa [show bE.comp γ = γE from ContinuousMap.ext fun z => Subtype.ext (hγE z).symm]
  obtain rfl : l = k * m := by
    have h := hexp l m (by
      have := hnull'.comp_right (θ.comp i)
      exact this)
    linear_combination h - m * hak
  have hγ' : ¬ (torusCurve (k * m) m).Nullhomotopic := fun ⟨y, hy⟩ => hγ ⟨y, hlm.trans hy⟩
  -- the side and the closed set
  obtain ⟨H, hH, hreg, hzero₀, hnn⟩ := exists_tubeLevel hf hs hd
  let e : Torus × ℝ → SphereThree := f ∘ collarPoint
  have he : IsOpenEmbedding e := hf.comp isOpenEmbedding_collarPoint
  have hzero : ∀ y, H y = 0 ↔ y ∈ range fun x => e (x, 0) := fun y =>
    (hzero₀ y).trans (Set.ext_iff.1 (range_collarPoint_middle f) y).symm
  set L : Set Torus := {x | x.2 = Circle.exp π * x.1 ^ k}
  set C : Set SphereThree := (fun x => e (x, 0)) '' L
  have hC : IsClosed C := ((isClosed_eq continuous_snd (by fun_prop)).isCompact.image
    (he.continuous.comp (by fun_prop))).isClosed
  have hmem : ∀ x : Circle × ℂ, 1 ≤ ‖x.2‖ →
      (‖x.2‖ = 1 → x.2 ≠ ((Circle.exp π * x.1 ^ k : Circle) : ℂ)) →
      f x ∉ C ∧ 0 ≤ H (f x) := fun x hx hL => by
    refine ⟨?_, (hnn _).2 fun ⟨y, hy, h⟩ => hx.not_gt (hf.injective h ▸ hy)⟩
    rintro ⟨y, hy, h⟩
    have h' := hf.injective h
    simp only [collarPoint, Real.exp_zero, one_smul] at h'
    subst h'
    exact hL (Circle.norm_coe _) (congrArg (fun z : Circle => (z : ℂ)) hy)
  let X := {y // y ∉ C ∧ 0 ≤ H y}
  -- the exterior is pushed off the torus
  let inv := (hf.toOpenPartialHomeomorph f).symm
  let Q : SphereThree → SphereThree := fun y => if y ∈ range f then
    f ((inv y).1, (max ‖(inv y).2‖ (3 / 2) / ‖(inv y).2‖) • (inv y).2) else y
  have hQf : ∀ x, Q (f x) = f (x.1, (max ‖x.2‖ (3 / 2) / ‖x.2‖) • x.2) := fun x => by
    simp only [Q, inv, if_pos (mem_range_self x), hf.toOpenPartialHomeomorph_left_inv]
  have hQid : EqOn Q id (f '' {x | ‖x.2‖ < 3 / 2})ᶜ := fun y hy => by
    by_cases hr : y ∈ range f
    · obtain ⟨x, rfl⟩ := hr
      have hx : 3 / 2 ≤ ‖x.2‖ := not_lt.1 fun h => hy ⟨x, h, rfl⟩
      rw [hQf, max_eq_left hx, div_self (by linarith : ‖x.2‖ ≠ 0), one_smul, id]
    · exact if_neg hr
  have hQc : ContinuousOn Q (τ '' openPart)ᶜ := by
    set A := f '' {x | 1 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 2}
    have hAc : IsClosed A := by
      refine (IsCompact.image ?_ hf.continuous).isClosed
      refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 2)).of_isClosed_subset ?_
        fun x hx => ⟨mem_univ _, mem_closedBall_zero_iff.2 hx.2⟩
      have hn : Continuous fun x : Circle × ℂ => ‖x.2‖ := continuous_snd.norm
      exact (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
    have hA : ContinuousOn Q A := by
      have hs' : ContinuousOn inv A :=
        (hf.toOpenPartialHomeomorph f).continuousOn_symm.mono fun y ⟨x, _, hx⟩ =>
          hx ▸ (hf.toOpenPartialHomeomorph f).map_source trivial
      have hg : ContinuousOn (fun x : Circle × ℂ => f (x.1, (max ‖x.2‖ (3 / 2) / ‖x.2‖) • x.2))
          {x | x.2 ≠ 0} := by
        have hn : Continuous fun x : Circle × ℂ => ‖x.2‖ := continuous_snd.norm
        exact hf.continuous.comp_continuousOn (continuousOn_fst.prodMk
          ((((hn.max continuous_const).continuousOn).div hn.continuousOn
            fun x hx => norm_ne_zero_iff.2 hx).smul continuousOn_snd))
      refine (hg.comp hs' fun y ⟨x, hx, hxy⟩ => ?_).congr fun y ⟨x, _, hxy⟩ => ?_
      · rw [← hxy]
        simp only [inv, hf.toOpenPartialHomeomorph_left_inv]
        intro h0
        have h1 : 1 ≤ ‖x.2‖ := hx.1
        rw [h0, norm_zero] at h1
        linarith
      · rw [← hxy, hQf]
        simp [comp_apply, inv, hf.toOpenPartialHomeomorph_left_inv]
    have hB : IsClosed (f '' {x | ‖x.2‖ < 3 / 2})ᶜ :=
      (hf.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
    refine (hA.union_of_isClosed (continuousOn_id.congr hQid) hAc hB).mono fun y hy => ?_
    by_cases h : y ∈ f '' {x | ‖x.2‖ < 3 / 2}
    · obtain ⟨x, hx, rfl⟩ := h
      exact .inl ⟨x, ⟨not_lt.1 fun h' => hy (hopenPart ▸ ⟨x, h', rfl⟩),
        (show ‖x.2‖ < 3 / 2 from hx).le.trans (by norm_num)⟩, rfl⟩
    · exact .inr h
  have hQX : ∀ y ∈ (τ '' openPart)ᶜ, Q y ∉ C ∧ 0 ≤ H (Q y) := fun y hy => by
    by_cases hr : y ∈ range f
    · obtain ⟨x, rfl⟩ := hr
      have hx : 1 ≤ ‖x.2‖ := not_lt.1 fun h => hy (hopenPart ▸ ⟨x, h, rfl⟩)
      have hn : ‖(max ‖x.2‖ (3 / 2) / ‖x.2‖) • x.2‖ = max ‖x.2‖ (3 / 2) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
      rw [hQf]
      exact hmem _ (by rw [hn]; linarith [le_max_left ‖x.2‖ (3 / 2)])
        fun h => absurd (hn.symm.trans h) (by linarith [le_max_right ‖x.2‖ (3 / 2)])
    · simp only [Q, if_neg hr]
      exact ⟨fun ⟨x, _, hx⟩ => hr ⟨_, hx⟩, (hnn y).2 fun ⟨x, _, hx⟩ => hr ⟨x, hx⟩⟩
  let push : C(↥(τ '' openPart)ᶜ, X) :=
    ⟨fun y => ⟨Q y, hQX y y.2⟩, hQc.domRestrict.subtype_mk _⟩
  have hann : ∀ (t : unitInterval) (z : Circle),
      f (z ^ m, (1 + (t : ℝ) / 2) • ((z ^ (k * m) : Circle) : ℂ)) ∉ C ∧
        0 ≤ H (f (z ^ m, (1 + (t : ℝ) / 2) • ((z ^ (k * m) : Circle) : ℂ))) := fun t z => by
    have hn : ‖(1 + (t : ℝ) / 2) • ((z ^ (k * m) : Circle) : ℂ)‖ = 1 + (t : ℝ) / 2 := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [t.2.1])]
    refine hmem _ (by rw [hn]; linarith [t.2.1]) fun h1 h2 => Circle.exp_pi_ne_one ?_
    rw [hn] at h1
    rw [show (1 + (t : ℝ) / 2) = 1 from h1, one_smul, ← zpow_mul, mul_comm m k] at h2
    exact mul_eq_right.1 (Subtype.ext h2).symm
  have hzk : Continuous fun z : Circle => ((z ^ (k * m) : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_zpow _)
  let γX : C(Circle, X) := ⟨fun z => ⟨f (z ^ m, (1 + ((0 : unitInterval) : ℝ) / 2) •
    ((z ^ (k * m) : Circle) : ℂ)), hann 0 z⟩,
    (hf.continuous.comp ((continuous_zpow m).prodMk (hzk.const_smul
      (1 + ((0 : unitInterval) : ℝ) / 2)))).subtype_mk _⟩
  have hγX : γX.Nullhomotopic := by
    obtain ⟨y, hy⟩ := hnull'.comp_right push
    refine ⟨y, ContinuousMap.Homotopic.trans ⟨?_⟩ hy⟩
    exact
      { toFun := fun x => ⟨f (x.2 ^ m, (1 + (x.1 : ℝ) / 2) • ((x.2 ^ (k * m) : Circle) : ℂ)),
          hann x.1 x.2⟩
        continuous_toFun := (hf.continuous.comp (((continuous_zpow m).comp continuous_snd).prodMk
          ((by fun_prop : Continuous fun x : unitInterval × Circle => 1 + (x.1 : ℝ) / 2).smul
            (hzk.comp continuous_snd)))).subtype_mk _
        map_zero_left := fun z => rfl
        map_one_left := fun z => Subtype.ext (by
          show f _ = Q (τ _)
          rw [hfτ, hQf]
          refine congrArg f (Prod.ext (by simp [torusCurve, boundaryMap]) ?_)
          norm_num [torusCurve, boundaryMap, Circle.norm_coe]) }
  obtain ⟨d, J, hdo, hdC, hmeet, -, hJ, hJd, hJc, O, G, hO, hG, hmid, hin⟩ :=
    exists_compressing_thickDisc hH hreg he hzero hC hγ' γX
      (fun z => congrArg f (by simp [torusCurve, collarPoint])) hγX
  have hslope : (Slope.ofRat ((k : ℚ) : OnePoint ℚ)).IsRepresentedBy (range fun z => J (z, 0)) := by
    refine (isRepresentedBy_parallel k).of_disjoint hJc (disjoint_left.2 ?_)
    rintro _ hxL ⟨z, rfl⟩
    exact hdC ((z : ℂ), 0) ⟨_, hxL, hJd z 0⟩
  have hcurve : AreAmbientIsotopic (range fun z => J (z, 0)) (range (torusCurve k 1)) := by
    obtain ⟨hn, hJs⟩ := hslope
    rw [show Slope.ofRat ((k : ℚ) : OnePoint ℚ) = Slope.ofCoprime k 1 isCoprime_one_right from by
      simp [Slope.ofRat]] at hJs
    exact Quotient.exact hJs
  -- the rim is the edge of a smooth disc
  obtain ⟨w, hw, hwN⟩ : ∃ w : ℂ, ‖w‖ < 1 ∧ d (w, 0) ≠ northPole := by
    by_cases h : d (0, 0) = northPole
    · exact ⟨1 / 2, by norm_num, fun h' => by
        have := congrArg Prod.fst (hdo.injective (h.trans h'.symm))
        norm_num at this⟩
    · exact ⟨0, by simp, h⟩
  obtain ⟨hwO, hwG⟩ := hin w hw
  set x : E3 := ofSphereThree (d (w, 0))
  have hx : toSphereThree x = d (w, 0) := toSphereThree_ofSphereThree hwN
  have hG' : ContDiffOn ℝ ∞ (G ∘ toSphereThree) (toSphereThree ⁻¹' O) :=
    contMDiffOn_iff_contDiffOn.1 (hG.comp contMDiff_toSphereThree.contMDiffOn fun _ h => h)
  have hxreg : fderiv ℝ (G ∘ toSphereThree) x ≠ 0 := fun h0 => by
    refine (hmid _ hwO hwG).2 ?_
    rw [← mfderiv_eq_fderiv, mfderiv_comp x
      (hx ▸ (hG.contMDiffAt (hO.mem_nhds hwO)).mdifferentiableAt (by simp))
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))] at h0
    let B : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) toSphereThree x
    have hBs : Surjective B :=
      LinearMap.surjective_of_injective (f := B.toLinearMap) (mfderiv_toSphereThree_injective x)
    rw [hx] at h0
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := hBs v
    exact DFunLike.congr_fun h0 u
  obtain ⟨ψ₀, -, hψ₀, hψ₀i, hψ₀m, hψ₀O⟩ := exists_immersedDisc_in_level
    (hO.preimage continuous_toSphereThree) hG' (x := x) (show toSphereThree x ∈ O from hx ▸ hwO)
    hxreg
  have hrim := isUnknotInSphere_thickDisc_rim hdo hψ₀ hψ₀i hψ₀m fun v hv => by
    obtain ⟨h1, h2⟩ := hψ₀O hv
    have h3 : G (toSphereThree (ψ₀ v)) = 0 := by
      simp only [mem_preimage, mem_singleton_iff, comp_apply, hx, hwG] at h2
      exact h2
    obtain ⟨w', hw'⟩ := (hmid _ h1 h3).1
    exact ⟨w', hw'.symm⟩
  -- which moves to the core
  have hrimJ : (fun z => d (z, 0)) '' sphere 0 1 =
      (fun y => e (y, 0)) '' range fun z => J (z, 0) := by
    rw [← range_comp, image_eq_range]
    exact congrArg range (funext fun z : Circle => (hJd z 0).symm)
  have hsec := areAmbientIsotopic_core_section hf
    ⟨fun z => ((z ^ k : Circle) : ℂ), continuous_subtype_val.comp (continuous_zpow k)⟩ fun z => (Circle.norm_coe _).le
  have hcore : tubeCore τ = range fun z : Circle => f (z, 0) :=
    congrArg range (funext fun z => hfτ (core z))
  have hlong : (fun y => e (y, 0)) '' range (torusCurve k 1) =
      range fun z : Circle => f (z, ((z ^ k : Circle) : ℂ)) := by
    rw [← range_comp]
    exact congrArg range (funext fun z => congrArg f (by simp [collarPoint, torusCurve]))
  unfold IsUnknotInSphere at hrim ⊢
  rw [hrimJ] at hrim
  refine hrim.trans ((hcurve.image_collar he).trans ?_)
  rw [hlong, hcore]
  exact hsec.symm

end Canon

end
