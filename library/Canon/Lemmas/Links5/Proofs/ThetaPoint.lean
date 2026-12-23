/-
The tops of a frame of the surgery triangle are the points `Θ` of its families.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.DualMaps
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCoarse
import Canon.Lemmas.FloerAnalysis.SURG.TriangleThin
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTopThird
import Canon.Published5.ThetaPoint

/-!
# The points `Θ` of the surgery triangle

In a frame of the surgery triangle two of the three upper families are, in every tunnel, graphs
whose difference is a sine wave, and their circles on the torus have one common point.  The first
graph is crossed positively where the second one rises through it.  As the core of a tunnel does
not separate the surface, some map to the circle turns once round it, so a translate has only one
direction and the crossing only one sign.  Hence each pair of families has one point `Θ`, the tuple
of `FloerAnalysis.Surgery.TriangleFrame.topFirst`, `topSecond` or `topThird`.

## Main results

* `Links5.isThetaPoint_snoc_iff`: the point `Θ` of two families of a frame.
* `Links5.isThetaPoint_topFirst_iff`, `Links5.isThetaPoint_topSecond_iff`,
  `Links5.isThetaPoint_topThird_iff`: for the three pairs it is the top.
-/

open scoped Manifold ContDiff Real unitInterval ComplexConjugate
open Set Function Filter HeegaardFloer Manifold FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)
open Published5 (IsParallelOff HasTranslateSign IsThetaPoint)

noncomputable section

namespace Links5

section Band

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S} {h₁ h₂ : ℝ → ℝ}

/-- Graphs in a band are simple closed curves. -/
theorem injective_graphCircle (hG : IsBand G) (hp : Periodic h₁ (2 * π)) (hs : ∀ s, |h₁ s| < 1) :
    Injective (graphCircle G h₁) := by
  intro u v h
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
  simp only [graphCircle, circleDescent_exp (hG.periodic_graph hp)] at h
  obtain ⟨-, k, hk⟩ := hG.injective _ _ (hs θ) (hs φ) h
  exact Circle.exp_eq_exp.2 ⟨k, by simp only at hk; linarith⟩

/-- Two graphs in a band whose difference is a sine wave meet in two points. -/
theorem graphCircle_inter (hG : IsBand G) (hp₁ : Periodic h₁ (2 * π)) (hp₂ : Periodic h₂ (2 * π))
    (hs₁ : ∀ s, |h₁ s| < 1) (hs₂ : ∀ s, |h₂ s| < 1) {K c : ℝ} (hK : K ≠ 0)
    (hd : ∀ s, h₂ s - h₁ s = K * Real.sin (s - c)) :
    range (graphCircle G h₁) ∩ range (graphCircle G h₂) =
      {G (c, h₁ c), G (c + π, h₁ (c + π))} := by
  have hP := hG.periodic_graph hp₁
  rw [range_graphCircle hP, range_graphCircle (hG.periodic_graph hp₂)]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨s, rfl⟩, r, hr⟩
    obtain ⟨he, k, hk⟩ := hG.injective _ _ (hs₂ r) (hs₁ s) hr
    obtain rfl : r = s + k * (2 * π) := by simp only at hk; linarith
    simp only [(hp₂.int_mul k) s] at he
    have h0 : Real.sin (s - c) = 0 :=
      (mul_eq_zero.1 ((hd s).symm.trans (sub_eq_zero.2 he))).resolve_left hK
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
    rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
    · left
      rw [show s = c + l * (2 * π) by push_cast at hm; linarith]
      exact (hP.int_mul l) c
    · right
      rw [mem_singleton_iff, show s = c + π + l * (2 * π) by push_cast at hm; linarith]
      exact (hP.int_mul l) (c + π)
  · have h0 : ∀ s, Real.sin (s - c) = 0 → h₂ s = h₁ s := fun s hs =>
      sub_eq_zero.1 ((hd s).trans (by rw [hs, mul_zero]))
    rintro _ (rfl | rfl)
    · exact ⟨⟨c, rfl⟩, c, by simp only [h0 c (by simp)]⟩
    · exact ⟨⟨c + π, rfl⟩, c + π, by simp only [h0 (c + π) (by simp)]⟩

/-- Two thin graphs in a band are homotopic off a set outside the inner part of the band. -/
theorem isParallelOff_graph (hG : IsBand G) (hp₁ : Periodic h₁ (2 * π))
    (hp₂ : Periodic h₂ (2 * π)) (hc₁ : Continuous h₁) (hc₂ : Continuous h₂) {r : ℝ}
    (hs₁ : ∀ s, |h₁ s| < r) (hs₂ : ∀ s, |h₂ s| < r) {z : Set S}
    (hz : ∀ p : ℝ × ℝ, |p.2| < r → G p ∉ z) :
    IsParallelOff z (graphCircle G h₁) (graphCircle G h₂) := by
  have hper : ∀ v : I, Periodic (fun s => G (s, (1 - v) * h₁ s + v * h₂ s)) (2 * π) := fun v =>
    hG.periodic_graph fun s => by simp only [hp₁ s, hp₂ s]
  refine ⟨fun p => circleDescent (fun s => G (s, (1 - p.1) * h₁ s + p.1 * h₂ s)) p.2, ?_,
    fun u => ⟨by simp [graphCircle], by simp [graphCircle]⟩, fun p => ?_⟩
  · refine (IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).isQuotientMap |>.continuous_iff.2 ?_
    have hc : Continuous fun p : I × ℝ => G (p.2, (1 - p.1) * h₁ p.2 + p.1 * h₂ p.2) :=
      hG.contMDiff.continuous.comp (by fun_prop)
    exact hc.congr fun p => (circleDescent_exp (hper p.1) p.2).symm
  · refine hz _ ?_
    have h := convex_ball (0 : ℝ) r (mem_ball_zero_iff.2 (hs₁ (Complex.arg p.2)))
      (mem_ball_zero_iff.2 (hs₂ (Complex.arg p.2))) (sub_nonneg.2 p.1.2.2) p.1.2.1
      (sub_add_cancel _ _)
    exact mem_ball_zero_iff.1 h

/-- In a positive band the second of two graphs crosses the first with the sign of the difference
of their slopes. -/
theorem crossingSign_graph [RiemannSurface S] (hG : IsBand G)
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((1 : ℝ), (0 : ℝ)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((0 : ℝ), (1 : ℝ))))
    (hp₁ : Periodic h₁ (2 * π)) (hp₂ : Periodic h₂ (2 * π)) (hc₁ : ContDiff ℝ ∞ h₁)
    (hc₂ : ContDiff ℝ ∞ h₂) {φ : ℝ} (he : h₂ φ = h₁ φ) (hs : |h₁ φ| < 1) :
    crossingSign (graphCircle G h₁) (graphCircle G h₂) (Circle.exp φ) (Circle.exp φ) =
      SignType.sign (deriv h₂ φ - deriv h₁ φ) := by
  have hv : ∀ {h : ℝ → ℝ}, Periodic h (2 * π) → ContDiff ℝ ∞ h →
      velocity (graphCircle G h) (Circle.exp φ) = bandDeriv G (φ, h φ) (1, deriv h φ) :=
    fun {h} hp hc => by
      have hcomp : ∀ θ, graphCircle G h (Circle.exp θ) = G (θ, h θ) := fun θ =>
        circleDescent_exp (hG.periodic_graph hp) θ
      refine TriangleFrame.velocity_eq_bandDeriv (q := fun θ => (θ, h θ)) ?_
        (hG.contMDiff.mdifferentiableAt (by simp)) ((hasDerivAt_id φ).prodMk
          (hc.differentiable (by simp) φ).hasDerivAt) hcomp
      simp only [hcomp]
      exact (hG.contMDiff.comp (contDiff_id.prodMk hc).contMDiff).of_le (by simp)
  have hp : 0 < signedArea (bandDeriv G (φ, h₁ φ) (1, 0)) (bandDeriv G (φ, h₁ φ) (0, 1)) :=
    hpos (φ, h₁ φ) hs
  rw [crossingSign, hv hp₁ hc₁, hv hp₂ hc₂, he, im_conj_mul_eq_signedArea, Isotopy.signedArea_map,
    one_mul, mul_one, sign_mul, sign_pos hp, mul_one]

/-- Of two thin graphs in a positive band whose difference is a positive sine wave the second
crosses the first positively where it rises through it, and negatively at the opposite angle. -/
theorem exists_hasTranslateSign_graph [RiemannSurface S] (hG : IsBand G)
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((1 : ℝ), (0 : ℝ)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((0 : ℝ), (1 : ℝ))))
    (hp₁ : Periodic h₁ (2 * π)) (hp₂ : Periodic h₂ (2 * π)) (hc₁ : ContDiff ℝ ∞ h₁)
    (hc₂ : ContDiff ℝ ∞ h₂) {r : ℝ} (hr : r ≤ 1) (hs₁ : ∀ s, |h₁ s| < r) (hs₂ : ∀ s, |h₂ s| < r)
    {z : Set S} (hz : ∀ p : ℝ × ℝ, |p.2| < r → G p ∉ z) {K c : ℝ} (hK : 0 < K)
    (hd : ∀ s, h₂ s - h₁ s = K * Real.sin (s - c)) :
    range (graphCircle G h₁) ∩ range (graphCircle G h₂) =
        {G (c, h₁ c), G (c + π, h₁ (c + π))} ∧
      HasTranslateSign z (graphCircle G h₁) (graphCircle G h₂) (G (c, h₁ c)) 1 ∧
      HasTranslateSign z (graphCircle G h₁) (graphCircle G h₂) (G (c + π, h₁ (c + π))) (-1) := by
  have hpar := isParallelOff_graph hG hp₁ hp₂ hc₁.continuous hc₂.continuous hs₁ hs₂ hz
  have key : ∀ φ, Real.sin (φ - c) = 0 →
      HasTranslateSign z (graphCircle G h₁) (graphCircle G h₂) (G (φ, h₁ φ))
        (SignType.sign (Real.cos (φ - c)) : ℤ) := fun φ hφ => by
    have he : h₂ φ = h₁ φ := sub_eq_zero.1 ((hd φ).trans (by rw [hφ, mul_zero]))
    have hder : deriv h₂ φ - deriv h₁ φ = K * Real.cos (φ - c) := by
      rw [← deriv_fun_sub (hc₂.differentiable (by simp) φ) (hc₁.differentiable (by simp) φ),
        funext hd, deriv_const_mul_field, deriv_comp_sub_const (f := Real.sin), Real.deriv_sin]
    refine ⟨Circle.exp φ, Circle.exp φ, circleDescent_exp (hG.periodic_graph hp₁) φ, ?_,
      Or.inl ⟨hpar, ?_⟩⟩
    · rw [← he]
      exact circleDescent_exp (hG.periodic_graph hp₂) φ
    · rw [crossingSign_graph hG hpos hp₁ hp₂ hc₁ hc₂ he ((hs₁ φ).trans_le hr), hder, sign_mul,
        sign_pos hK, one_mul]
  refine ⟨graphCircle_inter hG hp₁ hp₂ (fun s => (hs₁ s).trans_le hr) (fun s => (hs₂ s).trans_le hr)
    hK.ne' hd, ?_, ?_⟩
  · simpa using key c (by simp)
  · simpa using key (c + π) (by simp)

end Band

section Uniqueness

variable {S : Type*} [TopologicalSpace S] {z : Set S} {γ γ' : Circle → S}

/-- A circle round which some map to the circle turns is not parallel to a circle in both
directions. -/
theorem not_isParallelOff_inv (hγ : Continuous γ) {u : C(S, Circle)}
    (hu : Circle.degree (u.comp ⟨γ, hγ⟩) ≠ 0) (h : IsParallelOff z γ γ') :
    ¬ IsParallelOff z γ (γ' ∘ Inv.inv) := by
  rintro ⟨F', hF', h', -⟩
  obtain ⟨F, hF, h, -⟩ := h
  have hγ' : Continuous γ' :=
    (hF.comp (Continuous.prodMk_right (1 : I))).congr fun v => (h v).2
  have e : Circle.degree (u.comp ⟨γ, hγ⟩) = Circle.degree (u.comp ⟨γ', hγ'⟩) :=
    Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => u (F p), u.continuous.comp hF⟩,
      fun v => congrArg u (h v).1, fun v => congrArg u (h v).2⟩⟩
  have e' : Circle.degree (u.comp ⟨γ, hγ⟩) = Circle.degree ((u.comp ⟨γ', hγ'⟩).comp
      ⟨fun v : Circle => v⁻¹, continuous_inv⟩) :=
    Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => u (F' p), u.continuous.comp hF'⟩,
      fun v => congrArg u (h' v).1, fun v => congrArg u (h' v).2⟩⟩
  have hinv : Circle.degree (⟨fun v : Circle => v⁻¹, continuous_inv⟩ : C(Circle, Circle)) = -1 := by
    rw [← Circle.degree_zpow (-1)]
    exact congrArg Circle.degree (ContinuousMap.ext fun v => (zpow_neg_one v).symm)
  rw [Circle.degree_comp, hinv, ← e] at e'
  omega

/-- The sign of a crossing with a translate is unique when some map to the circle turns round the
circle. -/
theorem hasTranslateSign_unique [ChartedSpace ℂ S] (hγ : Continuous γ) {u : C(S, Circle)}
    (hu : Circle.degree (u.comp ⟨γ, hγ⟩) ≠ 0) (hi : Injective γ) (hi' : Injective γ') {p : S}
    {ε ε' : ℤ} (h : HasTranslateSign z γ γ' p ε) (h' : HasTranslateSign z γ γ' p ε') : ε = ε' := by
  obtain ⟨s, t, rfl, ht, h⟩ := h
  obtain ⟨s', t', hs', ht', h'⟩ := h'
  obtain rfl := hi hs'
  obtain rfl := hi' (ht'.trans ht.symm)
  rcases h with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases h' with ⟨h', e'⟩ | ⟨h', e'⟩
  · exact e.symm.trans e'
  · exact absurd h' (not_isParallelOff_inv hγ hu h)
  · exact absurd h (not_isParallelOff_inv hγ hu h')
  · exact neg_injective (e.symm.trans e')

end Uniqueness

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  (F : TriangleFrame S t)

/-- The cores of the tunnels and the meridian do not separate the surface. -/
theorem isPreconnected_compl_meridianSystem :
    IsPreconnected (Manifold3.circleSet F.meridianSystem)ᶜ := by
  have hβ := F.isCurveFamily_meridianSystem
  refine F.isPreconnected_coarse.subset_closure ?_ ?_
  · rw [F.circleSet_coarseSystem]
    exact compl_subset_compl.2 subset_union_left
  · rw [F.circleSet_coarseSystem, compl_union]
    exact fun x _ => ((dense_compl_iUnion_range hβ).inter_of_isOpen_left
      (dense_compl_iUnion_range F.isCurveFamily_coreLongitude)
      (isClosed_iUnion_of_finite hβ.isClosed_range).isOpen_compl) x

/-- Some map to the circle turns once round a thin graph in a tunnel. -/
theorem exists_degree_graphCircle_eq_one [CompactSpace S] (i : Fin t) {h : ℝ → ℝ}
    (hp : Periodic h (2 * π)) (hc : Continuous h) (hs : ∀ s, |h s| < 1) :
    ∃ (hγ : Continuous (graphCircle (F.band i) h)) (u : C(S, Circle)),
      Circle.degree (u.comp ⟨_, hγ⟩) = 1 := by
  have hS : IsPreconnected (univ : Set S) :=
    (isPreconnected_compl_meridianSystem F).subset_closure (subset_univ _)
      fun x _ => (dense_compl_iUnion_range F.isCurveFamily_meridianSystem) x
  have : ConnectedSpace S := { isPreconnected_univ := hS, toNonempty := ⟨F.base⟩ }
  obtain ⟨U, hU⟩ := MinusParity.Target.exists_dual_circleMaps
    F.isSmoothEmbedding_meridianSystem F.disjoint_meridianSystem
    (isPreconnected_compl_meridianSystem F)
  obtain ⟨H, hH, hH', -⟩ := isParallelOff_graph (F.isBand i) (h₁ := 0) (fun _ => rfl) hp
    continuous_zero hc (fun _ => by simp) hs (z := ∅) fun _ _ => notMem_empty _
  have h0 := hU i.castSucc i.castSucc
  rw [if_pos rfl] at h0
  refine ⟨(hH.comp (Continuous.prodMk_right (1 : I))).congr fun v => (hH' v).2, U i.castSucc,
    (Circle.degree_eq_of_homotopic (ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => U i.castSucc (H p),
      (U i.castSucc).continuous.comp hH⟩, fun v => ?_, fun v =>
        congrArg (U i.castSucc) (hH' v).2⟩⟩)).trans h0⟩
  simp [TriangleFrame.meridianSystem, (hH' v).1]

/-- **The point `Θ` of two families of a frame.**  If in every tunnel the difference of two thin
graphs is a positive sine wave and the two circles on the torus have one common point, the point `Θ`
is the tuple of the points at which the second graph rises through the first and this common
point. -/
theorem isThetaPoint_snoc_iff [CompactSpace S] {h₁ h₂ : ℝ → ℝ} (hp₁ : Periodic h₁ (2 * π))
    (hp₂ : Periodic h₂ (2 * π)) (hc₁ : ContDiff ℝ ∞ h₁) (hc₂ : ContDiff ℝ ∞ h₂)
    (hs₁ : ∀ s, |h₁ s| < 1 / 2) (hs₂ : ∀ s, |h₂ s| < 1 / 2) {K c : ℝ} (hK : 0 < K)
    (hd : ∀ s, h₂ s - h₁ s = K * Real.sin (s - c)) {γ₁ γ₂ : Circle → S} {P : S}
    (hP : range γ₁ ∩ range γ₂ = {P}) {x : SymmetricProductSpace S (t + 1)} :
    IsThetaPoint {F.base}
        (Fin.snoc (α := fun _ => Circle → S) (fun i => graphCircle (F.band i) h₁) γ₁)
        (Fin.snoc (α := fun _ => Circle → S) (fun i => graphCircle (F.band i) h₂) γ₂) x ↔
      x = SymmetricProductSpace.mk
        (Fin.snoc (α := fun _ => S) (fun i => F.band i (c, h₁ c)) P) := by
  have hbase : ∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → F.band i p ∉ ({F.base} : Set S) :=
    fun i p hp e => F.base_outside (Or.inl (mem_iUnion.2 ⟨i, p, hp, e⟩))
  have key := fun i => exists_hasTranslateSign_graph (F.isBand i) (F.band_pos i) hp₁ hp₂ hc₁ hc₂
    (by norm_num) hs₁ hs₂ (hbase i) hK hd
  have hsign : ∀ i {p ε ε'}, HasTranslateSign {F.base} (graphCircle (F.band i) h₁)
      (graphCircle (F.band i) h₂) p ε → HasTranslateSign {F.base} (graphCircle (F.band i) h₁)
        (graphCircle (F.band i) h₂) p ε' → ε = ε' := fun i {_ _ _} => by
    obtain ⟨hγ, u, hu⟩ := exists_degree_graphCircle_eq_one F i hp₁ hc₁.continuous fun s =>
      (hs₁ s).trans (by norm_num)
    exact hasTranslateSign_unique hγ (by rw [hu]; exact one_ne_zero)
      (injective_graphCircle (F.isBand i) hp₁ fun s => (hs₁ s).trans (by norm_num))
      (injective_graphCircle (F.isBand i) hp₂ fun s => (hs₂ s).trans (by norm_num))
  constructor
  · rintro ⟨p, rfl, hp⟩
    refine congrArg _ (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last =>
      have h := hp (Fin.last t)
      simp only [Fin.snoc_last] at h ⊢
      rw [hP] at h
      have : p (Fin.last t) ∈ ({P} : Set S) := by
        rcases h with h | ⟨q, h, -⟩ <;> rw [h] <;> simp
      exact this
    | cast i =>
      have h := hp i.castSucc
      simp only [Fin.snoc_castSucc] at h ⊢
      obtain ⟨hinter, hA, -⟩ := key i
      have hmem : F.band i (c, h₁ c) ∈
          ({F.band i (c, h₁ c), F.band i (c + π, h₁ (c + π))} : Set S) := mem_insert _ _
      rw [← hinter] at hmem
      rcases h with h | ⟨q, h, -, hq⟩ <;> rw [h] at hmem
      · exact hmem.symm
      · rcases hmem with e | e
        · exact e.symm
        · rw [← e] at hq
          exact absurd (hsign i hA hq) (by norm_num)
  · rintro rfl
    refine ⟨_, rfl, Fin.lastCases ?_ fun i => ?_⟩
    · simp only [Fin.snoc_last]
      exact Or.inl hP
    · simp only [Fin.snoc_castSucc]
      exact Or.inr ⟨_, key i⟩

variable {F} {ε : ℝ} {x : SymmetricProductSpace S (t + 1)}

omit [RiemannSurface S] in
/-- If two families meet in the tunnels and in one more point, which is on their circles on the
torus, these have no other point in common. -/
theorem inter_last_eq {b c : Fin (t + 1) → Circle → S} {P : S}
    (hb : range (b (Fin.last t)) ⊆ F.torus '' cross F.radius)
    (h : ∀ {p}, p ∈ Manifold3.circleSet b ∩ Manifold3.circleSet c →
      (∃ i, ∃ q : ℝ × ℝ, |q.2| < 1 ∧ p = F.band i q) ∨ p = P)
    (hP : P ∈ range (b (Fin.last t)) ∩ range (c (Fin.last t))) :
    range (b (Fin.last t)) ∩ range (c (Fin.last t)) = {P} := by
  refine Subset.antisymm (fun p hp => ?_) (singleton_subset_iff.2 hP)
  rcases h ⟨mem_iUnion.2 ⟨_, hp.1⟩, mem_iUnion.2 ⟨_, hp.2⟩⟩ with ⟨i, q, hq, rfl⟩ | h
  · obtain ⟨y, hy, e⟩ := hb hp.1
    exact absurd e.symm (F.band_ne_torus i q hq y hy)
  · exact h

omit [RiemannSurface S] in
/-- The graphs of the middle and of the third family are thin. -/
theorem abs_mul_sin_lt {K : ℝ} (hK : 0 < K) (hK' : K < 1 / 2) (s : ℝ) :
    |K * Real.sin s| < 1 / 2 := by
  rw [abs_mul, abs_of_pos hK]
  nlinarith [Real.abs_sin_le_one s, abs_nonneg (Real.sin s)]

/-- **The first top is the point `Θ`** of the meridian family and the middle family. -/
theorem isThetaPoint_topFirst_iff [CompactSpace S] (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hr : ε ≤ F.radius) :
    IsThetaPoint {F.base} F.meridianSystem (F.middleSystem hε (by linarith)) x ↔
      x = F.topFirst ε := by
  have hi := inter_last_eq (F := F) (b := F.meridianSystem) (c := F.middleSystem hε (by linarith))
    (P := F.torus (0, 3 / 10 * ε)) ?_ (fun {p} hp => ?_) ⟨?_, (F.torus_mem_middle hε _).1⟩
  · simp only [TriangleFrame.meridianSystem, TriangleFrame.middleSystem, Fin.snoc_last] at hi
    exact isThetaPoint_snoc_iff F (h₁ := 0) (h₂ := fun s => ε * Real.sin s) (c := 0) (fun _ => rfl)
      (fun s => by simp) contDiff_const (by fun_prop) (fun _ => by simp) (abs_mul_sin_lt hε hε') hε
      (fun s => by simp) hi
  · rw [TriangleFrame.meridianSystem, Fin.snoc_last, F.range_meridian]
    exact (F.range_torus_subset hε (by linarith) hr).1
  · exact (F.mem_meridian_middle hε hε' hr hp).imp_left fun ⟨i, s, _, e⟩ => ⟨i, _, by simp, e⟩
  · rw [TriangleFrame.meridianSystem, Fin.snoc_last, F.range_meridian]
    exact ⟨_, rfl⟩

/-- The graphs of the third family are periodic. -/
theorem periodic_longitudeGraph :
    Periodic (fun s => 2 * ε * Real.sin (s - π / 3)) (2 * π) := fun s => by
  simp only
  rw [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi]

/-- **The second top is the point `Θ`** of the middle family and the third family. -/
theorem isThetaPoint_topSecond_iff [CompactSpace S] (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hr : ε ≤ F.radius) :
    IsThetaPoint {F.base} (F.middleSystem hε (by linarith)) (F.longitudeSystem ε) x ↔
      x = F.topSecond ε := by
  have hs := abs_mul_sin_lt hε (by linarith)
  have hi := inter_last_eq (F := F) (b := F.middleSystem hε (by linarith))
    (c := F.longitudeSystem ε) (P := F.torus (3 / 10 * ε, 0)) ?_ (fun {p} hp => ?_)
    ⟨(F.torus_mem_middle hε _).2, ?_⟩
  · simp only [TriangleFrame.middleSystem, TriangleFrame.longitudeSystem, Fin.snoc_last] at hi
    refine (isThetaPoint_snoc_iff F (h₁ := fun s => ε * Real.sin s)
      (h₂ := fun s => 2 * ε * Real.sin (s - π / 3)) (c := π / 2) (K := √3 * ε) (fun s => by simp)
      periodic_longitudeGraph (by fun_prop) (by fun_prop) hs
      (fun s => abs_mul_sin_lt (by linarith) (by linarith) (s - π / 3)) (by positivity)
      (fun s => ?_) hi).trans ?_
    · rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_sub_pi_div_two]
      ring
    · simp [TriangleFrame.topSecond]
  · rw [TriangleFrame.middleSystem, Fin.snoc_last]
    exact range_subset_iff.2 fun v => ⟨_, diagonalHeight_mem_cross _ _ hε _ (by norm_num)
      (by norm_num) hr (Complex.arg v / (2 * π)), rfl⟩
  · exact (F.mem_middle_longitude hε (by linarith) hr hp).imp_left fun ⟨i, s, _, e⟩ =>
      ⟨i, _, (hs s).trans (by norm_num), e⟩
  · rw [TriangleFrame.longitudeSystem, Fin.snoc_last, F.range_longitude]
    exact ⟨_, rfl⟩

/-- **The third top is the point `Θ`** of the meridian family and the third family. -/
theorem isThetaPoint_topThird_iff [CompactSpace S] (hε : 0 < ε) (hε' : ε < 1 / 4) :
    IsThetaPoint {F.base} F.meridianSystem (F.longitudeSystem ε) x ↔ x = F.topThird := by
  have hi := inter_last_eq (F := F) (b := F.meridianSystem) (c := F.longitudeSystem ε)
    (P := F.torus (0, 0)) ?_ (fun {p} hp => ?_) ⟨?_, ?_⟩
  · simp only [TriangleFrame.meridianSystem, TriangleFrame.longitudeSystem, Fin.snoc_last] at hi
    exact isThetaPoint_snoc_iff F (h₁ := 0) (h₂ := fun s => 2 * ε * Real.sin (s - π / 3))
      (c := π / 3) (fun _ => rfl) periodic_longitudeGraph contDiff_const (by fun_prop)
      (fun _ => by simp) (fun s => abs_mul_sin_lt (by linarith) (by linarith) (s - π / 3))
      (by linarith : 0 < 2 * ε) (fun s => by simp) hi
  · rw [TriangleFrame.meridianSystem, Fin.snoc_last, F.range_meridian]
    exact range_subset_iff.2 fun v => ⟨_, F.meridian_mem_cross v, rfl⟩
  · exact (F.mem_meridian_longitude hp hε (by linarith)).imp_left fun ⟨i, s, _, e⟩ =>
      ⟨i, _, by simp, e⟩
  · rw [TriangleFrame.meridianSystem, Fin.snoc_last, F.range_meridian]
    exact ⟨_, rfl⟩
  · rw [TriangleFrame.longitudeSystem, Fin.snoc_last, F.range_longitude]
    exact ⟨_, rfl⟩

end Frame

end Links5

end
