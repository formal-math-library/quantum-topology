/-
Common points with one label at the corners of triangles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfDegrees
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.JoinedCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.LiftMeasures
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.PointDifferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.LabelSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.RationalWindings

/-!
# Points with one label

Let two common points of a pair of families of circles have one label.  Then each periodic domain
has one point measure at both of them, so their difference has intersection number zero with the
windings that the two families have in common.  Hence some multiple of it is a combination of the
circles of both families.

## Main results

* `RefinedNotions.SignedNaturality.HasPointDifference.apply_rationalClass_eq_zero`: the difference of
  two points with one label.
* `RefinedNotions.SignedNaturality.joinedPoints_of_mem_sup`,
  `RefinedNotions.SignedNaturality.joinedPoints_of_isPureIn`,
  `RefinedNotions.SignedNaturality.joinedPoints_of_hasLabel`: corners of triangles.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy FloerTheory.AbsoluteGrading FloerTheory.TorsionNonvanishing
open FurtherProofs.FloerNaturality Bruschlinsky
open scoped Real

noncomputable section

namespace RefinedNotions.SignedNaturality

section Lifts

variable {S : Type} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Circle → S}
  {x y : SymmetricProductSpace S d}

/-- **The difference of two points on the map of a periodic lift** is the change of the values of
the lift. -/
theorem HasPointDifference.apply_comboClass {F G : CutFamily S (Fin d)}
    (hF : ∀ k, F.curve k = range (a k)) (hG : ∀ k, G.curve k = range (b k))
    (ha : ∀ k, Continuous (a k)) (hb : ∀ k, Continuous (b k)) {n m : Fin d → ℤ} {L : C(S, ℝ)}
    {B : Set S} (hL : IsPeriodicLift F G B n m L) {l : H1 S →ₗ[ℤ] ℤ}
    (h : HasPointDifference a b x y l) {q r : Fin d → S} (hq : SymmetricProductSpace.mk q = x)
    (hr : SymmetricProductSpace.mk r = y) :
    (l (angleClass (comboClass F n)) : ℝ) =
      ∑ k, liftValue F G n m L (q k) - ∑ k, liftValue F G n m L (r k) := by
  obtain ⟨s, t, s', t', hs, ht, hs', ht', h⟩ := h
  have hlift : ∀ {c : Fin d → Circle → S} {H : CutFamily S (Fin d)} {A : S → ℝ},
      (∀ k, H.curve k = range (c k)) → (∀ k, Continuous (c k)) → ContinuousOn A H.union →
      (∀ p, (A p : AddCircle (1 : ℝ)) = comboClass F n p) → ∀ k, IsCircleLift
        ((⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ : C(AddCircle (1 : ℝ), Circle)).comp
          (comboClass F n)) (c k) fun θ => 2 * π * A (c k (Circle.exp θ)) :=
    fun {c H A} hH hc hA hcl k => ⟨continuous_const.mul (hA.comp_continuous
      ((hc k).comp Circle.exp.continuous) fun θ => H.mem_union.2 ⟨k, hH k ▸ ⟨_, rfl⟩⟩), fun θ => by
        rw [ContinuousMap.comp_apply, ← hcl]
        exact (congrArg Circle.exp (by ring)).trans (AddCircle.toCircle_apply_mk _).symm⟩
  have h := h _ _ _ (hlift hF ha (continuousOn_combo_union F n) fun _ => rfl)
    (hlift hG hb (A := fun p => L p - G.combo m p)
      (L.continuous.continuousOn.sub (continuousOn_combo_union G m)) fun p => ?_)
  · have e : ∀ (A : S → ℝ) {c c' : Fin d → S}, SymmetricProductSpace.mk c =
        SymmetricProductSpace.mk c' → ∑ k, 2 * π * A (c k) = 2 * π * ∑ k, A (c' k) :=
      fun A _ _ h => by rw [← Finset.mul_sum, Joined.sum_eq_of_mk_eq A h]
    simp only [Finset.sum_sub_distrib] at h
    rw [e _ (ht.trans hr.symm), e _ (hs.trans hq.symm), e (fun p => L p - G.combo m p)
      (ht'.trans hq.symm), e (fun p => L p - G.combo m p) (hs'.trans hr.symm)] at h
    simp only [liftValue, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h ⊢
    refine mul_right_cancel₀ (b := 2 * π) (by positivity) (h.symm.trans ?_)
    ring
  · rw [AddCircle.coe_sub, ← hL.1 p, AddCircle.coe_add, add_sub_cancel_right]
    rfl

end Lifts

section Span

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S}

/-- **A winding with pairing zero** with all common windings of two systems lies in the span of both
up to a multiple. -/
theorem exists_smul_mem_sup_of_apply_eq_zero (hS : _root_.Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hc : IsAttachingFamily c z)
    {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q) (hn : Q.Nondegenerate)
    (halt : Q.IsAlt) [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)]
    (hdim : Module.finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d) {l : H1 S →ₗ[ℤ] ℤ}
    (h : ∀ L ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ c)),
      Q (rationalClass L) (rationalClass l) = 0) :
    ∃ n : ℤ, n ≠ 0 ∧
      n • l ∈ windingSpan (range (range ∘ a)) ⊔ windingSpan (range (range ∘ c)) := by
  have hmem : rationalClass l ∈ systemSpan ℚ ha ⊔ systemSpan ℚ hc := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hn (LinearMap.BilinForm.IsAlt.isRefl halt)
      (systemSpan ℚ ha ⊔ systemSpan ℚ hc)]
    refine LinearMap.BilinForm.orthogonal_le (le_inf
      ((LinearMap.BilinForm.orthogonal_le le_sup_left).trans
        (hQ.orthogonal_systemSpan hn hdim ha).le)
      ((LinearMap.BilinForm.orthogonal_le le_sup_right).trans
        (hQ.orthogonal_systemSpan hn hdim hc).le)) ?_
    exact fun x hx =>
      systemSpan_inf_le ha hS hc (W := LinearMap.ker (Q.flip (rationalClass l))) h hx
  obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨k, hk, L, hL, hLu⟩ := exists_rationalClass_eq_smul ha hu
  obtain ⟨k', hk', L', hL', hLw⟩ := exists_rationalClass_eq_smul hc hw
  have e' : (k' * k) • l = k' • L + k • L' := rationalClass_injective <| by
    rw [map_zsmul, ← e, map_add, map_zsmul, map_zsmul, hLu, hLw, smul_smul, smul_smul, mul_comm k,
      smul_add]
  exact ⟨_, mul_ne_zero hk' hk, e' ▸ Submodule.add_mem_sup (zsmul_mem hL _) (zsmul_mem hL' _)⟩

end Span

section Labels

variable {E : PointedDiagram} (hk : E.k = 1) (m : Fin E.k) {κ : H1 E.Surface} {x y : E.Generator}
  (hx : HasLabel κ E.lower E.upper (E.w m) x.1) (hy : HasLabel κ E.lower E.upper (E.w m) y.1)
include hk hx hy

/-- **Points with one label have differences with pairing zero** with the common windings. -/
theorem HasPointDifference.apply_rationalClass_eq_zero {l : H1 E.Surface →ₗ[ℤ] ℤ}
    (h : HasPointDifference E.lower E.upper x.1 y.1 l)
    {Q : LinearMap.BilinForm ℚ (H1 E.Surface →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q)
    [FiniteDimensional ℚ (H1 E.Surface →ₗ[ℤ] ℚ)]
    (hdim : Module.finrank ℚ (H1 E.Surface →ₗ[ℤ] ℚ) = 2 * E.d) {L : H1 E.Surface →ₗ[ℤ] ℤ}
    (hL : L ∈ windingSpan (range (range ∘ E.lower)) ⊓ windingSpan (range (range ∘ E.upper))) :
    Q (rationalClass L) (rationalClass l) = 0 := by
  have : CompactSpace E.Surface := E.isOfType.compactSpace
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 :=
    (by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType
  have ha := E.isCurveFamily_lower
  have hb := E.isCurveFamily_upper
  have ha' := isAttachingFamily_of_isDiagramFamily hk (Isotopy.isDiagramFamily_lower E) m
  have hb' := isAttachingFamily_of_isDiagramFamily hk (Isotopy.isDiagramFamily_upper E) m
  obtain ⟨p, rfl⟩ := exists_circleSum_eq (fun k => (ha'.1 k).isEmbedding) hL.1
  obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (hb'.1 k).isEmbedding) (neg_mem hL.2)
  obtain ⟨φ, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS
    (by have := E.d_pos; omega) ha hb x.2 (p := p) (q := q) fun u => by
      simpa [circleSum_cls] using
        LinearMap.congr_fun ((add_comm _ _).trans (eq_neg_iff_add_eq_zero.1 hq)) (cls u)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hp : HasTurns E.lower E.upper f p := (hφ f hf).1
  set P : E.Surface → ℤ := fun w => f w - f (E.w m) with hPdef
  have hP := E.isPeriodicDomain_sub_const hf (c := f (E.w m)) fun i => by
    rw [show i = m from Fin.ext (by omega)]
  -- the index of the domain at a point with the label
  have hind : ∀ w : E.Generator, HasLabel κ E.lower E.upper (E.w m) w.1 →
      periodicIndex E P w = circleSum E.lower ha.continuous p κ := fun w hw => by
    obtain ⟨ψ, c, hg⟩ : ∃ (ψ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper))
        w.1 w.1) (c : ℤ), IsDomain (range ∘ E.lower) (range ∘ E.upper) ψ fun q => P q + c := by
      rcases (show 2 ≤ E.d ∨ E.d = 1 by have := E.d_pos; omega) with h2 | h1
      · obtain ⟨ψ, hψ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain h2 w hP
        exact ⟨ψ, 0, by simpa using hψ⟩
      · exact PointedDiagram.exists_isDomain_add_of_isPeriodicDomain h1 w.2 hP
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb E.crosses ψ
    have h₁ := hw ψ μ _ p ha.continuous hμ hg fun k t ht => by
      have := (hp k t ht).add (hasJump_const (c := E.lower k) (θ := t) (c - f (E.w m)))
      rw [add_zero] at this
      convert this using 1
      funext w
      simp only [hPdef, Pi.add_apply]
      ring
    rw [← maslov_sub_two_mul_eq_periodicIndex hk w hμ hg, ← h₁]
    simp [hPdef]
  have hmeas : pointMeasure (range ∘ E.lower) (range ∘ E.upper) P x.1 =
      pointMeasure (range ∘ E.lower) (range ∘ E.upper) P y.1 := by
    have := (hind x hx).trans (hind y hy).symm
    simp only [periodicIndex] at this
    linarith
  -- the map of a lift
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha'.1 ha'.2.1
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hb'.1 hb'.2.1
  have hFu : F.union = Manifold3.circleSet E.lower := by
    simp only [Manifold3.circleSet, CutFamily.union, hF]
  have hGu : G.union = Manifold3.circleSet E.upper := by
    simp only [Manifold3.circleSet, CutFamily.union, hG]
  obtain ⟨n, n', Λ, hΛ, hv⟩ := exists_periodicLift_of_isPeriodicDomain (F := F) (G := G)
    (b := range E.w) (φ := P) (by
      rintro _ ⟨i, rfl⟩
      rw [hFu, hGu]
      exact E.w_notMem i) (by rwa [hFu, hGu]) fun p hp => by
      rw [hFu, hGu] at hp ⊢
      exact MOV.exists_isCrossingChart_of_crosses ha hb E.crosses hp
  obtain ⟨r, hr, hrx⟩ := x.2.1
  obtain ⟨s, hs, hsy⟩ := y.2.1
  have hl := h.apply_comboClass hF hG ha.continuous hb.continuous hΛ hrx hsy
  have e₁ := pointMeasure_eq_sum_liftValue hF hG hΛ hv hP x hr hrx
  have e₂ := pointMeasure_eq_sum_liftValue hF hG hΛ hv hP y hs hsy
  have h0 : l (angleClass (comboClass F n)) = 0 := by
    have : (l (angleClass (comboClass F n)) : ℝ) = 0 := by
      rw [hmeas] at e₁
      linarith
    exact_mod_cast this
  have hev := LinearMap.congr_fun (eval_comboClass (k := f (E.w m)) hS ha' hb E.crosses hFu hGu
    (fun w hw => hf.eventually_eq ha hb hw) (fun w hw => by
      rw [hv w hw, hPdef]
      push_cast
      rfl) hp hQ hdim) (rationalClass l)
  have e : rationalClass (circleSum E.lower ha.continuous p) =
      ∑ k, (p k : ℚ) • circleClass ℚ (circleMap (ha'.1 k)) := by
    ext u
    simp [rationalClass, circleSum, LinearMap.sum_apply]
  rw [e, ← hev, evalClass_apply]
  exact (congrArg (Int.cast : ℤ → ℚ) h0).trans Int.cast_zero

end Labels

/-- **Whole turns along the first family** change the difference of two points. -/
theorem HasPointDifference.add_circleSum {S : Type} [TopologicalSpace S] {d : ℕ}
    {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d} {l : H1 S →ₗ[ℤ] ℤ}
    (h : HasPointDifference a b x y l) (ha : ∀ k, Continuous (a k)) (n : Fin d → ℤ) :
    HasPointDifference a b x y (l + circleSum a ha n) := by
  obtain ⟨s, t, s', t', hs, ht, hs', ht', h⟩ := h
  refine ⟨s, fun k => t k + n k * (2 * π), s', t', hs, ?_, hs', ht', fun g A B hA hB => ?_⟩
  · simpa only [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one] using ht
  have h := h g A B hA hB
  simp only [Finset.sum_sub_distrib, sum_lift_add_turns ha hA] at h ⊢
  rw [LinearMap.add_apply]
  push_cast
  linarith

section Corners

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N} {κ : H1 D.Surface}
  {x x' : D.Generator i j} {y y' : D.Generator j l} {v v' : D.Generator i l}

/-- Last corners of two triangles are joined by a disc when the other corners are and the turns
along the second family come from the two others. -/
theorem joinedPoints_of_mem_sup (m : Fin D.k)
    (h : ∀ n, HasPointDifference (D.curve i) (D.curve l) v.1 v'.1
      (circleSum (D.curve j) (D.isCurveFamily_curve j).continuous n) →
        circleSum (D.curve j) (D.isCurveFamily_curve j).continuous n ∈
          familySpan D i ⊔ familySpan D l)
    (hx : joinedPoints (D.curve i) (D.curve j) x x')
    (hy : joinedPoints (D.curve j) (D.curve l) y y') (ψ : D.TriClass x y v)
    (ψ' : D.TriClass x' y' v') : joinedPoints (D.curve i) (D.curve l) v v' := by
  obtain ⟨α⟩ := hx
  obtain ⟨β⟩ := hy
  have hi := D.isCurveFamily_curve i
  have he := fun a k => (D.curve_isSmoothEmbedding a k).isEmbedding
  obtain ⟨n, hn⟩ := exists_hasPointDifference hi (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    ψ (spliceFirst α (spliceSecond β ψ'))
  obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 (h n hn)
  obtain ⟨p, hp⟩ := exists_circleSum_eq (he i) (neg_mem hu)
  have hd : 2 ≤ D.d ∨ (D.d = 1 ∧ D.genus ≤ 1) := by
    have := D.d_add_one
    have := D.d_pos
    have := m.pos
    omega
  obtain ⟨φ⟩ := (hn.add_circleSum hi.continuous p).nonempty_whitneyClass D.isOfType hd hi
    (D.isCurveFamily_curve l) (he l) (by rwa [hp, ← e, add_neg_cancel_comm])
  exact ⟨φ⟩

/-- **Last corners with one label** of two triangles are joined by a disc when the other corners are
and a winding of the second family lies in the span of the other two as soon as a multiple does. -/
theorem joinedPoints_of_isPureIn (hk : D.k = 1) (hil : i ≠ l)
    (hspan : IsPureIn ((familySpan D i ⊔ familySpan D l).submoduleOf (familySpan D j)))
    (hx : joinedPoints (D.curve i) (D.curve j) x x')
    (hy : joinedPoints (D.curve j) (D.curve l) y y')
    (hv : v ∈ labelGenerators D m κ i l) (hv' : v' ∈ labelGenerators D m κ i l)
    (ψ : D.TriClass x y v) (ψ' : D.TriClass x' y' v') :
    joinedPoints (D.curve i) (D.curve l) v v' := by
  refine joinedPoints_of_mem_sup m (fun n h => ?_) hx hy ψ ψ'
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 :=
    (by have := D.d_add_one; omega : D.genus = D.d) ▸ D.isOfType
  have ha := isAttachingFamily_of_isDiagramFamily (D := D.pair i l hil) hk
    (Isotopy.isDiagramFamily_lower _) m
  have hc := isAttachingFamily_of_isDiagramFamily (D := D.pair i l hil) hk
    (Isotopy.isDiagramFamily_upper _) m
  obtain ⟨Q, hQ, halt, hn, hfin, hdim⟩ := exists_intersectionForm_of_system ℚ hS ha
  obtain ⟨k, hk', h'⟩ := exists_smul_mem_sup_of_apply_eq_zero hS ha hc hQ hn halt hdim fun L hL =>
    HasPointDifference.apply_rationalClass_eq_zero (E := D.pair i l hil) hk m hv hv' h hQ hdim hL
  exact hspan ⟨_, circleSum_mem_windingSpan
    (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding) n⟩ k hk' h'

/-- **Last corners with one label** of two triangles are joined by a disc when the other corners are
and the windings of the second family that both other families span lie in the third one. -/
theorem joinedPoints_of_hasLabel (hk : D.k = 1) (hil : i ≠ l)
    (hspan : familySpan D j ⊓ (familySpan D i ⊔ familySpan D l) ≤ familySpan D l)
    (hx : joinedPoints (D.curve i) (D.curve j) x x')
    (hy : joinedPoints (D.curve j) (D.curve l) y y')
    (hv : v ∈ labelGenerators D m κ i l) (hv' : v' ∈ labelGenerators D m κ i l)
    (ψ : D.TriClass x y v) (ψ' : D.TriClass x' y' v') :
    joinedPoints (D.curve i) (D.curve l) v v' := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 :=
    (by have := D.d_add_one; omega : D.genus = D.d) ▸ D.isOfType
  exact joinedPoints_of_isPureIn hk hil (fun L n hn h => Submodule.mem_sup_right
    (mem_windingSpan_of_smul hS (isAttachingFamily_of_isDiagramFamily (D := D.pair i l hil) hk
      (Isotopy.isDiagramFamily_upper _) m) hn (hspan ⟨zsmul_mem L.2 n, h⟩))) hx hy hv hv' ψ ψ'

end Corners

end RefinedNotions.SignedNaturality
