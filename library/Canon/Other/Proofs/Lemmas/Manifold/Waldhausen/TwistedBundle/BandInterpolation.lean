import Canon.Other.Proofs.Lemmas.Manifold.Marked.Annulus
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicCut
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SurfaceIsotopy
import Canon.Other.Proofs.Lemmas.Topology.Plane.CircleHomeomorphism

/-!
# Interpolation between two product structures of an annulus

Two homeomorphisms of the annulus onto a space with the same image of the ends are joined, after
reversing the circle or the interval, by a family of such homeomorphisms.

Route: in the strip above the annulus the straight interpolation of the lifts at the two ends is
isotopic to the identity, and the quotient of the given map by it fixes the path classes of the
ends, so rigidity of bordered surfaces does the rest.

## Main results

* `Canon.exists_isotopy_annulus`
* `Canon.exists_annulusInterpolation`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Real

namespace Canon

/-- The two ends of the annulus. -/
private abbrev ends : Set (Circle × I) := {q | q.2 = 0 ∨ q.2 = 1}

/-- The strip covers the annulus. -/
private def annulusStrip (q : ℝ × I) : Circle × I := (Circle.exp q.1, q.2)

private theorem continuous_annulusStrip : Continuous annulusStrip :=
  (Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd

private theorem annulusStrip_surjective : Surjective annulusStrip := fun p => by
  obtain ⟨x, hx⟩ := Circle.exp_surjective p.1
  exact ⟨(x, p.2), Prod.ext hx rfl⟩

/-- Homeomorphisms of the annulus with lifts that agree above the ends differ by one that fixes the
path classes of the ends. -/
private theorem fixesPathClasses_of_lifts (g h : Circle × I ≃ₜ Circle × I) (G H : C(ℝ × I, ℝ × I))
    (hG : ∀ q, g (annulusStrip q) = annulusStrip (G q))
    (hH : ∀ q, h (annulusStrip q) = annulusStrip (H q))
    (hGH : ∀ q : ℝ × I, q.2 = 0 ∨ q.2 = 1 → G q = H q) :
    FixesPathClasses ends (g.trans h.symm : C(Circle × I, Circle × I)) := by
  have hfix : ∀ p ∈ ends, h.symm (g p) = p := fun p hp => by
    obtain ⟨q, rfl⟩ := annulusStrip_surjective p
    rw [hG, hGH q hp, ← hH, h.symm_apply_apply]
  intro x hx y hy p
  refine ⟨hfix x hx, hfix y hy, ?_⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective x.1
  obtain ⟨L, hL, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    (⟨fun t => (p t).1, by fun_prop⟩ : C(I, Circle)) e₀ (by simp [he₀])
  let P : C(I, ℝ × I) := ⟨fun t => (L t, (p t).2), by fun_prop⟩
  have hP : ∀ t, annulusStrip (P t) = p t := fun t => Prod.ext (congrFun hL t) rfl
  have hI : ∀ (s : I) (a b : I), (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ) ∈ Icc (0 : ℝ) 1 :=
    fun s a b => ⟨by nlinarith [s.2.1, s.2.2, a.2.1, b.2.1],
      by nlinarith [s.2.1, s.2.2, a.2.2, b.2.2]⟩
  let K : I × I → ℝ × I := fun q => ((1 - (q.1 : ℝ)) * (G (P q.2)).1 + q.1 * (H (P q.2)).1,
    ⟨_, hI q.1 (G (P q.2)).2 (H (P q.2)).2⟩)
  have hK : Continuous K := by fun_prop
  have hKeq : ∀ (s t : I), G (P t) = H (P t) → K (s, t) = H (P t) := fun s t he => by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (1 - (s : ℝ)) * (G (P t)).1 + s * (H (P t)).1 = _
      rw [he]; ring
    · show (1 - (s : ℝ)) * ((G (P t)).2 : ℝ) + s * ((H (P t)).2 : ℝ) = _
      rw [he]; ring
  refine ⟨{ toFun := fun q => h.symm (annulusStrip (K q))
            continuous_toFun := h.symm.continuous.comp (continuous_annulusStrip.comp hK)
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · show h.symm (annulusStrip (K (0, t))) = h.symm (g (p t))
    rw [← hP, hG]
    congr 2
    refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [K]
  · show h.symm (annulusStrip (K (1, t))) = p t
    rw [show K (1, t) = H (P t) from Prod.ext (by simp [K]) (Subtype.ext (by simp [K])), ← hH,
      h.symm_apply_apply, hP]
  · have hend : p t ∈ ends := by
      rcases ht with rfl | rfl
      · simpa using hx
      · simpa using hy
    show h.symm (annulusStrip (K (s, t))) = h.symm (g (p t))
    rw [← hP] at hend ⊢
    rw [hKeq s t (hGH (P t) hend), hG, hGH (P t) hend]

/-- A homeomorphism of the annulus that fixes the path classes of the ends is joined to the
identity by homeomorphisms fixing the ends. -/
private theorem exists_family_of_fixesPathClasses (f : Circle × I ≃ₜ Circle × I)
    (hf : FixesPathClasses ends (f : C(Circle × I, Circle × I))) :
    ∃ K : C(I × (Circle × I), Circle × I), (∀ q, K (0, q) = q) ∧ (∀ q, K (1, q) = f q) ∧
      (∀ t, Bijective fun q => K (t, q)) ∧ ∀ t, ∀ q ∈ ends, K (t, q) = q := by
  let e : markedAnnulus.carrier ≃ₜ Circle × I :=
    (AddCircle.homeomorphCircle one_ne_zero).prodCongr (Homeomorph.refl I)
  have he : ∀ x, x ∈ markedAnnulus.boundary ↔ e x ∈ ends := fun x => by
    refine (SmoothAnnulus.mem_boundary_iff (z := x)).trans (or_congr ?_ ?_) <;>
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have := markedAnnulus.connectedSpace
  let f' : markedAnnulus.carrier ≃ₜ markedAnnulus.carrier := e.trans (f.trans e.symm)
  have hf' : FixesPathClasses markedAnnulus.boundary (f' : C(_, _)) := by
    refine FixesPathClasses.mono (A := ⇑e ⁻¹' ends) (fun x hx => (he x).1 hx) ?_
    refine FixesPathClasses.comap (j := ⟨e, e.continuous⟩) e.injective (fun x y p q h => ?_)
      (fun x => ?_) hf
    · exact (quotientHomeomorphEquiv e rfl rfl).injective (congrArg (fun r => r.cast rfl rfl) h)
    · exact (e.apply_symm_apply _).symm
  have hne : markedAnnulus.boundary.Nonempty :=
    ⟨e.symm (1, 0), (he _).2 (by simp)⟩
  obtain ⟨K, hK, hKA⟩ :=
    (markedAnnulus.isIsotopicToIdRel_of_fixesPathClasses hne hf').exists_homotopy
  refine ⟨⟨fun z => e (K (z.1, e.symm z.2)), by fun_prop⟩, fun q => ?_, fun q => ?_, fun t => ?_,
    fun t q hq => ?_⟩
  · show e (K (0, e.symm q)) = q
    rw [K.apply_zero]
    exact e.apply_symm_apply q
  · show e (K (1, e.symm q)) = f q
    rw [K.apply_one]
    show e (e.symm (f (e (e.symm q)))) = f q
    simp
  · exact e.bijective.comp ((hK t).comp e.symm.bijective)
  · show e (K (t, e.symm q)) = q
    rw [hKA t _ ((he _).2 (by rwa [e.apply_symm_apply])), e.apply_symm_apply]

/-- A homeomorphism of the annulus that keeps each end has a lift, strictly monotone on both ends
in the direction of its period. -/
private theorem exists_lift (g : Circle × I ≃ₜ Circle × I) (h0 : ∀ q, (g q).2 = 0 ↔ q.2 = 0)
    (h1 : ∀ q, (g q).2 = 1 ↔ q.2 = 1) :
    ∃ (L : C(ℝ × I, ℝ)) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ q, g (annulusStrip q) = annulusStrip (L q, (g (annulusStrip q)).2)) ∧
      (∀ x s, L (x + 2 * π, s) = L (x, s) + ε * (2 * π)) ∧
      ∀ k : I, k = 0 ∨ k = 1 → StrictMono fun x => ε * L (x, k) := by
  have hsymm : ∀ v, (g.symm (v, 0)).2 = 0 := fun v => (h0 _).1 (by rw [g.apply_symm_apply])
  let φ : Circle ≃ₜ Circle :=
    { toFun := fun u => (g (u, 0)).1
      invFun := fun v => (g.symm (v, 0)).1
      left_inv := fun u => by
        show (g.symm ((g (u, 0)).1, 0)).1 = u
        rw [show ((g (u, 0)).1, (0 : I)) = g (u, 0) from Prod.ext rfl ((h0 (u, 0)).2 rfl).symm,
          g.symm_apply_apply]
      right_inv := fun v => by
        show (g ((g.symm (v, 0)).1, 0)).1 = v
        rw [show ((g.symm (v, 0)).1, (0 : I)) = g.symm (v, 0) from Prod.ext rfl (hsymm v).symm,
          g.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨θ, hθc, hθ, hθm⟩ := exists_monotone_lift_circle φ
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun q => (g (annulusStrip q)).1,
      continuous_fst.comp (g.continuous.comp continuous_annulusStrip)⟩ :
      C(ℝ × I, Circle)) (0, 0) (θ 0) (hθ 0)
  have hL' : ∀ q, Circle.exp (L q) = (g (annulusStrip q)).1 := congrFun hL
  have hbot : ∀ x, L (x, 0) = θ x := congrFun <|
    Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun x => L (x, 0)) (by fun_prop) hθc
      (funext fun x => (hL' (x, 0)).trans (hθ x).symm) 0 hL0
  obtain ⟨ε, hε, hεθ⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x, θ (x + 2 * π) = θ x + ε * (2 * π) := by
    rcases hθm with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨1, .inl rfl, fun x => by rw [h, one_mul]⟩
    · exact ⟨-1, .inr rfl, fun x => by rw [h]; ring⟩
  have hper : ∀ x s, L (x + 2 * π, s) = L (x, s) + ε * (2 * π) := fun x s => by
    have := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun q : ℝ × I => L (q.1 + 2 * π, q.2) - ε * (2 * π)) (g₂ := L) (by fun_prop)
      L.continuous (funext fun q => ?_) (0, 0) ?_) (x, s)
    · linarith [show L (x + 2 * π, s) - ε * (2 * π) = L (x, s) from this]
    · show Circle.exp (L (q.1 + 2 * π, q.2) - ε * (2 * π)) = Circle.exp (L q)
      rw [hL', show annulusStrip q = annulusStrip (q.1 + 2 * π, q.2) from
        Prod.ext (Circle.periodic_exp q.1).symm rfl, ← hL']
      refine Circle.exp_eq_exp.2 ?_
      rcases hε with rfl | rfl
      · exact ⟨-1, by push_cast; ring⟩
      · exact ⟨1, by push_cast; ring⟩
    · show L ((0 : ℝ) + 2 * π, 0) - ε * (2 * π) = L (0, 0)
      rw [hbot, hεθ, hbot]
      ring
  refine ⟨L, ε, hε, fun q => Prod.ext (hL' q).symm rfl, hper, fun k hk => ?_⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hiter : ∀ (m : ℤ) x, L (x + m * (2 * π), k) = L (x, k) + m * ε * (2 * π) := fun m x => by
    have hp : Periodic (fun y => L (y, k) - ε * y) (2 * π) := fun y => by
      show L (y + 2 * π, k) - ε * (y + 2 * π) = L (y, k) - ε * y
      rw [hper]; ring
    have h : L (x + m * (2 * π), k) - ε * (x + m * (2 * π)) = L (x, k) - ε * x := hp.int_mul m x
    linarith
  have hhigh : ∀ x, (g (annulusStrip (x, k))).2 = k := fun x => by
    rcases hk with rfl | rfl
    exacts [(h0 _).2 rfl, (h1 _).2 rfl]
  have hinj : Injective fun x => ε * L (x, k) := fun x y h => by
    have hxy : L (x, k) = L (y, k) :=
      mul_left_cancel₀ (by rcases hε with rfl | rfl <;> norm_num) h
    have hg : g (annulusStrip (x, k)) = g (annulusStrip (y, k)) :=
      Prod.ext ((hL' _).symm.trans ((congrArg Circle.exp hxy).trans (hL' _)))
        ((hhigh x).trans (hhigh y).symm)
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (g.injective hg))
    rw [hiter] at hxy
    have : (m : ℝ) * ε = 0 := by nlinarith [Real.pi_pos]
    have : (m : ℝ) * (ε * ε) = 0 := by rw [← mul_assoc, this, zero_mul]
    rw [hεε, mul_one] at this
    simp [this]
  refine ((Continuous.strictMono_of_inj (f := fun x => ε * L (x, k)) (by fun_prop) hinj)
    ).resolve_right fun ha => ?_
  have h := ha (show (0 : ℝ) < 0 + 2 * π by positivity)
  simp only [hper, mul_add, ← mul_assoc, hεε] at h
  nlinarith [Real.pi_pos]

/-- The straight map between two increasing lifts on the ends is joined to the identity through
homeomorphisms of the annulus that keep the heights. -/
private theorem exists_straight_family (L₀ L₁ : ℝ → ℝ) (hc₀ : Continuous L₀) (hc₁ : Continuous L₁)
    (hm₀ : StrictMono L₀) (hm₁ : StrictMono L₁) (hp₀ : ∀ x, L₀ (x + 2 * π) = L₀ x + 2 * π)
    (hp₁ : ∀ x, L₁ (x + 2 * π) = L₁ x + 2 * π) :
    ∃ Φ : C(I × (Circle × I), Circle × I), (∀ q, Φ (0, q) = q) ∧
      (∀ t, Bijective fun q => Φ (t, q)) ∧ (∀ t q, (Φ (t, q)).2 = q.2) ∧
      ∀ q : ℝ × I, Φ (1, annulusStrip q) =
        annulusStrip ((1 - (q.2 : ℝ)) * L₀ q.1 + q.2 * L₁ q.1, q.2) := by
  let M : I → I → ℝ → ℝ := fun t s x =>
    (1 - (t : ℝ)) * x + t * ((1 - (s : ℝ)) * L₀ x + s * L₁ x)
  have hMc : Continuous fun z : I × I × ℝ => M z.1 z.2.1 z.2.2 := by fun_prop
  have hcomb : ∀ (a : I) (p q p' q' : ℝ), p < p' → q < q' →
      (1 - (a : ℝ)) * p + a * q < (1 - (a : ℝ)) * p' + a * q' := fun a p q p' q' hp hq => by
    rcases a.2.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_le_mul_of_nonneg_left hp.le (sub_nonneg.2 a.2.2)]
  have hMm : ∀ t s, StrictMono (M t s) := fun t s x y hxy =>
    hcomb t _ _ _ _ hxy (hcomb s _ _ _ _ (hm₀ hxy) (hm₁ hxy))
  have hMp : ∀ t s, Periodic (fun x => M t s x - x) (2 * π) := fun t s x => by
    simp only [M, hp₀, hp₁]; ring
  have hMi : ∀ t s (m : ℤ) x, M t s (x + m * (2 * π)) = M t s x + m * (2 * π) := fun t s m x => by
    have h : M t s (x + m * (2 * π)) - (x + m * (2 * π)) = M t s x - x := (hMp t s).int_mul m x
    linarith
  let f : I × (Circle × I) → Circle × I := fun z =>
    annulusStrip (M z.1 z.2.2 (Complex.arg (z.2.1 : ℂ)), z.2.2)
  have hf : ∀ (t s : I) x, f (t, annulusStrip (x, s)) = annulusStrip (M t s x, s) := fun t s x => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    refine Prod.ext ?_ rfl
    show Circle.exp (M t s (Complex.arg (Circle.exp x : ℂ))) = Circle.exp (M t s x)
    rw [hm, hMi]
    exact Circle.exp_eq_exp.2 ⟨m, rfl⟩
  have hfc : Continuous f := by
    have hq : IsQuotientMap (Prod.map id annulusStrip : I × (ℝ × I) → I × (Circle × I)) :=
      (IsOpenMap.id.prodMap
        (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id)).isQuotientMap
        (continuous_id.prodMap continuous_annulusStrip)
        (surjective_id.prodMap annulusStrip_surjective)
    rw [hq.continuous_iff]
    exact (continuous_annulusStrip.comp ((hMc.comp (continuous_fst.prodMk
      ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd))).congr fun z => (hf z.1 z.2.2 z.2.1).symm
  refine ⟨⟨f, hfc⟩, fun q => ?_, fun t => ⟨fun p q h => ?_, fun p => ?_⟩, fun t q => rfl,
    fun q => ?_⟩
  · obtain ⟨⟨x, s⟩, rfl⟩ := annulusStrip_surjective q
    show f (0, _) = _
    rw [hf]
    simp [M]
  · obtain ⟨⟨x, s⟩, rfl⟩ := annulusStrip_surjective p
    obtain ⟨⟨y, s'⟩, rfl⟩ := annulusStrip_surjective q
    replace h : annulusStrip (M t s x, s) = annulusStrip (M t s' y, s') := by
      rw [← hf, ← hf]; exact h
    obtain rfl : s = s' := congrArg Prod.snd h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    rw [← hMi] at hm
    rw [(hMm t s).injective hm]
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨m, rfl⟩) rfl
  · obtain ⟨⟨y, s⟩, rfl⟩ := annulusStrip_surjective p
    obtain ⟨m, hm, hm'⟩ : ∃ m : ℤ,
        M t s 0 + m * (2 * π) ≤ y ∧ y ≤ M t s 0 + (m + 1) * (2 * π) := by
      refine ⟨⌊(y - M t s 0) / (2 * π)⌋, ?_, ?_⟩
      · linarith [(le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((y - M t s 0) / (2 * π)))]
      · linarith [(div_lt_iff₀ Real.two_pi_pos).1
          (Int.lt_floor_add_one ((y - M t s 0) / (2 * π)))]
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (show (m : ℝ) * (2 * π) ≤ (m + 1) * (2 * π) by nlinarith [Real.pi_pos])
      (show ContinuousOn (M t s) _ from (hMc.comp (by fun_prop :
        Continuous fun x : ℝ => (t, s, x))).continuousOn)
      (show y ∈ Icc (M t s (m * (2 * π))) (M t s ((m + 1) * (2 * π))) by
        have h1 := hMi t s m 0
        have h2 := hMi t s (m + 1) 0
        push_cast at h2
        rw [zero_add] at h1 h2
        exact ⟨by linarith, by linarith⟩)
    refine ⟨annulusStrip (x, s), ?_⟩
    show f (t, _) = _
    rw [hf, hx]
  · show f (1, _) = _
    rw [hf]
    simp [M]

/-- A homeomorphism of the annulus that keeps each end and preserves the direction of the circle is
the end of a family of such homeomorphisms from the identity. -/
private theorem exists_family_of_lift (g : Circle × I ≃ₜ Circle × I) (L : C(ℝ × I, ℝ))
    (h0 : ∀ q, (g q).2 = 0 ↔ q.2 = 0) (h1 : ∀ q, (g q).2 = 1 ↔ q.2 = 1)
    (hL : ∀ q, g (annulusStrip q) = annulusStrip (L q, (g (annulusStrip q)).2))
    (hper : ∀ x s, L (x + 2 * π, s) = L (x, s) + 2 * π)
    (hmono : ∀ k : I, k = 0 ∨ k = 1 → StrictMono fun x => L (x, k)) :
    ∃ Φ : C(I × (Circle × I), Circle × I), (∀ q, Φ (0, q) = q) ∧ (∀ q, Φ (1, q) = g q) ∧
      (∀ t, Bijective fun q => Φ (t, q)) ∧ ∀ t q, Φ (t, q) ∈ ends ↔ q ∈ ends := by
  obtain ⟨S, hS0, hSb, hS2, hS1⟩ := exists_straight_family (fun x => L (x, 0)) (fun x => L (x, 1))
    (by fun_prop) (by fun_prop) (hmono 0 (.inl rfl)) (hmono 1 (.inr rfl))
    (fun x => hper x 0) (fun x => hper x 1)
  let h : Circle × I ≃ₜ Circle × I :=
    (show Continuous (Equiv.ofBijective _ (hSb 1)) from
      S.continuous.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2
  have hfix : FixesPathClasses ends (g.trans h.symm : C(Circle × I, Circle × I)) :=
    fixesPathClasses_of_lifts g h
      ⟨fun q => (L q, (g (annulusStrip q)).2), L.continuous.prodMk
        (continuous_snd.comp (g.continuous.comp continuous_annulusStrip))⟩
      ⟨fun q => ((1 - (q.2 : ℝ)) * L (q.1, 0) + q.2 * L (q.1, 1), q.2), by fun_prop⟩
      hL (fun q => hS1 q) fun q hq => by
        obtain ⟨x, s⟩ := q
        rcases hq with rfl | rfl
        · refine Prod.ext ?_ ((h0 _).2 rfl)
          show L (x, 0) = (1 - ((0 : I) : ℝ)) * L (x, 0) + ((0 : I) : ℝ) * L (x, 1)
          simp
        · refine Prod.ext ?_ ((h1 _).2 rfl)
          show L (x, 1) = (1 - ((1 : I) : ℝ)) * L (x, 0) + ((1 : I) : ℝ) * L (x, 1)
          simp
  obtain ⟨K, hK0, hK1, hKb, hKe⟩ := exists_family_of_fixesPathClasses _ hfix
  refine ⟨⟨fun z => S (z.1, K z), by fun_prop⟩, fun q => ?_, fun q => ?_,
    fun t => (hSb t).comp (hKb t), fun t q => ?_⟩
  · show S (0, K (0, q)) = q
    rw [hK0, hS0]
  · show S (1, K (1, q)) = g q
    rw [hK1]
    exact h.apply_symm_apply (g q)
  · show (S (t, K (t, q))).2 = 0 ∨ (S (t, K (t, q))).2 = 1 ↔ _
    rw [hS2]
    exact ⟨fun hq => (hKb t).1 (show K (t, K (t, q)) = K (t, q) from hKe t _ hq) ▸ hq,
      fun hq => by rw [hKe t q hq]; exact hq⟩

/-- The reversals of the annulus. -/
private def annulusReverse (a b : Bool) : Circle × I ≃ₜ Circle × I :=
  (cond a (Homeomorph.refl Circle) (Homeomorph.inv Circle)).prodCongr
    (cond b unitInterval.symmHomeomorph (Homeomorph.refl I))

private theorem annulusReverse_apply (a b : Bool) (q : Circle × I) :
    annulusReverse a b q = (cond a q.1 q.1⁻¹, cond b (unitInterval.symm q.2) q.2) := by
  cases a <;> cases b <;> rfl

private theorem annulusReverse_self (a b : Bool) (q : Circle × I) :
    annulusReverse a b (annulusReverse a b q) = q := by
  cases a <;> cases b <;> simp [annulusReverse_apply]

private theorem annulusReverse_mem_ends (a b : Bool) (q : Circle × I) :
    annulusReverse a b q ∈ ends ↔ q ∈ ends := by
  cases b <;> simp [annulusReverse_apply, or_comm]

/-- A homeomorphism of the annulus that keeps the pair of ends is isotopic, through such
homeomorphisms, to one that reverses or keeps the circle and the interval. -/
theorem exists_isotopy_annulus (g : Circle × I ≃ₜ Circle × I)
    (hg : g '' {q | q.2 = 0 ∨ q.2 = 1} = {q | q.2 = 0 ∨ q.2 = 1}) :
    ∃ (a b : Bool) (Φ : C(I × (Circle × I), Circle × I)),
      (∀ q, Φ (0, q) = (cond a q.1 q.1⁻¹, cond b (unitInterval.symm q.2) q.2)) ∧
      (∀ q, Φ (1, q) = g q) ∧ (∀ t, Bijective fun q => Φ (t, q)) ∧
      ∀ t q, ((Φ (t, q)).2 = 0 ∨ (Φ (t, q)).2 = 1) ↔ (q.2 = 0 ∨ q.2 = 1) := by
  have hE : ∀ q, g q ∈ ends ↔ q ∈ ends := fun q => by
    conv_lhs => rw [show ends = g '' ends from hg.symm]
    exact g.injective.mem_set_image
  have hend : ∀ k : I, k = 0 ∨ k = 1 → ∀ u, (g (u, k)).2 = (g (1, k)).2 := fun k hk u => by
    exact isPreconnected_univ.constant_of_mapsTo (T := {0, 1}) (f := fun u => (g (u, k)).2)
      (Set.toFinite _).isDiscrete (by fun_prop) (fun u _ => (hE (u, k)).2 hk) (mem_univ u)
      (mem_univ 1)
  have hne : (g (1, 0)).2 ≠ (g (1, 1)).2 := fun he => by
    obtain ⟨q, hq, hqe⟩ : (1, unitInterval.symm (g (1, 0)).2) ∈ g '' ends := by
      rw [show g '' ends = ends from hg]
      rcases (hE (1, 0)).2 (.inl rfl) with h | h <;> simp [h]
    have h2 : (g q).2 = (g (1, 0)).2 := by
      obtain ⟨u, s⟩ := q
      rcases hq with rfl | rfl
      exacts [hend 0 (.inl rfl) u, (hend 1 (.inr rfl) u).trans he.symm]
    rw [hqe] at h2
    rcases (hE (1, 0)).2 (.inl rfl) with h | h <;> simp [h] at h2
  obtain ⟨b, hb0, hb1⟩ : ∃ b : Bool, (∀ q : Circle × I, q.2 = 0 →
      cond b (unitInterval.symm (g q).2) (g q).2 = 0) ∧ ∀ q : Circle × I, q.2 = 1 →
      cond b (unitInterval.symm (g q).2) (g q).2 = 1 := by
    rcases (hE (1, 0)).2 (.inl rfl) with h | h <;>
      rcases (hE (1, 1)).2 (.inr rfl) with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · refine ⟨false, fun q hq => ?_, fun q hq => ?_⟩ <;> obtain ⟨u, s⟩ := q <;> subst hq
      exacts [(hend 0 (.inl rfl) u).trans h, (hend 1 (.inr rfl) u).trans h']
    · refine ⟨true, fun q hq => ?_, fun q hq => ?_⟩ <;> obtain ⟨u, s⟩ := q <;> subst hq
      · simp [(hend 0 (.inl rfl) u).trans h]
      · simp [(hend 1 (.inr rfl) u).trans h']
    · exact absurd (h.trans h'.symm) hne
  let g₁ := g.trans (annulusReverse true b)
  have hg₁ : ∀ q, g₁ q ∈ ends → q ∈ ends := fun q hq =>
    (hE q).1 ((annulusReverse_mem_ends true b _).1 hq)
  have hk0 : ∀ q, (g₁ q).2 = 0 ↔ q.2 = 0 := fun q => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hg₁ q (.inl h) with h' | h'
      · exact h'
      · rw [show g₁ q = _ from annulusReverse_apply true b (g q), hb1 q h'] at h
        exact absurd h one_ne_zero
    · rw [show g₁ q = _ from annulusReverse_apply true b (g q)]
      exact hb0 q h
  have hk1 : ∀ q, (g₁ q).2 = 1 ↔ q.2 = 1 := fun q => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hg₁ q (.inr h) with h' | h'
      · rw [show g₁ q = _ from annulusReverse_apply true b (g q), hb0 q h'] at h
        exact absurd h zero_ne_one
      · exact h'
    · rw [show g₁ q = _ from annulusReverse_apply true b (g q)]
      exact hb1 q h
  obtain ⟨L, ε, hε, hL, hper, hmono⟩ := exists_lift g₁ hk0 hk1
  obtain ⟨a, L', hL', hper', hmono'⟩ : ∃ (a : Bool) (L' : C(ℝ × I, ℝ)),
      (∀ q, annulusReverse a b (g (annulusStrip q)) =
        annulusStrip (L' q, (annulusReverse a b (g (annulusStrip q))).2)) ∧
      (∀ x s, L' (x + 2 * π, s) = L' (x, s) + 2 * π) ∧
      ∀ k : I, k = 0 ∨ k = 1 → StrictMono fun x => L' (x, k) := by
    rcases hε with rfl | rfl
    · exact ⟨true, L, hL, fun x s => by rw [hper, one_mul],
        fun k hk => by simpa using hmono k hk⟩
    · refine ⟨false, -L, fun q => Prod.ext ?_ rfl, fun x s => ?_,
        fun k hk => by simpa using hmono k hk⟩
      · show (g (annulusStrip q)).1⁻¹ = Circle.exp (-L q)
        rw [Circle.exp_neg]
        exact congrArg (·.1⁻¹) (hL q)
      · show -L (x + 2 * π, s) = -L (x, s) + 2 * π
        rw [hper]; ring
  have h2 : ∀ q, (annulusReverse a b (g q)).2 = (g₁ q).2 := fun q => rfl
  obtain ⟨Φ, hΦ0, hΦ1, hΦb, hΦe⟩ := exists_family_of_lift (g.trans (annulusReverse a b)) L'
    (fun q => (h2 q).symm ▸ hk0 q) (fun q => (h2 q).symm ▸ hk1 q) hL' hper' hmono'
  refine ⟨a, b, ⟨fun z => annulusReverse a b (Φ z), by fun_prop⟩, fun q => ?_, fun q => ?_,
    fun t => (annulusReverse a b).bijective.comp (hΦb t),
    fun t q => (annulusReverse_mem_ends a b _).trans (hΦe t q)⟩
  · show annulusReverse a b (Φ (0, q)) = _
    rw [hΦ0, annulusReverse_apply]
  · show annulusReverse a b (Φ (1, q)) = g q
    rw [hΦ1]
    exact annulusReverse_self a b (g q)

/-- Two product structures of an annulus with the same ends are joined, after reversing the circle
or the interval, by a homeomorphism of the thickened annuli that keeps the height. -/
theorem exists_annulusInterpolation {G : Type*} [TopologicalSpace G] [T2Space G]
    (φ ψ : Circle × I ≃ₜ G)
    (hends : φ '' {q | q.2 = 0 ∨ q.2 = 1} = ψ '' {q | q.2 = 0 ∨ q.2 = 1}) :
    ∃ (Φ : (Circle × I) × Icc (-1 : ℝ) 1 ≃ₜ G × Icc (-1 : ℝ) 1) (a b : Bool),
      (∀ q, (Φ q).2 = q.2) ∧
      (∀ q, Φ (q, ⟨-1, by norm_num⟩) = (φ q, ⟨-1, by norm_num⟩)) ∧
      (∀ q, Φ (q, ⟨1, by norm_num⟩) =
        (ψ (cond a q.1 q.1⁻¹, cond b (unitInterval.symm q.2) q.2), ⟨1, by norm_num⟩)) ∧
      ∀ q t, (Φ (q, t)).1 ∈ φ '' {q | q.2 = 0 ∨ q.2 = 1} ↔ (q.2 = 0 ∨ q.2 = 1) := by
  obtain ⟨a, b, F, hF0, hF1, hFb, hFe⟩ := exists_isotopy_annulus (φ.trans ψ.symm) (by
    show (fun q => ψ.symm (φ q)) '' _ = _
    rw [← image_image ψ.symm φ, hends, Homeomorph.image_symm, preimage_image_eq _ ψ.injective])
  let ι : Icc (-1 : ℝ) 1 → I := fun t => ⟨(1 - (t : ℝ)) / 2,
    by linarith [t.2.2], by linarith [t.2.1]⟩
  let f : (Circle × I) × Icc (-1 : ℝ) 1 → G × Icc (-1 : ℝ) 1 :=
    fun z => (ψ (F (ι z.2, z.1)), z.2)
  have hfb : Bijective f := by
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨hψ, ht⟩ := Prod.mk.inj h
      rw [ht] at hψ
      exact Prod.ext ((hFb (ι q.2)).1 (ψ.injective hψ)) ht
    · obtain ⟨q, hq⟩ := (hFb (ι p.2)).2 (ψ.symm p.1)
      exact ⟨(q, p.2), Prod.ext ((congrArg ψ hq).trans (ψ.apply_symm_apply _)) rfl⟩
  refine ⟨(show Continuous (Equiv.ofBijective f hfb) by
      show Continuous f
      fun_prop).homeoOfEquivCompactToT2, a, b, fun q => rfl,
    fun q => Prod.ext ?_ rfl, fun q => Prod.ext ?_ rfl, fun q t => ?_⟩
  · show ψ (F (ι ⟨-1, by norm_num⟩, q)) = φ q
    rw [show ι ⟨-1, by norm_num⟩ = 1 from Subtype.ext (by norm_num [ι]), hF1]
    exact ψ.apply_symm_apply _
  · show ψ (F (ι ⟨1, by norm_num⟩, q)) = _
    rw [show ι ⟨1, by norm_num⟩ = 0 from Subtype.ext (by norm_num [ι]), hF0]
  · show ψ (F (ι t, q)) ∈ _ ↔ _
    rw [hends, ψ.injective.mem_set_image]
    exact hFe (ι t) q

end Canon
