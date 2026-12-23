import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureBallLoops

/-!
# Closed cochains of the free region of the dotted ball

Beyond a radius the free region maps to the exterior of the link in the sphere, whose closed
one-cochains take the combinations of the linking numbers. Over the boundary circle of a pushed disc
such a cochain is a multiple of the turns of the transverse coordinates as soon as it vanishes
along a parallel of the circle, so it continues to a neighbourhood of the disc.

## Main results

* `Canon.Link.exists_closed_sphereComplement`
* `Canon.DiscTube.exists_eq_turns_annulus`
* `Canon.SpatialFramedLink.exists_isClosedOn_freeRegion`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Real Matrix

namespace Canon

section

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A cochain that agrees with a closed one on the simplices of a set is closed there. -/
theorem IsClosedOn.congr_of_range_subset {O : Set X} {a b : SingularSimplex X (n + 1) → ℝ}
    (hb : IsClosedOn b O) (h : ∀ σ : SingularSimplex X (n + 1), range σ ⊆ O → a σ = b σ) :
    IsClosedOn a O := fun c hc => by
  have e : evalChain (fun σ => a σ - b σ) (singularBoundary X (n + 1) c) = 0 :=
    evalChain_eq_zero_of_mem_chainsWithin (fun σ hσ => sub_eq_zero.2 (h σ hσ))
      (singularBoundary_mem_chainsWithin hc)
  have e' : evalChain (fun σ => a σ - b σ) = evalChain a - evalChain b :=
    singularChains_addHom_ext fun σ => by simp
  rw [e', AddMonoidHom.sub_apply, hb c hc, sub_zero] at e
  exact e

/-- A multiple of turns without zeros, with a function of the ends, is closed. -/
theorem isClosedOn_turns_add {a : C(X, ℂ)} (ha : ∀ x, a x ≠ 0) (k : ℝ) (f : X → ℝ) :
    IsClosedOn (fun e => k * planeTurns a e + (f (e (simplexVertex 1)) - f (e (simplexVertex 0))))
      univ := by
  refine fun z _ => DFunLike.congr_fun (singularChains_addHom_ext
    (f := (evalChain _).comp (singularBoundary X 1)) (g := 0) fun σ => ?_) z
  rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, ← coboundaryOne_eq_evalChain]
  have h := planeTurns_triangle (a := a) (σ := σ) fun t => ha _
  have hv : ∀ (i : Fin 3) (m : Fin 2),
      σ.face i (simplexVertex m) = σ (simplexVertex (i.succAbove m)) := fun i m =>
    congrArg σ (stdSimplex.map_vertex i.succAbove m)
  simp only [coboundaryOne, hv]
  simp [Fin.succAbove]
  linear_combination k * h

/-- A loop of unit numbers which takes different values half a turn apart turns a nonzero number
of times. -/
theorem planeTurns_circleEdge_ne_zero {a : C(X, ℂ)} (l : C(Circle, X)) {c : ℝ → ℂ}
    (hl : ∀ s, a (l (Circle.exp (2 * π * s))) = c s) (h1 : ∀ s, ‖c s‖ = 1)
    (hc : ∀ s, c (s + 1 / 2) ≠ c s) : planeTurns a (circleEdge l) ≠ 0 := by
  intro h0
  have hcs : ∀ t, a (circleEdge l t) = c (t.1 1) := fun t => hl _
  obtain ⟨L, hL⟩ := exists_log_along (a := a) (e := circleEdge l) fun t e => by
    have := h1 (t.1 1)
    rw [← hcs, e, norm_zero] at this
    exact zero_ne_one this
  rw [planeTurns_eq L hL, div_eq_zero_iff, or_iff_left (by positivity), Complex.sub_im,
    sub_eq_zero] at h0
  let pt : ℝ → stdSimplex ℝ (Fin 2) := fun s =>
    ⟨![1 - (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ), (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)],
      fun i => by
        have := (Set.projIcc (0 : ℝ) 1 zero_le_one s).2
        fin_cases i <;> simp [this.1, this.2],
      by simp [Fin.sum_univ_two]⟩
  have hptc : Continuous pt := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    exacts [continuous_const.sub (continuous_subtype_val.comp continuous_projIcc),
      continuous_subtype_val.comp continuous_projIcc]
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, (pt s).1 1 = s := fun s hs => by
    simp [pt, Set.projIcc_of_mem zero_le_one hs]
  let θ : ℝ → ℝ := fun s => (L (pt s)).im
  have hθc : Continuous θ := Complex.continuous_im.comp (L.continuous.comp hptc)
  have hθ : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (θ s * Complex.I) = c s := fun s hs => by
    have e := hL (pt s)
    rw [hcs, hpt s hs] at e
    have hre : (L (pt s)).re = 0 := by
      have := congrArg norm e
      rw [Complex.norm_exp, h1] at this
      exact Real.exp_eq_one_iff _ |>.1 this
    rw [← e]
    congr 1
    apply Complex.ext <;> simp [θ, hre]
  have hends : θ 1 = θ 0 := by
    have e0 : pt 0 = simplexVertex 0 := Subtype.ext (by
      funext i; fin_cases i <;> simp [pt, simplexVertex])
    have e1 : pt 1 = simplexVertex 1 := Subtype.ext (by
      funext i; fin_cases i <;> simp [pt, simplexVertex])
    show (L (pt 1)).im = (L (pt 0)).im
    rw [e0, e1]
    exact h0
  obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Icc (0 : ℝ) (1 / 2), θ (s + 1 / 2) - θ s = 0 := by
    have hF : ContinuousOn (fun s => θ (s + 1 / 2) - θ s) (Icc 0 (1 / 2)) :=
      ((hθc.comp (continuous_id.add continuous_const)).sub hθc).continuousOn
    have e : θ (1 / 2 + 1 / 2) - θ (1 / 2) = -(θ (0 + 1 / 2) - θ 0) := by norm_num [hends]
    rcases le_total (θ (0 + 1 / 2) - θ 0) 0 with h | h
    · exact intermediate_value_Icc (by norm_num) hF ⟨h, show 0 ≤ _ by rw [e]; linarith⟩
    · exact intermediate_value_Icc' (by norm_num) hF ⟨show _ ≤ (0 : ℝ) by rw [e]; linarith, h⟩
  refine hc s ?_
  rw [← hθ s ⟨hs.1, by linarith [hs.2]⟩,
    ← hθ (s + 1 / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩, sub_eq_zero.1 hs0]

end

/-- The closed cochains of the exterior of a link in the sphere take on loops every combination
of the linking numbers. -/
theorem Link.exists_closed_sphereComplement (L : Link) (d : Fin L.numComponents → ℝ) :
    ∃ u : SingularSimplex ↥(L.sphereImage)ᶜ 1 → ℝ, IsClosedOn u univ ∧
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ l, AreDisjointLoops γ (L.curve l)),
        Continuous γ → Periodic γ 1 → ∀ p : C(Circle, ↥(L.sphereImage)ᶜ),
          (∀ t : ℝ, (p (Circle.exp (2 * π * t))).1 = toSphereThree (γ t)) →
            u (circleEdge p) = ∑ l, (Canon.linkingNumber (hγ l) : ℝ) * d l := by
  have := L.pathConnectedSpace_compl_sphereImage
  have := isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  obtain ⟨x⟩ : Nonempty ↥L.complement := inferInstance
  let Λ : (Fin L.numComponents → ℤ) →+ ℝ :=
    AddMonoidHom.mk' (fun v => ∑ l, (v l : ℝ) * d l) fun a b => by
      simp [add_mul, Finset.sum_add_distrib]
  obtain ⟨u, hu, huv⟩ := exists_isClosedOn_eq_loopHom (L.complementMap x)
    ((AddMonoidHom.toMultiplicative Λ).comp (L.angleHom (L.complementMap x)))
  refine ⟨u, hu, fun γ hγ hc hp p he => ?_⟩
  obtain ⟨z, c, lC, hlC, hang⟩ := L.exists_conj_loop hc hp hγ x
  rw [circleEdge_eq_pathSimplex p (lC.map L.complementMap.continuous) fun t => Subtype.ext
      ((he t).trans (congrArg toSphereThree (hlC t).symm)),
    ← hu.apply_trans_symm (c.map L.complementMap.continuous) (lC.map L.complementMap.continuous),
    Path.map_symm, ← Path.map_trans, ← Path.map_trans]
  refine (huv _).trans ?_
  simp only [← hang]
  rfl

namespace DiscTube

/-- The part of a punctured tube beyond the radius `a`. -/
def tubeAnnulus (δ a : ℝ) : Set ((ℂ × ℝ) × ℝ) := {p | p ∈ punctured δ ∧ a < p.2}

theorem gap_of_mem_tubeAnnulus {δ a : ℝ} (ha : 1 / 2 + δ ≤ a) {p : (ℂ × ℝ) × ℝ}
    (hp : p ∈ tubeAnnulus δ a) : gap p.1.1 p.2 = ‖p.1.1‖ - 1 := by
  refine max_eq_left (le_of_not_gt fun h => ?_)
  have hg := (abs_lt.1 hp.1.1.2).1
  rw [gap, max_eq_right h.le] at hg
  linarith [hp.2]

/-- A closed one-cochain over the boundary circle which is zero along a parallel of it that turns
is a multiple of the turns of the transverse coordinates up to a function of the ends. -/
theorem exists_eq_turns_annulus {δ a : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (ha : 1 / 2 + δ ≤ a)
    (ha' : a < 1) {u : SingularSimplex ↥(tubeAnnulus δ a) 1 → ℝ} (hu : IsClosedOn u univ)
    (l : C(Circle, ↥(tubeAnnulus δ a))) (hlt : ∀ z, transverse (l z).1 = transverse (l 1).1)
    (hturn : planeTurns (⟨fun p => p.1.1.1, by fun_prop⟩ : C(↥(tubeAnnulus δ a), ℂ))
      (circleEdge l) ≠ 0)
    (hl0 : u (circleEdge l) = 0) :
    ∃ (k : ℝ) (f : ↥(tubeAnnulus δ a) → ℝ), ∀ e : SingularSimplex ↥(tubeAnnulus δ a) 1,
      u e = k * planeTurns (transverse.comp (subtypeInclusion _)) e +
        (f (e (simplexVertex 1)) - f (e (simplexVertex 0))) := by
  let M : ℂ → ℝ := fun v => max |v.re| |v.im|
  have hMc : Continuous M := by fun_prop
  have hM0 : ∀ v, 0 ≤ M v := fun v => le_max_of_le_left (abs_nonneg _)
  have hMs : ∀ (s : ℝ) v, 0 ≤ s → M (s • v) = s * M v := fun s v hs => by
    simp [M, abs_mul, abs_of_nonneg hs, mul_max_of_nonneg _ _ hs]
  have htM : ∀ p ∈ tubeAnnulus δ a, M (transverse p) < δ := fun p hp => by
    simpa [M, transverse] using And.intro hp.1.1.1 hp.1.1.2
  have hpos : ∀ p ∈ tubeAnnulus δ a, (0 : ℝ) < ‖p.1.1‖ ∧ 0 < 1 - p.2 ∧ 0 < p.2 - a := fun p hp => by
    have hg := (abs_lt.1 hp.1.1.2).1
    rw [gap_of_mem_tubeAnnulus ha hp] at hg
    exact ⟨by linarith, by linarith [hp.1.2.1], by linarith [hp.2]⟩
  -- to pairs
  let toPair : ↥(tubeAnnulus δ a) → ℂ × ℂ := fun p =>
    (((p.1.2 - a) / ((1 - p.1.2) * ‖p.1.1.1‖)) • p.1.1.1,
      (δ - M (transverse p.1))⁻¹ • transverse p.1)
  have hto : ∀ p, toPair p ∈ nonzeroPairs := fun p => by
    obtain ⟨h1, h2, h3⟩ := hpos p.1 p.2
    exact ⟨smul_ne_zero (div_ne_zero h3.ne' (mul_pos h2 h1).ne') (norm_pos_iff.1 h1),
      smul_ne_zero (inv_ne_zero (sub_ne_zero.2 (htM p.1 p.2).ne')) p.2.1.2.2⟩
  have hv : Continuous fun p : ↥(tubeAnnulus δ a) => transverse p.1 :=
    transverse.continuous.comp continuous_subtype_val
  have htoc : Continuous toPair := by
    have hz : Continuous fun p : ↥(tubeAnnulus δ a) => p.1.1.1 := by fun_prop
    have hr : Continuous fun p : ↥(tubeAnnulus δ a) => p.1.2 := by fun_prop
    refine Continuous.prodMk (((hr.sub continuous_const).div
      ((continuous_const.sub hr).mul hz.norm) fun p =>
        (mul_pos (hpos p.1 p.2).2.1 (hpos p.1 p.2).1).ne').smul hz) ?_
    exact ((continuous_const.sub (hMc.comp hv)).inv₀ fun p =>
      (sub_pos.2 (htM p.1 p.2)).ne').smul hv
  -- and back
  let back : ↥nonzeroPairs → (ℂ × ℝ) × ℝ := fun q =>
    ((((1 + (δ / (1 + M q.1.2)) * q.1.2.im) / ‖q.1.1‖) • q.1.1, (δ / (1 + M q.1.2)) * q.1.2.re),
      (a + ‖q.1.1‖) / (1 + ‖q.1.1‖))
  have hden : ∀ q : ↥nonzeroPairs, 0 < 1 + M q.1.2 := fun q => by linarith [hM0 q.1.2]
  have hsmall : ∀ q : ↥nonzeroPairs, |δ / (1 + M q.1.2) * q.1.2.re| < δ ∧
      |δ / (1 + M q.1.2) * q.1.2.im| < δ := fun q => by
    have h := hden q
    constructor <;>
    · rw [abs_mul, abs_of_pos (div_pos hδ h), div_mul_eq_mul_div, div_lt_iff₀ h]
      refine mul_lt_mul_of_pos_left ?_ hδ
      linarith [le_max_left |q.1.2.re| |q.1.2.im|, le_max_right |q.1.2.re| |q.1.2.im|]
  have hbz : ∀ q : ↥nonzeroPairs, ‖(back q).1.1‖ = 1 + δ / (1 + M q.1.2) * q.1.2.im := fun q => by
    have hn := norm_pos_iff.2 q.2.1
    show ‖(_ : ℝ) • q.1.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ?_ hn.le), div_mul_cancel₀ _ hn.ne']
    linarith [(abs_lt.1 (hsmall q).2).1]
  have hbr : ∀ q : ↥nonzeroPairs, a < (back q).2 ∧ (back q).2 < 1 := fun q => by
    have hn := norm_pos_iff.2 q.2.1
    constructor
    · show a < (a + ‖q.1.1‖) / (1 + ‖q.1.1‖)
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    · show (a + ‖q.1.1‖) / (1 + ‖q.1.1‖) < 1
      rw [div_lt_one (by linarith)]
      linarith
  have hback : ∀ q, back q ∈ tubeAnnulus δ a := fun q => by
    obtain ⟨hr, hr'⟩ := hbr q
    have hg : gap (back q).1.1 (back q).2 = δ / (1 + M q.1.2) * q.1.2.im := by
      rw [gap, hbz, max_eq_left (by linarith [(abs_lt.1 (hsmall q).2).1])]
      ring
    refine ⟨⟨⟨(hsmall q).1, by rw [hg]; exact (hsmall q).2⟩, hr', fun e => ?_⟩, hr⟩
    obtain ⟨e1, e2⟩ := transverse_eq_zero_iff.1 e
    rw [hg] at e2
    have hne : δ / (1 + M q.1.2) ≠ 0 := (div_pos hδ (hden q)).ne'
    exact q.2.2 (Complex.ext ((mul_eq_zero.1 e1).resolve_left hne)
      ((mul_eq_zero.1 e2).resolve_left hne))
  have hbackc : Continuous back := by
    have hc : Continuous fun q : ↥nonzeroPairs => δ / (1 + M q.1.2) :=
      continuous_const.div
        (continuous_const.add (hMc.comp (continuous_snd.comp continuous_subtype_val)))
        fun q => (hden q).ne'
    have hu : Continuous fun q : ↥nonzeroPairs => q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hw : Continuous fun q : ↥nonzeroPairs => q.1.2 :=
      continuous_snd.comp continuous_subtype_val
    refine Continuous.prodMk (Continuous.prodMk ((((continuous_const.add
      (hc.mul (Complex.continuous_im.comp hw))).div hu.norm fun q =>
        (norm_pos_iff.2 q.2.1).ne')).smul hu) (hc.mul (Complex.continuous_re.comp hw))) ?_
    exact (continuous_const.add hu.norm).div (continuous_const.add hu.norm) fun q => by
        have := norm_nonneg q.1.1
        linarith
  let T : C(↥(tubeAnnulus δ a), ↥nonzeroPairs) := ⟨fun p => ⟨toPair p, hto p⟩, htoc.subtype_mk _⟩
  let B : C(↥nonzeroPairs, ↥(tubeAnnulus δ a)) :=
    ⟨fun q => ⟨back q, hback q⟩, hbackc.subtype_mk _⟩
  have hBT : ∀ p, B (T p) = p := fun p => Subtype.ext <| by
    obtain ⟨⟨⟨z, t⟩, r⟩, hp⟩ := p
    obtain ⟨h1, h2, h3⟩ := hpos _ hp
    simp only at h1 h2 h3
    have hd : 0 < δ - M (transverse ((z, t), r)) := sub_pos.2 (htM _ hp)
    have hfac : δ / (1 + M ((δ - M (transverse ((z, t), r)))⁻¹ • transverse ((z, t), r))) *
        (δ - M (transverse ((z, t), r)))⁻¹ = 1 := by
      rw [hMs _ _ (inv_nonneg.2 hd.le)]
      field_simp
      ring_nf
      rw [mul_inv_cancel₀ hδ.ne']
    have hm : ‖((r - a) / ((1 - r) * ‖z‖)) • z‖ = (r - a) / (1 - r) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    show back ⟨toPair ⟨((z, t), r), hp⟩, _⟩ = _
    simp only [back, toPair, hm, Complex.smul_re, Complex.smul_im, smul_eq_mul, ← mul_assoc, hfac,
      one_mul]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show (_ : ℝ) • (_ : ℝ) • z = z
      have hg : (transverse ((z, t), r)).im = ‖z‖ - 1 := by
        simpa [transverse] using gap_of_mem_tubeAnnulus ha hp
      rw [smul_smul, hg]
      conv_rhs => rw [← one_smul ℝ z]
      congr 1
      field_simp
      ring
    · simp [transverse]
    · show (a + (r - a) / (1 - r)) / (1 + (r - a) / (1 - r)) = r
      have : (1 : ℝ) - a ≠ 0 := by linarith
      field_simp
      ring
  have hu' := hu.comp_continuous B
  obtain ⟨A₁, B₁, k₀, hk⟩ := exists_eq_turns_of_isClosedOn hu'
  let zc : C(↥(tubeAnnulus δ a), ℂ) := ⟨fun p => p.1.1.1, by fun_prop⟩
  have h1 : ∀ e, planeTurns (⟨fun p : nonzeroPairs => p.1.1, by fun_prop⟩ : C(nonzeroPairs, ℂ))
      (T.comp e) = planeTurns zc e := fun e => planeTurns_congr
    (fun t => norm_pos_iff.1 (hpos _ (e t).2).1) fun t =>
      ⟨_, div_pos (hpos _ (e t).2).2.2 (mul_pos (hpos _ (e t).2).2.1 (hpos _ (e t).2).1), rfl⟩
  have h2 : ∀ e, planeTurns (⟨fun p : nonzeroPairs => p.1.2, by fun_prop⟩ : C(nonzeroPairs, ℂ))
      (T.comp e) = planeTurns (transverse.comp (subtypeInclusion _)) e := fun e => planeTurns_congr
    (fun t => (e t).2.1.2.2) fun t => ⟨_, inv_pos.2 (sub_pos.2 (htM _ (e t).2)), rfl⟩
  have heq : ∀ e : SingularSimplex ↥(tubeAnnulus δ a) 1, u e = A₁ * planeTurns zc e +
      B₁ * planeTurns (transverse.comp (subtypeInclusion _)) e +
        (k₀ (T (e (simplexVertex 1))) - k₀ (T (e (simplexVertex 0)))) := fun e => by
    rw [← h1, ← h2]
    refine Eq.trans (congrArg u (ContinuousMap.ext fun t => (hBT _).symm)) (hk (T.comp e))
  have hA : A₁ = 0 := by
    have h := heq (circleEdge l)
    have he : circleEdge l (simplexVertex 1) = circleEdge l (simplexVertex 0) := by
      simp [circleEdge, simplexVertex]
    rw [hl0, planeTurns_eq_zero_of_const (a := transverse.comp (subtypeInclusion _))
      (l 1).2.1.2.2 fun t => hlt _, he, sub_self, mul_zero,
      add_zero, add_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hturn
  exact ⟨B₁, fun p => k₀ (T p), fun e => by rw [heq e, hA, zero_mul, zero_add]⟩

end DiscTube

open DiscTube

namespace SpatialFramedLink

/-- For numbers killed by the dotted rows of the linking matrix some cochain is closed on a free
region and is their combination of the linking numbers on the loops beyond the radius. -/
theorem exists_isClosedOn_freeRegion {F : SpatialFramedLink}
    {S : Finset (Fin F.numComponents)}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (hΔ : F.toLink.IsSpanningDiscs S Δ)
    (h0 : ∀ i ∈ S, F.framingNumber i = 0) {d : Fin F.numComponents → ℝ}
    (hd : ∀ i ∈ S, ((F.linkingMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ d) i = 0) {ρ R : ℝ}
    (hρ : ρ ∈ Ico (√2)⁻¹ 1) (hR : 0 ≤ R) :
    ∃ ε, 0 < ε ∧
      Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R) ∧
      ∃ G : SingularSimplex ↥(F.toLink.dottedBall S Δ) 1 → ℝ,
        IsClosedOn G (F.toLink.freeRegion S τ Δ ε ρ R) ∧
        ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ l, AreDisjointLoops γ (F.curve l)),
          Continuous γ → Periodic γ 1 →
          (∀ i ∉ S, ∀ t s z, ‖z‖ ≤ R → γ t ≠ τ i (s, z)) →
          ∀ ρ' ∈ Ioo ρ 1, ∀ p : C(Circle, ↥(F.toLink.dottedBall S Δ)),
            (∀ t : ℝ, (p (Circle.exp (2 * π * t))).1 = ρ' • (toSphereThree (γ t)).1) →
              G (circleEdge p) = ∑ l, (Canon.linkingNumber (hγ l) : ℝ) * d l := by
  classical
  have hs2 : (7 / 10 : ℝ) ≤ (√2)⁻¹ := by
    rw [show (7 / 10 : ℝ) = (10 / 7)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))
  have hρ0 : (7 / 10 : ℝ) ≤ ρ := hs2.trans hρ.1
  -- the closed tubes in space
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ l ∈ Finset.univ \ S, τ l '' (Icc 0 1 ×ˢ closedBall 0 R)
  have hK : IsClosed K := ((Finset.univ \ S).isCompact_biUnion fun l _ =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (hτ.1.smooth l).continuous).isClosed
  have hKmem : ∀ l ∉ S, ∀ t z, ‖z‖ ≤ R → τ l (t, z) ∈ K := fun l hl t z hz => by
    obtain ⟨t', ht', he⟩ := (show Periodic (fun t => τ l (t, z)) 1 from
      fun t => hτ.1.periodic l t z).exists_mem_Ico₀ one_pos t
    exact mem_iUnion₂.2 ⟨l, by simp [hl], (t', z),
      ⟨Ico_subset_Icc_self ht', mem_closedBall_zero_iff.2 hz⟩, he.symm⟩
  have hiK : ∀ i ∈ S, Disjoint (range (F.curve i)) K := fun i hi => disjoint_left.2 <| by
    rintro _ ⟨s, rfl⟩ hm
    obtain ⟨l, hl, q, -, e⟩ := mem_iUnion₂.1 hm
    rw [← hτ.1.core i s] at e
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hl
    exact hl ((hτ.1.eq_imp l i _ _ e).1 ▸ hi)
  obtain ⟨δ, h, hδK, hδ5⟩ := (hΔ.eventually_isDiscTubes.and
    ((eventually_all.2 fun i : {i // i ∈ S} =>
      hΔ.eventually_thicken_notMem i.2 hK (hiK i.1 i.2)).and
      ((eventually_mem_set.2 (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 5 by norm_num))) :
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) (1 / 5)))).exists
  have hρδ : 1 / 2 + δ ≤ ρ := by linarith [hδ5.2]
  obtain ⟨ε₀, hε₀, hcone⟩ := hτ.1.exists_disjoint_thickening (S := S) hΔ R
  have hcompact := Link.isCompact_pushedDiscs hΔ
  have hopen : IsOpen (⋃ i ∈ S, ballTube (Δ i) '' domain δ) := isOpen_biUnion fun i hi => by
    rw [show ballTube (Δ i) '' domain δ = range ((domain δ).domRestrict (ballTube (Δ i))) from
      (Set.range_domRestrict _ _).symm]
    exact (h.isOpenEmbedding_ballTube hΔ hi).isOpen_range
  obtain ⟨ε₁, hε₁, hsub⟩ := hcompact.exists_thickening_subset_open hopen
    (h.pushedDiscs_subset hΔ)
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, hcone.mono_left (thickening_mono (min_le_left _ _) _), ?_⟩
  -- the shell
  set D := F.toLink.dottedBall S Δ with hD
  let Osh : Set ↥D := {x | ρ < ‖x.1‖ ∧ x.1 ∉ F.toLink.tubeCone S τ R}
  have hOsh : IsOpen Osh := (isOpen_lt continuous_const
      (continuous_norm.comp continuous_subtype_val)).inter
    ((hτ.1.isCompact_tubeCone (S := S) R).isClosed.isOpen_compl.preimage continuous_subtype_val)
  have hdir : ∀ x : ↥Osh, (⟨‖x.1.1‖⁻¹ • x.1.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [x.2.1, hρ0])])⟩ :
        SphereThree) ∉ F.toLink.sphereImage := by
    rintro x ⟨q, hq, e⟩
    obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hq
    have hx : x.1.1 = ‖x.1.1‖ • (toSphereThree (F.curve l t)).1 := by
      rw [show (toSphereThree (F.curve l t)).1 = ‖x.1.1‖⁻¹ • x.1.1 from congrArg Subtype.val e,
        smul_smul, mul_inv_cancel₀ (by linarith [x.2.1, hρ0]), one_smul]
    have hx1 := (mem_ball_zero_iff.1 x.1.2.1).le
    by_cases hl : l ∈ S
    · exact x.1.2.2 (Or.inl ⟨l, hl, t, ‖x.1.1‖, ⟨by linarith [x.2.1, hρ0], hx1⟩, hx⟩)
    · exact x.2.2 ⟨l, hl, t, 0, by simpa using hR, ‖x.1.1‖, ⟨hρ.1.trans x.2.1.le, hx1⟩,
        by rw [hτ.1.core]; exact hx⟩
  let P : C(↥Osh, ↥(F.toLink.sphereImage)ᶜ) :=
    ⟨fun x => ⟨_, hdir x⟩, (Continuous.subtype_mk ((Continuous.inv₀ (by fun_prop) fun x : ↥Osh =>
      (by linarith [x.2.1, hρ0] : ‖x.1.1‖ ≠ 0)).smul (by fun_prop)) _).subtype_mk _⟩
  have hPv : ∀ (x : ↥Osh) (r : ℝ) (q : EuclideanSpace ℝ (Fin 3)), 0 < r →
      x.1.1 = r • (toSphereThree q).1 → (P x).1 = toSphereThree q := fun x r q hr e => by
    refine Subtype.ext ?_
    show ‖x.1.1‖⁻¹ • x.1.1 = _
    rw [e, norm_smul, mem_sphere_zero_iff_norm.1 (toSphereThree q).2, mul_one,
      Real.norm_of_nonneg hr.le, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨u₀, hu₀, hu₀v⟩ := F.toLink.exists_closed_sphereComplement d
  let ι : C(↥Osh, ↥D) := subtypeInclusion Osh
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal
  let Gsh := boxPullback ι fun e => u₀ (P.comp e)
  -- the tubes
  have htube : ∀ (i : {i // i ∈ S}) (q : ↥(tubeAnnulus δ ρ)),
      (h.puncturedTube hΔ i ⟨q.1, q.2.1⟩) ∈ Osh := fun i q => by
    have hq := mem_slab_of_mem q.2.1.1
    have hr0 := radius_pos_of_mem h.lt q.2.1.1
    refine ⟨?_, ?_⟩
    · show ρ < ‖ballTube (Δ i.1) q.1‖
      rw [norm_ballTube _ hr0.le]
      exact q.2.2
    · rintro ⟨l, hl, t, z, hz, s, hs, e⟩
      obtain ⟨-, e'⟩ := Link.smul_toSphereThree_inj hr0 (le_trans (by positivity) hs.1) e
      refine hδK i q.1.1 ?_ q.2.1.1.1.le (e' ▸ hKmem l hl t z hz)
      rw [← gap_of_mem_tubeAnnulus hρδ q.2]
      exact q.2.1.1.2.le
  let J : (i : {i // i ∈ S}) → C(↥(tubeAnnulus δ ρ), ↥Osh) := fun i =>
    ⟨fun q => ⟨_, htube i q⟩, ((h.puncturedTube hΔ i).continuous.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hcoef : ∀ i : {i // i ∈ S}, ∃ (k : ℝ) (f : ↥(tubeAnnulus δ ρ) → ℝ), ∀ e,
      u₀ (P.comp ((J i).comp e)) = k * planeTurns (transverse.comp (subtypeInclusion _)) e +
        (f (e (simplexVertex 1)) - f (e (simplexVertex 0))) := by
    rintro ⟨i, hi⟩
    have ht : |δ / 2| ≤ δ := by rw [abs_of_pos (half_pos h.pos)]; linarith [h.pos]
    obtain ⟨c, hc, hcp, hc1, hcL, hl, hlk⟩ :=
      h.exists_parallel_linkingMatrix hΔ hi (h0 i hi) (half_pos h.pos).ne' ht
    have hg : ∀ s, gap (c s) ((ρ + 1) / 2) = 0 := fun s => by
      rw [gap, hc1, sub_self, max_eq_left (by linarith)]
    have hmem : ∀ s, ((c s, δ / 2), (ρ + 1) / 2) ∈ tubeAnnulus δ ρ := fun s =>
      ⟨⟨⟨by rw [abs_of_pos (half_pos h.pos)]; linarith [h.pos], by simpa [hg s] using h.pos⟩,
        by linarith [hρ.2], fun e => (half_pos h.pos).ne' (transverse_eq_zero_iff.1 e).1⟩,
        by linarith [hρ.2]⟩
    obtain ⟨l, hlv⟩ := exists_circleMap_of_periodic
      (f := fun s => (⟨_, hmem s⟩ : ↥(tubeAnnulus δ ρ)))
      (((hc.prodMk continuous_const).prodMk continuous_const).subtype_mk _)
      fun s => Subtype.ext (by simp only [hcp s])
    refine exists_eq_turns_annulus h.pos h.lt hρδ hρ.2
      ((hu₀.comp_continuous P).comp_continuous (J ⟨i, hi⟩)) l (fun z => ?_) ?_ ?_
    · obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      rw [show a = 2 * π * (a / (2 * π)) by field_simp, hlv,
        show (1 : Circle) = Circle.exp (2 * π * 0) by simp, hlv]
      simp [transverse, hg]
    · refine planeTurns_circleEdge_ne_zero l (c := c) (fun s => ?_) hc1 fun s e => ?_
      · show (l _).1.1.1 = _
        rw [hlv]
      · have e' : F.curve i (s + 1 / 2) = F.curve i s := by rw [← hcL, ← hcL, e]
        obtain ⟨-, m, hm⟩ := F.eq_imp i i _ _ e'
        rcases lt_trichotomy m 0 with h | h | h
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
          linarith
        · rw [h] at hm; norm_num at hm
        · have : (1 : ℝ) ≤ m := by exact_mod_cast h
          linarith
    · show u₀ (circleEdge ((P.comp (J ⟨i, hi⟩)).comp l)) = 0
      rw [hu₀v _ hl ((h.smooth i hi).continuous.comp (hc.prodMk continuous_const))
        (fun s => by simp only [hcp s]) ((P.comp (J ⟨i, hi⟩)).comp l) fun t => ?_]
      · simpa [hlk, Matrix.mulVec, dotProduct] using hd i hi
      · refine hPv _ ((ρ + 1) / 2) _ (by linarith) ?_
        show ballTube (Δ i) (l _).1 = _
        rw [hlv]
        rfl
  choose k f hkf using hcoef
  let f' : {i // i ∈ S} → ↥(punctured δ) → ℝ := fun i q =>
    if hq : ρ < q.1.2 then f i ⟨q.1, q.2, hq⟩ else 0
  let a' : {i // i ∈ S} → SingularSimplex ↥(punctured δ) 1 → ℝ := fun i e =>
    k i * planeTurns (transverse.comp (subtypeInclusion _)) e +
      (f' i (e (simplexVertex 1)) - f' i (e (simplexVertex 0)))
  let Gi : {i // i ∈ S} → SingularSimplex ↥D 1 → ℝ := fun i =>
    boxPullback (h.puncturedTube hΔ i) (a' i)
  have hemb := fun i => h.isOpenEmbedding_puncturedTube hΔ i
  let a : SingularSimplex ↥D 1 → ℝ := fun e =>
    if range e ⊆ Osh then Gsh e
    else if hi : ∃ i, range e ⊆ range (h.puncturedTube hΔ i) then Gi hi.choose e else 0
  have hdisj : ∀ i j (x : ↥D), x ∈ range (h.puncturedTube hΔ i) →
      x ∈ range (h.puncturedTube hΔ j) → i = j := by
    rintro i j _ ⟨p, rfl⟩ ⟨q, e⟩
    exact (Subtype.ext (h.ballTube_eq_imp j.2 i.2 q.2.1 p.2.1 (congrArg Subtype.val e)).1).symm
  have hagree : ∀ i (e : SingularSimplex ↥D 1), range e ⊆ range (h.puncturedTube hΔ i) →
      a e = Gi i e := by
    intro i e hei
    simp only [a]
    split_ifs with hsh hex
    · obtain ⟨e', rfl⟩ := exists_comp_eq (hemb i).isEmbedding hei
      have hq : ∀ t, ρ < (e' t).1.2 := fun t => by
        have := (hsh ⟨t, rfl⟩).1
        rwa [show ((h.puncturedTube hΔ i).comp e' t).1 = ballTube (Δ i.1) (e' t).1 from rfl,
          norm_ballTube _ (radius_pos_of_mem h.lt (e' t).2.1).le] at this
      let e'' : SingularSimplex ↥(tubeAnnulus δ ρ) 1 :=
        ⟨fun t => ⟨(e' t).1, (e' t).2, hq t⟩,
          (continuous_subtype_val.comp e'.continuous).subtype_mk _⟩
      rw [show (h.puncturedTube hΔ i).comp e' = ι.comp ((J i).comp e'') from rfl]
      show boxPullback ι _ _ = _
      rw [boxPullback_comp hι.injective, hkf i e'',
        show ι.comp ((J i).comp e'') = (h.puncturedTube hΔ i).comp e' from rfl]
      show _ = boxPullback (h.puncturedTube hΔ i) (a' i) _
      rw [boxPullback_comp (hemb i).injective]
      simp only [a', f', dif_pos (hq (simplexVertex 1)), dif_pos (hq (simplexVertex 0))]
      exact congrArg (fun x => k i * x + _)
        (planeTurns_congr (fun t => (e' t).2.2.2) fun t => ⟨1, one_pos, (one_smul ℝ _).symm⟩)
    · rw [hdisj _ i (e (simplexVertex 0)) (hex.choose_spec ⟨_, rfl⟩) (hei ⟨_, rfl⟩)]
    · exact absurd ⟨i, hei⟩ hex
  let U : Option {i // i ∈ S} → Set ↥D := fun o => o.elim Osh fun i => range (h.puncturedTube hΔ i)
  have hU : ∀ o, IsOpen (U o)
    | none => hOsh
    | some i => (hemb i).isOpen_range
  have hclosed : ∀ o, IsClosedOn a (U o)
    | none => by
      refine IsClosedOn.congr_of_range_subset (b := Gsh) (fun c hc =>
        ((hu₀.comp_continuous P).boxPullback hι) c
          (chainsWithin_mono (Subtype.range_coe (s := Osh)).ge hc)) fun e he => if_pos he
    | some i => by
      have hne : ∀ q : ↥(punctured δ), transverse.comp (subtypeInclusion _) q ≠ 0 :=
        fun q => q.2.2.2
      exact ((isClosedOn_turns_add hne (k i) (f' i)).boxPullback
        (hemb i).isEmbedding).congr_of_range_subset (hagree i)
  obtain ⟨G, hG, hGa⟩ := exists_isClosedOn_eq_on_small hU
    (O := F.toLink.freeRegion S τ Δ (min ε₀ ε₁) ρ R) (fun x hx => by
      rcases hx with hx | hx
      · obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1
          (hsub (thickening_mono (min_le_right _ _) _ hx))
        exact ⟨some ⟨i, hi⟩, (h.range_puncturedTube hΔ ⟨i, hi⟩).ge hm⟩
      · exact ⟨none, hx⟩) hclosed
  refine ⟨G, hG, fun γ hγ hγc hγp havoid ρ' hρ' p hp => ?_⟩
  have hρ'0 : 0 < ρ' := by linarith [hρ'.1]
  have hpO : ∀ z, p z ∈ Osh := fun z => by
    obtain ⟨b, rfl⟩ := Circle.exp_surjective z
    have e := hp (b / (2 * π))
    rw [show 2 * π * (b / (2 * π)) = b by field_simp] at e
    refine ⟨?_, ?_⟩
    · rw [e, Link.norm_smul_toSphereThree hρ'0.le]
      exact hρ'.1
    · rintro ⟨l, hl, t, w, hw, s, hs, e'⟩
      rw [e] at e'
      exact havoid l hl (b / (2 * π)) t w hw
        (Link.smul_toSphereThree_inj hρ'0 (le_trans (by positivity) hs.1) e').2
  let p' : C(Circle, ↥Osh) := ⟨fun z => ⟨p z, hpO z⟩, p.continuous.subtype_mk _⟩
  have hr : range (circleEdge p) ⊆ U none := range_subset_iff.2 fun t => hpO _
  rw [hGa none _ hr]
  show (if range (circleEdge p) ⊆ Osh then _ else _) = _
  rw [if_pos (show range (circleEdge p) ⊆ Osh from hr),
    show circleEdge p = ι.comp (circleEdge p') from rfl]
  show boxPullback ι _ _ = _
  rw [boxPullback_comp hι.injective]
  exact hu₀v γ hγ hγc hγp (P.comp p') fun t => hPv _ ρ' _ hρ'0 (hp t)

end SpatialFramedLink

end Canon

end
