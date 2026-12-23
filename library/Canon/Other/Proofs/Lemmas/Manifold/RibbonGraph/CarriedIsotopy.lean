import Canon.Other.Proofs.Lemmas.Analysis.SquareIsotopy.Interior
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Reparameter

/-!
# Graphs carried by the identity are isotopic

If the identity carries one closed ribbon graph onto another, the two are isotopic: the homotopy
of framings, the straight homotopy of the parameters of the strands, and isotopies of the changes
of parameter of the coupons are families of closed graphs.

## Main results

* `Canon.EmbeddedRibbonGraph.IsCarriedBy.isIsotopic`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The straight homotopy from a change of parameter of the circle to the identity. -/
def CircleReparam.toId (h : CircleReparam) (s : ℝ) : CircleReparam where
  toFun t := h.toFun t + Real.smoothTransition s * (t - h.toFun t)
  smooth := h.smooth.add (contDiff_const.mul (contDiff_id.sub h.smooth))
  deriv_pos t := by
    have hd : HasDerivAt (fun t => h.toFun t + Real.smoothTransition s * (t - h.toFun t))
        (deriv h.toFun t + Real.smoothTransition s * (1 - deriv h.toFun t)) t :=
      (h.differentiable t).hasDerivAt.add
        (((hasDerivAt_id t).sub (h.differentiable t).hasDerivAt).const_mul _)
    rw [hd.deriv]
    rcases (Real.smoothTransition.le_one s).eq_or_lt with e | e
    · rw [e]; linarith
    · nlinarith [mul_pos (sub_pos.2 e) (h.deriv_pos t), Real.smoothTransition.nonneg s]
  map_add_one t := by
    show h.toFun (t + 1) + _ * (t + 1 - h.toFun (t + 1)) = _
    rw [h.map_add_one]
    ring

/-- The straight homotopy from a change of parameter of the interval to the identity. -/
def IntervalReparam.toId (h : IntervalReparam) (s : ℝ) : IntervalReparam where
  toFun t := h.toFun t + Real.smoothTransition s * (t - h.toFun t)
  smooth := h.smooth.add (contDiff_const.mul (contDiff_id.sub h.smooth))
  deriv_pos t := by
    have hd : HasDerivAt (fun t => h.toFun t + Real.smoothTransition s * (t - h.toFun t))
        (deriv h.toFun t + Real.smoothTransition s * (1 - deriv h.toFun t)) t :=
      (h.differentiable t).hasDerivAt.add
        (((hasDerivAt_id t).sub (h.differentiable t).hasDerivAt).const_mul _)
    rw [hd.deriv]
    rcases (Real.smoothTransition.le_one s).eq_or_lt with e | e
    · rw [e]; linarith
    · nlinarith [mul_pos (sub_pos.2 e) (h.deriv_pos t), Real.smoothTransition.nonneg s]
  map_zero := by simp [h.map_zero]
  map_one := by simp [h.map_one]
  surjective y := by
    obtain ⟨x, hx⟩ := h.surjective y
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    obtain ⟨z, -, hz⟩ := intermediate_value_uIcc (a := x) (b := y)
      (f := fun t => h.toFun t + Real.smoothTransition s * (t - h.toFun t))
      (h.smooth.continuous.add (continuous_const.mul
        (continuous_id.sub h.smooth.continuous))).continuousOn (show y ∈ uIcc _ _ by
        rw [hx]
        rcases le_total x y with hxy | hxy
        · refine mem_uIcc.2 (.inl ⟨by nlinarith, ?_⟩)
          nlinarith [h.strictMono.monotone hxy]
        · refine mem_uIcc.2 (.inr ⟨?_, by nlinarith⟩)
          nlinarith [h.strictMono.monotone hxy])
    exact ⟨z, hz⟩

/-- Of two isotopic changes of parameter both or neither agree on the square with a smooth one. -/
theorem IsSquareIsotopic.agrees_iff {P : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ × ℝ}
    (h : IsSquareIsotopic P a b) : (∃ a', IsSquareDiffeo P a' ∧ EqOn a' a paramSquare) ↔
      ∃ b', IsSquareDiffeo P b' ∧ EqOn b' b paramSquare := by
  induction h with
  | rel a b h =>
    obtain ⟨f, -, hf, h0, h1⟩ := h
    exact ⟨fun _ => ⟨f 1, hf 1, h1⟩, fun _ => ⟨f 0, hf 0, h0⟩⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

namespace ClosedEmbeddedRibbonGraph

variable {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- The coupons of a graph may be given other parameters. -/
theorem exists_hasPieces_coupons {R : Fin T.1.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ c, IsSquareDiffeo (range (T.1.label c).portPoint) (R c)) :
    ∃ S : ClosedEmbeddedRibbonGraph κ Coupon I M,
      S.1.HasPieces T.1 T.1.loop T.1.edge fun c => T.1.coupon c ∘ R c :=
  T.exists_hasPieces_reparameter (fun _ => CircleReparam.id) (fun _ => IntervalReparam.id) hR
    T.1.isFramedLinkBand.smooth T.1.isFramedLinkBand.periodic (fun _ _ => rfl)
    (fun i t => by
      have := T.1.isFramedLinkBand.independent i t
      show LinearIndependent ℝ
        ![(mfderivWithin 𝓘(ℝ) I (T.1.curve (.inl i)) univ t (1 : ℝ) : E), (T.1.loop i t).2]
      rw [mfderivWithin_univ]
      exact this)
    T.1.smooth_edge (fun _ _ _ => rfl) (fun i t ht => T.1.independent_edge i t ht)
    fun _ _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩

/-- Graphs whose parameters on one coupon are isotopic are isotopic. -/
theorem isIsotopic_of_isSquareIsotopic {c : Fin T.1.numCoupons}
    {R : Fin T.1.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ d, IsSquareDiffeo (range (T.1.label d).portPoint) (R d)) {a b : ℝ × ℝ → ℝ × ℝ}
    (h : IsSquareIsotopic (range (T.1.label c).portPoint) a b)
    (ha : ∃ a', IsSquareDiffeo (range (T.1.label c).portPoint) a' ∧ EqOn a' a paramSquare)
    {A B : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (hA : A.1.HasPieces T.1 T.1.loop T.1.edge fun d => T.1.coupon d ∘ update R c a d)
    (hB : B.1.HasPieces T.1 T.1.loop T.1.edge fun d => T.1.coupon d ∘ update R c b d) :
    A.IsIsotopic B := by
  classical
  have hup : ∀ {f : ℝ × ℝ → ℝ × ℝ}, IsSquareDiffeo (range (T.1.label c).portPoint) f →
      ∀ d, IsSquareDiffeo (range (T.1.label d).portPoint) (update R c f d) := fun {f} hf d => by
    rcases eq_or_ne d c with rfl | hd
    · rwa [update_self]
    · rw [update_of_ne hd]
      exact hR d
  have hsq : ∀ {f g : ℝ × ℝ → ℝ × ℝ}, EqOn f g paramSquare → ∀ d, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      T.1.coupon d (update R c f d p) = T.1.coupon d (update R c g d p) := fun {f g} e d p hp => by
    rcases eq_or_ne d c with rfl | hd
    · simp only [update_self, e hp]
    · simp only [update_of_ne hd]
  induction h generalizing A B with
  | rel a b h =>
    obtain ⟨f, hf, hd, h0, h1⟩ := h
    refine T.isIsotopic_of_pieceFamily (l := fun i q => T.1.loop i q.2)
      (e := fun i q => T.1.edge i q.2) (c := fun d q => T.1.coupon d (update R c (f q.1) d q.2))
      (fun i => (T.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff)
      (fun i => (T.1.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
      (fun d => (T.1.smooth_coupon d).comp ?_) (fun s => exists_hasPieces_coupons (hup (hd s)))
      (hA.congr (fun _ _ => rfl) (fun _ _ _ => rfl) (hsq h0.symm))
      (hB.congr (fun _ _ => rfl) (fun _ _ _ => rfl) (hsq h1.symm))
    refine contMDiff_iff_contDiff.2 ?_
    rcases eq_or_ne d c with rfl | hdc
    · simpa [update_self] using hf
    · simp only [update_of_ne hdc]
      exact (hR d).smooth.comp contDiff_snd
  | refl a =>
    refine T.isIsotopic_of_pieceFamily (l := fun i q => T.1.loop i q.2)
      (e := fun i q => T.1.edge i q.2)
      (c := fun d q => T.1.coupon d (update R c ha.choose d q.2))
      (fun i => (T.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff)
      (fun i => (T.1.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
      (fun d => ((T.1.smooth_coupon d).comp
        (contMDiff_iff_contDiff.2 (hup ha.choose_spec.1 d).smooth)).comp contDiff_snd.contMDiff)
      (fun s => exists_hasPieces_coupons (hup ha.choose_spec.1))
      (hA.congr (fun _ _ => rfl) (fun _ _ _ => rfl) (hsq ha.choose_spec.2.symm))
      (hB.congr (fun _ _ => rfl) (fun _ _ _ => rfl) (hsq ha.choose_spec.2.symm))
  | symm a b hab ih =>
    exact Relation.EqvGen.symm _ _ (ih ((IsSquareIsotopic.agrees_iff hab).2 ha) hB hA)
  | trans a m b ham _ ih ih' =>
    obtain ⟨m', hm, hme⟩ := (IsSquareIsotopic.agrees_iff ham).1 ha
    obtain ⟨S, hS⟩ := exists_hasPieces_coupons (hup hm)
    have hS' := hS.congr (fun _ _ => rfl) (fun _ _ _ => rfl) (hsq hme)
    exact .trans _ _ _ (ih ha hA hS') (ih' ⟨m', hm, hme⟩ hS' hB)

/-- A graph with other parameters on the coupons is isotopic to the graph. -/
theorem isIsotopic_coupons {R : Fin T.1.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ c, IsSquareDiffeo (range (T.1.label c).portPoint) (R c))
    {A : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (hA : A.1.HasPieces T.1 T.1.loop T.1.edge fun c => T.1.coupon c ∘ R c) : A.IsIsotopic T := by
  classical
  suffices ∀ (s : Finset (Fin T.1.numCoupons)), ∀ (Q : Fin T.1.numCoupons → ℝ × ℝ → ℝ × ℝ),
      (∀ c, IsSquareDiffeo (range (T.1.label c).portPoint) (Q c)) → (∀ c ∉ s, Q c = id) →
      ∀ B : ClosedEmbeddedRibbonGraph κ Coupon I M,
        B.1.HasPieces T.1 T.1.loop T.1.edge (fun c => T.1.coupon c ∘ Q c) → B.IsIsotopic T from
    this Finset.univ R hR (fun c hc => absurd (Finset.mem_univ c) hc) A hA
  intro s
  induction s using Finset.induction with
  | empty =>
    intro Q _ hQ B hB
    refine Relation.EqvGen.symm _ _ (.rel _ _ (IsotopyStep.of_hasPieces ?_))
    exact hB.congr (fun _ _ => rfl) (fun _ _ _ => rfl) fun c p _ => by
      simp [hQ c (Finset.notMem_empty c)]
  | insert c s _ ih =>
    intro Q hQd hQ B hB
    have hid : IsSquareDiffeo (range (T.1.label c).portPoint) id :=
      { smooth := contDiff_id
        bijOn := bijOn_id _
        injective_fderiv := fun p _ => by rw [fderiv_id]; exact fun v w e => e
        fixed := fun _ _ => rfl
        mem_side := (T.1.label c).mem_side_portPoint
        axis := fun p _ => ⟨1, one_pos, by rw [fderiv_id]; rfl⟩ }
    have hQd' : ∀ d, IsSquareDiffeo (range (T.1.label d).portPoint) (update Q c id d) := fun d => by
      rcases eq_or_ne d c with rfl | hd
      · rwa [update_self]
      · rw [update_of_ne hd]
        exact hQd d
    obtain ⟨S, hS⟩ := exists_hasPieces_coupons hQd'
    refine .trans _ _ _ (isIsotopic_of_isSquareIsotopic hQd (hQd c).isSquareIsotopic_id
      ⟨Q c, hQd c, eqOn_refl _ _⟩ (by rwa [update_eq_self]) hS) ?_
    refine ih (update Q c id) hQd' (fun d hd => ?_) S hS
    rcases eq_or_ne d c with rfl | hdc
    · rw [update_self]
    · rw [update_of_ne hdc]
      exact hQ d (by simp [hdc, hd])

end ClosedEmbeddedRibbonGraph

namespace EmbeddedRibbonGraph

variable {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- The change of parameter of a coupon that the identity carries keeps the axes at the places. -/
theorem isSquareDiffeo_of_isCarriedBy {eE : Fin T.1.numEdges ≃ Fin T'.1.numEdges}
    {eC : Fin T.1.numCoupons ≃ Fin T'.1.numCoupons} {c : Fin T.1.numCoupons}
    (hlab : T'.1.label (eC c) = T.1.label c) {ρ : ℝ × ℝ → ℝ × ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hb : BijOn ρ paramSquare paramSquare)
    (hfix : EqOn ρ id (paramSquareCorners ∪ range (T.1.label c).portPoint))
    (hp : ∀ p ∈ paramSquare, T.1.coupon c p = T'.1.coupon (eC c) (ρ p))
    {k : Fin T.1.numEdges → IntervalReparam}
    (hk : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      T.1.curve (.inr i) t = T'.1.curve (.inr (eE i)) ((k i).toFun t)) :
    IsSquareDiffeo (range (T.1.label c).portPoint) ρ := by
  have hd : ∀ q ∈ paramSquare, ∀ v : ℝ × ℝ,
      (differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c) q v : E) =
        differential 𝓘(ℝ, ℝ × ℝ) I (T'.1.coupon (eC c)) (ρ q) (fderiv ℝ ρ q v) := fun q hq v => by
    have hu := uniqueMDiffOn_unitSquare q hq
    refine Eq.trans ?_ (T'.1.differential_coupon_comp (eC c) (hρ.differentiable (by simp)) q v)
    exact DFunLike.congr_fun ((mfderivWithin_eq_mfderiv hu
      ((T.1.smooth_coupon c).mdifferentiable (by simp) q)).symm.trans
      ((mfderivWithin_congr (f₁ := T.1.coupon c) (f := T'.1.coupon (eC c) ∘ ρ) hp (hp q hq)).trans
        (mfderivWithin_eq_mfderiv hu (((T'.1.smooth_coupon (eC c)).comp
          (contMDiff_iff_contDiff.2 hρ)).mdifferentiable (by simp) q)))) v
  refine ⟨hρ, hb, fun q hq v w hvw => T.1.immersed_coupon c q hq
    ((hd q hq v).trans ((congrArg _ hvw).trans (hd q hq w).symm)), hfix,
    (T.1.label c).mem_side_portPoint, ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨⟨i, b⟩, hx⟩ := T.1.endpoint.surjective (Sum.inl ⟨c, p⟩)
  obtain ⟨-, -, hat, a, _, ha, -, hv, -⟩ := T.1.attached i b c p hx
  obtain ⟨⟨c', q⟩, hx'⟩ := T'.1.exists_endpoint_eq_inl T'.2 (eE i, b)
  obtain ⟨-, -, hat', a', _, ha', -, hv', -⟩ := T'.1.attached (eE i) b c' q hx'
  set x := (T.1.label c).portPoint p
  have hmem : x ∈ paramSquare := (T.1.label c).portPoint_mem p
  have hρx : ρ x = x := hfix (.inr ⟨p, rfl⟩)
  have hkb : (k i).toFun ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
    fin_cases b <;> simp [(k i).map_zero, (k i).map_one]
  have hpt : (T'.1.edge (eE i) ((b : ℕ) : ℝ)).proj = T'.1.coupon (eC c) x := by
    have h1 := hk i _ (arcEnd_mem_Icc b)
    rw [hkb] at h1
    exact h1.symm.trans (hat.trans ((hp x hmem).trans (by rw [hρx])))
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (T'.1.injOn_coupon
    (x₁ := (c', (T'.1.label c').portPoint q)) (x₂ := (eC c, x))
    ((T'.1.label c').portPoint_mem q) hmem (hat'.symm.trans hpt))
  dsimp only at e₁
  subst e₁
  obtain ⟨q₀, hq₀, hq₀'⟩ : ∃ q₀ : (T'.1.label (eC c)).Port,
      (T'.1.label (eC c)).portPoint q₀ = x ∧
        (T'.1.label (eC c)).portEnd q₀ = (T.1.label c).portEnd p := by
    rw [hlab]
    exact ⟨p, rfl, rfl⟩
  obtain rfl : q = q₀ := (T'.1.label (eC c)).portPoint_injective (e₂.trans hq₀.symm)
  set m := deriv (k i).toFun ((b : ℕ) : ℝ)
  have hm : 0 < m := (k i).deriv_pos _
  rw [hq₀'] at ha'
  have hpos : 0 < m * a' / a := by
    split at ha <;> rename_i hs <;> simp only [hs, ↓reduceIte] at ha'
    · exact div_pos (mul_pos hm ha') ha
    · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hm (neg_pos.1 ha')) (neg_pos.1 ha)
  refine ⟨m * a' / a, hpos, ?_⟩
  let D : ℝ × ℝ →L[ℝ] E := differential 𝓘(ℝ, ℝ × ℝ) I (T'.1.coupon (eC c)) x
  have hD : Injective D := T'.1.immersed_coupon (eC c) x hmem
  have h1 : (T.1.velocity (.inr i) ((b : ℕ) : ℝ) : E) = a • D (fderiv ℝ ρ x (0, 1)) := by
    refine hv.trans ?_
    rw [hd x hmem (0, 1), hρx]
  have h2 : (T'.1.velocity (.inr (eE i)) ((b : ℕ) : ℝ) : E) = a' • D (0, 1) := by
    exact hv'.trans (congrArg (fun y => a' •
      (differential 𝓘(ℝ, ℝ × ℝ) I (T'.1.coupon (eC c)) y (0, 1) : E)) e₂)
  have h3 : (T.1.velocity (.inr i) ((b : ℕ) : ℝ) : E) =
      m • T'.1.velocity (.inr (eE i)) ((b : ℕ) : ℝ) := by
    have e₀ := T'.1.velocity_reparameter (.inr (eE i)) (γ := T.1.curve (.inr i))
      (k i).differentiable (fun u hu => (k i).mem_Icc hu) (hk i) (arcEnd_mem_Icc b)
    rw [hkb] at e₀
    exact e₀
  have ha0 : a ≠ 0 := fun e => by simp [e] at hpos
  have h4 : a • fderiv ℝ ρ x (0, 1) = (m * a') • ((0 : ℝ), (1 : ℝ)) := hD (by
    rw [map_smul, map_smul]
    exact (h1.symm.trans h3).trans (by rw [h2, smul_smul]))
  rw [← eq_inv_smul_iff₀ ha0] at h4
  rw [h4, Prod.smul_mk, Prod.smul_mk]
  simp [div_eq_inv_mul]

/-- **Closed graphs carried onto each other by the identity are isotopic.** -/
theorem IsCarriedBy.isIsotopic (h : IsCarriedBy id T.1 T'.1) : T.IsIsotopic T' := by
  obtain ⟨eL, eE, eC, hcL, hcE, hlab, hc, hl, he⟩ := h
  choose ρ hρ hρb hρf hρp using hc
  choose hC FL HL hper using hl
  choose hI FE HE using he
  -- the pieces in the numbering of `T'`
  have hR : ∀ d, IsSquareDiffeo (range (T'.1.label d).portPoint) (ρ (eC.symm d)) := fun d => by
    obtain ⟨c, rfl⟩ := eC.surjective d
    rw [eC.symm_apply_apply, hlab]
    exact isSquareDiffeo_of_isCarriedBy (eC := eC) (hlab c) (hρ c) (hρb c) (hρf c) (hρp c)
      fun i t ht => (HE i).1 t ht
  set R := fun d => ρ (eC.symm d)
  set hl' : Fin T'.1.numLoops → CircleReparam := fun j => hC (eL.symm j)
  set he' : Fin T'.1.numEdges → IntervalReparam := fun j => hI (eE.symm j)
  set F : Fin T'.1.numLoops → ℝ × ℝ → TangentBundle I M := fun j => FL (eL.symm j)
  set G : Fin T'.1.numEdges → ℝ × ℝ → TangentBundle I M := fun j => FE (eE.symm j)
  have HL' : ∀ j, CarriesStrand id T.1 T'.1 (.inl (eL.symm j)) (.inl j) (hl' j).toFun ∅ (F j) :=
    fun j => by simpa [hl', F] using HL (eL.symm j)
  have HE' : ∀ j, CarriesStrand id T.1 T'.1 (.inr (eE.symm j)) (.inr j) (he' j).toFun {0, 1}
      (G j) := fun j => by simpa [he', G] using HE (eE.symm j)
  let σ := Real.smoothTransition
  have hσ : ∀ x, σ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
    contMDiff_iff_contDiff.2
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hRc : ∀ d, ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) I ∞ fun q : ℝ × (ℝ × ℝ) =>
      T'.1.coupon d (R d q.2) := fun d =>
    ((T'.1.smooth_coupon d).comp (contMDiff_iff_contDiff.2 (hR d).smooth)).comp
      contDiff_snd.contMDiff
  have hend : ∀ (k : IntervalReparam) (b : Fin 2), k.toFun ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) :=
    fun k b => by fin_cases b <;> simp [k.map_zero, k.map_one]
  -- the end of the deformation of the framings
  have hfin : ∀ (e' : T'.1.Strand) (e : T.1.Strand) (g : ℝ → ℝ) (S : Set ℝ)
      (Φ : ℝ × ℝ → TangentBundle I M), CarriesStrand id T.1 T'.1 e e' g S Φ →
        ∀ t ∈ T.1.domain e, Φ (0, t) = T.1.band e t ∧ Φ (1, t) = T'.1.band e' (g t) := by
    intro e' e g S Φ hΦ t ht
    obtain ⟨c, -, i, b, -⟩ := hΦ
    refine ⟨Bundle.TotalSpace.ext ?_ (heq_of_eq ?_), Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)⟩
    · exact (i 0 (left_mem_Icc.2 zero_le_one) t ht).1.trans (c t ht).symm
    · refine ((b t ht).1).trans ?_
      rw [differential, mfderiv_id]
      rfl
    · exact (i 1 (right_mem_Icc.2 zero_le_one) t ht).1
    · exact (b t ht).2
  -- the framings
  obtain ⟨S₁, hS₁⟩ := T'.exists_hasPieces_reparameter hl' he' hR
    (l := fun j t => T'.1.loop j ((hl' j).toFun t))
    (e := fun j t => T'.1.edge j ((he' j).toFun t))
    (fun j => (T'.1.isFramedLinkBand.smooth j).comp (contMDiff_iff_contDiff.2 (hl' j).smooth))
    (fun j t => by
      show T'.1.loop j ((hl' j).toFun (t + 1)) = _
      rw [(hl' j).map_add_one]
      exact T'.1.isFramedLinkBand.periodic j _)
    (fun _ _ => rfl)
    (fun j t => by
      show LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) I (T'.1.curve (.inl j)) univ
        ((hl' j).toFun t) (1 : ℝ) : E), (T'.1.loop j ((hl' j).toFun t)).2]
      rw [mfderivWithin_univ]
      exact T'.1.isFramedLinkBand.independent j _)
    (fun j => (T'.1.smooth_edge j).comp (contMDiff_iff_contDiff.2 (he' j).smooth).contMDiffOn
      fun t ht => (he' j).mem_Icc ht)
    (fun _ _ _ => rfl) (fun j t ht => T'.1.independent_edge j _ ((he' j).mem_Icc ht))
    (fun j b => ⟨1, one_pos, by rw [hend]; exact (one_smul ℝ _).symm⟩)
  have step₁ : T.IsIsotopic S₁ := by
    refine T'.isIsotopic_of_pieceFamily (l := fun j q => F j (σ q.1, q.2))
      (e := fun j q => G j (σ q.1, q.2)) (c := fun d q => T'.1.coupon d (R d q.2))
      (fun j => ?_) (fun j => ?_) hRc (fun s => ?_) ?_ ?_
    · exact contMDiffOn_univ.1 ((HL' j).2.1.comp hτ.contMDiffOn
        fun q _ => ⟨hσ _, mem_univ _⟩)
    · exact (HE' j).2.1.comp hτ.contMDiffOn fun q hq => ⟨hσ _, hq.2⟩
    · refine T'.exists_hasPieces_reparameter hl' he' hR (fun j => ?_) (fun j t => ?_)
        (fun j t => ((HL' j).2.2.1 _ (hσ s) t (mem_univ t)).1)
        (fun j t => ((HL' j).2.2.1 _ (hσ s) t (mem_univ t)).2) (fun j => ?_)
        (fun j t ht => ((HE' j).2.2.1 _ (hσ s) t ht).1)
        (fun j t ht => ((HE' j).2.2.1 _ (hσ s) t ht).2) fun j b => ?_
      · exact contMDiffOn_univ.1 ((HL' j).2.1.comp
          (contDiff_prodMk_right (σ s)).contMDiff.contMDiffOn fun q _ => ⟨hσ _, mem_univ _⟩)
      · exact hper (eL.symm j) (σ s) t
      · exact (HE' j).2.1.comp (contDiff_prodMk_right (σ s)).contMDiff.contMDiffOn
          fun q hq => ⟨hσ _, hq⟩
      · have hb : ((b : ℕ) : ℝ) ∈ ({0, 1} : Set ℝ) := by fin_cases b <;> simp
        obtain ⟨a₁, ha₁, e₁⟩ := (HE' j).2.2.2.2 _ (hσ s) _ hb
        obtain ⟨a₂, ha₂, e₂⟩ := (HE' j).2.2.2.2 1 (right_mem_Icc.2 zero_le_one) _ hb
        have e₃ := ((HE' j).2.2.2.1 _ (arcEnd_mem_Icc b)).2
        rw [hend] at e₃
        have key : ∀ v : E, a₁ • v = (a₁ / a₂) • a₂ • v := fun v => by
          rw [smul_smul, div_mul_cancel₀ _ ha₂.ne']
        exact ⟨a₁ / a₂, div_pos ha₁ ha₂, e₁.trans ((key _).trans
          (congrArg (fun v : E => (a₁ / a₂) • v) (e₂.symm.trans e₃)))⟩
    · refine ⟨eL.symm, eE.symm, eC.symm, fun j => ?_, fun j => ?_, fun d => ?_, fun j t => ?_,
        fun j t ht => ?_, fun d p hp => ?_⟩
      · simpa using (hcL (eL.symm j)).symm
      · simpa using (hcE (eE.symm j)).symm
      · simpa using (hlab (eC.symm d)).symm
      · show _ = F j (σ 0, t)
        rw [show σ 0 = 0 from Real.smoothTransition.zero]
        exact (hfin _ _ _ _ _ (HL' j) t (mem_univ t)).1.symm
      · show _ = G j (σ 0, t)
        rw [show σ 0 = 0 from Real.smoothTransition.zero]
        exact (hfin _ _ _ _ _ (HE' j) t ht).1.symm
      · simpa [R] using hρp (eC.symm d) p hp
    · refine hS₁.congr (fun j t => ?_) (fun j t ht => ?_) fun _ _ _ => rfl
      · show _ = F j (σ 1, t)
        rw [show σ 1 = 1 from Real.smoothTransition.one]
        exact (hfin _ _ _ _ _ (HL' j) t (mem_univ t)).2.symm
      · show _ = G j (σ 1, t)
        rw [show σ 1 = 1 from Real.smoothTransition.one]
        exact (hfin _ _ _ _ _ (HE' j) t ht).2.symm
  -- the parameters of the strands
  obtain ⟨S₂, hS₂⟩ := ClosedEmbeddedRibbonGraph.exists_hasPieces_coupons (T := T') hR
  have step₂ : S₁.IsIsotopic S₂ := by
    have hh : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        fun q : ℝ × ℝ => g q.2 + σ q.1 * (q.2 - g q.2) := fun g hg =>
      contMDiff_iff_contDiff.2 ((hg.comp contDiff_snd).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          (contDiff_snd.sub (hg.comp contDiff_snd))))
    refine T'.isIsotopic_of_pieceFamily
      (l := fun j q => T'.1.loop j (((hl' j).toId q.1).toFun q.2))
      (e := fun j q => T'.1.edge j (((he' j).toId q.1).toFun q.2))
      (c := fun d q => T'.1.coupon d (R d q.2)) (fun j => ?_) (fun j => ?_) hRc (fun s => ?_)
      ?_ ?_
    · exact (T'.1.isFramedLinkBand.smooth j).comp (hh _ (hl' j).smooth)
    · exact (T'.1.smooth_edge j).comp (hh _ (he' j).smooth).contMDiffOn
        fun q hq => ((he' j).toId q.1).mem_Icc hq.2
    · refine T'.exists_hasPieces_reparameter (fun j => (hl' j).toId s) (fun j => (he' j).toId s)
        hR (fun j => (T'.1.isFramedLinkBand.smooth j).comp
          (contMDiff_iff_contDiff.2 ((hl' j).toId s).smooth))
        (fun j t => ?_) (fun _ _ => rfl) (fun j t => ?_)
        (fun j => (T'.1.smooth_edge j).comp
          (contMDiff_iff_contDiff.2 ((he' j).toId s).smooth).contMDiffOn
          fun t ht => ((he' j).toId s).mem_Icc ht)
        (fun _ _ _ => rfl)
        (fun j t ht => T'.1.independent_edge j _ (((he' j).toId s).mem_Icc ht))
        fun j b => ⟨1, one_pos, ?_⟩
      · show T'.1.loop j (((hl' j).toId s).toFun (t + 1)) = _
        rw [((hl' j).toId s).map_add_one]
        exact T'.1.isFramedLinkBand.periodic j _
      · show LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) I (T'.1.curve (.inl j)) univ
          (((hl' j).toId s).toFun t) (1 : ℝ) : E), (T'.1.loop j (((hl' j).toId s).toFun t)).2]
        rw [mfderivWithin_univ]
        exact T'.1.isFramedLinkBand.independent j _
      · rw [hend]
        exact (one_smul ℝ _).symm
    · refine hS₁.congr (fun j t => ?_) (fun j t _ => ?_) fun _ _ _ => rfl <;>
        simp [CircleReparam.toId, IntervalReparam.toId]
    · refine hS₂.congr (fun j t => ?_) (fun j t _ => ?_) fun _ _ _ => rfl <;>
        simp [CircleReparam.toId, IntervalReparam.toId]
  exact (step₁.trans _ _ _ step₂).trans _ _ _
    (ClosedEmbeddedRibbonGraph.isIsotopic_coupons hR hS₂)

end EmbeddedRibbonGraph

end Canon

end
