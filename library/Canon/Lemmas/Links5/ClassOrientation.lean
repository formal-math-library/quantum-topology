/-
Coherent orientations over the classes of disks from those of the model operators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.FloerAnalysis.Transverse.ChartEnds
import Canon.Lemmas.Links5.CoherentOrientationExists

/-!
# Orientations over the classes of disks

A coherent orientation of the model operators orients the Cauchy-Riemann operators over the classes
of Whitney disks coherently: at the complex structure these are model operators in frames that are
given along the two tori.

## Main definitions

* `Links5.regauge r G`: the representative `r` of a class of disks in another frame.

## Main results

* `Links5.isInsertionSign_one`: insertions of zeros keep an orientation that splicings keep.
* `Links5.exists_coherentOrientation`: the orientation over the classes of disks.
* `Links5.exists_orientations`: the orientation of a Heegaard diagram.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace Links5

variable {d : ℕ}

/-- The real and the imaginary part of a multiple. -/
theorem smul_eq_re_add_im {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) (v : V) :
    c • v = c.re • v + c.im • Complex.I • v := by
  rw [← Complex.coe_smul c.re, ← Complex.coe_smul c.im, smul_smul, ← add_smul, Complex.re_add_im]

/-- A smooth field of real linear maps that are complex linear is one of complex linear maps. -/
theorem exists_realMaps_eq {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hM : ContDiffOn ℝ ∞ M strip)
    (hI : ∀ p ∈ strip, ∀ w, M p (Complex.I • w) = Complex.I • M p w) :
    ∃ N : ℝ × ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), ContDiffOn ℝ ∞ N strip ∧
      ∀ p ∈ strip, realMaps N p = M p := by
  let ρ : ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) →ₗ[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ ℝ : _ →ₗ[ℝ] _)
  obtain ⟨g, hg⟩ := ρ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun _ _ h => ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
  refine ⟨fun p => g (M p), (LinearMap.toContinuousLinearMap g).contDiff.comp_contDiffOn hM,
    fun p hp => ?_⟩
  have hc : ∀ (c : ℂ) w, M p (c • w) = c • M p w := fun c w => by
    rw [smul_eq_re_add_im, map_add, map_smul, map_smul, hI p hp, ← smul_eq_re_add_im]
  let N : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := ⟨⟨⟨M p, (M p).map_add⟩, hc⟩, (M p).continuous⟩
  have hN : ρ N = M p := rfl
  show ρ (g (M p)) = M p
  rw [← hN]
  exact congrArg ρ (LinearMap.congr_fun hg N)

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
  StripBorder d → ℤ}

/-- An insertion of one zero with constant ends is a splicing. -/
theorem isSplicing_of_isInsertion {a b : Fin d → ℝ} {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {N : ℝ × ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {p : Fin 1 → ℝ × ℝ}
    {v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ} {w : (Fin d → ℂ) →L[ℂ] ℂ} {R : ℝ}
    (h : IsInsertion a b S S' M p v) (hN : ContDiffOn ℝ ∞ N strip)
    (hNM : ∀ q ∈ strip, realMaps N q = M q) (hw : ∀ x, w x = v 0 x)
    (hl : ∀ s t : ℝ, t ≤ -R → M (s, t) = ContinuousLinearMap.id ℝ _)
    (hr : ∀ s t : ℝ, R ≤ t → M (s, t) = TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) s) :
    Published5.IsSplicing N (p 0) w := by
  have hM : ∀ q ∈ strip, ∀ x, N q x = M q x := fun q hq x => DFunLike.congr_fun (hNM q hq) x
  have hp : p 0 ∈ strip := ⟨Ioo_subset_Icc_self (h.interior 0).1, mem_univ _⟩
  have hd : ∀ z x, fderivWithin ℝ N strip (p 0) z x = fderivWithin ℝ M strip (p 0) z x :=
    fun z x => by
      rw [← fderivWithin_realMaps hN hp, fderivWithin_congr (fun q hq => hNM q hq) (hNM _ hp)]
  have hs : ∀ s t, s ∈ Icc (0 : ℝ) 1 → ((s, t) : ℝ × ℝ) ∈ strip := fun s t hs => ⟨hs, mem_univ _⟩
  refine ⟨hN, fun t => ⟨ContinuousLinearMap.ext fun x => ?_, ContinuousLinearMap.ext fun x => ?_⟩,
    ⟨R, fun s hs' t ht => ⟨ContinuousLinearMap.ext fun x => ?_,
      ContinuousLinearMap.ext fun x => ?_⟩⟩, h.interior 0, fun q hq hqp => ?_, fun z => ?_,
    fun x => ?_, ?_⟩
  · rw [hM _ (hs 0 t (by simp)), (h.edges t).1]
    rfl
  · rw [hM _ (hs 1 t (by simp)), (h.edges t).2]
    rfl
  · rw [hM _ (hs s t hs'), hM _ (hs s R hs'), hr s t ht, hr s R le_rfl]
  · rw [hM _ (hs s _ hs'), hM _ (hs s _ hs'), hl s _ (neg_le_neg ht), hl s _ le_rfl]
  · rw [show (N q : (Fin d → ℂ) → Fin d → ℂ) = M q from funext (hM q hq)]
    exact h.bijective q hq fun ⟨k, hk⟩ => hqp (by rw [← hk, Subsingleton.elim k 0])
  · obtain ⟨x, hx⟩ := h.surjective 0 z
    exact ⟨x, (hw x).trans hx⟩
  · rw [hw, h.eq_zero_iff, show (N (p 0) : (Fin d → ℂ) → Fin d → ℂ) = M (p 0) from funext (hM _ hp)]
  · obtain ⟨x, hx, h1, h2⟩ := h.simpleZero 0
    exact ⟨x, (hM _ hp x).trans hx, by rwa [hd, hw], by rw [hd, hd, hw, hw, h2]⟩

/-- **Insertions of zeros keep an orientation** of the normal forms that splicings keep. -/
theorem isInsertionSign_one (hs : IsSignSystem sgn) (hsph : IsSplicingInvariant sgn)
    {a b : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) {n : ℕ}
    {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (h : IsInsertion a b S S' M p v) :
    IsInsertionSign (sgn a b) (sgn a (shiftEnd n b)) S S' M p v 1 := by
  rcases d.eq_zero_or_pos with rfl | hd
  · obtain rfl : n = 0 := h.eq_zero_or.resolve_right fun hd => hd rfl
    rw [show shiftEnd ((0 : ℕ) : ℤ) b = b by simp [shiftEnd_zero]]
    exact h.isInsertionSign_one ha hb (hs.isModelSign a b ha hb)
  have := NeZero.mk hd.ne'
  obtain ⟨η, hη⟩ := exists_isUnitInsertionSign hs
  -- the sign of the insertions of one zero, from one with constant ends
  have hη1 : (η : ℤ) = 1 := by
    obtain ⟨R, T, T', N, q, u, f, Q, hI, -, -, hl, hr, hQ, hf, hg⟩ := exists_static_insertion ha hb
    obtain ⟨N', hN', hNN⟩ := exists_realMaps_eq hI.contDiffOn hI.map_smul_I
    have hu : ∀ (c : ℂ) x, u 0 (c • x) = c • u 0 x := fun c x => by
      rw [smul_eq_re_add_im, map_add, map_smul, map_smul, hI.apply_smul_I, ← smul_eq_mul,
        ← smul_eq_re_add_im]
    let w : (Fin d → ℂ) →L[ℂ] ℂ := ⟨⟨⟨u 0, (u 0).map_add⟩, hu⟩, (u 0).continuous⟩
    have hsec : ∀ ξ : ℝ × ℝ → Fin d → ℂ, (∀ p ∉ strip, ξ p = 0) →
        (fun p => N' p (ξ p)) = fun p => N p (ξ p) := fun ξ hξ => funext fun p => by
      by_cases hp : p ∈ strip
      · exact DFunLike.congr_fun (hNN p hp) (ξ p)
      · rw [hξ p hp, map_zero, map_zero]
    have e : StripRep.sphereSumBorder f (realMaps N') Q (fun _ : Fin 1 => q 0)
        (fun _ => w.restrictScalars ℝ) = StripRep.sphereSumBorder f N Q q u := by
      have e1 : (fun j p => realMaps N' p (f.ψ j p)) = fun j p => N p (f.ψ j p) :=
        funext fun j => hsec _ (hf.1 j).1
      have e2 : (fun _ : Fin 1 => q 0) = q := funext fun k => congrArg q (Subsingleton.elim 0 k)
      have e3 : (fun _ : Fin 1 => w.restrictScalars ℝ) = u :=
        funext fun k => Subsingleton.elim 0 k ▸ rfl
      show Border.append (⟨f.m, f.n, fun j p => realMaps N' p (f.ψ j p), Q, f.M⟩ : StripBorder d)
        (cokernelBorder (fun _ => q 0) fun _ => w.restrictScalars ℝ) = _
      rw [e1, e2, e3]
      rfl
    have h1 := hη a b ha hb T T' N q u hI f Q hQ hf hg
    have h2 := hsph a b a _ ha hb ha (hb.shiftEnd 1) T T' N' (q 0) w f Q hI.potential
      (by simpa using hI.potential') (isSplicing_of_isInsertion hI hN' hNN (fun _ => rfl) hl hr)
      (fun ξ hξ => by
        rw [hsec ξ hξ.1.1, hI.operator_comp ξ hξ]
        exact (hsec _ fun p hp => if_neg hp).symm)
      (fun ξ hξ => by rw [hsec ξ hξ.1.1, hQ ξ hξ]) hf (e ▸ hg)
    rw [e, h1] at h2
    rcases (hs.isModelSign a b ha hb).eq_one_or _ _ hI.potential hf with e | e <;> rw [e] at h2 <;>
      linarith
  intro f Q hf hQ
  have key := sign_insertion_eq_pow ha hb (sgn := fun k => sgn a (shiftEnd k b)) (η := 1)
    (fun k => hs.isModelSign a _ ha (hb.shiftEnd k)) (fun k T T' N q u hI g P hP hg hg' => ?_) h
    hQ.eq hf (h.isFraming_of_isLift ha hb hf hQ)
  · simpa [shiftEnd_zero] using key
  · have := hη a _ ha (hb.shiftEnd k) T T' N q u hI g P hP hg hg'
    rwa [hη1, shiftEnd_add, add_comm 1 k] at this

/-- A border read without a change. -/
theorem changeBorder_id (f : StripBorder d) :
    changeBorder (fun _ => .id ℝ _) (fun _ => Ring.inverse (.id ℝ _)) f = f := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have h1 : Ring.inverse (ContinuousLinearMap.id ℝ (Fin d → ℂ)) = .id ℝ _ := Ring.inverse_one _
  rw [h1]
  rfl

section Classes

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The representative `r` in the frame changed by `G`. -/
def regauge (r : StripRep d X) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : StripRep d X :=
  (r.map, fun p => (r.frame p).comp (G p), fun p => (Ring.inverse (G p)).comp (r.coframe p),
    gaugePotential r G)

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Without a change the potential stays the same. -/
theorem gaugePotential_id (r : StripRep d X) :
    gaugePotential r (fun _ => .id ℝ _) = r.potential := funext fun p => by
  have h1 : Ring.inverse (ContinuousLinearMap.id ℝ (Fin d → ℂ)) = 1 := Ring.inverse_one _
  have h2 : ∀ z, fderivWithin ℝ (fun _ : ℝ × ℝ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) strip p z =
      0 := fun z => by rw [fderivWithin_const_apply]; rfl
  rw [gaugePotential, h1, h2, h2]
  refine ContinuousLinearMap.ext fun v => ?_
  simp

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {F : FramedTori (d := d) Tα Tβ} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- In the new frame no change is left to be made. -/
theorem isGauge_regauge (hG : IsGauge F r x y k G) :
    IsGauge F (regauge r G) x y k fun _ => .id ℝ _ where
  contDiffOn := contDiffOn_const
  bijective _ _ := Function.bijective_id
  map_smul_I := hG.map_smul_I
  edge_zero := hG.edge_zero
  edge_one := hG.edge_one
  left := hG.left
  right := hG.right

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- An end of a representative in a new frame that tends to a rotated one. -/
theorem hasEnd_regauge {z : X} {σ : ℤˣ} (h : r.HasEnd z σ) {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsUnit B) {θ : Fin d → ℝ}
    (hG : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
      (fun s => B.comp (TR.endRotation θ s)) σ)
    (hS : ConvergesAtEnd (gaugePotential r G) (fun _ => diagI θ) σ) :
    (regauge r G).HasEnd z σ := by
  obtain ⟨-, -, -, -, hsrc, hmap, -, -⟩ := h
  have hu : ∀ s, IsUnit (B * TR.endRotation θ s) := fun s => hB.mul (isUnit_endRotation θ s)
  refine ⟨fun s => B * TR.endRotation θ s, fun s => Ring.inverse (B * TR.endRotation θ s),
    fun s _ => ⟨Ring.mul_inverse_cancel _ (hu s), Ring.inverse_mul_cancel _ (hu s)⟩,
    contDiffOn_const.mul (contDiffOn_rotation θ), hsrc, hmap, hG,
    Transverse.convergesAtEnd_congr hS fun s hs => ?_⟩
  show Ring.inverse _ * derivWithin (fun s => B * TR.endRotation θ s) (Icc 0 1) s = diagI θ
  have hc : diagI θ * TR.endRotation θ s = TR.endRotation θ s * diagI θ :=
    ContinuousLinearMap.ext fun v => funext fun j => by
      simp [diagI, CR.diagTerm_apply]
      ring
  rw [derivWithin_const_mul _
    (((TR.contDiff_endRotation θ (n := 1)).differentiable (by simp) s).differentiableWithinAt),
    derivWithin_endRotation θ hs, hc, ← mul_assoc]
  exact Ring.inverse_mul_cancel_left _ _ (hu s)

/-- A representative in a frame given along the tori is one over the same class. -/
theorem isOver_regauge [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hr : r.IsOver φ)
    (hG : IsGauge F r x y k G) : (regauge r G).IsOver φ := by
  have hS := hG.isPotential hr
  have hxy := mem_inter_of_isOver hr
  have hedge := map_edge_mem hr
  have hu : ∀ p ∈ strip, IsUnit (G p) := fun p hp =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (hG.bijective p hp)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
  refine ⟨h1, fun p hp => ⟨?_, ?_⟩, ?_, hS.contDiffOn, fun t => ⟨?_, ?_⟩,
    hasEnd_regauge h6 (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x hxy.1.2))
      hG.left hS.left,
    hasEnd_regauge h7 (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β y hxy.2.2))
      hG.right hS.right⟩
  · show r.frame p * G p * (Ring.inverse (G p) * r.coframe p) = 1
    rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ (hu p hp)]
    exact (h2 p hp).1
  · show Ring.inverse (G p) * r.coframe p * (r.frame p * G p) = 1
    rw [mul_assoc, ← mul_assoc (r.coframe p), show r.coframe p * r.frame p = 1 from (h2 p hp).2,
      one_mul, Ring.inverse_mul_cancel _ (hu p hp)]
  · refine h3.comp (t := strip ×ˢ univ) (g := fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
      (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, G a.1 a.2)) (contMDiffOn_iff_contDiffOn.2 ?_)
      fun a ha => ⟨ha.1, mem_univ _⟩
    exact contDiffOn_fst.prodMk ((hG.contDiffOn.comp contDiffOn_fst fun a ha => ha.1).clm_apply
      contDiffOn_snd)
  · rw [show ((regauge r G).frame (1, t) : (Fin d → ℂ) → Fin d → ℂ) = F.frameα (r.map (1, t)) from
      funext (hG.edge_one t)]
    exact F.image_α _ (hedge t).1
  · rw [show ((regauge r G).frame (0, t) : (Fin d → ℂ) → Fin d → ℂ) = F.frameβ (r.map (0, t)) from
      funext (hG.edge_zero t)]
    exact F.image_β _ (hedge t).2

/-- At the complex structure the operator in a complex linear frame is a model operator. -/
theorem operator_complexPath (hr : r.IsOver φ)
    (hI : ∀ p ∈ strip, ∀ v, r.frame p (Complex.I • v) = Complex.I • r.frame p v) :
    r.operator (complexPath d X) = Published5.modelOperator r.potential :=
  funext fun ξ => funext fun p => by
    by_cases hp : p ∈ strip
    · simp only [Published5.modelOperator, StripRep.operator, if_pos hp]
      congr 2
      rw [complexPath_apply, ← hI p hp]
      exact DFunLike.congr_fun (hr.2.1 p hp).2 _
    · simp only [Published5.modelOperator, StripRep.operator, if_neg hp]

variable {E E' : Set (ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A coherent orientation is one for fewer ends. -/
theorem isCoherentOrientation_mono (hE : E' ⊆ E) (h : Published5.IsCoherentOrientation E sgn) :
    Published5.IsCoherentOrientation E' sgn := by
  have hm : ∀ {B b c}, Published5.HasEnds E' B b c → Published5.HasEnds E B b c :=
    fun ⟨hB, hb, hc⟩ => ⟨hB, ⟨hE hb.1, hb.2⟩, hE hc.1, hc.2⟩
  exact
  { eq_one_or := fun B b c f hB => h.eq_one_or B b c f (hm hB)
    mul_relSign := fun B b c f g hB => h.mul_relSign B b c f g (hm hB)
    transport := fun B b c f g σ hB => h.transport B b c f g σ ⟨fun τ hτ => hm (hB.1 τ hτ), hB.2⟩
    turn := fun B b c B' b' c' u f hB hB' => h.turn B b c B' b' c' u f (hm hB) (hm hB')
    translate := fun B b c f r hB => h.translate B b c f r (hm hB)
    glue := fun B B' b c e f f' R hB hB' => h.glue B B' b c e f f' R (hm hB) (hm hB')
    sphere := fun B b c B' b' c' M q v f Q hB hB' =>
      h.sphere B b c B' b' c' M q v f Q (hm hB) (hm hB') }

/-- **A coherent orientation of the model operators gives one over the classes of disks.**  On a
representative in a frame given along the tori it is the sign of the model operator. -/
theorem exists_coherentOrientation [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]
    (hE : diagonalEnds d ⊆ E) (h : Published5.IsCoherentOrientation E sgn) (hF : F.ExtendsLocally)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (hT : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J)
    (hI : complexPath d X ∈ 𝒥) :
    ∃ o : CoherentOrientation 𝒥 Tα Tβ, ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y)
      (r : StripRep d X) (k : ℤ) (f : StripBorder d), r.IsOver φ →
        IsGauge F r x y k (fun _ => .id ℝ _) → Published5.IsModelFraming r.potential f →
          o.sign φ (complexPath d X) r f = sgn r.potential f := by
  obtain ⟨hs, -, hsph⟩ := isSignSystem_of_isCoherentOrientation (isCoherentOrientation_mono hE h)
  obtain ⟨o, ho⟩ := exists_coherentOrientation_of_isSignSystem hF hT hs
    fun a b ha hb n S S' M p v => isInsertionSign_one hs hsph ha hb
  refine ⟨o, fun x y φ r k f hr hG hf => ?_⟩
  rw [ho, orientationSign_complexPath (hT _ hI) hF hr hs.isModelSign hG
    (by rw [operator_complexPath hr hG.map_smul_I]; exact hf), gaugeSign, gaugePotential_id,
    changeBorder_id]

/-- **Every disk has a representative whose operator is a model operator** with the sign that the
coherent orientation `sgn` gives. -/
theorem exists_coherentOrientation_modelRep [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]
    (hE : diagonalEnds d ⊆ E) (h : Published5.IsCoherentOrientation E sgn) (hF : F.ExtendsLocally)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (hT : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J)
    (hI : complexPath d X ∈ 𝒥) :
    ∃ o : CoherentOrientation 𝒥 Tα Tβ, ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y)
      (r : StripRep d X), r.IsOver φ → ∃ q : StripRep d X, q.IsOver φ ∧ q.map = r.map ∧
        (∃ b c, Published5.HasEnds (diagonalEnds d) q.potential b c) ∧
        q.operator (complexPath d X) = Published5.modelOperator q.potential ∧
        ∀ f, Published5.IsModelFraming q.potential f →
          o.sign φ (complexPath d X) q f = sgn q.potential f := by
  obtain ⟨o, ho⟩ := exists_coherentOrientation hE h hF hT hI
  refine ⟨o, fun x y φ r hr => ?_⟩
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  have hq := isOver_regauge hr hG
  have hG' := isGauge_regauge hG
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F) hr k
  exact ⟨regauge r G, hq, rfl, ⟨_, _, hasEnds_iff.2 ⟨_, _, ha, hb, hG.isPotential hr, rfl, rfl⟩⟩,
    operator_complexPath hq hG'.map_smul_I, fun f hf => ho x y φ _ k f hq hG' hf⟩

end Classes

section Diagram

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **A coherent orientation of the model operators orients every Heegaard diagram.**  Every disk
has a representative whose operator, for the complex structure of the symmetric product, is a model
operator, and its sign is that of the model operator. -/
theorem exists_orientations {E : Set (ℝ → (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ]
      (Fin (D.genus + 1 - 1) → ℂ))} (hE : diagonalEnds _ ⊆ E)
    {sgn : (ℝ × ℝ → (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (D.genus + 1 - 1) → ℂ)) →
      StripBorder (D.genus + 1 - 1) → ℤ} (h : Published5.IsCoherentOrientation E sgn) :
    ∃ w : D.Orientations, ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y) (r : StripRep (D.genus + 1 - 1) D.SymProduct),
      r.IsOver φ →
        ∃ q : StripRep (D.genus + 1 - 1) D.SymProduct, q.IsOver φ ∧ q.map = r.map ∧
          (∃ b c, Published5.HasEnds (diagonalEnds _) q.potential b c) ∧
          q.operator (complexPath _ D.SymProduct) = Published5.modelOperator q.potential ∧
          ∀ f, Published5.IsModelFraming q.potential f →
            w.sign φ (complexPath _ D.SymProduct) q f = sgn q.potential f := by
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  obtain ⟨_, ⟨_, _, _, hdiag, _⟩, _⟩ := D.exists_isNearlySymmetric
  exact exists_coherentOrientation_modelRep hE h hF (fun _ hJ => D.isTamedPath hJ)
    (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag D.metric)

end Diagram

end Links5
