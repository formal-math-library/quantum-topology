/-
A symmetry of the product of the sphere and the circle that no isotopy replaces.
-/
import Canon.Lemmas.FloerTheory.SphereCircleSwap
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.MinusRadial
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.StatementNotions.SignedStepMap.TorusLines
import Canon.Lemmas.Topology.CircleDegree

/-!
# A diffeomorphism of `S² × S¹` that is no move

A reflection of the sphere together with the inversion of the circle preserves the orientation of
`S² × S¹` and exchanges the two solid tori.  It carries the diagram of genus one with two crossings
to another diagram, for the same `Spin^c` structure.  With the basepoint off the symmetric positions
the identity is the only holomorphic map of the torus that keeps both curves and the basepoint.  So
a diffeomorphism with the same image of the diagram agrees with this one on the torus, turns the
circle round and is not isotopic to the identity.

## Main results

* `StatementNotions.TurnedSphereCircle.eq_of_mapsTo`: the rigidity of the diagram.
* `StatementNotions.TurnedSphereCircle.exists_forall_not_isImage`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology Real
open Set hiding inclusion
open FloerTheory.SphereCircleSwap FloerAnalysis HeegaardFloer Manifold3.SphereCircle
open HeegaardFloer.AngleTorus (proj)
open HeegaardFloer.SphereCircleModel (Space frame isLocalFrameOn_frame sphereCoords
  sum_sq_sphereCoords)
open SphereCircleFinger (bigons half inclusion lowerCurve offCircles upperCurve)

noncomputable section

namespace StatementNotions.TurnedSphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-! ### The torus -/

/-- The basepoint, over the middle of one arc between the crossings. -/
abbrev base : AngleTorus := AngleTorus.mk (Circle.exp (π / 2)) half

/-- A holomorphic map of the torus is affine. -/
theorem exists_affine {h : AngleTorus → AngleTorus} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    ∃ a c : ℂ, ∀ w, h (proj w) = proj (a + c * w) := by
  obtain ⟨F, hF, hFh⟩ := TorusLines.exists_lift hh
  have hd : ∀ z, deriv F z = deriv F 0 := fun z => by
    have h1 : (fun w => F (z + w)) = fun w => F w + (F z - F 0) := funext fun w => by
      linear_combination TorusLines.apply_add_sub hF hFh z w
    have h2 := congrArg (fun f : ℂ → ℂ => deriv f 0) h1
    simpa [deriv_comp_const_add] using h2
  refine ⟨F 0, deriv F 0, fun w => ?_⟩
  have h0 := is_const_of_deriv_eq_zero (f := fun w => F w - deriv F 0 * w)
    (hF.sub (differentiable_id.const_mul _)) (fun z => by
      rw [deriv_fun_sub hF.differentiableAt (by fun_prop), hd z]
      simp) w 0
  rw [← hFh]
  congr 1
  linear_combination h0

/-- **Rigidity.**  A holomorphic map of the torus that keeps the meridian, the wave and the
basepoint is the identity. -/
theorem eq_of_mapsTo {h : AngleTorus → AngleTorus} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hl : ∀ p : AngleTorus, p.2 = 1 → (h p).2 = 1)
    (hu : ∀ p : AngleTorus, p.2 = Circle.exp (p.1 : ℂ).im → (h p).2 = Circle.exp ((h p).1 : ℂ).im)
    (hb : h base = base) (p : AngleTorus) : h p = p := by
  obtain ⟨a, c, H⟩ := exists_affine hh
  have h1 : ∀ t : ℝ, Circle.exp (a.im + c.im * t) = 1 := fun t => by
    have := hl (proj t) (by simp [AngleTorus.proj, AngleTorus.mk])
    rw [H] at this
    simpa [AngleTorus.proj, AngleTorus.mk] using this
  have ha : Circle.exp a.im = 1 := by simpa using h1 0
  have hc : c.im = 0 := by
    by_contra hc
    have := h1 (π / c.im)
    rw [mul_div_cancel₀ _ hc, Circle.exp_add, ha, one_mul] at this
    exact Circle.exp_pi_ne_one this
  have hsin : ∀ t : ℝ, (Circle.exp t : ℂ).im = Real.sin t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have H' : ∀ x y : ℝ, h (proj ⟨x, y⟩) =
      AngleTorus.mk (Circle.exp (a.re + c.re * x)) (Circle.exp (c.re * y)) := fun x y => by
    rw [H]
    refine Prod.ext ?_ ?_ <;> simp [AngleTorus.proj, AngleTorus.mk, hc, Circle.exp_add, ha]
  have h2 : ∀ t : ℝ, Circle.exp (c.re * Real.sin t - Real.sin (a.re + c.re * t)) = 1 := fun t => by
    have := hu (proj ⟨t, Real.sin t⟩) (congrArg Circle.exp (hsin t).symm)
    rw [H'] at this
    rw [Circle.exp_sub, div_eq_one, ← hsin (a.re + c.re * t)]
    exact this
  have h3 : Circle.exp (a.re + c.re * (π / 2)) = Circle.exp (π / 2) :=
    congrArg Prod.fst ((H' (π / 2) π).symm.trans hb)
  have h4 : Real.sin (a.re + c.re * (π / 2)) = 1 := by
    rw [← hsin, h3, hsin, Real.sin_pi_div_two]
  have h5 := Circle.isCoveringMap_exp.const_of_comp
    (g := fun t : ℝ => c.re * Real.sin t - Real.sin (a.re + c.re * t)) (by fun_prop)
    (fun s t => (h2 s).trans (h2 t).symm) (π / 2) (-(π / 2))
  simp only [Real.sin_neg, Real.sin_pi_div_two, h4] at h5
  have h6 := h2 (π / 2)
  rw [Real.sin_pi_div_two, h4] at h6
  have h7 : c.re = 1 := by
    have := SphereCircleFinger.eq_of_exp_eq (h6.trans Circle.exp_zero.symm) (by
      rw [abs_lt]
      constructor <;> linarith [Real.neg_one_le_sin (a.re + c.re * -(π / 2)),
        Real.sin_le_one (a.re + c.re * -(π / 2)), Real.pi_gt_three])
    linarith
  have h8 : Circle.exp a.re = 1 := by
    rw [h7, one_mul, Circle.exp_add] at h3
    exact mul_eq_right.1 h3
  have hp : proj ⟨(p.1 : ℂ).arg, (p.2 : ℂ).arg⟩ = p :=
    Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)
  rw [← hp, H', h7, Circle.exp_add, h8, one_mul, one_mul, one_mul]
  rfl

/-! ### The product -/

/-- The symmetry inverts the second angle of the torus. -/
theorem swap_inclusion (p : AngleTorus) :
    swap (inclusion p) = inclusion (AngleTorus.mk p.1 p.2⁻¹) :=
  Prod.ext (Subtype.ext (PiLp.ext fun i => (planeReflection_apply _ i).trans (by
    fin_cases i <;> simp [reflectionSign, inclusion, AngleTorus.mk, coe_equator_fst]))) rfl

/-- The basepoint is off the curves and outside the bigons. -/
theorem base_mem : inclusion base ∈ offCircles ∧ bigons (inclusion base) = 0 := by
  have h : inclusion base = SphereCircleFinger.point (π / 2 + π) π := by
    show equator half⁻¹ (Circle.exp (π / 2) * half) = equator half _
    rw [SphereCircleFinger.half_inv, Circle.exp_add]
  have hs : Real.sin (π / 2 + π) = -1 := by rw [Real.sin_add_pi, Real.sin_pi_div_two]
  have hπ := Real.pi_gt_three
  rw [h, SphereCircleFinger.bigons_point (by linarith) le_rfl, hs]
  refine ⟨SphereCircleFinger.point_mem_offCircles Real.pi_ne_zero (by rw [hs]; linarith)
    (by linarith) le_rfl, ?_⟩
  rw [if_neg (by linarith [·.2]), if_neg (by linarith [·.1])]

/-- The product with this basepoint. -/
def based : BasedThreeManifold :=
  haveI := FloerTheory.SphereCircleClasses.connectedSpace
  { carrier := Space
    orientation := SphereCircleModel.orientation
    basepoint := inclusion base }

/-- The symmetry fixes the basepoint. -/
def turn : BasedDiffeomorphism based based where
  toDiffeomorph := swap
  preserves := preserves_swap
  map_basepoint := (swap_inclusion base).trans
    (congrArg (fun v => inclusion (AngleTorus.mk _ v)) SphereCircleFinger.half_inv)

/-- The coordinates of a field that the symmetry keeps. -/
def fieldCoords (y : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![y 2 * y 0 - y 1, y 2 * y 1 + y 0, y 2 ^ 2]

/-- A field that the symmetry keeps. -/
def field (p : Space) : TangentSpace (𝓡 3) p := ∑ j, fieldCoords p.1 j • frame j p

/-- The symmetry keeps the field. -/
theorem field_swap (p : Space) : field (swap p) = mfderiv (𝓡 3) (𝓡 3) swap p (field p) := by
  have hsum := sum_sq_sphereCoords p
  rw [Fin.sum_univ_three] at hsum
  have hcoord : ∀ k, ((swap p).1 : EuclideanSpace ℝ (Fin 3)) k =
      reflectionSign k * sphereCoords p k := fun k => planeReflection_apply _ k
  unfold field
  rw [map_sum]
  simp only [map_smul, mfderiv_swap_frame, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  fin_cases k <;> simp [fieldCoords, swapCoeff, Fin.sum_univ_three, hcoord, reflectionSign]
  · linear_combination (2 * sphereCoords p 2 * sphereCoords p 0) * hsum
  · linear_combination (2 * sphereCoords p 2 * sphereCoords p 1) * hsum
  · linear_combination (-2 * sphereCoords p 2 * sphereCoords p 2) * hsum

/-- The field is smooth. -/
theorem contMDiff_field :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun p => (⟨p, field p⟩ : TangentBundle (𝓡 3) Space)) := by
  refine ContMDiff.sum_section fun j _ => ContMDiff.smul_section ?_
    (SphereCircleModel.contMDiff_frame j)
  have : ContDiff ℝ ∞ fun y => fieldCoords y j := by
    fin_cases j <;> simp only [fieldCoords] <;> simp <;> fun_prop
  exact this.comp_contMDiff SphereCircleModel.contMDiff_coe_fst

/-- The field vanishes nowhere. -/
theorem field_ne_zero (p : Space) : field p ≠ 0 := fun h => by
  have h0 : ∀ i, fieldCoords p.1 i = 0 := fun i => by
    rw [← isLocalFrameOn_frame.coeff_sum_smul (mem_univ p) (fieldCoords p.1) i]
    exact (congrArg _ h).trans (map_zero _)
  have h2 : sphereCoords p 2 = 0 := by simpa [fieldCoords] using h0 2
  have h1 : sphereCoords p 1 = 0 := by simpa [fieldCoords, h2] using h0 0
  have h3 : sphereCoords p 0 = 0 := by simpa [fieldCoords, h2] using h0 1
  have hsum := sum_sq_sphereCoords p
  rw [Fin.sum_univ_three, h1, h2, h3] at hsum
  norm_num at hsum

/-- The class of the field. -/
def fieldClass : based.SpinClass :=
  Manifold.VectorFieldClass.mk field ⟨contMDiff_field.continuous, field_ne_zero, fun p hp => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact absurd hp (notMem_empty p)⟩

/-- The symmetry keeps the class of the field. -/
theorem pushesForward_turn : turn.PushesForward fieldClass fieldClass :=
  ⟨field, _, field, _, rfl, rfl, field_swap⟩

/-- The diagram with two crossings and this basepoint is admissible for the hat flavour. -/
theorem isAdmissibleFor_hat (s : based.SpinClass) :
    AnalyticDiagram.IsAdmissibleFor (SphereCircleFinger.diagram base_mem.1) .hat s := by
  have hl := funext SphereCircleFinger.inclusion_comp_lowerCurve
  have hu := funext SphereCircleFinger.inclusion_comp_upperCurve
  refine ⟨fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num), fun _ => ?_⟩
  show IsWeaklyAdmissible SphereCircleModel.orientation lower upper
    (fun k => inclusion ∘ lowerCurve k) (fun k => inclusion ∘ upperCurve k) (inclusion base) s
  rw [hl, hu]
  intro φ hφ hne _
  obtain ⟨a, m, h⟩ := SphereCircleFinger.exists_eq_of_isPeriodicDomain hφ
  refine SphereCircleFinger.exists_pos_and_neg ⟨hφ.1, ?_, hφ.2.2⟩ hne
  rintro _ rfl
  have h0 := (h _ base_mem.1).symm.trans (hφ.2.1 _ rfl)
  rw [base_mem.2] at h0
  rw [h _ SphereCircleFinger.bigons_outerPoint.1, SphereCircleFinger.bigons_outerPoint.2, h0]

/-- The diagram has a generic path. -/
theorem nonempty_genericPaths : (GenericPaths (SphereCircleFinger.diagram base_mem.1)).Nonempty :=
  FloerTheory.SphereCircleVertex.nonempty_genericPaths _ one_pos (TorusSpheres.isSphereFree _ _ _ _)

/-- The diagram as a vertex. -/
def vertex (s : based.SpinClass) : FloerVertex based .hat s where
  diagram := SphereCircleFinger.diagram base_mem.1
  path := nonempty_genericPaths.some
  inclusion_basepoint := rfl
  isAdmissible := isAdmissibleFor_hat s
  mem_generic := nonempty_genericPaths.some_mem

/-- A diffeomorphism that turns the circle round on the torus is not isotopic to the identity. -/
theorem not_isIsotopicToId {e : BasedDiffeomorphism based based}
    (he : ∀ p, e (inclusion p) = swap (inclusion p)) : ¬ e.IsIsotopicToId := by
  rintro ⟨i, hi, Ψ, hΨ, h0, h1⟩
  have hΨ' : Continuous fun p : ℝ × Space => (Ψ p.1 p.2 : Space) := hΨ.continuous
  have hι : Continuous fun u : Circle => inclusion (AngleTorus.mk 1 u⁻¹) :=
    (continuous_equator.comp (f := fun u : Circle => (u⁻¹⁻¹, 1 * half))
      (continuous_inv.inv.prodMk continuous_const) :)
  have key : (ContinuousMap.id Circle).Homotopic ⟨fun z => z ^ (-1 : ℤ), continuous_zpow _⟩ :=
    ⟨⟨⟨fun p : unitInterval × Circle => (Ψ p.1 (inclusion (AngleTorus.mk 1 p.2⁻¹)) : Space).2,
      continuous_snd.comp (hΨ'.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (hι.comp continuous_snd)))⟩,
      fun u => (congrArg Prod.snd ((h0 _).trans (hi _))).trans (inv_inv u),
      fun u => (congrArg Prod.snd ((h1 _).trans (he _))).trans ?_⟩⟩
  · have := Circle.degree_eq_of_homotopic key
    rw [Circle.degree_id, Circle.degree_zpow] at this
    norm_num at this
  · rw [swap_inclusion]
    exact (inv_inv _).trans (zpow_neg_one u).symm

/-- **The images of the diagram** under this symmetry and under a diffeomorphism isotopic to the
identity are different. -/
theorem not_isImage {s : based.SpinClass} (hs : turn.PushesForward s s)
    {e : BasedDiffeomorphism based based} (he : e.IsIsotopicToId) :
    ¬ (vertex s).IsImage e ((vertex s).push turn hs) := by
  rintro ⟨h, ⟨-, -, -, hc, ha, hb, hz⟩, hh, -, -⟩
  have hι : Function.Injective (swap ∘ inclusion) := swap.injective.comp
    (SphereCircleFinger.diagram base_mem.1).isDiagram.complexStructure.isEmbedding.injective
  have key : ∀ c : Fin 1 → Circle → AngleTorus,
      (range fun i => e.toDiffeomorph '' range (inclusion ∘ c i)) =
        (range fun i => range ((swap ∘ inclusion) ∘ c i)) → ∀ u, ∃ v, c 0 v = h (c 0 u) := by
    intro c hc0 u
    obtain ⟨i, hi⟩ := hc0.le ⟨0, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    obtain ⟨v, hv⟩ := hi.ge ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨v, hι (hv.trans (congrFun hc (c 0 u)).symm)⟩
  have hhalf : ∀ u : Circle, u * half * half = u := fun u => by
    rw [mul_assoc, SphereCircleFinger.half_mul_half, mul_one]
  have hid : ∀ p, h p = p := eq_of_mapsTo hh (fun p hp => ?_) (fun p hp => ?_) hz
  · exact not_isIsotopicToId (fun p => (congrFun hc p).symm.trans
      (congrArg (fun q => swap (inclusion q)) (hid p))) he
  · obtain ⟨v, hv⟩ := key lowerCurve ha (p.1 * half)
    rw [show lowerCurve 0 (p.1 * half) = p from Prod.ext (hhalf _) hp.symm] at hv
    exact (congrArg Prod.snd hv).symm
  · obtain ⟨v, hv⟩ := key upperCurve hb (p.1 * half)
    have h1 : ∀ v, (upperCurve 0 v).2 = Circle.exp ((upperCurve 0 v).1 : ℂ).im := fun v =>
      congrArg Circle.exp (one_mul _)
    rw [show upperCurve 0 (p.1 * half) = p from Prod.ext (hhalf _) ((h1 _).trans (by
      rw [hp]; exact congrArg (fun w : Circle => Circle.exp (w : ℂ).im) (hhalf _)))] at hv
    rw [← hv]
    exact h1 v

/-- **A diffeomorphism that is no move.**  It exchanges the two bodies of a vertex, and no
diffeomorphism isotopic to the identity carries the vertex to the same image. -/
theorem exists_forall_not_isImage : ∃ (X : BasedThreeManifold) (s : X.SpinClass)
    (n : FloerVertex X .hat s) (d : BasedDiffeomorphism X X) (hs : d.PushesForward s s),
    (n.push d hs).diagram.lowerBody ≠ n.diagram.lowerBody ∧
      ∀ e : BasedDiffeomorphism X X, e.IsIsotopicToId → ¬ n.IsImage e (n.push d hs) := by
  refine ⟨based, fieldClass, vertex _, turn, pushesForward_turn, fun h => ?_,
    fun e he => not_isImage _ he⟩
  let p : Space := (⟨EuclideanSpace.single 2 (-1), by simp⟩, 1)
  have hp : p ∈ lower := by simp [lower, p]
  have h' : reflectionSign 2 * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 :=
    (planeReflection_apply _ 2).symm.trans_le (h.le ⟨p, hp, rfl⟩)
  rw [show reflectionSign 2 = -1 from rfl] at h'
  norm_num [p] at h'

end StatementNotions.TurnedSphereCircle
