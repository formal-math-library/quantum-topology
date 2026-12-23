import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.Manifold.Link.MeridianClasses
import Canon.Other.Proofs.Manifold.Surgery.SpincPhase

/-!
# The linking matrix carries lifts of a class to twice integers

On a surgery the class of a loop off the link is the combination of the positive meridians with
its linking numbers as coefficients, and the longitudes die. So numbers that lift the values of a
class on the meridians are carried by the linking matrix into `2ℤ`.

## Main results

* `Canon.SpatialFramedLink.IsMeridianLift.apply_exteriorMap`
* `Canon.SpatialFramedLink.IsMeridianLift.exists_linkingMatrix_sum_eq`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- A loop along a circle has the class of the circle. -/
private theorem hurewiczHom_mk_eq_loopHomologyClass {X : Type} [TopologicalSpace X]
    {ζ : C(Circle, X)} {z : X} (l : Path z z)
    (h : ∀ t : unitInterval, ζ (Circle.exp (2 * Real.pi * t)) = l t) :
    hurewiczHom z (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) =
      loopHomologyClass ζ := by
  obtain rfl : ζ 1 = z := by simpa using (h 0).trans l.source
  refine congrArg (fun g => hurewiczHom (ζ 1) (abelianizedClass g)) ?_
  exact congrArg (Quotient.mk _) (Path.ext (funext fun t => (h t).symm))

namespace SpatialFramedLink

/-- The value of a class on a loop off the link is the combination of lifts of its values on the
meridians with the linking numbers of the loop. -/
theorem IsMeridianLift.apply_exteriorMap {a : Fin F.numComponents → ℂ}
    {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (ha : F.IsMeridianLift ψ c a) (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (w₀ : ↥(F.toLink.sphereImage)ᶜ)
    (x : FundamentalGroup ↥(F.toLink.sphereImage)ᶜ w₀) :
    c (hurewiczHom _ (abelianizedClass (FundamentalGroup.map g.exteriorMap w₀ x))) =
      ∑ j, (F.toLink.angleHom w₀ x).toAdd j •
        (QuotientAddGroup.mk (a j) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  classical
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  let A : Fin F.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun j =>
    QuotientAddGroup.mk (a j)
  -- the class of a loop off the link, less the combination of the lifts with its linking numbers
  let d : FundamentalGroup ↥(F.toLink.sphereImage)ᶜ w₀ →*
      Multiplicative (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
    MonoidHom.mk' (fun γ => Multiplicative.ofAdd
      (c (hurewiczHom _ (abelianizedClass (FundamentalGroup.map g.exteriorMap w₀ γ))) -
        ∑ j, (F.toLink.angleHom w₀ γ).toAdd j • A j)) fun γ δ => by
      simp only [map_mul, Hurewicz.abelianizedClass_mul, map_add, toAdd_mul, Pi.add_apply,
        add_zsmul, Finset.sum_add_distrib, ← ofAdd_add]
      congr 1
      abel
  obtain ⟨μ, hμ, hgen⟩ := hτ.1.exists_meridianLoops w₀
  have hd : d = 1 := hgen _ d fun k => by
    obtain ⟨ε, γ, hε, hmer, hγ⟩ := hτ.1.exists_isMeridianLoop_tube k
    obtain ⟨y, p, l, hl, hμk⟩ := hμ k
    have hup : ∀ w : Circle, ∀ t : ℝ, (w : ℂ) = unitPoint t →
        (⟨(w : ℂ).re, ε * (w : ℂ).im⟩ : ℂ) = unitPoint (ε * t) := fun w t e => by
      rw [e]
      refine Complex.ext ?_ ?_ <;>
        simp only [unitPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im] <;>
        rcases hε with rfl | rfl <;> simp
    -- the meridian in the surgery
    let J : C(↥F.toLink.imageᶜ, M) := g.exteriorMap.comp F.toLink.complementMap
    let ζ : C(Circle, M) :=
      if ε = 1 then J.comp γ else (J.comp γ).comp ⟨fun w => w⁻¹, continuous_inv⟩
    have hζ : ∀ t : unitInterval, ζ (Circle.exp (2 * Real.pi * t)) = g.exteriorMap (l t) :=
      fun t => by
      have key : ∀ w : Circle, (w : ℂ) = unitPoint (ε * t) → J (γ w) = g.exteriorMap (l t) :=
        fun w e => by
          refine congrArg g.exteriorMap (Subtype.ext ?_)
          show toSphereThree (γ w).1 = _
          rw [hl t, hγ, hup w _ e]
          rcases hε with rfl | rfl <;> simp
      rcases hε with rfl | rfl
      · simp only [ζ, if_pos, ContinuousMap.comp_apply]
        exact key _ (by simp [unitPoint])
      · simp only [ζ, show ¬((-1 : ℝ) = 1) by norm_num, if_false, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
        exact key _ (by simp [unitPoint, ← Circle.exp_neg])
    have hval : c (hurewiczHom _ (abelianizedClass
        (FundamentalGroup.map g.exteriorMap w₀ (μ k)))) = (if ε = 1 then A k else -A k) := by
      have h1 : c (loopHomologyClass (J.comp γ)) = A k :=
        (ha k γ (J.comp γ) hmer fun _ => rfl).symm
      have h2 : c (loopHomologyClass ζ) = if ε = 1 then A k else -A k := by
        simp only [ζ]
        split_ifs
        · exact h1
        · rw [loopHomologyClass_inv, map_neg, h1]
      rw [← h2, hμk]
      refine congrArg c ?_
      show hurewiczHom _ (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((p.trans l).trans p.symm).map g.exteriorMap.continuous)))) = _
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm, hurewiczHom_conj]
      exact hurewiczHom_mk_eq_loopHomologyClass (l.map g.exteriorMap.continuous) hζ
    have hang : ∀ j, (F.toLink.angleHom w₀ (μ k)).toAdd j =
        if j = k then (if ε = 1 then 1 else -1) else 0 := fun j => by
      have hoff : ∀ t, τ k (0, unitPoint t) ∈ F.toLink.complement := fun t hm => by
        obtain ⟨m, u, e⟩ := mem_iUnion.1 hm
        rw [← hτ.1.core] at e
        exact Circle.coe_ne_zero _ (hτ.1.eq_imp _ _ _ _ e).2.1.symm
      have hupd : ContDiff ℝ ∞ unitPoint := by
        rw [show unitPoint = fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) from
          funext fun t => Circle.coe_exp _]
        exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp
      have hperp : Function.Periodic (fun t => τ k (0, unitPoint t)) 1 := fun t => by
        simp [unitPoint, mul_add, Circle.exp_add]
      have hdis : ∀ j, AreDisjointLoops (fun t => τ k (0, unitPoint t)) (F.curve j) := fun j =>
        { contDiff_left := ((hτ.1.smooth k).comp (contDiff_const.prodMk hupd)).of_le (by simp)
          contDiff_right := (F.smooth j).of_le (by simp)
          periodic_left := hperp
          periodic_right := F.periodic j
          apply_ne := fun s t e => hoff s (mem_iUnion.2 ⟨j, t, e.symm⟩) }
      let z : ↥F.toLink.complement := ⟨τ k (0, unitPoint 0), hoff 0⟩
      obtain rfl : y = F.toLink.complementMap z := Subtype.ext (l.source ▸ hl 0)
      let lC : Path z z :=
        { toFun := fun t => ⟨τ k (0, unitPoint t), hoff t⟩
          continuous_toFun := ((hτ.1.smooth k).continuous.comp
            (continuous_const.prodMk (hupd.continuous.comp continuous_subtype_val))).subtype_mk _
          source' := rfl
          target' := Subtype.ext (by simpa [z] using hperp 0) }
      obtain rfl : l = lC.map F.toLink.complementMap.continuous :=
        Path.ext (funext fun t => Subtype.ext (hl t))
      rw [hμk, angleHom_trans_conj]
      refine (F.toLink.isLinkingHom_angleHom z _ hdis lC (fun t => rfl) j).trans ?_
      have hfun : (fun t : ℝ => (γ (Circle.exp (2 * Real.pi * t))).1) =
          fun t => τ k (0, unitPoint (ε * t)) := funext fun t => by
        rw [hγ, hup _ t rfl]
      have hdε : AreDisjointLoops
          (fun t : ℝ => (γ (Circle.exp (2 * Real.pi * t))).1) (F.curve j) := by
        rw [hfun]
        exact ⟨(hdis j).contDiff_left.comp (contDiff_const.mul contDiff_id),
          (hdis j).contDiff_right, by
            rcases hε with rfl | rfl
            · simpa using (hdis j).periodic_left
            · intro t
              have h1 := (hdis j).periodic_left (-(t + 1))
              simp only at h1 ⊢
              rw [show -(t + 1) + 1 = -t by ring] at h1
              rw [neg_one_mul, neg_one_mul]
              exact h1.symm,
          (hdis j).periodic_right, fun t u => (hdis j).apply_ne _ u⟩
      have hlink := Link.linkingNumber_isMeridianLoop hmer j hdε
      rcases hε with rfl | rfl
      · simp only [if_pos]
        rw [← hlink]
        simp only [hfun, one_mul]
      · simp only [show ¬((-1 : ℝ) = 1) by norm_num, if_false]
        have hneg : linkingNumber (hdis j).symm.comp_neg_right.symm = -linkingNumber (hdis j) := by
          rw [linkingNumber_comm (hdis j).symm.comp_neg_right,
            linkingNumber_comp_neg_right (hdis j).symm, linkingNumber_comm (hdis j)]
        have : linkingNumber hdε = linkingNumber (hdis j).symm.comp_neg_right.symm := by
          simp only [hfun, neg_one_mul]
        rw [hneg, hlink] at this
        split_ifs at this ⊢ <;> linarith
    refine Multiplicative.toAdd.injective ?_
    show c _ - ∑ j, (F.toLink.angleHom w₀ (μ k)).toAdd j • A j = 0
    simp only [hval, hang, ite_smul]
    rcases hε with rfl | rfl <;> simp [show ¬((-1 : ℝ) = 1) by norm_num]
  exact sub_eq_zero.1 (congrArg Multiplicative.toAdd (DFunLike.congr_fun hd x))

/-- On a surgery the linking matrix carries lifts of the values of a class on the meridians into
`2ℤ`. -/
theorem IsMeridianLift.exists_linkingMatrix_sum_eq {a : Fin F.numComponents → ℂ}
    {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (ha : F.IsMeridianLift ψ c a) (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (i : Fin F.numComponents) :
    ∃ l : ℤ, ∑ j, (F.linkingMatrix i j : ℂ) * a j = 2 * l := by
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  obtain ⟨w₀⟩ : Nonempty ↥(F.toLink.sphereImage)ᶜ := inferInstance
  obtain ⟨γ, hγ, hlong⟩ := exists_longitude hτ g w₀ i Abelianization.of
  have h := ha.apply_exteriorMap hτ g w₀ γ
  have h0 : abelianizedClass (FundamentalGroup.map g.exteriorMap w₀ γ) = 0 :=
    congrArg Additive.ofMul hlong
  rw [h0, map_zero, map_zero, hγ, eq_comm] at h
  simp only [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [← hm]; ring⟩

end SpatialFramedLink

end Canon

end
