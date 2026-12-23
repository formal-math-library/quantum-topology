import Canon.Other.Proofs.Lemmas.Manifold.LinkingClass
import Canon.Other.Proofs.Lemmas.Manifold.Link.MeridianClasses
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.FrameParity
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom

/-!
# The parity of a frame on the complement of a link

Two independent vectors at each point of a space define a homomorphism from its first homology to
`ℤ/2`, the monodromy of the double cover of the rotation group. On the complement of a link in
space every such homomorphism is a combination of the linking numbers with the components.

## Main results

* `Canon.frameParity_eq_one_of_linear`: a frame `(v, A cos t + B sin t)` is odd.
* `Canon.Link.exists_eq_sum_linkingNumber`
-/

noncomputable section

open Set Metric Topology
open scoped Quaternion unitInterval Real

namespace Canon

open SpinBall

/-- A vector of space as an imaginary quaternion. -/
def spaceQuaternion : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (0 : ℍ[ℝ]) + x 0 • qI + x 1 • qJ + x 2 • (qI * qJ)
      map_add' := fun x y => by simp only [PiLp.add_apply]; module
      map_smul' := fun c x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }

lemma spaceQuaternion_re (x : EuclideanSpace ℝ (Fin 3)) : (spaceQuaternion x).re = 0 := by
  simp [spaceQuaternion]

lemma spaceQuaternion_imI (x : EuclideanSpace ℝ (Fin 3)) : (spaceQuaternion x).imI = x 0 := by
  simp [spaceQuaternion]

lemma spaceQuaternion_imJ (x : EuclideanSpace ℝ (Fin 3)) : (spaceQuaternion x).imJ = x 1 := by
  simp [spaceQuaternion]

lemma spaceQuaternion_imK (x : EuclideanSpace ℝ (Fin 3)) : (spaceQuaternion x).imK = x 2 := by
  simp [spaceQuaternion]

lemma conjProd_one_spaceQuaternion (x : EuclideanSpace ℝ (Fin 3)) :
    conjProd 1 (spaceQuaternion x) = spaceQuaternion x := by
  ext <;> simp [conjProd, spaceQuaternion_re]

lemma spaceQuaternion_injective : Function.Injective spaceQuaternion := fun x y h => by
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) h
  ext i
  fin_cases i
  exacts [(spaceQuaternion_imI x).symm.trans (h1.trans (spaceQuaternion_imI y)),
    (spaceQuaternion_imJ x).symm.trans (h2.trans (spaceQuaternion_imJ y)),
    (spaceQuaternion_imK x).symm.trans (h3.trans (spaceQuaternion_imK y))]

/-- Two independent vectors of space give three independent quaternions with `1`. -/
lemma linearIndependent_one_spaceQuaternion {a b : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![a, b]) :
    LinearIndependent ℝ ![(1 : ℍ[ℝ]), spaceQuaternion a, spaceQuaternion b] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have h0 : g 0 = 0 := by
    simpa [spaceQuaternion_re] using congrArg (fun q : ℍ[ℝ] => q.re) hg
  rw [h0, zero_smul, zero_add, ← map_smul, ← map_smul, ← map_add,
    ← map_zero spaceQuaternion] at hg
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ (spaceQuaternion_injective hg)
  intro i
  fin_cases i
  exacts [h0, h1, h2]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The Gram–Schmidt pair of two independent vectors at each point. -/
def spacePairMap (a b : C(X, EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x, LinearIndependent ℝ ![a x, b x]) : C(X, Pair) :=
  ⟨fun x => ⟨framePair 1 (spaceQuaternion (a x)) (spaceQuaternion (b x)),
      isPair_framePair (linearIndependent_one_spaceQuaternion (h x))⟩, by
    have hp : ∀ c : C(X, EuclideanSpace ℝ (Fin 3)),
        Continuous fun x => conjProd 1 (spaceQuaternion (c x)) := fun c => by
      simp only [conjProd_one_spaceQuaternion]; fun_prop
    have hne := fun x => conjProd_ne_zero (linearIndependent_one_spaceQuaternion (h x))
    have hA : Continuous fun x => unit (conjProd 1 (spaceQuaternion (a x))) :=
      ((hp a).norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul (hp a)
    have hw : Continuous fun x => orthPart (unit (conjProd 1 (spaceQuaternion (a x))))
        (conjProd 1 (spaceQuaternion (b x))) :=
      (hp b).sub ((Quaternion.continuous_re.comp ((hp b).mul hA.star)).smul hA)
    exact (hA.prodMk ((hw.norm.inv₀ fun x => norm_ne_zero_iff.2
      (orthPart_ne_zero (linearIndependent_one_spaceQuaternion (h x)))).smul hw)).subtype_mk _⟩

/-- The parity of a frame of two independent vectors on the first homology. -/
def frameParity (a b : C(X, EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x, LinearIndependent ℝ ![a x, b x]) : singularHomology 1 X →+ ZMod 2 :=
  parity.comp (singularHomologyMap 1 (spacePairMap a b h))

lemma frameParity_loopHomologyClass (a b : C(X, EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x, LinearIndependent ℝ ![a x, b x]) (c : C(Circle, X)) :
    frameParity a b h (loopHomologyClass c) =
      parity (loopHomologyClass (spacePairMap (a.comp c) (b.comp c) fun z => h (c z))) := by
  rw [frameParity, AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass]
  rfl

/-- Frames joined by a family of frames have the same parity. -/
lemma frameParity_eq_of_homotopy {a b a' b' : C(X, EuclideanSpace ℝ (Fin 3))}
    (h : ∀ x, LinearIndependent ℝ ![a x, b x]) (h' : ∀ x, LinearIndependent ℝ ![a' x, b' x])
    (hs : ∀ (s : I) x, LinearIndependent ℝ
      ![(1 - (s : ℝ)) • a x + (s : ℝ) • a' x, (1 - (s : ℝ)) • b x + (s : ℝ) • b' x]) :
    frameParity a b h = frameParity a' b' h' := by
  let A : C(I × X, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => (1 - (p.1 : ℝ)) • a p.2 + (p.1 : ℝ) • a' p.2, by fun_prop⟩
  let B : C(I × X, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => (1 - (p.1 : ℝ)) • b p.2 + (p.1 : ℝ) • b' p.2, by fun_prop⟩
  let H : ContinuousMap.Homotopy (spacePairMap a b h) (spacePairMap a' b' h') :=
    { toContinuousMap := spacePairMap A B fun p => hs p.1 p.2
      map_zero_left := fun x => by simp [spacePairMap, A, B]; rfl
      map_one_left := fun x => by simp [spacePairMap, A, B]; rfl }
  refine AddMonoidHom.ext fun z => ?_
  exact congrArg parity (Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ⟨H⟩ z)

/-- The frame `(v, A cos t + B sin t)` along the circle is odd. -/
theorem frameParity_eq_one_of_linear {v A B : EuclideanSpace ℝ (Fin 3)}
    (a b : C(Circle, EuclideanSpace ℝ (Fin 3))) (ha : ∀ z, a z = v)
    (hb : ∀ z : Circle, b z = (z : ℂ).re • A + (z : ℂ).im • B)
    (h : ∀ z, LinearIndependent ℝ ![a z, b z]) :
    frameParity a b h (loopHomologyClass (ContinuousMap.id Circle)) = 1 := by
  rw [frameParity_loopHomologyClass]
  simp only [ContinuousMap.comp_id]
  set u := unit (spaceQuaternion v) with hu
  have hv : spaceQuaternion v ≠ 0 := fun e => (h 1).ne_zero 0 (by
    simpa [ha] using spaceQuaternion_injective (e.trans (map_zero spaceQuaternion).symm))
  have hX : ∀ t : ℝ, orthPart u (spaceQuaternion (b (Circle.exp t))) =
      Real.cos t • orthPart u (spaceQuaternion A) + Real.sin t • orthPart u (spaceQuaternion B) :=
    fun t => by
      simp only [hb, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        map_add, map_smul, orthPart, add_mul, smul_mul_assoc, Quaternion.re_add,
        Quaternion.re_smul, smul_eq_mul]
      module
  have hne : ∀ t : ℝ, Real.cos t • orthPart u (spaceQuaternion A) +
      Real.sin t • orthPart u (spaceQuaternion B) ≠ 0 := fun t => by
    have := orthPart_ne_zero (linearIndependent_one_spaceQuaternion (h (Circle.exp t)))
    rwa [conjProd_one_spaceQuaternion, conjProd_one_spaceQuaternion, ha, hX] at this
  have hn : Quaternion.normSq u = 1 := normSq_unit hv
  have hr : u.re = 0 := by simp [hu, unit, spaceQuaternion_re]
  rw [show loopHomologyClass (spacePairMap a b h) = closedCurveClass (spacePairMap a b h) by
    rw [loopHomologyClass, hurewiczHom_eq_toHomology]; rfl]
  refine parity_eq_one_of_turn _ (a := u) (A := orthPart u (spaceQuaternion A))
    (B := orthPart u (spaceQuaternion B)) (fun t => ?_) hne (re_mul_star_orthPart hn)
    (re_mul_star_orthPart hn) (by simp [orthPart, hr, spaceQuaternion_re])
    (by simp [orthPart, hr, spaceQuaternion_re]) fun t => ?_
  · show unit (conjProd 1 (spaceQuaternion (a _))) = u
    rw [ha, conjProd_one_spaceQuaternion]
  · show unit (orthPart (unit (conjProd 1 (spaceQuaternion (a _))))
      (conjProd 1 (spaceQuaternion (b _)))) = _
    rw [ha, conjProd_one_spaceQuaternion, conjProd_one_spaceQuaternion, ← hu, hX]

namespace Link

/-- A homomorphism to `ℤ/2` on the first homology of the complement of a link in space is a
combination of the linking numbers with the components. -/
theorem exists_eq_sum_linkingNumber (L : Link)
    (ω : singularHomology 1 ↥L.complement →+ ZMod 2) :
    ∃ k : Fin L.numComponents → ZMod 2, ∀ (c : C(Circle, ↥L.complement))
      (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ i, AreDisjointLoops γ (L.curve i)),
      (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = γ t) →
        ω (loopHomologyClass c) = ∑ i, k i * (Canon.linkingNumber (hγ i) : ZMod 2) := by
  obtain ⟨k, hk⟩ := L.exists_eq_sum_linkingNumber_smul ω
  refine ⟨k, fun c γ hγ hc => (hk c γ hγ hc).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [zsmul_eq_mul, mul_comm]

end Link

end Canon

end
