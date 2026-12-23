/-
The germ of the image charges at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.GluingData
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamInvariance

/-!
# The germ of the image charges at a seam

Let `h` be the mean of the angular form pulled back by the difference of a frame at a seam with
itself.  Pairs with one point reflected pull `h` back to the mean with the image `es - t ν`, and
pairs with both points reflected change the sign of `h`.  The gauge fixing of a piece is therefore
near the seam the difference of `h` and of its reflection in one argument, pulled back by the
folding map, up to one smooth form.

## Main results

* `QuantisationTheory.BVBFV.exists_reflectedGerm`: the three pull-backs of `h`.
* `QuantisationTheory.BVBFV.exists_seamGaugeFixing`: the gauge fixing of a piece in terms of `h`.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Manifold BVBFV
open FieldTheoryResults.BVBFV (angularPullback transposeForm transposeForm_apply mapDifference)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n N : ℕ} {P Q : PolarisedManifold n} (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N)

/-- The values of a pull-back of the angular form by the difference of two maps. -/
theorem angularPullback_apply {a b : P.M → EuclideanSpace ℝ (Fin N)} {q : P.M × P.M}
    (ha : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) a q.1)
    (hb : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) b q.2)
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    angularPullback A a b q v = A.angular (q.2, a q.1 - b q.2) (fun i =>
      ((v i).2, mvfderiv (𝓡∂ (n + 1)) a q.1 (v i).1 - mvfderiv (𝓡∂ (n + 1)) b q.2 (v i).2)) := by
  set I := 𝓡∂ (n + 1)
  set II := I.prod I
  refine congrArg (A.angular (mapDifference a b q)) (funext fun i => ?_)
  have h1 : MDifferentiableAt II 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (fun x : P.M × P.M => a x.1) q := ha.comp q mdifferentiableAt_fst
  have h2 : MDifferentiableAt II 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (fun x : P.M × P.M => b x.2) q := hb.comp q mdifferentiableAt_snd
  show mfderiv II (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
    (fun x : P.M × P.M =>
      (x.2, ((fun y : P.M × P.M => a y.1) - fun y : P.M × P.M => b y.2) x)) q (v i) = _
  rw [mfderiv_prodMk mdifferentiableAt_snd (h1.sub h2), mfderiv_snd]
  refine Prod.ext rfl ?_
  refine (DFunLike.congr_fun (mvfderiv_sub (I := II) h1 h2) (v i)).trans ?_
  show mvfderiv II (a ∘ Prod.fst) q (v i) - mvfderiv II (b ∘ Prod.snd) q (v i) = _
  simp only [mvfderiv]
  rw [mfderiv_comp q ha mdifferentiableAt_fst, mfderiv_comp q hb mdifferentiableAt_snd,
    mfderiv_fst, mfderiv_snd]
  rfl

/-- A pull-back of the angular form depends on the germs of the two maps. -/
theorem angularPullback_congr {a a' b b' : P.M → EuclideanSpace ℝ (Fin N)} {q : P.M × P.M}
    (ha : a =ᶠ[𝓝 q.1] a') (hb : b =ᶠ[𝓝 q.2] b') :
    angularPullback A a b q = angularPullback A a' b' q := by
  have h : mapDifference a b =ᶠ[𝓝 q] mapDifference a' b' := by
    filter_upwards [(continuousAt_fst (p := q)).eventually ha,
      (continuousAt_snd (p := q)).eventually hb] with x h1 h2
    exact Prod.ext rfl (congrArg₂ (fun u w : EuclideanSpace ℝ (Fin N) => u - w) h1 h2)
  refine ContinuousAlternatingMap.ext fun v => ?_
  show A.angular (mapDifference a b q) (fun i => mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference a b) q (v i)) = _
  rw [h.mfderiv_eq]
  exact congrArg (fun p : P.M × EuclideanSpace ℝ (Fin N) =>
    (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ from
      A.angular p) fun i => mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference a' b') q (v i))
    h.self_of_nhds

/-- A mean depends on the germs of the two maps. -/
theorem meanPullback_congr {a a' b b' : P.M → EuclideanSpace ℝ (Fin N)} {q : P.M × P.M}
    (ha : a =ᶠ[𝓝 q.1] a') (hb : b =ᶠ[𝓝 q.2] b') :
    meanPullback A a b q = meanPullback A a' b' q := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [meanPullback, Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, transposeForm_apply,
    angularPullback_congr A ha hb, angularPullback_congr A (q := q.swap) hb ha]

/-- The values of a pull-back by a map in each of the two points. -/
theorem pullback_prodMap_apply {k : ℕ} {φ ψ : P.M → P.M} {q : P.M × P.M}
    (hφ : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) φ q.1)
    (hψ : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ψ q.2) (η : P.PairForm k)
    (v : Fin k → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map φ ψ) η q v =
      η (φ q.1, ψ q.2) (fun i => (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) φ q.1 (v i).1,
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ψ q.2 (v i).2)) := by
  refine congrArg (η (φ q.1, ψ q.2)) (funext fun i => ?_)
  show mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (Prod.map φ ψ) q (v i) = _
  rw [mfderiv_prodMap hφ hψ]
  rfl

/-- Pull-backs in the two points of a mean are computed on the pull-backs of the angular form. -/
theorem pullback_prodMap_meanPullback {φ ψ : P.M → P.M} {q : P.M × P.M}
    (hφ : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) φ q.1)
    (hψ : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ψ q.2)
    {a b a' b' : P.M → EuclideanSpace ℝ (Fin N)} {c : ℝ}
    (h1 : ∀ v, pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map φ ψ) (angularPullback A a b) q v = c * angularPullback A a' b' q v)
    (h2 : ∀ v, pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map ψ φ) (angularPullback A b a) q.swap v =
        c * angularPullback A b' a' q.swap v) :
    pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map φ ψ) (meanPullback A a b) q = c • meanPullback A a' b' q := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (pullback_prodMap_apply hφ hψ _ v).trans ?_
  have e1 : angularPullback A a b (φ q.1, ψ q.2)
      (fun i => (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) φ q.1 (v i).1,
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ψ q.2 (v i).2)) = c * angularPullback A a' b' q v :=
    (pullback_prodMap_apply hφ hψ (angularPullback A a b) v).symm.trans (h1 v)
  have e2 : transposeForm (angularPullback A b a) (φ q.1, ψ q.2)
      (fun i => (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) φ q.1 (v i).1,
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ψ q.2 (v i).2)) =
      c * transposeForm (angularPullback A b' a') q v :=
    (transposeForm_apply _ _ _).trans
      (((pullback_prodMap_apply (q := q.swap) hψ hφ (angularPullback A b a)
          (fun i => ((v i).2, (v i).1))).symm.trans (h2 _)).trans
        (congrArg (c * ·) (transposeForm_apply (angularPullback A b' a') q v).symm))
  refine (congrArg₂ (fun x y : ℝ => 2⁻¹ * (x + (-1) ^ (n + 1) * y)) e1 e2).trans ?_
  show _ = c * (2⁻¹ * (angularPullback A a' b' q v +
    (-1) ^ (n + 1) * transposeForm (angularPullback A b' a') q v))
  ring

variable {A} {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
  {r : P.M → P.M} {W W' : Set P.M}
  (hW : SeamRegularisation.IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
  (hr : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r W)
  (hrW : ∀ x ∈ W, r x ∈ W ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x)

include hW in
/-- The image map is smooth. -/
theorem contMDiff_imageMap :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ fun x => es x - t x • ν :=
  hW.contMDiff_horizontal.sub (hW.contMDiff_height.smul contMDiff_const)

omit hW in
include heW hrW in
/-- On the frame the image map is the immersion after the reflection. -/
theorem immersion_comp_reflection_eq_imageMap {x : P.M} (hx : x ∈ W) :
    A.e (r x) = es x - t x • ν := by
  obtain ⟨h1, -, h3, h4⟩ := hrW x hx
  rw [heW _ h1, h3, h4, neg_smul, sub_eq_add_neg]

include hW heW hr hrW in
/-- The differential of the image map. -/
theorem mvfderiv_imageMap {y : P.M} (hy : y ∈ W) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    mvfderiv (𝓡∂ (n + 1)) (fun x => es x - t x • ν) y v =
      mvfderiv (𝓡∂ (n + 1)) A.e (r y) (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y v) := by
  have hev : A.e ∘ r =ᶠ[𝓝 y] fun x => es x - t x • ν :=
    eventually_of_mem (hW.isOpen.mem_nhds hy) fun x hx =>
      immersion_comp_reflection_eq_imageMap heW hrW hx
  simp only [mvfderiv]
  rw [← hev.mfderiv_eq, mfderiv_comp y (A.contMDiff_e.mdifferentiableAt (by simp))
    ((hr.contMDiffAt (hW.isOpen.mem_nhds hy)).mdifferentiableAt (by simp))]
  rfl

variable (hW' : W' ⊆ W)
  (hinv : ∀ y ∈ W', ∀ (u : EuclideanSpace ℝ (Fin N))
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)),
    A.angular (r y, u) (fun i => (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y (v i).1, (v i).2)) =
      A.angular (y, u) v ∧
    A.angular (y, normalReflection ν u) (fun i => ((v i).1, normalReflection ν (v i).2)) =
      -A.angular (y, u) v)

include hW heW hr hrW in
/-- Reflecting the first point turns the immersion into the image map. -/
theorem pullback_angularPullback_reflect_fst {q : P.M × P.M} (h1 : q.1 ∈ W)
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map r id) (angularPullback A A.e A.e) q v =
      1 * angularPullback A (fun x => es x - t x • ν) A.e q v := by
  have hd := A.contMDiff_e.mdifferentiable (by simp)
  rw [one_mul, pullback_prodMap_apply
    ((hr.contMDiffAt (hW.isOpen.mem_nhds h1)).mdifferentiableAt (by simp)) mdifferentiableAt_id,
    mfderiv_id, angularPullback_apply A (hd _) (hd _),
    angularPullback_apply A ((contMDiff_imageMap hW).mdifferentiableAt (by simp)) (hd _),
    ← immersion_comp_reflection_eq_imageMap heW hrW h1]
  simp only [mvfderiv_imageMap hW heW hr hrW h1]
  rfl

include hW heW hr hrW hW' hinv in
/-- Reflecting the second point turns the immersion into the image map. -/
theorem pullback_angularPullback_reflect_snd {q : P.M × P.M} (h2 : q.2 ∈ W')
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map id r) (angularPullback A A.e A.e) q v =
      1 * angularPullback A A.e (fun x => es x - t x • ν) q v := by
  have hd := A.contMDiff_e.mdifferentiable (by simp)
  have h2' := hW' h2
  rw [one_mul, pullback_prodMap_apply mdifferentiableAt_id
    ((hr.contMDiffAt (hW.isOpen.mem_nhds h2')).mdifferentiableAt (by simp)),
    mfderiv_id, angularPullback_apply A (hd _) (hd _),
    angularPullback_apply A (hd _) ((contMDiff_imageMap hW).mdifferentiableAt (by simp)),
    ← immersion_comp_reflection_eq_imageMap heW hrW h2']
  simp only [mvfderiv_imageMap hW heW hr hrW h2']
  exact (hinv _ h2 _ (fun i => ((v i).2, mvfderiv (𝓡∂ (n + 1)) A.e q.1 (v i).1 -
    mvfderiv (𝓡∂ (n + 1)) A.e (r q.2)
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r q.2 (v i).2)))).1

include hW heW hr hrW hW' hinv in
/-- Reflecting both points changes the sign. -/
theorem pullback_angularPullback_reflect_both {q : P.M × P.M} (h1 : q.1 ∈ W) (h2 : q.2 ∈ W')
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map r r) (angularPullback A A.e A.e) q v =
      -1 * angularPullback A A.e A.e q v := by
  have hd := A.contMDiff_e.mdifferentiable (by simp)
  have h2' := hW' h2
  have hrd : ∀ y ∈ W, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y := fun y hy =>
    (hr.contMDiffAt (hW.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [pullback_prodMap_apply (hrd _ h1) (hrd _ h2'), angularPullback_apply A (hd _) (hd _),
    angularPullback_apply A (hd _) (hd _), neg_one_mul,
    immersion_comp_reflection hW heW hrW h1, immersion_comp_reflection hW heW hrW h2', ← map_sub]
  refine Eq.trans ?_ (hinv _ h2 _ (fun i => ((v i).2,
    mvfderiv (𝓡∂ (n + 1)) A.e q.1 (v i).1 - mvfderiv (𝓡∂ (n + 1)) A.e q.2 (v i).2))).2
  refine Eq.trans ?_ (hinv _ h2 (normalReflection ν (A.e q.1 - A.e q.2))
    (fun i => ((v i).2, normalReflection ν
      (mvfderiv (𝓡∂ (n + 1)) A.e q.1 (v i).1 - mvfderiv (𝓡∂ (n + 1)) A.e q.2 (v i).2)))).1
  refine congrArg (A.angular (r q.2, normalReflection ν (A.e q.1 - A.e q.2)))
    (funext fun i => Prod.ext rfl ?_)
  show mvfderiv (𝓡∂ (n + 1)) A.e (r q.1) _ - mvfderiv (𝓡∂ (n + 1)) A.e (r q.2) _ =
    normalReflection ν (mvfderiv (𝓡∂ (n + 1)) A.e q.1 (v i).1 -
      mvfderiv (𝓡∂ (n + 1)) A.e q.2 (v i).2)
  rw [map_sub]
  exact congrArg₂ (fun u w : EuclideanSpace ℝ (Fin N) => u - w)
    (derivAt_comp_reflection hW heW hr hrW h1 _) (derivAt_comp_reflection hW heW hr hrW h2' _)

variable (hs : ∀ x, A.s x = 0) (hgr : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b)

include hW heW hr hrW hs hgr in
/-- **The germ at a seam.**  On a set of pairs around the fixed points the mean `h` of the frame
with itself is pulled back by a reflection of the first or of the second point to the mean with
the image, and by the reflection of both points to its negative. -/
theorem exists_reflectedGerm {Z : Set P.M} (hZW : Z ⊆ W) (hZ : ∀ z ∈ Z, r z = z) :
    ∃ U : Set P.M, IsOpen U ∧ Z ⊆ U ∧ U ⊆ W ∧ (∀ x ∈ U, r x ∈ U) ∧
      ∀ q : P.M × P.M, q.1 ∈ U → q.2 ∈ U →
        pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map r id) (meanPullback A A.e A.e) q =
          meanPullback A (fun x => es x - t x • ν) A.e q ∧
        pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map id r) (meanPullback A A.e A.e) q =
          meanPullback A A.e (fun x => es x - t x • ν) q ∧
        pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map r r) (meanPullback A A.e A.e) q = -meanPullback A A.e A.e q := by
  obtain ⟨U, hU, hZU, hUW, hUr, hinv⟩ := exists_angular_invariant hW heW hr hrW hs hgr hZW hZ
  refine ⟨U, hU, hZU, hUW, hUr, fun q h1 h2 => ?_⟩
  have hrd : ∀ y ∈ U, MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y := fun y hy =>
    (hr.contMDiffAt (hW.isOpen.mem_nhds (hUW hy))).mdifferentiableAt (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [pullback_prodMap_meanPullback A (hrd _ h1) mdifferentiableAt_id
      (pullback_angularPullback_reflect_fst hW heW hr hrW (hUW h1))
      (pullback_angularPullback_reflect_snd hW heW hr hrW hUW hinv (q := q.swap) h1), one_smul]
  · rw [pullback_prodMap_meanPullback A mdifferentiableAt_id (hrd _ h2)
      (pullback_angularPullback_reflect_snd hW heW hr hrW hUW hinv h2)
      (pullback_angularPullback_reflect_fst hW heW hr hrW (q := q.swap) (hUW h2)), one_smul]
  · rw [pullback_prodMap_meanPullback A (hrd _ h1) (hrd _ h2)
      (pullback_angularPullback_reflect_both hW heW hr hrW hUW hinv (hUW h1) h2)
      (pullback_angularPullback_reflect_both hW heW hr hrW hUW hinv (q := q.swap) (hUW h2) h1),
      neg_one_smul]

set_option maxHeartbeats 400000 in
include hW heW hr hrW hs hgr in
/-- **The gauge fixing of a piece at a seam.**  Near the pairs `(z, z)` of points of the seam in the
`A`-part its propagator is the pull-back of `h` minus its reflection in the first point, and in the
`B`-part in the second point, up to one smooth form. -/
theorem exists_seamGaugeFixing (hAo : A.orientation = P.orientation) {Z : Set P.M} (hZW : Z ⊆ W)
    (hZ : ∀ z ∈ Z, r z = z) {f : Q.M → P.M} (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hfd : ∀ x, Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x))
    (hfo : Q.orientation.Preserves P.orientation f) {K : Set Q.N} (hK : IsClopen K)
    (hKZ : ∀ z ∈ K, f (Q.incl z) ∈ Z ∧ t (f (Q.incl z)) = 0) {c : Q.M → Q.M} {U₀ : Set Q.M}
    (hU₀ : IsOpen U₀) (hbU₀ : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ U₀)
    (hc : ∀ x ∈ U₀, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ c x)
    (hcb : ∀ x ∈ U₀, (𝓡∂ (n + 1)).IsBoundaryPoint (c x))
    (hcfix : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → c y = y) :
    ∃ (gf : GaugeFixing Q) (γ : Q.PairForm n),
      (IsSymmetricUpToSmooth gf.propagator ∧
        IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧ VanishesOnParts Q univ γ) ∧
      (∀ p x, (∀ z ∈ Q.incl '' Q.aPart, ∀ᶠ y in 𝓝 z, (gf.repA p x).1.1 y = 0) ∧
        ∀ z ∈ Q.incl '' Q.bPart, ∀ᶠ y in 𝓝 z, (gf.repA p x).1.1 y =
          pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c (gf.repA p x).1.1 y) ∧
      (∀ p x, (∀ z ∈ Q.incl '' Q.bPart, ∀ᶠ y in 𝓝 z, (gf.repB p x).1.1 y = 0) ∧
        ∀ z ∈ Q.incl '' Q.aPart, ∀ᶠ y in 𝓝 z, (gf.repB p x).1.1 y =
          pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c (gf.repB p x).1.1 y) ∧
      (∀ z ∈ K, z ∈ Q.aPart → ∀ᶠ q in 𝓝 (Q.incl z, Q.incl z), gf.propagator q =
        pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map f f)
          (meanPullback A A.e A.e - pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map r id) (meanPullback A A.e A.e)) q - γ q) ∧
      ∀ z ∈ K, z ∈ Q.bPart → ∀ᶠ q in 𝓝 (Q.incl z, Q.incl z), gf.propagator q =
        pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map f f)
          (meanPullback A A.e A.e - pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id r) (meanPullback A A.e A.e)) q - γ q := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  obtain ⟨U, hU, hZU, -, -, hgerm⟩ := exists_reflectedGerm hW heW hr hrW hs hgr hZW hZ
  obtain ⟨B, er, gf, γ, WA, WB, ⟨hBe, hBs, hBg, hBo⟩, -, herK, hsym, hrA, hrB,
      ⟨hWA, hWAm, hWAe⟩, hWB, hWBm, hWBe⟩ :=
    exists_pieceGaugeFixing hW heW hf hfd hK (fun z hz => ⟨hZW (hKZ z hz).1, (hKZ z hz).2⟩)
      hU₀ hbU₀ hc hcb hcfix
  have hm : ∀ {a b : P.M → EuclideanSpace ℝ (Fin N)},
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ a →
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ b →
      pullback II II (Prod.map f f) (meanPullback A a b) = meanPullback B (a ∘ f) (b ∘ f) :=
    fun ha hb => pullback_meanPullback A B hf hfd (by rw [hBo, hAo]; exact hfo) hBe hBs hBg ha hb
  have hnear : ∀ z ∈ K, ∀ᶠ q in 𝓝 (Q.incl z, Q.incl z), (f q.1 ∈ U ∧ f q.2 ∈ U) ∧
      (er =ᶠ[𝓝 q.1] fun y => es (f y) - t (f y) • ν) ∧
        er =ᶠ[𝓝 q.2] fun y => es (f y) - t (f y) • ν := fun z hz => by
    have h1 : ∀ᶠ y in 𝓝 (Q.incl z), f y ∈ U :=
      hf.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (hZU (hKZ z hz).1))
    have h2 := eventually_eventually_nhds.2 (herK z hz)
    filter_upwards [(continuousAt_fst (p := (Q.incl z, Q.incl z))).eventually (h1.and h2),
      (continuousAt_snd (p := (Q.incl z, Q.incl z))).eventually (h1.and h2)] with q a b
    exact ⟨⟨a.1, b.1⟩, a.2, b.2⟩
  refine ⟨gf, γ, hsym, hrA, hrB, fun z hz hzA => ?_, fun z hz hzB => ?_⟩
  · filter_upwards [hnear z hz, hWA.mem_nhds (hWAm z hzA)] with q ⟨⟨h1, h2⟩, he1, _⟩ hq
    rw [hWAe q hq, meanPullback_congr B he1 (EventuallyEq.refl (𝓝 q.2) B.e),
      Manifold.pullback_sub, Pi.sub_apply, hm A.contMDiff_e A.contMDiff_e, ← hBe,
      show pullback II II (Prod.map f f) (pullback II II (Prod.map r id) (meanPullback A A.e A.e)) q
        = pullback II II (Prod.map f f) (meanPullback A (fun x => es x - t x • ν) A.e) q from
          congrArg (fun w : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
            [⋀^Fin n]→L[ℝ] ℝ => w.compContinuousLinearMap (mfderiv II II (Prod.map f f) q))
          (hgerm (Prod.map f f q) h1 h2).1,
      hm (contMDiff_imageMap hW) A.contMDiff_e, ← hBe]
    rfl
  · filter_upwards [hnear z hz, hWB.mem_nhds (hWBm z hzB)] with q ⟨⟨h1, h2⟩, _, he2⟩ hq
    rw [hWBe q hq, meanPullback_congr B (EventuallyEq.refl (𝓝 q.1) B.e) he2,
      Manifold.pullback_sub, Pi.sub_apply, hm A.contMDiff_e A.contMDiff_e, ← hBe,
      show pullback II II (Prod.map f f) (pullback II II (Prod.map id r) (meanPullback A A.e A.e)) q
        = pullback II II (Prod.map f f) (meanPullback A A.e (fun x => es x - t x • ν)) q from
          congrArg (fun w : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
            [⋀^Fin n]→L[ℝ] ℝ => w.compContinuousLinearMap (mfderiv II II (Prod.map f f) q))
          (hgerm (Prod.map f f q) h1 h2).2.1,
      hm A.contMDiff_e (contMDiff_imageMap hW), ← hBe]
    rfl

end QuantisationTheory.BVBFV
