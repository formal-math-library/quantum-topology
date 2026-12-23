import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.TwistedUnknotDiagram
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureSplitting
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.DeterminantInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ResidueSplit
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.PairDeletion
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples

/-!
# Flat framed links

The empty link is flat. So is the unknot framed zero: with a circle through its disc, framed by
membership in the sublink, it is deleted by Kirby moves, and the signature of the pair is zero.

## Main results

* `Canon.SpatialFramedLink.isFlat_of_numComponents_eq_zero`
* `Canon.SpatialFramedLink.isFlat_flatUnknot`
-/

noncomputable section

open Finset Function Matrix Metric
open scoped ContDiff Real

namespace Canon

/-- A matrix with a zero diagonal entry such that the form vanishes on the vectors whose image
vanishes there has signature zero. -/
theorem IntegralForm.signature_eq_zero_of_isotropic {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hA : A.IsSymm) (s : Finset n) (h₀ : ∀ i ∈ s, ∀ j ∈ s, A i j = 0)
    (h : ∀ x ∈ IntegralForm.polarSubspace A s, IntegralForm.realForm A x = 0) :
    IntegralForm.signature A = 0 := by
  have key : ∀ {V : Type _} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V),
      (∀ x, Q x = 0) → (sigPos Q : ℤ) - sigNeg Q = 0 := fun Q hQ => by
    have h₁ : sigPos (-Q) = sigNeg Q := sigPos_neg
    rw [show -Q = Q from QuadraticMap.ext fun x => by simp [hQ x]] at h₁
    rw [h₁, sub_self]
  rw [IntegralForm.signature_eq_add_polar hA s,
    key ((IntegralForm.realForm A).restrict _) fun x => h x x.2, add_zero]
  refine key _ fun x => ?_
  rw [IntegralForm.realForm_eq_dotProduct,
    show A.submatrix (fun i : s => i.1) (fun i : s => i.1) = 0 from
      Matrix.ext fun i j => h₀ i.1 i.2 j.1 j.2]
  simp

/-- The zero matrix has signature zero. -/
theorem IntegralForm.signature_eq_zero_of_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (h : A = 0) : IntegralForm.signature A = 0 := by
  subst h
  exact IntegralForm.signature_eq_zero_of_isotropic isSymm_zero ∅ (by simp) fun x _ => by
    simp [IntegralForm.realForm_eq_dotProduct]

namespace SpatialFramedLink

/-- The empty link is flat. -/
theorem isFlat_of_numComponents_eq_zero {F : SpatialFramedLink} (h : F.numComponents = 0) :
    F.IsFlat := by
  have : IsEmpty (Fin F.numComponents) := h ▸ Fin.isEmpty
  refine ⟨Matrix.ext fun i => isEmptyElim i, fun C => ⟨F, F, Embedding.refl _,
    fun i => isEmptyElim i, fun i => isEmptyElim i, ?_, fun i => isEmptyElim i, .refl _, ?_⟩⟩
  · rw [det_isEmpty]
    exact odd_one
  · rw [IntegralForm.signature_eq_zero_of_eq_zero (Subsingleton.elim F.linkingMatrix 0)]
    simp

open SurgeryExamples in
/-- The horizontal circle framed zero and a strand through its disc framed `p`: a link that is
Kirby equivalent to the empty one and extends the flat unknot. -/
theorem exists_flatUnknot_meridian (p : ℤ) :
    ∃ (G E : SpatialFramedLink) (κ : Fin 2 ≃ Fin G.numComponents)
      (e : Fin CircleFraming.flatUnknot.numComponents ↪ Fin G.numComponents),
      CircleFraming.flatUnknot.IsExtension G e ∧ (∀ i, e i = κ 0) ∧
        G.linkingMatrix (κ 0) (κ 0) = 0 ∧ G.linkingMatrix (κ 1) (κ 1) = p ∧
        E.numComponents = 0 ∧ G.IsKirbyEquivalent E := by
  obtain ⟨v, hv, hn⟩ := exists_framingNumber_eq_apply hopf.toLink ![0, p]
  let G : SpatialFramedLink :=
    { toLink := hopf.toLink
      framing := ![fun _ => HopfPair.up, v (1 : Fin 2)]
      isFraming := Fin.forall_fin_two.2 ⟨CircleFraming.isFraming_up, hv (1 : Fin 2)⟩ }
  let E : SpatialFramedLink :=
    { numComponents := 0
      curve := fun i => i.elim0
      smooth := fun i => i.elim0
      periodic := fun i => i.elim0
      deriv_ne_zero := fun i => i.elim0
      eq_imp := fun i => i.elim0
      framing := fun i => i.elim0
      isFraming := fun i => i.elim0 }
  let U := CircleFraming.flatUnknot
  have : Subsingleton (Fin U.numComponents) := inferInstanceAs (Subsingleton (Fin 1))
  let u : Fin U.numComponents := (0 : Fin 1)
  let e : Fin U.numComponents ↪ Fin G.numComponents :=
    ⟨fun _ => (0 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩
  have he : U.IsExtension G e := fun i =>
    ⟨(CircleFraming.curve_unlink_one i).symm, rfl⟩
  have h00 : G.linkingMatrix (0 : Fin 2) (0 : Fin 2) = 0 := by
    rw [show (0 : Fin 2) = e u from rfl]
    exact (he.linkingMatrix_eq u u).trans
      (congrFun (congrFun BottomTangleExamples.linkingMatrix_flatUnknot u) u)
  have h11 : G.linkingMatrix (1 : Fin 2) (1 : Fin 2) = p := by
    refine (linkingMatrix_eq_of_curves (L' := G) (L := ⟨hopf.toLink, v, hv⟩) (i := (1 : Fin 2))
      (k := (1 : Fin 2)) (i' := (1 : Fin 2)) (k' := (1 : Fin 2)) Iff.rfl rfl rfl rfl).trans ?_
    exact (dif_pos rfl).trans (hn (1 : Fin 2))
  refine ⟨G, E, Equiv.refl _, e, he, fun _ => rfl, h00, h11, rfl, ?_⟩
  let d : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
      Complex.imCLM.smulRight (EuclideanSpace.single 1 1)
  have hd : ∀ z : ℂ, d z 0 = z.re ∧ d z 1 = z.im ∧ d z 2 = 0 := fun z => by simp [d]
  have hinj : Injective d := fun z w h => Complex.ext
    (by simpa [(hd z).1, (hd w).1] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h)
    (by simpa [(hd z).2.1, (hd w).2.1] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h)
  let f₀ : Option (Option (Fin 0)) ≃ Fin 2 :=
    { toFun := fun x => x.elim 0 fun _ => 1
      invFun := fun i => if i = 0 then none else some none
      left_inv := fun x => by
        rcases x with _ | _ | k
        exacts [if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0), k.elim0]
      right_inv := Fin.forall_fin_two.2
        ⟨by simp, by simp [show (1 : Fin 2) ≠ 0 by decide]⟩ }
  let f : Option (Option (Fin E.numComponents)) ≃ Fin G.numComponents := f₀
  refine isKirbyEquivalent_of_meridianDisc f (fun k => k.elim0) ?_ isOpen_univ
    (Set.subset_univ _) d.contDiff.contDiffOn (fun z _ => ?_) hinj.injOn ?_ ⟨0, ?_, fun z => ?_⟩ ?_
  · exact (dif_pos rfl : G.linkingMatrix (0 : Fin 2) (0 : Fin 2) = _).symm.trans h00
  · rw [d.fderiv]
    exact hinj
  · have hc : ∀ t, d (rimPoint t) = HopfPair.horizontalCircle t := fun t => by
      obtain ⟨h0, h1, h2⟩ := hd (rimPoint t)
      ext i
      fin_cases i <;>
        simp_all [rimPoint, circleMap, HopfPair.horizontalCircle, Complex.exp_re, Complex.exp_im]
    rw [← range_rimPoint, ← Set.range_comp]
    exact congrArg Set.range (funext fun t => (hc t).symm)
  · show d 0 = strand 0
    ext i
    fin_cases i <;> simp [strand]
  · intro h
    have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
    rw [d.fderiv] at h2
    have hs : deriv (G.curve (f (some none))) 0 = deriv strand 0 := rfl
    simp only [hs, deriv_strand, (hd z).2.2] at h2
    simp [Real.pi_ne_zero] at h2
  · intro z hz hz0 x hzx
    obtain ⟨t, ht⟩ := hzx
    rcases x with _ | k
    · change strand t = d z at ht
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) ht
      have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) ht
      have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) ht
      simp only [(hd z).1, (hd z).2.1, (hd z).2.2] at h0 h1 h2
      simp [strand] at h0 h1 h2
      have hs := Real.sin_sq_add_cos_sq (2 * π * t)
      have hzn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have := Complex.sq_norm z
        rw [Complex.normSq_apply] at this
        nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z]
      rw [h2] at hs
      rcases sq_eq_one_iff.1 (by linarith : Real.cos (2 * π * t) ^ 2 = 1) with hc | hc
      · exact hz0 (Complex.ext (by rw [Complex.zero_re, ← h0, hc]; ring)
          (by rw [Complex.zero_im, ← h1]))
      · rw [hc] at h0
        nlinarith
    · exact k.elim0

/-- The unknot framed zero is flat. -/
theorem isFlat_flatUnknot : CircleFraming.flatUnknot.IsFlat := by
  classical
  set U := CircleFraming.flatUnknot
  refine ⟨BottomTangleExamples.linkingMatrix_flatUnknot, fun C => ?_⟩
  have : Subsingleton (Fin U.numComponents) := inferInstanceAs (Subsingleton (Fin 1))
  let u : Fin U.numComponents := (0 : Fin 1)
  obtain ⟨G, E, κ, e, he, hκ, h00, h11, hE, hK⟩ :=
    exists_flatUnknot_meridian (if u ∈ C then 1 else 0)
  have : IsEmpty (Fin E.numComponents) := hE ▸ Fin.isEmpty
  have hs : G.linkingMatrix (κ 1) (κ 0) = G.linkingMatrix (κ 0) (κ 1) :=
    G.isSymm_linkingMatrix.apply _ _
  set a := G.linkingMatrix (κ 0) (κ 1)
  have hdet : G.linkingMatrix.det = -(a * a) := by
    rw [← det_submatrix_equiv_self κ, det_fin_two]
    simp [h00, hs]
    exact Or.inl rfl
  have ha : a * a = 1 := by
    have h := hK.natAbs_det_eq
    rw [hdet, det_isEmpty, Int.natAbs_neg, Int.natAbs_mul] at h
    rcases Int.natAbs_eq_iff.1 (Nat.eq_one_of_mul_eq_one_left h) with e | e <;> simp [e]
  refine ⟨G, E, e, he, fun i => ?_, by rw [hdet, ha]; decide, fun i => isEmptyElim i, hK, ?_⟩
  · have hC : ∀ g : Fin G.numComponents → ZMod 2, ∑ j ∈ C.map e, g j =
        if u ∈ C then g (κ 0) else 0 := fun g => by
      rw [Finset.sum_map]
      by_cases hu : u ∈ C
      · rw [if_pos hu, Finset.eq_singleton_iff_unique_mem.2 ⟨hu, fun _ _ => Subsingleton.elim _ _⟩,
          Finset.sum_singleton, hκ]
      · rw [if_neg hu, show C = ∅ from
          Finset.eq_empty_of_forall_notMem fun j => Subsingleton.elim u j ▸ hu, Finset.sum_empty]
    rw [hC]
    obtain ⟨j, rfl⟩ := κ.surjective i
    have ha2 : (a : ZMod 2) = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one ha with e | e <;> rw [e] <;> rfl
    fin_cases j
    · simp [h00]
    · simp only [Fin.mk_one, hs, h11]
      split_ifs with hu <;> simp [ha2]
  · have hG : IntegralForm.signature G.linkingMatrix = 0 := by
      refine IntegralForm.signature_eq_zero_of_isotropic G.isSymm_linkingMatrix {κ 0}
        (by simp [h00]) fun x hx => ?_
      have h0 : (G.linkingMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) (κ 0) = 0 :=
        hx _ (Finset.mem_singleton_self _)
      have h1 : x (κ 1) = 0 := by
        have : (a : ℝ) * x (κ 1) = 0 := by
          simpa [Matrix.mulVec, dotProduct, ← κ.sum_comp, Fin.sum_univ_two, h00] using h0
        refine (mul_eq_zero.1 this).resolve_left ?_
        refine Int.cast_ne_zero.2 ?_
        exact fun h => by simp [h] at ha
      rw [IntegralForm.realForm_eq_dotProduct, dotProduct, ← κ.sum_comp, Fin.sum_univ_two, h0, h1]
      simp
    rw [hG, IntegralForm.signature_eq_zero_of_eq_zero (Subsingleton.elim E.linkingMatrix 0),
      IntegralForm.signature_eq_zero_of_eq_zero BottomTangleExamples.linkingMatrix_flatUnknot]
    simp

end SpatialFramedLink

end Canon

end
