/-
A link with a meridian of one of its components added.
-/
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Manifold3.SlamDunk.Squash

/-!
# Adding a meridian

`L.HasMeridian j L'` says that the link `L'` of space is the link `L` followed by one more
component, the counterclockwise meridian `t ↦ T j (0, e^{it} / 2)` of the component `j` in some
tube `T` of `L` in the 3-sphere that preserves orientation.

## Main definitions

* `Knot.Link.HasMeridian L j L'`.

## Main results

* `Knot.Link.hasMeridian_of_linkingNumber`: a tube of `L` in space whose meridian links the
  component once gives such a link.
* `Knot.Link.HasMeridian.linkingNumber_last`: the linking numbers of the meridian.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

variable {n : ℕ}

/-- The link `L'` is the link `L` with the counterclockwise meridian of the component `j` as a
last component. -/
def Link.HasMeridian (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (j : Fin n)
    (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) : Prop :=
  (∀ i t, L' (Fin.castSucc i) t = L i t) ∧
    ∃ T : Tube L.toSphere, T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ t : ℝ, stereoInv (L' (Fin.last n) t) = T j (0, Complex.exp (t * Complex.I) / 2)

namespace Tube

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Reflecting the discs of the negative components of a tube gives a tube that preserves
orientation. -/
theorem exists_preservesOrientation_eq (T : Tube L) :
    ∃ T' : Tube L, T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ i, T' i = T i ∨ T' i = T.conj i := by
  classical
  let T' : Tube L :=
    { toFun := fun i => if (T.meridianPair i).sphereLinkingNumber 0 1 = 1 then T i else T.conj i
      contMDiff' := fun i => by split_ifs; exacts [T.contMDiff i, T.conj.contMDiff i]
      periodic' := fun i => by split_ifs; exacts [T.periodic i, T.conj.periodic i]
      mfderiv_injective' := fun i p => by
        by_cases hi : (T.meridianPair i).sphereLinkingNumber 0 1 = 1
        · rw [if_pos hi]; exact T.mfderiv_injective i p
        · rw [if_neg hi]; exact T.conj.mfderiv_injective i p
      injective' := fun i j s t w w' h => by
        have hij : i = j := by
          split_ifs at h <;> exact (T.injective h).1
        subst hij
        split_ifs at h
        exacts [T.injective h, T.conj.injective h]
      core' := fun i t => by split_ifs; exacts [T.core i t, T.conj.core i t] }
  refine ⟨T', ?_, fun i => (em _).imp (fun h => if_pos h) fun h => if_neg h⟩
  rw [preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
  intro i
  by_cases hi : (T.meridianPair i).sphereLinkingNumber 0 1 = 1
  · rw [show T'.meridianPair i = T.meridianPair i from Link.ext fun j t => by
      revert j
      refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
      exact congrFun (if_pos hi) _]
    exact hi
  · rw [show T'.meridianPair i = T.conj.meridianPair i from Link.ext fun j t => by
      revert j
      refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
      exact congrFun (if_neg hi) _,
      meridianPair_conj, Link.sphereLinkingNumber_reorient_of_ne _ (by simp)]
    obtain ⟨ε, hε, -, hm, -⟩ := T.exists_sign_frameDet_sphereLinkingNumber i
    rw [hm] at hi ⊢
    rcases hε with rfl | rfl
    · exact absurd rfl hi
    · norm_num

/-- The point of parameter `t` of the meridian of the tube squeezed by `3` is at radius `1/2`. -/
theorem radialShrink_three_exp (t : ℝ) :
    radialShrink 3 (Complex.exp (t * Complex.I)) = Complex.exp (t * Complex.I) / 2 := by
  have h : √(1 + 3 * Complex.normSq (Complex.exp (t * Complex.I))) = 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      show (1 : ℝ) + 3 * 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [radialShrink, h, Complex.real_smul]
  push_cast
  ring

end Tube

namespace Link

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {j : Fin n}
  {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}

/-- A tube of a link of space whose meridian at radius `1/2` links the component `j` once gives
the link with a meridian of `j` added. -/
theorem hasMeridian_of_linkingNumber (T : Tube L) (h : ∀ i t, L' (Fin.castSucc i) t = L i t)
    (hm : ∀ t : ℝ, L' (Fin.last n) t = T j (0, Complex.exp (t * Complex.I) / 2))
    (hlk : L'.linkingNumber (Fin.castSucc j) (Fin.last n) = 1) :
    L.HasMeridian j L' := by
  obtain ⟨U, hU, hUT⟩ := T.toSphere.exists_preservesOrientation_eq
  have hmer : ∀ t : ℝ, stereoInv (L' (Fin.last n) t) =
      T.toSphere j (0, Complex.exp (t * Complex.I) / 2) := fun t => congrArg stereoInv (hm t)
  rcases hUT j with hj | hj
  · exact ⟨h, U, hU, fun t => by rw [hj, hmer]⟩
  · have h3 : ∀ _ : Fin n, (0 : ℝ) ≤ 3 := fun _ => by norm_num
    have h1 := (Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair _).1
      (Tube.squash_preservesOrientation hU (fun _ => 3) h3) j
    let f : Fin 2 ↪ Fin (n + 1) := ⟨![Fin.castSucc j, Fin.last n], fun a b => by
      revert a b
      simp [Fin.forall_fin_two, (Fin.castSucc_lt_last j).ne, (Fin.castSucc_lt_last j).ne']⟩
    have hpair : (U.squash (fun _ => 3) h3).meridianPair j =
        (L'.toSphere.sublink f).reorient ![false, true] := by
      refine Link.ext fun k t => ?_
      revert k
      refine Fin.forall_fin_two.2 ⟨congrArg stereoInv (h j t).symm, ?_⟩
      rw [Tube.meridianPair_one, Tube.squash_apply, Tube.radialShrink_three_exp, hj,
        Tube.conj_apply, map_div₀, ← Complex.exp_conj, map_ofNat]
      refine Eq.trans ?_ (hmer (-t)).symm
      congr 2
      simp
    rw [hpair, sphereLinkingNumber_reorient_of_ne _ (by simp), sphereLinkingNumber_sublink,
      sphereLinkingNumber_toSphere] at h1
    change -(L'.linkingNumber (Fin.castSucc j) (Fin.last n)) = 1 at h1
    rw [hlk] at h1
    norm_num at h1

/-- The meridian links its component once and the other components not at all. -/
theorem HasMeridian.linkingNumber_last (h : L.HasMeridian j L') (i : Fin n) :
    L'.linkingNumber (Fin.castSucc i) (Fin.last n) = if i = j then 1 else 0 := by
  obtain ⟨hL, T, hT, hm⟩ := h
  rw [← sphereLinkingNumber_toSphere]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have h3 : ∀ _ : Fin n, (0 : ℝ) ≤ 3 := fun _ => by norm_num
    let f : Fin 2 ↪ Fin (n + 1) := ⟨![Fin.castSucc i, Fin.last n], fun a b => by
      revert a b
      simp [Fin.forall_fin_two, (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last i).ne']⟩
    have hpair : (T.squash (fun _ => 3) h3).meridianPair i = L'.toSphere.sublink f := by
      refine Link.ext fun k t => ?_
      revert k
      refine Fin.forall_fin_two.2 ⟨congrArg stereoInv (hL i t).symm, ?_⟩
      rw [Tube.meridianPair_one, Tube.squash_apply, Tube.radialShrink_three_exp, ← hm]
      rfl
    have h1 := (Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair _).1
      (Tube.squash_preservesOrientation hT (fun _ => 3) h3) i
    rw [hpair, sphereLinkingNumber_sublink] at h1
    exact h1
  · rw [if_neg hij]
    have hcd : ContDiff ℝ ∞ fun w : ℂ => ((0 : ℝ), w / 2) :=
      contDiff_const.prodMk (contDiff_id.div_const 2)
    refine sphereLinkingNumber_eq_zero_of_disc _ _ _ (d := fun w => T j (0, w / 2))
      ((T.contMDiff_self j).comp hcd.contMDiff) (fun t => (hm t).symm) fun w _ => ?_
    rintro ⟨s, hs⟩
    rw [toSphere_apply, hL] at hs
    have hs' : T j (0, w / 2) = T i (s, 0) := by
      rw [T.core]
      exact hs.symm
    exact hij (T.injective hs').1.symm

end Link

end Knot

end
