import Canon.Other.Proofs.Lemmas.Knot.PoleTurn
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.PL.ComplexMotion
import Canon.Other.Proofs.Lemmas.Topology.MovePoint
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Motions of the three-sphere that are fixed off a compact set of space

A homeomorphism of space that is the identity off a compact set extends over the point at infinity
to a homeomorphism of the sphere, which is isotopic to the identity by the Alexander trick. With
the half turn that exchanges the poles, these motions bring every point to the north pole.

## Main results

* `Canon.exists_areIsotopic_extension`
* `Canon.exists_areIsotopic_apply_eq_northPole`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval Real

namespace Canon

open SphereThree

/-- A continuous bijection of a Hausdorff space that is the identity off a compact set, as a
homeomorphism. -/
theorem exists_homeomorph_of_eqOn_compl {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → X}
    (hf : Continuous f) (hb : Function.Bijective f) {K : Set X} (hK : IsCompact K)
    (hid : EqOn f id Kᶜ) : ∃ g : X ≃ₜ X, ∀ x, g x = f x := by
  let e := Equiv.ofBijective f hb
  have hK' : MapsTo e.symm K K := fun y hy => by
    by_contra h
    have : e.symm y = y := (hid h).symm.trans (e.apply_symm_apply y)
    exact h (this.symm ▸ hy)
  have h1 : ContinuousOn e.symm K := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (C ∩ K), ?_, ?_⟩
    · exact ((hK.inter_left hC).image hf).isClosed
    · ext y
      refine ⟨fun ⟨hy, hyK⟩ => ⟨⟨e.symm y, ⟨hy, hK' hyK⟩, e.apply_symm_apply y⟩, hyK⟩, ?_⟩
      rintro ⟨⟨x, hx, rfl⟩, hyK⟩
      exact ⟨show e.symm (e x) ∈ C by rw [e.symm_apply_apply]; exact hx.1, hyK⟩
  have h2 : ∀ y ∈ closure Kᶜ, e.symm y = y := fun y hy =>
    e.symm_apply_eq.2 ((hid.closure hf continuous_id hy).symm)
  refine ⟨⟨e, hf, ?_⟩, fun _ => rfl⟩
  refine continuousOn_univ.1 ?_
  rw [show (univ : Set X) = K ∪ closure Kᶜ from
    (eq_univ_of_forall fun x => (em (x ∈ K)).imp_right fun h => subset_closure h).symm]
  exact h1.union_of_isClosed (continuousOn_id.congr h2) hK.isClosed isClosed_closure

/-- A homeomorphism of space that is the identity off a compact set extends to a homeomorphism of
the sphere which is the identity off the image of that set and isotopic to the identity. -/
theorem exists_areIsotopic_extension
    (G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsCompact D) (hG : EqOn G id Dᶜ) :
    ∃ Φ : SphereThree ≃ₜ SphereThree, AreIsotopic (Homeomorph.refl SphereThree) Φ ∧
      (∀ p, Φ (toSphereThree p) = toSphereThree (G p)) ∧
      ∀ q ∉ toSphereThree '' D, Φ q = q := by
  obtain ⟨R, hR⟩ := hD.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨H, hH, hH0, hH1, hHb, hHid⟩ := exists_isotopy_of_eq_id_off_bounded G (R := R)
    fun x hx => hG fun h => absurd (mem_closedBall_zero_iff.1 (hR h)) hx.not_ge
  let r : I × EuclideanSpace ℝ (Fin 3) → I × EuclideanSpace ℝ (Fin 3) :=
    fun z => (z.1, H z.1 z.2)
  have hr : Continuous r := continuous_fst.prodMk
    (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hrb : Function.Bijective r := by
    refine ⟨fun a b h => ?_, fun b => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      change a.1 = b.1 at h1
      change H a.1 a.2 = H b.1 b.2 at h2
      rw [h1] at h2
      exact Prod.ext h1 ((hHb _).1 h2)
    · obtain ⟨x, hx⟩ := (hHb b.1).2 b.2
      exact ⟨(b.1, x), Prod.ext rfl hx⟩
  have hK : IsCompact ((univ : Set I) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max R 0)) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hrid : ∀ z ∉ (univ : Set I) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max R 0),
      r z = z := fun z hz => Prod.ext rfl (hHid _ z.1.2 _ (lt_of_not_ge fun h =>
        hz ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩))
  obtain ⟨r', hr'⟩ := exists_homeomorph_of_eqOn_compl hr hrb hK hrid
  obtain ⟨F, hF, hFid⟩ := exists_homeomorph_extend
    (j := (Prod.map id toSphereThree : I × EuclideanSpace ℝ (Fin 3) → I × SphereThree))
    (IsOpenEmbedding.id.prodMap isOpenEmbedding_toSphereThree) r' hK fun z hz => by
      rw [hr', hrid z hz]
  obtain ⟨Φ, hΦ, hΦid⟩ := exists_homeomorph_extend isOpenEmbedding_toSphereThree G hD
    fun x hx => hG hx
  refine ⟨Φ, ⟨F, fun z => ?_, fun q => ?_, fun q => ?_⟩, hΦ, hΦid⟩
  · by_cases h : z.2 = northPole
    · rw [hFid z]
      rintro ⟨w, -, hw⟩
      exact toSphereThree_ne_northPole w.2 ((congrArg Prod.snd hw).trans h)
    · have e := hF (z.1, ofSphereThree z.2)
      rw [Prod.map_apply, id_eq, toSphereThree_ofSphereThree h, Prod.mk.eta, hr'] at e
      rw [e]
      rfl
  · by_cases h : q = northPole
    · refine hFid _ ?_
      rintro ⟨w, -, hw⟩
      exact toSphereThree_ne_northPole w.2 ((congrArg Prod.snd hw).trans h)
    · have e := hF (0, ofSphereThree q)
      rw [Prod.map_apply, id_eq, toSphereThree_ofSphereThree h, hr'] at e
      rw [e, Prod.map_apply]
      simp [hH0, toSphereThree_ofSphereThree h]
  · by_cases h : q = northPole
    · subst h
      rw [hFid (1, northPole), hΦid]
      · exact fun ⟨w, _, hw⟩ => toSphereThree_ne_northPole w hw
      · rintro ⟨w, -, hw⟩
        exact toSphereThree_ne_northPole w.2 (congrArg Prod.snd hw)
    · have e := hF (1, ofSphereThree q)
      rw [Prod.map_apply, id_eq, toSphereThree_ofSphereThree h, hr'] at e
      have e' := hΦ (ofSphereThree q)
      rw [toSphereThree_ofSphereThree h] at e'
      rw [e, e', Prod.map_apply]
      simp [hH1]

/-- The turn by an angle in the plane of the first and last coordinates. -/
def poleRotation (θ : ℝ) (q : SphereThree) : SphereThree :=
  mk' !₂[Real.cos θ * q.1 0 - Real.sin θ * q.1 3, q.1 1, q.1 2,
      Real.sin θ * q.1 0 + Real.cos θ * q.1 3] (by
    simp only [Matrix.cons_val]
    linear_combination (q.1 0 ^ 2 + q.1 3 ^ 2) * Real.cos_sq_add_sin_sq θ + sq_sum_eq_one q)

theorem continuous_poleRotation : Continuous fun p : ℝ × SphereThree => poleRotation p.1 p.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

theorem poleRotation_neg (θ : ℝ) (q : SphereThree) : poleRotation (-θ) (poleRotation θ q) = q := by
  ext i
  fin_cases i <;>
    simp only [poleRotation, mk', Real.cos_neg, Real.sin_neg, PiLp.toLp_apply, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination q.1 0 * Real.cos_sq_add_sin_sq θ
  · linear_combination q.1 3 * Real.cos_sq_add_sin_sq θ

theorem poleRotation_apply_neg (θ : ℝ) (q : SphereThree) :
    poleRotation θ (poleRotation (-θ) q) = q := by
  conv_lhs => arg 1; rw [← neg_neg θ]
  exact poleRotation_neg (-θ) q

/-- The half turn that exchanges the poles is isotopic to the identity. -/
theorem areIsotopic_poleTurn : AreIsotopic (Homeomorph.refl SphereThree) poleTurn := by
  have h₁ : Continuous fun x : I × SphereThree => poleRotation ((x.1 : ℝ) * π) x.2 :=
    continuous_poleRotation.comp₂ (by fun_prop) continuous_snd
  have h₂ : Continuous fun x : I × SphereThree => poleRotation (-((x.1 : ℝ) * π)) x.2 :=
    continuous_poleRotation.comp₂ (by fun_prop) continuous_snd
  let F : I × SphereThree ≃ₜ I × SphereThree :=
    { toFun := fun x => (x.1, poleRotation (x.1 * π) x.2)
      invFun := fun x => (x.1, poleRotation (-(x.1 * π)) x.2)
      left_inv := fun x => Prod.ext rfl (poleRotation_neg ((x.1 : ℝ) * π) x.2)
      right_inv := fun x => Prod.ext rfl (poleRotation_apply_neg ((x.1 : ℝ) * π) x.2)
      continuous_toFun := continuous_fst.prodMk h₁
      continuous_invFun := continuous_fst.prodMk h₂ }
  refine ⟨F, fun _ => rfl, fun q => Prod.ext rfl ?_, fun q => Prod.ext rfl ?_⟩ <;>
  · ext i
    fin_cases i <;> simp [F, poleRotation, poleTurn, mk']

/-- Every point of the sphere goes to the north pole by a motion isotopic to the identity. -/
theorem exists_areIsotopic_apply_eq_northPole (q : SphereThree) :
    ∃ Φ : SphereThree ≃ₜ SphereThree, AreIsotopic (Homeomorph.refl SphereThree) Φ ∧
      Φ q = northPole := by
  by_cases hq : q = northPole
  · exact ⟨Homeomorph.refl _, AreIsotopic.refl _, hq⟩
  set a := ofSphereThree q with ha
  obtain ⟨G, hG, hGid⟩ := exists_homeomorph_move (E := EuclideanSpace ℝ (Fin 3))
    (U := ball (0 : EuclideanSpace ℝ (Fin 3)) (‖a‖ + 1)) isOpen_ball
    (convex_ball _ _).isPreconnected (mem_ball_zero_iff.2 (lt_add_one _) : a ∈ _)
    (mem_ball_self (by positivity))
  obtain ⟨Φ, hΦ, hΦG, -⟩ := exists_areIsotopic_extension G (isCompact_closedBall 0 (‖a‖ + 1))
    fun z hz => hGid z fun h => hz (ball_subset_closedBall h)
  refine ⟨Φ.trans poleTurn, ?_, ?_⟩
  · exact AreIsotopic.trans_congr hΦ areIsotopic_poleTurn
  · have e := hΦG a
    rw [toSphereThree_ofSphereThree hq, hG] at e
    show poleTurn (Φ q) = northPole
    rw [e]
    ext i
    fin_cases i <;> simp [poleTurn, toSphereThree, mk', northPole, sqLength]

end Canon

end
