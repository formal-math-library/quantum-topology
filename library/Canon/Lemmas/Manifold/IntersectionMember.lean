/-
Intersections in one member of a family.
-/
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Walker.Exchange.TwoFamilies

/-!
# Families of maps and their members

Let `φ` be a family of maps `S → N` over a vector space `P`.  The points of a map `c` to `N` on the
member `φ s` are those of the map `a ↦ (c a, s)` on the map `(p, t) ↦ (φ t p, t)` to `N × P`, with
the same signs.

## Main results

* `Manifold.surjective_sumDeriv_member_iff`: transversality.
* `Manifold.intersectionSign_member`: the signs.
-/

open Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Orientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A shear along the first factor keeps orientations. -/
theorem congr_shear_prod (T : (E × F) ≃ₗ[ℝ] E × F) (L : F →ₗ[ℝ] E)
    (hT : ∀ x y, T (x, y) = (x + L y, y)) (oE : Orientation ℝ E (Fin (finrank ℝ E)))
    (oF : Orientation ℝ F (Fin (finrank ℝ F))) :
    Orientation.congr T (Orientation.prod oE oF) = Orientation.prod oE oF := by
  have h : T = (LinearEquiv.prodComm ℝ E F).trans
      (((LinearEquiv.refl ℝ F).skewProd (LinearEquiv.refl ℝ E) L).trans
        (LinearEquiv.prodComm ℝ F E)) := by
    ext x <;> simp [hT, LinearEquiv.skewProd_apply]
  rw [h, congr_trans_apply, congr_trans_apply]
  rcases Nat.even_or_odd (finrank ℝ E * finrank ℝ F) with he | ho
  · rw [congr_prodComm_prod_of_even he, Manifold.congr_skewProd_refl,
      congr_prodComm_prod_of_even (mul_comm (finrank ℝ E) _ ▸ he)]
  · rw [congr_prodComm_prod_of_odd ho, congr_neg, Manifold.congr_skewProd_refl, congr_neg,
      congr_prodComm_prod_of_odd (mul_comm (finrank ℝ E) _ ▸ ho)]
    exact neg_neg (Orientation.prod oE oF)

end Orientation

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {S : Type*} [TopologicalSpace S] [ChartedSpace HB S] [IsManifold IB ∞ S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {c : A → N} {φ : S × P → N} {s : P} {a : A} {b : S}

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EB] [IsManifold IB ∞ S]
  [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [FiniteDimensional ℝ P] in
/-- The differentials of a map at one time and of a family. -/
theorem exists_sumDeriv_member (hc : MDifferentiableAt IA IN c a)
    (hφ : MDifferentiableAt (IB.prod 𝓘(ℝ, P)) IN φ (b, s)) :
    ∃ L : P →ₗ[ℝ] EN, ∀ (u : EA) (w : EB) (τ : P),
      sumDeriv IA (IB.prod 𝓘(ℝ, P)) (IN.prod 𝓘(ℝ, P)) (fun a => (c a, s)) (fun q => (φ q, q.2)) a
        (b, s) (u, (w, τ)) = (sumDeriv IA IB IN c (fun p => φ (p, s)) a b (u, w) + L τ, τ) := by
  let D : EB × P →L[ℝ] EN := mfderiv (IB.prod 𝓘(ℝ, P)) IN φ (b, s)
  refine ⟨D.toLinearMap.comp (LinearMap.inr ℝ EB P), fun u w τ => ?_⟩
  have h1 : HasMFDerivAt IB IN (fun p => φ (p, s)) b (D.comp (ContinuousLinearMap.inl ℝ EB P)) :=
    hφ.hasMFDerivAt.comp b ((hasMFDerivAt_id b).prodMk (hasMFDerivAt_const s b))
  have h2 : HasMFDerivAt IA (IN.prod 𝓘(ℝ, P)) (fun a => (c a, s)) a
      ((mfderiv IA IN c a).prod 0) := hc.hasMFDerivAt.prodMk (hasMFDerivAt_const s a)
  have h3 : HasMFDerivAt (IB.prod 𝓘(ℝ, P)) (IN.prod 𝓘(ℝ, P)) (fun q => (φ q, q.2)) (b, s)
      (D.prod (ContinuousLinearMap.snd ℝ EB P)) :=
    hφ.hasMFDerivAt.prodMk (hasMFDerivAt_snd (b, s))
  have e1 : (show EN × P from mfderiv IA (IN.prod 𝓘(ℝ, P)) (fun a => (c a, s)) a u) =
      ((show EN from mfderiv IA IN c a u), 0) := DFunLike.congr_fun h2.mfderiv u
  have e2 : (show EN × P from mfderiv (IB.prod 𝓘(ℝ, P)) (IN.prod 𝓘(ℝ, P)) (fun q => (φ q, q.2))
      (b, s) (w, τ)) = (D (w, τ), τ) := DFunLike.congr_fun h3.mfderiv (w, τ)
  have e3 : (show EN from mfderiv IB IN (fun p => φ (p, s)) b w) = D (w, 0) :=
    DFunLike.congr_fun h1.mfderiv w
  have e4 : D (w, τ) = D (w, 0) + D (0, τ) := by rw [← map_add]; simp
  refine (sumDeriv_apply _ _ _ _ _ _).trans ((congrArg₂ (· + ·) e1 e2).trans ?_)
  refine Prod.ext ?_ (zero_add τ)
  refine Eq.trans ?_ (congrArg (· + D (0, τ)) (sumDeriv_apply _ _ _ _ _ _).symm)
  rw [e3]
  show _ + D (w, τ) = _
  rw [e4, add_assoc]

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EB] [IsManifold IB ∞ S]
  [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [FiniteDimensional ℝ P] in
/-- A map is transverse to a member of a family where it is transverse to the family. -/
theorem surjective_sumDeriv_member_iff (hc : MDifferentiableAt IA IN c a)
    (hφ : MDifferentiableAt (IB.prod 𝓘(ℝ, P)) IN φ (b, s)) :
    Surjective (sumDeriv IA (IB.prod 𝓘(ℝ, P)) (IN.prod 𝓘(ℝ, P)) (fun a => (c a, s))
      (fun q => (φ q, q.2)) a (b, s)) ↔
      Surjective (sumDeriv IA IB IN c (fun p => φ (p, s)) a b) := by
  obtain ⟨L, hL⟩ := exists_sumDeriv_member hc hφ
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · obtain ⟨⟨u, w, τ⟩, hu⟩ := h (y, 0)
    rw [hL] at hu
    obtain rfl : τ = 0 := congrArg Prod.snd hu
    exact ⟨(u, w), by simpa using congrArg Prod.fst hu⟩
  · obtain ⟨⟨u, w⟩, hu⟩ := h (y.1 - L y.2)
    exact ⟨(u, w, y.2), by rw [hL, hu, sub_add_cancel]⟩

/-- **The signs in a member of a family** are those in the family. -/
theorem intersectionSign_member (oA : Orientation IA A) (oS : Orientation IB S)
    (oN : Orientation IN N) (oP : Orientation 𝓘(ℝ, P) P) (hc : MDifferentiableAt IA IN c a)
    (hφ : MDifferentiableAt (IB.prod 𝓘(ℝ, P)) IN φ (b, s)) :
    intersectionSign oA (oS.prod oP) (oN.prod oP) (fun a => (c a, s)) (fun q => (φ q, q.2)) a
      (b, s) = intersectionSign oA oS oN c (fun p => φ (p, s)) a b := by
  classical
  obtain ⟨L, hL⟩ := exists_sumDeriv_member hc hφ
  have hinj : Injective (sumDeriv IA (IB.prod 𝓘(ℝ, P)) (IN.prod 𝓘(ℝ, P)) (fun a => (c a, s))
      (fun q => (φ q, q.2)) a (b, s)) ↔
      Injective (sumDeriv IA IB IN c (fun p => φ (p, s)) a b) := by
    rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
    refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · have := h (x.1, x.2, 0) (by rw [hL, hx]; simp)
      have h1 : x.1 = 0 := congrArg Prod.fst this
      have h2 : x.2 = 0 := congrArg (fun y : EA × EB × P => y.2.1) this
      exact Prod.ext h1 h2
    · obtain ⟨u, w, τ⟩ := x
      rw [hL] at hx
      obtain rfl : τ = 0 := congrArg Prod.snd hx
      have := h (u, w) (by simpa using congrArg Prod.fst hx)
      rw [Prod.mk_eq_zero] at this ⊢
      exact ⟨this.1, by rw [this.2]; rfl⟩
  by_cases h : c a = φ (b, s) ∧ Bijective (sumDeriv IA IB IN c (fun p => φ (p, s)) a b)
  · have h' : (c a, s) = (φ (b, s), s) ∧ Bijective (sumDeriv IA (IB.prod 𝓘(ℝ, P))
        (IN.prod 𝓘(ℝ, P)) (fun a => (c a, s)) (fun q => (φ q, q.2)) a (b, s)) :=
      ⟨by rw [h.1], hinj.2 h.2.1, (surjective_sumDeriv_member_iff hc hφ).2 h.2.2⟩
    let D := LinearEquiv.ofBijective _ h.2
    obtain ⟨U, hU⟩ : ∃ U : (EN × P) ≃ₗ[ℝ] EN × P, ∀ x y, U (x, y) = (x + L y, y) :=
      ⟨(LinearEquiv.prodComm ℝ EN P).trans (((LinearEquiv.refl ℝ P).skewProd
        (LinearEquiv.refl ℝ EN) L).trans (LinearEquiv.prodComm ℝ P EN)), fun x y => by
        simp [LinearEquiv.skewProd_apply]⟩
    have hT : LinearEquiv.ofBijective _ h'.2 = ((LinearEquiv.prodAssoc ℝ EA EB P).symm.trans
        (D.prodCongr (LinearEquiv.refl ℝ P))).trans U := LinearEquiv.ext fun x =>
      (hL x.1 x.2.1 x.2.2).trans (hU _ _).symm
    unfold intersectionSign
    rw [dif_pos h, dif_pos h']
    let wA : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) := oA.toFun a
    let wS : _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) := oS.toFun b
    let wN : _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) := oN.toFun (c a)
    let wP : _root_.Orientation ℝ P (Fin (finrank ℝ P)) := oP.toFun s
    have e : _root_.Orientation.congr (LinearEquiv.ofBijective _ h'.2)
        (_root_.Orientation.prod wA (_root_.Orientation.prod wS wP)) =
        _root_.Orientation.prod
          (_root_.Orientation.congr D (_root_.Orientation.prod wA wS)) wP := by
      have h1 : _root_.Orientation.congr (LinearEquiv.prodAssoc ℝ EA EB P).symm
          (_root_.Orientation.prod wA (_root_.Orientation.prod wS wP)) =
          _root_.Orientation.prod (_root_.Orientation.prod wA wS) wP := by
        rw [← _root_.Orientation.congr_prodAssoc_prod, ← _root_.Orientation.congr_trans_apply,
          LinearEquiv.self_trans_symm, _root_.Orientation.congr_refl_apply]
      rw [hT, _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_trans_apply, h1,
        _root_.Orientation.congr_prodCongr_prod, _root_.Orientation.congr_refl_apply,
        _root_.Orientation.congr_shear_prod U L hU]
    have hiff : _root_.Orientation.prod (_root_.Orientation.congr D
        (_root_.Orientation.prod wA wS)) wP = _root_.Orientation.prod wN wP ↔
        _root_.Orientation.congr D (_root_.Orientation.prod wA wS) = wN := by
      refine ⟨fun h1 => ?_, fun h1 => by rw [h1]⟩
      rcases _root_.Orientation.eq_or_eq_neg (_root_.Orientation.congr D
        (_root_.Orientation.prod wA wS)) wN (Fintype.card_fin _) with h2 | h2
      · exact h2
      · rw [h2, _root_.Orientation.prod_neg_left] at h1
        exact absurd h1.symm (Module.Ray.ne_neg_self _)
    exact if_congr ((Eq.congr_left e).trans hiff) rfl rfl
  · have h1 : intersectionSign oA oS oN c (fun p => φ (p, s)) a b = 0 :=
      not_ne_iff.1 (mt intersectionSign_ne_zero_iff.1 h)
    rw [h1]
    refine not_ne_iff.1 (mt intersectionSign_ne_zero_iff.1 fun h' => h ?_)
    exact ⟨congrArg Prod.fst h'.1, hinj.1 h'.2.1, (surjective_sumDeriv_member_iff hc hφ).1 h'.2.2⟩

end Manifold
