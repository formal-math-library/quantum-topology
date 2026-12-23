/-
The sign of a coincidence of two maps between oriented manifolds of the same dimension.
-/
import Canon.Lemmas.Manifold.TubeIntersection.Count
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.MorseGeneric

/-!
# Signs of coincidences

Let `f` and `g` be maps from `X` to `N`, where `X` and `N` are oriented manifolds of the same
dimension.  A coincidence is a point `x` with `f x = g x`.  Its sign is that of the intersection of
the two graphs.  In charts it is, up to a constant factor, the sign of the Jacobian determinant of
the difference of the two maps.  The pairs `h a = k b` of two maps `h : A → N` and `k : B → N` are
the coincidences of two maps on `A × B`.

## Main definitions

* `Published5.coincidenceSign`: the sign of a coincidence.

## Main results

* `Published5.exists_coincidenceSign_eq`: the sign in charts.
* `Published5.coincidenceSign_prod`: the sign of a pair is that of a coincidence on the product.
-/

open scoped Manifold ContDiff Topology
open Module Function Filter Set Metric Manifold

noncomputable section

namespace Published5

section Linear

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open scoped Classical in
/-- The map `(u, w) ↦ (u + w, γ (u + w) + D u)` carries the product of `wE` with itself to the
product of `wE` and `wV`, up to the sign `(-1) ^ dim E`, exactly when `D` carries `wE` to `wV`. -/
theorem ite_congr_coincidence (D : E ≃ₗ[ℝ] V) (γ : E →ₗ[ℝ] V) (T : (E × E) ≃ₗ[ℝ] E × V)
    (hT : ∀ u w, T (u, w) = (u + w, γ (u + w) + D u))
    (wE : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (wV : _root_.Orientation ℝ V (Fin (finrank ℝ V))) :
    (if _root_.Orientation.congr T (_root_.Orientation.prod wE wE) = _root_.Orientation.prod wE wV
      then (1 : ℤ) else -1) =
      (-1) ^ (finrank ℝ E * finrank ℝ E) *
        if _root_.Orientation.congr D wE = wV then 1 else -1 := by
  let L : (E × E) ≃ₗ[ℝ] E × V := ((LinearEquiv.refl ℝ E).prodCongr D).trans
    ((LinearEquiv.refl ℝ E).skewProd (LinearEquiv.refl ℝ V) γ)
  have hL : _root_.Orientation.congr L
      (_root_.Orientation.prod wE (_root_.Orientation.congr D.symm wV)) =
      _root_.Orientation.prod wE wV := by
    rw [_root_.Orientation.congr_trans_apply, _root_.Orientation.congr_prodCongr_prod,
      congr_skewProd_refl, _root_.Orientation.congr_refl_apply,
      _root_.Orientation.congr_apply_symm_apply]
  rw [ite_congr_graph (LinearEquiv.refl ℝ E) LinearMap.id L T (fun u w => ?_) hL]
  · congr 1
    refine if_congr ?_ rfl rfl
    rw [_root_.Orientation.congr_refl_apply]
    constructor
    · intro h
      rw [h, _root_.Orientation.congr_apply_symm_apply]
    · intro h
      rw [← h, ← _root_.Orientation.congr_trans_apply, LinearEquiv.self_trans_symm,
        _root_.Orientation.congr_refl_apply]
  · rw [hT]
    simp [L, LinearEquiv.skewProd_apply, add_comm]

open scoped Classical in
/-- The point reflection keeps the orientations of a space of even dimension and reverses those of a
space of odd dimension. -/
theorem ite_congr_reflect (S : (E × F) ≃ₗ[ℝ] V) (T : (E × F) ≃ₗ[ℝ] V)
    (hT : ∀ u w, T (u, w) = S (u, -w)) (wE : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (wF : _root_.Orientation ℝ F (Fin (finrank ℝ F)))
    (wV : _root_.Orientation ℝ V (Fin (finrank ℝ V))) :
    (if _root_.Orientation.congr T (_root_.Orientation.prod wE wF) = wV then (1 : ℤ) else -1) =
      (-1) ^ finrank ℝ F *
        if _root_.Orientation.congr S (_root_.Orientation.prod wE wF) = wV then 1 else -1 := by
  have hT' : T = ((LinearEquiv.refl ℝ E).prodCongr (LinearEquiv.neg ℝ)).trans S :=
    LinearEquiv.ext fun p => by obtain ⟨u, w⟩ := p; simp [hT]
  have hdet : LinearMap.det ((LinearEquiv.neg ℝ : F ≃ₗ[ℝ] F) : F →ₗ[ℝ] F) =
      (-1) ^ finrank ℝ F := by
    have : ((LinearEquiv.neg ℝ : F ≃ₗ[ℝ] F) : F →ₗ[ℝ] F) = (-1 : ℝ) • LinearMap.id :=
      LinearMap.ext fun u => by simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [hT', _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_prodCongr_prod,
    _root_.Orientation.congr_refl_apply, _root_.Orientation.congr_self]
  rcases Nat.even_or_odd (finrank ℝ F) with h | h
  · rw [h.neg_one_pow] at hdet ⊢
    rw [(_root_.Orientation.map_eq_iff_det_pos wF _ (by simp)).2 (by rw [hdet]; norm_num), one_mul]
  · rw [h.neg_one_pow] at hdet ⊢
    rw [(_root_.Orientation.map_eq_neg_iff_det_neg wF _ (by simp)).2 (by rw [hdet]; norm_num),
      _root_.Orientation.prod_neg_right, _root_.Orientation.congr_neg, ite_orientation_neg_left,
      neg_one_mul]

end Linear

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

/-- The sign of a coincidence `f x = g x` of two maps between oriented manifolds of the same
dimension: the sign of the pair `(x, x)` for the graphs of the two maps. -/
def coincidenceSign (oX : Manifold.Orientation IX X) (oN : Manifold.Orientation IN N)
    (f g : X → N) (x : X) : ℤ :=
  intersectionSign oX oX (oX.prod oN) (fun y => (y, f y)) (fun y => (y, g y)) x x

variable {oX : Manifold.Orientation IX X} {oN : Manifold.Orientation IN N} {f f' g g' : X → N}
  {x : X}

omit [FiniteDimensional ℝ EX] [IsManifold IX ∞ X] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- The sum of the differentials of two graphs. -/
theorem sumDeriv_graph {df dg : EX →L[ℝ] EN} (hf : HasMFDerivAt IX IN f x df)
    (hg : HasMFDerivAt IX IN g x dg) (u w : EX) :
    sumDeriv IX IX (IX.prod IN) (fun y => (y, f y)) (fun y => (y, g y)) x x (u, w) =
      (u + w, dg (u + w) + (df - dg) u) := by
  have h : ∀ (k : X → N) (dk : EX →L[ℝ] EN), HasMFDerivAt IX IN k x dk → ∀ v : EX,
      (show EX × EN from mfderiv IX (IX.prod IN) (fun y => (y, k y)) x v) = (v, dk v) :=
    fun k dk hk v => DFunLike.congr_fun ((hasMFDerivAt_id x).prodMk hk).mfderiv v
  refine (sumDeriv_apply _ _ _ _ _ _).trans
    ((congrArg₂ (· + ·) (h f df hf u) (h g dg hg w)).trans (Prod.ext rfl ?_))
  change df u + dg w = dg (u + w) + (df u - dg u)
  rw [map_add]
  abel

open scoped Classical in
/-- The sign of a coincidence is, up to the sign `(-1) ^ dim X`, that of the difference of the two
differentials. -/
theorem coincidenceSign_eq {df dg : EX →L[ℝ] EN} (hf : HasMFDerivAt IX IN f x df)
    (hg : HasMFDerivAt IX IN g x dg) (he : f x = g x) (D : EX ≃ₗ[ℝ] EN)
    (hD : ∀ u, D u = df u - dg u) :
    coincidenceSign oX oN f g x = (-1) ^ (finrank ℝ EX * finrank ℝ EX) *
      if _root_.Orientation.congr D (show _root_.Orientation ℝ EX (Fin (finrank ℝ EX)) from
        oX.toFun x) = (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f x))
      then 1 else -1 := by
  have hs : ∀ u w, sumDeriv IX IX (IX.prod IN) (fun y => (y, f y)) (fun y => (y, g y)) x x (u, w) =
      (u + w, dg (u + w) + D u) := fun u w => by
    rw [sumDeriv_graph hf hg, hD]
    rfl
  let T : (EX × EX) ≃ₗ[ℝ] EX × EN := (((LinearEquiv.refl ℝ EX).skewProd (LinearEquiv.refl ℝ EX)
    LinearMap.id).trans ((LinearEquiv.prodComm ℝ EX EX).trans
      ((LinearEquiv.refl ℝ EX).prodCongr D))).trans
        ((LinearEquiv.refl ℝ EX).skewProd (LinearEquiv.refl ℝ EN) (dg : EX →ₗ[ℝ] EN))
  have hT : ∀ u w, T (u, w) = (u + w, dg (u + w) + D u) := fun u w => by
    simp [T, LinearEquiv.skewProd_apply, add_comm]
  have hb : Bijective
      (sumDeriv IX IX (IX.prod IN) (fun y => (y, f y)) (fun y => (y, g y)) x x) := by
    rw [show ⇑(sumDeriv IX IX (IX.prod IN) (fun y => (y, f y)) (fun y => (y, g y)) x x) = T from
      funext fun p => (hs p.1 p.2).trans (hT p.1 p.2).symm]
    exact T.bijective
  unfold coincidenceSign intersectionSign
  rw [dif_pos ⟨Prod.ext rfl he, hb⟩]
  exact ite_congr_coincidence D (dg : EX →ₗ[ℝ] EN) (LinearEquiv.ofBijective _ hb) hs _ _

/-- A coincidence has a sign exactly if the difference of the two differentials is bijective. -/
theorem coincidenceSign_ne_zero_iff {df dg : EX →L[ℝ] EN} (hf : HasMFDerivAt IX IN f x df)
    (hg : HasMFDerivAt IX IN g x dg) :
    coincidenceSign oX oN f g x ≠ 0 ↔ f x = g x ∧ Bijective (df - dg) := by
  unfold coincidenceSign
  rw [intersectionSign_ne_zero_iff]
  refine and_congr ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩ ?_
  constructor
  · intro h
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun y => ?_⟩
    · have h0 : sumDeriv IX IX (IX.prod IN) (fun y => (y, f y)) (fun y => (y, g y)) x x (u, -u) =
          0 := by
        rw [sumDeriv_graph hf hg, hu, add_neg_cancel, map_zero, add_zero]
        rfl
      exact congrArg Prod.fst ((injective_iff_map_eq_zero _).1 h.1 _ h0)
    · obtain ⟨⟨u, w⟩, hu⟩ := h.2 ((0 : EX), y)
      rw [sumDeriv_graph hf hg] at hu
      have h1 : u + w = 0 := congrArg Prod.fst hu
      have h2 : dg (u + w) + (df - dg) u = y := congrArg Prod.snd hu
      exact ⟨u, by rwa [h1, map_zero, zero_add] at h2⟩
  · intro h
    refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => ?_, fun y => ?_⟩
    · obtain ⟨u, w⟩ := p
      rw [sumDeriv_graph hf hg] at hp
      have h1 : u + w = 0 := congrArg Prod.fst hp
      have h2 : dg (u + w) + (df - dg) u = 0 := congrArg Prod.snd hp
      rw [h1, map_zero, zero_add] at h2
      obtain rfl := (injective_iff_map_eq_zero _).1 h.1 u h2
      exact Prod.ext rfl (by simpa using h1)
    · obtain ⟨u, hu⟩ := h.2 (y.2 - dg y.1)
      refine ⟨(u, y.1 - u), ?_⟩
      rw [sumDeriv_graph hf hg, hu]
      refine Prod.ext (add_sub_cancel u y.1) ?_
      change dg (u + (y.1 - u)) + (y.2 - dg y.1) = y.2
      rw [add_sub_cancel, add_sub_cancel]

/-- The sign of a coincidence depends on the two maps only near the point. -/
theorem coincidenceSign_congr (hf : f =ᶠ[𝓝 x] f') (hg : g =ᶠ[𝓝 x] g') :
    coincidenceSign oX oN f g x = coincidenceSign oX oN f' g' x := by
  have h : ∀ {k k' : X → N}, k =ᶠ[𝓝 x] k' → (fun y => (y, k y)) =ᶠ[𝓝 x] fun y => (y, k' y) :=
    fun hk => hk.mono fun y hy => congrArg (Prod.mk y) hy
  unfold coincidenceSign
  rw [intersectionSign_congr_of_eventuallyEq (h hf), intersectionSign_swap,
    intersectionSign_congr_of_eventuallyEq (h hg), ← intersectionSign_swap]

/-- Reversing the orientation of the source reverses the sign of a coincidence. -/
theorem coincidenceSign_neg_left :
    coincidenceSign (-oX) oN f g x = -coincidenceSign oX oN f g x := by
  unfold coincidenceSign
  rw [Orientation.neg_prod, intersectionSign_neg_left, intersectionSign_neg_right,
    intersectionSign_neg_target, neg_neg]

/-- Reversing the orientation of the target reverses the sign of a coincidence. -/
theorem coincidenceSign_neg_right :
    coincidenceSign oX (-oN) f g x = -coincidenceSign oX oN f g x := by
  unfold coincidenceSign
  rw [Orientation.prod_neg, intersectionSign_neg_target]

section Chart

variable {ψ : EX → X} {χ : EN → N} {U : Set EX}

/-- **Coincidences in charts**: over a connected parametrised set the sign of a coincidence is, up
to one factor, that of the Jacobian determinant of the difference of the two maps. -/
theorem exists_coincidenceSign_eq (oX : Manifold.Orientation IX X) (oN : Manifold.Orientation IN N)
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, EN) IN ∞ χ) (hχi : Injective χ) (hU : IsPreconnected U)
    (hψ : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, EX) IX ∞ ψ z) (L : EN ≃L[ℝ] EX) :
    ∃ σ : ℤ, σ ≠ 0 ∧ ∀ (f g : X → N), ∀ z ∈ U, MDifferentiableAt IX IN f (ψ z) →
      MDifferentiableAt IX IN g (ψ z) → f (ψ z) = g (ψ z) → f (ψ z) ∈ range χ →
        coincidenceSign oX oN f g (ψ z) = σ * (SignType.sign
          (fderiv ℝ (fun y => L (invFun χ (f (ψ y)) - invFun χ (g (ψ y)))) z).det : ℤ) := by
  classical
  let wX : _root_.Orientation ℝ EX (Fin (finrank ℝ EX)) := (finBasis ℝ EX).orientation
  let wN : _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) :=
    _root_.Orientation.congr L.toLinearEquiv.symm wX
  have key : ∀ (oX : Manifold.Orientation IX X) (oN : Manifold.Orientation IN N),
      (∀ z ∈ U, (Orientation.ofModel 𝓘(ℝ, EX) wX).PreservesAt oX ψ z) →
      (∀ e ∈ univ, (Orientation.ofModel 𝓘(ℝ, EN) wN).PreservesAt oN χ e) →
      ∀ (f g : X → N), ∀ z ∈ U, MDifferentiableAt IX IN f (ψ z) →
        MDifferentiableAt IX IN g (ψ z) → f (ψ z) = g (ψ z) → f (ψ z) ∈ range χ →
        coincidenceSign oX oN f g (ψ z) = (-1) ^ (finrank ℝ EX * finrank ℝ EX) * (SignType.sign
          (fderiv ℝ (fun y => L (invFun χ (f (ψ y)) - invFun χ (g (ψ y)))) z).det : ℤ) := by
    intro oX oN h1 h2 f g z hz hf hg he ⟨e, hfe⟩
    obtain ⟨P, hP, hPo⟩ := h1 z hz
    obtain ⟨C, hC, hCo⟩ := h2 e trivial
    let df : EX →L[ℝ] EN := mfderiv IX IN f (ψ z)
    let dg : EX →L[ℝ] EN := mfderiv IX IN g (ψ z)
    let dψ : EX →L[ℝ] EX := mfderiv 𝓘(ℝ, EX) IX ψ z
    let dκ : EN →L[ℝ] EN := mfderiv IN 𝓘(ℝ, EN) (invFun χ) (f (ψ z))
    let P' : EX ≃ₗ[ℝ] EX := P
    let C' : EN ≃ₗ[ℝ] EN := C
    have hκ : MDifferentiableAt IN 𝓘(ℝ, EN) (invFun χ) (f (ψ z)) :=
      (contMDiffAt_invFun_of_isLocalDiffeomorph hχ hχi ⟨e, hfe⟩).mdifferentiableAt (by simp)
    have hκC : ∀ u, dκ (C' u) = u := fun u => by
      have h : HasMFDerivAt IN 𝓘(ℝ, EN) (invFun χ) (χ e) dκ := by
        rw [hfe]
        exact hκ.hasMFDerivAt
      have h' := (h.comp e ((hχ e).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      rw [show invFun χ ∘ χ = id from funext (leftInverse_invFun hχi), mfderiv_id] at h'
      exact (congrArg dκ (hC u)).trans (DFunLike.congr_fun h' u).symm
    have hdψ : HasMFDerivAt 𝓘(ℝ, EX) IX ψ z dψ :=
      ((hψ z hz).mdifferentiableAt (by simp)).hasMFDerivAt
    have hF : HasFDerivAt (fun y => L (invFun χ (f (ψ y)) - invFun χ (g (ψ y))))
        ((L : EN →L[ℝ] EX).comp (dκ.comp ((df - dg).comp dψ))) z := by
      have h : ∀ (k : X → N) (dk : EX →L[ℝ] EN), HasMFDerivAt IX IN k (ψ z) dk →
          k (ψ z) = f (ψ z) →
          HasFDerivAt (fun y => invFun χ (k (ψ y))) (dκ.comp (dk.comp dψ)) z :=
        fun k dk hk hkf => hasMFDerivAt_iff_hasFDerivAt.1
          ((show HasMFDerivAt IN 𝓘(ℝ, EN) (invFun χ) (k (ψ z)) dκ by
            rw [hkf]; exact hκ.hasMFDerivAt).comp z (hk.comp z hdψ))
      refine ((L : EN →L[ℝ] EX).hasFDerivAt.comp z ((h f df hf.hasMFDerivAt rfl).sub
        (h g dg hg.hasMFDerivAt he.symm))).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
      simp
    rw [hF.fderiv]
    by_cases hb : Bijective (df - dg)
    · let D : EX ≃ₗ[ℝ] EN := LinearEquiv.ofBijective (df - dg : EX →L[ℝ] EN).toLinearMap hb
      let T : EX ≃ₗ[ℝ] EX := P'.trans (D.trans (C'.symm.trans L.toLinearEquiv))
      have hT : (((L : EN →L[ℝ] EX).comp (dκ.comp ((df - dg).comp dψ)) : EX →L[ℝ] EX) :
          EX →ₗ[ℝ] EX) = T := LinearMap.ext fun u => by
        change L (dκ ((df - dg) (dψ u))) = L (C'.symm ((df - dg) (P' u)))
        rw [show P' u = dψ u from hP u, ← hκC (C'.symm _), C'.apply_symm_apply]
      have hPX : _root_.Orientation.congr P' wX = (show _root_.Orientation ℝ EX
          (Fin (finrank ℝ EX)) from oX.toFun (ψ z)) := hPo
      have hCN : _root_.Orientation.congr C' wN = (show _root_.Orientation ℝ EN
          (Fin (finrank ℝ EN)) from oN.toFun (f (ψ z))) := by
        rw [← hfe]
        exact hCo
      have hiff : _root_.Orientation.congr D (show _root_.Orientation ℝ EX (Fin (finrank ℝ EX))
          from oX.toFun (ψ z)) = (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from
            oN.toFun (f (ψ z))) ↔ 0 < LinearMap.det (T : EX →ₗ[ℝ] EX) := by
        rw [← _root_.Orientation.map_eq_iff_det_pos wX T (by simp), ← hPX, ← hCN,
          ← _root_.Orientation.congr_self, _root_.Orientation.congr_trans_apply,
          _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_trans_apply,
          ← (_root_.Orientation.congr C'.symm).injective.eq_iff,
          ← _root_.Orientation.congr_symm, Equiv.symm_apply_apply,
          ← (_root_.Orientation.congr L.toLinearEquiv).injective.eq_iff,
          _root_.Orientation.congr_apply_symm_apply]
      rw [coincidenceSign_eq hf.hasMFDerivAt hg.hasMFDerivAt he D fun u => rfl,
        ContinuousLinearMap.det, hT]
      have hne := (LinearEquiv.isUnit_det' T).ne_zero
      congr 1
      rcases hne.lt_or_gt with h | h
      · rw [if_neg fun h' => (lt_asymm h) (hiff.1 h'), sign_neg h]
        rfl
      · rw [if_pos (hiff.2 h), sign_pos h]
        rfl
    · have h0 : coincidenceSign oX oN f g (ψ z) = 0 := by
        by_contra h
        exact hb ((coincidenceSign_ne_zero_iff hf.hasMFDerivAt hg.hasMFDerivAt).1 h).2
      have hdet : ((L : EN →L[ℝ] EX).comp (dκ.comp ((df - dg).comp dψ))).det = 0 := by
        by_contra hne
        have h1 : Bijective ((L : EN →L[ℝ] EX).comp (dκ.comp ((df - dg).comp dψ))) :=
          (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (Ne.isUnit hne))
        refine hb ?_
        have h2 : ⇑(df - dg) = C' ∘ L.symm ∘
            ((L : EN →L[ℝ] EX).comp (dκ.comp ((df - dg).comp dψ))) ∘ P'.symm := by
          funext u
          obtain ⟨w, hw⟩ := C'.surjective ((df - dg) u)
          change (df - dg) u = C' (L.symm (L (dκ ((df - dg) (dψ (P'.symm u))))))
          rw [show dψ (P'.symm u) = u from (hP _).symm.trans (P'.apply_symm_apply u),
            L.symm_apply_apply, ← hw, hκC]
        rw [h2]
        exact C'.bijective.comp (L.symm.bijective.comp (h1.comp P'.symm.bijective))
      rw [h0, hdet, sign_zero]
      simp
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  rcases Orientation.forall_preservesAt_or_forall_neg (Orientation.ofModel 𝓘(ℝ, EX) wX) oX hn hU hψ
    with h1 | h1 <;>
  rcases Orientation.forall_preservesAt_or_forall_neg (Orientation.ofModel 𝓘(ℝ, EN) wN) oN hn
    isPreconnected_univ (fun e _ => hχ e) with h2 | h2
  · exact ⟨_, pow_ne_zero _ (by norm_num), key oX oN h1 h2⟩
  · refine ⟨-(-1) ^ (finrank ℝ EX * finrank ℝ EX), neg_ne_zero.2 (pow_ne_zero _ (by norm_num)),
      fun f g z hz hf hg he hr => ?_⟩
    rw [neg_mul, ← key oX (-oN) h1 h2 f g z hz hf hg he hr, coincidenceSign_neg_right, neg_neg]
  · refine ⟨-(-1) ^ (finrank ℝ EX * finrank ℝ EX), neg_ne_zero.2 (pow_ne_zero _ (by norm_num)),
      fun f g z hz hf hg he hr => ?_⟩
    rw [neg_mul, ← key (-oX) oN h1 h2 f g z hz hf hg he hr, coincidenceSign_neg_left, neg_neg]
  · refine ⟨(-1) ^ (finrank ℝ EX * finrank ℝ EX), pow_ne_zero _ (by norm_num),
      fun f g z hz hf hg he hr => ?_⟩
    rw [← key (-oX) (-oN) h1 h2 f g z hz hf hg he hr, coincidenceSign_neg_left,
      coincidenceSign_neg_right, neg_neg]

end Chart

section Prod

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B} {h : A → N} {k : B → N}
  {a : A} {b : B}

/-- The sign of a pair for two maps is, up to a sign that depends on the dimensions alone, that of
the coincidence of the maps on the product. -/
theorem coincidenceSign_prod (hh : MDifferentiableAt IA IN h a) (hk : MDifferentiableAt IB IN k b) :
    coincidenceSign (oA.prod oB) oN (fun p => h p.1) (fun p => k p.2) (a, b) =
      (-1) ^ (finrank ℝ (EA × EB) * finrank ℝ (EA × EB) + finrank ℝ EB) *
        intersectionSign oA oB oN h k a b := by
  classical
  let dh : EA →L[ℝ] EN := mfderiv IA IN h a
  let dk : EB →L[ℝ] EN := mfderiv IB IN k b
  have hf : HasMFDerivAt (IA.prod IB) IN (fun p : A × B => h p.1) (a, b)
      (dh.comp (ContinuousLinearMap.fst ℝ EA EB)) :=
    hh.hasMFDerivAt.comp (a, b) (hasMFDerivAt_fst (a, b))
  have hg : HasMFDerivAt (IA.prod IB) IN (fun p : A × B => k p.2) (a, b)
      (dk.comp (ContinuousLinearMap.snd ℝ EA EB)) :=
    hk.hasMFDerivAt.comp (a, b) (hasMFDerivAt_snd (a, b))
  have hS : ∀ u w, sumDeriv IA IB IN h k a b (u, w) = dh u + dk w := fun u w => rfl
  by_cases he : h a = k b ∧ Bijective (sumDeriv IA IB IN h k a b)
  · let S := LinearEquiv.ofBijective _ he.2
    let D : (EA × EB) ≃ₗ[ℝ] EN := ((LinearEquiv.refl ℝ EA).prodCongr (LinearEquiv.neg ℝ)).trans S
    have hD : ∀ u w, D (u, w) = S (u, -w) := fun u w => rfl
    rw [coincidenceSign_eq hf hg he.1 D fun p => (hD p.1 p.2).trans ((hS _ _).trans (by
      rw [map_neg, ← sub_eq_add_neg]; rfl))]
    have e := ite_congr_reflect S D hD (oA.toFun a) (oB.toFun b) (oN.toFun (h a))
    unfold intersectionSign
    rw [dif_pos he, pow_add, mul_assoc]
    exact congrArg _ e
  · rw [show intersectionSign oA oB oN h k a b = 0 by unfold intersectionSign; rw [dif_neg he],
      mul_zero]
    by_contra h0
    obtain ⟨h1, h2⟩ := (coincidenceSign_ne_zero_iff hf hg).1 h0
    refine he ⟨h1, ?_⟩
    have : ⇑(sumDeriv IA IB IN h k a b) = (dh.comp (ContinuousLinearMap.fst ℝ EA EB) -
        dk.comp (ContinuousLinearMap.snd ℝ EA EB)) ∘
          ((LinearEquiv.refl ℝ EA).prodCongr (LinearEquiv.neg ℝ : EB ≃ₗ[ℝ] EB)) := by
      funext p
      refine (hS p.1 p.2).trans ?_
      change _ = dh p.1 - dk (-p.2)
      rw [map_neg, sub_neg_eq_add]
    rw [this]
    exact h2.comp (LinearEquiv.bijective _)

end Prod

end Published5
