/-
The sign of an intersection with a pushoff, read in the fibre of a tube.
-/
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Intersection signs in a tube

Let `G : B × E → N` have the dimension of `N`, with `E` the model space of `A`, and let `s` be an
inverse of `G` near `f a = G (b, v)`.  The differentials of `f` at `a` and of the pushoff
`G (·, v)` at `b` span if and only if the fibre coordinate `snd ∘ s ∘ f`, read in a
parametrisation of `A`, has non-zero Jacobian determinant, and then the sign of the pair is the
sign of this determinant, times `(-1) ^ (dim A * dim B)`, if the tube and the parametrisation
preserve orientations.

## Main results

* `Manifold.intersectionSign_pushoff`: the sign.
* `Manifold.intersectionSign_pushoff_eq`: the same without orientation assumptions.
* `Manifold.pushoffSign_eq_of_isPreconnected`: the factor is constant along a sheet.
-/

open scoped Manifold ContDiff Topology
open Module Function Filter

noncomputable section

namespace Manifold

section Linear

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A shear keeps orientations: it is a square. -/
theorem congr_skewProd_refl (γ : E →ₗ[ℝ] F)
    (w : _root_.Orientation ℝ (E × F) (Fin (finrank ℝ (E × F)))) :
    _root_.Orientation.congr ((LinearEquiv.refl ℝ E).skewProd (LinearEquiv.refl ℝ F) γ) w = w := by
  let S : (E →ₗ[ℝ] F) → (E × F) ≃ₗ[ℝ] E × F := fun δ =>
    (LinearEquiv.refl ℝ E).skewProd (LinearEquiv.refl ℝ F) δ
  change _root_.Orientation.congr (S γ) w = w
  have hsq : (S γ : (E × F) →ₗ[ℝ] E × F) =
      (S ((1 / 2 : ℝ) • γ) : (E × F) →ₗ[ℝ] E × F) * S ((1 / 2 : ℝ) • γ) := by
    refine LinearMap.ext fun p => ?_
    simp only [S, Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.skewProd_apply,
      LinearEquiv.refl_apply, LinearMap.smul_apply]
    refine Prod.ext rfl ?_
    simp only [add_assoc, ← add_smul]
    norm_num
  rw [_root_.Orientation.congr_self, _root_.Orientation.map_eq_iff_det_pos _ _ (by simp), hsq,
    map_mul]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

omit [FiniteDimensional ℝ V] in
open scoped Classical in
/-- **The graph of a linear map in a product frame**: if `L : F × E → V` carries the product of
`wF` and `w₀` to `wV`, the map `(u, w) ↦ L (β u + w, α u)` carries the product of `wE` and `wF` to
`wV` times the sign `(-1) ^ (dim E * dim F)` exactly when `α` carries `wE` to `w₀`. -/
theorem ite_congr_graph (α : E ≃ₗ[ℝ] E) (β : E →ₗ[ℝ] F) (L : (F × E) ≃ₗ[ℝ] V)
    (T : (E × F) ≃ₗ[ℝ] V) (hT : ∀ u w, T (u, w) = L (β u + w, α u))
    {wE w₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {wF : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
    {wV : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    (hL : _root_.Orientation.congr L (_root_.Orientation.prod wF w₀) = wV) :
    (if _root_.Orientation.congr T (_root_.Orientation.prod wE wF) = wV then (1 : ℤ) else -1) =
      (-1) ^ (finrank ℝ E * finrank ℝ F) *
        if _root_.Orientation.congr α wE = w₀ then 1 else -1 := by
  have hT' : T = (α.prodCongr (LinearEquiv.refl ℝ F)).trans
      (((LinearEquiv.refl ℝ E).skewProd (LinearEquiv.refl ℝ F)
        (β.comp (α.symm : E →ₗ[ℝ] E))).trans
        ((LinearEquiv.prodComm ℝ E F).trans L)) := by
    refine LinearEquiv.ext fun p => ?_
    obtain ⟨u, w⟩ := p
    simp [hT, LinearEquiv.skewProd_apply, LinearEquiv.refl_apply, add_comm]
  rw [hT', _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_trans_apply,
    _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_prodCongr_prod,
    _root_.Orientation.congr_refl_apply, congr_skewProd_refl]
  have hne : -wV ≠ wV := fun h => Module.Ray.ne_neg_self wV h.symm
  rcases Nat.even_or_odd (finrank ℝ E * finrank ℝ F) with hpar | hpar
  · rw [_root_.Orientation.congr_prodComm_prod_of_even hpar, hpar.neg_one_pow, one_mul]
    rcases _root_.Orientation.eq_or_eq_neg (_root_.Orientation.congr α wE) w₀ (by simp) with h | h
    · rw [h, hL, if_pos rfl, if_pos rfl]
    · rw [h, _root_.Orientation.prod_neg_right, _root_.Orientation.congr_neg, hL, if_neg hne,
        if_neg fun h' => Module.Ray.ne_neg_self w₀ h'.symm]
  · rw [_root_.Orientation.congr_prodComm_prod_of_odd hpar, hpar.neg_one_pow,
      _root_.Orientation.congr_neg, neg_one_mul]
    rcases _root_.Orientation.eq_or_eq_neg (_root_.Orientation.congr α wE) w₀ (by simp) with h | h
    · rw [h, hL, if_neg hne, if_pos rfl]
    · rw [h, _root_.Orientation.prod_neg_right, _root_.Orientation.congr_neg, hL,
        _root_.Orientation.neg_neg_eq, if_pos rfl,
        if_neg fun h' => Module.Ray.ne_neg_self w₀ h'.symm,
        neg_neg]

end Linear

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {f : A → N} {G : B × EA → N} {s : N → B × EA} {ψ : EA → A} {a : A} {b : B} {v x : EA}

omit [FiniteDimensional ℝ EN] in
open scoped Classical in
/-- **The sign of a pair in a tube**: if the tube and the parametrisation preserve orientations,
it is the sign of the Jacobian determinant of the fibre coordinate, times
`(-1) ^ (dim A * dim B)`. -/
theorem intersectionSign_pushoff (hab : f a = G (b, v)) (hs : s (f a) = (b, v))
    (hGs : (fun y => G (s y)) =ᶠ[𝓝 (f a)] id)
    (hGd : MDifferentiableAt (IB.prod 𝓘(ℝ, EA)) IN G (b, v))
    (hsd : MDifferentiableAt IN (IB.prod 𝓘(ℝ, EA)) s (f a)) (hf : MDifferentiableAt IA IN f a)
    (hψ : ψ x = a) (hψd : MDifferentiableAt 𝓘(ℝ, EA) IA ψ x)
    {w₀ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA))}
    (hGo : CarriesOrientation (E := EB × EA) (E' := EN)
      (_root_.Orientation.prod
        (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b) w₀)
      (oN.toFun (G (b, v))) (mfderiv (IB.prod 𝓘(ℝ, EA)) IN G (b, v)))
    (hψo : CarriesOrientation (E := EA) (E' := EA) w₀ (oA.toFun a)
      (mfderiv 𝓘(ℝ, EA) IA ψ x)) :
    intersectionSign oA oB oN f (fun b => G (b, v)) a b =
      (-1) ^ (finrank ℝ EA * finrank ℝ EB) *
        (SignType.sign (fderiv ℝ (fun z => (s (f (ψ z))).2) x).det : ℤ) := by
  let dG : (EB × EA) →L[ℝ] EN := mfderiv (IB.prod 𝓘(ℝ, EA)) IN G (b, v)
  let ds : EN →L[ℝ] EB × EA := mfderiv IN (IB.prod 𝓘(ℝ, EA)) s (f a)
  let df : EA →L[ℝ] EN := mfderiv IA IN f a
  let dψ : EA →L[ℝ] EA := mfderiv 𝓘(ℝ, EA) IA ψ x
  obtain ⟨P, hP, hPo⟩ := hψo
  obtain ⟨L, hL, hLo⟩ := hGo
  -- the tube is inverse to `s`
  have hGsd : ∀ u, dG (ds u) = u := by
    intro u
    have h1 := mfderiv_comp (I := IN) (I' := IB.prod 𝓘(ℝ, EA)) (I'' := IN) (f a)
      (g := G) (f := s) (by rw [hs]; exact hGd) hsd
    rw [show G ∘ s = fun y => G (s y) from rfl, hGs.mfderiv_eq, mfderiv_id, hs] at h1
    exact (DFunLike.congr_fun h1 u).symm
  let α : EA →L[ℝ] EA := (ContinuousLinearMap.snd ℝ EB EA).comp (ds.comp df)
  let β : EA →L[ℝ] EB := (ContinuousLinearMap.fst ℝ EB EA).comp (ds.comp df)
  -- the sum of the differentials
  have hsum : ∀ u w, sumDeriv IA IB IN f (fun b => G (b, v)) a b (u, w) =
      dG (β u + w, α u) := by
    intro u w
    have hg : mfderiv IB IN (fun b => G (b, v)) b w = dG (w, 0) := by
      have h := mfderiv_comp (I := IB) (I' := IB.prod 𝓘(ℝ, EA)) (I'' := IN) b
        (g := G) (f := fun b => (b, v)) hGd (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      rw [mfderiv_prod_left] at h
      exact DFunLike.congr_fun h w
    rw [sumDeriv_apply]
    change df u + (show EN from mfderiv IB IN (fun b => G (b, v)) b w) = _
    rw [show (show EN from mfderiv IB IN (fun b => G (b, v)) b w) = dG (w, 0) from hg,
      ← hGsd (df u), ← map_add]
    refine congrArg dG (Prod.ext ?_ ?_) <;> simp [α, β]
  -- the fibre coordinate
  have hF : fderiv ℝ (fun z => (s (f (ψ z))).2) x = α.comp dψ := by
    rw [← mfderiv_eq_fderiv]
    have hs1 : MDifferentiableAt IA (IB.prod 𝓘(ℝ, EA)) (s ∘ f) a := hsd.comp a hf
    have h1 : MDifferentiableAt IA 𝓘(ℝ, EA) (Prod.snd ∘ (s ∘ f)) a :=
      mdifferentiableAt_snd.comp a hs1
    rw [show (fun z => (s (f (ψ z))).2) = (Prod.snd ∘ (s ∘ f)) ∘ ψ from rfl,
      mfderiv_comp x (hψ ▸ h1) hψd, hψ, mfderiv_comp a mdifferentiableAt_snd hs1, mfderiv_snd,
      mfderiv_comp a hsd hf]
    rfl
  have hdetP : (dψ : EA →ₗ[ℝ] EA) = (P : EA →ₗ[ℝ] EA) := LinearMap.ext fun u => (hP u).symm
  have hdet : (fderiv ℝ (fun z => (s (f (ψ z))).2) x).det =
      LinearMap.det (α : EA →ₗ[ℝ] EA) * LinearMap.det (P : EA →ₗ[ℝ] EA) := by
    rw [hF, ← hdetP]
    exact map_mul LinearMap.det (α : EA →ₗ[ℝ] EA) (dψ : EA →ₗ[ℝ] EA)
  have hPne : LinearMap.det (P : EA →ₗ[ℝ] EA) ≠ 0 := (LinearEquiv.isUnit_det' P).ne_zero
  rw [hdet]
  by_cases hα : Bijective α
  · let α' : EA ≃ₗ[ℝ] EA := LinearEquiv.ofBijective (α : EA →ₗ[ℝ] EA) hα
    have hbij : Bijective (sumDeriv IA IB IN f (fun b => G (b, v)) a b) := by
      have : ⇑(sumDeriv IA IB IN f (fun b => G (b, v)) a b) =
          ((LinearEquiv.refl ℝ EA).skewProd (LinearEquiv.refl ℝ EB)
            ((β : EA →ₗ[ℝ] EB).comp (α'.symm : EA →ₗ[ℝ] EA))).toEquiv.trans
            ((LinearEquiv.prodComm ℝ EA EB).trans L).toEquiv ∘
              (α'.prodCongr (LinearEquiv.refl ℝ EB)) := by
        funext p
        obtain ⟨u, w⟩ := p
        rw [hsum]
        simp only [Function.comp_apply, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
          LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
          LinearEquiv.skewProd_apply, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
          LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        rw [hL]
        exact congrArg dG (Prod.ext (add_comm _ _) rfl)
      rw [this]
      exact (Equiv.bijective _).comp (LinearEquiv.bijective _)
    unfold intersectionSign
    rw [dif_pos ⟨hab, hbij⟩]
    change (if _root_.Orientation.congr (LinearEquiv.ofBijective _ hbij)
        (_root_.Orientation.prod
          (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
          (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a))
          then (1 : ℤ) else -1) = _
    have hN : (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a)) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (G (b, v))) := by
      rw [hab]
    rw [hN, ite_congr_graph α' (β : EA →ₗ[ℝ] EB) L (LinearEquiv.ofBijective _ hbij)
      (fun u w => (hsum u w).trans (hL _).symm) hLo]
    congr 1
    have hPo' : _root_.Orientation.congr P w₀ =
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a) := hPo
    rw [← hPo', ← _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_self]
    have hd : LinearMap.det ((P.trans α' : EA ≃ₗ[ℝ] EA) : EA →ₗ[ℝ] EA) =
        LinearMap.det (α : EA →ₗ[ℝ] EA) * LinearMap.det (P : EA →ₗ[ℝ] EA) :=
      map_mul LinearMap.det (α' : EA →ₗ[ℝ] EA) (P : EA →ₗ[ℝ] EA)
    rw [← hd]
    have hne := (LinearEquiv.isUnit_det' (P.trans α')).ne_zero
    rcases hne.lt_or_gt with h | h
    · rw [if_neg fun h' =>
          (lt_asymm h) ((_root_.Orientation.map_eq_iff_det_pos w₀ _ (by simp)).1 h'),
        sign_neg h]
      rfl
    · rw [if_pos ((_root_.Orientation.map_eq_iff_det_pos w₀ _ (by simp)).2 h), sign_pos h]
      rfl
  · have hα0 : LinearMap.det (α : EA →ₗ[ℝ] EA) = 0 := by
      by_contra hne
      exact hα ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (Ne.isUnit hne)))
    rw [hα0, zero_mul, sign_zero, intersectionSign_of_not_bijective fun hb => hα ?_]
    · simp
    · refine (fun h : Injective (α : EA →ₗ[ℝ] EA) => ⟨h, LinearMap.injective_iff_surjective.1 h⟩) ?_
      intro u u' he
      have h1 : sumDeriv IA IB IN f (fun b => G (b, v)) a b (u, -β u) =
          sumDeriv IA IB IN f (fun b => G (b, v)) a b (u', -β u') := by
        rw [hsum, hsum, add_neg_cancel, add_neg_cancel]
        exact congrArg (fun w => dG (0, w)) he
      exact congrArg Prod.fst (hb.1 h1)

/-- In complementary dimensions a pair with one image spans exactly when its sign is not zero. -/
theorem surjective_sumDeriv_iff_intersectionSign_ne_zero (oA : Orientation IA A)
    (oB : Orientation IB B) (oN : Orientation IN N)
    {g : B → N} (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) (hab : f a = g b) :
    Surjective (sumDeriv IA IB IN f g a b) ↔ intersectionSign oA oB oN f g a b ≠ 0 := by
  have hfin : finrank ℝ (EA × EB) = finrank ℝ EN := by rw [finrank_prod, hdim]
  exact ⟨fun h => intersectionSign_ne_zero_iff.2
      ⟨hab, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 h, h⟩,
    fun h => (intersectionSign_ne_zero_iff.1 h).2.2⟩

variable (oA oB oN) in
open scoped Classical in
/-- The factor between the sign of a pair of the sheet of a tube `G` through `q` and the Jacobian
sign at `x` in the parametrisation `ψ`. -/
def pushoffSign (G : B × EA → N) (ψ : EA → A) (q : B × EA) (x : EA) : ℤ :=
  (-1) ^ (finrank ℝ EA * finrank ℝ EB) *
    if CarriesOrientation (E := EB × EA) (E' := EN)
        ((oB.prod (Orientation.ofModel 𝓘(ℝ, EA) (finBasis ℝ EA).orientation)).toFun q)
        (oN.toFun (G q)) (mfderiv (IB.prod 𝓘(ℝ, EA)) IN G q) ↔
      CarriesOrientation (E := EA) (E' := EA) (finBasis ℝ EA).orientation (oA.toFun (ψ x))
        (mfderiv 𝓘(ℝ, EA) IA ψ x) then 1 else -1

omit [FiniteDimensional ℝ EN] in
/-- The factor is a unit. -/
theorem pushoffSign_ne_zero (q : B × EA) : pushoffSign oA oB oN G ψ q x ≠ 0 := by
  classical
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  split_ifs <;> norm_num

/-- **The sign of a pair in a tube**, without assumptions on orientations. -/
theorem intersectionSign_pushoff_eq (hbv : s (f (ψ x)) = (b, v))
    (hGs : (fun y => G (s y)) =ᶠ[𝓝 (f (ψ x))] id)
    (hGd : MDifferentiableAt (IB.prod 𝓘(ℝ, EA)) IN G (b, v))
    (hGb : Bijective (mfderiv (IB.prod 𝓘(ℝ, EA)) IN G (b, v)))
    (hsd : MDifferentiableAt IN (IB.prod 𝓘(ℝ, EA)) s (f (ψ x)))
    (hf : MDifferentiableAt IA IN f (ψ x)) (hψd : MDifferentiableAt 𝓘(ℝ, EA) IA ψ x)
    (hψb : Bijective (mfderiv 𝓘(ℝ, EA) IA ψ x)) :
    intersectionSign oA oB oN f (fun b => G (b, v)) (ψ x) b =
      pushoffSign oA oB oN G ψ (b, v) x *
        (SignType.sign (fderiv ℝ (fun z => (s (f (ψ z))).2) x).det : ℤ) := by
  classical
  have hab : f (ψ x) = G (b, v) := hbv ▸ (hGs.eq_of_nhds).symm
  let w₀ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) := (finBasis ℝ EA).orientation
  have key : ∀ (oA' : Orientation IA A) (oN' : Orientation IN N),
      CarriesOrientation (E := EB × EA) (E' := EN)
        ((oB.prod (Orientation.ofModel 𝓘(ℝ, EA) w₀)).toFun (b, v))
        (oN'.toFun (G (b, v))) (mfderiv (IB.prod 𝓘(ℝ, EA)) IN G (b, v)) →
      CarriesOrientation (E := EA) (E' := EA) w₀ (oA'.toFun (ψ x))
        (mfderiv 𝓘(ℝ, EA) IA ψ x) →
      intersectionSign oA' oB oN' f (fun b => G (b, v)) (ψ x) b =
        (-1) ^ (finrank ℝ EA * finrank ℝ EB) *
          (SignType.sign (fderiv ℝ (fun z => (s (f (ψ z))).2) x).det : ℤ) := fun oA' oN' h1 h2 =>
    intersectionSign_pushoff hab hbv hGs hGd hsd hf rfl hψd h1 h2
  unfold pushoffSign
  rcases carriesOrientation_or_neg (E := EB × EA) (E' := EN)
      ((oB.prod (Orientation.ofModel 𝓘(ℝ, EA) w₀)).toFun (b, v)) (oN.toFun (G (b, v))) hGb with
    h1 | h1 <;>
  rcases carriesOrientation_or_neg (E := EA) (E' := EA) w₀ (oA.toFun (ψ x)) hψb with h2 | h2
  · rw [if_pos (iff_of_true h1 h2), mul_one, key oA oN h1 h2]
  · have h := key (-oA) oN h1 h2
    rw [intersectionSign_neg_left, neg_eq_iff_eq_neg] at h
    rw [if_neg (fun e => CarriesOrientation.not_neg (E := EA) (E' := EA) (e.1 h1) h2), h]
    ring
  · have h := key oA (-oN) h1 h2
    rw [intersectionSign_neg_target, neg_eq_iff_eq_neg] at h
    rw [if_neg (fun e => CarriesOrientation.not_neg (E := EB × EA) (E' := EN) (e.2 h2) h1), h]
    ring
  · have h := key (-oA) (-oN) h1 h2
    rw [intersectionSign_neg_left, intersectionSign_neg_target, neg_neg] at h
    rw [if_pos (iff_of_false (fun e => CarriesOrientation.not_neg (E := EB × EA) (E' := EN) e h1)
      fun e => CarriesOrientation.not_neg (E := EA) (E' := EA) e h2), h]
    ring

omit [FiniteDimensional ℝ EN] in
/-- Along a connected parametrised piece the factor of a continuous choice of points of the tube
is constant. -/
theorem pushoffSign_eq_of_isPreconnected {U : Set EA} {p : EA → B × EA} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hψ : ContMDiffOn 𝓘(ℝ, EA) IA 1 ψ U)
    (hψb : ∀ x ∈ U, Bijective (mfderiv 𝓘(ℝ, EA) IA ψ x)) (hp : ContinuousOn p U)
    (hG : ∀ x ∈ U, ContMDiffAt (IB.prod 𝓘(ℝ, EA)) IN 1 G (p x))
    (hGb : ∀ x ∈ U, Bijective (mfderiv (IB.prod 𝓘(ℝ, EA)) IN G (p x))) {x₁ : EA} (hx₁ : x₁ ∈ U)
    (hx : x ∈ U) :
    pushoffSign oA oB oN G ψ (p x) x = pushoffSign oA oB oN G ψ (p x₁) x₁ := by
  classical
  let oP : Orientation (IB.prod 𝓘(ℝ, EA)) (B × EA) :=
    oB.prod (Orientation.ofModel 𝓘(ℝ, EA) (finBasis ℝ EA).orientation)
  let oE : Orientation 𝓘(ℝ, EA) EA := Orientation.ofModel _ (finBasis ℝ EA).orientation
  let CG : EA → Prop := fun y => CarriesOrientation (E := EB × EA) (E' := EN)
    (oP.toFun (p y)) (oN.toFun (G (p y))) (mfderiv (IB.prod 𝓘(ℝ, EA)) IN G (p y))
  let Cψ : EA → Prop := fun y => CarriesOrientation (E := EA) (E' := EA)
    (oE.toFun y) (oA.toFun (ψ y)) (mfderiv 𝓘(ℝ, EA) IA ψ y)
  have hCG : ∀ x₀ ∈ U, ∀ᶠ y in 𝓝 x₀, CG y ↔ CG x₀ := by
    intro x₀ hx₀
    have hp₀ := hp.continuousAt (hU.mem_nhds hx₀)
    by_cases h : CG x₀
    · filter_upwards [hp₀.eventually
        (Orientation.eventually_carriesOrientation_mfderiv (hG x₀ hx₀) h)] with y hy
      exact iff_of_true hy h
    · have h' : CarriesOrientation (E := EB × EA) (E' := EN) (oP.toFun (p x₀))
          ((-oN).toFun (G (p x₀))) (mfderiv (IB.prod 𝓘(ℝ, EA)) IN G (p x₀)) :=
        (carriesOrientation_or_neg (E := EB × EA) (E' := EN) (oP.toFun (p x₀))
          (oN.toFun (G (p x₀))) (hGb x₀ hx₀)).resolve_left h
      filter_upwards [hp₀.eventually
        (Orientation.eventually_carriesOrientation_mfderiv (hG x₀ hx₀) h')] with y hy
      exact iff_of_false (fun h0 => CarriesOrientation.not_neg (E := EB × EA) (E' := EN) h0 hy) h
  have hCψ : ∀ x₀ ∈ U, ∀ᶠ y in 𝓝 x₀, Cψ y ↔ Cψ x₀ := by
    intro x₀ hx₀
    have hψ₀ := hψ.contMDiffAt (hU.mem_nhds hx₀)
    by_cases h : Cψ x₀
    · filter_upwards [Orientation.eventually_carriesOrientation_mfderiv hψ₀ h] with y hy
      exact iff_of_true hy h
    · have h' : CarriesOrientation (E := EA) (E' := EA) (oE.toFun x₀) ((-oA).toFun (ψ x₀))
          (mfderiv 𝓘(ℝ, EA) IA ψ x₀) :=
        (carriesOrientation_or_neg (E := EA) (E' := EA) (oE.toFun x₀) (oA.toFun (ψ x₀))
          (hψb x₀ hx₀)).resolve_left h
      filter_upwards [Orientation.eventually_carriesOrientation_mfderiv hψ₀ h'] with y hy
      exact iff_of_false (fun h0 => CarriesOrientation.not_neg (E := EA) (E' := EA) h0 hy) h
  refine hUc.constant (f := fun y => pushoffSign oA oB oN G ψ (p y) y) (fun x₀ hx₀ => ?_) hx hx₁
  refine (continuousAt_const.congr (f := fun _ => pushoffSign oA oB oN G ψ (p x₀) x₀)
    ?_).continuousWithinAt
  filter_upwards [hCG x₀ hx₀, hCψ x₀ hx₀] with y h1 h2
  exact (congrArg _ (if_congr (iff_congr h1 h2) rfl rfl)).symm

end Manifold
