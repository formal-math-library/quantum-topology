import Canon.Lemmas.RefinedNotions.HarmonicSpinors.Lines
import Canon.Lemmas.RefinedNotions.HarmonicSpinors.TopForms

/-!
# The twists as tensor powers of the determinant line of harmonic spinors

## Main results

* `RefinedNotions.exists_equiv_tensorPower`: over an open set with a frame the sections of `T^m` are
  those of the `m`-th tensor power of the top exterior power of the harmonic spinors, and the
  sections of `T^{-m}` those of the `m`-th tensor power of its dual.
-/

open TopologicalSpace
open scoped TensorProduct

noncomputable section

universe u

namespace RefinedNotions

open Supermanifold OddFamily SuperCommAlgebra

variable {S T T' : Supermanifold.{u}} {Y : OddFamily S} {U : Opens S.space} {k : ℕ} {n : ℤ}

namespace HarmonicSpinor

/-- The value in a spin frame as a semilinear map. -/
def coeffMap {f : Hom T S} (φ : Isometry f (line T) Y)
    (h : ⊤ ≤ Opens.comap f.toContinuousMap U) :
    HarmonicSpinor Y U →ₛₗ[onEven (f.pullTo h)] evenElements (T.functions ⊤) where
  toFun ψ := ψ.coeff φ h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The determinant in a frame is the determinant in a basis times that of the basis. -/
theorem det_eq_mul (b : Module.Basis (Fin k) (evenElements (S.functions U)) (HarmonicSpinor Y U))
    (φ : Y.Frame T k) (h : φ.IsOver U) (v : Fin k → HarmonicSpinor Y U) :
    det φ h v = onEven (φ.base.pullTo h) (b.det v) * det φ h b := by
  have e : Matrix.of (fun i j => (v i).coeff (φ.map j) h) =
      ((onEven (φ.base.pullTo h)).mapMatrix (b.toMatrix v)).transpose *
        Matrix.of fun i j => (b i).coeff (φ.map j) h := Matrix.ext fun i j => by
    have h₁ := congrArg (coeffMap (φ.map j) h) (b.sum_toMatrix_smul_self v i)
    rw [map_sum] at h₁
    exact h₁.symm
  refine (congrArg Matrix.det e).trans ((Matrix.det_mul _ _).trans (congrArg (· * _) ?_))
  rw [Matrix.det_transpose, ← RingHom.map_det]
  rfl

variable (hY : IsProperMap Y.proj.toContinuousMap) (φ₀ : Y.Frame (S.sub U) k)
  (hb : φ₀.base = S.incl U) (h₀ : φ₀.IsOver U)

include hY hb in
theorem bijective_onEven : Function.Bijective (onEven (φ₀.base.pullTo h₀)) := by
  have h : Function.Bijective fun a => φ₀.base.pullTo h₀ a :=
    (TwistSection.bijective_coeff_sub 0 φ₀ hb h₀).comp
      (TwistSection.bijective_ofFunction (n := 0) Even.zero hY)
  refine ⟨fun a b e => Subtype.ext (h.1 (congrArg Subtype.val e)), fun b => ?_⟩
  obtain ⟨a, ha⟩ := h.2 b.1
  refine ⟨⟨a, h.1 (((φ₀.base.pullTo h₀).map_parity a).trans ?_)⟩, Subtype.ext ha⟩
  exact (congrArg _ ha).trans (b.2.trans ha.symm)

include hY hb in
/-- Over an open set with a frame the harmonic spinors have a basis that is dual to the frame. -/
theorem exists_basis :
    ∃ b : Module.Basis (Fin k) (evenElements (S.functions U)) (HarmonicSpinor Y U),
      det φ₀ h₀ b = 1 := by
  have hc := bijective_coords φ₀ hb h₀
  choose β hβ using fun i : Fin k => hc.2 (Pi.single i 1)
  let L := Fintype.linearCombination (evenElements (S.functions U)) β
  have hL (a : Fin k → evenElements (S.functions U)) :
      (fun j => (L a).coeff (φ₀.map j) h₀) = Pi.map (fun _ => onEven (φ₀.base.pullTo h₀)) a := by
    refine funext fun j => ((map_sum (coeffMap (φ₀.map j) h₀) _ _).trans
      (Finset.sum_congr rfl fun i _ => (map_smulₛₗ _ _ _).trans
        (congrArg (_ • ·) (congrFun (hβ i) j)))).trans ?_
    simp [Pi.single_apply]
  have hL' : Function.Bijective L := (hc.of_comp_iff' L).1
    ((congrArg Function.Bijective (funext hL)).mpr (.piMap fun _ => bijective_onEven hY φ₀ hb h₀))
  let b : Module.Basis (Fin k) (evenElements (S.functions U)) (HarmonicSpinor Y U) :=
    .ofEquivFun (LinearEquiv.ofBijective L hL').symm
  have hb' (i) : b i = β i := by
    simp [b, L]
  refine ⟨b, (congrArg Matrix.det (Matrix.ext fun i j => ?_)).trans Matrix.det_one⟩
  refine (congrArg (fun ψ : HarmonicSpinor Y U => ψ.coeff (φ₀.map j) h₀) (hb' i)).trans
    ((congrFun (hβ i) j).trans ?_)
  rw [Matrix.one_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

variable {φ₀ h₀}

include hb in
/-- The section of a twist with the coefficient one in a frame has the powers of a determinant as
its coefficients. -/
theorem coeff_eq_det_pow {s : Y.TwistSection n U} (hs : s.coeff φ₀ h₀ = 1)
    {β : Fin k → HarmonicSpinor Y U} (hβ : det φ₀ h₀ β = 1) (φ : Y.Frame T k)
    (h : φ.IsOver U) : s.coeff φ h = (det φ h β ^ n.natAbs : evenElements (T.functions ⊤)) := by
  let r : Hom T (S.sub U) := φ.base.lift fun _ => h trivial
  have hr : φ.base = φ₀.base.comp r := hb ▸ (incl_comp_lift _ _).symm
  refine eq_of_onGlobal_incl fun t => ?_
  obtain ⟨W, ht, σ, g, hg⟩ := φ₀.exists_change φ hr t
  have hW : (φ.comp (T.incl W)).IsOver U := fun t _ => h (x := t.1) trivial
  have h₁ := (det_of_isChange hg h₀ hW β).trans (congrArg (_ * ·)
    ((congrArg (fun a : evenElements _ => (r.comp (T.incl W)).onGlobal a.1) hβ).trans
      (map_one (r.comp (T.incl W)).onGlobal.toAlgHom)))
  have h₂ := (det_of_isChange (Frame.isChange_comp φ (T.incl W)) h hW β).trans
    ((congrArg (· * _) twistFactor_one).trans (one_mul _))
  refine ⟨W, ht, ?_⟩
  rw [← s.coeff_comp φ _ h hW, s.coeff_of_isChange hg h₀ hW, hs]
  refine (congrArg (_ * ·) (map_one (r.comp (T.incl W)).onGlobal.toAlgHom)).trans ?_
  refine Eq.trans ?_ (map_pow (T.incl W).onGlobal.toAlgHom (det φ h β).1 n.natAbs).symm
  rw [mul_one]
  refine Eq.trans ?_ (congrArg (· ^ n.natAbs) (h₁.symm.trans h₂))
  rw [mul_one]
  exact congrArg (· ^ n.natAbs) (pow_one _).symm

include hb in
theorem det_mul_self {β : Fin k → HarmonicSpinor Y U} (hβ : det φ₀ h₀ β = 1)
    (φ : Y.Frame T k) (h : φ.IsOver U) : det φ h β * det φ h β = 1 := by
  let s : Y.TwistSection 2 U := .ofFunction even_two Y 1
  have hs {T : Supermanifold.{u}} (φ : Y.Frame T k) (h : φ.IsOver U) : s.coeff φ h = 1 :=
    map_one (φ.base.pullTo h).toAlgHom
  exact Subtype.ext ((congrArg Subtype.val (pow_two _)).symm.trans
    ((coeff_eq_det_pow hb (hs φ₀ h₀) hβ φ h).symm.trans (hs φ h)))

include hY hb in
/-- The tensor powers of a line over the even functions, with coefficients in all functions, are the
sections of a twist. -/
theorem exists_equiv_of_equiv {L : Type*} [AddCommGroup L] [Module (evenElements (S.functions U)) L]
    (e₀ : L ≃ₗ[evenElements (S.functions U)] evenElements (S.functions U))
    {β : Fin k → HarmonicSpinor Y U} (hβ : det φ₀ h₀ β = 1) {m : ℕ} (hn : n.natAbs = m) :
    ∃ e : S.functions U ⊗[evenElements (S.functions U)]
        (⨂[evenElements (S.functions U)]^m L) ≃ₗ[S.functions U] Y.TwistSection n U,
      (∀ (c : S.functions U) (x : Fin m → L) {T : Supermanifold.{u}} (φ : Y.Frame T k)
        (h : φ.IsOver U), (e (c ⊗ₜ PiTensorProduct.tprod _ x)).coeff φ h =
          (onEven (φ.base.pullTo h) (∏ i, e₀ (x i)) * det φ h β ^ m) •
            φ.base.pullTo h c) ∧
      ∀ c x, (e (c ⊗ₜ x)).parity = (-1 : ℤ) ^ (m * k) • e ((S.functions U).parity c ⊗ₜ x) := by
  subst hn
  obtain ⟨s, hs⟩ := (TwistSection.bijective_coeff_sub n φ₀ hb h₀).2 1
  refine ⟨(tensorPowerEquiv e₀ n.natAbs).trans (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (S.functions U) _ s) (TwistSection.IsGenerator.bijective_smul
      (TwistSection.isGenerator_of_coeff_eq_one φ₀ hb hs) hY)), fun c x T φ h => ?_, fun c x => ?_⟩
  · refine (congrArg (fun a => φ.base.pullTo h a * s.coeff φ h)
      (tensorPowerEquiv_tmul_tprod e₀ n.natAbs c x)).trans ?_
    rw [coeff_eq_det_pow hb hs hβ φ h]
    refine (congrArg (· * _) (map_mul (φ.base.pullTo h).toAlgHom _ _)).trans ?_
    refine (mul_assoc _ _ _).trans (Eq.trans ?_ (mul_assoc _ _ _).symm)
    exact congrArg (_ * ·) ((T.functions ⊤).even_comm _ _ (det φ h β ^ n.natAbs).2).symm
  · obtain ⟨r, hr⟩ := exists_tensorPowerEquiv_tmul (R := S.functions U) e₀ n.natAbs x
    have hp : s.parity = (-1 : ℤ) ^ (n.natAbs * k) • s :=
      (TwistSection.bijective_coeff_sub n φ₀ hb h₀).1 <| by
        refine Eq.trans ?_ (map_zsmul (AddMonoidHom.mk' (fun s : Y.TwistSection n U =>
          s.coeff φ₀ h₀) fun _ _ => rfl) _ s).symm
        refine (congrArg (fun a => (-1) ^ (n.natAbs * k) * ((S.sub U).functions ⊤).parity a)
          hs).trans (Eq.trans ?_ (congrArg (_ • ·) hs).symm)
        simp
    refine (congrArg (fun a : S.functions U => (a • s).parity) (hr c)).trans ?_
    refine (TwistSection.parity_smul _ s).trans ?_
    rw [hp]
    refine (smul_comm _ _ s).trans (congrArg (fun a : S.functions U => _ • a • s) ?_)
    refine Eq.trans ?_ (hr ((S.functions U).parity c)).symm
    exact (map_mul (S.functions U).parity _ _).trans (congrArg (· * _) r.2)

end HarmonicSpinor

open HarmonicSpinor

/-- The determinant line of the harmonic spinors over `U` on a family with `k` components: their top
exterior power over the even functions on `U`. -/
abbrev DetLine (Y : OddFamily S) (U : Opens S.space) (k : ℕ) : Type _ :=
  ⋀[evenElements (S.functions U)]^k (HarmonicSpinor Y U)

/-- **The twists as tensor powers.**  Let the family have a frame with `k` members over `U`.  Then
the sections of `T^m` over `U` are those of the `m`-th tensor power of the top exterior power of the
harmonic spinors, and the sections of `T^{-m}` those of the `m`-th tensor power of its dual. -/
theorem exists_equiv_tensorPower (hY : IsProperMap Y.proj.toContinuousMap)
    (φ₀ : Y.Frame (S.sub U) k) (hb : φ₀.base = S.incl U) (m : ℕ) :
    (∃ e : S.functions U ⊗[evenElements (S.functions U)]
        (⨂[evenElements (S.functions U)]^m (DetLine Y U k)) ≃ₗ[S.functions U] Y.TwistSection m U,
      (∀ (c : S.functions U) (ψ : Fin m → Fin k → HarmonicSpinor Y U) {T : Supermanifold.{u}}
        (φ : Y.Frame T k) (h : φ.IsOver U),
          (e (c ⊗ₜ PiTensorProduct.tprod _ fun a => exteriorPower.ιMulti _ k (ψ a))).coeff φ h =
            (∏ a, det φ h (ψ a)) • φ.base.pullTo h c) ∧
      ∀ c x, (e (c ⊗ₜ x)).parity = (-1 : ℤ) ^ (m * k) • e ((S.functions U).parity c ⊗ₜ x)) ∧
    ∃ e : S.functions U ⊗[evenElements (S.functions U)] (⨂[evenElements (S.functions U)]^m
        (Module.Dual (evenElements (S.functions U)) (DetLine Y U k))) ≃ₗ[S.functions U]
          Y.TwistSection (-m) U,
      (∀ (c : S.functions U) (ω : Fin m → Module.Dual _ (DetLine Y U k))
        (ψ : Fin m → Fin k → HarmonicSpinor Y U) {T : Supermanifold.{u}} (φ : Y.Frame T k)
        (h : φ.IsOver U),
          (∏ a, det φ h (ψ a)) • (e (c ⊗ₜ PiTensorProduct.tprod _ ω)).coeff φ h =
            φ.base.pullTo h ((∏ a, ω a (exteriorPower.ιMulti _ k (ψ a))) • c)) ∧
      ∀ c x, (e (c ⊗ₜ x)).parity = (-1 : ℤ) ^ (m * k) • e ((S.functions U).parity c ⊗ₜ x) := by
  have h₀ : φ₀.IsOver U := fun t _ => hb ▸ t.2
  obtain ⟨b, hβ⟩ := exists_basis hY φ₀ hb h₀
  constructor
  · obtain ⟨e, he, hp⟩ := exists_equiv_of_equiv hY hb (topPowerEquiv b) hβ (n := m) rfl
    refine ⟨e, fun c ψ T φ h => (he c _ φ h).trans (congrArg (· • _) ?_), hp⟩
    rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [topPowerEquiv_ιMulti, det_eq_mul b φ h (ψ a)]
  · obtain ⟨e, he, hp⟩ := exists_equiv_of_equiv hY hb ((topPowerEquiv b).symm.dualMap.trans
      (LinearMap.ringLmapEquivSelf _ _ _)) hβ (n := -m) (m := m) (by simp)
    refine ⟨e, fun c ω ψ T φ h => (congrArg (_ • ·) (he c _ φ h)).trans ?_, hp⟩
    have hω (ω : Module.Dual (evenElements (S.functions U)) (DetLine Y U k))
        (v : Fin k → HarmonicSpinor Y U) : ω (exteriorPower.ιMulti _ k v) =
          b.det v * ω ((topPowerEquiv b).symm 1) := by
      rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one, ← topPowerEquiv_ιMulti,
        LinearEquiv.symm_apply_apply]
    have hr (r : evenElements (S.functions U)) : φ.base.pullTo h (r • c) =
        onEven (φ.base.pullTo h) r • φ.base.pullTo h c :=
      map_mul (φ.base.pullTo h).toAlgHom _ _
    exact (smul_smul _ _ _).trans ((congrArg (· • _) (prod_mul_map_prod _
      (fun a => det_eq_mul b φ h (ψ a)) (det_mul_self hb hβ φ h)
        fun a => hω (ω a) (ψ a))).trans (hr _).symm)

end RefinedNotions

end
