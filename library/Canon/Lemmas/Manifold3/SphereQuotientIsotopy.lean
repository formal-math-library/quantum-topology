/-
Quotients of the three-sphere by finite groups of unit quaternions are homogeneous under
isotopies.
-/
import Canon.Lemmas.Manifold3.ProjectiveFundamentalCycle
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Isotopies of the quotients of the three-sphere

A subgroup `G` of the unit quaternions acts on them by left multiplication, so right
multiplication by a unit quaternion `a` commutes with the action and descends to a map
`Manifold3.SphereQuotient.mulRight G a` of the orbit space.  For a finite subgroup these maps are
diffeomorphisms, and along a smooth curve of unit quaternions through `1` they form an isotopy
which starts at the identity.  As every unit quaternion lies on such a curve, the orbit space is
homogeneous under isotopies.

## Main results

* `Quaternion.exists_contMDiff_curve`: every unit quaternion is the value at `1` of a smooth
  curve of unit quaternions which is `1` at `0`.
* `Manifold3.SphereQuotient.contMDiff_mulRight_comp`: right multiplication by the points of a
  smooth curve of unit quaternions is smooth in the parameter and the point.
* `Manifold3.SphereQuotient.mulRightDiffeomorph`: right multiplication as a diffeomorphism.
* `Manifold3.SphereQuotient.exists_isotopy_apply_eq`: any point of the orbit space is moved to any
  other by a smooth family of diffeomorphisms which starts at the identity and preserves every
  orientation.
-/

open Metric Set Function
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The inverse of a linear equivalence carries orientations back. -/
private theorem orientationMap_symm {ι : Type*} (e : E ≃ₗ[ℝ] E)
    {x y : _root_.Orientation ℝ E ι} (h : _root_.Orientation.map ι e x = y) :
    _root_.Orientation.map ι e.symm y = x := by
  rw [← h, ← _root_.Orientation.map_symm]
  exact Equiv.symm_apply_apply _ _

/-- Near a bijective member, the members of a continuous family of linear maps differ from it by
automorphisms which keep the orientations. -/
private theorem eventually_exists_equiv [FiniteDimensional ℝ E] {D : ℝ → E →L[ℝ] E'} {t₀ : ℝ}
    (hD : ContinuousAt D t₀) (hb : Function.Bijective (D t₀)) :
    ∀ᶠ t in nhds t₀, ∀ g : E → E', Function.Bijective g → (∀ v, D t v = g v) →
      ∃ A : E ≃ₗ[ℝ] E,
        (∀ o : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)),
          _root_.Orientation.map (Fin (Module.finrank ℝ E)) A o = o) ∧
        ∀ v, D t₀ (A v) = g v := by
  obtain ⟨Le, hLe⟩ : ∃ Le : E ≃L[ℝ] E', ∀ v, Le v = D t₀ v :=
    ⟨(LinearEquiv.ofBijective (D t₀ : E →ₗ[ℝ] E') hb).toContinuousLinearEquiv, fun v => rfl⟩
  have hg1 : Continuous fun K : E →L[ℝ] E' => (Le.symm : E' →L[ℝ] E).comp K :=
    continuous_const.clm_comp continuous_id
  have hg : Continuous fun K : E →L[ℝ] E' => ((Le.symm : E' →L[ℝ] E).comp K).det :=
    ContinuousLinearMap.continuous_det.comp hg1
  have hid : (Le.symm : E' →L[ℝ] E).comp (D t₀) = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v =>
      (congrArg Le.symm (hLe v).symm).trans (Le.symm_apply_apply v)
  have h1 : 0 < ((Le.symm : E' →L[ℝ] E).comp (D t₀)).det := by
    have h2 : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    rw [hid, h2]
    exact one_pos
  have h3 : ∀ᶠ K in nhds (D t₀), 0 < ((Le.symm : E' →L[ℝ] E).comp K).det :=
    (isOpen_lt continuous_const hg).mem_nhds h1
  filter_upwards [hD.eventually h3] with t ht g hgb hgt
  have hbt : Function.Bijective (D t) := by
    rw [show ⇑(D t) = g from funext hgt]
    exact hgb
  obtain ⟨A, hA⟩ : ∃ A : E ≃ₗ[ℝ] E, ∀ v, A v = Le.symm (D t v) :=
    ⟨(LinearEquiv.ofBijective (D t : E →ₗ[ℝ] E') hbt).trans Le.symm.toLinearEquiv,
      fun v => rfl⟩
  have hAeq : (A : E →ₗ[ℝ] E) =
      (((Le.symm : E' →L[ℝ] E).comp (D t) : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    LinearMap.ext hA
  refine ⟨A, fun o => (_root_.Orientation.map_eq_iff_det_pos o A (Fintype.card_fin _)).2 ?_,
    fun v => ?_⟩
  · rw [hAeq]
    exact ht
  · rw [← hLe, hA, Le.apply_symm_apply, hgt]

/-- For a jointly `C¹` family of maps whose differentials at a fixed point are bijective,
preserving orientation at that point is a locally constant condition on the parameter. -/
private theorem Orientation.PreservesAt.eventually_iff_param [FiniteDimensional ℝ E]
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M} (t₀ : ℝ)
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) :
    ∀ᶠ t in nhds t₀, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f t₀) x₀) := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have hb : Function.Bijective (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀) := by
    rw [hD₀]
    exact hbij t₀
  have h5 : ∀ᶠ t in nhds t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [eventually_exists_equiv hD hb, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ : ∃ B' : E' ≃ₗ[ℝ] E',
      (∀ v, B' v = tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀) v) ∧
      _root_.Orientation.map (Fin (Module.finrank ℝ E')) B' (o'.toFun (f t x₀)) =
        o'.toFun (f t₀ x₀) := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t v = B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  obtain ⟨A, hAo, hA⟩ := ht3 (fun v => B' (mfderiv I I' (f t) x₀ v))
    (B'.bijective.comp (hbij t)) hDx
  rw [hD₀] at hA
  have key : ∀ K L : E →L[ℝ] E', (∀ v, L (A v) = B' (K v)) →
      (CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t x₀)) K ↔
        CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀)) L) := by
    intro K L hKL
    have hLK : ∀ v, K (A.symm v) = B'.symm (L v) := by
      intro v
      have h1 := hKL (A.symm v)
      rw [A.apply_symm_apply] at h1
      rw [h1, B'.symm_apply_apply]
    exact ⟨fun h => CarriesOrientation.of_conj (E := E) (E' := E') A.symm B'.symm
        (orientationMap_symm A (hAo _)) (orientationMap_symm B' hB'o) h hLK,
      fun h => CarriesOrientation.of_conj (E := E) (E' := E') A B' (hAo _) hB'o h hKL⟩
  exact key (mfderiv I I' (f t) x₀) (mfderiv I I' (f t₀) x₀) hA

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_jointFamily [FiniteDimensional ℝ E]
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have loc : ∀ u, ∀ᶠ t in nhds u, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f u) x₀) :=
    fun u => Orientation.PreservesAt.eventually_iff_param u (hf u) hbij
  have hopen : IsOpen {t : ℝ | o.PreservesAt o' (f t) x₀} := by
    refine isOpen_iff_mem_nhds.2 fun u hu => ?_
    filter_upwards [loc u] with t ht
    exact ht.2 hu
  have hopen' : IsOpen {t : ℝ | o.PreservesAt o' (f t) x₀}ᶜ := by
    refine isOpen_iff_mem_nhds.2 fun u hu => ?_
    filter_upwards [loc u] with t ht
    exact fun h => hu (ht.1 h)
  have hclopen : IsClopen {t : ℝ | o.PreservesAt o' (f t) x₀} := ⟨⟨hopen'⟩, hopen⟩
  have huniv := hclopen.eq_univ ⟨t₀, h₀⟩
  have ht : t ∈ {t : ℝ | o.PreservesAt o' (f t) x₀} := by
    rw [huniv]
    exact Set.mem_univ t
  exact ht

end Manifold

namespace Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- A smooth nowhere vanishing curve of quaternions, divided by its norm, is a smooth curve on
the unit sphere. -/
theorem exists_contMDiff_eq_inv_norm_smul {c : ℝ → ℍ[ℝ]} (hc : ContDiff ℝ ∞ c)
    (h0 : ∀ u, c u ≠ 0) :
    ∃ q : ℝ → sphere (0 : ℍ[ℝ]) 1, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ q ∧
      ∀ u, (q u : ℍ[ℝ]) = ‖c u‖⁻¹ • c u := by
  have hmem : ∀ u, ‖c u‖⁻¹ • c u ∈ sphere (0 : ℍ[ℝ]) 1 := fun u => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 u))]
  have h1 : ContDiff ℝ ∞ fun u => ‖c u‖⁻¹ • c u :=
    ((hc.norm ℝ h0).inv fun u => norm_ne_zero_iff.2 (h0 u)).smul hc
  exact ⟨_, Manifold.contMDiff_sphere_of_contDiff h1 hmem, fun u => rfl⟩

/-- Every unit quaternion is the value at `1` of a smooth curve of unit quaternions which is `1`
at `0`: the segment from `1` to it, divided by its norm; for `-1` the segment is first pushed off
the origin. -/
theorem exists_contMDiff_curve (p : sphere (0 : ℍ[ℝ]) 1) :
    ∃ q : ℝ → sphere (0 : ℍ[ℝ]) 1, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ q ∧ q 0 = 1 ∧ q 1 = p := by
  by_cases hp : (p : ℍ[ℝ]) = -1
  · obtain ⟨i, hre, him⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 := ⟨⟨0, 1, 0, 0⟩, rfl, rfl⟩
    obtain ⟨q, hq, hqc⟩ := exists_contMDiff_eq_inv_norm_smul
      (c := fun u : ℝ => (1 - 2 * u) • (1 : ℍ[ℝ]) + (u * (1 - u)) • i)
      (by fun_prop) (fun u h => by
        have h1 := congrArg QuaternionAlgebra.re h
        have h2 := congrArg QuaternionAlgebra.imI h
        simp [hre, him] at h1 h2
        rcases h2 with h2 | h2
        · rw [h2] at h1; norm_num at h1
        · have h3 : u = 1 := by linarith
          rw [h3] at h1; norm_num at h1)
    refine ⟨q, hq, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hqc]; simp
    · rw [hqc, hp]; norm_num
  · have hpn : ‖(p : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    obtain ⟨q, hq, hqc⟩ := exists_contMDiff_eq_inv_norm_smul
      (c := fun u : ℝ => (1 - u) • (1 : ℍ[ℝ]) + u • (p : ℍ[ℝ])) (by fun_prop) (fun u h => by
        have h1 : u • (p : ℍ[ℝ]) = -((1 - u) • (1 : ℍ[ℝ])) := eq_neg_of_add_eq_zero_right h
        have h2 : |u| = |1 - u| := by
          have h := congrArg norm h1
          rwa [norm_smul, norm_neg, norm_smul, hpn, norm_one, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs] at h
        have h3 : u = 1 / 2 := by
          rcases abs_eq_abs.1 h2 with h3 | h3 <;> linarith
        apply hp
        rw [h3, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_neg] at h1
        exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1)
    refine ⟨q, hq, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hqc]; simp
    · rw [hqc]; simp [hpn]

end Quaternion

namespace Manifold3

namespace SphereQuotient

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1))

/-- Right multiplication by `1` is the identity of the orbit space. -/
theorem mulRight_one (P : SphereQuotient G) : mulRight G 1 P = P := by
  obtain ⟨v, rfl⟩ := mk_surjective G P
  rw [mulRight_mk, mul_one]

/-- Right multiplication by `a` and then by `b` is right multiplication by `a * b`. -/
theorem mulRight_mulRight (a b : sphere (0 : ℍ[ℝ]) 1) (P : SphereQuotient G) :
    mulRight G b (mulRight G a P) = mulRight G (a * b) P := by
  obtain ⟨v, rfl⟩ := mk_surjective G P
  rw [mulRight_mk, mulRight_mk, mulRight_mk, mul_assoc]

variable [Finite G]

/-- The orbit projection of a finite subgroup is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_mk_top : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (mk G) :=
  MulAction.isLocalDiffeomorph_quotientMk fun g => (contMDiff_smul G g).of_le le_top

/-- Right multiplication by the points of a smooth curve of unit quaternions is a smooth map of
the parameter and the point of the orbit space. -/
theorem contMDiff_mulRight_comp {q : ℝ → sphere (0 : ℍ[ℝ]) 1}
    (hq : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ q) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × SphereQuotient G => mulRight G (q p.1) p.2) := by
  have hπ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (id : ℝ → ℝ) (mk G)) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      (isLocalDiffeomorph_mk_top G)
  have hsurj : Surjective (Prod.map (id : ℝ → ℝ) (mk G)) :=
    surjective_id.prodMap (mk_surjective G)
  refine (hπ.contMDiff_comp_iff hsurj).1 ?_
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] × ℍ[ℝ]) ∞
      (fun p : ℝ × sphere (0 : ℍ[ℝ]) 1 => ((p.2 : ℍ[ℝ]), (q p.1 : ℍ[ℝ]))) :=
    (contMDiff_coe_sphere.comp contMDiff_snd).prodMk_space
      ((contMDiff_coe_sphere.comp hq).comp contMDiff_fst)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × sphere (0 : ℍ[ℝ]) 1 => p.2 * q p.1) :=
    ContMDiff.codRestrict_sphere (contDiff_mul.contMDiff.comp h1) fun p => (p.2 * q p.1).2
  exact (isLocalDiffeomorph_mk_top G).contMDiff.comp h2

/-- Right multiplication by a unit quaternion is a smooth map of the orbit space. -/
theorem contMDiff_mulRight (a : sphere (0 : ℍ[ℝ]) 1) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (mulRight G a) :=
  (contMDiff_mulRight_comp G (q := fun _ => a) contMDiff_const).comp
    (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun P : SphereQuotient G => ((0 : ℝ), P))

/-- Right multiplication by a unit quaternion, as a diffeomorphism of the orbit space; its
inverse is right multiplication by the inverse quaternion. -/
def mulRightDiffeomorph (a : sphere (0 : ℍ[ℝ]) 1) :
    SphereQuotient G ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereQuotient G where
  toFun := mulRight G a
  invFun := mulRight G a⁻¹
  left_inv P := by rw [mulRight_mulRight, mul_inv_cancel, mulRight_one]
  right_inv P := by rw [mulRight_mulRight, inv_mul_cancel, mulRight_one]
  contMDiff_toFun := contMDiff_mulRight G a
  contMDiff_invFun := contMDiff_mulRight G a⁻¹

/-- The orbit space of a finite group of unit quaternions is homogeneous under diffeomorphisms
isotopic to the identity: any point is moved to any other by the last map of a smooth family of
diffeomorphisms `F u` which starts at the identity, and all the `F u` preserve every
orientation.  The maps are the right multiplications by the points of a curve of unit
quaternions. -/
theorem exists_isotopy_apply_eq (x y : SphereQuotient G) :
    ∃ F : ℝ → SphereQuotient G → SphereQuotient G,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × SphereQuotient G => F p.1 p.2) ∧
      (∀ u, Bijective (F u)) ∧
      (∀ (o : Manifold.Orientation (𝓡 3) (SphereQuotient G)) (u : ℝ), o.Preserves o (F u)) ∧
      F 0 = id ∧ F 1 x = y := by
  obtain ⟨v, rfl⟩ := mk_surjective G x
  obtain ⟨w, rfl⟩ := mk_surjective G y
  obtain ⟨q, hq, hq0, hq1⟩ := Quaternion.exists_contMDiff_curve (v⁻¹ * w)
  have hzero : ⇑(mulRight G (q 0)) = id := by
    funext P
    rw [hq0]
    exact mulRight_one G P
  refine ⟨fun u => mulRight G (q u), contMDiff_mulRight_comp G hq,
    fun u => (mulRightDiffeomorph G (q u)).bijective, fun o u P => ?_, hzero, ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_jointFamily (f := fun s => mulRight G (q s))
      (t₀ := 0) (fun s => ?_) (fun s => ?_) ?_ u
    · exact ((contMDiff_mulRight_comp G hq).of_le (by simp)).contMDiffAt
    · exact (((mulRightDiffeomorph G (q s)).isLocalDiffeomorph P).mfderivToContinuousLinearEquiv
        (by simp)).bijective
    · show o.PreservesAt o (mulRight G (q 0)) P
      rw [hzero]
      exact Manifold.Orientation.Preserves.id o P
  · show mulRight G (q 1) (mk G v) = mk G w
    rw [hq1, mulRight_mk, mul_inv_cancel_left]

end SphereQuotient

end Manifold3

end
