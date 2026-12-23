/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Supplements.PrequantumIntegrality.Power
import Canon.Lemmas.Manifold.LocalHomeomorph
import Mathlib.Topology.Homotopy.Lifting

/-!
# Roots of a line bundle over the moduli space

Let the circle act freely on a compact space, with a map onto the circle bundle of a line bundle `L`
over the moduli space of flat connections that turns the rotation by `c` into the rotation by `c^k`
and whose fibres lie in orbits. Then this space is the circle bundle of a line bundle with a
connection, a `k`-th root of `L`: its Chern form is that of `L` divided by `k`.

## Main definitions

* `Supplements.ModuliLineBundle.Root`: such a space.
* `Supplements.ModuliLineBundle.Root.toModuliLineBundle`: the root of the line bundle.

## Main results

* `Supplements.ModuliLineBundle.Root.hasChernForm_iff`: its Chern form.
-/

open QuantumRep.SUn FlatConnection Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Supplements

/-- A continuous curve is horizontal if its image under a local diffeomorphism is horizontal for the
descended form. -/
theorem isHorizontalAt_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P P' : Type*} [TopologicalSpace P]
    [ChartedSpace H P] [TopologicalSpace P'] [ChartedSpace H P'] {f : P → P'}
    {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ} {θ' : Π p : P', TangentSpace I p →L[ℝ] ℝ} {c : ℝ}
    (hf : IsLocalDiffeomorph I I ∞ f) (h : ∀ p v, θ' (f p) (mfderiv I I f p v) = c * θ p v)
    (hc : c ≠ 0) {q : ℝ → P} {t : ℝ} (hqt : ContinuousAt q t) (hq : IsHorizontalAt I θ' (f ∘ q) t) :
    IsHorizontalAt I θ q t := by
  have h1 : MDifferentiableAt 𝓘(ℝ) I q t :=
    (((hf (q t)).localInverse_mdifferentiableAt (by simp)).comp t hq.1).congr_of_eventuallyEq
      ((hqt.eventually (hf (q t)).localInverse_eventuallyEq_left).mono fun _ => Eq.symm)
  refine ⟨h1, (mul_eq_zero_iff_left hc).1 ((h _ _).symm.trans ?_)⟩
  exact (congrArg (θ' _) (mfderiv_comp_apply t ((hf (q t)).mdifferentiableAt (by simp)) h1
    (1 : ℝ)).symm).trans hq.2

namespace ModuliLineBundle

variable {g n : ℕ} {d : ZMod n} {L : ModuliLineBundle g n d} {k : ℤ}

/-- A free action of the circle on a compact space over the circle bundle of `L` such that a
rotation lies over its `k`-th power. -/
structure Root (L : ModuliLineBundle g n d) (k : ℤ) where
  /-- The space. -/
  Total : Type
  [topology : TopologicalSpace Total]
  [t2 : T2Space Total]
  [compact : CompactSpace Total]
  [action : MulAction Circle Total]
  [continuousSMul : ContinuousSMul Circle Total]
  free : ∀ (c : Circle) (p : Total), c • p = p → c = 1
  /-- The map to the circle bundle. -/
  map : Total → L.Total
  continuous_map : Continuous map
  surjective_map : Surjective map
  map_smul : ∀ (c : Circle) (p : Total), map (c • p) = c ^ k • map p
  exists_smul_eq : ∀ p q, map p = map q → ∃ c : Circle, c • p = q

namespace Root

variable (R : L.Root k)

instance : TopologicalSpace R.Total := R.topology

instance : T2Space R.Total := R.t2

instance : CompactSpace R.Total := R.compact

instance : MulAction Circle R.Total := R.action

instance : ContinuousSMul Circle R.Total := R.continuousSMul

theorem proj_map_smul (c : Circle) (p : R.Total) : L.proj (R.map (c • p)) = L.proj (R.map p) := by
  rw [R.map_smul]
  exact ((L.proj_eq_iff _ _).2 ⟨_, rfl⟩).symm

/-- The part over the irreducible locus. -/
abbrev Smooth : Type :=
  {p : R.Total // L.proj (R.map p) ∈ irreducibleModuli g n d}

/-- The map to the circle bundle over the irreducible locus. -/
def mapSmooth (p : R.Smooth) : L.Smooth :=
  ⟨R.map p.1, p.2⟩

theorem surjective_mapSmooth : Surjective R.mapSmooth := by
  rintro ⟨q, hq⟩
  obtain ⟨p, rfl⟩ := R.surjective_map q
  exact ⟨⟨p, hq⟩, rfl⟩

/-- The rotation by a number. -/
def rotate (t : ℝ) (p : R.Smooth) : R.Smooth :=
  ⟨Circle.exp t • p.1, (R.proj_map_smul _ _).symm ▸ p.2⟩

theorem mapSmooth_rotate (t : ℝ) (p : R.Smooth) :
    R.mapSmooth (R.rotate t p) = L.rotate (k * t) (R.mapSmooth p) :=
  Subtype.ext <| (R.map_smul _ _).trans <| by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    rfl

variable [NeZero k]

/-- The map to the circle bundle is a covering. -/
theorem isCoveringMap_map : IsCoveringMap R.map := by
  let F : RootOrbits k R.Total → L.Total := Quotient.lift R.map fun p q ⟨c, h⟩ => by
    rw [← h]
    exact (R.map_smul _ _).trans (by rw [show c.1 ^ k = 1 from c.2, one_smul])
  have hF : Continuous F := R.continuous_map.quotient_lift _
  have hb : Bijective F := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨p, rfl⟩ := RootOrbits.mk_surjective k p
      obtain ⟨q, rfl⟩ := RootOrbits.mk_surjective k q
      obtain ⟨c, rfl⟩ := R.exists_smul_eq q p h.symm
      exact (RootOrbits.mk_eq_iff k).2 ⟨c, L.free _ _ ((R.map_smul c q).symm.trans h), rfl⟩
    · obtain ⟨p, rfl⟩ := R.surjective_map q
      exact ⟨RootOrbits.mk k p, rfl⟩
  exact (RootOrbits.isCoveringMap_mk k R.free).homeomorph_comp
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb) hF)

theorem isLocalHomeomorph_mapSmooth : IsLocalHomeomorph R.mapSmooth :=
  (R.isCoveringMap_map.restrictPreimage
    {q | L.proj q ∈ irreducibleModuli g n d}).isLocalHomeomorph

instance : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) R.Smooth :=
  R.isLocalHomeomorph_mapSmooth.pullbackChartedSpace

instance : IsManifold (𝓡 (moduliDim g n + 1)) ∞ R.Smooth :=
  R.isLocalHomeomorph_mapSmooth.isManifold_pullbackChartedSpace _ _

theorem isLocalDiffeomorph_mapSmooth :
    IsLocalDiffeomorph (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ R.mapSmooth :=
  R.isLocalHomeomorph_mapSmooth.isLocalDiffeomorph_pullbackChartedSpace _ _

theorem proj_map_eq_iff (p q : R.Total) :
    L.proj (R.map p) = L.proj (R.map q) ↔ ∃ c : Circle, c • p = q := by
  refine ⟨fun h => ?_, fun ⟨c, h⟩ => h ▸ (R.proj_map_smul c p).symm⟩
  obtain ⟨a, ha⟩ := (L.proj_eq_iff _ _).1 h
  obtain ⟨c, rfl⟩ := RootOrbits.exists_zpow_eq k a
  rw [← R.map_smul] at ha
  obtain ⟨b, hb⟩ := R.exists_smul_eq _ _ ha
  exact ⟨b * c, by rw [mul_smul, hb]⟩

theorem contMDiff_rotation :
    ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) (𝓡 (moduliDim g n + 1)) ∞
      fun q : ℝ × R.Smooth => R.rotate q.1 q.2 := by
  have hc : Continuous fun q : ℝ × R.Smooth => R.rotate q.1 q.2 :=
    ((Circle.exp.continuous.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  refine (R.isLocalDiffeomorph_mapSmooth.contMDiff_comp_iff_left hc).1 ?_
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ) ∞
      fun q : ℝ × R.Smooth => (k : ℝ) * q.1 :=
    (contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst
  refine (L.contMDiff_rotation.comp (h1.prodMk
    (R.isLocalDiffeomorph_mapSmooth.contMDiff.comp contMDiff_snd))).congr fun q => ?_
  exact R.mapSmooth_rotate q.1 q.2

/-- The projection to the irreducible locus. -/
def projSmooth (p : R.Smooth) : irreducibleModuli g n d :=
  L.projSmooth (R.mapSmooth p)

theorem mfderiv_projSmooth (p : R.Smooth) (v : TangentSpace (𝓡 (moduliDim g n + 1)) p) :
    letI := (moduliAtlas L.two_le_genus n d).1
    mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) R.projSmooth p v =
      mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) L.projSmooth (R.mapSmooth p)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) R.mapSmooth p v) :=
  letI := (moduliAtlas L.two_le_genus n d).1
  mfderiv_comp_apply p (L.contMDiff_proj.mdifferentiableAt (by simp))
    ((R.isLocalDiffeomorph_mapSmooth p).mdifferentiableAt (by simp)) v

/-- The connection form. -/
def form (p : R.Smooth) : TangentSpace (𝓡 (moduliDim g n + 1)) p →L[ℝ] ℝ :=
  (k : ℝ)⁻¹ • (L.θ (R.mapSmooth p)).comp
    (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) R.mapSmooth p)

theorem form_apply (p : R.Smooth) (v : TangentSpace (𝓡 (moduliDim g n + 1)) p) :
    L.θ (R.mapSmooth p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) R.mapSmooth p v) =
      k * R.form p v :=
  (mul_inv_cancel_left₀ (Int.cast_ne_zero.2 (NeZero.ne k)) _).symm

theorem form_vertical (p : R.Smooth) :
    R.form p (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun t : ℝ => R.rotate t p) 0
      (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) = 1 := by
  refine (descended_velocity R.isLocalDiffeomorph_mapSmooth R.form_apply
    (Int.cast_ne_zero.2 (NeZero.ne k)) (γ' := fun t => L.rotate t (R.mapSmooth p)) ?_
      (fun t => ?_) (Subtype.ext (by simp [rotate]))).symm.trans (L.θ_vertical (R.mapSmooth p))
  · exact (R.contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
      (by simp)
  · rw [R.mapSmooth_rotate, mul_div_cancel₀ _ (Int.cast_ne_zero.2 (NeZero.ne k))]

theorem form_invariant (t : ℝ) (p : R.Smooth) (v : TangentSpace (𝓡 (moduliDim g n + 1)) p) :
    R.form _ (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) (R.rotate t) p v) =
      R.form p v := by
  have h1 := mfderiv_comp_apply (I := 𝓡 (moduliDim g n + 1)) (I' := 𝓡 (moduliDim g n + 1))
    (I'' := 𝓡 (moduliDim g n + 1)) p
    ((R.isLocalDiffeomorph_mapSmooth (R.rotate t p)).mdifferentiableAt (by simp))
    ((R.contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id) :
      ContMDiff _ _ _ (R.rotate t)).mdifferentiableAt (by simp)) v
  have h2 := mfderiv_comp_apply (I := 𝓡 (moduliDim g n + 1)) (I' := 𝓡 (moduliDim g n + 1))
    (I'' := 𝓡 (moduliDim g n + 1)) p
    ((L.contMDiff_rotate (k * t) (R.mapSmooth p)).mdifferentiableAt (by simp))
    ((R.isLocalDiffeomorph_mapSmooth p).mdifferentiableAt (by simp)) v
  have h3 : ∀ F : R.Smooth → L.Smooth, F = L.rotate (k * t) ∘ R.mapSmooth →
      L.θ (F p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) F p v) =
        k * R.form p v := by
    rintro _ rfl
    rw [h2]
    exact (L.θ_invariant _ _ _).trans (R.form_apply p v)
  refine mul_left_cancel₀ (Int.cast_ne_zero.2 (NeZero.ne k) : (k : ℝ) ≠ 0) ?_
  rw [← R.form_apply]
  exact (congrArg (L.θ _) h1.symm).trans (h3 _ (funext (R.mapSmooth_rotate t)))

theorem contMDiff_form (X : Π p : R.Smooth, TangentSpace (𝓡 (moduliDim g n + 1)) p)
    (hX : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)).tangent ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 (moduliDim g n + 1)) R.Smooth))) :
    ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) ∞ fun p => R.form p (X p) := fun p => by
  have hf := R.isLocalDiffeomorph_mapSmooth
  obtain ⟨X', hX', h⟩ := exists_mpullback_eventuallyEq hf p hX
  have h1 : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) ∞
      (fun p => (k : ℝ)⁻¹ * L.θ (R.mapSmooth p) (X' (R.mapSmooth p))) p :=
    (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp p
      (((L.contMDiff_θ X' hX').comp hf.contMDiff) p)
  refine h1.congr_of_eventuallyEq (h.mono fun q hq => ?_)
  refine (congrArg (R.form q) hq.symm).trans ?_
  exact congrArg (fun v => (k : ℝ)⁻¹ * L.θ (R.mapSmooth q) v) ((hf q).mfderiv_mpullback X')

/-- The line bundle whose circle bundle is the root. -/
def toModuliLineBundle : ModuliLineBundle g n d where
  toNeZero := L.toNeZero
  two_le_genus := L.two_le_genus
  Total := R.Total
  topology := inferInstance
  t2 := inferInstance
  compact := inferInstance
  action := inferInstance
  continuousSMul := inferInstance
  proj := L.proj ∘ R.map
  isQuotientMap_proj :=
    L.isQuotientMap_proj.comp (R.isCoveringMap_map.isQuotientMap R.surjective_map)
  proj_eq_iff := R.proj_map_eq_iff
  free := R.free
  chartedBundle := inferInstanceAs (ChartedSpace _ R.Smooth)
  isManifoldBundle := inferInstanceAs (IsManifold _ _ R.Smooth)
  contMDiff_proj :=
    letI := (moduliAtlas L.two_le_genus n d).1
    L.contMDiff_proj.comp R.isLocalDiffeomorph_mapSmooth.contMDiff
  surjective_mfderiv_proj p v := by
    obtain ⟨w, hw⟩ := L.surjective_mfderiv_proj (R.mapSmooth p) v
    obtain ⟨u, rfl⟩ := ((R.isLocalDiffeomorph_mapSmooth p).mfderivToContinuousLinearEquiv
      (by simp)).surjective w
    exact ⟨u, (R.mfderiv_projSmooth p u).trans hw⟩
  contMDiff_rotation := R.contMDiff_rotation
  θ := R.form
  contMDiff_θ := R.contMDiff_form
  θ_vertical := R.form_vertical
  θ_invariant := R.form_invariant
  exists_horizontal_lift γ hγ := by
    obtain ⟨c, hc, h1, h2⟩ := L.exists_horizontal_lift γ hγ
    obtain ⟨p, hp⟩ := R.surjective_map (c 0)
    obtain ⟨C, ⟨-, hC⟩, -⟩ :=
      R.isCoveringMap_map.existsUnique_continuousMap_lifts ⟨c, hc⟩ 0 p hp
    have hC' (t : ℝ) : R.map (C t) = c t := congrFun hC t
    refine ⟨C, C.continuous, fun t => (congrArg L.proj (hC' t)).trans (h1 t), fun t q hq => ?_⟩
    have hqt : ContinuousAt q t := IsInducing.subtypeVal.continuousAt_iff.2
      (C.continuous.continuousAt.congr (hq.mono fun _ => Eq.symm))
    exact isHorizontalAt_of_comp R.isLocalDiffeomorph_mapSmooth R.form_apply
      (Int.cast_ne_zero.2 (NeZero.ne k)) hqt
      (h2 t (R.mapSmooth ∘ q) (hq.mono fun s hs => (congrArg R.map hs).trans (hC' s)))

/-- **The Chern form of a root** of a line bundle. -/
theorem hasChernForm_iff (r : ℝ) :
    L.HasChernForm (k * r) ↔ R.toModuliLineBundle.HasChernForm r := by
  refine hasCurvatureForm_descended_iff R.isLocalDiffeomorph_mapSmooth R.surjective_mapSmooth
    R.form_apply (Int.cast_ne_zero.2 (NeZero.ne k)) L.contMDiff_θ R.contMDiff_form fun p v w => ?_
  let := (moduliAtlas L.two_le_genus n d).1
  exact (mul_assoc _ _ _).trans (congrArg₂
    (fun v w => k * (r * (moduliForm L.two_le_genus n d).1 (R.projSmooth p) v w))
    (R.mfderiv_projSmooth p v).symm (R.mfderiv_projSmooth p w).symm)

end Root

end ModuliLineBundle

end Supplements
