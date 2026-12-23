import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.CylinderCurve
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.DisjointSlope
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Translation
import Canon.Other.Proofs.Lemmas.Skein.Torus.LinearAutomorphism
import Mathlib.Topology.Separation.Lemmas

/-!
# Simple closed curves on the torus are linear up to isotopy

A simple closed curve that is not null-homotopic becomes, after a linear change of coordinates, a
curve of bidegree `(1, 0)`. A smooth curve beside it is carried to the longitude by twists, so by a
diffeomorphism that is linear up to isotopy by Baer's theorem; the curve then misses the longitude.
So every slope is rational, and a band about such a curve is a round band after a homeomorphism.

## Main results

* `Canon.exists_areAmbientIsotopic_torusCurve`: the linear curve.
* `Canon.exists_ofRat_isRepresentedBy`: the rational slope.
* `Canon.exists_homeomorph_band`: the round band.
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff unitInterval

namespace Canon

lemma range_torusCurve_zero_one : range (torusCurve 0 1) = {z : Torus | z.2 = 1} := by
  ext z
  exact ⟨fun ⟨u, hu⟩ => by rw [← hu]; simp [torusCurve],
    fun h => ⟨z.1, Prod.ext (by simp [torusCurve]) (by simpa [torusCurve] using h.symm)⟩⟩

/-- Ambient isotopy is carried by a homeomorphism. -/
lemma AreAmbientIsotopic.image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (h : AreAmbientIsotopic A B) (f : X ≃ₜ Y) :
    AreAmbientIsotopic (f '' A) (f '' B) := by
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨(f.symm.trans k).trans f, ?_, ?_⟩
  · have := ((AreIsotopic.refl f.symm).trans_congr hk).trans_congr (AreIsotopic.refl f)
    rwa [show (f.symm.trans (Homeomorph.refl X)).trans f = Homeomorph.refl Y from
      Homeomorph.ext fun y => f.apply_symm_apply y] at this
  · simp [← image_comp, comp_def]

/-- A smooth regular curve in the cylinder over the torus gives a simple closed curve of the flat
torus. -/
lemma exists_simpleClosedCurve_flatTorus (J : C(Circle, Circle × ℝ))
    (hπ : Injective fun z => torusStripMap 0 1 (J z)) {L : ℝ → ℝ × ℝ} (hL : ContDiff ℝ ∞ L)
    (hd : ∀ t, deriv L t ≠ 0)
    (hJ : ∀ t, J (Circle.exp (2 * π * t)) = (Circle.exp (2 * π * (L t).1), (L t).2)) :
    ∃ γ : SimpleClosedCurve (𝓡 2) (FlatTorus.Space 2),
      circleProdHomeomorph '' γ.range = range fun z => torusStripMap 0 1 (J z) := by
  let P : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p => WithLp.toLp 2 ![p.1, p.2]
        map_add' := fun p q => by ext i; fin_cases i <;> simp
        map_smul' := fun c p => by ext i; fin_cases i <;> simp }
  have hP : ∀ p, P p = WithLp.toLp 2 ![p.1, p.2] := fun p => rfl
  have key : ∀ t, circleProdHomeomorph (FlatTorus.quot (P (L t))) =
      torusStripMap 0 1 (J (Circle.exp (2 * π * t))) := fun t => by
    rw [FlatTorus.circleProdHomeomorph_quot, hJ, torusStripMap_zero_one, hP]
    simp
  have hA : ContDiff ℝ ∞ fun t => P (L t) := P.contDiff.comp hL
  refine ⟨{ toFun := fun t => FlatTorus.quot (P (L t))
            contMDiff_toFun := FlatTorus.contMDiff_quot.comp hA.contMDiff
            periodic := fun t => circleProdHomeomorph.injective (by
              rw [key, key, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring,
                Circle.exp_add_two_pi])
            injective_mod := fun s t h => ?_
            immersion := fun t => ?_ }, ?_⟩
  · have h' := congrArg circleProdHomeomorph h
    rw [key, key] at h'
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hπ h')
    exact ⟨-k, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linear_combination -hk)⟩
  · have h1 : HasDerivAt (fun t => P (L t)) (P (deriv L t)) t :=
      P.hasFDerivAt.comp_hasDerivAt t ((hL.differentiable (by simp)) t).hasDerivAt
    rw [show (fun t => FlatTorus.quot (P (L t))) = FlatTorus.quot ∘ fun t => P (L t) from rfl,
      ((FlatTorus.hasMFDerivAt_quot _).comp t h1.hasFDerivAt.hasMFDerivAt).mfderiv]
    intro h
    refine hd t ?_
    have h' : P (deriv L t) = 0 := by
      change (1 : ℝ) • P (deriv L t) = 0 at h
      rwa [one_smul] at h
    rw [hP] at h'
    exact Prod.ext (by simpa using congrArg (· 0) h') (by simpa using congrArg (· 1) h')
  · rw [SimpleClosedCurve.range, ← range_comp]
    ext y
    refine ⟨fun ⟨t, ht⟩ => ⟨_, (key t).symm.trans ht⟩, ?_⟩
    rintro ⟨z, rfl⟩
    obtain ⟨r, rfl⟩ := Circle.exp_surjective z
    exact ⟨r / (2 * π), (key _).trans (by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'])⟩

/-- The composite of two linear maps of the torus. -/
lemma torusMatrixMap_comp (a b c d a' b' c' d' : ℤ) :
    (torusMatrixMap a b c d).comp (torusMatrixMap a' b' c' d') =
      torusMatrixMap (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') :=
  ContinuousMap.ext fun x => Prod.ext
    (show (x.1 ^ a' * x.2 ^ b') ^ a * (x.1 ^ c' * x.2 ^ d') ^ b = _ by
      simp only [mul_zpow, ← zpow_mul]; rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
      simp [torusMatrixMap, torusCharacter, mul_comm])
    (show (x.1 ^ a' * x.2 ^ b') ^ c * (x.1 ^ c' * x.2 ^ d') ^ d = _ by
      simp only [mul_zpow, ← zpow_mul]; rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
      simp [torusMatrixMap, torusCharacter, mul_comm])

/-- The triangular linear homeomorphism `(z, w) ↦ (z ^ a * w ^ b, w ^ d)` for units `a`, `d`. -/
def torusTriangular (a b d : ℤ) (ha : a * a = 1) (hd : d * d = 1) : Torus ≃ₜ Torus where
  toFun := Skein.Torus.linearMap a b 0 d
  invFun := Skein.Torus.linearMap a (-(a * b * d)) 0 d
  left_inv z := by
    simp only [Skein.Torus.linearMap, zpow_zero, one_mul, mul_zpow, ← zpow_mul, hd, zpow_one,
      ha, mul_assoc, ← zpow_add]
    rw [show b * a + d * -(a * (b * d)) = 0 by linear_combination -(a * b) * hd, zpow_zero,
      mul_one]
  right_inv z := by
    simp only [Skein.Torus.linearMap, zpow_zero, one_mul, mul_zpow, ← zpow_mul, hd, zpow_one,
      ha, mul_assoc, ← zpow_add]
    rw [show -(a * (b * d)) * a + d * b = 0 by linear_combination -(b * d) * ha, zpow_zero,
      mul_one]
  continuous_toFun := Skein.Torus.contMDiff_linearMap.continuous
  continuous_invFun := Skein.Torus.contMDiff_linearMap.continuous

/-- A smooth curve of bidegree `(1, 0)` is isotopic to the longitude. -/
theorem areAmbientIsotopic_longitude_of_smooth (J : C(Circle, Circle × ℝ))
    (hπ : Injective fun z => torusStripMap 0 1 (J z)) {θ : C(Circle, ℝ)}
    (hθ : ∀ z, (J z).1 = Circle.exp (θ z) * z) {L : ℝ → ℝ × ℝ} (hL : ContDiff ℝ ∞ L)
    (hd : ∀ t, deriv L t ≠ 0)
    (hJ : ∀ t, J (Circle.exp (2 * π * t)) = (Circle.exp (2 * π * (L t).1), (L t).2)) :
    AreAmbientIsotopic (range fun z => torusStripMap 0 1 (J z)) (range (torusCurve 0 1)) := by
  let J₀ : C(Circle, Circle × ℝ) := ⟨fun z => (z, 0), by fun_prop⟩
  have hπ₀ : Injective fun z => torusStripMap 0 1 (J₀ z) := fun a b h =>
    (torusStripMap_zero_one_eq_iff.1 h).1
  have hlong : (range fun z => torusStripMap 0 1 (J₀ z)) = range (torusCurve 0 1) :=
    congrArg range (funext fun z => torusStripMap_zero z)
  obtain ⟨γ, hγ⟩ := exists_simpleClosedCurve_flatTorus J hπ hL hd hJ
  obtain ⟨γ₀, hγ₀⟩ := exists_simpleClosedCurve_flatTorus J₀ hπ₀ (L := fun t => (t, 0))
    (contDiff_id.prodMk contDiff_const)
    (fun t => by
      have h : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
      rw [h.deriv]; simp)
    fun t => rfl
  set fs := circleProdHomeomorph
  have hcut : ∀ (δ : SimpleClosedCurve (𝓡 2) (FlatTorus.Space 2)) (K : C(Circle, Circle × ℝ))
      (η : C(Circle, ℝ)), (Injective fun z => torusStripMap 0 1 (K z)) →
      (∀ z, (K z).1 = Circle.exp (η z) * z) →
      fs '' δ.range = (range fun z => torusStripMap 0 1 (K z)) →
      IsCutSystem fun _ : Fin 1 => δ := by
    intro δ K η hK hKη hδ
    refine ⟨Subsingleton.pairwise, ?_⟩
    rw [iUnion_const, show δ.rangeᶜ = fs ⁻¹' (range fun z => torusStripMap 0 1 (K z))ᶜ by
      rw [← hδ, ← image_compl_eq fs.bijective, fs.preimage_image]]
    exact fs.isConnected_preimage.2 (isConnected_compl_range_torusStripMap K hK one_ne_zero
      (θ := η) (by simpa using hKη))
  obtain ⟨T, hT, hTγ⟩ := exists_isTwistGenerated_image_eq FlatTorus.orientedTorus.orientation
    (hcut γ J θ hπ hθ hγ) (hcut γ₀ J₀ 0 hπ₀ (fun z => by simp [J₀]) hγ₀)
  obtain ⟨S, hS, hl, hr⟩ := hT.exists_inverse
  let Φ : Torus ≃ₜ Torus := (fs.symm.trans
    { toFun := T, invFun := S, left_inv := hl, right_inv := hr
      continuous_toFun := hT.contMDiff.continuous
      continuous_invFun := hS.contMDiff.continuous }).trans fs
  have hΦs : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ Φ :=
    FlatTorus.torusDiffeomorph.contMDiff.comp
      (hT.contMDiff.comp FlatTorus.torusDiffeomorph.symm.contMDiff)
  have hΦs' : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ Φ.symm :=
    FlatTorus.torusDiffeomorph.contMDiff.comp
      (hS.contMDiff.comp FlatTorus.torusDiffeomorph.symm.contMDiff)
  have hΦ : Φ '' range (torusCurve 0 1) = range fun z => torusStripMap 0 1 (J z) := by
    rw [← hlong, ← hγ₀, ← hγ, ← hTγ 0, ← image_comp, ← image_comp]
    exact image_congr fun x _ => by simp [Φ]
  -- the matrix of the map
  obtain ⟨a, b, c, d, hM⟩ := exists_homotopic_torusMatrixMap (Φ : C(Torus, Torus))
  obtain ⟨a', b', c', d', hM'⟩ := exists_homotopic_torusMatrixMap (Φ.symm : C(Torus, Torus))
  have hmul : (torusMatrixMap (a * a' + b * c') (a * b' + b * d') (c * a' + d * c')
      (c * b' + d * d')).Homotopic (ContinuousMap.id Torus) := by
    rw [← torusMatrixMap_comp]
    refine (hM.comp hM').symm.trans ?_
    rw [show (Φ : C(Torus, Torus)).comp (Φ.symm : C(Torus, Torus)) = ContinuousMap.id Torus from
      ContinuousMap.ext Φ.apply_symm_apply]
  have e₁ := torusCharacter_inj (a := a * a' + b * c') (b := a * b' + b * d') (a' := 1) (b' := 0)
    (by
    convert (ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hmul using 1 <;>
      ext1 z <;> simp [torusMatrixMap, torusCharacter])
  have e₂ := torusCharacter_inj (a := c * a' + d * c') (b := c * b' + d * d') (a' := 0) (b' := 1)
    (by
    convert (ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hmul using 1 <;>
      ext1 z <;> simp [torusMatrixMap, torusCharacter])
  have hc : c = 0 := by
    have hemb : IsEmbedding fun z => torusStripMap 0 1 (J z) :=
      ((continuous_torusStripMap.comp J.continuous).isClosedEmbedding hπ).isEmbedding
    let ν : C(Circle, Circle) := ⟨fun z => hemb.toHomeomorph.symm ⟨Φ (torusCurve 0 1 z),
      hΦ ▸ mem_image_of_mem Φ (mem_range_self z)⟩, by fun_prop⟩
    have hν : ∀ z, Φ (torusCurve 0 1 z) = torusStripMap 0 1 (J (ν z)) := fun z =>
      (congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨Φ (torusCurve 0 1 z),
        hΦ ▸ mem_image_of_mem Φ (mem_range_self z)⟩)).symm
    refine Circle.eq_zero_of_nullhomotopic_zpow (n := c)
      (f := ⟨fun z => z ^ c, by fun_prop⟩) (fun _ => rfl) ⟨1, ?_⟩
    have h1 := (((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hM).comp
      (ContinuousMap.Homotopic.refl (torusCurve 0 1))).symm
    convert h1.trans (show ContinuousMap.Homotopic _ (ContinuousMap.const Circle 1) from
      ⟨⟨⟨fun p => Circle.exp ((1 - (p.1 : ℝ)) * (2 * π * (J (ν p.2)).2)), by fun_prop⟩,
        fun z => ?_, fun z => ?_⟩⟩) using 1
    · ext1 z
      simp [torusMatrixMap, torusCharacter, torusCurve]
    · simp [hν, torusStripMap_zero_one]
    · simp
  subst hc
  simp only [zero_mul, zero_add] at e₂
  have hdd : d * d = 1 := by
    rcases Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one _ e₂.2) with rfl | rfl <;> norm_num
  have haa : a * a = 1 := by
    have hc' : c' = 0 := (mul_eq_zero.1 e₂.1).resolve_left fun h => by simp [h] at hdd
    have h := e₁.1
    rw [hc', mul_zero, add_zero] at h
    rcases Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one _ h) with rfl | rfl <;> norm_num
  -- the map is isotopic to that matrix
  set M := torusTriangular a b d haa hdd with hMdef
  have hg : AreIsotopic (Homeomorph.refl Torus) (Φ.trans M.symm) := by
    refine areIsotopic_refl_of_homotopic_id _ (Skein.Torus.contMDiff_linearMap.comp hΦs)
      (hΦs'.comp Skein.Torus.contMDiff_linearMap) ?_
    have := (ContinuousMap.Homotopic.refl (M.symm : C(Torus, Torus))).comp hM
    convert this using 1
    · rfl
    · exact ContinuousMap.ext fun x => (M.symm_apply_apply x).symm
  have hΦM : AreIsotopic Φ M := by
    have := hg.trans_congr (AreIsotopic.refl M)
    rw [show (Φ.trans M.symm).trans M = Φ from Homeomorph.ext fun x => M.apply_symm_apply _] at this
    exact this.symm
  refine ⟨Φ.symm.trans M, ?_, ?_⟩
  · have := (AreIsotopic.refl Φ.symm).trans_congr hΦM
    rwa [show Φ.symm.trans Φ = Homeomorph.refl Torus from
      Homeomorph.ext fun x => Φ.apply_symm_apply x] at this
  · rw [← hΦ, show ⇑(Φ.symm.trans M) = M ∘ Φ.symm from rfl, image_comp, ← image_comp Φ.symm Φ,
      Φ.symm_comp_self, image_id,
      range_torusCurve_zero_one]
    refine Subset.antisymm ?_ fun z hz => ⟨M.symm z, ?_, M.apply_symm_apply z⟩
    · rintro _ ⟨z, hz, rfl⟩
      show z.1 ^ (0 : ℤ) * z.2 ^ d = 1
      simp [show z.2 = 1 from hz]
    · show z.1 ^ (0 : ℤ) * z.2 ^ d = 1
      simp [show z.2 = 1 from hz]

/-- A curve of bidegree `(n, 0)` with `n ≠ 0` is isotopic to the longitude, and `n` is a unit. -/
theorem areAmbientIsotopic_longitude (c : C(Circle, Torus)) (hc : Injective c)
    {θ₁ θ₂ : C(Circle, ℝ)} {n : ℤ} (hn : n ≠ 0) (h₁ : ∀ z, (c z).1 = Circle.exp (θ₁ z) * z ^ n)
    (h₂ : ∀ z, (c z).2 = Circle.exp (θ₂ z)) :
    (n = 1 ∨ n = -1) ∧ AreAmbientIsotopic (range c) (range (torusCurve 0 1)) := by
  let J : C(Circle, Circle × ℝ) := ⟨fun z => ((c z).1, θ₂ z / (2 * π)), by fun_prop⟩
  have hJ : ∀ z, torusStripMap 0 1 (J z) = c z := fun z => by
    rw [torusStripMap_zero_one]
    exact Prod.ext rfl (by
      show Circle.exp (2 * π * (θ₂ z / (2 * π))) = _
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', h₂])
  have hπ : Injective fun z => torusStripMap 0 1 (J z) := fun a b h => hc (by simpa [hJ] using h)
  refine ⟨eq_one_or_of_injective_cylinder J
    (fun a b h => hπ (congrArg (torusStripMap 0 1) h)) hn h₁, ?_⟩
  obtain ⟨J', θ', L, hπ', hdis, hθ', hL, hd, hJ'⟩ := exists_smooth_parallel J hπ hn h₁
  obtain ⟨k, hk, hkJ⟩ := areAmbientIsotopic_longitude_of_smooth J' hπ' hθ' hL hd hJ'
  refine AreAmbientIsotopic.trans ⟨k, hk, rfl⟩
    (areAmbientIsotopic_torusCurve_of_disjoint isCoprime_one_right one_pos ?_ ?_)
  · refine ⟨(k : C(Torus, Torus)).comp c, k.isEmbedding.comp (c.continuous.isClosedEmbedding
      hc).isEmbedding, range_comp k c, fun h0 => ?_⟩
    have h0' : c.Nullhomotopic := by
      convert h0.comp_right (k.symm : C(Torus, Torus)) using 1
      exact ContinuousMap.ext fun u => (k.symm_apply_apply (c u)).symm
    obtain ⟨y, hy⟩ := h0'.comp_right ContinuousMap.fst
    have hf : (ContinuousMap.fst.comp c).Homotopic ⟨fun z => z ^ n, by fun_prop⟩ :=
      homotopic_zpow_of_eq_exp_mul h₁
    exact hn (Circle.eq_zero_of_nullhomotopic_zpow (fun _ => rfl) ⟨y, hf.symm.trans hy⟩)
  · rw [← hkJ, disjoint_image_iff k.injective, disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hdis w z (hw.trans (hJ z).symm)

/-- The linear change of coordinates that makes a linear curve the longitude. -/
lemma linearGluing_image_range_torusCurve {p q α β : ℤ} (h : α * q + p * β = 1) :
    linearGluing q β α p h '' range (torusCurve p q) = range (torusCurve 0 1) := by
  rw [← range_comp]
  exact congrArg range (funext fun z => Prod.ext
    (by
      show (z ^ q) ^ α * (z ^ p) ^ β = z ^ (1 : ℤ)
      rw [← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 1
      linear_combination h)
    (by
      show (z ^ q) ^ (-p) * (z ^ p) ^ q = z ^ (0 : ℤ)
      rw [← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 1
      ring))

/-- **Simple closed curves on the torus**: one that is not null-homotopic is isotopic to a linear
one. -/
theorem exists_areAmbientIsotopic_torusCurve {C : Set Torus}
    (hC : IsNontrivialSimpleClosedCurve C) :
    ∃ p q : ℤ, IsCoprime p q ∧ AreAmbientIsotopic C (range (torusCurve p q)) := by
  obtain ⟨c, hc, rfl, hnull⟩ := hC
  obtain ⟨θ₁, Q, hQ⟩ := exists_eq_exp_mul_zpow (ContinuousMap.fst.comp c)
  obtain ⟨θ₂, P, hP⟩ := exists_eq_exp_mul_zpow (ContinuousMap.snd.comp c)
  have hpq : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra! h
    obtain ⟨rfl, rfl⟩ := h
    refine hnull ⟨1, ⟨⟨⟨fun x => (Circle.exp ((1 - (x.1 : ℝ)) * θ₁ x.2),
      Circle.exp ((1 - (x.1 : ℝ)) * θ₂ x.2)), by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩⟩
    · have h1 := hQ z
      have h2 := hP z
      simp only [ContinuousMap.comp_apply, ContinuousMap.fst_apply, zpow_zero, mul_one] at h1
      simp only [ContinuousMap.comp_apply, ContinuousMap.snd_apply, zpow_zero, mul_one] at h2
      simp [← h1, ← h2]
    · simp [Prod.ext_iff]
  have hg : 0 < Int.gcd P Q := Int.gcd_pos_iff.2 hpq
  obtain ⟨g, p, q, hg0, hcop, rfl, rfl⟩ := Int.exists_gcd_one' hg
  obtain ⟨β, α, hαβ⟩ := (Int.isCoprime_iff_gcd_eq_one.2 hcop : IsCoprime p q)
  set M := linearGluing q β α p (by linear_combination hαβ)
  have hM : M '' range (torusCurve p q) = range (torusCurve 0 1) :=
    linearGluing_image_range_torusCurve _
  obtain ⟨-, hiso⟩ := areAmbientIsotopic_longitude ((M : C(Torus, Torus)).comp c)
    (M.injective.comp hc.injective)
    (θ₁ := ⟨fun z => α * θ₁ z + β * θ₂ z, by fun_prop⟩)
    (θ₂ := ⟨fun z => -p * θ₁ z + q * θ₂ z, by fun_prop⟩) (n := g) (by exact_mod_cast hg0.ne')
    (fun z => by
      show (c z).1 ^ α * (c z).2 ^ β = _
      rw [show (c z).1 = _ from hQ z, show (c z).2 = _ from hP z, mul_zpow, mul_zpow,
        ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
        ← Circle.exp_add, ← zpow_add]
      congr 2
      · simp [zsmul_eq_mul]
      · linear_combination (g : ℤ) * hαβ)
    (fun z => by
      show (c z).1 ^ (-p) * (c z).2 ^ q = _
      rw [show (c z).1 = _ from hQ z, show (c z).2 = _ from hP z, mul_zpow, mul_zpow,
        ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
        ← Circle.exp_add, ← zpow_add, show q * g * -p + p * g * q = 0 by ring, zpow_zero, mul_one]
      congr 1
      simp [zsmul_eq_mul])
  refine ⟨p, q, Int.isCoprime_iff_gcd_eq_one.2 hcop, ?_⟩
  have h := hiso.image_homeomorph M.symm
  rwa [← hM, show range ((M : C(Torus, Torus)).comp c) = M '' range c from range_comp M c,
    ← image_comp, ← image_comp, M.symm_comp_self, image_id, image_id] at h

/-- Every simple closed curve on the torus that is not null-homotopic has a rational slope. -/
theorem exists_ofRat_isRepresentedBy {C : Set Torus} (hC : IsNontrivialSimpleClosedCurve C) :
    ∃ r : OnePoint ℚ, (Slope.ofRat r).IsRepresentedBy C := by
  obtain ⟨p, q, h, hiso⟩ := exists_areAmbientIsotopic_torusCurve hC
  have hCpq : (Slope.ofCoprime p q h).IsRepresentedBy C := ⟨hC, Quotient.sound hiso⟩
  suffices ∃ r, Slope.ofRat r = Slope.ofCoprime p q h from
    this.imp fun r hr => by rw [hr]; exact hCpq
  suffices q = 0 ∨ ∃ r : ℚ, r.num = p ∧ (r.den : ℤ) = q ∨ r.num = -p ∧ (r.den : ℤ) = -q by
    rcases this with rfl | ⟨r, hr⟩
    · refine ⟨OnePoint.infty, ?_⟩
      show Slope.ofCoprime 1 0 isCoprime_one_left = _
      refine (Slope.ofCoprime_eq_iff _ h).2 ?_
      rcases Int.isUnit_eq_one_or (isCoprime_zero_right.1 h) with rfl | rfl <;> simp
    · refine ⟨(r : OnePoint ℚ), ?_⟩
      show Slope.ofCoprime r.num r.den (Rat.isCoprime_num_den r) = _
      exact (Slope.ofCoprime_eq_iff _ h).2 hr
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · refine .inr ⟨((-p : ℤ) : ℚ) / ((-q : ℤ) : ℚ), .inr ⟨?_, ?_⟩⟩
    · exact Rat.num_div_eq_of_coprime (by omega) (Int.isCoprime_iff_nat_coprime.1 h.neg_neg)
    · exact Rat.den_div_eq_of_coprime (by omega) (Int.isCoprime_iff_nat_coprime.1 h.neg_neg)
  · exact .inl rfl
  · exact .inr ⟨(p : ℚ) / q, .inl
      ⟨Rat.num_div_eq_of_coprime hq (Int.isCoprime_iff_nat_coprime.1 h),
        Rat.den_div_eq_of_coprime hq (Int.isCoprime_iff_nat_coprime.1 h)⟩⟩

/-- A connected family of `n` equidistant level circles of the torus is the longitude alone. -/
lemma eq_one_and_eq_range_of_isPreconnected {S : Set Torus} (hS : IsPreconnected S) {n : ℕ}
    (hn : 0 < n) (h : S = {z | ∃ u v : ℝ, z = (Circle.exp u, Circle.exp v) ∧
      ∃ k : ℤ, v - 0 = k * (2 * π / n)}) :
    n = 1 ∧ S = range (torusCurve 0 1) := by
  have hmem : ∀ w (k : ℤ), (w, Circle.exp (k * (2 * π / n))) ∈ S := fun w k => by
    obtain ⟨u, rfl⟩ := Circle.exp_surjective w
    exact h.superset ⟨u, _, rfl, k, sub_zero _⟩
  have hval : Prod.snd '' S ⊆ range fun k : ℤ => Circle.exp (k * (2 * π / n)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, v, rfl, k, hk⟩ := h.subset hz
    exact ⟨k, by show Circle.exp _ = Circle.exp v; rw [← hk, sub_zero]⟩
  have hsub : (Prod.snd '' S).Subsingleton :=
    Set.Countable.isTotallyDisconnected (countable_range _) _ hval
      (hS.image _ continuous_snd.continuousOn)
  have hone : ∀ k : ℤ, Circle.exp (k * (2 * π / n)) = 1 := fun k =>
    (hsub ⟨_, hmem 1 k, rfl⟩ ⟨_, hmem 1 0, rfl⟩).trans (by simp)
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (hone 1)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast at hm
    field_simp at hm
    have hmn : (m : ℤ) * n = 1 := by exact_mod_cast (show (m : ℝ) * n = 1 by linarith)
    exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by exact_mod_cast Dvd.intro_left m hmn))
  · rw [range_torusCurve_zero_one]
    ext ⟨w, x⟩
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨u, v, he, k, hk⟩ := h.subset hx
      rw [sub_zero] at hk
      exact (congrArg Prod.snd he).trans (by rw [hk, hone])
    · obtain rfl : x = 1 := hx
      simpa [hone] using hmem w 0

/-- **The round band**: a band about a curve that is not null-homotopic is carried by a
homeomorphism of the torus to the vertical band about the longitude. -/
theorem exists_homeomorph_band {e : Circle × Ioo (-1 : ℝ) 1 → Torus} (he : IsOpenEmbedding e)
    {δ : C(Circle, Torus)} (hδ : ∀ z, δ z = e (z, ⟨0, by norm_num⟩)) (hn : ¬ δ.Nullhomotopic)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ∃ (ψ : Torus ≃ₜ Torus) (θ : Circle ≃ₜ Circle), ∀ (z : Circle) (t : Ioo (-1 : ℝ) 1),
      |(t : ℝ)| ≤ a → ψ (e (θ z, t)) = (z, Circle.exp (2 * π * t)) := by
  have hδi : Injective δ := fun x y h => congrArg Prod.fst (he.injective (by
    rw [← hδ, ← hδ, h] : e (x, ⟨0, _⟩) = e (y, ⟨0, _⟩)))
  have hC : IsNontrivialSimpleClosedCurve (range δ) :=
    ⟨δ, (δ.continuous.isClosedEmbedding hδi).isEmbedding, rfl, hn⟩
  -- linear coordinates in which the core is the longitude
  obtain ⟨p, q, ⟨β, α, hαβ⟩, k, -, hk⟩ := exists_areAmbientIsotopic_torusCurve hC
  set M := linearGluing q β α p (by linear_combination hαβ)
  set φ := k.trans M
  have hφ : φ '' range δ = range (torusCurve 0 1) := by
    rw [show ⇑φ = M ∘ k from rfl, image_comp, hk, linearGluing_image_range_torusCurve]
  set B := range (torusCurve 0 1) with hB
  let c : C(Circle, Torus) := (φ : C(Torus, Torus)).comp δ
  have hcr : range c = B := (range_comp φ δ).trans hφ
  have hce : IsEmbedding c := φ.isEmbedding.comp (δ.continuous.isClosedEmbedding hδi).isEmbedding
  let κ : Circle ≃ₜ B := hce.toHomeomorph.trans (Homeomorph.setCongr hcr)
  let e' : B × Ioo (-1 : ℝ) 1 → Torus := fun x => φ (e (κ.symm x.1, x.2))
  have he' : IsOpenEmbedding e' :=
    φ.isOpenEmbedding.comp (he.comp ((κ.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding))
  have he'0 : ∀ b, e' (b, ⟨0, by norm_num⟩) = b := fun b => by
    show φ (e (κ.symm b, _)) = b
    rw [← hδ]
    exact congrArg Subtype.val (κ.apply_symm_apply b)
  have hBconn : IsPreconnected B := isPreconnected_range (torusCurve 0 1).continuous
  have hslope : ∀ x ∈ B, (Slope.ofRat ((0 : ℚ) : OnePoint ℚ)).IsRepresentedBy
      (connectedComponentIn B x) := fun x hx => by
    rw [hBconn.connectedComponentIn hx]
    exact ⟨isNontrivialSimpleClosedCurve_range_torusCurve isCoprime_one_right, rfl⟩
  obtain ⟨n, hn0, -, ε, hε, hε1, ψ, -, hψB, hψe⟩ := exists_torus_straightening
    (isCompact_range (torusCurve 0 1).continuous) (range_nonempty _) he' he'0 hslope
    (β := fun _ => 0) continuous_const (fun u => by simp) ha ha'
  obtain ⟨rfl, hψB'⟩ := eq_one_and_eq_range_of_isPreconnected
    (hBconn.image _ ψ.continuous.continuousOn) hn0 hψB
  have hψ2 : ∀ b : B, (ψ b).2 = 1 := fun b => by
    simpa [range_torusCurve_zero_one] using hψB'.subset (mem_image_of_mem ψ b.2)
  -- the angle along the core
  let q' : Circle → Circle := fun z => (ψ (κ z)).1
  have hq : Bijective q' := by
    refine ⟨fun x y h => κ.injective (Subtype.ext (ψ.injective
      (Prod.ext h ((hψ2 _).trans (hψ2 _).symm)))), fun w => ?_⟩
    obtain ⟨x, hx, hxe⟩ := hψB'.superset
      (show ((w, 1) : Torus) ∈ range (torusCurve 0 1) from range_torusCurve_zero_one ▸ rfl)
    exact ⟨κ.symm ⟨x, hx⟩, by simp [q', hxe]⟩
  let χ : Circle ≃ₜ Circle :=
    (by fun_prop : Continuous q').homeoOfEquivCompactToT2 (f := Equiv.ofBijective q' hq)
  -- the collar keeps one direction
  have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.1 hBconn
  set b₀ : B := ⟨torusCurve 0 1 1, mem_range_self _⟩
  obtain ⟨sg, hsg, hsg'⟩ : ∃ sg : ℤ, sg * sg = 1 ∧ (sg : ℝ) = ε b₀ := by
    rcases hε1 b₀ with h | h
    · exact ⟨1, rfl, by simp [h]⟩
    · exact ⟨-1, rfl, by simp [h]⟩
  refine ⟨(φ.trans ψ).trans (torusTriangular 1 0 sg rfl hsg), χ.symm, fun z t ht => ?_⟩
  have h := hψe (κ (χ.symm z)) t ht
  simp only [e', κ.symm_apply_apply, hψ2, one_mul] at h
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, h]
  have hz : (ψ (κ (χ.symm z))).1 = z := χ.apply_symm_apply z
  rw [hz, hε.apply_eq_of_preconnectedSpace _ b₀, ← hsg', Nat.cast_one, div_one]
  show (z ^ (1 : ℤ) * _ ^ (0 : ℤ), z ^ (0 : ℤ) * _ ^ sg) = _
  rw [zpow_one, zpow_zero, mul_one, zpow_zero, one_mul, ← Circle.exp_zsmul, zsmul_eq_mul]
  congr 2
  have hsg2 : (sg : ℝ) * sg = 1 := by exact_mod_cast hsg
  linear_combination 2 * π * (t : ℝ) * hsg2

end Canon
