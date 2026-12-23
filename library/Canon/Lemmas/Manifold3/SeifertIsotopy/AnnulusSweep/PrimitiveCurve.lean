/-
A curve of a surface of genus two that is a power of a primitive in a free quotient.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.CurveOff
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelCurves

/-!
# The collar of a power of a primitive

An embedded circle of an oriented surface is the middle of a collar that is, up to a homeomorphism
of the annulus, a smooth band holding the circle between the heights `0` and `2`. If the circle
lies on a surface of genus two and goes to a power, not zero, of a member of a basis of a free
group of rank two, then its complement is path connected and the two parallels in the collar take
values that agree up to sign in every homomorphism of the group of the complement to the integers:
each is a rim of the band, and the rims differ by a commutator.

## Main results

* `Manifold3.SeifertIsotopy.exists_collar_band`
* `Manifold3.SeifertIsotopy.exists_collar_of_power`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Topology Surface FundamentalGroup
open DefectTQFT.AGS (outsideBand annulusMap_mem_outsideBand)
open Surface.FiniteOrderSimple (annulusMap levelCircle)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The affine map of the line that takes `(0, 2)` onto `(-R, R)`. -/
def heightScale (R : ℝ) (hR : R ≠ 0) : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toFun s := R * (s - 1)
  invFun s := s / R + 1
  left_inv s := by field_simp; ring
  right_inv s := by field_simp; ring
  contMDiff_toFun := (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => R * (s - 1)).contMDiff
  contMDiff_invFun := (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => s / R + 1).contMDiff

/-- A loop homotopic to another or to its reverse represents it up to sign. -/
theorem exists_zpow_representsLoop {X : Type*} [TopologicalSpace X] {γ γ' : C(Circle, X)}
    (h : γ.Homotopic γ' ∨ γ.Homotopic (γ'.comp Circle.invMap)) {x : X}
    {g : FundamentalGroup X x} (hg : RepresentsLoop g γ) :
    ∃ δ : ℤˣ, RepresentsLoop (g ^ (δ : ℤ)) γ' := by
  rcases h with h | h
  · exact ⟨1, by simpa using hg.of_homotopic h⟩
  · refine ⟨-1, ?_⟩
    rw [Units.val_neg, Units.val_one, zpow_neg_one]
    refine RepresentsLoop.inv (γ := γ'.comp Circle.invMap) (hg.of_homotopic h) fun z => ?_
    show γ' z = γ' (z⁻¹)⁻¹
    rw [inv_inv]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [BoundarylessManifold (𝓡∂ 2) M]

/-- **A collar that is a band.** An embedded circle is the middle of a collar that is a smooth
band in other coordinates and lies between the heights `0` and `2` of it. -/
theorem exists_collar_band (o : Manifold.Orientation (𝓡∂ 2) M) {c : C(Circle, M)}
    (hc : IsEmbedding c) :
    ∃ (U : TopologicalSpace.Opens M) (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U)
      (b : Circle × ℝ → M) (e : Circle × ℝ ≃ₜ Circle × ℝ), IsOpenEmbedding b ∧
        (∀ z, b (z, 0) = c z) ∧ (∀ q, annulusMap Ψ (e q) = b q) ∧
          ∀ z, (e (z, 0)).2 ∈ Ioo (0 : ℝ) 2 := by
  obtain ⟨b, hb, hb0⟩ := FiniteOrderSimple.exists_collar o hc
  obtain ⟨U, Ψ₀, e₀, he₀⟩ := FiniteOrderSimple.exists_smooth_annulus_of_isOpenEmbedding o hb
  obtain ⟨C, hC⟩ := (isCompact_range (e₀.continuous.comp
    (by fun_prop : Continuous fun z : Circle => (z, (0 : ℝ))))).exists_bound_of_continuousOn
    continuous_snd.continuousOn
  set R := max C 0 + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  let A := (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (heightScale R hR.ne')
  refine ⟨U, A.trans Ψ₀, b, e₀.trans A.toHomeomorph.symm, hb, hb0, fun q => ?_, fun z => ?_⟩
  · show (Ψ₀ (A (A.symm (e₀ q))) : M) = b q
    rw [A.apply_symm_apply, he₀]
  · show (e₀ (z, 0)).2 / R + 1 ∈ Ioo (0 : ℝ) 2
    obtain ⟨h1, h2⟩ := abs_le.1
      (show |(e₀ (z, 0)).2| ≤ C from (Real.norm_eq_abs _).symm.trans_le (hC _ ⟨z, rfl⟩))
    have hCR : C < R := (le_max_left C 0).trans_lt (lt_add_one _)
    exact ⟨by linarith [(lt_div_iff₀ hR).2 (show -1 * R < (e₀ (z, 0)).2 by linarith)],
      by linarith [(div_lt_one hR).2 (show (e₀ (z, 0)).2 < R by linarith)]⟩

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] [BoundarylessManifold (𝓡∂ 2) M] in
/-- The middle of such a collar runs once along the core, up to direction. -/
theorem homotopic_coreMap_or_inv {U : TopologicalSpace.Opens M}
    {Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U} (e : Circle × ℝ ≃ₜ Circle × ℝ)
    {c : C(Circle, M)} (he : ∀ z, annulusMap Ψ (e (z, 0)) = c z) :
    c.Homotopic (coreMap Ψ) ∨ c.Homotopic ((coreMap Ψ).comp Circle.invMap) := by
  let i : C(Circle × ℝ, M) :=
    ⟨annulusMap Ψ, (FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ).continuous⟩
  have hc : c = i.comp ((e : C(Circle × ℝ, Circle × ℝ)).comp (levelCircle 0)) :=
    ContinuousMap.ext fun z => (he z).symm
  rw [hc]
  exact (FiniteOrderSimple.homotopic_levelCircle_or_inv e).imp
    (fun h => (ContinuousMap.Homotopic.refl i).comp h)
    fun h => (ContinuousMap.Homotopic.refl i).comp h

/-- **The collar of a power of a primitive.** The complement of the curve is path connected, and
every homomorphism of its group to the integers takes the two parallels in the collar to equal or
opposite values. -/
theorem exists_collar_of_power {S : Type} [TopologicalSpace S] (hS : IsOfType S 2 0 0)
    (c : C(Circle, S)) (hc : Injective c) {x : S}
    (φ : FundamentalGroup S x →* FreeGroup (Fin 2)) {g : FundamentalGroup S x}
    (hg : RepresentsLoop g c) {k : ℤ} (hk : k ≠ 0) (hφ : φ g = .of 0 ^ k) :
    IsPathConnected (range c)ᶜ ∧ ∃ b : Circle × ℝ → S, IsOpenEmbedding b ∧
      (∀ z, b (z, 0) = c z) ∧
      ∀ p m : C(Circle, ↥(range c)ᶜ), (∀ z, (p z : S) = b (z, 1)) →
        (∀ z, (m z : S) = b (z, -1)) →
        ∀ {y} (w : FundamentalGroup ↥(range c)ᶜ y →* Multiplicative ℤ) {gp gm},
          RepresentsLoop gp p → RepresentsLoop gm m → w gp = w gm ∨ w gp = (w gm)⁻¹ := by
  obtain ⟨M, _, _, _, _, _, _, _, o, hM, ⟨e⟩⟩ := exists_smooth_genus_two hS
  let f : C(S, M) := e
  obtain ⟨U, Ψ, b, ε, hb, hb0, hbε, hmid⟩ := exists_collar_band o (c := f.comp c)
    ((f.comp c).continuous.isClosedEmbedding (e.injective.comp hc)).isEmbedding
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  -- the core does not separate
  obtain ⟨δ, q, hq⟩ := exists_zpow_representsLoop
    (homotopic_coreMap_or_inv ε fun z => (hbε _).trans (hb0 z)) (hg.map f)
  let E : FundamentalGroup S x ≃* FundamentalGroup M (f x) :=
    MulEquiv.ofBijective _ (map_homeomorph_bijective e x)
  let φ' : FundamentalGroup M (coreMap Ψ 1) →* FreeGroup (Fin 2) :=
    (φ.comp E.symm.toMonoidHom).comp (fundamentalGroupMulEquivOfPath q).symm.toMonoidHom
  have hφ' : φ' (circleClass (coreMap Ψ)) = .of 0 ^ (k * δ) := by
    show φ (E.symm ((fundamentalGroupMulEquivOfPath q).symm _)) = _
    rw [show circleClass (coreMap Ψ) = _ from hq.symm, MulEquiv.symm_apply_apply, map_zpow,
      show FundamentalGroup.map f x g = E g from rfl, MulEquiv.symm_apply_apply, map_zpow, hφ,
      ← zpow_mul]
  have hcon := isPreconnected_compl_core Ψ o φ' (mul_ne_zero hk (Units.ne_zero δ)) hφ'
  -- the outside of the band, seen in the complement
  obtain ⟨n, hn, hO⟩ := DefectTQFT.AGS.exists_isOfType_outside Ψ o hM hcon
  obtain rfl : n = 1 := by omega
  have : ConnectedSpace ↥(outsideBand Ψ) := hO.connectedSpace
  have : LocallyPathConnectedSpace ↥(outsideBand Ψ) := hO.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(outsideBand Ψ) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let b' : Circle × ℝ → S := e.symm ∘ b
  have hb' : IsOpenEmbedding b' := e.symm.isOpenEmbedding.comp hb
  have hb'0 : ∀ z, b' (z, 0) = c z := fun z =>
    (congrArg e.symm (hb0 z)).trans (e.symm_apply_apply _)
  have hoff : ∀ q : Circle × ℝ, q.2 ≠ 0 → b' q ∈ (range c)ᶜ := fun q hq ⟨z, hz⟩ =>
    hq (by rw [← hb'.injective ((hb'0 z).trans hz)])
  have hi : ∀ y : ↥(outsideBand Ψ), e.symm y ∈ (range c)ᶜ := fun y ⟨z, hz⟩ => by
    have hy : (y : M) = annulusMap Ψ (ε (z, 0)) := by
      rw [hbε, hb0, show f.comp c z = e (c z) from rfl, hz, e.apply_symm_apply]
    exact (annulusMap_mem_outsideBand Ψ _).1 (hy ▸ y.2) (hmid z)
  let i : C(↥(outsideBand Ψ), ↥(range c)ᶜ) :=
    ⟨fun y => ⟨e.symm y, hi y⟩, (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨C, hC⟩ := ((isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2))).image
    ε.symm.continuous).exists_bound_of_continuousOn continuous_snd.continuousOn
  set R := max C 0 + 1
  have hR : C < R ∧ 0 < R := ⟨(le_max_left C 0).trans_lt (lt_add_one _),
    add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos⟩
  have hfar : ∀ q : Circle × ℝ, R ≤ |q.2| → (ε q).2 ∉ Icc (0 : ℝ) 2 := fun q hq h => by
    have := hC q ⟨ε q, ⟨trivial, h⟩, ε.symm_apply_apply q⟩
    rw [Real.norm_eq_abs] at this
    linarith [hR.1]
  have hfarO : ∀ q : Circle × ℝ, R ≤ |q.2| → b q ∈ outsideBand Ψ := fun q hq =>
    hbε q ▸ (annulusMap_mem_outsideBand Ψ _).2 fun h => hfar q hq (Ioo_subset_Icc_self h)
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hpc : IsPathConnected (range c)ᶜ := by
    have hhalf : ∀ T : Set ℝ, Convex ℝ T → T.Nonempty →
        IsPathConnected (b' '' (univ ×ˢ T)) := fun T hT hne =>
      (isPathConnected_univ.prod (hT.isPathConnected hne)).image hb'.continuous
    have hdec : (range c)ᶜ = (range (fun y => (i y : S)) ∪ b' '' (univ ×ˢ Iio 0)) ∪
        b' '' (univ ×ˢ Ioi 0) := by
      ext y
      constructor
      · intro hy
        by_cases hW : e y ∈ outsideBand Ψ
        · exact Or.inl (Or.inl ⟨⟨e y, hW⟩, e.symm_apply_apply y⟩)
        obtain ⟨p, -, hp⟩ := not_not.1 hW
        obtain ⟨⟨z, s⟩, rfl⟩ := ε.surjective p
        have hys : b' (z, s) = y := by
          show e.symm (b (z, s)) = y
          rw [← hbε, hp, e.symm_apply_apply]
        rcases lt_trichotomy s 0 with h | rfl | h
        exacts [Or.inl (Or.inr ⟨(z, s), ⟨trivial, h⟩, hys⟩),
          (hy ⟨z, (hb'0 z).symm.trans hys⟩).elim, Or.inr ⟨(z, s), ⟨trivial, h⟩, hys⟩]
      · rintro ((⟨y, rfl⟩ | ⟨q, ⟨-, hq⟩, rfl⟩) | ⟨q, ⟨-, hq⟩, rfl⟩)
        exacts [(i y).2, hoff q (ne_of_lt hq), hoff q (ne_of_gt hq)]
    rw [hdec]
    exact ((isPathConnected_range (continuous_subtype_val.comp i.continuous)).union
      (hhalf _ (convex_Iio 0) nonempty_Iio)
      ⟨_, ⟨⟨_, hfarO (1, -R) (by rw [abs_neg]; exact le_abs_self R)⟩, rfl⟩, (1, -R),
        ⟨trivial, neg_lt_zero.2 hR.2⟩, rfl⟩).union (hhalf _ (convex_Ioi 0) nonempty_Ioi)
      ⟨_, Or.inl ⟨⟨_, hfarO (1, R) (le_abs_self R)⟩, rfl⟩, (1, R), ⟨trivial, hR.2⟩, rfl⟩
  refine ⟨hpc, b', hb', hb'0, fun p m hp hm {y} w {gp gm} hgp hgm => ?_⟩
  have hin : ∀ h : ℝ, (h = 0 ∨ h = 2) → ∀ z, annulusMap Ψ (z, h) ∈ outsideBand Ψ :=
    fun h hh z => (annulusMap_mem_outsideBand Ψ _).2 (by rcases hh with rfl | rfl <;> simp)
  let rim : ∀ h : ℝ, (h = 0 ∨ h = 2) → C(Circle, ↥(outsideBand Ψ)) := fun h hh =>
    ⟨fun z => ⟨annulusMap Ψ (z, h), hin h hh z⟩, (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hheight : ∀ {z z' : Circle} {s s' : ℝ}, annulusMap Ψ (z, s) = annulusMap Ψ (z', s') →
      z = z' ∧ s = s' := fun h => Prod.mk.inj (hΦ.injective h)
  obtain ⟨e₀, δ₀, δ₁, r, he₀, he₁⟩ := DefectTQFT.AGS.exists_basis_of_two_circles hO
    (rim 0 (Or.inl rfl)) (rim 2 (Or.inr rfl))
    (fun z z' h => (hheight (congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) h)).1)
    (fun z z' h => (hheight (congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) h)).1)
    (fun z => not_isPlanarAt_rim Ψ (Or.inl rfl) z _)
    (fun z => not_isPlanarAt_rim Ψ (Or.inr rfl) z _)
    (disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => by
      have h := (hheight (congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) (hz.trans hz'.symm))).2
      norm_num at h)
  have : PathConnectedSpace ↥(range c)ᶜ := isPathConnected_iff_pathConnectedSpace.1 hpc
  obtain ⟨q₀⟩ := PathConnectedSpace.joined y (i (rim 0 (Or.inl rfl) 1))
  let wO : FundamentalGroup ↥(outsideBand Ψ) (rim 0 (Or.inl rfl) 1) →* Multiplicative ℤ :=
    (w.comp (fundamentalGroupMulEquivOfPath q₀).symm.toMonoidHom).comp
      (FundamentalGroup.map i _)
  set a := wO (e₀ (.of (Sum.inr 0)))
  -- the rims have equal or opposite values
  have hrim : ∀ h hh G, RepresentsLoop G (i.comp (rim h hh)) → ∃ d : ℤˣ, w G = a ^ (d : ℤ) := by
    have hval : ∀ (γ : C(Circle, ↥(outsideBand Ψ))) G₀, RepresentsLoop G₀ γ →
        ∀ G, RepresentsLoop G (i.comp γ) → w G = wO G₀ := fun γ G₀ h₀ G hG =>
      isConj_iff_eq.1 (w.map_isConj (hG.isConj (representsLoop_transport q₀ (h₀.map i))))
    intro h hh G hG
    rcases hh with rfl | rfl
    · refine ⟨δ₀, ?_⟩
      rw [hval _ (e₀ (.of (Sum.inr 0) ^ (δ₀ : ℤ))) (he₀ ▸ representsLoop_circleClass _) G hG,
        map_zpow, map_zpow]
    · refine ⟨δ₁, ?_⟩
      have hR1 : wO (e₀ (FreeGroup.map Sum.inl (surfaceRelator 1))) = 1 := by
        rw [surfaceRelator_one, map_commutatorElement, map_commutatorElement,
          map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
      rw [hval _ _ ⟨r, he₁⟩ G hG, map_zpow, map_zpow, map_mul, map_mul, hR1, one_mul]
  -- a parallel is a rim, up to direction
  have hpar : ∀ ρ : ℝ, |ρ| = 1 → ∀ (ℓ : C(Circle, ↥(range c)ᶜ)), (∀ z, (ℓ z : S) = b' (z, ρ)) →
      ∀ G, RepresentsLoop G ℓ → ∃ d : ℤˣ, w G = a ^ (d : ℤ) := by
    intro ρ hρ ℓ hℓ G hG
    set s := ρ * (1 + R) with hs_def
    have hs : R ≤ |s| := by
      rw [hs_def, abs_mul, hρ, one_mul]
      exact (le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)
    let far : C(Circle, ↥(outsideBand Ψ)) :=
      ⟨fun z => ⟨b (z, s), hfarO (z, s) hs⟩, (hb.continuous.comp (by fun_prop)).subtype_mk _⟩
    have h1 : ℓ.Homotopic (i.comp far) := by
      have hne : ∀ q : I × Circle, ((q.2, ρ * (1 + q.1 * R)) : Circle × ℝ).2 ≠ 0 := fun q =>
        mul_ne_zero (fun h => by rw [h, abs_zero] at hρ; norm_num at hρ)
          (by nlinarith [mul_nonneg q.1.2.1 hR.2.le])
      exact ⟨⟨⟨fun q => ⟨b' (q.2, ρ * (1 + q.1 * R)), hoff _ (hne q)⟩,
        (hb'.continuous.comp (by fun_prop)).subtype_mk _⟩,
        fun z => Subtype.ext (by simp [hℓ]), fun z => Subtype.ext (by simp [i, far, b', s])⟩⟩
    let u : C(Circle, Circle × ℝ) := ⟨fun z => ε (z, s), ε.continuous.comp (by fun_prop)⟩
    let v : C(Circle, Circle) := ContinuousMap.fst.comp u
    have hv : v.Homotopic (ContinuousMap.id Circle) ∨ v.Homotopic Circle.invMap := by
      have h0 : v.Homotopic (ContinuousMap.fst.comp
          ((ε : C(Circle × ℝ, Circle × ℝ)).comp (levelCircle 0))) :=
        (ContinuousMap.Homotopic.refl ContinuousMap.fst).comp
          ((ContinuousMap.Homotopic.refl (ε : C(Circle × ℝ, Circle × ℝ))).comp
            (show (levelCircle s).Homotopic (levelCircle 0) from
              ⟨⟨⟨fun q => (q.2, (1 - q.1 : ℝ) * s), by fun_prop⟩,
                fun z => by simp [levelCircle], fun z => by simp [levelCircle]⟩⟩))
      exact (FiniteOrderSimple.homotopic_levelCircle_or_inv ε).imp
        (fun h => h0.trans ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp h))
        fun h => h0.trans ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp h)
    obtain ⟨h, hh, hside⟩ : ∃ h : ℝ, (h = 0 ∨ h = 2) ∧
        ∀ (t : I) z, (1 - t : ℝ) * (u z).2 + t * h ∉ Ioo (0 : ℝ) 2 := by
      have hu : ∀ z, (u z).2 ∉ Icc (0 : ℝ) 2 := fun z => hfar (z, s) hs
      have hside : (∀ z, (u z).2 < 0) ∨ ∀ z, 2 < (u z).2 := by
        by_contra! hno
        obtain ⟨⟨z₁, h₁⟩, z₂, h₂⟩ := hno
        have h₁' : 2 < (u z₁).2 := lt_of_not_ge fun h => hu z₁ ⟨h₁, h⟩
        have h₂' : (u z₂).2 < 0 := lt_of_not_ge fun h => hu z₂ ⟨h, h₂⟩
        obtain ⟨z, hz⟩ := intermediate_value_univ z₂ z₁ (continuous_snd.comp u.continuous)
          (show (1 : ℝ) ∈ Icc (u z₂).2 (u z₁).2 from ⟨by linarith, by linarith⟩)
        exact hu z ⟨by linarith [show (u z).2 = 1 from hz], by linarith [show (u z).2 = 1 from hz]⟩
      rcases hside with hh | hh
      · exact ⟨0, Or.inl rfl, fun t z h => by nlinarith [h.1, hh z, t.2.1, t.2.2]⟩
      · exact ⟨2, Or.inr rfl, fun t z h => by nlinarith [h.2, hh z, t.2.1, t.2.2]⟩
    have h2 : far.Homotopic ((rim h hh).comp v) :=
      ⟨⟨⟨fun q => ⟨annulusMap Ψ ((u q.2).1, (1 - q.1 : ℝ) * (u q.2).2 + q.1 * h),
          (annulusMap_mem_outsideBand Ψ _).2 (hside q.1 q.2)⟩,
        (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩,
        fun z => Subtype.ext (by simp [far, u, hbε]),
        fun z => Subtype.ext (by simp [rim, v])⟩⟩
    obtain ⟨d, hd⟩ := exists_zpow_representsLoop (γ' := i.comp (rim h hh))
      (hv.imp
        (fun hv => h1.trans ((ContinuousMap.Homotopic.refl i).comp
          (h2.trans ((ContinuousMap.Homotopic.refl (rim h hh)).comp hv))))
        fun hv => h1.trans ((ContinuousMap.Homotopic.refl i).comp
          (h2.trans ((ContinuousMap.Homotopic.refl (rim h hh)).comp hv)))) hG
    obtain ⟨d', hd'⟩ := hrim h hh _ hd
    refine ⟨d' * d, ?_⟩
    rw [map_zpow] at hd'
    rw [Units.val_mul, zpow_mul, ← hd', ← zpow_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, zpow_one]
  obtain ⟨dp, hdp⟩ := hpar 1 abs_one p hp gp hgp
  obtain ⟨dm, hdm⟩ := hpar (-1) (by norm_num) m hm gm hgm
  rw [hdp, hdm]
  rcases Int.units_eq_one_or dp with rfl | rfl <;> rcases Int.units_eq_one_or dm with rfl | rfl <;>
    simp

end Manifold3.SeifertIsotopy

end
