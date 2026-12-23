/-
Compactly supported diffeotopies which carry one parametrised subset of a manifold to another.
-/
import Canon.Skein.AmbientIsotopyB
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.Fibred.AmbientPush

/-!
# Carrying a parametrised subset along a diffeotopy

An ambient isotopy in the sense of `Skein.AmbientIsotopic` moves a subset onto a subset.  To
compose such isotopies step by step one has to know more: where each point goes.  This file keeps
track of the points through a parametrisation.

## Main definitions and results

* `Skein.IsotopyCarries I A f f'`: some compactly supported diffeotopy of `M` ends at a
  diffeomorphism which sends `f a` to `f' a` for every `a ∈ A`.  It is reflexive, symmetric and
  transitive, and gives `Skein.AmbientIsotopic I (f '' A) (f' '' A)`.
* `Skein.isCompactIsotopy_id_add`: a smooth family of displacements of `ℝ³` with common compact
  support and Lipschitz constants less than one, added to the identity, is a compactly supported
  isotopy of `ℝ³`.
* `Skein.isotopyCarries_of_isCompactIsotopy`: a compactly supported isotopy of `ℝ³`, implanted
  into `M` through an injective local diffeomorphism `χ : ℝ³ → M`, carries `f` to `f'` when
  every point `f a` either lies in the image of `χ` and is moved as the isotopy prescribes, or
  lies outside the image of the support and is not moved.
-/

open scoped Manifold ContDiff Topology NNReal

open Set

noncomputable section

namespace Skein

open BallStandard Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {α : Type*}

variable (I) in
/-- The map `f` is carried to the map `f'` on the set `A` by an ambient isotopy: there is a
diffeomorphism `Φ` of `ℝ × M` which preserves the first coordinate (the time), is the identity at
time `0`, fixes at every time every point outside one compact subset of `M`, and at time `1`
sends `f a` to `f' a` for every `a ∈ A`. -/
def IsotopyCarries (A : Set α) (f f' : α → M) : Prop :=
  ∃ Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M),
    (∀ p, (Φ p).1 = p.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧
    (∃ K : Set M, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = (t, x)) ∧
    ∀ a ∈ A, Φ (1, f a) = (1, f' a)

/-- Every map is carried to itself, by the constant isotopy. -/
theorem IsotopyCarries.refl (A : Set α) (f : α → M) : IsotopyCarries I A f f :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩,
    fun _ _ => rfl⟩

/-- A map which agrees on `A` with one that `f` is carried to is one that `f` is carried to. -/
theorem IsotopyCarries.congr_right {A : Set α} {f f' f'' : α → M} (h : IsotopyCarries I A f f')
    (heq : ∀ a ∈ A, f' a = f'' a) : IsotopyCarries I A f f'' := by
  obtain ⟨Φ, h1, h0, hK, hA⟩ := h
  exact ⟨Φ, h1, h0, hK, fun a ha => by rw [hA a ha, heq a ha]⟩

/-- A map which agrees on `A` with one that is carried to `f'` is carried to `f'`. -/
theorem IsotopyCarries.congr_left {A : Set α} {f f' f'' : α → M} (h : IsotopyCarries I A f f')
    (heq : ∀ a ∈ A, f a = f'' a) : IsotopyCarries I A f'' f' := by
  obtain ⟨Φ, h1, h0, hK, hA⟩ := h
  exact ⟨Φ, h1, h0, hK, fun a ha => by rw [← heq a ha, hA a ha]⟩

/-- Carrying is symmetric: run the inverse diffeomorphisms. -/
theorem IsotopyCarries.symm {A : Set α} {f f' : α → M} (h : IsotopyCarries I A f f') :
    IsotopyCarries I A f' f := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, hA⟩ := h
  refine ⟨Φ.symm, fun p => ?_, fun x => ?_, ⟨K, hK, fun t x hx => ?_⟩, fun a ha => ?_⟩
  · have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  · rw [← h0 x, Φ.symm_apply_apply, h0]
  · rw [← hKΦ t x hx, Φ.symm_apply_apply, hKΦ t x hx]
  · rw [← hA a ha, Φ.symm_apply_apply]

/-- Carrying is transitive: compose the two isotopies time by time. -/
theorem IsotopyCarries.trans {A : Set α} {f f' f'' : α → M} (h : IsotopyCarries I A f f')
    (h' : IsotopyCarries I A f' f'') : IsotopyCarries I A f f'' := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, hA⟩ := h
  obtain ⟨Ψ, k1, k0, ⟨K', hK', hKΨ⟩, hA'⟩ := h'
  refine ⟨Φ.trans Ψ, fun p => ?_, fun x => ?_, ⟨K ∪ K', hK.union hK', fun t x hx => ?_⟩,
    fun a ha => ?_⟩
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [k1, h1]
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [h0, k0]
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [hKΦ t x fun h => hx (Or.inl h), hKΨ t x fun h => hx (Or.inr h)]
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [hA a ha, hA' a ha]

/-- If `f` is carried to `f'` on `A`, the images of `A` under `f` and `f'` are ambient
isotopic. -/
theorem IsotopyCarries.ambientIsotopic {A : Set α} {f f' : α → M}
    (h : IsotopyCarries I A f f') : AmbientIsotopic I (f '' A) (f' '' A) := by
  obtain ⟨Φ, h1, h0, hK, hA⟩ := h
  refine ⟨Φ, h1, h0, hK, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, (congrArg Prod.snd (hA a ha)).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, congrArg Prod.snd (hA a ha)⟩

/-- **Perturbations of the identity.**  A smooth family of displacements of `ℝ³` which vanish
outside one compact set, with Lipschitz constants at most `c < 1`, and which vanishes at time
`0`, gives the compactly supported isotopy `x ↦ x + d s x` of `ℝ³`. -/
theorem isCompactIsotopy_id_add {d : ℝ → E3 → E3} {K : Set E3}
    (hd : ContDiff ℝ ∞ fun z : ℝ × E3 => d z.1 z.2) (h0 : ∀ x, d 0 x = 0) (hK : IsCompact K)
    (hsupp : ∀ s x, x ∉ K → d s x = 0) {c : ℝ≥0} (hc : c < 1)
    (hlip : ∀ s, LipschitzWith c (d s)) :
    IsCompactIsotopy (fun s x => x + d s x) K := by
  have hc1 : (c : ℝ) < 1 := by exact_mod_cast hc
  have hds : ∀ s, ContDiff ℝ ∞ (d s) := fun s => hd.comp (contDiff_prodMk_right s)
  refine isCompactIsotopy_of_injective (contDiff_snd.add hd) (fun x => by simp [h0])
    (fun s x y hxy => ?_) (fun s x => ?_) hK (fun s x hx => by simp [hsupp s x hx])
  · have hxy' : x + d s x = y + d s y := hxy
    have h1 : x - y = d s y - d s x := by
      calc x - y = (x + d s x) - y - d s x := by abel
        _ = (y + d s y) - y - d s x := by rw [hxy']
        _ = d s y - d s x := by abel
    have h2 : ‖x - y‖ ≤ c * ‖x - y‖ := by
      calc ‖x - y‖ = ‖d s y - d s x‖ := by rw [h1]
        _ ≤ c * ‖y - x‖ := by
          simpa [dist_eq_norm] using (hlip s).dist_le_mul y x
        _ = c * ‖x - y‖ := by rw [norm_sub_rev]
    have h3 : ‖x - y‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  · have hdiff : DifferentiableAt ℝ (d s) x := (hds s).differentiable (by simp) x
    have hfd : fderiv ℝ (fun y => y + d s y) x =
        ContinuousLinearMap.id ℝ E3 + fderiv ℝ (d s) x :=
      ((hasFDerivAt_id x).add hdiff.hasFDerivAt).fderiv
    rw [hfd]
    have hn : ‖fderiv ℝ (d s) x‖ ≤ c := norm_fderiv_le_of_lipschitz ℝ (hlip s)
    intro v w hvw
    have hvw' : (v - w) + fderiv ℝ (d s) x (v - w) = 0 := by
      have h1 : v + fderiv ℝ (d s) x v = w + fderiv ℝ (d s) x w := by
        simpa using hvw
      rw [map_sub]
      rw [← sub_eq_zero] at h1
      rw [← h1]
      abel
    have h2 : ‖v - w‖ ≤ c * ‖v - w‖ := by
      calc ‖v - w‖ = ‖-(fderiv ℝ (d s) x (v - w))‖ :=
            congrArg norm (eq_neg_of_add_eq_zero_left hvw')
        _ = ‖fderiv ℝ (d s) x (v - w)‖ := norm_neg _
        _ ≤ ‖fderiv ℝ (d s) x‖ * ‖v - w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ c * ‖v - w‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    have h3 : ‖v - w‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖v - w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- **Implanting an isotopy of `ℝ³` to carry a parametrised subset.**  Let `χ` be an injective
local diffeomorphism of `ℝ³` into the Hausdorff manifold `M` and `D` a compactly supported
isotopy of `ℝ³` with support in `K`.  If for every `a ∈ A` either `f a = χ y` and
`f' a = χ (D 1 y)` for some `y`, or `f a` lies outside `χ '' K` and `f' a = f a`, then `f` is
carried to `f'` on `A`. -/
theorem isotopyCarries_of_isCompactIsotopy [T2Space M] {χ : E3 → M}
    (hinj : Function.Injective χ) (hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ)
    {D : ℝ → E3 → E3} {K : Set E3} (hD : IsCompactIsotopy D K) {A : Set α} {f f' : α → M}
    (h : ∀ a ∈ A, (∃ y, f a = χ y ∧ f' a = χ (D 1 y)) ∨ (f a ∉ χ '' K ∧ f' a = f a)) :
    IsotopyCarries I A f f' := by
  obtain ⟨Ξ, hΞ, hΞ0, hΞχ, hΞK⟩ := exists_diffeomorph_family_of_isCompactIsotopy hinj hloc hD
  obtain ⟨Ξ', hΞ', -, hΞ'χ, hΞ'K⟩ :=
    exists_diffeomorph_family_of_isCompactIsotopy (I := I) hinj hloc hD.symm
  have hl : ∀ s y, Function.invFun (D s) (D s y) = y := fun s =>
    Function.leftInverse_invFun (hD.2.2.1 s).1
  have hr : ∀ s y, D s (Function.invFun (D s) y) = y := fun s =>
    Function.rightInverse_invFun (hD.2.2.1 s).2
  have hnot : ∀ x, x ∉ range χ → x ∉ χ '' K := fun x hx ⟨y, _, hy⟩ => hx ⟨y, hy⟩
  have hleft : ∀ s x, Ξ' s (Ξ s x) = x := by
    intro s x
    by_cases hx : x ∈ range χ
    · obtain ⟨y, rfl⟩ := hx
      rw [hΞχ, hΞ'χ, hl]
    · rw [hΞK s x (hnot x hx), hΞ'K s x (hnot x hx)]
  have hright : ∀ s x, Ξ s (Ξ' s x) = x := by
    intro s x
    by_cases hx : x ∈ range χ
    · obtain ⟨y, rfl⟩ := hx
      rw [hΞ'χ, hΞχ, hr]
    · rw [hΞ'K s x (hnot x hx), hΞK s x (hnot x hx)]
  refine ⟨
    { toFun := fun p => (p.1, Ξ p.1 p.2)
      invFun := fun p => (p.1, Ξ' p.1 p.2)
      left_inv := fun p => by simp only [hleft]
      right_inv := fun p => by simp only [hright]
      contMDiff_toFun := contMDiff_fst.prodMk hΞ
      contMDiff_invFun := contMDiff_fst.prodMk hΞ' },
    fun _ => rfl, fun x => ?_,
    ⟨χ '' K, hD.2.2.2.2.1.image hloc.contMDiff.continuous, fun t x hx => ?_⟩, fun a ha => ?_⟩
  · change ((0 : ℝ), Ξ 0 x) = (0, x)
    rw [hΞ0]
  · change (t, Ξ t x) = (t, x)
    rw [hΞK t x hx]
  · change ((1 : ℝ), Ξ 1 (f a)) = (1, f' a)
    rcases h a ha with ⟨y, hy, hy'⟩ | ⟨hfa, hfa'⟩
    · rw [hy, hΞχ, hy']
    · rw [hΞK 1 _ hfa, hfa']

end Skein
