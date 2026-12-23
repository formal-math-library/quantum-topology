/-
A band on a surface of genus two whose core dies to a power in a free quotient.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.CrossingCocycle
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.CurveGroups
import Canon.Lemmas.FundamentalGroup.UnionGeneration

/-!
# Off a curve that is a power of a primitive

Let the core of a band on a closed oriented surface of genus two go to a power, not zero, of a
member of a basis under a homomorphism of the group of the surface to a free group of rank two.
The core does not separate, as a relator dies in commutative quotients. Were the homomorphism
injective on the group of the outside of the band, free on two handles and one rim, the crossing
loop would conjugate the rims within that group; a homomorphism to unitriangular matrices modulo
five, extended over the band, tells them apart. So a loop outside the band is not null in the
surface and dies in the free group.

## Main results

* `Manifold3.SeifertIsotopy.isPreconnected_compl_core`
* `Manifold3.SeifertIsotopy.exists_loop_outsideBand_kernel`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Topology Surface FundamentalGroup
open DefectTQFT.AGS (outsideBand annulusMap_mem_outsideBand)
open Surface.FiniteOrderSimple (annulusMap core)
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A shear by the matrix unit `N` modulo five. -/
def shear (N : Matrix (Fin 3) (Fin 3) (ZMod 5)) (h : N * N = 0) :
    (Matrix (Fin 3) (Fin 3) (ZMod 5))ˣ :=
  ⟨1 + N, 1 - N, by noncomm_ring [h], by noncomm_ring [h]⟩

/-- The diagonal matrix with entries `a`, `1`, `1`. -/
def cornerScale (a b : ZMod 5) (h : a * b = 1) : (Matrix (Fin 3) (Fin 3) (ZMod 5))ˣ :=
  ⟨Matrix.diagonal ![a, 1, 1], Matrix.diagonal ![b, 1, 1], by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp [h], by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp [mul_comm b a, h]⟩

/-- **A group that tells the two rims apart.** Two elements with central commutator `W`, and one
conjugating `W * W` to `W`, in either directions. -/
theorem exists_rim_test (δ₀ δ₁ : ℤˣ) :
    ∃ (H : Type) (_ : Group H) (A B W h : H), W = A * B * A⁻¹ * B⁻¹ ∧ Commute W A ∧ Commute W B ∧
      h * (W * W) ^ (δ₁ : ℤ) * h⁻¹ = W ^ (δ₀ : ℤ) ∧ (W * W) ^ (δ₁ : ℤ) ≠ W ^ (δ₀ : ℤ) := by
  let A := shear (Matrix.single 0 1 1) (by decide)
  let B := shear (Matrix.single 1 2 1) (by decide)
  let h₁ := cornerScale 3 2 (by decide)
  let h₂ := cornerScale 2 3 (by decide)
  refine ⟨_, inferInstance, A, B, A * B * A⁻¹ * B⁻¹, if δ₀ = δ₁ then h₁ else h₂, rfl, ?_, ?_, ?_⟩
  · exact show _ * _ = _ * _ from Units.ext (by decide)
  · exact show _ * _ = _ * _ from Units.ext (by decide)
  · rcases Int.units_eq_one_or δ₀ with rfl | rfl <;>
      rcases Int.units_eq_one_or δ₁ with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, if_pos,
        ne_eq, ← Units.val_inj] <;>
      decide

/-- **The outside of a crossed curve does not inject.** The algebra: a free outside with rims
`z` and `R * z`, a crossing element, extensions to every group, and a map to a free group of rank
two that is injective on the outside and sends a rim to a power of a primitive. -/
theorem false_of_injective_outside {π : Type} [Group π] (φ : π →* FreeGroup (Fin 2)) {k : ℤ}
    (hk : k ≠ 0) (f : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) →* π) (δ₀ δ₁ : ℤˣ) {v : π}
    (hφ : φ (f (.of (Sum.inr 0) ^ (δ₀ : ℤ))) = .of 0 ^ k)
    (hrel : v * f ((FreeGroup.map Sum.inl (surfaceRelator 1) * .of (Sum.inr 0)) ^ (δ₁ : ℤ)) * v⁻¹ =
      f (.of (Sum.inr 0) ^ (δ₀ : ℤ)))
    (hlift : ∀ {H : Type} [Group H] (F : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) →* H) (h : H),
      h * F ((FreeGroup.map Sum.inl (surfaceRelator 1) * .of (Sum.inr 0)) ^ (δ₁ : ℤ)) * h⁻¹ =
        F (.of (Sum.inr 0) ^ (δ₀ : ℤ)) → ∃ Ψ : π →* H, Ψ.comp f = F)
    (hker : ∀ w, φ (f w) = 1 → f w = 1) : False := by
  set z : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := .of (Sum.inr 0)
  set R := FreeGroup.map Sum.inl (surfaceRelator 1) with hR
  have hRf : ∀ {H : Type} [Group H] (F : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) →* H),
      F R = F (.of (Sum.inl (Sum.inl 0))) * F (.of (Sum.inl (Sum.inr 0))) *
        (F (.of (Sum.inl (Sum.inl 0))))⁻¹ * (F (.of (Sum.inl (Sum.inr 0))))⁻¹ := by
    intro H _ F
    rw [hR, surfaceRelator_one, map_commutatorElement, map_commutatorElement, FreeGroup.map.of,
      FreeGroup.map.of, commutatorElement_def]
  -- the crossing element lies in the image up to the primitive
  let θ := φ.comp f
  obtain ⟨j, p, hp⟩ : ∃ j, (FreeGroup.of (0 : Fin 2)) ^ (j : ℤ) * φ v ∈ θ.range := by
    refine exists_zpow_mul_mem_of_crossing (MulEquiv.refl _) 0 hk (P := θ.range)
      ⟨z ^ (δ₀ : ℤ), hφ⟩ (c := θ ((R * z) ^ (δ₁ : ℤ))) ⟨_, rfl⟩ ?_ fun χ => ?_
    · show φ v * φ (f _) * (φ v)⁻¹ = _
      rw [← map_inv, ← map_mul, ← map_mul, hrel]
      exact hφ
    · set g := χ.comp θ.rangeRestrict
      have hgR : g R = 1 := by rw [hRf, mul_comm (g _) (g _)]; group
      have e0 : χ ⟨_, ⟨z ^ (δ₀ : ℤ), hφ⟩⟩ = g (z ^ (δ₀ : ℤ)) :=
        congrArg χ (Subtype.ext hφ.symm)
      rw [show χ ⟨θ ((R * z) ^ (δ₁ : ℤ)), ⟨_, rfl⟩⟩ = g ((R * z) ^ (δ₁ : ℤ)) from rfl]
      erw [e0]
      rw [map_zpow, map_zpow, map_mul, hgR, one_mul]
      rcases Int.units_eq_one_or δ₀ with rfl | rfl <;>
        rcases Int.units_eq_one_or δ₁ with rfl | rfl <;> simp
  -- so the rims are conjugate in the outside
  have hconj : f (p * (R * z) ^ (δ₁ : ℤ) * p⁻¹) = f (z ^ (δ₀ : ℤ)) := by
    have h : f (p * (R * z) ^ (δ₁ : ℤ) * p⁻¹ * (z ^ (δ₀ : ℤ))⁻¹) = 1 := hker _ (by
      simp only [map_mul, map_inv] at hp ⊢
      rw [show φ (f p) = _ from hp]
      have e := congrArg φ hrel
      simp only [map_mul, map_inv] at e
      rw [hφ] at e ⊢
      calc _ = FreeGroup.of 0 ^ j * (φ v * φ (f ((R * z) ^ (δ₁ : ℤ))) * (φ v)⁻¹) *
            (FreeGroup.of 0 ^ j)⁻¹ * (FreeGroup.of 0 ^ k)⁻¹ := by group
        _ = 1 := by rw [e]; group)
    rwa [map_mul, map_inv, mul_inv_eq_one] at h
  -- a group tells them apart
  obtain ⟨H, _, A, B, W, h, hW, hWA, hWB, hh, hne⟩ := exists_rim_test δ₀ δ₁
  let F : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) →* H :=
    FreeGroup.lift (Sum.elim (Sum.elim (fun _ => A) fun _ => B) fun _ => W)
  have hFz : F z = W := by simp [F, z]
  have hFR : F R = W := by rw [hRf, hW]; simp [F]
  have hF₁ : F ((R * z) ^ (δ₁ : ℤ)) = (W * W) ^ (δ₁ : ℤ) := by rw [map_zpow, map_mul, hFR, hFz]
  have hF₀ : F (z ^ (δ₀ : ℤ)) = W ^ (δ₀ : ℤ) := by rw [map_zpow, hFz]
  obtain ⟨Ψ, hΨ⟩ := hlift F h (by rw [hF₁, hF₀]; exact hh)
  have hcen : ∀ w, Commute W (F w) := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact Commute.one_right _
    | of x => rcases x with (x | x) | x <;> simp [F, hWA, hWB, Commute.refl]
    | inv_of x hx => rw [map_inv]; exact hx.inv_right
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  have e := congrArg Ψ hconj
  simp only [← MonoidHom.comp_apply, hΨ] at e
  rw [map_mul, map_mul, map_inv, hF₁, hF₀,
    ← (((hcen p).mul_left (hcen p)).zpow_left (δ₁ : ℤ)).eq, mul_inv_cancel_right] at e
  exact hne e

/-- A power of a primitive that is not trivial is not a relator of a surface piece. -/
theorem eq_zero_of_relator {m : ℕ} (θ : FreeGroup (Fin m ⊕ Fin m) →* FreeGroup (Fin 2)) {k : ℤ}
    (h : θ (surfaceRelator m) = .of 0 ^ k) : k = 0 := by
  have h1 := congrArg (FreeGroup.lift fun i : Fin 2 =>
    Multiplicative.ofAdd (if i = 0 then (1 : ℤ) else 0)) h
  rw [← MonoidHom.comp_apply, surfaceRelator, map_list_prod, List.map_ofFn, List.prod_eq_one
    (fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      simp), map_zpow] at h1
  simpa using h1.symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] {U : TopologicalSpace.Opens M}
  (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U)

omit [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- A retraction onto the outside of the band, off the height one. -/
theorem exists_retraction_outsideBand :
    ∃ r : C(↥(annulusMap Ψ '' {p | p.2 = 1})ᶜ, ↥(outsideBand Ψ)),
      ∀ y : ↥(annulusMap Ψ '' {p | p.2 = 1})ᶜ, (y : M) ∈ outsideBand Ψ →
        (r y : M) = y := by
  classical
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  set O : Set M := (annulusMap Ψ '' {p | p.2 = 1})ᶜ
  let m : ℝ → ℝ := fun s => if s < 1 then min s 0 else max s 2
  let g : Circle × ℝ → Circle × ℝ := fun p => (p.1, m p.2)
  let q : M → M := Function.extend (annulusMap Ψ) (annulusMap Ψ ∘ g) id
  have hq : ∀ p, q (annulusMap Ψ p) = annulusMap Ψ (g p) := fun p => hΦ.injective.extend_apply ..
  have hqo : ∀ y, y ∉ range (annulusMap Ψ) → q y = y := fun y hy =>
    Function.extend_apply' _ _ _ hy
  have hid : ∀ y ∈ outsideBand Ψ, q y = y := fun y hy => by
    by_cases hr : y ∈ range (annulusMap Ψ)
    · obtain ⟨⟨z, s⟩, rfl⟩ := hr
      rw [annulusMap_mem_outsideBand, mem_Ioo, not_and_or, not_lt, not_lt] at hy
      rw [hq]
      refine congrArg (annulusMap Ψ) (Prod.ext rfl ?_)
      rcases hy with hy | hy
      · exact (if_pos (lt_of_le_of_lt hy one_pos)).trans (min_eq_left hy)
      · exact (if_neg (by linarith)).trans (max_eq_left hy)
    · exact hqo y hr
  have hmem : ∀ y, q y ∈ outsideBand Ψ := fun y => by
    by_cases hr : y ∈ range (annulusMap Ψ)
    · obtain ⟨⟨z, s⟩, rfl⟩ := hr
      rw [hq, annulusMap_mem_outsideBand]
      show m s ∉ Ioo (0 : ℝ) 2
      simp only [m]
      split_ifs
      · exact fun h => (min_le_right s 0).not_gt h.1
      · exact fun h => (le_max_right s 2).not_gt h.2
    · rw [hqo y hr]
      exact fun ⟨p, _, e⟩ => hr ⟨p, e⟩
  have hcont : ContinuousOn q O := fun y hy => ContinuousAt.continuousWithinAt <| by
    by_cases hr : y ∈ range (annulusMap Ψ)
    · obtain ⟨p, rfl⟩ := hr
      refine hΦ.continuousAt_iff.1 ?_
      rw [show q ∘ annulusMap Ψ = annulusMap Ψ ∘ g from funext hq]
      refine hΦ.continuous.continuousAt.comp ?_
      have hp : p.2 ≠ 1 := fun h => hy ⟨p, h, rfl⟩
      rcases hp.lt_or_gt with h | h
      · exact (by fun_prop : Continuous fun y : Circle × ℝ => (y.1, min y.2 0)).continuousAt.congr
          (Filter.eventuallyEq_of_mem ((isOpen_Iio.preimage continuous_snd).mem_nhds h)
            fun y hy => Prod.ext rfl (if_pos hy).symm)
      · exact (by fun_prop : Continuous fun y : Circle × ℝ => (y.1, max y.2 2)).continuousAt.congr
          (Filter.eventuallyEq_of_mem ((isOpen_Ioi.preimage continuous_snd).mem_nhds h)
            fun y hy => Prod.ext rfl (if_neg (not_lt.2 (le_of_lt hy))).symm)
    · have hK : IsClosed (annulusMap Ψ '' (univ ×ˢ Icc (0 : ℝ) 2)) :=
        ((isCompact_univ.prod isCompact_Icc).image hΦ.continuous).isClosed
      refine continuousAt_id.congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h)] with x hx
      refine (hid x fun h => hx ?_).symm
      exact image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) h
  exact ⟨⟨fun y => ⟨q y, hmem y⟩,
    ((continuousOn_iff_continuous_domRestrict.1 hcont)).subtype_mk _⟩, fun y hy => hid y hy⟩

/-- **The core does not separate** if it goes to a power of a primitive. -/
theorem isPreconnected_compl_core (o : Manifold.Orientation (𝓡∂ 2) M)
    (φ : FundamentalGroup M (coreMap Ψ 1) →* FreeGroup (Fin 2)) {k : ℤ} (hk : k ≠ 0)
    (hφ : φ (circleClass (coreMap Ψ)) = .of 0 ^ k) : IsPreconnected (core Ψ)ᶜ := by
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  by_contra hcon
  obtain ⟨m, -, A, -, -, -, -, -, hAU, -, htA, -, hpA, -, -⟩ :=
    FiniteOrderSimple.exists_sides Ψ o hcon
  let γA : C(Circle, ↥A) := ⟨fun z => ⟨annulusMap Ψ (z, 0), (hAU _).2 le_rfl⟩,
    (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨e, he⟩ := htA.exists_mulEquiv_circleClass γA
    (fun z z' h => (Prod.mk.inj (hΦ.injective
      (show annulusMap Ψ (z, 0) = annulusMap Ψ (z', 0) from
        congrArg (fun a : ↥A => (a : M)) h))).1) fun z => hpA _ ⟨(z, 0), rfl, rfl⟩
  let iA : C(↥A, M) := ⟨Subtype.val, continuous_subtype_val⟩
  refine hk (eq_zero_of_relator
    ((φ.comp (FundamentalGroup.map iA (γA 1))).comp e.symm.toMonoidHom) ?_)
  show φ (FundamentalGroup.map iA (γA 1) (e.symm (surfaceRelator m))) = _
  rw [← he, MulEquiv.symm_apply_apply]
  exact hφ

/-- **A loop outside the band that dies in the free group.** -/
theorem exists_loop_outsideBand_kernel (o : Manifold.Orientation (𝓡∂ 2) M) (hM : IsOfType M 2 0 0)
    (φ : FundamentalGroup M (coreMap Ψ 1) →* FreeGroup (Fin 2)) {k : ℤ} (hk : k ≠ 0)
    (hφ : φ (circleClass (coreMap Ψ)) = .of 0 ^ k) :
    ∃ d : C(Circle, M), (∀ ζ, d ζ ∈ outsideBand Ψ) ∧
      ∃ g, RepresentsLoop g d ∧ g ≠ 1 ∧ φ g = 1 := by
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  have hcon := isPreconnected_compl_core Ψ o φ hk hφ
  -- the outside
  obtain ⟨g, hg, hO⟩ := DefectTQFT.AGS.exists_isOfType_outside Ψ o hM hcon
  obtain rfl : g = 1 := by omega
  have : ConnectedSpace ↥(outsideBand Ψ) := hO.connectedSpace
  have : LocallyPathConnectedSpace ↥(outsideBand Ψ) := hO.locallyPathConnectedSpace
  have hOc : IsPathConnected (outsideBand Ψ) := isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
  have hin : ∀ h : ℝ, (h = 0 ∨ h = 2) → ∀ z, annulusMap Ψ (z, h) ∈ outsideBand Ψ :=
    fun h hh z => (annulusMap_mem_outsideBand Ψ _).2 (by rcases hh with rfl | rfl <;> simp)
  let γ₀ : C(Circle, ↥(outsideBand Ψ)) :=
    ⟨fun z => ⟨annulusMap Ψ (z, 0), hin 0 (Or.inl rfl) z⟩,
      (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
  let γ₁ : C(Circle, ↥(outsideBand Ψ)) :=
    ⟨fun z => ⟨annulusMap Ψ (z, 2), hin 2 (Or.inr rfl) z⟩,
      (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hheight : ∀ {z z' : Circle} {s s' : ℝ}, annulusMap Ψ (z, s) = annulusMap Ψ (z', s') →
      z = z' ∧ s = s' := fun h => Prod.mk.inj (hΦ.injective h)
  obtain ⟨e, δ₀, δ₁, p, he₀, he₁⟩ := DefectTQFT.AGS.exists_basis_of_two_circles hO γ₀ γ₁
    (fun z z' h => (hheight (congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) h)).1)
    (fun z z' h => (hheight (congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) h)).1)
    (fun z => not_isPlanarAt_rim Ψ (Or.inl rfl) z _)
    (fun z => not_isPlanarAt_rim Ψ (Or.inr rfl) z _)
    (disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => by
      have h := (hheight (congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) (hz.trans hz'.symm))).2
      norm_num at h)
  let i : C(↥(outsideBand Ψ), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) →* FundamentalGroup M (coreMap Ψ 1) :=
    (FundamentalGroup.map i (γ₀ 1)).comp e.toMonoidHom
  suffices hne : ∃ w, φ (f w) = 1 ∧ f w ≠ 1 by
    obtain ⟨w, hw, hw1⟩ := hne
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath (e w))
    obtain ⟨d, hd⟩ := exists_circleMap l
    have hrep : RepresentsLoop (e w) d := by
      have := representsLoop_fromPath l d hd
      rwa [hl] at this
    exact ⟨i.comp d, fun ζ => (d ζ).2, f w, hrep.map i, hw1, hw⟩
  by_contra! hker
  -- the collar
  let Φ' : Circle × ℝ → M := fun p => annulusMap Ψ (p.1, 1 + p.2)
  have hΦ' : IsOpenEmbedding Φ' :=
    hΦ.comp ((Homeomorph.refl Circle).prodCongr (Homeomorph.addLeft (1 : ℝ))).isOpenEmbedding
  set O : Set M := (annulusMap Ψ '' {p | p.2 = 1})ᶜ
  have himg : annulusMap Ψ '' {p | p.2 = 1} = Φ' '' {p | p.2 = 0} := by
    ext y
    constructor
    · rintro ⟨⟨z, s⟩, rfl : s = 1, rfl⟩
      exact ⟨(z, 0), rfl, by simp [Φ']⟩
    · rintro ⟨⟨z, s⟩, rfl : s = 0, rfl⟩
      exact ⟨(z, 1), rfl, by simp [Φ']⟩
  have hOopen : IsOpen O := by
    refine (IsCompact.isClosed ?_).isOpen_compl
    rw [show {p : Circle × ℝ | p.2 = 1} = univ ×ˢ {1} by ext; simp]
    exact (isCompact_univ.prod isCompact_singleton).image hΦ.continuous
  have hsub : outsideBand Ψ ⊆ O := fun y hy ⟨p, hp, e⟩ => by
    subst e
    rw [annulusMap_mem_outsideBand, show p.2 = 1 from hp] at hy
    norm_num at hy
  have hOpc : IsPathConnected O := by
    have hstrip : ∀ (S : Set ℝ), Convex ℝ S → S.Nonempty →
        IsPathConnected (annulusMap Ψ '' (univ ×ˢ S)) := fun S hS hne =>
      ((isPathConnected_univ (X := Circle)).prod (hS.isPathConnected hne)).image hΦ.continuous
    have e : O = (outsideBand Ψ ∪ annulusMap Ψ '' (univ ×ˢ Iio 1)) ∪
        annulusMap Ψ '' (univ ×ˢ Ioi 1) := by
      ext y
      constructor
      · intro hy
        by_cases hW : y ∈ outsideBand Ψ
        · exact Or.inl (Or.inl hW)
        obtain ⟨⟨z, s⟩, -, rfl⟩ := not_not.1 hW
        rcases lt_trichotomy s 1 with h | h | h
        exacts [Or.inl (Or.inr ⟨(z, s), ⟨trivial, h⟩, rfl⟩), (hy ⟨_, h, rfl⟩).elim,
          Or.inr ⟨(z, s), ⟨trivial, h⟩, rfl⟩]
      · rintro ((hy | ⟨p, ⟨-, hp⟩, rfl⟩) | ⟨p, ⟨-, hp⟩, rfl⟩)
        · exact hsub hy
        all_goals
          rintro ⟨p', hp', e⟩
          rw [hΦ.injective e] at hp'
        exacts [(ne_of_lt hp) hp', (ne_of_gt hp) hp']
    rw [e]
    exact (hOc.union (hstrip _ (convex_Iio 1) ⟨0, mem_Iio.2 one_pos⟩)
      ⟨_, hin 0 (Or.inl rfl) 1, (1, 0), ⟨trivial, mem_Iio.2 one_pos⟩, rfl⟩).union
      (hstrip _ (convex_Ioi 1) ⟨2, mem_Ioi.2 one_lt_two⟩)
      ⟨_, Or.inl (hin 2 (Or.inr rfl) 1), (1, 2), ⟨trivial, mem_Ioi.2 one_lt_two⟩, rfl⟩
  obtain ⟨r, hr⟩ := exists_retraction_outsideBand Ψ
  let j : C(↥(outsideBand Ψ), ↥O) := ContinuousMap.inclusion hsub
  have hrj : r.comp j = ContinuousMap.id _ :=
    ContinuousMap.ext fun y => Subtype.ext (hr (j y) y.2)
  have hip : ∀ z, ((j.comp γ₁) z : M) = Φ' (z, 1) := fun z => by
    show annulusMap Ψ (z, 2) = annulusMap Ψ (z, 1 + 1)
    norm_num
  have him : ∀ z, ((j.comp γ₀) z : M) = Φ' (z, -1) := fun z => by
    show annulusMap Ψ (z, 0) = annulusMap Ψ (z, 1 + -1)
    norm_num
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let δp : Path (j (γ₀ 1)) ((j.comp γ₁) 1) := p.map j.continuous
  let δm : Path (j (γ₀ 1)) ((j.comp γ₀) 1) := Path.refl _
  set gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hcp : VanKampen.pushHom (j.comp γ₁) δp gen = FundamentalGroup.map j (γ₀ 1)
      (e ((FreeGroup.map Sum.inl (surfaceRelator 1) * .of (Sum.inr 0)) ^ (δ₁ : ℤ))) := by
    show fundamentalGroupMulEquivOfPath δp.symm (FundamentalGroup.map (j.comp γ₁) 1 gen) = _
    rw [map_comp_apply j γ₁ 1, show FundamentalGroup.map γ₁ 1 gen = circleClass γ₁ from rfl, ← he₁,
      map_fundamentalGroupMulEquivOfPath]
    exact fundamentalGroupMulEquivOfPath_symm_apply δp _
  have hcm : VanKampen.pushHom (j.comp γ₀) δm gen = FundamentalGroup.map j (γ₀ 1)
      (e (.of (Sum.inr 0) ^ (δ₀ : ℤ))) := by
    show fundamentalGroupMulEquivOfPath δm.symm (FundamentalGroup.map (j.comp γ₀) 1 gen) = _
    rw [map_comp_apply j γ₀ 1, show FundamentalGroup.map γ₀ 1 gen = circleClass γ₀ from rfl, ← he₀,
      Path.refl_symm]
    exact fundamentalGroupMulEquivOfPath_refl _
  let ι : C(↥O, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιj : ∀ y, FundamentalGroup.map ι (j (γ₀ 1)) (FundamentalGroup.map j (γ₀ 1) y) =
      FundamentalGroup.map i (γ₀ 1) y := fun y => (map_comp_apply ι j (γ₀ 1) y).symm
  let v : FundamentalGroup M (coreMap Ψ 1) := fromPath (Path.Homotopic.Quotient.mk
    (VanKampen.crossLoop (u₀ := j (γ₀ 1)) hΦ'.continuous (j.comp γ₁) (j.comp γ₀) hip him δp δm))
  refine false_of_injective_outside φ hk f δ₀ δ₁ (v := v) ?_ ?_ (fun {H} _ F h hh => ?_) hker
  · show φ (FundamentalGroup.map i (γ₀ 1) (e _)) = _
    rw [he₀]
    exact hφ
  · have := VanKampen.crossLoop_mul_map_pushHom hΦ' hOpc (by rw [← himg, compl_compl])
      (j.comp γ₁) (j.comp γ₀) hip him δp δm gen
    rw [hcp, hcm, hιj, hιj] at this
    exact this
  · let rO : FundamentalGroup ↥O (j (γ₀ 1)) →* FundamentalGroup ↥(outsideBand Ψ) (γ₀ 1) :=
      mapOfEq r (DFunLike.congr_fun hrj (γ₀ 1))
    have hrjW : ∀ y, rO (FundamentalGroup.map j (γ₀ 1) y) = y := fun y => by
      rw [← mapOfEq_rfl_apply]
      refine (DFunLike.congr_fun (mapOfEq_comp j r rfl (DFunLike.congr_fun hrj (γ₀ 1))
        (DFunLike.congr_fun hrj (γ₀ 1))) y).trans ?_
      simp only [hrj]
      exact DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel (ContinuousMap.HomotopicRel.refl _)
        _) y
    obtain ⟨Ψ', hΨ', -⟩ := VanKampen.exists_monoidHom_of_collar hΦ' hOopen hOpc
      (by rw [← himg, compl_compl]) (j.comp γ₁) (j.comp γ₀) hip him δp δm
      ((F.comp e.symm.toMonoidHom).comp rO) h fun β => by
        obtain ⟨n, rfl⟩ := forall_mem_zpowers_of_homotopyEquiv_circle
          (ContinuousMap.HomotopyEquiv.refl Circle) (circleLoop (ContinuousMap.id Circle))
          ⟨fun t : unitInterval => 2 * Real.pi * (t : ℝ), by fun_prop⟩ (fun t => rfl) (by simp) β
        change h * F (e.symm (rO (VanKampen.pushHom (j.comp γ₁) δp (gen ^ n)))) * h⁻¹ =
          F (e.symm (rO (VanKampen.pushHom (j.comp γ₀) δm (gen ^ n))))
        simp only [map_zpow]
        rw [hcp, hcm, hrjW, hrjW, ← conj_zpow, MulEquiv.symm_apply_apply,
          MulEquiv.symm_apply_apply, hh]
    refine ⟨Ψ', MonoidHom.ext fun w => ?_⟩
    show Ψ' (FundamentalGroup.map i (γ₀ 1) (e w)) = F w
    rw [← hιj]
    refine (DFunLike.congr_fun hΨ' (FundamentalGroup.map j (γ₀ 1) (e w))).trans ?_
    show F (e.symm (rO (FundamentalGroup.map j (γ₀ 1) (e w)))) = F w
    rw [hrjW, MulEquiv.symm_apply_apply]

end Manifold3.SeifertIsotopy

end
