/-
Cyclic Alexander modules along maps of fundamental groups.
-/
import Canon.Lemmas.TopologicalTheories.Rank.InfectionModule.Loops
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# Transfer of a cyclic Alexander module

Crossed homomorphisms are homomorphisms to affine maps. So a surjection of fundamental groups
through which all homomorphisms with commuting values on the loop factor carries a cyclic
Alexander module back, and the property only depends on the free homotopy class of the loop.

## Main results

* `FarTopology.Rank.InfectionModule.hasCyclicRootModule_of_factors`: the transfer.
* `FarTopology.Rank.InfectionModule.hasCyclicRootModule_of_homotopic`: invariance.
-/

open Function Multiplicative MonoidAlgebra

noncomputable section

namespace FarTopology.Rank.InfectionModule

variable {G : Type} [Group G] {A : Type} [AddCommGroup A]
  [Module (MonoidAlgebra ℂ (Multiplicative ℤ)) A] {d : G →* Multiplicative ℤ} {c : G → A}
  (hc : ∀ g h, c (g * h) = c g + single (d g) (1 : ℂ) • c h)

/-- Monomials act invertibly. -/
theorem single_smul_single_smul (m n : Multiplicative ℤ) (y : A) :
    single m (1 : ℂ) • single n (1 : ℂ) • y = single (m * n) (1 : ℂ) • y := by
  rw [smul_smul, single_mul_single, mul_one]

/-- The action of the monomial of degree zero. -/
theorem single_one_smul (y : A) : single (1 : Multiplicative ℤ) (1 : ℂ) • y = y := by
  rw [← one_def, one_smul]

include hc

/-- A crossed homomorphism is zero at one. -/
theorem crossed_one : c 1 = 0 := by
  have h := hc 1 1
  rw [one_mul, map_one, single_one_smul] at h
  exact left_eq_add.1 h

/-- The value at a conjugate of an element of degree zero. -/
theorem crossed_conj (g : G) {h : G} (hh : d h = 1) :
    c (g * h * g⁻¹) = single (d g) (1 : ℂ) • c h := by
  have h1 := hc g g⁻¹
  rw [mul_inv_cancel, crossed_one hc] at h1
  rw [hc, map_mul, hh, mul_one, hc, add_right_comm, ← h1, zero_add]

/-- The affine maps of a crossed homomorphism. -/
def affineHom : G →* Equiv.Perm A where
  toFun g :=
    { toFun := fun y => c g + single (d g) (1 : ℂ) • y
      invFun := fun y => single (d g)⁻¹ (1 : ℂ) • (y - c g)
      left_inv := fun y => by
        simp only [add_sub_cancel_left, single_smul_single_smul, inv_mul_cancel, single_one_smul]
      right_inv := fun y => by
        simp only [single_smul_single_smul, mul_inv_cancel, single_one_smul, add_sub_cancel] }
  map_one' := Equiv.ext fun y => by
    show c 1 + single (d 1) (1 : ℂ) • y = y
    rw [crossed_one hc, map_one, single_one_smul, zero_add]
  map_mul' g h := Equiv.ext fun y => by
    show c (g * h) + single (d (g * h)) (1 : ℂ) • y =
      c g + single (d g) (1 : ℂ) • (c h + single (d h) (1 : ℂ) • y)
    rw [hc, smul_add, single_smul_single_smul, map_mul, add_assoc]

/-- The value is the image of zero. -/
theorem affineHom_apply_zero (g : G) : affineHom hc g 0 = c g := by
  show c g + single (d g) (1 : ℂ) • (0 : A) = c g
  rw [smul_zero, add_zero]

/-- Elements of degree zero act by commuting translations. -/
theorem commute_affineHom {g h : G} (hg : d g = 1) (hh : d h = 1) :
    Commute (affineHom hc g) (affineHom hc h) := Equiv.ext fun y => by
  show c g + single (d g) (1 : ℂ) • (c h + single (d h) (1 : ℂ) • y) =
    c h + single (d h) (1 : ℂ) • (c g + single (d g) (1 : ℂ) • y)
  simp only [hg, hh, single_one_smul]
  abel

omit hc in
/-- **Transfer.** A surjection through which every homomorphism with commuting values over the
powers of the loop factors carries a cyclic module back. -/
theorem hasCyclicRootModule_of_factors {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {α : C(Circle, M)} {β : C(Circle, N)} (r : FundamentalGroup M (α 1) →* FundamentalGroup N (β 1))
    (hr : Surjective r) (hα : r (loopClass α) = loopClass β)
    (hfac : ∀ (H : Type) [Group H] (φ : FundamentalGroup M (α 1) →* H),
      (∀ g g', r g ∈ Subgroup.zpowers (loopClass β) → r g' ∈ Subgroup.zpowers (loopClass β) →
        Commute (φ g) (φ g')) → ∃ Ψ : FundamentalGroup N (β 1) →* H, φ = Ψ.comp r)
    (h : HasCyclicRootModule N β) : HasCyclicRootModule M α := by
  obtain ⟨d, hd, hdβ, hall, c₀, hc₀, hc₀β⟩ := h
  refine ⟨d.comp r, hd.comp hr, by rw [MonoidHom.comp_apply, hα, hdβ], fun A _ _ c hc => ?_,
    c₀ ∘ r, fun g g' => (congrArg c₀ (map_mul r g g')).trans (hc₀ _ _),
    (congrArg c₀ hα).trans hc₀β⟩
  have hdeg : ∀ g, r g ∈ Subgroup.zpowers (loopClass β) → d.comp r g = 1 := fun g ⟨n, hn⟩ => by
    rw [MonoidHom.comp_apply, ← hn, map_zpow, hdβ, one_zpow]
  obtain ⟨Ψ, hΨ⟩ := hfac (Equiv.Perm A) (affineHom hc) fun g g' hg hg' =>
    commute_affineHom hc (hdeg g hg) (hdeg g' hg')
  set c' : FundamentalGroup N (β 1) → A := fun y => Ψ y 0
  have hcc : ∀ g, c' (r g) = c g := fun g => by
    rw [← affineHom_apply_zero hc g, hΨ]
    rfl
  have hc' : ∀ y y', c' (y * y') = c' y + single (d y) (1 : ℂ) • c' y' := fun y y' => by
    obtain ⟨g, rfl⟩ := hr y
    obtain ⟨g', rfl⟩ := hr y'
    rw [← map_mul, hcc, hcc, hcc, hc]
    rfl
  obtain ⟨hann, hzero⟩ := hall A c' hc'
  rw [← hα, hcc] at hann hzero
  exact ⟨hann, fun h0 g hg => hcc g ▸ hzero h0 (r g) hg⟩

omit hc in
/-- **Invariance under free homotopy.** -/
theorem hasCyclicRootModule_of_homotopic {M : Type} [TopologicalSpace M] {α α' : C(Circle, M)}
    (hαα' : α.Homotopic α') (h : HasCyclicRootModule M α) : HasCyclicRootModule M α' := by
  obtain ⟨F⟩ := id hαα'
  have hrep : ∀ γ : C(Circle, M), FundamentalGroup.RepresentsLoop (loopClass γ) γ :=
    fun γ => FundamentalGroup.representsLoop_circleClass γ
  obtain ⟨a, ha⟩ := isConj_iff.1 (((FundamentalGroup.representsLoop_mulEquivOfPath_iff
    (F.evalAt 1)).2 ((hrep α).of_homotopic hαα')).isConj (hrep α'))
  set Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath (F.evalAt 1)
  obtain ⟨d, hd, hdα, hall, c₀, hc₀, hc₀α⟩ := h
  set e : FundamentalGroup M (α' 1) →* FundamentalGroup M (α 1) := Φ.symm.toMonoidHom
  have heq : e (loopClass α') = e a * loopClass α * (e a)⁻¹ := by
    rw [← ha, map_mul, map_mul, map_inv]
    exact congrArg (fun y => e a * y * (e a)⁻¹) (Φ.symm_apply_apply _)
  have hdα' : d (e (loopClass α')) = 1 := by
    rw [heq, map_mul, map_mul, hdα, mul_one, map_inv, mul_inv_cancel]
  have hv : ∀ (A : Type) [AddCommGroup A] [Module (MonoidAlgebra ℂ (Multiplicative ℤ)) A]
      (c : FundamentalGroup M (α 1) → A),
      (∀ g g', c (g * g') = c g + single (d g) (1 : ℂ) • c g') →
        c (e (loopClass α')) = single (d (e a)) (1 : ℂ) • c (loopClass α) :=
    fun A _ _ c hc => by rw [heq, crossed_conj hc _ hdα]
  refine ⟨d.comp e, hd.comp Φ.symm.surjective, hdα', fun A _ _ c hc => ?_,
    fun g => single (d (e a))⁻¹ (1 : ℂ) • c₀ (e g), fun g g' => ?_, ?_⟩
  · set c' : FundamentalGroup M (α 1) → A := fun g => c (Φ g) with hc'def
    have hec : ∀ g, c' (e g) = c g := fun g => congrArg c (Φ.apply_symm_apply g)
    have hde : ∀ g, d.comp e (Φ g) = d g := fun g => congrArg d (Φ.symm_apply_apply g)
    have hc' : ∀ g g', c' (g * g') = c' g + single (d g) (1 : ℂ) • c' g' := fun g g' => by
      simp only [c', map_mul, hc, hde]
    obtain ⟨hann, hzero⟩ := hall A c' hc'
    have hval := hv A c' hc'
    rw [hec] at hval
    refine ⟨by rw [hval, smul_comm, hann, smul_zero], fun h0 g hg => ?_⟩
    rw [← hec]
    refine hzero ?_ _ hg
    have h1 := congrArg (single (d (e a))⁻¹ (1 : ℂ) • ·) (hval.symm.trans h0)
    simpa [single_smul_single_smul, single_one_smul] using h1
  · simp only [map_mul, MonoidHom.comp_apply, hc₀, smul_add]
    rw [smul_comm]
  · show single (d (e a))⁻¹ (1 : ℂ) • c₀ (e (loopClass α')) = 1
    rw [hv _ c₀ hc₀, hc₀α, single_smul_single_smul, inv_mul_cancel, single_one_smul]

end FarTopology.Rank.InfectionModule

end
