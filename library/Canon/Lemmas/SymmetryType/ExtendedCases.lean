/-
The extended symmetry group by cases is the pullback.
-/
import Canon.Lemmas.SymmetryType.ExtendedKernel
import Canon.Lemmas.SymmetryType.PinThree
import Canon.Lemmas.SymmetryType.ReflectionLiftSpin
import Canon.Lemmas.SymmetryType.SpinCover.MatrixPinGroup

/-!
# The extended symmetry group by cases is the pullback

Freed and Hopkins define the extended symmetry group `Ĥ` of a symmetry type `(H, ρ)` with internal
symmetries `K` by cases: `(Pin⁺ₙ × K)/⟨(-1, k₀)⟩` if `ρ(H) = SO(n)`, and the pullback of
`ρ_{n+3} : H_{n+3} → O(n + 3)` along `(ε, A) ↦ diag(A, ε·I₃)` otherwise
(`SymmetryType.IsExtendedSymmetryGroup`). The pullback is the right group in the first case too
(`SymmetryType.Stabilization.exists_isExtendedSymmetryGroup_iff`): the class of `[g, k]` is the
element `([g a₁ a₂ a₃, 1] k, (det g, g))`, for the three further coordinates `a₁, a₂, a₃`.
-/

open Matrix CliffordAlgebra

universe u v

noncomputable section

namespace SymmetryType

open IsExtendedSymmetryGroup

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}

/-- The sign of an orthogonal matrix is its determinant. -/
theorem coe_detSign {n : ℕ} (A : orthogonalGroup (Fin n) ℝ) :
    ((detSign n A : ℤ) : ℝ) = (A : Matrix (Fin n) (Fin n) ℝ).det := by
  show (((if (A : Matrix (Fin n) (Fin n) ℝ).det = 1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ) = _
  split_ifs with h
  · simp [h]
  · simp [(mul_self_eq_one_iff.1 (det_mul_det_of_orthogonal A)).resolve_left h]

namespace IsExtendedSymmetryGroup.IsPinExtension

variable {n : ℕ} {H : Type u} [Group H] {ρ : H →* orthogonalGroup (Fin n) ℝ}
  {s : spinOfPinPlus n →* H} {G G' : Type*} [Group G] [Group G'] {j : H →* G} {j' : H →* G'}
  {ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ} {ρhat' : G' →* ℤˣ × orthogonalGroup (Fin n) ℝ}

/-- An isomorphism carries an extension by the group `Pin⁺ₙ` to another one. -/
theorem congr (h : IsPinExtension ρ s j ρhat) (e : G ≃* G') (hρ : ∀ y, ρhat' (e y) = ρhat y)
    (hj : ∀ x, e (j x) = j' x) : IsPinExtension ρ s j' ρhat' := by
  obtain ⟨hs, hc, q, hq, hker, hρq, hjq⟩ := h
  refine ⟨hs, hc, e.toMonoidHom.comp q, e.surjective.comp hq, fun g k => ?_, fun g k => ?_,
    fun g k => ?_⟩
  · rw [← hker]
    exact e.map_eq_one_iff
  · exact (hρ _).trans (hρq g k)
  · exact (hj _).symm.trans (congrArg e (hjq g k))

/-- The extension of `H` by the group `Pin⁺ₙ` is unique up to isomorphism. -/
theorem exists_mulEquiv (hdet : ∀ x, (ρ x : Matrix (Fin n) (Fin n) ℝ).det = 1)
    (h : IsPinExtension ρ s j ρhat) (h' : IsPinExtension ρ s j' ρhat') :
    ∃ e : G ≃* G', (∀ y, ρhat' (e y) = ρhat y) ∧ ∀ x, e (j x) = j' x := by
  obtain ⟨hs, -, q, hq, hker, hρ, hj⟩ := h
  obtain ⟨-, -, q', hq', hker', hρ', hj'⟩ := h'
  have hk : q.ker = q'.ker := by
    ext ⟨g, k⟩
    exact (hker g k).trans (hker' g k).symm
  let e : G ≃* G' := (QuotientGroup.quotientKerEquivOfSurjective q hq).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective q' hq'))
  have he : ∀ x, e (q x) = q' x := fun x => by
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective q hq).symm (q x) = QuotientGroup.mk x :=
      (MulEquiv.symm_apply_eq _).2 rfl
    rw [MulEquiv.trans_apply, h1]
    rfl
  refine ⟨e, fun y => ?_, fun x => ?_⟩
  · obtain ⟨⟨g, k⟩, rfl⟩ := hq y
    rw [he, hρ, hρ']
  · obtain ⟨g, hg⟩ := exists_pinPlusCover_eq (ρ x)
    let z : spinOfPinPlus n := ⟨g, (mem_spinOfPinPlus_iff_det g).2 (by rw [hg, hdet])⟩
    let k : ρ.ker := ⟨(s z)⁻¹ * x, MonoidHom.mem_ker.2 (by
      rw [map_mul, map_inv, hs, hg, inv_mul_cancel])⟩
    have hx : x = s z * k := (mul_inv_cancel_left _ _).symm
    rw [hx, hj, hj', he]

end IsExtendedSymmetryGroup.IsPinExtension

namespace Stabilization

variable (T : S.Stabilization)

/-- If the image of `H` is `SO(n)`, the image of `H_{n+k}` is `SO(n + k)`. -/
theorem det_ρ_eq_one (hS : ∀ h, (S.ρ h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det = 1) (k : ℕ)
    (h : T.group k) : (T.ρ k h : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ).det = 1 := by
  induction k with
  | zero =>
    obtain ⟨x, rfl⟩ := T.equiv.surjective h
    rw [T.ρ_equiv]
    exact hS x
  | succ k ih =>
    let r : Fin (m + 1 + k) → ℝ := Pi.single ⟨0, by omega⟩ 1
    have hr : r ⬝ᵥ r = 1 := by simp [r]
    let A : orthogonalGroup (Fin (m + 1 + k)) ℝ := ⟨_, reflectionIn_mem hr⟩
    have hA : (A : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ).det = -1 := det_reflectionIn hr
    refine (mul_self_eq_one_iff.1 (det_mul_det_of_orthogonal (T.ρ (k + 1) h))).resolve_right
      fun hd => ?_
    obtain ⟨g, hg⟩ := T.exists_ρ_eq_of_det_eq_one (k + 1)
      (orthogonalGroup.succEmbedding _ A * T.ρ (k + 1) h) (by
        rw [Submonoid.coe_mul, det_mul]
        exact (congrArg₂ (· * ·) ((orthogonalGroup.det_succEmbedding A).trans hA) hd).trans
          (by norm_num))
    obtain ⟨x, ⟨-, hx⟩, -⟩ := T.existsUnique_incl_eq k (g * h⁻¹) A (by
      rw [map_mul, hg, map_inv, mul_inv_cancel_right])
    have h1 := ih x
    rw [hx, hA] at h1
    norm_num at h1

/-- The homomorphism `g ↦ ([g a₁ a₂ a₃, 1], (det g, g))` from `Pin⁺ₙ` to the extended symmetry
group, whose image commutes with the internal symmetries. -/
theorem exists_pinHom : ∃ p : pinPlus (m + 1) →* T.extendedGroup 0,
    (∀ g, T.extendedHom 0 (p g) = (detSign _ (pinPlusCover _ g), pinPlusCover _ g)) ∧
      ∀ g y, T.extendedHom 0 y = 1 → p g * y = y * p g := by
  obtain ⟨q, ⟨hq, hK⟩, -⟩ := T.existsUnique_spinProduct 3 (by omega)
  have hspin : ∀ g, pinThree (m + 1) g ∈ spinOfPinPlus (m + 1 + 3) := fun g => by
    rw [mem_spinOfPinPlus_iff_det, pinPlusCover_pinThree, coe_signBlock, det_blockDiagThree,
      coe_detSign]
    have h := det_mul_det_of_orthogonal (pinPlusCover (m + 1) g)
    generalize (pinPlusCover (m + 1) g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det = d at h ⊢
    linear_combination (d ^ 2 + 1) * h
  let f : pinPlus (m + 1) →* T.group 3 × ℤˣ × orthogonalGroup (Fin (m + 1)) ℝ :=
    (q.comp ((MonoidHom.inl _ _).comp ((pinThree (m + 1)).codRestrict _ hspin))).prod
      (((detSign _).prod (MonoidHom.id _)).comp (pinPlusCover (m + 1)))
  refine ⟨f.codRestrict (T.extendedGroup 0) fun g => (hq _ _).trans (pinPlusCover_pinThree g),
    fun g => rfl, fun g y hy => T.extendedFst_injective 0 ?_⟩
  rw [map_mul, map_mul]
  refine centralisesKer_spinProduct hK _ _ ?_
  exact (T.ρ_extendedFst 0 y).trans (by rw [hy, map_one])

/-- An element that conjugates the matrices `diag(A, I₃)` to themselves does so with the matrices
`diag(A, -I₃)`. -/
theorem commute_signBlock {n : ℕ} {W : orthogonalGroup (Fin (n + 3)) ℝ}
    (hW : ∀ A, Commute W (signBlock n (1, A))) (p : ℤˣ × orthogonalGroup (Fin n) ℝ) :
    Commute W (signBlock n p) := by
  have hneg : signBlock n (-1, 1) = -signBlock n (1, -1) := by
    refine Subtype.ext ?_
    show blockDiagThree 1 (((-1 : ℤˣ) : ℤ) : ℝ) = -blockDiagThree (-1) (((1 : ℤˣ) : ℤ) : ℝ)
    simp only [blockDiagThree, reindex_apply, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, one_smul, neg_smul]
    have h := fromBlocks_neg (-1 : Matrix (Fin n) (Fin n) ℝ) 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    rw [neg_neg, neg_zero, neg_zero] at h
    rw [← h]
    rfl
  have hp : p = (p.1, 1) * (1, p.2) := Prod.ext (mul_one _).symm (one_mul _).symm
  rw [hp, map_mul]
  refine Commute.mul_right ?_ (hW _)
  rcases Int.units_eq_one_or p.1 with h | h
  · rw [h]
    exact hW 1
  · rw [h, hneg]
    exact (hW _).neg_right

/-- If `ρ` is surjective, the groups of the second case are the groups isomorphic to the pullback,
with the homomorphism from `H` for any one choice of the conjugating element. -/
theorem isPullbackExtension_iff (hS : Function.Surjective S.ρ) {P : T.group 3}
    {i : H →* T.extendedGroup 0} (hi : ∀ x, T.extendedHom 0 (i x) = (1, S.ρ x))
    (hP : ∀ x, T.extendedFst 0 (i x) = P * T.inclThree 0 (T.equiv x) * P⁻¹) {G : Type*} [Group G]
    (j : H →* G) (ρhat : G →* ℤˣ × orthogonalGroup (Fin (m + 1)) ℝ) :
    IsPullbackExtension T j ρhat ↔ ∃ e : T.extendedGroup 0 ≃* G,
      (∀ y, ρhat (e y) = T.extendedHom 0 y) ∧ ∀ x, e (i x) = j x := by
  refine ⟨?_, fun ⟨e, he, hj⟩ => ⟨e, P, he, fun x => ⟨i x, hj x, hi x, hP x⟩⟩⟩
  rintro ⟨e, P', he, hj⟩
  have hW : ∀ p, Commute (T.ρ 3 (P' * P⁻¹)) (signBlock (m + 1) p) := commute_signBlock fun A => by
    obtain ⟨x, rfl⟩ := hS A
    obtain ⟨y, -, hy, hyP⟩ := hj x
    have h1 : T.ρ 3 (P * T.inclThree 0 (T.equiv x) * P⁻¹) = signBlock (m + 1) (1, S.ρ x) := by
      rw [← hP]
      exact (T.ρ_extendedFst 0 (i x)).trans (congrArg _ (hi x))
    have h2 : T.ρ 3 (P' * T.inclThree 0 (T.equiv x) * P'⁻¹) = signBlock (m + 1) (1, S.ρ x) := by
      refine Eq.trans (congrArg _ hyP.symm) ?_
      exact (T.ρ_extendedFst 0 y).trans (congrArg _ hy)
    show T.ρ 3 (P' * P⁻¹) * signBlock (m + 1) (1, S.ρ x) =
      signBlock (m + 1) (1, S.ρ x) * T.ρ 3 (P' * P⁻¹)
    nth_rewrite 1 [← h1]
    rw [← h2, ← map_mul, ← map_mul]
    congr 1
    group
  let c : T.group 3 × ℤˣ × orthogonalGroup (Fin (m + 1)) ℝ := (P' * P⁻¹, 1)
  have hc : c ∈ Subgroup.normalizer (T.extendedGroup 0 : Set _) := by
    rw [Subgroup.mem_normalizer_iff]
    intro y
    show T.ρ 3 y.1 = signBlock (m + 1) y.2 ↔
      T.ρ 3 (P' * P⁻¹ * y.1 * (P' * P⁻¹)⁻¹) = signBlock (m + 1) (1 * y.2 * 1⁻¹)
    rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, inv_one, one_mul, mul_one, ← (hW _).eq,
      mul_right_inj]
  let γ : MulAut (T.extendedGroup 0) := (T.extendedGroup 0).normalizerMonoidHom ⟨c, hc⟩
  have hγ : ∀ y, T.extendedHom 0 (γ y) = T.extendedHom 0 y := fun y => by
    show 1 * T.extendedHom 0 y * 1⁻¹ = _
    rw [one_mul, inv_one, mul_one]
  refine ⟨MulEquiv.trans γ e, fun y => (he _).trans (hγ y), fun x => ?_⟩
  obtain ⟨y, hy, -, hyP⟩ := hj x
  rw [← hy]
  refine congrArg e (T.extendedFst_injective 0 ?_)
  refine Eq.trans ?_ hyP.symm
  show P' * P⁻¹ * T.extendedFst 0 (i x) * (P' * P⁻¹)⁻¹ = P' * T.inclThree 0 (T.equiv x) * P'⁻¹
  rw [hP]
  group

/-- If the image of `ρ` is not `SO(n)`, the homomorphism `ρ` is surjective. -/
theorem surjective_ρ_of_range_ne (hS : Set.range (fun h : H =>
    (S.ρ h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) ≠
      (specialOrthogonalGroup (Fin (m + 1)) ℝ : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))) :
    Function.Surjective S.ρ := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, (S.ρ x : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det ≠ 1 := by
    by_contra! hdet
    refine hS (Set.Subset.antisymm ?_ fun A hA => S.specialOrthogonal_le A hA)
    rintro _ ⟨x, rfl⟩
    exact mem_specialOrthogonalGroup_iff.2 ⟨(S.ρ x).2, hdet x⟩
  have h0 := (mul_self_eq_one_iff.1 (det_mul_det_of_orthogonal (S.ρ x₀))).resolve_left hx₀
  intro A
  rcases mul_self_eq_one_iff.1 (det_mul_det_of_orthogonal A) with hA | hA
  · obtain ⟨x, hx⟩ := S.specialOrthogonal_le A (mem_specialOrthogonalGroup_iff.2 ⟨A.2, hA⟩)
    exact ⟨x, Subtype.ext hx⟩
  · obtain ⟨x, hx⟩ := S.specialOrthogonal_le (A * S.ρ x₀ : orthogonalGroup _ ℝ)
      (mem_specialOrthogonalGroup_iff.2 ⟨(A * S.ρ x₀).2, by
        rw [Submonoid.coe_mul, det_mul, hA, h0]; norm_num⟩)
    exact ⟨x * x₀⁻¹, by rw [map_mul, map_inv, Subtype.ext hx, mul_inv_cancel_right]⟩

/-- If the image of `ρ` is `SO(n)`, the pullback is the quotient `(Pin⁺ₙ × K)/⟨(-1, k₀)⟩`, by the
product of a homomorphism `p` from `Pin⁺ₙ` and of the inclusion `i`. -/
theorem isPinExtension_extendedHom {p : pinPlus (m + 1) →* T.extendedGroup 0}
    {i : H →* T.extendedGroup 0} {s : spinOfPinPlus (m + 1) →* H}
    (hp : ∀ g, T.extendedHom 0 (p g) = (detSign _ (pinPlusCover _ g), pinPlusCover _ g))
    (hi : Function.Injective i) (hρ : ∀ x, T.extendedHom 0 (i x) = (1, S.ρ x))
    (hker : ∀ y, (T.extendedHom 0 y).1 = 1 → ∃ x, i x = y)
    (hcomm : ∀ g (κ : S.ρ.ker), Commute (p g) (i κ)) (hs : ∀ z, i (s z) = p z)
    (hsρ : ∀ z, S.ρ (s z) = pinPlusCover _ z) (hsc : ∀ z, S.ρ.CentralisesKer (s z))
    (hdet : ∀ x, (S.ρ x : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det = 1) :
    IsPinExtension S.ρ s i (T.extendedHom 0) := by
  refine ⟨hsρ, fun z κ => hsc z κ κ.2, p.noncommCoprod (i.comp S.ρ.ker.subtype) hcomm, fun y => ?_,
    fun g κ => ?_, fun g κ => ?_, fun z κ => ?_⟩
  · obtain ⟨g, hg⟩ := exists_pinPlusCover_eq (T.extendedHom 0 y).2
    have h1 : T.extendedHom 0 (p g) = T.extendedHom 0 y := by
      rw [hp, hg]
      refine Prod.ext (Units.ext (Int.cast_injective (α := ℝ) ?_)) rfl
      have h2 := T.det_ρ_eq_one hdet 3 (T.extendedFst 0 y)
      have h3 : (signBlock (m + 1) (T.extendedHom 0 y) :
        Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ).det = 1 := T.ρ_extendedFst 0 y ▸ h2
      rw [coe_signBlock, det_blockDiagThree] at h3
      rw [coe_detSign]
      rcases Int.units_eq_one_or (T.extendedHom 0 y).1 with h | h <;> rw [h] at h3 ⊢ <;>
        simp at h3 ⊢ <;> linarith
    obtain ⟨x, hx⟩ := hker ((p g)⁻¹ * y) (by rw [map_mul, map_inv, h1, inv_mul_cancel]; rfl)
    have hx1 : S.ρ x = 1 := by
      have h := hρ x
      rw [hx, map_mul, map_inv, h1, inv_mul_cancel] at h
      exact (congrArg Prod.snd h).symm
    exact ⟨(g, ⟨x, hx1⟩), (congrArg _ hx).trans (mul_inv_cancel_left _ _)⟩
  · have hb : p (pinPlusNegOne (m + 1)) * p (pinPlusNegOne (m + 1)) = 1 := by
      rw [← map_mul, show (pinPlusNegOne (m + 1) : pinPlus (m + 1)) * pinPlusNegOne (m + 1) = 1
        from pinPlus_ext ((neg_mul_neg _ _).trans (one_mul _)), map_one]
    show p g * i κ = 1 ↔ _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hg : pinPlusCover (m + 1) g = 1 := by
        have h1 := congrArg (fun y => (T.extendedHom 0 y).2) h
        simp only [map_mul, hp, hρ, MonoidHom.mem_ker.1 κ.2, map_one] at h1
        exact (mul_one _).symm.trans h1
      rcases eq_one_or_eq_neg_one_of_pinPlusCover_eq_one hg with rfl | rfl
      · rw [map_one, one_mul] at h
        rw [hi (h.trans (map_one i).symm)]
        exact one_mem _
      · have h1 : (κ : H) = s (spinNegOne (m + 1)) := hi ((eq_inv_of_mul_eq_one_right h).trans
          ((inv_eq_of_mul_eq_one_right hb).trans (hs (spinNegOne (m + 1))).symm))
        rw [h1]
        exact Subgroup.mem_zpowers _
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
      have h1 : (pinPlusNegOne (m + 1) : pinPlus (m + 1)) ^ k = g := congrArg Prod.fst hk
      have h2 : s (spinNegOne (m + 1)) ^ k = κ := congrArg Prod.snd hk
      rw [← h1, ← h2, map_zpow, map_zpow, hs]
      exact ((Commute.refl _).mul_zpow k).symm.trans ((congrArg (· ^ k) hb).trans (one_zpow k))
  · show T.extendedHom 0 (p g * i κ) = _
    rw [map_mul, hp, hρ, MonoidHom.mem_ker.1 κ.2]
    exact mul_one _
  · rw [map_mul, hs]
    rfl

/-- **The extended symmetry group by cases is the pullback**: for some homomorphism `s` from the
spin group to `H` over the covering of `SO(n)` by elements that commute with the internal
symmetries, and some homomorphism `i` from `H` to the pullback, a group `G` with homomorphisms `j`
from `H` and `ρ̂` to `{±1} × O(n)` is the extended symmetry group exactly when some isomorphism from
the pullback to `G` carries `i` to `j` and the projection to `ρ̂`. For `n ≥ 3` the homomorphism `s`
is the only one with these properties (`SymmetryType.spinHom_unique`). -/
theorem exists_isExtendedSymmetryGroup_iff :
    ∃ (s : spinOfPinPlus (m + 1) →* H) (i : H →* T.extendedGroup 0),
      (∀ z, S.ρ (s z) = pinPlusCover _ z) ∧ (∀ z, S.ρ.CentralisesKer (s z)) ∧
        ∀ (G : Type v) [Group G] (j : H →* G)
          (ρhat : G →* ℤˣ × orthogonalGroup (Fin (m + 1)) ℝ),
          IsExtendedSymmetryGroup S T s j ρhat ↔ ∃ e : T.extendedGroup 0 ≃* G,
            (∀ y, ρhat (e y) = T.extendedHom 0 y) ∧ ∀ x, e (i x) = j x := by
  obtain ⟨P, i₀, hi₀, -, hρ₀, hs₀, hP⟩ := T.exists_extendedGroup_hom_eq_conj 0
  obtain ⟨p, hp, hc⟩ := T.exists_pinHom
  let i : H →* T.extendedGroup 0 := i₀.comp T.equiv.toMonoidHom
  have hi : Function.Injective i := hi₀.comp T.equiv.injective
  have hρ : ∀ x, T.extendedHom 0 (i x) = (1, S.ρ x) := fun x =>
    (hρ₀ _).trans (congrArg _ (T.ρ_equiv x))
  have hker : ∀ y, (T.extendedHom 0 y).1 = 1 → ∃ x, i x = y := fun y hy => by
    obtain ⟨x, hx⟩ := hs₀ y hy
    exact ⟨T.equiv.symm x, (congrArg i₀ (T.equiv.apply_symm_apply x)).trans hx⟩
  have hmem : ∀ z : spinOfPinPlus (m + 1), p z ∈ i.range := fun z =>
    hker _ (by rw [hp]; exact if_pos ((mem_spinOfPinPlus_iff_det _).1 z.2))
  let s : spinOfPinPlus (m + 1) →* H := (MonoidHom.ofInjective hi).symm.toMonoidHom.comp
    ((p.comp (spinOfPinPlus (m + 1)).subtype).codRestrict i.range hmem)
  have hs : ∀ z, i (s z) = p z := fun z =>
    congrArg Subtype.val ((MonoidHom.ofInjective hi).apply_symm_apply _)
  have hsρ : ∀ z, S.ρ (s z) = pinPlusCover _ z := fun z => by
    have h := hρ (s z)
    rw [hs, hp] at h
    exact (congrArg Prod.snd h).symm
  have hcomm : ∀ g (κ : S.ρ.ker), Commute (p g) (i κ) := fun g κ =>
    hc _ _ (by rw [hρ, MonoidHom.mem_ker.1 κ.2]; rfl)
  have hsc : ∀ z, S.ρ.CentralisesKer (s z) := fun z κ hκ => hi (by
    rw [map_mul, map_mul, hs]
    exact hcomm z ⟨κ, hκ⟩)
  refine ⟨s, i, hsρ, hsc, fun G _ j ρhat => ?_⟩
  by_cases hS : Set.range (fun h : H => (S.ρ h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) =
    (specialOrthogonalGroup (Fin (m + 1)) ℝ : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
  · have hdet : ∀ x, (S.ρ x : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det = 1 := fun x =>
      (mem_specialOrthogonalGroup_iff.1 (hS.subset ⟨x, rfl⟩)).2
    have hpin := T.isPinExtension_extendedHom hp hi hρ hker hcomm hs hsρ hsc hdet
    exact ⟨fun h => hpin.exists_mulEquiv hdet (h.isPinExtension hS),
      fun ⟨e, he, hj⟩ => ⟨fun _ => hpin.congr e he hj, fun h => (h hS).elim⟩⟩
  · have h := T.isPullbackExtension_iff (surjective_ρ_of_range_ne hS) hρ (fun x => hP (T.equiv x)) j
      ρhat
    exact ⟨fun h' => h.1 (h'.isPullbackExtension hS),
      fun h' => ⟨fun h0 => (hS h0).elim, fun _ => h.2 h'⟩⟩

end Stabilization

end SymmetryType

end
