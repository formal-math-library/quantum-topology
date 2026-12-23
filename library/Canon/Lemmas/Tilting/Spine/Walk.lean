/-
The walk over the alcoves: strong linkage for the indecomposable tilting modules of regular
highest weight, and the summand statement of Sawin's Theorem 2.
-/
import Canon.Lemmas.RootSystem.Walls.LowerWall
import Canon.Lemmas.RootSystem.Walls.Maps
import Canon.Lemmas.RootSystem.Walls.Reflection
import Canon.Lemmas.RootSystem.ScaledFormPos
import Canon.Lemmas.RootSystem.Voronoi
import Canon.Lemmas.RootSystem.WeylMultiplicityCount
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.Tilting.Character.Alcove
import Canon.Lemmas.Tilting.Linkage.Principle
import Canon.Lemmas.Tilting.General.SimpleWeyl
import Canon.Lemmas.Tilting.General.Existence
import Canon.Lemmas.Tilting.Spine.Translation

/-!
# The walk over the alcoves

Let `C` be the Cartan datum of a simple Lie algebra, `ζ = s ^ C.index` a unit of a field of
characteristic zero and `ℓ` the order of `ζ ^ 2`, such that the Weyl alcove at `ℓ` contains `0`
and its upper wall carries a dominant weight.  A dominant weight `x` is regular when `x + ρ`
lies on no wall of the linkage relation at `ℓ`.

* `Tilting.stronglyLinkedAt_of_isRegularAt`: every Weyl factor of the indecomposable tilting
  module `T(x)` of a regular dominant highest weight `x` is strongly linked to `x`.
* `Tilting.exists_iso_prod_tensorObj_of_not_mem_alcove`: if moreover `x` is outside the Weyl
  alcove, then `T(x)` is a direct summand of `T(a) ⊗ T(γ)` for a dominant weight `a` with
  `a + ρ` on a wall and a dominant weight `γ` (Sawin, proof of Theorem 2).

Both are proved together by induction on the length of `x + ρ`: a regular dominant weight
outside the alcove lies above a wall of its alcove that carries a dominant weight `a`; its
mirror image `ν` in that wall is regular, dominant and shorter; the corrected form of Sawin's
Lemma 11 (`Tilting.exists_iso_prod_tensorObj_of_stronglyLinkedAt`) passes strong linkage from
`T(ν)` to `T(a)` and from `T(a)` to `T(x)`.  In the alcove `T(x)` is the Weyl module.
-/

universe u

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

variable [DecidableEq I]

/-- The mirror image in a wall through `a + ρ` of a point that no wall separates strictly from
`a + ρ` is not separated from `a + ρ` either. -/
theorem NotSeparatedAt.of_eq_wallReflection (hC : C.IsFiniteType) {ℓ : ℕ} {β : I → ℤ} {n : ℤ}
    (h : C.IsWallAt ℓ β n) {a x ν : I → ℤ} (hax : C.NotSeparatedAt ℓ a x)
    (ha : C.corootPairing β (a + C.rho) = n)
    (hν : ν + C.rho = C.wallReflection β n (x + C.rho)) : C.NotSeparatedAt ℓ a ν := by
  have h1 := hax.dotAction hC (C.wallReflection_mem_linkageMaps h.1.1 h.2)
  have h2 : C.dotAction (C.wallReflection β n) a = a := by
    rw [CartanDatum.dotAction, wallReflection_of_corootPairing_eq ha, add_sub_cancel_right]
  have h3 : C.dotAction (C.wallReflection β n) x = ν := by
    rw [CartanDatum.dotAction, ← hν, add_sub_cancel_right]
  rwa [h2, h3] at h1

/-- The mirror image of a regular weight in a wall is regular. -/
theorem IsRegularAt.of_eq_wallReflection (hC : C.IsFiniteType) {ℓ : ℕ} {β : I → ℤ} {n : ℤ}
    (h : C.IsWallAt ℓ β n) {x ν : I → ℤ} (hx : C.IsRegularAt ℓ x)
    (hν : ν + C.rho = C.wallReflection β n (x + C.rho)) : C.IsRegularAt ℓ ν := by
  have h1 := hx.dotAction hC (C.wallReflection_mem_linkageMaps h.1.1 h.2)
  have h3 : C.dotAction (C.wallReflection β n) x = ν := by
    rw [CartanDatum.dotAction, ← hν, add_sub_cancel_right]
  rwa [h3] at h1

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k]

variable (s : kˣ)

/-- In the Weyl alcove the only Weyl factor of the indecomposable tilting module is its
highest weight: the module is the Weyl module. -/
theorem stronglyLinkedAt_of_mem_alcove (hC : C.IsSimple) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T) {κ : I → ℤ}
    (hκ : C.weylMultiplicity (RestrictedUq.character T.ρ) κ ≠ 0) :
    C.StronglyLinkedAt (orderOf ((s ^ C.index) ^ 2)) κ x := by
  classical
  have hxd : C.IsDominant x := C.isDominant_of_mem_alcove hx
  have hsimple := eq_bot_or_eq_top_of_mem_alcove C s hC hx
  have ht := isTilting_weylModule_of_isSimple C (s ^ C.index) hC.1 hxd hsimple
  rw [character_of_isIndecomposableTilting_of_isSimple C s hC.1 hxd ht hsimple hT,
    hC.1.weylMultiplicity_weylCharacter hxd κ] at hκ
  split_ifs at hκ with h
  · subst h
    exact CartanDatum.StronglyLinkedAt.refl _ _
  · exact absurd rfl hκ

/-- **One step of the walk.**  Let `x` be a regular dominant weight outside the Weyl alcove, and
assume strong linkage for the indecomposable tilting modules of all shorter regular dominant
highest weights.  Then `T(x)` is a direct summand of `T(a) ⊗ T(γ)` for a dominant weight `a`
on a wall, and its Weyl factors are strongly linked to `x`. -/
theorem exists_iso_prod_tensorObj_and_stronglyLinkedAt (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf ((s ^ C.index) ^ 2))) {y : I → ℤ}
    (hy : C.IsDominant y)
    (hyw : if C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) then
        C.corootPairing C.highestRoot (y + C.rho) =
          (orderOf ((s ^ C.index) ^ 2) / C.lacingNumber : ℕ)
      else C.corootPairing C.highestShortRoot (y + C.rho) = orderOf ((s ^ C.index) ^ 2))
    {x : I → ℤ} (hx : C.IsDominant x)
    (hreg : C.IsRegularAt (orderOf ((s ^ C.index) ^ 2)) x)
    (hxa : x ∉ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (ih : ∀ ν : I → ℤ, C.IsDominant ν → C.IsRegularAt (orderOf ((s ^ C.index) ^ 2)) ν →
      C.scaledWeightForm (ν + C.rho) (ν + C.rho) <
        C.scaledWeightForm (x + C.rho) (x + C.rho) →
      ∀ Tν : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)),
        IsIndecomposableTilting C (s ^ C.index) ν Tν →
        ∀ κ, C.weylMultiplicity (RestrictedUq.character Tν.ρ) κ ≠ 0 →
          C.StronglyLinkedAt (orderOf ((s ^ C.index) ^ 2)) κ ν)
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T) :
    (∃ (a γ β : I → ℤ) (n : ℤ)
      (Ta Tγ R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))),
      C.IsDominant a ∧ C.IsWallAt (orderOf ((s ^ C.index) ^ 2)) β n ∧
      C.corootPairing β (a + C.rho) = n ∧
      IsIndecomposableTilting C (s ^ C.index) a Ta ∧
      IsIndecomposableTilting C (s ^ C.index) γ Tγ ∧
      Nonempty (Ta ⊗ Tγ ≅ Hopf.FDRep.prod T R)) ∧
      ∀ κ, C.weylMultiplicity (RestrictedUq.character T.ρ) κ ≠ 0 →
        C.StronglyLinkedAt (orderOf ((s ^ C.index) ^ 2)) κ x := by
  obtain ⟨β, n, a, hβ, hn, ha, han, ha1, hax, hnx, hνd⟩ :=
    CartanDatum.IsSimple.exists_isWallAt_of_not_mem_alcove C hC h0 hy hyw hx hreg hxa
  -- the mirror image `ν` of `x` in the wall: regular, dominant and shorter
  have hνρ : C.wallReflection β n (x + C.rho) - C.rho + C.rho =
      C.wallReflection β n (x + C.rho) := sub_add_cancel _ _
  generalize C.wallReflection β n (x + C.rho) - C.rho = ν at hνρ hνd
  have hνreg : C.IsRegularAt (orderOf ((s ^ C.index) ^ 2)) ν :=
    CartanDatum.IsRegularAt.of_eq_wallReflection C hC.1 hβ hreg hνρ
  have hlt : C.scaledWeightForm (ν + C.rho) (ν + C.rho) <
      C.scaledWeightForm (x + C.rho) (x + C.rho) := by
    have h := C.scaledWeightForm_wallReflection_sub_lt hC.1 hβ (x := -C.rho) hνρ
      (Or.inl ⟨by simpa [CartanDatum.corootPairing, CartanDatum.form] using hn, hnx⟩)
    simpa only [sub_neg_eq_add] using h
  obtain ⟨Tν, hTν⟩ :=
    exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C (s ^ C.index) hC.1 hνd
  obtain ⟨Ta, hTa⟩ :=
    exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C (s ^ C.index) hC.1 ha
  -- from `ν` to the wall weight `a`
  obtain ⟨w₁, hw₁, hγ₁⟩ := hC.1.exists_weylGroup_apply_nonneg (a - ν)
  obtain ⟨Tγ₁, hTγ₁⟩ :=
    exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C (s ^ C.index) hC.1 hγ₁
  have hνa : C.NotSeparatedAt (orderOf ((s ^ C.index) ^ 2)) ν a :=
    (CartanDatum.NotSeparatedAt.of_eq_wallReflection C hC.1 hβ hax han hνρ).symm
  have hA := exists_iso_prod_tensorObj_of_stronglyLinkedAt C s hC h0 hνd ha hγ₁
    (inv_mem hw₁) (show w₁⁻¹ (w₁ (a - ν)) = a - ν from w₁.symm_apply_apply _) hνa
    (fun β₁ n₁ _ _ h₁ _ e₁ _ => absurd e₁ (hνreg β₁ n₁ h₁)) (Or.inl hνreg)
    (fun β₁ n₁ h₁ e₁ => absurd e₁ (hνreg β₁ n₁ h₁)) hTν hTγ₁ hTa
    (ih ν hνd hνreg hlt Tν hTν)
  -- from the wall weight `a` to `x`
  obtain ⟨w₂, hw₂, hγ₂⟩ := hC.1.exists_weylGroup_apply_nonneg (x - a)
  obtain ⟨Tγ₂, hTγ₂⟩ :=
    exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C (s ^ C.index) hC.1 hγ₂
  obtain ⟨⟨R, hR⟩, hSL⟩ := exists_iso_prod_tensorObj_of_stronglyLinkedAt C s hC h0 ha hx hγ₂
    (inv_mem hw₂) (show w₂⁻¹ (w₂ (x - a)) = x - a from w₂.symm_apply_apply _) hax
    (fun β₁ n₁ β₂ n₂ h₁ h₂ e₁ e₂ => (ha1 β₁ n₁ h₁ e₁).trans (ha1 β₂ n₂ h₂ e₂).symm)
    (Or.inr hreg)
    (fun β₁ n₁ h₁ e₁ => by
      have hb := ha1 β₁ n₁ h₁ e₁
      rw [hb] at e₁ ⊢
      rw [← e₁, han]
      exact hnx.le)
    hTa hTγ₂ hT hA.2
  exact ⟨⟨a, _, β, n, Ta, Tγ₂, R, ha, hβ, han, hTa, hTγ₂, hR⟩, hSL⟩

/-- **Strong linkage for the regular tilting modules.**  Let the upper wall of the Weyl
alcove carry a dominant weight `y`.  Then all Weyl factors of an indecomposable tilting module
of regular highest weight `x` are strongly linked to `x`. -/
theorem stronglyLinkedAt_of_isRegularAt (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf ((s ^ C.index) ^ 2))) {y : I → ℤ}
    (hy : C.IsDominant y)
    (hyw : if C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) then
        C.corootPairing C.highestRoot (y + C.rho) =
          (orderOf ((s ^ C.index) ^ 2) / C.lacingNumber : ℕ)
      else C.corootPairing C.highestShortRoot (y + C.rho) = orderOf ((s ^ C.index) ^ 2))
    {x : I → ℤ} (hx : C.IsDominant x)
    (hreg : C.IsRegularAt (orderOf ((s ^ C.index) ^ 2)) x)
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T) (κ : I → ℤ)
    (hκ : C.weylMultiplicity (RestrictedUq.character T.ρ) κ ≠ 0) :
    C.StronglyLinkedAt (orderOf ((s ^ C.index) ^ 2)) κ x := by
  -- induction on the length of `x + ρ`
  suffices H : ∀ m : ℕ, ∀ x : I → ℤ, C.IsDominant x →
      C.IsRegularAt (orderOf ((s ^ C.index) ^ 2)) x →
      C.scaledWeightForm (x + C.rho) (x + C.rho) < m →
      ∀ T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)),
        IsIndecomposableTilting C (s ^ C.index) x T →
        ∀ κ, C.weylMultiplicity (RestrictedUq.character T.ρ) κ ≠ 0 →
          C.StronglyLinkedAt (orderOf ((s ^ C.index) ^ 2)) κ x by
    refine H ((C.scaledWeightForm (x + C.rho) (x + C.rho)).toNat + 1) x hx hreg ?_ T hT κ hκ
    have := hC.1.scaledWeightForm_self_nonneg (x + C.rho)
    omega
  intro m
  induction m with
  | zero =>
    intro x _ _ hlt
    have := hC.1.scaledWeightForm_self_nonneg (x + C.rho)
    simp only [Nat.cast_zero] at hlt
    omega
  | succ m ih =>
    intro x hx hreg hlt T hT κ hκ
    by_cases hxa : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2))
    · exact stronglyLinkedAt_of_mem_alcove C s hC hxa hT hκ
    · refine (exists_iso_prod_tensorObj_and_stronglyLinkedAt C s hC h0 hy hyw hx hreg hxa
        (fun ν hν hνreg hνlt => ih ν hν hνreg ?_) hT).2 κ hκ
      push_cast at hlt
      omega

/-- **Sawin, Theorem 2, the regular weights.**  Let the upper wall of the Weyl alcove
carry a dominant weight `y`.  Then the indecomposable tilting module of a regular dominant
highest weight `x` outside the alcove is a direct summand of `T(a) ⊗ T(γ)` for a dominant
weight `a` on a wall and a dominant weight `γ`. -/
theorem exists_iso_prod_tensorObj_of_not_mem_alcove (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf ((s ^ C.index) ^ 2))) {y : I → ℤ}
    (hy : C.IsDominant y)
    (hyw : if C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) then
        C.corootPairing C.highestRoot (y + C.rho) =
          (orderOf ((s ^ C.index) ^ 2) / C.lacingNumber : ℕ)
      else C.corootPairing C.highestShortRoot (y + C.rho) = orderOf ((s ^ C.index) ^ 2))
    {x : I → ℤ} (hx : C.IsDominant x)
    (hreg : C.IsRegularAt (orderOf ((s ^ C.index) ^ 2)) x)
    (hxa : x ∉ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T) :
    ∃ (a γ β : I → ℤ) (n : ℤ)
      (Ta Tγ R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))),
      C.IsDominant a ∧ C.IsWallAt (orderOf ((s ^ C.index) ^ 2)) β n ∧
      C.corootPairing β (a + C.rho) = n ∧
      IsIndecomposableTilting C (s ^ C.index) a Ta ∧
      IsIndecomposableTilting C (s ^ C.index) γ Tγ ∧
      Nonempty (Ta ⊗ Tγ ≅ Hopf.FDRep.prod T R) :=
  (exists_iso_prod_tensorObj_and_stronglyLinkedAt C s hC h0 hy hyw hx hreg hxa
    (fun _ hν hνreg _ _ hTν κ hκ =>
      stronglyLinkedAt_of_isRegularAt C s hC h0 hy hyw hν hνreg hTν κ hκ) hT).1

end Tilting
