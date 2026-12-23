/-
Goldman's symplectic form on the parabolic classes of a surface with boundary.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.CupForm
import Canon.Lemmas.Goldman.Parabolic.RelativeFundamentalClass
import Canon.Lemmas.Supplements.GoldmanBracket.ParabolicPairing
import Canon.Lemmas.Supplements.GoldmanBracket.RelativeDuality

/-!
# Goldman's form on a surface with boundary

The representations of the group of a compact surface with boundary in which the values at the
boundary loops stay in their conjugacy classes have the parabolic classes as tangent vectors, those
whose cocycles are coboundaries on every boundary loop.  The cup product on the fundamental class
relative to the boundary is a symplectic form on them.

## Main results

* `Supplements.parabolicClasses`: the parabolic classes.
* `Supplements.IsRelativeGoldmanForm`: the form.
* `Supplements.exists_isRelativeGoldmanForm`: it exists and is symplectic.
-/

open ComparisonTheorems.GoldmanBracket Goldman groupCohomology MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-- The **parabolic classes** in the first cohomology of a group, for the elements `ℓ j`: the
classes of the cocycles `u` that are a coboundary on every `ℓ j`, that is `u (ℓ j) = X - ℓ j X` for
some `X`. -/
def parabolicClasses {k π : Type} [CommRing k] [Group π] (A : Rep k π) {r : ℕ} (ℓ : Fin r → π) :
    Submodule k (H1 A) where
  carrier := {a | ∃ u : cocycles₁ A, H1π A u = a ∧ ∀ j, ∃ X, u (ℓ j) = X - A.ρ (ℓ j) X}
  add_mem' := by
    rintro _ _ ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
    refine ⟨u + v, (H1π A).hom.map_add u v, fun j => ?_⟩
    obtain ⟨X, hX⟩ := hu j
    obtain ⟨Y, hY⟩ := hv j
    refine ⟨X + Y, ?_⟩
    show u (ℓ j) + v (ℓ j) = _
    rw [hX, hY, map_add]
    abel
  zero_mem' := ⟨0, (H1π A).hom.map_zero, fun j => ⟨0, by
    rw [map_zero, sub_zero]
    rfl⟩⟩
  smul_mem' := by
    rintro t _ ⟨u, rfl, hu⟩
    refine ⟨t • u, (H1π A).hom.map_smul t u, fun j => ?_⟩
    obtain ⟨X, hX⟩ := hu j
    refine ⟨t • X, ?_⟩
    show t • u (ℓ j) = _
    rw [hX, map_smul, smul_sub]

section Form

variable {k V π : Type} [Field k] [AddCommGroup V] [Module k V] [Group π] (σ : Representation k π V)
  {B : LinearMap.BilinForm k V} {r : ℕ} {ℓ : Fin r → π} {z : πᵐᵒᵖ × πᵐᵒᵖ →₀ ℤ}

/-- A representation, carried to the opposite group by inversion. -/
def inverted : Representation k πᵐᵒᵖ V := σ.comp (MulEquiv.inv' π).symm.toMonoidHom

variable {σ}

/-- A cocycle, carried to the opposite group by inversion. -/
theorem inverted_mul (u : cocycles₁ (Rep.of σ)) (a b : πᵐᵒᵖ) :
    u (a * b).unop⁻¹ = u a.unop⁻¹ + inverted σ a (u b.unop⁻¹) := by
  rw [unop_mul, _root_.mul_inv_rev, cocycle_mul]
  rfl

/-- Cocycles of the same class differ by a coboundary. -/
theorem exists_eq_add_coboundary {u v : cocycles₁ (Rep.of σ)} (h : H1π _ u = H1π _ v) :
    ∃ X, ∀ γ, u γ = v γ + (X - σ γ X) := by
  obtain ⟨X, hX⟩ := (H1π_eq_zero_iff_exists (v - u)).1
    (((H1π (Rep.of σ)).hom.map_sub v u).trans (sub_eq_zero.2 h.symm))
  refine ⟨X, fun γ => ?_⟩
  have h1 : v γ - u γ = σ γ X - X := hX γ
  rw [← sub_sub_cancel (v γ) (u γ), h1]
  abel

/-- All cocycles of a parabolic class are coboundaries on the `ℓ j`. -/
theorem exists_vectors_of_mem {u : cocycles₁ (Rep.of σ)}
    (hu : H1π _ u ∈ parabolicClasses (Rep.of σ) ℓ) :
    ∃ ξ : Fin r → V, ∀ j, u (ℓ j) = ξ j - σ (ℓ j) (ξ j) := by
  obtain ⟨v, hv, hξ⟩ := hu
  replace hξ : ∀ j, ∃ X : V, v (ℓ j) = X - σ (ℓ j) X := hξ
  choose ξ hξ using hξ
  obtain ⟨X, hX⟩ := exists_eq_add_coboundary hv.symm
  refine ⟨fun j => ξ j + X, fun j => ?_⟩
  rw [hX, hξ, map_add]
  exact sub_add_sub_comm (ξ j) (σ (ℓ j) (ξ j)) X (σ (ℓ j) X)

/-- **The form on the parabolic classes.**  The cup product on a chain with boundary `∑ⱼ [ℓ j]`,
with the terms at the `ℓ j`, is an alternating form on the parabolic classes. -/
theorem exists_parabolicForm [CharZero k]
    (hz : (groupHomology.d₂₁ (Rep.trivial ℤ πᵐᵒᵖ ℤ)).hom z =
      ∑ j, Finsupp.single (op (ℓ j)⁻¹) 1)
    (hB : ∀ γ X Y, B (σ γ X) (σ γ Y) = B X Y) (hs : ∀ X Y, B X Y = B Y X) :
    ∃ Ω : LinearMap.BilinForm k (parabolicClasses (Rep.of σ) ℓ), Ω.IsAlt ∧
      ∀ (a b : parabolicClasses (Rep.of σ) ℓ) (u v : cocycles₁ (Rep.of σ)) (ξ : Fin r → V),
        H1π _ u = a.1 → H1π _ v = b.1 → (∀ j, u (ℓ j) = ξ j - σ (ℓ j) (ξ j)) →
          Ω a b = (z.sum fun ab n => n • B (u ab.1.unop⁻¹) (σ ab.1.unop⁻¹ (v ab.2.unop⁻¹))) +
            ∑ j, B (ξ j) (v (ℓ j)) := by
  let Q : (Fin r → V) → cocycles₁ (Rep.of σ) → cocycles₁ (Rep.of σ) → k := fun ξ u v =>
    relativeCup (inverted σ) B z (fun j => op (ℓ j)⁻¹) ξ (fun a => u a.unop⁻¹) fun a => v a.unop⁻¹
  have hl : ∀ {u : cocycles₁ (Rep.of σ)} {ξ : Fin r → V}, (∀ j, u (ℓ j) = ξ j - σ (ℓ j) (ξ j)) →
      ∀ j, u (op (ℓ j)⁻¹).unop⁻¹ = ξ j - inverted σ (op (ℓ j)⁻¹) (ξ j) := fun {u ξ} h j => by
    show u (ℓ j)⁻¹⁻¹ = ξ j - σ (ℓ j)⁻¹⁻¹ (ξ j)
    rw [inv_inv, h]
  have hcongr : ∀ {u u' v : cocycles₁ (Rep.of σ)} {ξ ξ' η : Fin r → V}, H1π _ u' = H1π _ u →
      (∀ j, u (ℓ j) = ξ j - σ (ℓ j) (ξ j)) → (∀ j, u' (ℓ j) = ξ' j - σ (ℓ j) (ξ' j)) →
      (∀ j, v (ℓ j) = η j - σ (ℓ j) (η j)) → Q ξ' u' v = Q ξ u v := fun h hu hu' hv => by
    obtain ⟨X, hX⟩ := exists_eq_add_coboundary h
    exact relativeCup_congr_left hz (fun γ => hB _) (inverted_mul _) (hl hu) (hl hu') (hl hv)
      (X := X) fun γ => hX _
  have hskew : ∀ {u v : cocycles₁ (Rep.of σ)} {ξ η : Fin r → V},
      (∀ j, u (ℓ j) = ξ j - σ (ℓ j) (ξ j)) → (∀ j, v (ℓ j) = η j - σ (ℓ j) (η j)) →
      Q ξ u v = -Q η v u := fun hu hv => eq_neg_of_add_eq_zero_left
    (relativeCup_add_swap hz (fun γ => hB _) hs (inverted_mul _) (inverted_mul _) (hl hu) (hl hv))
  -- representatives of the classes
  have hrep : ∀ a : parabolicClasses (Rep.of σ) ℓ, ∃ (u : cocycles₁ (Rep.of σ)) (ξ : Fin r → V),
      H1π _ u = a.1 ∧ ∀ j, u (ℓ j) = ξ j - σ (ℓ j) (ξ j) := fun a => by
    obtain ⟨u, hu, hξ⟩ := a.2
    choose ξ hξ using hξ
    exact ⟨u, ξ, hu, hξ⟩
  choose U Ξ hU hΞ using hrep
  let f := fun a b => Q (Ξ a) (U a) (U b)
  have hf : ∀ a b, f a b = -f b a := fun a b => hskew (hΞ a) (hΞ b)
  have hadd : ∀ a a' b, f (a + a') b = f a b + f a' b := fun a a' b => by
    refine (hcongr (u := U a + U a') (ξ := Ξ a + Ξ a') ?_ (fun j => ?_) (hΞ _) (hΞ b)).trans
      (relativeCup_add_left _ _ _ _ _)
    · exact (hU _).trans (((H1π (Rep.of σ)).hom.map_add (U a) (U a')).trans
        (congrArg₂ (· + ·) (hU a) (hU a'))).symm
    · show U a (ℓ j) + U a' (ℓ j) = _
      rw [hΞ, hΞ, Pi.add_apply, map_add]
      abel
  have hsmul : ∀ (t : k) a b, f (t • a) b = t • f a b := fun t a b => by
    refine (hcongr (u := t • U a) (ξ := t • Ξ a) ?_ (fun j => ?_) (hΞ _) (hΞ b)).trans
      (relativeCup_smul_left _ _ _ _)
    · exact (hU _).trans (((H1π (Rep.of σ)).hom.map_smul t (U a)).trans
        (congrArg (t • ·) (hU a))).symm
    · show t • U a (ℓ j) = _
      rw [hΞ, Pi.smul_apply, map_smul, smul_sub]
  refine ⟨LinearMap.mk₂ k f hadd hsmul (fun a b b' => ?_) fun t a b => ?_, fun a => ?_,
    fun a b u v ξ hu hv hξ => ?_⟩
  · rw [hf, hadd, hf b, hf b']
    ring
  · rw [hf, hsmul, hf b, smul_neg, neg_neg]
  · exact self_eq_neg.1 (hf a a)
  · obtain ⟨η, hη⟩ := exists_vectors_of_mem (hv ▸ b.2)
    have h1 : f a b = Q ξ u v := calc
      f a b = -Q (Ξ b) (U b) (U a) := hf a b
      _ = -Q η v (U a) := congrArg _ (hcongr ((hU b).trans hv.symm) hη (hΞ b) (hΞ a))
      _ = Q (Ξ a) (U a) v := (hskew (hΞ a) hη).symm
      _ = Q ξ u v := hcongr ((hU a).trans hu.symm) hξ (hΞ a) hη
    refine h1.trans ?_
    show Finsupp.linearCombination ℤ _ _ + ∑ j, B (ξ j) (v (ℓ j)⁻¹⁻¹) = _
    simp only [inv_inv]
    rfl

end Form

section Surface

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The bilinear form `Ω` on the parabolic classes of the boundary loops `ℓ j` of a compact oriented
surface is **Goldman's form relative to the boundary**, for the invariant, symmetric and
nondegenerate form `B` on the coefficients `A`: its value on the classes of `u` and `v` is their cup
product, paired by `B` and evaluated on a fundamental cycle relative to the boundary, plus
`B (ξ j, v (ℓ j))` for every boundary loop, where `u (ℓ j) = ξ j - ℓ j (ξ j)`.  The cycle and the
loops are carried by inversion from the group in which the first loop of a product is run through
first. -/
def IsRelativeGoldmanForm {k : Type} [CommRing k] (o : Manifold.Orientation (𝓡∂ 2) F) (x : F)
    {A : Rep k (FundamentalGroup F x)} (B : LinearMap.BilinForm k A) {r : ℕ}
    (ℓ : Fin r → FundamentalGroup F x) (Ω : LinearMap.BilinForm k (parabolicClasses A ℓ)) : Prop :=
  (∀ γ X Y, B (A.ρ γ X) (A.ρ γ Y) = B X Y) ∧ B.IsSymm ∧ B.Nondegenerate ∧
    ∃ z, IsRelativeFundamentalGroupCycle o x (fun j => op (ℓ j)⁻¹) z ∧
      ∀ (a b : parabolicClasses A ℓ) (u v : cocycles₁ A) (ξ : Fin r → A),
        H1π A u = a.1 → H1π A v = b.1 → (∀ j, u (ℓ j) = ξ j - A.ρ (ℓ j) (ξ j)) →
          Ω a b = (z.sum fun ab n => n • B (u ab.1.unop⁻¹) (A.ρ ab.1.unop⁻¹ (v ab.2.unop⁻¹))) +
            ∑ j, B (ξ j) (v (ℓ j))

/-- **The symplectic form on the parabolic classes.**  For the boundary loops of a standard system
of generators Goldman's form relative to the boundary exists, and it is a symplectic form. -/
theorem exists_isRelativeGoldmanForm [T2Space F] [CompactSpace F] [ConnectedSpace F]
    {o : Manifold.Orientation (𝓡∂ 2) F} {x : F} {g r : ℕ}
    {a b : Fin g → (FundamentalGroup F x)ᵐᵒᵖ} {ℓ : Fin r → FundamentalGroup F x}
    (h : Surface.IsStandardGeneratorSystem o x a b fun j => op (ℓ j)⁻¹) {k V : Type} [Field k]
    [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (σ : Representation k (FundamentalGroup F x) V) {B : LinearMap.BilinForm k V}
    (hB : ∀ γ X Y, B (σ γ X) (σ γ Y) = B X Y) (hs : ∀ X Y, B X Y = B Y X) (hn : B.Nondegenerate) :
    ∃ Ω, IsRelativeGoldmanForm o x (A := Rep.of σ) B ℓ Ω ∧ Ω.IsAlt ∧ Ω.Nondegenerate := by
  have hz := h.isRelativeFundamentalGroupCycle
  obtain ⟨Ω, halt, hΩ⟩ := exists_parabolicForm hz.d₂₁_eq hB hs
  have hl : ∀ p, (∀ q, Ω p q = 0) → p = 0 := fun p hp => by
    obtain ⟨u, hu, hξ⟩ := p.2
    choose ξ hξ using hξ
    have hξ' : ∀ j, u (op (ℓ j)⁻¹).unop⁻¹ = ξ j - inverted σ (op (ℓ j)⁻¹) (ξ j) := fun j => by
      show u (ℓ j)⁻¹⁻¹ = ξ j - σ (ℓ j)⁻¹⁻¹ (ξ j)
      rw [inv_inv]
      exact hξ j
    obtain ⟨X, hX⟩ := exists_coboundary_of_forall_parabolic (ρ := inverted σ)
      h.isPresentedBySurfaceRelation (fun γ => hB _) hn hs (u := fun a => u a.unop⁻¹)
      (inverted_mul u) hξ' fun v hv hη => by
        let v' : cocycles₁ (Rep.of σ) := ⟨fun γ => v (op γ⁻¹),
          (mem_cocycles₁_iff (A := Rep.of σ) _).2 fun a b => by
            have h := hv (op a⁻¹) (op b⁻¹)
            rw [← op_mul, ← _root_.mul_inv_rev, add_comm] at h
            refine h.trans ?_
            show σ a⁻¹⁻¹ (v (op b⁻¹)) + _ = σ a (v (op b⁻¹)) + _
            rw [inv_inv]⟩
        have h1 := hΩ p ⟨H1π _ v', v', rfl, fun j => (hη j).imp fun η hη => hη.trans (by
          show η - σ (ℓ j)⁻¹⁻¹ η = _
          rw [inv_inv])⟩ u v' ξ hu rfl hξ
        rw [hp] at h1
        refine Eq.trans ?_ h1.symm
        have h2 : ∀ a, v' a.unop⁻¹ = v a := fun a => by
          show v (op a.unop⁻¹⁻¹) = v a
          rw [inv_inv, op_unop]
        simp only [h2]
        rfl
    refine Subtype.ext (hu.symm.trans ((H1π_eq_zero_iff_exists u).2 ⟨X, fun γ => ?_⟩))
    have h1 : u γ⁻¹⁻¹ = σ γ⁻¹⁻¹ X - X := hX (op γ⁻¹)
    rwa [inv_inv] at h1
  exact ⟨Ω, ⟨hB, ⟨hs⟩, hn, _, hz, hΩ⟩, halt, hl, fun p hp => hl p fun q => by
    rw [← neg_eq_zero, halt.neg_eq, hp]⟩

end Surface

end Supplements
