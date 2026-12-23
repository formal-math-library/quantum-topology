import Canon.Lemmas.MainEquivalence.ProjectiveLine.FiniteFibre
import Canon.Lemmas.MainEquivalence.ProjectiveLine.OpenLength
import Canon.Lemmas.MainEquivalence.ProjectiveLine.TotalLength

/-!
# Symbols along the projective line with finite fibres

The zero set of a symbol on a sheaf on the projective line has finite fibres over a prime of the
base ring. If the cohomology in degrees -1 and 0 has the same length there, then all points of the
fibre are components of the support of the sheaf.

## Main result

* `LineSheaf.FormMap.mem_minimalPrimes`
-/

noncomputable section

open Polynomial Module

namespace LineSheaf.FormMap

variable {S N₀ N₁ N : Type*} [CommRing S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] {L : LineSheaf S N₀ N₁ N}
  (ξ : L.FormMap)

section Length

variable (p : Ideal S) [p.IsPrime]

/-- The lengths at a prime of the cohomology over the line and over its charts. -/
theorem lengthAt_le :
    lengthAt p (LinearMap.ker ξ.d) + (lengthAt p (N₀ ⧸ LinearMap.range ξ.op₀) +
        lengthAt p (N₁ ⧸ LinearMap.range ξ.op₁)) + lengthAt p (LinearMap.ker ξ.op) ≤
      lengthAt p (LinearMap.ker ξ.op₀) + lengthAt p (LinearMap.ker ξ.op₁) +
        lengthAt p (ξ.d.Homology ξ.e) + lengthAt p (N ⧸ LinearMap.range ξ.op) := by
  have h := lengthAt_total_le p (LinearEquiv.prodAssoc S N₀ N₁ N).symm
    (X := ξ.op₀.prodMap ξ.op₁) (Y := ξ.op) (δ := L.res₀.coprod (-L.res₁))
    (δ' := L.res₀.coprod (L.coord.symm.toLinearMap ∘ₗ L.coord.symm.toLinearMap ∘ₗ L.res₁))
    (d := ξ.d) (e := ξ.e) (fun a => by simp [ξ.res₀_op₀, ξ.res₁_op₁])
    (fun _ => Prod.ext rfl (sub_eq_add_neg _ _))
    fun m => (ξ.e_apply m).trans (add_sub_assoc _ _ _).symm
  have h1 : lengthAt p (LinearMap.ker (ξ.op₀.prodMap ξ.op₁)) ≤
      lengthAt p (LinearMap.ker ξ.op₀) + lengthAt p (LinearMap.ker ξ.op₁) := by
    rw [← lengthAt_prod]
    exact lengthAt_le_of_injective p
      { toFun := fun a => (⟨a.1.1, congrArg Prod.fst a.2⟩, ⟨a.1.2, congrArg Prod.snd a.2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun a b h => Subtype.ext (Prod.ext (congrArg (fun z => (z.1 : N₀)) h)
        (congrArg (fun z => (z.2 : N₁)) h))
  have h2 : lengthAt p (N₀ ⧸ LinearMap.range ξ.op₀) + lengthAt p (N₁ ⧸ LinearMap.range ξ.op₁) ≤
      lengthAt p ((N₀ × N₁) ⧸ LinearMap.range (ξ.op₀.prodMap ξ.op₁)) := by
    rw [← lengthAt_prod]
    refine lengthAt_le_of_surjective p (Submodule.liftQ _
      ((LinearMap.range ξ.op₀).mkQ.prodMap (LinearMap.range ξ.op₁).mkQ) ?_) ?_
    · rintro _ ⟨a, rfl⟩
      simp
    · rintro ⟨a, b⟩
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
      exact ⟨Submodule.Quotient.mk (a, b), rfl⟩
  calc _ ≤ _ := by gcongr
    _ ≤ _ := h
    _ ≤ _ := by gcongr

theorem lengthAt_ker_d_le : lengthAt p (LinearMap.ker ξ.d) ≤
    lengthAt p (LinearMap.ker ξ.op₀) + lengthAt p (LinearMap.ker ξ.op₁) := by
  rw [← lengthAt_prod]
  exact lengthAt_le_of_injective p
    { toFun := fun a => (⟨a.1.1, congrArg Prod.fst a.2⟩,
        ⟨a.1.2, congrArg (fun z : N₀ × N₁ × N => z.2.1) a.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun a b h => Subtype.ext (Prod.ext (congrArg (fun z => (z.1 : N₀)) h)
      (congrArg (fun z => (z.2 : N₁)) h))

end Length

private theorem eq_zero_of_add_le {h k₀ k₁ k q₀ q₁ q : ℕ∞} (hh : h ≠ ⊤) (hk₀ : k₀ ≠ ⊤)
    (hk₁ : k₁ ≠ ⊤) (hk : k ≠ ⊤) (hq₀ : q₀ ≠ ⊤) (hq₁ : q₁ ≠ ⊤)
    (hle : h + (k₀ + q₀ + (k₁ + q₁)) + k ≤ k₀ + k₁ + h + (k + q)) (h₀ : q ≤ q₀) (h₁ : q ≤ q₁) :
    q₀ = 0 ∧ q₁ = 0 := by
  have hq := ne_top_of_le_ne_top hq₀ h₀
  lift h to ℕ using hh
  lift k₀ to ℕ using hk₀
  lift k₁ to ℕ using hk₁
  lift k to ℕ using hk
  lift q₀ to ℕ using hq₀
  lift q₁ to ℕ using hq₁
  lift q to ℕ using hq
  norm_cast at *
  omega

variable [IsNoetherianRing S] (hξ : ∀ y, ξ.op (L.coord y) = L.coord (ξ.op y))
  {T₀ T₁ : Type*} [CommRing T₀] [Algebra S T₀] [Module T₀ N₀] [IsScalarTower S T₀ N₀]
  [CommRing T₁] [Algebra S T₁] [Module T₁ N₁] [IsScalarTower S T₁ N₁]
  [Module.Finite T₀ N₀] [Module.Finite T₁ N₁] {t₀ x₀ : T₀} {t₁ x₁ : T₁}
  (h₀ : Algebra.adjoin S {t₀, x₀} = ⊤) (ht₀ : ∀ y, L.coord₀ y = t₀ • y)
  (hx₀ : ∀ y, ξ.op₀ y = x₀ • y)
  (h₁ : Algebra.adjoin S {t₁, x₁} = ⊤) (hx₁ : ∀ y, ξ.op₁ y = x₁ • y)

include hξ h₀ ht₀ hx₀ h₁ hx₁

/-- **Finite fibres**: let `p` be minimal among the images of the zero set of the symbol, and let
the fibre over `p` be finite. If the cohomology in degrees -1 and 0 has the same length at `p`, then
all points of the fibre are components of the support. -/
theorem mem_minimalPrimes (p : PrimeSpectrum S)
    (hp₀ : ∀ q ∈ support T₀ N₀, x₀ ∈ q.asIdeal → q.comap (algebraMap S T₀) ≤ p →
      q.comap (algebraMap S T₀) = p)
    (hp₁ : ∀ q ∈ support T₁ N₁, x₁ ∈ q.asIdeal → q.comap (algebraMap S T₁) ≤ p →
      q.comap (algebraMap S T₁) = p)
    {g₀ : S[X]} (hg₀ : g₀ ∉ p.asIdeal.map C) {a₀ : T₀}
    (hga₀ : aeval t₀ g₀ + a₀ * x₀ ∈ annihilator T₀ N₀)
    {g₁ : S[X]} (hg₁ : g₁ ∉ p.asIdeal.map C) {a₁ : T₁}
    (hga₁ : aeval t₁ g₁ + a₁ * x₁ ∈ annihilator T₁ N₁)
    (h : lengthAt p.asIdeal (LinearMap.ker ξ.d) = lengthAt p.asIdeal (ξ.d.Homology ξ.e)) :
    (∀ q ∈ support T₀ N₀, x₀ ∈ q.asIdeal → q.comap (algebraMap S T₀) = p →
      q.asIdeal ∈ (annihilator T₀ N₀).minimalPrimes) ∧
    (∀ q ∈ support T₁ N₁, x₁ ∈ q.asIdeal → q.comap (algebraMap S T₁) = p →
      q.asIdeal ∈ (annihilator T₁ N₁).minimalPrimes) := by
  have : Algebra.FiniteType S T₀ := ⟨Subalgebra.fg_def.2 ⟨_, Set.toFinite _, h₀⟩⟩
  have : Algebra.FiniteType S T₁ := ⟨Subalgebra.fg_def.2 ⟨_, Set.toFinite _, h₁⟩⟩
  have := Algebra.FiniteType.isNoetherianRing S T₀
  have := Algebra.FiniteType.isNoetherianRing S T₁
  -- the fibres are finite
  have hl₀ : ∀ q ∈ support T₀ N₀, x₀ ∈ q.asIdeal → lengthAt p.asIdeal (T₀ ⧸ q.asIdeal) ≠ ⊤ :=
    fun q hq hx => lengthAt_quotient_prime_ne_top p h₀ hx hg₀
      ((Submodule.add_mem_iff_left _ (q.asIdeal.mul_mem_left a₀ hx)).1
        (annihilator_le_of_mem_support hq hga₀)) (hp₀ q hq hx)
  have hl₁ : ∀ q ∈ support T₁ N₁, x₁ ∈ q.asIdeal → lengthAt p.asIdeal (T₁ ⧸ q.asIdeal) ≠ ⊤ :=
    fun q hq hx => lengthAt_quotient_prime_ne_top p h₁ hx hg₁
      ((Submodule.add_mem_iff_left _ (q.asIdeal.mul_mem_left a₁ hx)).1
        (annihilator_le_of_mem_support hq hga₁)) (hp₁ q hq hx)
  obtain ⟨n, hn₀, hn₁⟩ := ((eventually_ker_pow_succ_le hx₀).and
    (eventually_ker_pow_succ_le hx₁)).exists
  have hk₀ := lengthAt_ker_ne_top hx₀ p hl₀
  have hk₁ := lengthAt_ker_ne_top hx₁ p hl₁
  have hc₀ := lengthAt_coker_ne_top hx₀ p hl₀
  have hc₁ := lengthAt_coker_ne_top hx₁ p hl₁
  have hq₀ := lengthAt_quotient_range p.asIdeal hn₀ hk₀
  have hq₁ := lengthAt_quotient_range p.asIdeal hn₁ hk₁
  -- the two charts and their intersection
  have hcomm₀ : Commute ξ.op₀ L.coord₀ := LinearMap.ext fun y => by
    simp [hx₀, ht₀, smul_smul, mul_comm]
  have hcomm : Commute ξ.op L.coord.toLinearMap := LinearMap.ext hξ
  have hi₀ : ∀ y, ∃ (i : ℕ) (m : N₀), L.res₀ m = (L.coord.toLinearMap ^ i) y := fun y => by
    obtain ⟨i, m, h⟩ := L.exists_res₀ y
    exact ⟨i, m, by rw [h, LinearEquiv.pow_apply, End.pow_apply]; rfl⟩
  have hi₁ : ∀ y, ∃ (i : ℕ) (m : N₁), L.res₁ m = (L.coord.symm.toLinearMap ^ i) y := fun y => by
    obtain ⟨i, m, rfl⟩ := L.exists_res₁ y
    refine ⟨i, m, ?_⟩
    rw [LinearEquiv.pow_apply, End.pow_apply]
    exact (Function.LeftInverse.iterate L.coord.symm_apply_apply i _).symm
  have hk := lengthAt_ker_le p.asIdeal L.coord.bijective (e := 1) Function.injective_id
    L.res₀_coord₀ hi₀ L.exists_coord₀ ξ.res₀_op₀ hcomm₀ hcomm (Commute.one_left _) hk₀
  have hn := ker_pow_succ_le L.coord.bijective (e := 1) Function.injective_id
    L.res₀_coord₀ hi₀ L.exists_coord₀ ξ.res₀_op₀ hcomm₀ hcomm (Commute.one_left _) hn₀
  have hq := lengthAt_quotient_range p.asIdeal hn (ne_top_of_le_ne_top hk₀ hk)
  have hqq₀ := lengthAt_off_le p.asIdeal L.coord.bijective (e := 1) Function.injective_id
    L.res₀_coord₀ hi₀ ξ.res₀_op₀ hcomm (Commute.one_left _) (n := n)
    (ne_top_of_le_ne_top hc₀ (hq₀ ▸ le_add_self))
  have hqq₁ := lengthAt_off_le p.asIdeal (f := L.res₁) (x₀ := ξ.op₁) (t₀ := L.coord₁) (x := ξ.op)
    L.coord.symm.bijective (t := L.coord.symm.toLinearMap)
    (e := -(L.coord.toLinearMap * L.coord.toLinearMap)) (n := n)
    (fun _ _ h => L.coord.injective (L.coord.injective (neg_injective h)))
    (fun m => (L.coord.symm_apply_eq.2 (L.coord_res₁ m).symm).symm) hi₁ ξ.res₁_op₁
    (LinearMap.ext fun y => L.coord.injective (by simp [← hξ]))
    (hcomm.symm.mul_left hcomm.symm).neg_left
    (ne_top_of_le_ne_top hc₁ (hq₁ ▸ le_add_self))
  have hle := ξ.lengthAt_le p.asIdeal
  have hd := ξ.lengthAt_ker_d_le p.asIdeal
  rw [h] at hd
  rw [hq, hq₀, hq₁, h] at hle
  have h0 := eq_zero_of_add_le (ne_top_of_le_ne_top (WithTop.add_ne_top.2 ⟨hk₀, hk₁⟩) hd) hk₀ hk₁
    (ne_top_of_le_ne_top hk₀ hk) (WithTop.add_ne_top.1 (hq₀ ▸ hc₀)).2
    (WithTop.add_ne_top.1 (hq₁ ▸ hc₁)).2 hle hqq₀ hqq₁
  exact ⟨fun q hq hx hqp => mem_minimalPrimes_annihilator hx₀ p hl₀ h0.1 hq hx hqp.le,
    fun q hq hx hqp => mem_minimalPrimes_annihilator hx₁ p hl₁ h0.2 hq hx hqp.le⟩

end LineSheaf.FormMap
