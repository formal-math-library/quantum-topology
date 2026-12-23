/-
The sections of the sheaf of reduced quantum algebras are fractions of semi-invariants.
-/
import Canon.Lemmas.Supplements.QuantumQuiver.LocusCompatible
import Canon.Lemmas.Supplements.QuantumQuiver.ReductionSheaf
import Canon.Lemmas.ShortProofs.QuiverSheaf.BasicLocusSections

/-!
# Sections as fractions

Let `R` be the graded algebra of the semi-invariants of `D_q / I_q`, and `f` a semi-invariant of
degree `m` of the classical algebra.  The sections on `D(f)` are the degree zero part of `R[f⁻¹]`.

## Main results

* `Supplements.exists_fraction_sections`: the sections are the fractions `r / f ^ k` with `r` of
  degree `m k`, which are equal, added and multiplied as in the localisation.
* `Supplements.existsUnique_isFraction`: each of these fractions is exactly one section.
-/

open QuantumGroup SourceTargetQuiver ShortProofs.QuiverSheaf ShortProofs.QuiverReduction

namespace Supplements

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₀]
  [Fintype Q.I₁] [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ}

/-- **The sections on `D(f)` are the degree zero part of `R[f⁻¹]`.**  Here `R n` are the elements of
`D_q` whose class in `D_q / I_q` is a semi-invariant of degree `n`, and `F` is the image of `f`
under quantum Frobenius.  The sections are the fractions `c (k, r) = r / f ^ k` with `r` in
`R (m k)`.  Two of them are equal when a power of `f` takes the difference of the cross products to
zero, and they are added and multiplied as fractions. -/
theorem exists_fraction_sections (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) (θ : Q.I₀ → ℤ) {m : ℕ} (f : (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m)
    {F : DetLocalizedQuantumQuiverAlgebra q Q d} (hF : F = locusFrobenius Q d hℓ hℓ1 hq f) :
    ∃ c : (Σ k : ℕ, QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k)) →
          QuantumGlModuleAlgebra.Sections hℓ hℓ1 hq ξ θ f,
      Function.Surjective c ∧
      (∀ x y, c x = c y ↔ ∃ n, F ^ n * (F ^ y.1 * x.2 - F ^ x.1 * y.2) ∈
        DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d fun v => (ξ v : ℂ)) ∧
      (∀ x y, ∃ z, z.1 = x.1 + y.1 ∧ (z.2 : DetLocalizedQuantumQuiverAlgebra q Q d) =
        F ^ y.1 * x.2 + F ^ x.1 * y.2 ∧ c x + c y = c z) ∧
      (∀ x y, ∃ z, z.1 = x.1 + y.1 ∧ (z.2 : DetLocalizedQuantumQuiverAlgebra q Q d) =
        x.2 * y.2 ∧ c x * c y = c z) ∧
      ∀ a : ℂ, ∃ z, z.1 = 0 ∧ (z.2 : DetLocalizedQuantumQuiverAlgebra q Q d) = algebraMap ℂ _ a ∧
        algebraMap ℂ _ a = c z := by
  subst hF
  let F := locusFrobenius Q d hℓ hℓ1 hq f
  let R := QuantumGlModuleAlgebra.semiInvariants
    (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ
  have H := reductionCompatible_locusFrobenius (d := d) hℓ hℓ1 hq ξ θ
  choose g hg using fun x : Σ k : ℕ, R (m * k) =>
    exists_section hℓ hℓ1 hq ξ (locusFrobenius_comm hℓ hℓ1 hq) f x.2.2
  -- a section is determined by one fraction
  have huniq : ∀ {s : CentralSections hℓ hℓ1 hq ξ (locusFrobenius_comm hℓ hℓ1 hq) f}
      (z : Σ k : ℕ, R (m * k)), s.IsFraction z.2 z.1 → s = g z := fun z hs =>
    sections_ext hℓ hℓ1 hq ξ (hs.trans (hg z).symm)
  have hpow : ∀ j {n : ℕ} {r}, r ∈ R (m * n) → F ^ j * r ∈ R (m * (j + n)) := fun j n r hr => by
    rw [mul_add]
    exact pow_frobeniusImage_mul_mem f H j hr
  refine ⟨g, fun s => ?_, fun x y => isFraction_eq_iff f H (hg x) (hg y), fun x y => ?_,
    fun x y => ?_, fun a => ?_⟩
  · obtain ⟨k, r, hr⟩ := exists_isFraction_eq f H s
    exact ⟨⟨k, r⟩, (huniq ⟨k, r⟩ hr).symm⟩
  · exact ⟨⟨x.1 + y.1, _, (semiPart hℓ hℓ1 hq ξ θ _).add_mem
      (add_comm x.1 y.1 ▸ hpow y.1 x.2.2) (hpow x.1 y.2.2)⟩, rfl, rfl,
      huniq _ (isFraction_add f H (hg x) (hg y))⟩
  · exact ⟨⟨x.1 + y.1, _, (mul_add m x.1 y.1).symm ▸ mul_mem_semiPart (hℓ := hℓ) (hℓ1 := hℓ1)
      (hq := hq) x.2.2 y.2.2⟩, rfl, rfl, huniq _ (isFraction_mul hℓ hℓ1 hq ξ (hg x) (hg y))⟩
  · have hc := H.semi 0 _ ((FramedLocusRing.action Q d).algebraMap_semiInvariant _ θ a)
    rw [AlgHom.commutes] at hc
    refine ⟨⟨0, algebraMap ℂ _ a, (mul_zero m).symm ▸ hc⟩, rfl, rfl, ?_⟩
    refine (isFraction_algebraMap_iff.1 ?_).symm
    rw [AlgHom.commutes]
    exact hg ⟨0, algebraMap ℂ _ a, (mul_zero m).symm ▸ hc⟩

/-- **A section on `D(f)` is one fraction.**  With `R n` as in `exists_fraction_sections`, each
fraction `r / f ^ k` with `r` in `R (m k)` is exactly one section, and every section is one of these
fractions. -/
theorem existsUnique_isFraction (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) (θ : Q.I₀ → ℤ) {m : ℕ} (f : (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m) :
    (∀ k, ∀ r ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k),
      ∃! s : QuantumGlModuleAlgebra.Sections hℓ hℓ1 hq ξ θ f, s.IsFraction r k) ∧
    ∀ s : QuantumGlModuleAlgebra.Sections hℓ hℓ1 hq ξ θ f, ∃ k, ∃ r ∈
      QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k),
      s.IsFraction r k := by
  refine ⟨fun k r hr => ?_, fun s => ?_⟩
  · obtain ⟨s, hs⟩ := exists_section hℓ hℓ1 hq ξ (locusFrobenius_comm hℓ hℓ1 hq) f hr
    exact ⟨s, hs, fun t ht => sections_ext hℓ hℓ1 hq ξ
      (hFr := locusFrobenius_comm hℓ hℓ1 hq) (s := t) (ht.trans hs.symm)⟩
  · obtain ⟨k, r, hr⟩ := exists_isFraction_eq (hFr := locusFrobenius_comm hℓ hℓ1 hq) f
      (reductionCompatible_locusFrobenius (d := d) hℓ hℓ1 hq ξ θ) s
    exact ⟨k, r, r.2, hr⟩

end Supplements
