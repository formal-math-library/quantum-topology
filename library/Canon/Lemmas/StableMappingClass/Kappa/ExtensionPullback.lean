/-
The class of a central extension pulled back along a map of extensions.
-/
import Canon.Lemmas.StableMappingClass.ExtensionClass.Basic
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality

/-!
# Maps of central extensions by the integers

A map of central extensions that sends the generator to the `n`th power of the generator pulls
the class of the target back to `n` times the class of the source.

## Main results

* `StableMappingClass.IsExtensionClass.map_eq_smul`.
-/

universe u

open groupCohomology CategoryTheory

noncomputable section

namespace StableMappingClass

variable {k B B' : Type u} [CommRing k] [Group B] [Group B'] {A A' : Type*} [Group A] [Group A']
  {q : A →* B} {q' : A' →* B'} {t : A} {t' : A'}

/-- **Pulling back the class of an extension.** -/
theorem IsExtensionClass.map_eq_smul {e : groupCohomology (Rep.trivial k B k) 2}
    {e' : groupCohomology (Rep.trivial k B' k) 2} (h : IsExtensionClass q t e)
    (h' : IsExtensionClass q' t' e') (f : A' →* A) (φ : B' →* B) (hf : q.comp f = φ.comp q')
    (n : ℤ) (ht : f t' = t ^ n) :
    groupCohomology.map (A := Rep.trivial k B k) (B := Rep.trivial k B' k) φ (𝟙 _) 2 e =
      (n : k) • e' := by
  obtain ⟨-, hc, hto, hk, s, c, z, hs, hfs, hz, rfl⟩ := h
  obtain ⟨-, -, -, -, s', c', z', hs', hfs', hz', rfl⟩ := h'
  have hd : ∀ b, ∃ m : ℤ, f (s' b) = t ^ m * s (φ b) := fun b => by
    have hm : f (s' b) * (s (φ b))⁻¹ ∈ q.ker := by
      have e := DFunLike.congr_fun hf (s' b)
      simp only [MonoidHom.comp_apply] at e
      simp [MonoidHom.mem_ker, e, hs, hs']
    rw [hk, Subgroup.mem_zpowers_iff] at hm
    obtain ⟨m, hm⟩ := hm
    exact ⟨m, by rw [hm, inv_mul_cancel_right]⟩
  choose m hm using hd
  have key : ∀ a b, m a + m b + c (φ a) (φ b) = n * c' a b + m (a * b) := fun a b => by
    rw [← zpow_eq_zpow_iff_of_not_isOfFinOrder hto]
    apply mul_right_cancel (b := s (φ (a * b)))
    calc t ^ (m a + m b + c (φ a) (φ b)) * s (φ (a * b))
        = t ^ m a * (t ^ m b * (s (φ a) * s (φ b))) := by
          rw [map_mul, hfs, zpow_add, zpow_add]; group
      _ = t ^ m a * (s (φ a) * (t ^ m b * s (φ b))) := by
          rw [← mul_assoc (t ^ m b), ← zpow_mul_comm_of_mem_center hc (m b) (s (φ a)), mul_assoc]
      _ = f (s' a * s' b) := by rw [map_mul, hm, hm, mul_assoc]
      _ = t ^ (n * c' a b + m (a * b)) * s (φ (a * b)) := by
          rw [hfs', map_mul, map_zpow, ht, hm, ← zpow_mul, zpow_add]; group
  obtain ⟨z₁, hz₁, hz₁x⟩ := map_π φ z
  refine hz₁.trans ?_
  rw [← map_smul, ← sub_eq_zero, ← map_sub, TrivialCup.π_eq_zero_iff,
    show (ComplexShape.up ℕ).prev 2 = 1 from CochainComplex.prev_nat_succ 1]
  refine ⟨fun y => -(m (y 0) : k), ?_⟩
  apply (ModuleCat.mono_iff_injective (iCocycles _ 2)).1 inferInstance
  rw [map_sub, map_smul]
  refine (ConcreteCategory.congr_hom ((inhomogeneousCochains _).toCycles_i 1 2) _).trans ?_
  rw [inhomogeneousCochains.d_def]
  funext x
  refine (d_one_apply (fun b => -(m b : k)) x).trans ?_
  change _ = iCocycles (Rep.trivial k B' k) 2 z₁ x -
    (n : k) * iCocycles (Rep.trivial k B' k) 2 z' x
  rw [hz₁x, hz, hz']
  have key' := congrArg (fun i : ℤ => (i : k)) (key (x 0) (x 1))
  push_cast at key'
  simp only [Function.comp_apply]
  linear_combination -key'

end StableMappingClass
