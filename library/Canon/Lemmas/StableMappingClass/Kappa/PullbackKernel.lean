import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Canon.Lemmas.StableMappingClass.ExtensionClass.Basic

/-!
# Classes killed by a central extension

The classes of degree two of a group that vanish on a central extension by the integers are the
multiples of the class of the extension.

## Main results

* `StableMappingClass.IsExtensionClass.map_eq_zero_iff`
-/

universe u

open groupCohomology CategoryTheory

namespace StableMappingClass

variable {k A B : Type u} [CommRing k] [Group A] [Group B] {q : A →* B} {t : A}
  {e : groupCohomology (Rep.trivial k B k) 2}

/-- A two-cocycle with trivial coefficients has class zero if and only if it is the coboundary of a
function on the group. -/
theorem π_two_eq_zero_iff (z : cocycles (Rep.trivial k B k) 2) :
    π (Rep.trivial k B k) 2 z = 0 ↔
      ∃ f : B → k, ∀ a b, iCocycles (Rep.trivial k B k) 2 z ![a, b] = f b - f (a * b) + f a := by
  rw [TrivialCup.π_eq_zero_iff,
    show (ComplexShape.up ℕ).prev 2 = 1 from CochainComplex.prev_nat_succ 1]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨fun b => w ![b], fun a b => ?_⟩
    refine (congrFun (ConcreteCategory.congr_hom
      ((inhomogeneousCochains _).toCycles_i 1 2) w) ![a, b]).trans ?_
    rw [inhomogeneousCochains.d_def]
    conv_lhs => rw [show w = fun y => w ![y 0] from funext fun y =>
      congrArg w (funext fun i => by fin_cases i; rfl)]
    exact d_one_apply (fun b => w ![b]) ![a, b]
  · rintro ⟨f, hf⟩
    refine ⟨fun y => f (y 0), ?_⟩
    apply (ModuleCat.mono_iff_injective (iCocycles _ 2)).1 inferInstance
    refine (ConcreteCategory.congr_hom ((inhomogeneousCochains _).toCycles_i 1 2) _).trans ?_
    rw [inhomogeneousCochains.d_def]
    funext x
    refine (d_one_apply f x).trans ?_
    rw [← hf]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- **The kernel of the pull-back to a central extension** by the integers is spanned by the class
of the extension. -/
theorem IsExtensionClass.map_eq_zero_iff (h : IsExtensionClass q t e)
    (x : groupCohomology (Rep.trivial k B k) 2) :
    groupCohomology.map (A := Rep.trivial k B k) q (𝟙 (Rep.trivial k A k)) 2 x = 0 ↔
      ∃ r : k, x = r • e := by
  obtain ⟨-, hc, hto, hk, s, c, z, hs, hfs, hz, rfl⟩ := h
  constructor
  · induction x using groupCohomology_induction_on with | _ w
    obtain ⟨w', hw', hw'x⟩ := map_π q w
    intro h0
    rw [hw', π_two_eq_zero_iff] at h0
    obtain ⟨F, hF⟩ := h0
    have hF' : ∀ a b, iCocycles (Rep.trivial k B k) 2 w ![q a, q b] = F b - F (a * b) + F a :=
      fun a b => by
        rw [← hF, hw'x]
        exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
    have hq (m : ℤ) : q (t ^ m) = 1 :=
      MonoidHom.mem_ker.1 (hk ▸ Subgroup.zpow_mem_zpowers t m)
    have hadd (m : ℤ) (b : A) : F (t ^ m * b) = F b + F (t ^ m) - F 1 := by
      have h1 := hF' 1 b
      have h2 := hF' (t ^ m) b
      rw [map_one, one_mul] at h1
      rw [hq] at h2
      linear_combination h2 - h1
    have hpow (m : ℤ) : F (t ^ m) - F 1 = m * (F t - F 1) := by
      have h1 (n : ℤ) : F (t ^ (n + 1)) = F (t ^ n) + F t - F 1 := by
        rw [add_comm, zpow_add, hadd, zpow_one]
      induction m with
      | zero => simp
      | succ n ih => rw [h1]; push_cast at ih ⊢; linear_combination ih
      | pred n ih =>
        have h2 := h1 (-n - 1)
        rw [sub_add_cancel] at h2
        push_cast at ih ⊢
        linear_combination ih - h2
    refine ⟨-(F t - F 1), ?_⟩
    rw [← sub_eq_zero, ← map_smul, ← map_sub, π_two_eq_zero_iff]
    refine ⟨fun b => F (s b), fun a b => ?_⟩
    rw [map_sub, map_smul]
    have h1 := hF' (s a) (s b)
    rw [hfs, hadd, hs, hs] at h1
    have h2 := hz ![a, b]
    have h3 := hpow (c a b)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    show iCocycles (Rep.trivial k B k) 2 w ![a, b] -
      -(F t - F 1) * iCocycles (Rep.trivial k B k) 2 z ![a, b] = _
    rw [h2]
    linear_combination h1 - h3
  · rintro ⟨r, rfl⟩
    obtain ⟨z', hz', hz'x⟩ := map_π q z
    have hn (a : A) : ∃ m : ℤ, a = t ^ m * s (q a) := by
      have hm : a * (s (q a))⁻¹ ∈ q.ker := by simp [hs]
      rw [hk, Subgroup.mem_zpowers_iff] at hm
      obtain ⟨m, hm⟩ := hm
      exact ⟨m, by rw [hm]; group⟩
    choose n hn using hn
    have key (a b : A) : n (a * b) = n a + n b + c (q a) (q b) := by
      rw [← zpow_eq_zpow_iff_of_not_isOfFinOrder hto]
      apply mul_right_cancel (b := s (q (a * b)))
      calc t ^ n (a * b) * s (q (a * b)) = a * b := (hn _).symm
        _ = t ^ n a * (s (q a) * t ^ n b) * s (q b) := by
          conv_lhs => rw [hn a, hn b]
          group
        _ = t ^ n a * t ^ n b * (s (q a) * s (q b)) := by
          rw [zpow_mul_comm_of_mem_center hc]; group
        _ = t ^ (n a + n b + c (q a) (q b)) * s (q (a * b)) := by
          rw [hfs, map_mul, zpow_add, zpow_add]; group
    rw [map_smul, hz', (π_two_eq_zero_iff z').2 ⟨fun a => -(n a : k), fun a b => ?_⟩, smul_zero]
    rw [hz'x, hz]
    have h1 := congrArg (fun m : ℤ => (m : k)) (key a b)
    push_cast at h1
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -h1

end StableMappingClass
