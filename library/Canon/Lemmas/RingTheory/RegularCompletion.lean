/-
Completions of noetherian and of regular local rings.
-/
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Completions of regular rings

The completion of a noetherian ring is noetherian (`AdicCompletion.isNoetherianRing`), and the
completion at a regular point is a regular local ring (`AdicCompletion.isRegularLocalRing`), with
the same residue field at a rational point (`AdicCompletion.exists_isRegularLocalRing_algHom`).
-/

open IsLocalRing

namespace AdicCompletion

/-- A surjective homomorphism of rings induces one of their completions. -/
theorem exists_surjective_ringHom {P R : Type*} [CommRing P] [CommRing R] {J : Ideal P}
    (hJ : J.FG) {φ : P →+* R} (hφ : Function.Surjective φ) :
    ∃ f : AdicCompletion J P →+* AdicCompletion (J.map φ) R, Function.Surjective f := by
  have h (n : ℕ) : J ^ n ≤ (J.map φ ^ n).comap φ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  let g (n : ℕ) : AdicCompletion J P →+* R ⧸ J.map φ ^ n :=
    (Ideal.quotientMap (J.map φ ^ n) φ (h n)).comp (evalₐ J n).toRingHom
  have hg {m n : ℕ} (hle : m ≤ n) : (Ideal.Quotient.factorPow (J.map φ) hle).comp (g n) = g m := by
    refine RingHom.ext fun x => ?_
    obtain ⟨a, rfl⟩ := mk_surjective J P x
    have h1 := a.2 hle
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
    have h2 := h m h1
    rw [Ideal.mem_comap, map_sub] at h2
    have h3 (k : ℕ) : g k (mk J P a) = Ideal.Quotient.mk _ (φ (a k)) := by
      change Ideal.quotientMap _ φ (h k) (evalₐ J k (mk J P a)) = _
      rw [evalₐ_mk]
      rfl
    rw [RingHom.comp_apply, h3, h3]
    exact (Ideal.Quotient.eq.2 h2).symm
  let f := liftRingHom (J.map φ) g hg
  have hf : f.comp (algebraMap P (AdicCompletion J P)) =
      (algebraMap R (AdicCompletion (J.map φ) R)).comp φ := by
    refine RingHom.ext fun x => ext_evalₐ fun n => ?_
    exact evalₐ_liftRingHom (J.map φ) g hg n _
  refine ⟨f, ?_⟩
  have := isAdicComplete_self J hJ
  have := isAdicComplete_self (J.map φ) (hJ.map φ)
  have hmap : (J.map (algebraMap P (AdicCompletion J P))).map f =
      (J.map φ).map (algebraMap R (AdicCompletion (J.map φ) R)) := by
    rw [Ideal.map_map, hf, Ideal.map_map]
  have : IsHausdorff ((J.map (algebraMap P (AdicCompletion J P))).map f)
      (AdicCompletion (J.map φ) R) := hmap ▸ (isAdicComplete_self (J.map φ) (hJ.map φ)).1
  refine surjective_of_mk_map_comp_surjective (I := J.map (algebraMap P (AdicCompletion J P))) f ?_
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalOneₐ (J.map φ) z)
  obtain ⟨p, rfl⟩ := hφ r
  refine ⟨algebraMap _ _ p, Ideal.Quotient.eq.2 ?_⟩
  rw [hmap, ← ker_evalOneₐ_eq_map _ (hJ.map φ), RingHom.sub_mem_ker_iff]
  exact (congrArg (evalOneₐ (J.map φ)) (RingHom.congr_fun hf p)).trans hr

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- **Completions of noetherian rings** are noetherian. -/
theorem isNoetherianRing (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  have hx : (MvPolynomial.idealOfVars (Fin n) R).map (MvPolynomial.eval x) =
      Submodule.span R (Set.range x) := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    exact congrArg (Ideal.span <| Set.range ·) (funext fun i => MvPolynomial.eval_X i)
  obtain ⟨f, hf⟩ := exists_surjective_ringHom (MvPolynomial.idealOfVars_fg (Fin n) R)
    (φ := MvPolynomial.eval x) fun r => ⟨MvPolynomial.C r, MvPolynomial.eval_C r⟩
  have := isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin n) R)
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  exact hx ▸ isNoetherianRing_of_surjective _ _ f hf

/-- **The completion at a regular point** is a regular local ring. -/
theorem isRegularLocalRing (m : Ideal R) [m.IsMaximal]
    [IsRegularLocalRing (Localization.AtPrime m)] : IsRegularLocalRing (AdicCompletion m R) := by
  have := isNoetherianRing m
  have hm := isMaximal_map_of_le m m le_rfl (IsNoetherian.noetherian m)
  have := isAdicComplete_self m (IsNoetherian.noetherian m)
  have := isLocalRing_of_isAdicComplete_maximal (m.map (algebraMap R (AdicCompletion m R)))
  have hM := IsLocalRing.eq_maximalIdeal hm
  have hlo : (m.map (algebraMap R (AdicCompletion m R))).LiesOver m :=
    ⟨Ideal.IsMaximal.eq_of_le ‹_› (Ideal.comap_ne_top _ hm.ne_top) Ideal.le_comap_map⟩
  have hu (s : m.primeCompl) : IsUnit (algebraMap R (AdicCompletion m R) s) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← hM]
    exact fun h => s.2 (hlo.over.ge h)
  have hl : (maximalIdeal (Localization.AtPrime m)).map (IsLocalization.lift hu) =
      maximalIdeal (AdicCompletion m R) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, IsLocalization.lift_comp, hM]
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  calc ((maximalIdeal (AdicCompletion m R)).spanFinrank : WithBot ℕ∞)
      ≤ (maximalIdeal (Localization.AtPrime m)).spanFinrank := by
        exact_mod_cast hl ▸ Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
    _ = m.height := by
        rw [IsRegularLocalRing.spanFinrank_maximalIdeal,
          IsLocalization.AtPrime.ringKrullDim_eq_height m]
    _ ≤ (m.map (algebraMap R (AdicCompletion m R))).height := by
        rw [WithBot.coe_le_coe, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown m
          (m.map (algebraMap R (AdicCompletion m R)))]
        exact le_self_add
    _ = ringKrullDim (AdicCompletion m R) := by
        rw [hM, IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

/-- **The completion of a regular algebra at a rational point** is a complete regular local ring
with the same residue field. -/
theorem exists_isRegularLocalRing_algHom {k O : Type*} [Field k] [CommRing O] [IsRegularRing O]
    [Algebra k O] (χ : O →ₐ[k] k) :
    ∃ (_ : IsRegularLocalRing (AdicCompletion (RingHom.ker χ) O))
      (ε : AdicCompletion (RingHom.ker χ) O →ₐ[k] k), (∀ a, ε (algebraMap O _ a) = χ a) ∧
      RingHom.ker ε = maximalIdeal _ ∧
      (RingHom.ker χ).map (algebraMap O (AdicCompletion (RingHom.ker χ) O)) = maximalIdeal _ ∧
      IsAdicComplete (maximalIdeal (AdicCompletion (RingHom.ker χ) O))
        (AdicCompletion (RingHom.ker χ) O) := by
  let m := RingHom.ker χ
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k O a, by simp⟩
  have : IsRegularLocalRing (Localization.AtPrime m) := isRegularRing_iff.1 inferInstance m
  have h := isRegularLocalRing m
  have h1 := eq_maximalIdeal (isMaximal_map_of_le m m le_rfl (IsNoetherian.noetherian m))
  let ε : AdicCompletion m O →ₐ[k] k :=
    (Ideal.Quotient.liftₐ m χ fun _ => id).comp ((evalOneₐ m).restrictScalars k)
  have h2 (a) : ε (algebraMap O _ a) = χ a := rfl
  refine ⟨h, ε, h2, ?_, h1, h1 ▸ isAdicComplete_self m (IsNoetherian.noetherian m)⟩
  exact eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k _ a, by simp⟩)

end AdicCompletion
