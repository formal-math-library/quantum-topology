import Canon.Lemmas.RingTheory.RegularLocal.Syzygy
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Ideal.Height

/-!
# Projective dimension over regular rings

Over a regular ring of Krull dimension at most `d` every finite module has projective dimension
at most `d`.

## Main results

* `Module.SyzygiesFree.hasProjectiveDimensionLE`: free syzygies bound the projective dimension.
* `IsRegularRing.hasProjectiveDimensionLE_of_ringKrullDim_le`: the theorem.
-/

universe u

open CategoryTheory

/-- If all `n`-th syzygies of a finite module are free, its projective dimension is at most `n`. -/
theorem Module.SyzygiesFree.hasProjectiveDimensionLE {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Module.SyzygiesFree R n M) : HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  induction n generalizing M with
  | zero =>
    have : Module.Free R M := h
    exact (projective_iff_hasProjectiveDimensionLE_zero _).1
      ((IsProjective.iff_projective (R := R) M).1 inferInstance)
  | succ n ih =>
    obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' R M
    have hS := LinearMap.shortExact_shortComplexKer hπ
    have hP : CategoryTheory.Projective π.shortComplexKer.X₂ :=
      (IsProjective.iff_projective (R := R) (Fin k → R)).1 inferInstance
    exact (hS.hasProjectiveDimensionLT_X₃_iff n hP).2 (ih (h k π hπ))

/-- Over a regular ring of dimension at most `d`, finite modules have projective dimension at
most `d`. -/
theorem IsRegularRing.hasProjectiveDimensionLE_of_ringKrullDim_le {R : Type u} [CommRing R]
    [IsRegularRing R] {d : ℕ} (hd : ringKrullDim R ≤ d) (M : ModuleCat.{u} R) [Module.Finite R M] :
    HasProjectiveDimensionLE M d := by
  refine (M.hasProjectiveDimensionLE_iff_forall_maximalSpectrum d).2 fun p => ?_
  have : Module.Finite (Localization.AtPrime p.asIdeal) (M.localizedModule p.asIdeal.primeCompl) :=
    Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl
      (M.localizedModuleMkLinearMap p.asIdeal.primeCompl)
  let L := Localization.AtPrime p.asIdeal
  have hle : (IsLocalRing.maximalIdeal L).spanFinrank ≤ d := by
    have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := L)).trans
      (IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal L)
    have h' := h.trans_le (Ideal.height_le_ringKrullDim_of_isPrime.trans hd)
    exact_mod_cast h'
  have := (IsRegularLocalRing.syzygiesFree L
    (M.localizedModule p.asIdeal.primeCompl)).hasProjectiveDimensionLE
  exact hasProjectiveDimensionLT_of_ge _ _ _ (Nat.succ_le_succ hle)
