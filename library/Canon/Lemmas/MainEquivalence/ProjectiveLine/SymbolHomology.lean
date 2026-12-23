import Canon.Lemmas.MainEquivalence.Frame.FilteredComplex
import Canon.Lemmas.MainEquivalence.ProjectiveLine.SymbolComplex

/-!
# Direct images along the projective line and the cohomology of symbols

## Main results

* `LineSheaf.IsFiltration.exists_isGood_homology`
* `LineSheaf.IsFiltration.lengthAt_ker_symbol_eq`
-/

noncomputable section

open MvPolynomial DifferentialFrame DifferentialFrame.Filtration

/-- Isomorphic complexes have isomorphic homology. -/
def LinearMap.homologyCongr {S A B C A' B' : Type*} [Ring S] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C] [AddCommGroup A'] [Module S A']
    [AddCommGroup B'] [Module S B'] {f : A →ₗ[S] B} {g : B →ₗ[S] C} {f' : A' →ₗ[S] B'}
    {g' : B' →ₗ[S] C} (a : A ≃ₗ[S] A') (b : B ≃ₗ[S] B') (hf : ∀ x, f' (a x) = b (f x))
    (hg : ∀ x, g' (b x) = g x) : f.Homology g ≃ₗ[S] f'.Homology g' :=
  let c : LinearMap.ker g ≃ₗ[S] LinearMap.ker g' := b.ofSubmodules _ _ (by
    ext y
    obtain ⟨y, rfl⟩ := b.surjective y
    rw [Submodule.mem_map_equiv, b.symm_apply_apply, LinearMap.mem_ker, LinearMap.mem_ker, hg])
  Submodule.Quotient.equiv _ _ c (by
    ext y
    obtain ⟨y, rfl⟩ := c.surjective y
    rw [Submodule.mem_map_equiv, c.symm_apply_apply]
    change (y : B) ∈ LinearMap.range f ↔ b y ∈ LinearMap.range f'
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨a x, by rw [hf, hx]⟩
    · rintro ⟨x, hx⟩
      exact ⟨a.symm x, b.injective (by rw [← hf, a.apply_symm_apply, hx])⟩)

namespace LineSheaf.IsFiltration

variable {R D M₀ M₁ M : Type*} [CommRing R] [IsNoetherianRing R] [Ring D] {n : ℕ}
  {Φ : DifferentialFrame R D n}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁] [AddCommGroup M] [Module D M]
  {L : LineSheaf D M₀ M₁ M} {F₀ : Φ.Filtration M₀} {F₁ : Φ.Filtration M₁} {F : Φ.Filtration M}
  (h : L.IsFiltration F₀ F₁ F) {f : L.FormMap} (hf : f.RaisesDegree F₀ F₁ F)

/-- The cohomology of the symbol in degree `0`. -/
def grHomology : (h.symbol hf).d.Homology (h.symbol hf).e ≃ₗ[MvPolynomial (Fin n) R]
    (grMap _ _ f.d (h.d_mem hf)).Homology (grMap _ _ f.e (h.e_mem hf)) :=
  LinearMap.homologyCongr grSource grMiddle (h.grMap_d_grSource hf) (h.grMap_e_grMiddle hf)

/-- The cohomology of the symbol in degree `-1`. -/
def grKer : LinearMap.ker (h.symbol hf).d ≃ₗ[MvPolynomial (Fin n) R]
    LinearMap.ker (grMap _ _ f.d (h.d_mem hf)) :=
  grSource.ofSubmodules _ _ (by
    ext y
    obtain ⟨y, rfl⟩ := grSource.surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker, LinearMap.mem_ker,
      h.grMap_d_grSource hf, LinearEquiv.map_eq_zero_iff])

omit [IsNoetherianRing R] in
theorem range_symbol_e :
    LinearMap.range (h.symbol hf).e = LinearMap.range (grMap _ _ f.e (h.e_mem hf)) := by
  rw [← LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range grMiddle)]
  exact congrArg _ (LinearMap.ext fun x => (h.grMap_e_grMiddle hf x).symm)

/-- **Direct images** have good filtrations if the cohomology of the symbol is finitely generated.
-/
theorem exists_isGood_homology (hE : Module.Finite (MvPolynomial (Fin n) R)
      ((h.symbol hf).d.Homology (h.symbol hf).e)) :
    ∃ K : Φ.Filtration (f.d.Homology f.e), K.IsGood ∧
      Module.annihilator (MvPolynomial (Fin n) R) ((h.symbol hf).d.Homology (h.symbol hf).e) ≤
        Module.annihilator (MvPolynomial (Fin n) R) K.Gr := by
  rw [(h.grHomology hf).annihilator_eq]
  exact Filtration.exists_isGood_homology (h.d_mem hf) (h.e_mem hf) f.e_comp_d
    (Module.Finite.equiv (h.grHomology hf))

/-- **Lengths at a point outside the characteristic varieties** of the direct images in degrees `-1`
and `0`: the cohomology of the symbol in these degrees has the same length. -/
theorem lengthAt_ker_symbol_eq
    (hE : Module.Finite (MvPolynomial (Fin n) R) ((h.symbol hf).d.Homology (h.symbol hf).e))
    (hH : Module.Finite (MvPolynomial (Fin n) R) (F.Gr ⧸ LinearMap.range (h.symbol hf).e))
    (θ : PrimeSpectrum (MvPolynomial (Fin n) R))
    (h₁ : θ ∉ Module.support (MvPolynomial (Fin n) R) (F.Gr ⧸ LinearMap.range (h.symbol hf).e))
    (hd : θ ∉ Φ.characteristicPrimes (LinearMap.ker f.d))
    (hde : θ ∉ Φ.characteristicPrimes (f.d.Homology f.e)) :
    Module.lengthAt θ.asIdeal (LinearMap.ker (h.symbol hf).d) =
      Module.lengthAt θ.asIdeal ((h.symbol hf).d.Homology (h.symbol hf).e) := by
  rw [range_symbol_e] at hH h₁
  rw [(h.grHomology hf).lengthAt_eq θ.asIdeal, (h.grKer hf).lengthAt_eq θ.asIdeal]
  exact length_ker_grMap_eq (h.d_mem hf) (h.e_mem hf) f.e_comp_d
    (Module.Finite.equiv (h.grHomology hf)) hH θ h₁ hd hde

end LineSheaf.IsFiltration
