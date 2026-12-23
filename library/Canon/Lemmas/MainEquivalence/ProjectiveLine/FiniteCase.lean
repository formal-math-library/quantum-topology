import Canon.Lemmas.MainEquivalence.ProjectiveLine.ChartFiltration
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Components
import Canon.Lemmas.MainEquivalence.ProjectiveLine.EmptyFibres
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Filtration
import Canon.Lemmas.MainEquivalence.ProjectiveLine.OuterCohomology
import Canon.Lemmas.MainEquivalence.ProjectiveLine.SymbolHomology
import Canon.Lemmas.MainEquivalence.ProjectiveLine.VerticalComponent
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Direct images of finitely generated modules along the projective line

The characteristic variety of the direct image in degree `0` of a finitely generated module is found
from the cohomology of the symbols of a good filtration. There is none where the fibre of the
characteristic variety is empty. Where the fibre is finite, the Euler characteristic of the symbols
is positive: by Gabber's theorem, no point of the fibre is a component of the characteristic
variety.

## Main result

* `LineSheaf.FormMap.mem_characteristicPrimes_homology_iff_of_finite`
-/

noncomputable section

open MvPolynomial DifferentialFrame DifferentialFrame.Filtration

namespace DifferentialFrame.Filtration.IsGood

variable {R E : Type*} [CommRing R] [IsNoetherianRing R] [Ring E] {n : ℕ}
  {Ψ : DifferentialFrame (Polynomial R) E (n + 1)} {M : Type*} [AddCommGroup M] [Module E M]
  {G : Ψ.Filtration M}

/-- A covector outside the characteristic variety that vanishes along the line gives an equation of
the characteristic variety that does not vanish at all of these covectors. -/
theorem exists_lineRestrict_notMem (hG : G.IsGood)
    {q : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (Polynomial R))}
    (hq : q ∉ Ψ.characteristicPrimes M) (hX : X (Fin.last n) ∈ q.asIdeal) :
    ∃ s ∈ Module.annihilator (MvPolynomial (Fin (n + 1)) (Polynomial R)) G.Gr,
      lineRestrict R n s ∉ (q.comap (lineSymbol R n)).asIdeal.map Polynomial.C := by
  rw [hG.characteristicPrimes_eq] at hq
  obtain ⟨s, hs, hsq⟩ := Set.not_subset.1 hq
  refine ⟨s, hs, fun h => hsq ?_⟩
  obtain ⟨u, hu⟩ := exists_eq_lineExtend s
  rw [hu]
  refine add_mem ?_ (Ideal.mul_mem_left _ _ hX)
  rw [lineExtend, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
  exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_C_iff.1 h i)

/-- An equation of the characteristic variety that does not vanish at all covectors over a point
that vanish along the line gives one of these covectors outside the characteristic variety. -/
theorem exists_notMem_characteristicPrimes (hG : G.IsGood)
    {s : MvPolynomial (Fin (n + 1)) (Polynomial R)}
    (hs : s ∈ Module.annihilator (MvPolynomial (Fin (n + 1)) (Polynomial R)) G.Gr)
    {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hθ : lineRestrict R n s ∉ θ.asIdeal.map Polynomial.C) :
    ∃ q, q ∉ Ψ.characteristicPrimes M ∧ X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ := by
  have h1 : ∀ x, lineRestrict R n (lineSymbol R n x) = Polynomial.C x := fun x => by
    have h2 := DFunLike.congr_fun (lineRestrict_comp_lineExtend (R := R) (n := n)) (Polynomial.C x)
    simpa [lineExtend] using h2
  have : (θ.asIdeal.map Polynomial.C).IsPrime := Ideal.isPrime_map_C_of_isPrime
  refine ⟨⟨(θ.asIdeal.map Polynomial.C).comap (lineRestrict R n), inferInstance⟩, ?_, ?_, ?_⟩
  · rw [hG.characteristicPrimes_eq]
    exact fun h => hθ (h hs)
  · simp [lineRestrict]
  · refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
    change lineRestrict R n (lineSymbol R n x) ∈ θ.asIdeal.map Polynomial.C ↔ _
    rw [h1, Ideal.mem_map_C_iff]
    refine ⟨fun h => by simpa using h 0, fun h i => ?_⟩
    rw [Polynomial.coeff_C]
    split_ifs
    · exact h
    · exact zero_mem _

end DifferentialFrame.Filtration.IsGood

namespace LineSheaf.FormMap

variable {R D E₀ E₁ M₀ M₁ M : Type*} [CommRing R] [IsNoetherianRing R] [Algebra ℚ R] [Ring D]
  [Ring E₀] [Ring E₁] {n : ℕ} [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁]
  [AddCommGroup M] [Module D M] [Module E₀ M₀] [Module E₁ M₁]
  {L : LineSheaf D M₀ M₁ M} (f : L.FormMap) {Φ : DifferentialFrame R D n}
  {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)}
  {Ψ₁ : DifferentialFrame (Polynomial R) E₁ (n + 1)}

/-- **Finitely generated modules**: if the covectors over `θ` that vanish along the line do not all
belong to the characteristic variety, then `θ` belongs to the characteristic variety of the direct
image if and only if one of them does. -/
theorem mem_characteristicPrimes_homology_iff_of_finite [Module.Finite E₀ M₀] [Module.Finite E₁ M₁]
    (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁) (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hθ₀ : ∃ q, q ∉ Ψ₀.characteristicPrimes M₀ ∧ X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ)
    (hθ₁ : ∃ q, q ∉ Ψ₁.characteristicPrimes M₁ ∧ X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ) :
    θ ∈ Φ.characteristicPrimes (f.d.Homology f.e) ↔
      (∃ q ∈ Ψ₀.characteristicPrimes M₀, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ) ∨
      ∃ q ∈ Ψ₁.characteristicPrimes M₁, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ := by
  obtain ⟨F₀, F₁, F, hF₀, hF₁, h₀F, h₁F⟩ := exists_isGood h₀ h₁ h
  have hF : L.IsFiltration (h₀.restrict F₀) (h₁.restrict F₁) F :=
    ⟨h₀.t_mem_restrict F₀, h₁.t_mem_restrict F₁, h₀F, h₁F⟩
  have hf := hF.raisesDegree h (h₀.d_mem_restrict F₀) (h₁.d_mem_restrict F₁)
  let := lineAlgebra R n
  let := h₀.grModule F₀
  let := h₁.grModule F₁
  have := h₀.isScalarTower_grModule F₀
  have := h₁.isScalarTower_grModule F₁
  have := h₀.finite_grModule F₀ hF₀
  have := h₁.finite_grModule F₁ hF₁
  have hξ := hF.symbol_op_coord h hf
  have hT := adjoin_eq_top (R := R) (n := n)
  have ht₀ := h₀.grMap_t F₀
  have ht₁ := h₁.grMap_t F₁
  have hx₀ := h₀.grSucc_d F₀
  have hx₁ := h₁.grSucc_d F₁
  have hE := (hF.symbol hf).finite_homology hξ hT ht₀ hx₀ hT ht₁ hx₁
  have hH := (hF.symbol hf).finite_coker hξ hT ht₀ hx₀ ht₁ hx₁
  -- the characteristic varieties are the supports of the symbols
  have hs₀ : ∀ q, q ∈ Module.support (MvPolynomial (Fin (n + 1)) (Polynomial R))
      (h₀.restrict F₀).Gr ↔ q ∈ Ψ₀.characteristicPrimes M₀ := fun q => by
    rw [Module.support_eq_zeroLocus, h₀.annihilator_grModule, hF₀.characteristicPrimes_eq]
    rfl
  have hs₁ : ∀ q, q ∈ Module.support (MvPolynomial (Fin (n + 1)) (Polynomial R))
      (h₁.restrict F₁).Gr ↔ q ∈ Ψ₁.characteristicPrimes M₁ := fun q => by
    rw [Module.support_eq_zeroLocus, h₁.annihilator_grModule, hF₁.characteristicPrimes_eq]
    rfl
  constructor
  · intro hθ
    by_contra! hc
    obtain ⟨K, hK, hK'⟩ := hF.exists_isGood_homology hf hE
    refine (hF.symbol hf).notMem_support_homology hξ hT ht₀ hx₀ hT ht₁ hx₁ θ
      (fun q hq hX h => hc.1 q ((hs₀ q).1 hq) hX h) (fun q hq hX h => hc.2 q ((hs₁ q).1 hq) hX h) ?_
    rw [Module.support_eq_zeroLocus]
    rw [hK.characteristicPrimes_eq] at hθ
    exact hK'.trans hθ
  · intro hθ
    obtain ⟨q₀, hq₀, hqX₀, rfl⟩ := hθ₀
    obtain ⟨q₁, hq₁, hqX₁, hqθ⟩ := hθ₁
    obtain ⟨s₀, hs₀', hsθ₀⟩ := hF₀.exists_lineRestrict_notMem hq₀ hqX₀
    obtain ⟨s₁, hs₁', hsθ₁⟩ := hF₁.exists_lineRestrict_notMem hq₁ hqX₁
    rw [hqθ] at hsθ₁
    set θ := q₀.comap (lineSymbol R n)
    -- a minimal point below `θ` with a covector in the characteristic variety
    let Y : Set (PrimeSpectrum (MvPolynomial (Fin n) R)) := {p | p ≤ θ ∧
      ((∃ q ∈ Ψ₀.characteristicPrimes M₀, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = p) ∨ ∃ q ∈ Ψ₁.characteristicPrimes M₁,
          X (Fin.last n) ∈ q.asIdeal ∧ q.comap (lineSymbol R n) = p)}
    obtain ⟨p, ⟨hpθ, hp⟩, hmin⟩ := (InvImage.wf (fun p : PrimeSpectrum (MvPolynomial (Fin n) R) =>
      p.asIdeal.height) wellFounded_lt).has_min Y ⟨θ, le_rfl, hθ⟩
    have hmin' : ∀ p' ∈ Y, p' ≤ p → p' = p := fun p' hp' hle => by
      by_contra hne
      exact hmin p' hp' (Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hle
        fun h => hne (PrimeSpectrum.ext h)))
    by_contra hc
    have hpc : p ∉ Φ.characteristicPrimes (f.d.Homology f.e) := fun ⟨N, G, hG, hGp⟩ =>
      hc ⟨N, G, hG, hGp.trans hpθ⟩
    have hsp₀ : lineRestrict R n s₀ ∉ p.asIdeal.map Polynomial.C :=
      fun h => hsθ₀ (Ideal.map_mono hpθ h)
    have hsp₁ : lineRestrict R n s₁ ∉ p.asIdeal.map Polynomial.C :=
      fun h => hsθ₁ (Ideal.map_mono hpθ h)
    obtain ⟨u₀, hu₀⟩ := exists_eq_lineExtend s₀
    obtain ⟨u₁, hu₁⟩ := exists_eq_lineExtend s₁
    have hga₀ : Polynomial.aeval (C Polynomial.X : MvPolynomial (Fin (n + 1)) (Polynomial R))
        (lineRestrict R n s₀) + u₀ * X (Fin.last n) ∈
          Module.annihilator (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h₀.restrict F₀).Gr := by
      rw [h₀.annihilator_grModule]
      exact hu₀ ▸ hs₀'
    have hga₁ : Polynomial.aeval (C Polynomial.X : MvPolynomial (Fin (n + 1)) (Polynomial R))
        (lineRestrict R n s₁) + u₁ * X (Fin.last n) ∈
          Module.annihilator (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h₁.restrict F₁).Gr := by
      rw [h₁.annihilator_grModule]
      exact hu₁ ▸ hs₁'
    have hk : p ∉ Φ.characteristicPrimes (LinearMap.ker f.d) := by
      obtain ⟨q, hq, hX, rfl⟩ := hF₀.exists_notMem_characteristicPrimes hs₀' hsp₀
      exact f.notMem_characteristicPrimes_ker h₀ h₁.d_t Φ.exists_nsmul_eq_one hX hq
    have hl := hF.lengthAt_ker_symbol_eq hf hE hH p
      ((hF.symbol hf).notMem_support_coker hξ hT ht₀ hx₀ ht₁ hx₁ p hsp₀ hga₀) hk hpc
    obtain ⟨hc₀, hc₁⟩ := (hF.symbol hf).mem_minimalPrimes hξ hT ht₀ hx₀ hT hx₁ p
      (fun q hq hX hle => hmin' _ ⟨hle.trans hpθ, .inl ⟨q, (hs₀ q).1 hq, hX, rfl⟩⟩ hle)
      (fun q hq hX hle => hmin' _ ⟨hle.trans hpθ, .inr ⟨q, (hs₁ q).1 hq, hX, rfl⟩⟩ hle)
      hsp₀ hga₀ hsp₁ hga₁ hl
    rw [h₀.annihilator_grModule] at hc₀
    rw [h₁.annihilator_grModule] at hc₁
    obtain ⟨q, hq, hX, rfl⟩ | ⟨q, hq, hX, rfl⟩ := hp
    · have hq' := hc₀ q ((hs₀ q).2 hq) hX rfl
      exact hsp₀ (h₀.lineRestrict_mem_map hF₀ hq' hX (hq'.1.2 hs₀'))
    · have hq' := hc₁ q ((hs₁ q).2 hq) hX rfl
      exact hsp₁ (h₁.lineRestrict_mem_map hF₁ hq' hX (hq'.1.2 hs₁'))

end LineSheaf.FormMap
