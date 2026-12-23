import Canon.Lemmas.MainEquivalence.ProjectiveLine.ChartImages
import Canon.Lemmas.MainEquivalence.ProjectiveLine.DirectImage
import Canon.Lemmas.MainEquivalence.ProjectiveLine.LineCovector

/-!
# Covectors of direct images along the projective line

The direct image of a module or a complex along the projective line has a covector if and only if
the module or the complex has one that vanishes along the line, at some point of the line.

## Main results

* `LineSheaf.FormMap.isCharacteristic_homology_iff`: modules.
* `LineSheaf.FormMap.ChartImages.isCharacteristic_iff`: complexes.
-/

noncomputable section

open DifferentialFrame

universe u

namespace LineSheaf.FormMap

variable {R K : Type u} [CommRing R] [IsNoetherianRing R] [Algebra ℚ R] [Field K]
  {D E₀ E₁ : Type*} [Ring D] [Ring E₀] [Ring E₁] {n : ℕ} {Φ : DifferentialFrame R D n}
  {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)}
  {Ψ₁ : DifferentialFrame (Polynomial R) E₁ (n + 1)} {q : R →+* K} {ζ : Fin n → K}

section

variable {M₀ M₁ M : Type*} [AddCommGroup M₀] [Module D M₀] [Module E₀ M₀] [AddCommGroup M₁]
  [Module D M₁] [Module E₁ M₁] [AddCommGroup M] [Module D M] {L : LineSheaf D M₀ M₁ M}
  (f : L.FormMap)

omit [IsNoetherianRing R] in
theorem not_isCharacteristic_ker (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h₁ : ∀ x, f.op₁ (L.coord₁ x) = L.coord₁ (f.op₁ x) + x) {u : K}
    (hu : lineCovector q ζ u ∉ Ψ₀.characteristicPrimes M₀) :
    ¬ Φ.IsCharacteristic (LinearMap.ker f.d) q ζ := by
  rw [IsCharacteristic, ← lineCovector_comap q ζ u]
  exact f.notMem_characteristicPrimes_ker h₀ h₁ Φ.exists_nsmul_eq_one
    (X_last_mem_lineCovector q ζ u) hu

omit [IsNoetherianRing R] in
theorem not_isCharacteristic_coker (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) {u : K}
    (hu : lineCovector q ζ u ∉ Ψ₀.characteristicPrimes M₀) :
    ¬ Φ.IsCharacteristic (M ⧸ LinearMap.range f.e) q ζ := by
  rw [IsCharacteristic, ← lineCovector_comap q ζ u]
  exact f.notMem_characteristicPrimes_coker h₀ h Φ.exists_nsmul_eq_one
    (X_last_mem_lineCovector q ζ u) hu

/-- **Covectors of the direct image** in degree zero. -/
theorem isCharacteristic_homology_iff [IsAlgClosed K] (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁) (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    {u₀ u₁ : K} (hu₀ : lineCovector q ζ u₀ ∉ Ψ₀.characteristicPrimes M₀)
    (hu₁ : lineCovector q ζ u₁ ∉ Ψ₁.characteristicPrimes M₁) :
    Φ.IsCharacteristic (f.d.Homology f.e) q ζ ↔
      (∃ v, lineCovector q ζ v ∈ Ψ₀.characteristicPrimes M₀) ∨
        ∃ v, lineCovector q ζ v ∈ Ψ₁.characteristicPrimes M₁ := by
  rw [← exists_lineCovector_iff, ← exists_lineCovector_iff]
  exact f.mem_characteristicPrimes_homology_iff h₀ h₁ h
    ⟨_, hu₀, X_last_mem_lineCovector q ζ u₀, lineCovector_comap q ζ u₀⟩
    ⟨_, hu₁, X_last_mem_lineCovector q ζ u₁, lineCovector_comap q ζ u₁⟩

end

variable {P₀ P₁ P N₀ N₁ N M₀ M₁ M A₀ A₁ A B₀ B₁ B E : Type*} [AddCommGroup P₀] [Module D P₀]
  [Module E₀ P₀] [AddCommGroup P₁] [Module D P₁] [AddCommGroup P] [Module D P] [AddCommGroup N₀]
  [Module D N₀] [Module E₀ N₀] [AddCommGroup N₁] [Module D N₁] [Module E₁ N₁] [AddCommGroup N]
  [Module D N] [AddCommGroup M₀] [Module D M₀] [Module E₀ M₀] [AddCommGroup M₁] [Module D M₁]
  [AddCommGroup M] [Module D M] [AddCommGroup A₀] [Module D A₀] [AddCommGroup A₁] [Module D A₁]
  [AddCommGroup A] [Module D A] [AddCommGroup B₀] [Module D B₀] [AddCommGroup B₁] [Module D B₁]
  [AddCommGroup B] [Module D B] [AddCommGroup E] [Module D E] {H : LineSheaf D P₀ P₁ P}
  {K' : LineSheaf D N₀ N₁ N} {L : LineSheaf D M₀ M₁ M} {h : H.FormMap} {g : K'.FormMap}
  {f : L.FormMap}

/-- **Covectors of the direct image of a complex along the projective line**: in each degree they
come from the covectors of the cohomology `g` of the complex that vanish along the line. -/
theorem ChartImages.isCharacteristic_iff [IsAlgClosed K] (a : h.ChartImages g A₀ A₁ A)
    (b : g.ChartImages f B₀ B₁ B) {δ : A →ₗ[D] E} {σ : E →ₗ[D] B₀ × B₁}
    (h₁ : Function.Exact a.diff δ) (h₂ : Function.Exact δ σ) (h₃ : Function.Exact σ b.diff)
    (hh₀ : IsLineChart Φ Ψ₀ H.coord₀ h.op₀) (hh : ∀ x, h.op (H.coord x) = H.coord (h.op x) + x)
    (hg₀ : IsLineChart Φ Ψ₀ K'.coord₀ g.op₀) (hg₁ : IsLineChart Φ Ψ₁ K'.coord₁ g.op₁)
    (hg : ∀ x, g.op (K'.coord x) = K'.coord (g.op x) + x)
    (hf₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (hf₁ : ∀ x, f.op₁ (L.coord₁ x) = L.coord₁ (f.op₁ x) + x) {u u₀ u₁ v : K}
    (hu : lineCovector q ζ u ∉ Ψ₀.characteristicPrimes P₀)
    (hu₀ : lineCovector q ζ u₀ ∉ Ψ₀.characteristicPrimes N₀)
    (hu₁ : lineCovector q ζ u₁ ∉ Ψ₁.characteristicPrimes N₁)
    (hv : lineCovector q ζ v ∉ Ψ₀.characteristicPrimes M₀) :
    Φ.IsCharacteristic E q ζ ↔ (∃ w, lineCovector q ζ w ∈ Ψ₀.characteristicPrimes N₀) ∨
      ∃ w, lineCovector q ζ w ∈ Ψ₁.characteristicPrimes N₁ :=
  (b.mem_characteristicPrimes_iff Φ a h₁ h₂ h₃ (h.not_isCharacteristic_coker hh₀ hh hu)
    (f.not_isCharacteristic_ker hf₀ hf₁ hv)).trans
      (g.isCharacteristic_homology_iff hg₀ hg₁ hg hu₀ hu₁)

end LineSheaf.FormMap
