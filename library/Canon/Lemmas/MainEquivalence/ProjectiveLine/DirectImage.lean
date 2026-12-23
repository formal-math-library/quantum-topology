import Canon.Lemmas.MainEquivalence.ProjectiveLine.FiniteCase
import Canon.Lemmas.MainEquivalence.ProjectiveLine.FiniteSubsheaf

/-!
# Direct images along the projective line in degree `0`

Let `M` be a module over the differential operators on the product of a base with the projective
line. If the covectors over a point `θ` that vanish along the line do not all belong to the
characteristic variety of `M`, then `θ` belongs to the characteristic variety of the direct image in
degree `0` if and only if one of them does.

## Main result

* `LineSheaf.FormMap.mem_characteristicPrimes_homology_iff`
-/

noncomputable section

open MvPolynomial DifferentialFrame

namespace LineSheaf.FormMap

variable {R D E₀ E₁ M₀ M₁ M : Type*} [CommRing R] [IsNoetherianRing R] [Algebra ℚ R] [Ring D]
  [Ring E₀] [Ring E₁] {n : ℕ} [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁]
  [AddCommGroup M] [Module D M] [Module E₀ M₀] [Module E₁ M₁] {L : LineSheaf D M₀ M₁ M}
  {f : L.FormMap} {Φ : DifferentialFrame R D n} {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)}
  {Ψ₁ : DifferentialFrame (Polynomial R) E₁ (n + 1)} {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
  (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀) (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁)
  (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
  (hθ₀ : ∃ q, q ∉ Ψ₀.characteristicPrimes M₀ ∧ X (Fin.last n) ∈ q.asIdeal ∧
    q.comap (lineSymbol R n) = θ)
  (hθ₁ : ∃ q, q ∉ Ψ₁.characteristicPrimes M₁ ∧ X (Fin.last n) ∈ q.asIdeal ∧
    q.comap (lineSymbol R n) = θ)
  {N₀ : Submodule E₀ M₀} {N₁ : Submodule E₁ M₁} {N : Submodule D M}
  (hN : L.IsSubsheaf (h₀.base N₀) (h₁.base N₁) N) (hf : ∀ y ∈ N, f.op y ∈ N)

include h hθ₀ hθ₁ in
/-- The direct image of a finitely generated subsheaf. -/
theorem mem_characteristicPrimes_subsheaf_iff (hN₀ : N₀.FG) (hN₁ : N₁.FG) :
    θ ∈ Φ.characteristicPrimes ((hN.formMap (h₀.d_mem_base N₀) (h₁.d_mem_base N₁) hf).d.Homology
        (hN.formMap (h₀.d_mem_base N₀) (h₁.d_mem_base N₁) hf).e) ↔
      (∃ q ∈ Ψ₀.characteristicPrimes N₀, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ) ∨
      ∃ q ∈ Ψ₁.characteristicPrimes N₁, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ := by
  let := h₀.baseModule N₀
  let := h₁.baseModule N₁
  have : Module.Finite E₀ (h₀.base N₀) := Module.Finite.iff_fg.2 hN₀
  have : Module.Finite E₁ (h₁.base N₁) := Module.Finite.iff_fg.2 hN₁
  obtain ⟨q₀, hq₀, hq₀'⟩ := hθ₀
  obtain ⟨q₁, hq₁, hq₁'⟩ := hθ₁
  exact mem_characteristicPrimes_homology_iff_of_finite _ (h₀.restrict_base N₀)
    (h₁.restrict_base N₁) (fun x => Subtype.ext (h x))
    ⟨q₀, fun h => hq₀ (characteristicPrimes_subset_of_injective N₀.subtype N₀.subtype_injective h),
      hq₀'⟩
    ⟨q₁, fun h => hq₁ (characteristicPrimes_subset_of_injective N₁.subtype N₁.subtype_injective h),
      hq₁'⟩

include hθ₀ in
/-- A point of the characteristic variety of the direct image of a subsheaf belongs to that of the
direct image. -/
theorem mem_characteristicPrimes_of_subsheaf
    (hθ : θ ∈ Φ.characteristicPrimes
      ((hN.formMap (h₀.d_mem_base N₀) (h₁.d_mem_base N₁) hf).d.Homology
        (hN.formMap (h₀.d_mem_base N₀) (h₁.d_mem_base N₁) hf).e)) :
    θ ∈ Φ.characteristicPrimes (f.d.Homology f.e) := by
  set κ := hN.homologyMap (h₀.d_mem_base N₀) (h₁.d_mem_base N₁) hf
  refine (characteristicPrimes_subset_of_exact _ _ κ.exact_subtype_ker_map hθ).resolve_left ?_
  let := h₀.quotientModule N₀
  let := h₁.quotientModule N₁
  obtain ⟨q, hq, hqX, rfl⟩ := hθ₀
  have hQ := notMem_characteristicPrimes_iff.1 <| notMem_characteristicPrimes_ker
    (hN.quotientFormMap (h₀.d_mem_base N₀) (h₁.d_mem_base N₁) hf) (h₀.mapQ_base N₀)
    (h₁.mapQ_base N₁).d_t Φ.exists_nsmul_eq_one hqX fun h =>
      hq (characteristicPrimes_subset_of_surjective N₀.mkQ N₀.mkQ_surjective h)
  refine notMem_characteristicPrimes_iff.2 fun y => ?_
  obtain ⟨y, hy⟩ := y
  obtain ⟨⟨y, hy'⟩, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hy)
  have hz₀ : f.op₀ z.1 = y.1 := congrArg Prod.fst hz
  have hz₁ : f.op₁ z.2 = y.2.1 := congrArg (fun w : M₀ × M₁ × M => w.2.1) hz
  have hz₂ : L.res₀ z.1 - L.res₁ z.2 = y.2.2 := congrArg (fun w : M₀ × M₁ × M => w.2.2) hz
  have hz₃ : L.res₀ z.1 - L.res₁ z.2 ∈ N := by rw [hz₂]; exact y.2.2.2
  obtain ⟨a, P, hP, hPθ, hPz⟩ := hQ ⟨(Submodule.Quotient.mk z.1, Submodule.Quotient.mk z.2),
    LinearMap.mem_ker.2 (Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 (hz₀ ▸ y.1.2))
      (Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 (hz₁ ▸ y.2.1.2))
        ((Submodule.Quotient.mk_eq_zero _).2 hz₃)))⟩
  refine ⟨a, P, hP, hPθ, Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ?_)⟩
  have hP₀ : P • z.1 ∈ h₀.base N₀ := (Submodule.Quotient.mk_eq_zero _).1
    (congrArg (fun w => (w : (M₀ ⧸ h₀.base N₀) × (M₁ ⧸ h₁.base N₁)).1) (congrArg Subtype.val hPz))
  have hP₁ : P • z.2 ∈ h₁.base N₁ := (Submodule.Quotient.mk_eq_zero _).1
    (congrArg (fun w => (w : (M₀ ⧸ h₀.base N₀) × (M₁ ⧸ h₁.base N₁)).2) (congrArg Subtype.val hPz))
  refine ⟨(⟨_, hP₀⟩, ⟨_, hP₁⟩), Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_)
    (Subtype.ext ?_))⟩
  · exact (map_smul f.op₀ P z.1).trans (congrArg (P • ·) hz₀)
  · exact (map_smul f.op₁ P z.2).trans (congrArg (P • ·) hz₁)
  · change L.res₀ (P • z.1) - L.res₁ (P • z.2) = P • (y.2.2 : M)
    rw [map_smul, map_smul, ← smul_sub, hz₂]

variable (f) in
include h₀ h₁ h hθ₀ hθ₁ in
/-- **Direct images along the projective line**: if the covectors over `θ` that vanish along the
line do not all belong to the characteristic variety, then `θ` belongs to the characteristic variety
of the direct image if and only if one of them does. -/
theorem mem_characteristicPrimes_homology_iff :
    θ ∈ Φ.characteristicPrimes (f.d.Homology f.e) ↔
      (∃ q ∈ Ψ₀.characteristicPrimes M₀, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ) ∨
      ∃ q ∈ Ψ₁.characteristicPrimes M₁, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ := by
  constructor
  · intro hθ
    obtain ⟨y, hy⟩ := not_forall.1 (mt notMem_characteristicPrimes_iff.2 (not_not.2 hθ))
    obtain ⟨⟨y, hy'⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨N₀, N₁, N, hN₀, hN₁, hN, hf, hy₀, hy₁, hy₂⟩ :=
      exists_isSubsheaf h₀ h₁ h y.1 y.2.1 y.2.2
    let κ := hN.homologyMap (h₀.d_mem_base N₀) (h₁.d_mem_base N₁) hf
    obtain ⟨z, hz⟩ : ∃ z, κ z = Submodule.mkQ _ ⟨y, hy'⟩ :=
      ⟨Submodule.Quotient.mk ⟨(⟨_, hy₀⟩, ⟨_, hy₁⟩, ⟨_, hy₂⟩), LinearMap.mem_ker.2 (by
        rw [e_apply]
        exact Subtype.ext ((f.e_apply y).symm.trans hy'))⟩, rfl⟩
    obtain ⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩ :=
      (mem_characteristicPrimes_subsheaf_iff h₀ h₁ h hθ₀ hθ₁ hN hf hN₀ hN₁).1 <|
        by_contra fun h => hy (by
          obtain ⟨a, P, hP, hPθ, hPz⟩ := notMem_characteristicPrimes_iff.1 h z
          exact ⟨a, P, hP, hPθ, by rw [← hz, ← map_smul, hPz, map_zero]⟩)
    · exact Or.inl
        ⟨q, characteristicPrimes_subset_of_injective N₀.subtype N₀.subtype_injective hq, hq'⟩
    · exact Or.inr
        ⟨q, characteristicPrimes_subset_of_injective N₁.subtype N₁.subtype_injective hq, hq'⟩
  · rintro (⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩)
    · obtain ⟨x, hx⟩ := not_forall.1 (mt notMem_characteristicPrimes_iff.2 (not_not.2 hq))
      obtain ⟨N₀, N₁, N, hN₀, hN₁, hN, hf, hx₀, -, -⟩ := exists_isSubsheaf h₀ h₁ h x 0 0
      refine mem_characteristicPrimes_of_subsheaf h₀ h₁ hθ₀ hN hf
        ((mem_characteristicPrimes_subsheaf_iff h₀ h₁ h hθ₀ hθ₁ hN hf hN₀ hN₁).2
          (Or.inl ⟨q, by_contra fun h => hx ?_, hq'⟩))
      obtain ⟨a, P, hP, hPq, hPx⟩ := notMem_characteristicPrimes_iff.1 h ⟨x, hx₀⟩
      exact ⟨a, P, hP, hPq, congrArg Subtype.val hPx⟩
    · obtain ⟨x, hx⟩ := not_forall.1 (mt notMem_characteristicPrimes_iff.2 (not_not.2 hq))
      obtain ⟨N₀, N₁, N, hN₀, hN₁, hN, hf, -, hx₁, -⟩ := exists_isSubsheaf h₀ h₁ h 0 x 0
      refine mem_characteristicPrimes_of_subsheaf h₀ h₁ hθ₀ hN hf
        ((mem_characteristicPrimes_subsheaf_iff h₀ h₁ h hθ₀ hθ₁ hN hf hN₀ hN₁).2
          (Or.inr ⟨q, by_contra fun h => hx ?_, hq'⟩))
      obtain ⟨a, P, hP, hPq, hPx⟩ := notMem_characteristicPrimes_iff.1 h ⟨x, hx₁⟩
      exact ⟨a, P, hP, hPq, congrArg Subtype.val hPx⟩

end LineSheaf.FormMap
