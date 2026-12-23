import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.MainEquivalence.NilpotentCone.CompletePoints
import Canon.Lemmas.MainEquivalence.NilpotentCone.DegenerateSystem
import Canon.Lemmas.MainEquivalence.NilpotentCone.ZeroSectionPoint

/-!
# Closed conditions inside the nilpotent sections meet the zero section

The singularities of a quasi-smooth stack whose points are local systems are horizontal coadjoint
sections.  A closed condition on them that contains a nilpotent section contains a zero section: a
local system with a nilpotent section degenerates over the power series to one where the section
vanishes.

## Main results

* `LanglandsSpectral.IsSectionReading.exists_zeroSection_of_nonempty`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet CommDGAlgCat DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.Prestack AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra (coadjointComodule)
open SSet (hoObj)
open scoped PowerSeries

namespace LanglandsSpectral

/-- A prime of an algebra over `C` is the kernel of a point with values in an algebraically closed
field. -/
theorem exists_algClosed_point {k C S : Type u} [CommRing k] [CommRing C] [Algebra k C] [CommRing S]
    (g : C →+* S) (p : PrimeSpectrum S) :
    ∃ (F : Type u) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra k F) (π : C →ₐ[k] F)
      (f : S →+* F), f.comp g = π.toRingHom ∧ RingHom.ker f = p.asIdeal := by
  let f : S →+* AlgebraicClosure p.asIdeal.ResidueField :=
    (algebraMap p.asIdeal.ResidueField _).comp (algebraMap S _)
  let _ : Algebra k (AlgebraicClosure p.asIdeal.ResidueField) :=
    ((f.comp g).comp (algebraMap k C)).toAlgebra
  refine ⟨_, inferInstance, inferInstance, inferInstance,
    { f.comp g with commutes' := fun _ => rfl }, f, rfl, ?_⟩
  exact (RingHom.ker_comp_of_injective _ (algebraMap p.asIdeal.ResidueField _).injective).trans
    p.asIdeal.ker_algebraMap_residueField

/-- Of two fractions over a valuation ring one is an integral multiple of the other. -/
theorem exists_eq_mul_or {D K : Type u} [CommRing D] [IsDomain D] [ValuationRing D] [Field K]
    [Algebra D K] [IsFractionRing D K] (a b : K) :
    (∃ d, a = algebraMap D K d * b) ∨ ∃ d, b = algebraMap D K d * a := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact .inr ⟨0, by simp⟩
  rcases ValuationRing.isInteger_or_isInteger D (a / b) with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact .inl ⟨d, by rw [hd, div_mul_cancel₀ a hb]⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · exact .inl ⟨0, by simp⟩
    · exact .inr ⟨d, by rw [hd, inv_div, div_mul_cancel₀ b ha]⟩

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- The classes of degree two on a smooth chart of a quasi-smooth stack form a finite module. -/
theorem finite_chartClasses (hY : IsQuasiSmoothStack Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : Module.Finite (chartFunctions y)
      (DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((smoothPoints.algebra Y).app _ y)).2
  have : Algebra.FiniteType k (chartFunctions y) := finiteType_zeroHomology_smoothPoints hY.2.1 y
  exact finite_degreeTwoClass G (hY.isQuasiSmoothAlgebra y)

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {N₀ : SupportCondition Y}
  {σ : BundlePoint H X → Y.points _⦋0⦌}
  {μ : ∀ {A B : BundlePoint H X}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B))}
  {R : ∀ (A : BundlePoint H X) (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌),
    (hoObj y.1.1.1 ⟶ hoObj (σ A)) → (chartSingularities y →+* A.toBunPoint.algebra) →
      A.horizontalSections (coadjointComodule k H) → Prop}
  {N : SupportCondition Y}

-- Unifying the types of horizontal sections over two rings is slow.
set_option maxHeartbeats 800000 in
/-- A closed condition that contains a nilpotent section contains a zero section: the limit over a
complete discrete valuation ring `D`. -/
theorem IsSectionReading.exists_zeroSection_of_isNilpotentSection [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hY : IsQuasiSmoothStack Y) (hΔ : HasAffineDiagonal Y.proj)
    (hσ : ∀ A, Y.proj.app _ (σ A) = constantVertex A.toBunPoint.algebra)
    (hR : IsSectionReading N₀ σ μ R) (hcl : ∀ y, IsClosed (N y))
    {A₀ : BundlePoint H X} (hA₀ : IsField A₀.toBunPoint.algebra)
    (hroot : ∀ p : Polynomial A₀.toBunPoint.algebra, p.Monic → Irreducible p → ∃ x, p.eval x = 0)
    {y₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h₀ : hoObj y₀.1.1.1 ⟶ hoObj (σ A₀)}
    {φ₀ : chartSingularities y₀ →+* A₀.toBunPoint.algebra}
    {s₀ : A₀.horizontalSections (coadjointComodule k H)} (hs₀ : R A₀ y₀ h₀ φ₀ s₀)
    (hnil : A₀.IsNilpotentSection s₀)
    {p₀ : PrimeSpectrum (chartSingularities y₀)} (hp₀ : p₀ ∈ N y₀)
    (hker : p₀.asIdeal = RingHom.ker φ₀)
    {D K : CommAlgCat.{u} k} [IsLocalRing D] [IsAdicComplete (IsLocalRing.maximalIdeal D) D]
    [IsAlgClosed (IsLocalRing.ResidueField D)] (c₀ : A₀.toBunPoint.algebra ⟶ D)
    (hc₀ : Function.Injective c₀.hom) (i : D ⟶ K) (hi : Function.Injective i.hom) (hK : IsField K)
    {t : D} (ht : IsLocalRing.maximalIdeal D = Ideal.span {t}) (v : Kˣ) (hv : i.hom t = v)
    (hval : ∀ a b, (∃ d, a = i.hom d * b) ∨ ∃ d, b = i.hom d * a) :
    ∃ y, (N y ∩ zeroSectionCondition Y y).Nonempty := by
  obtain ⟨T, C, T', C', m, m₀, rfl, hm₀, hL⟩ :=
    exists_degenerateSystem A₀ hA₀ hroot s₀ hnil hH c₀ i hi t v hv
  obtain ⟨_, _, _, _, _, hatlas⟩ := hY.isArtinStack hΔ
  obtain ⟨y, h, θ, hθ⟩ :=
    SatakeTheory.MainEquivalence.exists_smoothPoint_of_isSmoothAtlas hT hatlas (hσ ⟨⟨D, T⟩, C⟩)
  have := finite_chartClasses hY y
  refine ⟨y, hR.exists_mem_zeroSection hcl m m₀ hK hi ?_ ht hval hL hs₀ hp₀ hker hθ⟩
  rw [hm₀]
  exact hi.comp hc₀

/-- **A closed condition inside the nilpotent sections that is not empty meets the zero
section.** -/
theorem IsSectionReading.exists_zeroSection_of_nonempty [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hY : IsQuasiSmoothStack Y) (hΔ : HasAffineDiagonal Y.proj)
    (hσ : ∀ A, Y.proj.app _ (σ A) = constantVertex A.toBunPoint.algebra)
    (hR : IsSectionReading N₀ σ μ R) (hcl : ∀ y, IsClosed (N y))
    (hnil : ∀ y, N y ⊆ N₀ y) {y₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (h₀ : (N y₀).Nonempty) :
    ∃ y, (N y ∩ zeroSectionCondition Y y).Nonempty := by
  obtain ⟨p₀, hp₀⟩ := h₀
  obtain ⟨F, _, _, _, π, f, hπ, hf⟩ := exists_algClosed_point (k := k)
    (algebraMap (chartFunctions y₀) (chartSingularities y₀)) p₀
  obtain ⟨A₀, e, h₀, hev⟩ := hR.exists_bundle y₀ (CommAlgCat.of k F) π
  have hA₀ : IsField A₀.toBunPoint.algebra := e.toMulEquiv.isField (Field.toIsField F)
  have := hA₀.isDomain
  obtain ⟨s₀, hs₀⟩ := hR.exists_section A₀ hev (e.symm.toRingHom.comp f)
    (congrArg e.symm.toRingHom.comp hπ)
  have hker : p₀.asIdeal = RingHom.ker (e.symm.toRingHom.comp f) :=
    hf.symm.trans (RingHom.ker_comp_of_injective f (f := e.symm.toRingHom) e.symm.injective).symm
  have hroot : ∀ p : Polynomial A₀.toBunPoint.algebra, p.Monic → Irreducible p →
      ∃ x, p.eval x = 0 := fun p hp hirr => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.toRingHom) (by
      rw [hp.degree_map]
      exact (hp.degree_pos_of_not_isUnit hirr.not_isUnit).ne')
    refine ⟨e.symm x, e.injective ((Polynomial.eval₂_at_apply e.toRingHom _).symm.trans ?_)⟩
    rw [show e.toRingHom (e.symm x) = x from e.apply_symm_apply x, ← Polynomial.eval_map]
    exact hx.trans (map_zero e).symm
  have hX : algebraMap F⟦X⟧ (FractionRing F⟦X⟧) PowerSeries.X ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact PowerSeries.X_ne_zero
  have hmax : IsLocalRing.maximalIdeal F⟦X⟧ = Ideal.span {PowerSeries.X} :=
    PowerSeries.maximalIdeal_eq_span_X
  have : IsAdicComplete (IsLocalRing.maximalIdeal F⟦X⟧) F⟦X⟧ := by
    rw [hmax]
    infer_instance
  have : IsAlgClosed (IsLocalRing.ResidueField F⟦X⟧) :=
    IsAlgClosed.of_ringEquiv F _ PowerSeries.residueFieldOfPowerSeries.symm
  exact hR.exists_zeroSection_of_isNilpotentSection hH hT hY hΔ hσ hcl hA₀ hroot hs₀
    ((hR.mem_iff_isNilpotentSection hA₀ hs₀ p₀ hker).1 (hnil y₀ hp₀)) hp₀ hker
    (D := CommAlgCat.of k F⟦X⟧) (K := CommAlgCat.of k (FractionRing F⟦X⟧))
    (CommAlgCat.ofHom (((Algebra.ofId F F⟦X⟧).restrictScalars k).comp e.toAlgHom))
    (PowerSeries.C_injective.comp e.injective)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k F⟦X⟧ (FractionRing F⟦X⟧)))
    (FaithfulSMul.algebraMap_injective F⟦X⟧ (FractionRing F⟦X⟧))
    (Field.toIsField (FractionRing F⟦X⟧)) hmax (Units.mk0 _ hX) rfl
    (exists_eq_mul_or (D := F⟦X⟧) (K := FractionRing F⟦X⟧))

end LanglandsSpectral

end
