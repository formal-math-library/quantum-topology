import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc
import Canon.Lemmas.MainEquivalence.InducedRoots.BundleFrames
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChangedBases

/-!
# Bases of multiples of the sections of a bundle

On the disc around one point the multiples of the sections of a bundle with a frame by a power of
the ideal of the point have a basis modulo the multiples by a higher power.

## Main results

* `MainEquivalence.exists_isBasisModulo_deepRange`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral SatakeTheory
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.FactorisationOperation (Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsTheory.PointsDescend (toPunctureAll)
open SatakeTheory.OneLabel (card_points_of_subsingleton wholeDisc wholeDisc_punctured)
open scoped Pointwise

namespace MainEquivalence

section Algebra

variable {R O E : Type*} [CommRing R] [CommRing O] [Algebra R O] [AddCommGroup E] [Module O E]
  [Module R E] [IsScalarTower R O E] {t : O} {d : ℕ} (b : Module.Basis (Fin d) O E)

include b in
/-- Multiples of a basis by a power of a coordinate are a basis of the next quotient. -/
theorem isBasisModulo_pow_smul (ht : IsRightRegular t) {ρ : O →ₐ[R] R}
    (hρ : ∀ s, ρ s = 0 ↔ s ∈ Ideal.span {t}) (e : ℕ) :
    IsBasisModulo ((Ideal.span {t} ^ (e + 1) • (⊤ : Submodule O E)).restrictScalars R)
      ((Ideal.span {t} ^ e • (⊤ : Submodule O E)).restrictScalars R) fun i => t ^ e • b i := by
  have hmem (n : ℕ) (x : E) : x ∈ Ideal.span {t} ^ n • (⊤ : Submodule O E) ↔
      ∃ y, t ^ n • y = x := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp
  have hreg (x y : E) (h : t ^ e • x = t ^ e • y) : x = y := by
    refine b.ext_elem fun i => ?_
    have h' := congrArg (b.repr · i) h
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h'
    generalize b.repr x i = c at h' ⊢
    generalize b.repr y i = c' at h' ⊢
    rw [mul_comm _ c, mul_comm _ c'] at h'
    exact ht.pow e h'
  constructor
  · have h : Ideal.span {t} ^ (e + 1) • (⊤ : Submodule O E) ≤ Ideal.span {t} ^ e • ⊤ :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right e.le_succ)
    exact fun x hx => h hx
  · exact fun i => (hmem e _).2 ⟨b i, rfl⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := (hmem e _).1 hx
    have key (a : Fin d → R) : t ^ e • y - ∑ i, a i • t ^ e • b i ∈
        (Ideal.span {t} ^ (e + 1) • (⊤ : Submodule O E)).restrictScalars R ↔
          ∀ i, a i = ρ (b.repr y i) := by
      have h₁ : t ^ e • y - ∑ i, a i • t ^ e • b i = t ^ e • (y - ∑ i, a i • b i) := by
        simp only [smul_sub, Finset.smul_sum, smul_comm (t ^ e)]
      rw [h₁, Submodule.restrictScalars_mem, hmem]
      generalize hz : y - ∑ i, a i • b i = z
      have h₂ (i : Fin d) : a i = ρ (b.repr y i) ↔ t ∣ b.repr z i := by
        have h₃ : b.repr z i = b.repr y i - algebraMap R O (a i) := by
          rw [← hz, map_sub, Finsupp.sub_apply]
          congr 1
          simp only [← algebraMap_smul O (a _), b.repr_sum_self]
        rw [h₃, ← Ideal.mem_span_singleton, ← hρ, map_sub, ρ.commutes, sub_eq_zero]
        exact eq_comm
      rw [forall_congr' h₂]
      constructor
      · rintro ⟨x, hx⟩ i
        rw [pow_succ, mul_smul] at hx
        exact ⟨b.repr x i, by rw [← hreg _ _ hx, map_smul, Finsupp.smul_apply, smul_eq_mul]⟩
      · intro h
        choose c hc using h
        refine ⟨∑ i, c i • b i, ?_⟩
        rw [pow_succ, mul_smul, Finset.smul_sum]
        simp only [smul_smul t, ← hc, b.sum_repr]
    exact ⟨fun i => ρ (b.repr y i), (key _).2 fun i => rfl, fun a ha => funext ((key a).1 ha)⟩

include b in
/-- There is a basis of the multiples by a power modulo those by a higher power. -/
theorem exists_isBasisModulo_pow (ht : IsRightRegular t) {ρ : O →ₐ[R] R}
    (hρ : ∀ s, ρ s = 0 ↔ s ∈ Ideal.span {t}) {e e' : ℕ} (h : e ≤ e') :
    ∃ r, ∃ w : Fin r → E,
      IsBasisModulo ((Ideal.span {t} ^ e' • (⊤ : Submodule O E)).restrictScalars R)
        ((Ideal.span {t} ^ e • (⊤ : Submodule O E)).restrictScalars R) w := by
  induction e', h using Nat.le_induction with
  | base => exact ⟨0, nofun, le_rfl, nofun, fun x hx => ⟨0, by simpa using hx, fun _ _ =>
      Subsingleton.elim _ _⟩⟩
  | succ e' _ ih =>
    obtain ⟨r, w, hw⟩ := ih
    exact ⟨_, _, (isBasisModulo_pow_smul b ht hρ e').append hw⟩

end Algebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {𝒜 : HalfFormAtlas X} {F : AdjointForm k H} {A : ChainPoint.{u, w} X (hopfGroup k H)}
  {i : 𝒜.Chart} (hA : IsSpinorChart 𝒜 F A i) (W : FDComod.{u, u} k H)
  (m : ChainNode A.operation)

omit [CharZero k] in
/-- **Bases of multiples.** -/
theorem exists_isBasisModulo_deepRange {e e' : ℕ} (h : e ≤ e') :
    ∃ r, ∃ w : Fin r → OuterBundle A W hA.isHecke,
      IsBasisModulo (deepRange W hA.isHecke m e') (deepRange W hA.isHecke m e) w := by
  have := hA.subsingleton
  have hone := card_points_of_subsingleton A
  have hD := wholeDisc_punctured A
  obtain ⟨s, hs⟩ := hA.exists_frame m
  obtain ⟨g, hg⟩ := exists_map_of_section _ hs
  let b : Module.Basis _ (functionsFunctor.obj (A.discOn Set.univ)) (BundleAround A W m) :=
    BundleSections.frameBasis g hg (Module.finBasis k W)
  obtain ⟨ρ, hρ, -⟩ := LanglandsTheory.exists_retraction_disc hD hone
  have ht := 𝒜.span_coordinate hA.mem hD hone
  have hI : A.graphsSumIdeal Set.univ = Ideal.span {𝒜.coordinate i (wholeDisc A)} := ht
  let := DiscSections.baseAlgebra (wholeDisc A)
  obtain ⟨r, w, hw⟩ := exists_isBasisModulo_pow b
    (LanglandsTheory.coordinate_properties hD (f := toPunctureAll _) rfl ht).1
    (fun s => (hρ s).trans (ht ▸ Iff.rfl)) h
  rw [← hI] at hw
  let f : A.discOn Set.univ ⟶ (topNode hA.isHecke).disc A.points :=
    ChainNode.discHom A.disjoint (le_topNode hA.isHecke m ∅)
  have hf : Function.Injective (functionsFunctor.map f).hom :=
    letI := (functionsFunctor.map f).hom.toRingHom.toAlgebra
    (isBandIdeal_graphs (D := A.discOn Set.univ) (discOn_punctured A) f rfl).injective
  exact ⟨r, _, (isBasisModulo_map_iff (BundleSections.injective_pullback g hg hf _)).2 hw⟩

end MainEquivalence
