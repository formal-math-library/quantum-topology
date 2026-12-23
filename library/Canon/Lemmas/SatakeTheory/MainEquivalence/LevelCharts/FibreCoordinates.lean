/-
Functions with which families with a level frame are level charts.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.ConstantAlgebra
import Canon.Lemmas.SatakeTheory.Existence.Spinor.LagrangianMinors
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Coordinates along the fibres of the level frames

The derivations of a family of torsors that kill a level frame have a basis, if derivations are the
pairs of a derivation of a family with a constant Lie algebra and a change of the frame.  Where this
basis has an invertible matrix on some functions, the family with these functions is a level chart.
Such functions exist near every point, if no derivation kills the frame and the parameters.

## Main results

* `SatakeTheory.MainEquivalence.exists_levelFields`: the basis.
* `SatakeTheory.MainEquivalence.IsLevelChart.map`: families which are etale over a level chart.
* `SatakeTheory.MainEquivalence.isLevelChart_of_isUnit_det`: functions with an invertible matrix.
* `SatakeTheory.MainEquivalence.exists_isLevelChart`: they exist locally.
-/

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace SatakeTheory

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n ℓ N r : ℕ} {c : Fin n → Fin n → H}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

namespace CoarseFunctor.FamilyDerivation

variable {f : R →ₐ[k] R'} {h : TwoChartTorsor.Hom f T T'} {I : Ideal C.A₀}

/-- The values of derivations on some of the parameters. -/
def onParameters {ι : Type*} (x : ι → R) : FamilyDerivation h →ₗ[R'] ι → R' where
  toFun D i := D.base (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The values of derivations on sections over a closed subscheme of the first chart. -/
def onSections {ι : Type*} (φ : ι → EvalModule T.P₀ c I) :
    FamilyDerivation h →ₗ[R'] ι → EvalModule T'.P₀ c I where
  toFun D j := D.eval₀ (φ j)
  map_add' D D' := funext fun _ ↦ D.add_eval₀ D' _
  map_smul' s D := funext fun _ ↦ D.smul_eval₀ s _

/-- The action of a derivation preceded by a map of families. -/
theorem precomp_eval₀ {S : Type u} [CommRing S] [Algebra k S] {f' : R' →ₐ[k] S}
    {T'' : TwoChartTorsor H C S} {h' : TwoChartTorsor.Hom f' T' T''} (D : FamilyDerivation h')
    (h : TwoChartTorsor.Hom f T T') (e : EvalModule T.P₀ c I) :
    (D.precomp h).eval₀ e = D.eval₀ (EvalModule.map h.hom₀ e) := by
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ e
  rfl

end CoarseFunctor.FamilyDerivation

namespace MainEquivalence

open CoarseFunctor CoarseFunctor.FamilyDerivation

variable {φ : Fin ℓ → EvalModule T'.P₀ c (Ideal.span {C.t ^ N})}

/-- **The derivations that kill a frame** have a basis, if derivations are the pairs of a derivation
of a family with a constant Lie algebra and a change of the frame. -/
theorem exists_levelFields {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra k 𝔤] [Module.Finite k 𝔤]
    {θ : 𝔤 →ₗ⁅k⁆ Atiyah T} (hθ : IsConstantAlgebra θ)
    {f : R →ₐ[k] R'} (h : TwoChartTorsor.Hom f T T')
    (hT' : ∀ {S : Type u} [CommRing S] [Algebra k S] {f' : R' →ₐ[k] S} {T'' : TwoChartTorsor H C S}
      (h' : TwoChartTorsor.Hom f' T' T''), Function.Bijective fun D : FamilyDerivation h' ↦
        (D.precomp h, (fun j ↦ D.eval₀ (φ j) : Fin ℓ → EvalModule T''.P₀ c _))) :
    ∃ X : Fin (Module.finrank k 𝔤) → Atiyah T', ∀ {S : Type u} [CommRing S] [Algebra k S]
      {f' : R' →ₐ[k] S} {T'' : TwoChartTorsor H C S} (h' : TwoChartTorsor.Hom f' T' T''),
      (∀ i, onSections φ (ofSource h' (X i)) = 0) ∧
        LinearIndependent S (fun i ↦ ofSource h' (X i)) ∧
          ∀ D : FamilyDerivation h', onSections φ D = 0 →
            ∃ s : Fin (Module.finrank k 𝔤) → S, ∑ i, s i • ofSource h' (X i) = D := by
  let b := Module.finBasis k 𝔤
  choose X hX using fun i ↦ (hT' (TwoChartTorsor.Hom.id T')).2 (ofSource h (θ (b i)), 0)
  refine ⟨X, fun {S} _ _ {f'} {T''} h' ↦ ?_⟩
  let p : FamilyDerivation h' →ₗ[S] FamilyDerivation (h'.comp h) :=
    ⟨⟨fun D ↦ D.precomp h, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let e := (hθ (h'.comp h)).basis b
  have hp (i) : p (ofSource h' (X i)) = e i :=
    (congrArg (postcomp h') (congrArg Prod.fst (hX i))).trans
      ((hθ (h'.comp h)).basis_apply b i).symm
  have h₀ (i) : onSections φ (ofSource h' (X i)) = 0 :=
    funext fun j ↦ (ofSource_eval₀ (X i) _).trans ((congrArg (EvalModule.map h'.hom₀)
      (congrFun (congrArg Prod.snd (hX i)) j)).trans (map_zero _))
  refine ⟨h₀, .of_comp p ?_, fun D hD ↦ ⟨e.repr (p D), (hT' h').1 (Prod.ext ?_ ?_)⟩⟩
  · convert e.linearIndependent using 1
    exact funext hp
  · refine (map_sum p _ _).trans ?_
    simp only [map_smul, hp]
    exact e.sum_repr _
  · refine ((map_sum (onSections φ) _ _).trans ?_).trans hD.symm
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, h₀, smul_zero]

/-- **Families etale over a level chart** are level charts. -/
theorem IsLevelChart.map (hc : FDComod.IsComatrix (k := k) c) {x : Fin r → R'}
    (hT : IsLevelChart T' φ x) {S : Type u} [CommRing S] [Algebra k S] {f' : R' →ₐ[k] S}
    {T'' : TwoChartTorsor H C S} (h' : TwoChartTorsor.Hom f' T' T'')
    (hf' : f'.toRingHom.FormallyEtale) :
    IsLevelChart T'' (fun j ↦ EvalModule.map h'.hom₀ (φ j)) fun i ↦ f' (x i) where
  isLevelFrame := hT.isLevelFrame.map hc h'
  bijective h₁ := by
    refine (congrArg Function.Bijective (funext fun D ↦ ?_)).mpr
      ((hT.bijective (h₁.comp h')).comp (bijective_precomp hf' h' h₁))
    exact Prod.ext (funext fun j ↦ (precomp_eval₀ D h' (φ j)).symm) rfl

/-- **A family with a level frame and enough functions is a level chart**: the derivations that kill
the frame have an invertible matrix on the functions. -/
theorem isLevelChart_of_isUnit_det (hc : FDComod.IsComatrix (k := k) c) (hφ : IsLevelFrame T' φ)
    {f : R →ₐ[k] R'} {h : TwoChartTorsor.Hom f T T'}
    (hT' : ∀ {S : Type u} [CommRing S] [Algebra k S] {f' : R' →ₐ[k] S} {T'' : TwoChartTorsor H C S}
      (h' : TwoChartTorsor.Hom f' T' T''), Function.Bijective fun D : FamilyDerivation h' ↦
        (D.precomp h, (fun j ↦ D.eval₀ (φ j) : Fin ℓ → EvalModule T''.P₀ c _)))
    {X : Fin r → Atiyah T'} (hX : ∀ {S : Type u} [CommRing S] [Algebra k S]
      {f' : R' →ₐ[k] S} {T'' : TwoChartTorsor H C S} (h' : TwoChartTorsor.Hom f' T' T''),
      (∀ i, onSections φ (ofSource h' (X i)) = 0) ∧ ∀ D : FamilyDerivation h',
        onSections φ D = 0 → ∃ s : Fin r → S, ∑ i, s i • ofSource h' (X i) = D)
    {x : Fin r → R'} {S : Type u} [CommRing S] [Algebra k S] {f' : R' →ₐ[k] S}
    {T'' : TwoChartTorsor H C S} (h' : TwoChartTorsor.Hom f' T' T'')
    (hf' : f'.toRingHom.FormallyEtale)
    (hx : IsUnit (f' (Matrix.of fun j i ↦ (X i).base (x j)).det)) :
    IsLevelChart T'' (fun j ↦ EvalModule.map h'.hom₀ (φ j)) fun i ↦ f' (x i) where
  isLevelFrame := hφ.map hc h'
  bijective {S₁} _ _ {f₁} {T₁} h₁ := by
    obtain ⟨hX₀, hX₁⟩ := hX (h₁.comp h')
    let A : Matrix (Fin r) (Fin r) S₁ :=
      (f₁.comp f').mapMatrix (Matrix.of fun j i ↦ (X i).base (x j))
    have hA : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, ← AlgHom.map_det]
      exact hx.map f₁
    let Ψ : FamilyDerivation (h₁.comp h') →ₗ[S₁]
      (Fin ℓ → EvalModule T₁.P₀ c (Ideal.span {C.t ^ N})) × (Fin r → S₁) :=
        (onSections φ).prod (onParameters x)
    have hΨ (s : Fin r → S₁) : Ψ (∑ i, s i • ofSource (h₁.comp h') (X i)) = (0, A.mulVec s) := by
      refine Prod.ext ((map_sum (onSections φ) _ _).trans ?_)
        ((map_sum (onParameters x) _ _).trans (funext fun j ↦ ?_))
      · exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hX₀, smul_zero]
      · rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h₂ : Function.Bijective Ψ := by
      refine ⟨(injective_iff_map_eq_zero Ψ).2 fun D hD ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨s, rfl⟩ := hX₁ D (congrArg Prod.fst hD)
        have : s = 0 := Matrix.mulVec_injective_of_isUnit hA
          ((congrArg Prod.snd ((hΨ s).symm.trans hD)).trans (Matrix.mulVec_zero A).symm)
        simp [this]
      · obtain ⟨D, hD⟩ := (hT' (h₁.comp h')).2 (0, y.1)
        obtain ⟨s, hs⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hA (y.2 - (Ψ D).2)
        refine ⟨D + ∑ i, s i • ofSource (h₁.comp h') (X i), ?_⟩
        rw [map_add, hΨ, hs]
        exact Prod.ext ((add_zero _).trans (congrArg Prod.snd hD)) (add_sub_cancel _ _)
    refine (congrArg Function.Bijective (funext fun D ↦ ?_)).mpr
      (h₂.comp (bijective_precomp hf' h' h₁))
    exact Prod.ext (funext fun j ↦ (precomp_eval₀ D h' (φ j)).symm) rfl

/-- **Coordinates along the fibres of the level frames.**  Let `T'` have a level frame `φ` over a
family `T` with a constant Lie algebra, such that derivations are the pairs of a derivation of `T`
and a change of `φ`.  If no derivation kills `φ` and the parameters, then `T'` has locally functions
with which it is a level chart. -/
theorem exists_isLevelChart {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra k 𝔤] [Module.Finite k 𝔤]
    {θ : 𝔤 →ₗ⁅k⁆ Atiyah T} (hθ : IsConstantAlgebra θ) (hc : FDComod.IsComatrix (k := k) c)
    {f : R →ₐ[k] R'} (h : TwoChartTorsor.Hom f T T') (hφ : IsLevelFrame T' φ)
    (hT' : ∀ {S : Type u} [CommRing S] [Algebra k S] {f' : R' →ₐ[k] S} {T'' : TwoChartTorsor H C S}
      (h' : TwoChartTorsor.Hom f' T' T''), Function.Bijective fun D : FamilyDerivation h' ↦
        (D.precomp h, (fun j ↦ D.eval₀ (φ j) : Fin ℓ → EvalModule T''.P₀ c _)))
    (hD : ∀ {S : Type u} [Field S] [Algebra k S] {f' : R' →ₐ[k] S} {T'' : TwoChartTorsor H C S}
      {h' : TwoChartTorsor.Hom f' T' T''} (D : FamilyDerivation h'), (∀ b, D.base b = 0) →
        (∀ j, D.eval₀ (φ j) = 0) → D = 0)
    (q : PrimeSpectrum R') :
    ∃ g ∉ q.asIdeal, ∃ x : Fin (Module.finrank k 𝔤) → R',
      ∀ {S : Type u} [CommRing S] [Algebra k S] {f' : R' →ₐ[k] S} {T'' : TwoChartTorsor H C S}
        (h' : TwoChartTorsor.Hom f' T' T''), f'.toRingHom.FormallyEtale → IsUnit (f' g) →
          IsLevelChart T'' (fun j ↦ EvalModule.map h'.hom₀ (φ j)) fun i ↦ f' (x i) := by
  obtain ⟨X, hX⟩ := exists_levelFields hθ h hT'
  let p : R' →ₐ[k] q.asIdeal.ResidueField := IsScalarTower.toAlgHom k R' _
  obtain ⟨T₀, ⟨h₀⟩⟩ := T'.exists_hom p
  obtain ⟨hX₀, hX₁, -⟩ := hX h₀
  have hli : LinearIndependent q.asIdeal.ResidueField fun i b ↦ p ((X i).base b) := by
    refine Fintype.linearIndependent_iff.2 fun s hs ↦ Fintype.linearIndependent_iff.1 hX₁ s
      (hD _ (congrFun (((map_sum (onParameters _root_.id) _ _).trans ?_).trans hs))
        (congrFun ((map_sum (onSections φ) _ _).trans ?_)))
    · rfl
    · exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hX₀, smul_zero]
  obtain ⟨x, hx⟩ := exists_det_ne_zero_of_linearIndependent hli
  refine ⟨(Matrix.of fun j i ↦ (X i).base (x j)).det, fun hq ↦ hx ?_, x, fun h' hf' hu ↦
    isLevelChart_of_isUnit_det hc hφ hT' (fun h'' ↦ ⟨(hX h'').1, (hX h'').2.2⟩) h' hf' hu⟩
  exact (p.map_det _).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 hq)

end MainEquivalence

end SatakeTheory
