import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcPoints
import Canon.Lemmas.SatakeTheory.CasselmanShalika.JetAverages

/-!
# Averages of exponentials along moved arcs

The lattices of the loops `t^(-l) n t^l`, for the arcs `n` in the unipotent radical, contain the
lattice of the loop `1`, which the jets fix.  So the average over the jets of the exponential of a
function of `n` is not zero.

## Main results

* `SatakeTheory.not_isZero_jetAverage_exponential`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra Limits
  ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement PositiveGradedBialgebra
open SatakeTheory.OneLabel

namespace SatakeTheory

section Lattices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}
  {R : CommAlgCat.{u} k}

private theorem loopPointOver_congr {g g' : LoopGroup k H R} (e : g = g') (hg : HasLevel ρ N g)
    (hg' : HasLevel ρ N g') : loopPointOver hg = loopPointOver hg' := by
  subst e
  rfl

/-- The jets fix the lattice of the loop `1`. -/
theorem act_loopPointOver_one [Algebra.FormallySmooth k H]
    (φ : JetAlgebra k H (2 * N) →ₐ[k] R) :
    (ρ.discJetPoints N).act R (pointJet φ) (loopPointOver (hasLevel_one N)) =
      loopPointOver (hasLevel_one N) := by
  refine (act_jet_loopPointOver _ _).trans (Over.OverMorphism.ext ((windowPoint_eq_iff
    ((hasLevel_one N).mul_loops_mul (DiscChange.id R) (jetArc φ) 1) (hasLevel_one N)).2
      ⟨(jetArc φ)⁻¹, ?_⟩))
  rw [map_one, map_one, mul_one, mul_one, map_inv, mul_inv_cancel]

end Lattices

section Exponentials

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (E : ExponentialTwists Q) {A : CommAlgCat.{u} k}

/-- Exponentials do not vanish at rational points. -/
theorem not_isZero_holPull_exponential [Algebra.Smooth k A] (ε : A ⟶ .of k k) (F : A) :
    ¬ IsZero ((Q.holPull (algebraVarietyMap ε)).obj
      ((E.twist (algebraVariety A) (algebraFunction F)).obj
        ((Q.holPull (toPoint (algebraVariety A))).obj holUnit))) := by
  intro h
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨t⟩ := E.pull (algebraVarietyMap ε) (algebraFunction F)
  have h₁ := h.of_iso (t.app ((Q.holPull (toPoint (algebraVariety A))).obj holUnit)).symm
  have h₂ : IsZero ((Q.holPull (algebraVarietyMap ε)).obj
      ((Q.holPull (toPoint (algebraVariety A))).obj holUnit)) :=
    (IsZero.iff_id_eq_zero _).2 ((E.twist _ _).map_injective (h₁.eq_of_src _ _))
  let x : point ⟶ algebraVariety (.of k k) := algebraPoint (𝟙 _)
  obtain ⟨c₁⟩ := Q.nonempty_holPullComp (algebraVarietyMap ε) (toPoint (algebraVariety A))
  obtain ⟨c₂⟩ := I.operations.nonempty_pullComp_eq x
    (algebraVarietyMap ε ≫ toPoint (algebraVariety A)) (h := 𝟙 _) (hom_ext_point _ _)
  obtain ⟨i⟩ := I.operations.pull_id (point (k := k))
  exact not_isZero_holUnit (((Q.holPull x).map_isZero h₂).of_iso
    ((i.symm ≪≫ c₂.symm).app holUnit ≪≫ (Q.holPull x).mapIso (c₁.symm.app holUnit)))

end Exponentials

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} {N : ℕ} {l : X →+ ℤ} (hl : P.IsDominant l)

include hH hl

/-- The moved arcs reach the lattice of the loop `1`. -/
theorem exists_map_loopPointOver_movedArc_eq {A : CommAlgCat.{u} k}
    {u : Points k (H ⧸ P.radical) (PowerSeries A)} (hu : IsUniversalArc P.radicalGrading l u)
    (hx : HasLevel ρ N (P.movedArc l 0 u)) : ∃ ε : A ⟶ .of k k,
      ∀ (R : CommAlgCat.{u} k) (c : .of k k ⟶ R), (algSpec (.of k)).map (ε ≫ c).op ≫
        loopPointOver hx = loopPointOver (hasLevel_one (R := R) N) := by
  obtain ⟨ε, hε, -⟩ := hu k 1
  refine ⟨CommAlgCat.ofHom ε, fun R c ↦ ?_⟩
  let f : A ⟶ R := CommAlgCat.ofHom ε ≫ c
  have h₀ : P.movedArc l 0 (1 : Points k (H ⧸ P.radical) (PowerSeries R)) = 1 := by
    simp [BorelTorus.movedArc, BorelTorus.arcLoop]
  have h₁ := hx.map f.hom
  have h₂ := BorelTorus.pointsMap_movedArc f l 0 u
  have hd : IsDeep P.radicalGrading l ((pointsMap k _ (PowerSeries.mapAlgHom f.hom) u)⁻¹ * 1) := by
    have h := hε.map c.hom
    rw [map_mul, map_inv, map_one] at h
    exact h
  have h₃ := h₁
  rw [h₂] at h₃
  have h₄ : HasLevel ρ N (P.movedArc l 0 (1 : Points k (H ⧸ P.radical) (PowerSeries R))) :=
    h₀ ▸ hasLevel_one N
  exact (Over.OverMorphism.ext (map_windowPoint hx f.hom)).trans
    ((loopPointOver_congr h₂ h₁ h₃).trans ((loopPointOver_movedArc_eq hH hl hd h₃ h₄).trans
      (loopPointOver_congr h₀ h₄ _)))

/-- **The average of an exponential over the jets is not zero.** -/
theorem not_isZero_jetAverage_exponential [Algebra.Smooth k H]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {Q : HolonomicPreservation.{w} k} (E : ExponentialTwists Q) {m : ℕ}
    {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}
    (hu : IsUniversalArc P.radicalGrading l u) (hx : HasLevel ρ N (P.movedArc l 0 u))
    (F : affineAlgebra k m) : ¬ IsZero ((jetAverage Q (loopPointOver hx)).obj
      ((E.twist (algebraVariety (affineAlgebra k m)) (algebraFunction F)).obj
        ((Q.holPull (toPoint (algebraVariety (affineAlgebra k m)))).obj holUnit))) := by
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := isImmersion_loopPointOver_movedArc hH hl hu hx
  obtain ⟨ε, hε⟩ := exists_map_loopPointOver_movedArc_eq hH hl hu hx
  have : Mono (loopPointOver hx) := Over.mono_of_mono_left _
  refine not_isZero_jetAverage Q (loopPointOver hx) ε (fun R φ c ↦ ?_)
    (not_isZero_holPull_exponential E ε F)
  rw [hε, act_loopPointOver_one]

end SatakeTheory

end
