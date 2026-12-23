import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.MainEquivalence.Chart.AdaptedDerivations
import Canon.Lemmas.MainEquivalence.Chart.GeneratorLocus
import Canon.Lemmas.MainEquivalence.Chart.PointClasses
import Canon.Lemmas.MainEquivalence.Chart.SmoothPoint
import Canon.Lemmas.MainEquivalence.VacuumFibre.BundleCovectors

/-!
# Versal families with few parameters

Let the vertical derivations over the overlap of a bundle on a curve be sums of locally nilpotent
ones.  Finitely many of these are a basis of its first order deformations.  The products of their
exponentials glue a family of bundles that is submersive near the given one and has no more
parameters than there are first order deformations.

## Main results

* `MainEquivalence.exists_nilpotent_basis`: locally nilpotent deformations.
* `MainEquivalence.exists_minimal_family`: the family.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry RightComodule
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

universe u

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **First order deformations have a basis of locally nilpotent derivations.** -/
theorem exists_nilpotent_basis [Algebra.FiniteType k H] {C : TwoChartCurve k}
    {T : TwoChartTorsor H C k}
    (hT : verticalDerivations T.P ≤ Submodule.span k (nilpotentDerivations T.P)) :
    ∃ (n : ℕ) (η : Fin n → nilpotentDerivations T.P),
      LinearIndependent k (fun i ↦ (extensions T.ι₀ ⊔ extensions T.ι₁).mkQ (η i).1) ∧
        verticalDerivations T.P ≤ extensions T.ι₀ ⊔ extensions T.ι₁ ⊔
          Submodule.span k (Set.range fun i ↦ (η i).1) := by
  let W := extensions T.ι₀ ⊔ extensions T.ι₁
  have hspan : Submodule.span k (W.mkQ '' nilpotentDerivations T.P) =
      (verticalDerivations T.P).map W.mkQ := by
    rw [← Submodule.map_span]
    refine le_antisymm (Submodule.map_mono (Submodule.span_le.2 fun η hη ↦ hη.1))
      (Submodule.map_mono hT)
  have : FiniteDimensional k (Submodule.span k (W.mkQ '' nilpotentDerivations T.P)) := by
    rw [hspan]
    exact Module.Finite.iff_fg.2 (fg_map_verticalDerivations T)
  obtain ⟨f, hf, hf', hind⟩ := Submodule.exists_fun_fin_finrank_span_eq k
    (W.mkQ '' nilpotentDerivations T.P)
  choose η hη hηf using hf
  obtain rfl : (fun i ↦ W.mkQ (η i)) = f := funext hηf
  refine ⟨_, fun i ↦ ⟨η i, hη i⟩, hind, fun δ hδ ↦ ?_⟩
  have h : W.mkQ δ ∈ (Submodule.span k (Set.range η)).map W.mkQ := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine (hf'.trans hspan).ge ⟨δ, hδ, rfl⟩
  obtain ⟨θ, hθ, h⟩ := h
  have h' : δ - θ ∈ W := (Submodule.Quotient.eq W).1 h.symm
  rw [← sub_add_cancel δ θ]
  exact add_mem (Submodule.mem_sup_left h') (Submodule.mem_sup_right hθ)

/-- The trivial action on a family of bundles. -/
theorem isFamilyGrading_zero {C : TwoChartCurve k} (T : TwoChartTorsor H C k) :
    IsFamilyGrading T 0 0 0 := by
  have h {B : Type u} [CommRing B] [Algebra k B] (P : HopfAlgebra.AffineTorsor k H B) :
      IsGrading P 0 := by
    refine ⟨zero_mem _, top_unique (le_trans (fun x _ ↦ ?_) (le_iSup _ 0))⟩
    simp
  exact ⟨h _, h _, h _, fun a ↦ by simp, fun a ↦ by simp⟩

variable [CharZero k] [IsAlgClosed k] [Algebra.Smooth k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **A chart with as many coordinates as deformations** at a bundle whose vertical derivations over
the overlap are sums of locally nilpotent ones. -/
theorem exists_minimal_chart {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
    {τ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) _}
    (B : Restriction C (⟨.of k k, τ⟩ : BunPoint X _))
    (hT : verticalDerivations B.family.P ≤ Submodule.span k (nilpotentDerivations B.family.P)) :
    ∃ (n : ℕ) (w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      (_ : CoordinateSystem k w.algebra (Fin n)) (g : w ⟶ (⟨.of k k, τ⟩ : BunPoint X _))
      (m : L.module w), Algebra.Smooth k w.algebra ∧
        (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w ∧
        Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj w) {m} = ⊤ ∧
        ∀ φ : tangentVectors g.map.hom →ₗ[k] k, ∃ ξ : ClassicalPrestack.Covector
          (X := bunStack X _) (⟨.of k k, τ⟩ : BunPoint X _), ξ.toFun g = φ := by
  obtain ⟨n, η, hind, hη⟩ := exists_nilpotent_basis hT
  let T₀ : TwoChartTorsor H C.toTwoChartCurve k := B.family
  have hc (c : k) (x : T₀.P) : paramHom T₀.P c * x = c • x :=
    (congrArg (· * x) (paramHom_algebraMap T₀.P c)).trans (Algebra.smul_def c x).symm
  obtain ⟨f, -, hf, T₁, q, hT₂, E, q₀, q₁, hE, m, hm⟩ := exists_generator_paramExp L
    (z := AlgHom.id k k) (.id T₀) (isFamilyGrading_zero T₀) (η := η) (w := 0)
    (fun i ↦ ⟨(η i).2.1, fun a ↦ by simp⟩) fun θ hθ ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hη hθ)
      obtain ⟨e₀, he₀, e₁, he₁, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hy
      refine ⟨0, e₀, -e₁, c, extendChartLifts_zero he₀ (neg_mem he₁), fun a ↦ ?_⟩
      simp only [hc]
      change e₀ a - (-e₁) a + ∑ i, c i • (η i).1 a = (e₀ + e₁ + ∑ i, c i • (η i).1) a
      simp
  let A := Localization.Away f
  have : Algebra.Smooth (MvPolynomial (Fin n) k) A := .of_isLocalization_Away f
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k A := .comp k (MvPolynomial (Fin n) k) A
  let w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k A, E⟩
  let W : Restriction C w := ⟨_, q₀, q₁, hE⟩
  let c : CoordinateSystem k A (Fin n) :=
    (CoordinateSystem.ofMvPolynomial (.refl (A₁ := MvPolynomial (Fin n) k))).localization
      (Submonoid.powers f) A
  -- the origin
  have hu : IsUnit (MvPolynomial.aeval (0 : Fin n → k) f) := by
    rw [show MvPolynomial.aeval 0 f = (1 : k) from hf]
    exact isUnit_one
  let o : A →ₐ[k] k := IsLocalization.Away.liftAlgHom f hu
  have ho (i : Fin n) : o (algebraMap (MvPolynomial (Fin n) k) A (.X i)) = 0 :=
    (IsLocalization.Away.lift_eq f hu _).trans (MvPolynomial.aeval_X _ i)
  obtain ⟨p, -⟩ := q.exists_factor (χ := o) (Subsingleton.elim _ _) (.id T₀)
  obtain ⟨g, -⟩ := W.exists_hom_eq B (f := CommAlgCat.ofHom o)
    (p.ofTwist fun a ↦ (map_paramWord (fun x hx ↦ by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact ho i) (.zero T₁) a).1)
  have hw := IsSubmersive.hasInfinitesimalLifting hμ (w := w) (W := W) hT₂
  exact ⟨n, w, c, ⟨_, g⟩, m, inferInstance, hw, hm, fun φ ↦
    exists_covector_of_linearIndependent hμ hw W c B (fun i ↦ (η i).2.1) hind _ φ⟩

end MainEquivalence
