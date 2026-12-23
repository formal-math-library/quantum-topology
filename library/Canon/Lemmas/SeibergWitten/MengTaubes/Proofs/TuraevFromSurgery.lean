/-
Turaev's theorems from a surgery presentation and the counts on long necks.
-/
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.TuraevExterior
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.TuraevFromReading

/-!
# Turaev's theorems from a surgery presentation

Let a closed model of `M` be surgery on a link and let `incl` carry the homology of the exterior
to the whole first homology by the meridians.  For every class off whose kernel are the
meridians, let a series count the monopoles of the structures and satisfy the filling equation
with the series of the exterior, with one translate and one sign, and let the surgery formula
hold for the polynomial of the exterior.  Then Turaev's theorems hold for `M`.

## Main results

* `SeibergWitten.MengTaubes.isInvariant_iff_eq_coeff_of_surgeryMap`: `b₁ ≥ 2`.
* `SeibergWitten.MengTaubes.isChamberInvariant_iff_eq_tExpansion_of_surgeryMap`: `b₁ = 1`.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology Set Metric Module GroupRing Manifold SingularHomology Knot
open Manifold3.EightResolution (torusAxisFst)

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide TorusManifold Cylinder

attribute [local instance] TorusSystem.addCommGroupH

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {K : Comparison} {J : Valuation (geometricSystem K)}
  (hglue : ∀ {E P M : TorusManifold} [PathConnectedSpace P.carrier]
    [PathConnectedSpace M.carrier] (f : TorusGluing E P M), f.numSeams = 1 → f.IsLinear →
      ∀ F : EndMatching P Pants.piece, (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
      ∀ b : K.Base E, ∃ (b₂ : K.Base P) (bM : K.Base M) (s : M.H) (σ : ℤˣ),
        K.IsGlueComparison b b₂ bM f s σ)
  (hpants : ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
    (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) → ∀ (b : K.Base P) (φ : P.H →+ ℤ),
      φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
      ∃ (e : ℤ) (ε : ℤˣ), J.valueAlong (K.piece P b) φ =
        ⇑(AddMonoidAlgebra.single e (ε : ℤ) * (AddMonoidAlgebra.single
            (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
          AddMonoidAlgebra ℤ ℤ).coeff)
  -- the closed model
  {P : TorusManifold} [CompactSpace P.carrier] [ConnectedSpace P.carrier] (hP : P.numEnds = 0)
  {m : ℕ} {bP : Basis (Fin m) ℤ P.H}
  {Φ : P.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M} (hΦ : P.orientation.Preserves o Φ)
  {Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) P.carrier}
  (hΨ : ∀ u (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
    Ψ (SmoothEulerStructure.mk u hu) = SmoothEulerStructure.mk _
      (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ) hu))
  -- the presentation
  {n : ℕ} [NeZero n] {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {R : Tube L}
  {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → P.carrier}
  (hf : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) R 0 1 P.orientation f)
  (μ : Fin n → C(Circle, P.carrier)) (hμ : ∀ i (z : Circle), μ i z = f (R i (0, (z : ℂ))))
  (incl : (linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).H →+
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
  (hincl : ∀ i, incl ((R.twist fun _ => 1).pieceMeridian i) =
    singularHomologyCongr ℤ Φ.toHomeomorph 1 (integralH1.map (μ i) integralH1.circleGenerator))
  (φ₀ : Fin n → TorusDiffeomorph) (hφ₀ : ∀ i x y, φ₀ i (x * y) = φ₀ i x * φ₀ i y)
  (b₀ : K.Base ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).reparam φ₀))
  -- the structures
  (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
  (w : HomologyOrientation M) (S₀ : SmoothEulerStructure (𝓡∂ 3) M)
  (hδ : ∀ S q q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
    SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
      q = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (δ S))) * q₀)
  -- the translate and the equations
  (a : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) (ν : ℤˣ)
  (hfill : ∀ φ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ,
    (∀ i, φ (incl ((R.twist fun _ => 1).pieceMeridian i)) ≠ 0) →
    ∃ (d : P.Data bP) (F : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) → ℤ),
      (∀ x, bP.constr ℤ d.periods (P.classMap x) =
        (φ (singularHomologyCongr ℤ Φ.toHomeomorph 1 x) : ℝ)) ∧
      HasStructureCounts d Ψ δ F ∧ IsFiniteBelow φ F ∧
      seriesAction (∏ i : Fin n, (AddMonoidAlgebra.single
          (-incl ((R.twist fun _ => 1).pieceMeridian i)) 1 - 1)) F =
        seriesAction (AddMonoidAlgebra.single a (ν : ℤ)) (mapSeries incl (J.series (K.piece
          ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).reparam φ₀) b₀)
            (φ.comp incl))))
  (hsurg : ∀ z : AddMonoidAlgebra ℤ (linkPiece (R.twist fun _ => 1)
      (Manifold.sphereOrientation 3)).H,
    (∀ c : (linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).H →+ ℤ,
      (∀ i : Fin n, c ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).classMap
        (integralH1.map ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).torus i)
          (integralH1.map torusAxisFst integralH1.circleGenerator))) ≠ 0) →
      seriesAction (∏ i : Fin n, (AddMonoidAlgebra.single
          ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).classMap (integralH1.map
            ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).torus i)
            (integralH1.map torusAxisFst integralH1.circleGenerator))) 1 - 1))
        (J.series (K.piece
          ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).reparam φ₀) b₀) c) =
        ⇑z.coeff) →
    ∃ ν' : ℤˣ, ∀ q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
      q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          (∏ k : Fin n ⊕ Fin n, (AddMonoidAlgebra.single (-(Sum.elim
            (fun i => -incl ((R.twist fun _ => 1).pieceMeridian i))
            (incl ∘ fun i : Fin n =>
              (linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).classMap
                (integralH1.map
                  ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).torus i)
                  (integralH1.map torusAxisFst integralH1.circleGenerator))) k)) 1 - 1))) =
        algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          ((ν' : ℤ) • AddMonoidAlgebra.mapDomain (fun c => -(a + incl c)) z)))

include hf hμ hincl in
omit [NeZero n] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  [BoundarylessManifold (𝓡∂ 3) M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  [SecondCountableTopology M] in
/-- A class off whose kernel are the meridians does not vanish on the parallels. -/
theorem apply_incl_parallel_ne_zero
    (φ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)
    (hφ : ∀ i, φ (incl ((R.twist fun _ => 1).pieceMeridian i)) ≠ 0) (i : Fin n) :
    φ (incl ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).classMap
      (integralH1.map ((linkPiece (R.twist fun _ => 1) (Manifold.sphereOrientation 3)).torus i)
        (integralH1.map torusAxisFst integralH1.circleGenerator)))) ≠ 0 := by
  let e := (singularHomologyCongr ℤ Φ.toHomeomorph 1).toAddEquiv
  have h := apply_parallel_eq_apply_meridian P.orientation hf μ hμ
    (e.symm.toAddMonoidHom.comp incl) (fun j => (congrArg e.symm (hincl j)).trans
      (e.symm_apply_apply _)) (φ.comp e.toAddMonoidHom) i
  refine (Eq.trans (congrArg φ (e.apply_symm_apply _).symm) h).trans_ne ?_
  exact (congrArg φ (hincl i)).symm.trans_ne (hφ i)

include hglue hpants hP hΦ hΨ hf hμ hincl hφ₀ hδ hfill hsurg

/-- **Turaev's theorem for `b₁ ≥ 2` from a surgery presentation.** -/
theorem isInvariant_iff_eq_coeff_of_surgeryMap (hb : 2 ≤ bettiNumber 1 M)
    (φ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)
    (hφ : ∀ i, φ (incl ((R.twist fun _ => 1).pieceMeridian i)) ≠ 0) :
    (∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        ∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
    (∃ ε : ℤˣ, ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
        ∀ n : ℤ, IsInvariant o e n ↔ n = ε * x.coeff 1) ∧
    {e : SmoothEulerStructure (𝓡∂ 3) M | ∃ n : ℤ, n ≠ 0 ∧ IsInvariant o e n}.Finite := by
  obtain ⟨z, hz⟩ := exists_exterior_polynomial hglue hpants (R.twist fun _ => 1) φ₀ hφ₀ b₀
  have hh := apply_incl_parallel_ne_zero hf μ hμ incl hincl φ hφ
  obtain ⟨ν', hν'⟩ := hsurg z fun c hc => by simpa using (hz c hc 1).2
  obtain ⟨d, F, -, hF, hfin, heq⟩ := hfill φ hφ
  have hJ := hz (φ.comp incl) hh 1
  rw [Units.val_one, one_zsmul] at hJ
  exact isInvariant_iff_eq_coeff_of_reading hP hΦ hΨ δ w S₀ hδ incl _ _ a ν ν' z hν' hb φ
    (fun i => by rw [map_neg]; exact neg_ne_zero.2 (hφ i)) hh hJ.1 hJ.2 hF hfin heq

/-- **Turaev's theorem for `b₁ = 1` from a surgery presentation.**  One sign serves all classes `t`
and all structures. -/
theorem isChamberInvariant_iff_eq_tExpansion_of_surgeryMap (hb : bettiNumber 1 M = 1) :
    ∃ ε : ℤˣ, ∀ t : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
      AddSubgroup.zmultiples (QuotientAddGroup.mk t :
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) = ⊤ →
      ∀ φ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ, φ t = 1 →
      (∀ i, φ (incl ((R.twist fun _ => 1).pieceMeridian i)) ≠ 0) →
      ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ (a b : GroupRing.expansionSubalgebra (Multiplicative
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) (n : ℤ),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔ q = a) ∧
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e.conj w q ↔ q = b) ∧
        (∀ m : ℤ, IsChamberInvariant o e t m ↔ m = n) ∧
        GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 = (ε : ℤ) * n ∧
        GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 =
          GroupRing.tExpansion (Multiplicative.ofAdd t) b 1 := by
  obtain ⟨z, hz⟩ := exists_exterior_polynomial hglue hpants (R.twist fun _ => 1) φ₀ hφ₀ b₀
  obtain ⟨ν', hν'⟩ := hsurg z fun c hc => by simpa using (hz c hc 1).2
  refine ⟨ν * ν', fun t ht φ hφt hφ e => ?_⟩
  have hh := apply_incl_parallel_ne_zero hf μ hμ incl hincl φ hφ
  refine isChamberInvariant_iff_eq_tExpansion_of_reading (b := bP) hP hΦ hΨ δ w S₀ hδ incl _ _
    a ν ν' z hν' hb t ht φ hφt (fun i => by rw [map_neg]; exact neg_ne_zero.2 (hφ i)) hh
    (fun σ => ?_) e
  have hσ : ∀ x, φ x ≠ 0 → ((σ : ℤ) • φ) x ≠ 0 := fun x hx => by
    rw [AddMonoidHom.smul_apply, smul_eq_mul]
    exact mul_ne_zero σ.ne_zero hx
  obtain ⟨d, F, hd, hF, hfin, heq⟩ := hfill ((σ : ℤ) • φ) fun i => hσ _ (hφ i)
  have hJ := hz (((σ : ℤ) • φ).comp incl) (fun i => hσ _ (hh i)) 1
  rw [Units.val_one, one_zsmul] at hJ
  refine ⟨_, d, F, hJ.1, hJ.2, fun t' ht' => ?_, hF, hfin, heq⟩
  refine lt_of_lt_of_eq ?_ (congrArg ((↑(σ : ℤ) : ℝ) * ·) (hd t')).symm
  rw [ht', AddMonoidHom.smul_apply, smul_eq_mul, hφt, mul_one, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self]
  norm_num

end SeibergWitten.MengTaubes

end
