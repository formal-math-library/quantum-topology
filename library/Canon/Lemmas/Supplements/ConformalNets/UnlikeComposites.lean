/-
Choices of operations on nets with prescribed composites of defects.
-/
import Canon.Lemmas.ConformalNet.Dual.DefectIsoTransport
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityValues
import Canon.Lemmas.FieldTheoryResults.ConformalNets.LineInstances

/-!
# Prescribed composites of defects

Any fusions of defects may serve as their composites. So the composites of a defect with the
identity defects on its two sides, which are isomorphic for the trivial net, need not be equal.

## Main results

* `Supplements.ConformalNets.exists_operations_comp`: operations with prescribed composites.
* `Supplements.ConformalNets.exists_comp_identity_ne`: operations and a defect with different
  composites with the identity defect on the left and on the right.
-/

open ConformalNet VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule
open FieldTheoryResults.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **Any fusions of defects may serve as composites.** -/
theorem exists_operations_comp
    (comp : ∀ {A B C : FiniteNet}, Defect A B → Defect B C → Defect A C)
    (φ : ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
      BicolouredNet.Fusion D.net E.net (comp D E).net) :
    ∃ O : Operations, ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
      O.comp D E = comp D E := by
  obtain ⟨O⟩ := nonempty_operations
  choose hor hhor using fun {A B C : FiniteNet} {D D' : Defect A B} {E E' : Defect B C}
    (H : DefectSector D D') (K : DefectSector E E') =>
      exists_horizontalFusion_over (O.middle B) (φ D E) (φ D' E') H K
  choose l hl using fun {A B : FiniteNet} (D : Defect A B) =>
    exists_leftIdentity (φ (Defect.identity A) D)
  choose r hr using fun {A B : FiniteNet} (D : Defect A B) =>
    exists_rightIdentity (φ D (Defect.identity B))
  exact ⟨{ O with
    comp := comp
    fusion := φ
    horizontal := fun H K => hor H K
    horizontalFusion := fun H K => (hhor H K).some
    leftUnit := fun D => l D
    isLeftIdentity_leftUnit := fun D => hl D
    rightUnit := fun D => r D
    isRightIdentity_rightUnit := fun D => hr D
    isGenerated_comp := fun {_ B _} D E {_ _} hH hK G {_} hI hs =>
      Supplements.CompositeGeneration.exists_isGeneratedBy (φ D E) B.isConformal D.isDefect
        E.isDefect hH hK G hI hs }, fun _ _ => rfl⟩

/-- The scalars on `ℂⁿ⁺¹`. -/
def scalarsOn (n : ℕ) : VonNeumannAlgCat.{0} :=
  ⟨EuclideanSpace ℂ (Fin (n + 1)), scalarOperators _⟩

/-- The scalars, as operators on `ℂⁿ⁺¹`. -/
def toScalarsOn (n : ℕ) : NormalStarAlgHom scalarAlgebra.alg (scalarsOn n).alg where
  toStarAlgHom := (act (scalarsOn n).space).codRestrict (scalarsOn n).alg.toStarSubalgebra
    fun _ => mem_scalarOperators.2 ⟨_, rfl⟩
  isNormal := isNormalMap_act _

/-- All scalar operators come from one scalar. -/
theorem bijective_toScalarsOn (n : ℕ) : Function.Bijective (toScalarsOn n).toStarAlgHom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := isScalar x
    have h : c • (1 : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))) = 0 :=
      congrArg Subtype.val ((map_one (toScalarsOn n).toStarAlgHom ▸
        map_smul (toScalarsOn n).toStarAlgHom c 1).symm.trans hx)
    have hc : c = 0 := by
      simpa using congrArg (fun T => T (EuclideanSpace.single 0 1) 0) h
    exact hc ▸ zero_smul ℂ _
  · obtain ⟨c, hc⟩ := mem_scalarOperators.1 y.2
    exact ⟨c • 1, (map_smul _ _ _).trans (Subtype.ext (by rw [map_one]; exact hc.symm))⟩

/-- Scalar operators commute, so a homomorphism to them serves both orientations. -/
theorem isOrientedHom_scalarsOn {M : VonNeumannAlgCat.{0}} {n : ℕ}
    (f : NormalStarAlgHom M.alg (scalarsOn n).alg) (p : Prop) :
    IsOrientedHom p (M := M) (N := scalarsOn n) f.toStarAlgHom.toAlgHom.toLinearMap where
  map_one := map_one f.toStarAlgHom
  map_star := map_star f.toStarAlgHom
  map_mul _ := map_mul f.toStarAlgHom
  map_mul_rev _ x y := by
    refine (map_mul f.toStarAlgHom x y).trans (Subtype.ext ?_)
    obtain ⟨c, hc⟩ := mem_scalarOperators.1 (f.toStarAlgHom x).2
    show (f.toStarAlgHom x).1 * (f.toStarAlgHom y).1 = (f.toStarAlgHom y).1 * (f.toStarAlgHom x).1
    rw [hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  normal := f.isNormal

/-- The defect of the trivial net with the scalars on `ℂⁿ⁺¹` as its algebras. -/
def scalarNet (n : ℕ) : BicolouredNet Net.trivial Net.trivial where
  alg _ := scalarsOn n
  map _ := LinearMap.id
  white _ := (toScalarsOn n).toStarAlgHom.toAlgHom.toLinearMap
  black _ := (toScalarsOn n).toStarAlgHom.toAlgHom.toLinearMap
  map_oriented _ := isOrientedHom_scalarsOn (NormalStarAlgHom.id _) _
  white_oriented _ := isOrientedHom_scalarsOn (toScalarsOn n) _
  black_oriented _ := isOrientedHom_scalarsOn (toScalarsOn n) _
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  white_comp _ _ _ := rfl
  black_comp _ _ _ := rfl
  map_white _ _ _ := rfl
  map_black _ _ _ := rfl

/-- It is isomorphic to the identity defect. -/
def scalarNetIso (n : ℕ) : DefectIso Line.defect.net (scalarNet n) :=
  BicolouredNet.Iso.over
    { hom := fun _ => toScalarsOn n
      bijective := fun _ => bijective_toScalarsOn n
      natural := fun _ _ => rfl
      natural_white := fun _ _ => rfl
      natural_black := fun _ _ => rfl }

/-- The same defect between finite nets. -/
def scalarDefect (n : ℕ) : Defect FiniteNet.trivial FiniteNet.trivial where
  net := scalarNet n
  isDefect :=
    have := Line.defect.separable BiInterval.standard
    isDefect_fusion FiniteNet.trivial.isConformal FiniteNet.trivial.isConformal
      FiniteNet.trivial.isConformal FiniteNet.trivial.isFinite
      (Line.fusion.congr (DefectIso.refl _) (DefectIso.refl _) (scalarNetIso n))
      Line.defect.isDefect Line.defect.isDefect
  separable _ := inferInstanceAs (TopologicalSpace.SeparableSpace (EuclideanSpace ℂ (Fin (n + 1))))

/-- The dimension of the space on which the algebra of the upper half acts. -/
def dimension {A B : FiniteNet} (D : Defect A B) : ℕ :=
  Module.finrank ℂ (D.net.alg BiInterval.standard).space

/-- **The composites with the identity defect on the two sides may differ.** -/
theorem exists_comp_identity_ne :
    ∃ (O : Operations) (D : Defect FiniteNet.trivial FiniteNet.trivial),
      O.comp (Defect.identity FiniteNet.trivial) D ≠
        O.comp D (Defect.identity FiniteNet.trivial) := by
  have hX : dimension Line.defect = 1 := Module.finrank_self ℂ
  have hY (n) : dimension (scalarDefect n) = n + 1 := finrank_euclideanSpace_fin
  have hXY : (⟨_, _, Line.defect⟩ : DefectObj) ≠ ⟨_, _, scalarDefect 1⟩ := fun e => by
    have e' : dimension Line.defect = dimension (scalarDefect 1) :=
      congrArg (fun Z : DefectObj => dimension Z.defect) e
    rw [hX, hY] at e'
    omega
  have h : ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C), ∃ F : Defect A C,
      Nonempty (BicolouredNet.Fusion D.net E.net F.net) ∧
        ((⟨A, B, D⟩ : DefectObj) = ⟨_, _, Line.defect⟩ →
          (⟨B, C, E⟩ : DefectObj) = ⟨_, _, scalarDefect 1⟩ → dimension F = 2) ∧
        ((⟨A, B, D⟩ : DefectObj) = ⟨_, _, scalarDefect 1⟩ →
          (⟨B, C, E⟩ : DefectObj) = ⟨_, _, Line.defect⟩ → dimension F = 3) := by
    intro A B C D E
    by_cases h₁ : (⟨A, B, D⟩ : DefectObj) = ⟨_, _, Line.defect⟩ ∧
        (⟨B, C, E⟩ : DefectObj) = ⟨_, _, scalarDefect 1⟩
    · obtain ⟨h, h'⟩ := h₁
      cases h
      cases h'
      exact ⟨scalarDefect 1, ⟨Line.fusion.congr (DefectIso.refl _) (scalarNetIso 1).symm
        (scalarNetIso 1)⟩, fun _ _ => hY 1, fun e => (hXY e).elim⟩
    by_cases h₂ : (⟨A, B, D⟩ : DefectObj) = ⟨_, _, scalarDefect 1⟩ ∧
        (⟨B, C, E⟩ : DefectObj) = ⟨_, _, Line.defect⟩
    · obtain ⟨h, h'⟩ := h₂
      cases h
      cases h'
      exact ⟨scalarDefect 2, ⟨Line.fusion.congr (scalarNetIso 1).symm (DefectIso.refl _)
        (scalarNetIso 2)⟩, fun e => (hXY e.symm).elim, fun _ _ => hY 2⟩
    obtain ⟨O⟩ := nonempty_operations
    exact ⟨O.comp D E, ⟨O.fusion D E⟩, fun e e' => (h₁ ⟨e, e'⟩).elim, fun e e' =>
      (h₂ ⟨e, e'⟩).elim⟩
  choose comp φ h₁ h₂ using @h
  obtain ⟨O, hO⟩ := exists_operations_comp (fun D E => comp D E) fun D E => (φ D E).some
  refine ⟨O, scalarDefect 1, fun e => ?_⟩
  rw [hO, hO] at e
  have e' := congrArg dimension e
  rw [h₁ _ _ rfl rfl, h₂ _ _ rfl rfl] at e'
  omega

end Supplements.ConformalNets

end
