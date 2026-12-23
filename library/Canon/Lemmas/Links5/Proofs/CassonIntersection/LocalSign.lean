/-
The local sign of a meeting of tuples and the sign of an intersection point of classes.
-/
import Canon.Lemmas.Links5.Proofs.CassonIntersection.Marking
import Canon.Published5.CassonIntersection

/-!
# Casson's local signs, on tuples and on classes

`Published5.Casson.HasLocalSign` is the sign of an intersection point of the representation spaces
of the two handlebodies of a Heegaard splitting, in the manifold of classes of representations of
the surface.  `Canon.CassonHeegaard.HasLocalSign` is the sign of a pair of tuples of matrices, the
values of the representations on free generators of the handlebodies.

## Main results

* `Links5.hasLocalSign_iff`: for the words of a marking the two differ by the factor
  `(-1) ^ (g + 1)`, where `g` is the genus.
-/

noncomputable section

open Matrix SU2Rep Casson.IsCassonOrientation Casson.HeegaardSign
open Casson.HeegaardLift Casson.HeegaardLocus
open Canon.CassonHeegaard (SUTwoTuple IsIrreducibleTuple IsSplittingPair surfaceRepresentations
  restriction orbitMatrix differentialMatrix relatorDifferential intersectionFrame
  IsEquivariantIsotopy HasLocalSign)
open scoped Manifold ContDiff

namespace Links5

section Tuples

variable {g : ℕ} {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂]
  [HasTraceCharts Γ (6 * g - 6)] [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
  {a b : Fin g → Γ} {c₁ : FreeGroupBasis (Fin g) G₁} {c₂ : FreeGroupBasis (Fin g) G₂}
  {j₁ : Γ →* G₁} {j₂ : Γ →* G₂} (hab : IsStandardGenerators a b)
  (hp : IsSplittingPair (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂))
  {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
  (hr₁ : ∀ x, RepSpace.IsRestriction j₁ x.1 (r₁ x).1)
  (hr₂ : ∀ x, RepSpace.IsRestriction j₂ x.1 (r₂ x).1)
  {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
  {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
  {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
  (ho : IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
      IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∨
    IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₁) ∧
      IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₂))
  (hoS : IsSymplecticOrientation a b oS)
  {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hΦ : IsEquivariantIsotopy Φ)
  {η : irreducibleLocus Γ → irreducibleLocus Γ}
  (hη : ∀ x : ↥(surfaceRepresentations g),
    η (surfaceClass hab x) = surfaceClass hab ⟨Φ 1 x.1, (hΦ.bijOn 1).mapsTo x.2⟩)

include hη in
/-- A map of classes induced by an equivariant isotopy is smooth and injective. -/
theorem contMDiff_injective_of_isotopy :
    ContMDiff (𝓡 (6 * g - 6)) (𝓡 (6 * g - 6)) ∞ η ∧ Function.Injective η := by
  obtain ⟨ψ, -, hψ⟩ := (isClassMap_surfaceClass hab).exists_isotopy_descend hΦ
  have h : η = ψ 1 := funext fun c => by
    obtain ⟨x, rfl⟩ := (isClassMap_surfaceClass hab).surjective c
    rw [hη, hψ]
  rw [h]
  exact ⟨(ψ 1).contMDiff, (ψ 1).injective⟩

variable {u v : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u}}
  (hmeet : Φ 1 (restriction (generatorWords a b c₁ j₁) u.1) =
    restriction (generatorWords a b c₂ j₂) v.1)

include hab hp hr₁ hr₂ ho hoS hΦ hη hmeet

/-- At a meeting of tuples the local sign is `(-1) ^ (g + 1)` times the sign of the intersection
point of the classes, if that is not zero. -/
theorem hasLocalSign_tuples_iff (s : ℤ) :
    HasLocalSign (Φ 1 ∘ restriction (generatorWords a b c₁ j₁))
        (restriction (generatorWords a b c₂ j₂)) u.1 v.1 s ↔
      Manifold.intersectionSign o₁ o₂ oS (η ∘ r₁) r₂ (handlebodyClass c₁ u)
        (handlebodyClass c₂ v) = (-1) ^ (g + 1) * s ∧ s ≠ 0 := by
  have hηs := (contMDiff_injective_of_isotopy hab hΦ hη).1
  refine ⟨fun H => ⟨intersectionSign_eq_of_hasLocalSign hab hp hr₁ hr₂ ho hoS hΦ hηs hη hmeet H,
    ?_⟩, fun ⟨hs, hs0⟩ => ?_⟩
  · obtain ⟨-, -, A, B, N, -, -, -, -, -, ⟨-, e⟩ | ⟨-, e⟩⟩ := H <;> omega
  have hg := two_le_of_isIrreducibleTuple u.2
  set wU := generatorWords a b c₁ j₁
  set wV := generatorWords a b c₂ j₂
  let last : Fin 3 ↪ Fin g × Fin 3 :=
    ⟨fun l => (⟨g - 1, by omega⟩, l), fun _ _ e => congrArg Prod.snd e⟩
  have hlast : ∃ c, c ∉ Set.range last := ⟨(⟨0, by omega⟩, 0), by
    rintro ⟨l, hl⟩
    have : g - 1 = 0 := congrArg (fun x : Fin g × Fin 3 => (x.1 : ℕ)) hl
    omega⟩
  have hext : ∀ w : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u},
      ∃ A : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ, 0 < A.det ∧
        ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = orbitMatrix w.1 r l := fun w => by
    obtain ⟨A, dA, hA⟩ := Canon.CassonHeegaard.exists_det_pos_extending _
      (Canon.CassonHeegaard.orbitMatrix_mulVec_injective w.2) last hlast
    refine ⟨A, dA, fun r l i hi => ?_⟩
    rw [← hA r l]
    exact congrArg (A r) (Prod.ext (Fin.ext (show (i : ℕ) = g - 1 by omega)) rfl)
  obtain ⟨A, dA, hA⟩ := hext u
  obtain ⟨B, dB, hB⟩ := hext v
  set R := relatorDifferential (restriction wV v.1)
  set N := Rᵀ * (R * Rᵀ)⁻¹
  have dN : 0 < (R * N).det := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      (Canon.CassonHeegaard.isUnit_det_relatorDifferential_gram
        (hp.handlebodyImage_right_subset ⟨v.1, v.2, rfl⟩).2), det_one]
    exact one_pos
  rw [intersectionSign_eq_sign_det hab hp hr₁ hr₂ ho hoS hΦ hηs hη hmeet dA dB dN hA hB] at hs
  obtain rfl := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hs
  refine ⟨hmeet, ⟨(Canon.CassonHeegaard.isSignDefinedAt_isotopy hΦ hp.relator_left
      (hp.handlebodyImage_left_subset ⟨u.1, u.2, rfl⟩)).isTangentAt,
    (Canon.CassonHeegaard.isSignDefinedAt_restriction hp.relator_right v.1).isTangentAt⟩,
    A, B, N, dA, dB, dN, hA, hB, ?_⟩
  rcases lt_trichotomy (0 : ℝ) (intersectionFrame (differentialMatrix (Φ 1 ∘ restriction wU) u.1)
      (differentialMatrix (restriction wV) v.1) A B (orbitMatrix (restriction wV v.1)) N).det
    with h | h | h
  · exact Or.inl ⟨h, by rw [sign_pos h]; rfl⟩
  · exact absurd (by rw [← h, sign_zero]; rfl) hs0
  · exact Or.inr ⟨h, by rw [sign_neg h]; rfl⟩

end Tuples

section Restriction

variable {g : ℕ} {Γ G : Type*} [Group Γ] [Group G] {a b : Fin g → Γ} {c : FreeGroupBasis (Fin g) G}
  {j : Γ →* G} {r : irreducibleLocus G → irreducibleLocus Γ}

/-- Restriction along a surjective homomorphism is injective on classes. -/
theorem injective_of_isRestriction (hab : IsStandardGenerators a b)
    (hw : Canon.CassonHeegaard.handlebodyImage (generatorWords a b c j) ⊆ surfaceRepresentations g)
    (hs : Function.Surjective (FreeGroup.lift (generatorWords a b c j)))
    (hr : ∀ x, RepSpace.IsRestriction j x.1 (r x).1) : Function.Injective r := by
  intro A B h
  obtain ⟨u, rfl⟩ := surjective_handlebodyClass c A
  obtain ⟨v, rfl⟩ := surjective_handlebodyClass c B
  rw [apply_handlebodyClass hab c hw hr, apply_handlebodyClass hab c hw hr] at h
  obtain ⟨k, hk⟩ := (tupleClass_eq_iff (surjective_lift_letters hab) _ _).1 h
  exact handlebodyClass_eq_of_conjugate c u v k
    (eq_of_restriction_eq hs ((Canon.CassonHeegaard.wordMap_conjugate _ k u.1).trans hk))

end Restriction

section Marking

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {g : ℕ} {x₀ : M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ}
  {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hψ.1.1⟩)}
  {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hψ.1.2⟩)}

/-- The class of the representation of the surface group with given values on the standard
generators of a marking. -/
def markedClass (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hm : IsMarking o H₁ H₂ x₀ hψ.1 ψ hψ ℓ c x₁ x₂) (x : ↥(surfaceRepresentations g)) :
    Published5.Casson.Locus (H₁ ∩ H₂) hψ.1 :=
  surfaceClass (isStandardGenerators_of_isMarking hs hm) x

/-- **The two local signs.**  Let a Heegaard splitting of genus `g` of an oriented integral homology
sphere have a marking, and let `Φ` be an equivariant isotopy of the representations of the surface,
as tuples, whose end induces the map `φ` of their classes.  If the tuples `u` and `v`, as
representations of the two handlebodies, give the same representation `x` of the surface, the first
after `Φ`, then `s` is the local sign of `u` and `v` exactly when `(-1) ^ (g + 1) * s` is that of
the intersection point given by `x`. -/
theorem hasLocalSign_iff (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hm : IsMarking o H₁ H₂ x₀ hψ.1 ψ hψ ℓ c x₁ x₂)
    {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hΦ : IsEquivariantIsotopy Φ)
    {φ : Published5.Casson.Locus (H₁ ∩ H₂) hψ.1 → Published5.Casson.Locus (H₁ ∩ H₂) hψ.1}
    (hφ : ∀ x, φ (markedClass hs hm x) =
      markedClass hs hm ⟨Φ 1 x.1, (hΦ.bijOn 1).mapsTo x.2⟩)
    {u v : SUTwoTuple (Fin g)} (hu : IsIrreducibleTuple u) (hv : IsIrreducibleTuple v)
    {x : ↥(surfaceRepresentations g)} (hux : Φ 1 (restriction (leftWord c x₁) u) = x)
    (hvx : restriction (rightWord c x₂) v = x) (s : ℤ) :
    HasLocalSign (Φ 1 ∘ restriction (leftWord c x₁)) (restriction (rightWord c x₂)) u v s ↔
      Published5.Casson.HasLocalSign o hs hψ.1 φ (markedClass hs hm x) ((-1) ^ (g + 1) * s) := by
  have := hs.hasTraceCharts_fst hψ.1.1
  have := hs.hasTraceCharts_snd hψ.1.2
  have := hs.hasTraceCharts_inter hψ.1
  have hab := isStandardGenerators_of_isMarking hs hm
  have hp := isSplittingPair_of_isMarking hM hs hm
  set A := handlebodyClass x₁ ⟨u, hu⟩
  set B := handlebodyClass x₂ ⟨v, hv⟩
  -- the sign for all orientations that follow Casson's conventions
  have key : ∀ {o₁ o₂ oS r₁ r₂}, Casson.IsCassonOrientation g o H₁ H₂ x₀ hψ.1 hs o₁ o₂ oS →
      Published5.Casson.IsRestriction Set.inter_subset_left hψ.1 r₁ →
      Published5.Casson.IsRestriction Set.inter_subset_right hψ.1 r₂ →
      (HasLocalSign (Φ 1 ∘ restriction (leftWord c x₁)) (restriction (rightWord c x₂)) u v s ↔
        Manifold.intersectionSign o₁ o₂ oS (φ ∘ r₁) r₂ A B = (-1) ^ (g + 1) * s ∧
          (-1) ^ (g + 1) * s ≠ 0) := by
    rintro o₁ o₂ oS r₁ r₂ ⟨-, -, hall⟩ hr₁ hr₂
    obtain ⟨hpres, hsymp⟩ := hall ψ hψ ℓ c x₁ x₂ hm
    exact (hasLocalSign_tuples_iff hab hp hr₁ hr₂ hpres hsymp hΦ hφ (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
      (hux.trans hvx.symm) s).trans (and_congr_right fun _ =>
        (mul_ne_zero_iff_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))).symm)
  -- the two classes go to the class of `x`
  have hA : ∀ {r₁}, Published5.Casson.IsRestriction Set.inter_subset_left hψ.1 r₁ →
      φ (r₁ A) = markedClass hs hm x := fun {r₁} hr₁ => by
    rw [apply_handlebodyClass hab x₁ hp.handlebodyImage_left_subset hr₁]
    exact (hφ _).trans (congrArg _ (Subtype.ext hux))
  have hB : ∀ {r₂}, Published5.Casson.IsRestriction Set.inter_subset_right hψ.1 r₂ →
      r₂ B = markedClass hs hm x := fun {r₂} hr₂ => by
    rw [apply_handlebodyClass hab x₂ hp.handlebodyImage_right_subset hr₂]
    exact congrArg _ (Subtype.ext hvx)
  constructor
  · intro H
    obtain ⟨r₁, hr₁⟩ := exists_isRestriction_of_surjective
      (surjective_of_surjective_lift_generatorWords hp.surjective_left)
    obtain ⟨r₂, hr₂⟩ := exists_isRestriction_of_surjective
      (surjective_of_surjective_lift_generatorWords hp.surjective_right)
    obtain ⟨o₁, o₂, oS, hor⟩ := Bridge.exists_isCassonOrientation hM hs o hψ.1
    exact ⟨o₁, o₂, oS, r₁, r₂, A, B, hor, hr₁, hr₂, hA hr₁, hB hr₂, (key hor hr₁ hr₂).1 H⟩
  · rintro ⟨o₁, o₂, oS, r₁, r₂, y₁, y₂, hor, hr₁, hr₂, h₁, h₂, hsign⟩
    have e₁ : y₁ = A := injective_of_isRestriction hab hp.handlebodyImage_left_subset
      hp.surjective_left hr₁ ((contMDiff_injective_of_isotopy hab hΦ hφ).2 (h₁.trans (hA hr₁).symm))
    have e₂ : y₂ = B := injective_of_isRestriction hab hp.handlebodyImage_right_subset
      hp.surjective_right hr₂ (h₂.trans (hB hr₂).symm)
    subst e₁ e₂
    exact (key hor hr₁ hr₂).2 hsign

end Marking

end Links5

end
