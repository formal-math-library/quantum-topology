import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift
import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift.Witnesses.OrthogonalRep
import Canon.Lemmas.Checks.SymmetryType.LorentzianForm
import Canon.Lemmas.SymmetryType.Tower
import Mathlib.Analysis.Complex.Circle

/-!
# Rotations with a circle of internal symmetries

The groups `SO(k+1) × U(1)` with the rotation as the homomorphism to `O(k+1)` are the stabilization
of a symmetry type in dimension one. Its group `H₀` of (2.22) is the circle.

## Main results

* `FurtherNotions.CircleSymmetry.exists_symmetryType`: the symmetry type on `SO(1) × U(1)`.
* `FurtherNotions.CircleSymmetry.stabilization`: its stabilization by the groups `SO(k+1) × U(1)`.
* `FurtherNotions.CircleSymmetry.lowerToCircle`, `FurtherNotions.CircleSymmetry.circleToLower`: the circle
  as a retract of `H₀`.
-/

open Matrix SymmetryType

noncomputable section

namespace FurtherNotions.CircleSymmetry

/-! ### Faithful representations -/

/-- Block diagonal matrices. -/
def blockHom (N M : ℕ) : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin M) (Fin M) ℂ →*
    Matrix (Fin (N + M)) (Fin (N + M)) ℂ :=
  (reindexAlgEquiv ℂ ℂ finSumFinEquiv).toRingEquiv.toMonoidHom.comp
    { toFun := fun p => fromBlocks p.1 0 0 p.2
      map_one' := fromBlocks_one
      map_mul' := fun p q => by simp [fromBlocks_multiply] }

/-- A product of two groups with faithful representations has one. -/
theorem exists_faithful_prod {G G' : Type*} [Group G] [TopologicalSpace G] [Group G']
    [TopologicalSpace G']
    (h : ∃ (N : ℕ) (f : G →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f)
    (h' : ∃ (N : ℕ) (f : G' →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f) :
    ∃ (N : ℕ) (f : G × G' →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f := by
  obtain ⟨N, f, hf, hfi⟩ := h
  obtain ⟨M, f', hf', hfi'⟩ := h'
  have hb : Continuous (blockHom N M) :=
    (continuous_fst.matrix_fromBlocks continuous_const continuous_const
      continuous_snd).matrix_submatrix _ _
  have hbi : Function.Injective (blockHom N M) := fun p q hpq => by
    have h := (reindexAlgEquiv ℂ ℂ finSumFinEquiv).injective hpq
    obtain ⟨h₁, -, -, h₂⟩ := fromBlocks_inj.1 h
    exact Prod.ext h₁ h₂
  refine ⟨N + M, (Units.map (blockHom N M)).comp (MulEquiv.prodUnits.symm.toMonoidHom.comp
    (f.prodMap f')), ?_, ?_⟩
  · exact (hb.units_map _).comp (Homeomorph.prodUnits.symm.continuous.comp (hf.prodMap hf'))
  · exact (Units.map_injective hbi).comp
      (MulEquiv.prodUnits.symm.injective.comp (hfi.prodMap hfi'))

/-- The circle has a faithful representation. -/
theorem exists_faithful_circle :
    ∃ (N : ℕ) (f : Circle →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f := by
  have hc : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hu : Continuous Circle.toUnits := Units.continuous_iff.2 ⟨hc, (hc.comp continuous_inv).congr
    fun z => congrArg Units.val (map_inv Circle.toUnits z)⟩
  exact ⟨1, (Units.map (scalar (Fin 1)).toMonoidHom).comp Circle.toUnits,
    ((continuous_pi fun _ => continuous_id).matrix_diagonal.units_map _).comp hu,
    (Units.map_injective fun _ _ h => scalar_inj.1 h).comp fun x y h =>
      Subtype.ext (congrArg Units.val h)⟩

/-! ### The groups -/

/-- The group `SO(k+1) × U(1)`. -/
abbrev Stage (k : ℕ) : Type := specialOrthogonalGroup (Fin (0 + 1 + k)) ℝ × Circle

/-- The rotation of an element. -/
def rotation (k : ℕ) : Stage k →* orthogonalGroup (Fin (0 + 1 + k)) ℝ :=
  (specialOrthogonalGroup.toOrthogonalGroup _).comp (MonoidHom.fst _ _)

theorem continuous_rotation (k : ℕ) : Continuous (rotation k) :=
  (SymmetryType.special _).continuous_ρ.comp continuous_fst

instance (k : ℕ) : IsTopologicalGroup (Stage k) :=
  have := (SymmetryType.special (0 + 1 + k)).isTopologicalGroup
  inferInstanceAs (IsTopologicalGroup (specialOrthogonalGroup (Fin (0 + 1 + k)) ℝ × Circle))

instance (k : ℕ) : CompactSpace (Stage k) :=
  have := (SymmetryType.special (0 + 1 + k)).compactSpace
  inferInstanceAs (CompactSpace (specialOrthogonalGroup (Fin (0 + 1 + k)) ℝ × Circle))

theorem exists_faithful (k : ℕ) : ∃ (N : ℕ) (f : Stage k →* GL (Fin N) ℂ),
    Continuous f ∧ Function.Injective f :=
  exists_faithful_prod (SymmetryType.special _).exists_faithful exists_faithful_circle

theorem exists_rotation_eq (k : ℕ) : ∀ A ∈ specialOrthogonalGroup (Fin (0 + 1 + k)) ℝ,
    ∃ h, (rotation k h : Matrix (Fin (0 + 1 + k)) (Fin (0 + 1 + k)) ℝ) = A :=
  fun A hA => ⟨(⟨A, hA⟩, 1), rfl⟩

/-- The group `SO(1) × U(1)` with its trivial homomorphism to `O(1)` is a symmetry type: in
dimension one there are no boosts. -/
theorem exists_symmetryType : ∃ S : SymmetryType (0 + 1) (Stage 0), S.ρ = rotation 0 := by
  obtain ⟨L, f, hf, hfi⟩ := exists_faithful 0
  obtain ⟨N, φ, hφ, hφi⟩ := MonoidHom.exists_faithful_orthogonalGroup f hf hfi
  have hη : lorentzForm (0 + 1) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [lorentzForm]
  have hP : Checks.LorentzianForm.IsTimeReversal φ (rotation 0) 1 :=
    ⟨fun k => ⟨k, by simp, by rw [hη, Matrix.one_mul, Matrix.mul_one]⟩,
      fun k => by simp [Commute.one_left], fun k _ => Commute.one_left _⟩
  have hJ : ∀ J : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ, Jᵀ = -J → J = 0 := fun J hJ =>
    Matrix.ext fun i j =>
      self_eq_neg.1 (Subsingleton.elim (α := Fin 1) i j ▸ congrFun (congrFun hJ i) i)
  exact ⟨{ isTopologicalGroup := inferInstance
           compactSpace := inferInstance
           exists_faithful := ⟨L, f, hf, hfi⟩
           ρ := rotation 0
           continuous_ρ := continuous_rotation 0
           specialOrthogonal_le := exists_rotation_eq 0
           exists_lorentzianRealForm := ⟨hP.lorentzianRealForm hφ hφi (continuous_rotation 0)
             fun J h => ⟨0, fun t => by
               rw [smul_zero, NormedSpace.exp_zero]
               exact Checks.AlgebraicHull.one_mem, (hJ J h).symm⟩⟩ }, rfl⟩

/-! ### The stabilization -/

section Stabilization

variable {S : SymmetryType (0 + 1) (Stage 0)} (hS : S.ρ = rotation 0)

/-- The groups `SO(k+1) × U(1)` with `(A, z) ↦ (diag(1, A), z)`. -/
def stabilization : S.Stabilization where
  group := Stage
  ρ := rotation
  equiv := .refl _
  incl k := (specialOrthogonalGroup.succEmbedding (0 + 1 + k)).prodMap (.id _)
  ρ_equiv h := by rw [hS]; rfl
  ρ_incl k h := rfl
  existsUnique_incl_eq k g A h := by
    obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := (Stabilization.special (0 + 1)).existsUnique_incl_eq k g.1 A h
    exact ⟨(x, g.2), ⟨Prod.ext hx rfl, hx'⟩, fun y hy =>
      Prod.ext (hu y.1 ⟨congrArg Prod.fst hy.1, hy.2⟩)
        (congrArg (fun p : Stage (k + 1) => p.2) hy.1)⟩
  isTopologicalGroup k := inferInstance
  compactSpace k := inferInstance
  exists_faithful := exists_faithful
  continuous_ρ := continuous_rotation
  specialOrthogonal_le := exists_rotation_eq
  continuous_equiv := continuous_id
  continuous_incl k := (specialOrthogonalGroup.continuous_succEmbedding _).prodMap continuous_id

/-- The internal symmetry of an element of `H₀`. -/
def lowerToCircle : (stabilization hS).lowerGroup 0 →* Circle :=
  ((MonoidHom.snd _ _).comp ((stabilization hS).extendedFst 0)).comp (Subgroup.subtype _)

theorem continuous_lowerToCircle : Continuous (lowerToCircle hS) := by
  change Continuous fun x : (stabilization hS).lowerGroup 0 => x.1.1.1.2
  fun_prop

/-- The element of `H₀` of an internal symmetry. -/
def circleToLower : Circle →* (stabilization hS).lowerGroup 0 where
  toFun z := ⟨⟨((1, z), 1, 1), (map_one ((rotation 3).comp (MonoidHom.inl _ _))).trans
    (map_one (signBlock _)).symm⟩, rfl, supportedBelow_one _⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Subtype.ext (Prod.ext (Prod.ext (mul_one _).symm rfl)
    (Prod.ext (mul_one _).symm (mul_one _).symm)))

theorem continuous_circleToLower : Continuous (circleToLower hS) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact (continuous_const.prodMk continuous_id).prodMk continuous_const

end Stabilization

end FurtherNotions.CircleSymmetry
