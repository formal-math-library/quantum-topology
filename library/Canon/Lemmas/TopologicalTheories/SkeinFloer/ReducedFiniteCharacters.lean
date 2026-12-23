/-
Representation varieties with finite reduced character scheme.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FiniteReducedPoints
import Canon.Lemmas.TopologicalTheories.SkeinFloer.InfinitesimalRigidity
import Canon.Lemmas.TopologicalTheories.SkeinFloer.PerfectGroup
import Canon.Lemmas.CharacterVariety.CharRingTraces
import Canon.Lemmas.CharacterVariety.Helling
import Canon.Lemmas.CharacterVariety.TraceCoordinatePoints
import Mathlib.Algebra.DualNumber

/-!
# Finite reduced character schemes

The points of the character scheme are the characters. If there are finitely many of them and the
coordinate ring is reduced, that ring has no point with a tangent vector, so the traces of a
first-order deformation of a representation are constant; for an irreducible representation the
deformation is then a conjugation, and the trivial representation of a perfect group has no
deformation at all.

## Main results

* `FarTopology.SkeinFloer.exists_charPoint_eq`
* `FarTopology.SkeinFloer.eq_algebraMap_fst_of_finite_of_isReduced`
* `FarTopology.SkeinFloer.existsUnique_deformation_eq_commutator`
* `FarTopology.SkeinFloer.deformation_one_eq_zero`
-/

open Matrix CharacterVariety TrivSqZeroExt

namespace FarTopology.SkeinFloer

variable {G : Type*} [Group G]

/-- The point of the character scheme under a representation: evaluation of the invariant
functions at it. -/
noncomputable def charPoint (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) : CharRing ℂ G →ₐ[ℂ] ℂ :=
  (RepRing.liftHom ρ).comp (CharRing ℂ G).val

/-- The value of the point under a representation at a universal trace is the trace of the
representation. -/
theorem charPoint_tr (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (g : G) :
    charPoint ρ (CharRing.tr ℂ G g) = character ρ g :=
  RepRing.liftHom_trace_univMatrix ρ g

/-- Two representations lie over the same point of the character scheme if and only if they
have the same character. -/
theorem charPoint_eq_iff (ρ η : G →* SpecialLinearGroup (Fin 2) ℂ) :
    charPoint ρ = charPoint η ↔ character ρ = character η := by
  refine ⟨fun h => funext fun g => by rw [← charPoint_tr, h, charPoint_tr], fun h => ?_⟩
  refine AlgHom.ext_of_adjoin_eq_top (CharRing.adjoin_range_tr ℂ G) ?_
  rintro _ ⟨g, rfl⟩
  rw [charPoint_tr, charPoint_tr, h]

/-- Every closed point of the character scheme lies under a representation. -/
theorem exists_charPoint_eq (χ : CharRing ℂ G →ₐ[ℂ] ℂ) :
    ∃ ρ : G →* SpecialLinearGroup (Fin 2) ℂ, charPoint ρ = χ := by
  obtain ⟨ρ, hρ⟩ := exists_rep_of_traceIdentity (fun g => χ (CharRing.tr ℂ G g))
    (by rw [CharRing.tr_one, map_ofNat])
    (fun g h => by rw [← map_add, ← map_mul, CharRing.tr_mul_tr])
  refine ⟨ρ, AlgHom.ext_of_adjoin_eq_top (CharRing.adjoin_range_tr ℂ G) ?_⟩
  rintro _ ⟨g, rfl⟩
  rw [charPoint_tr]
  exact hρ g

/-- The conjugacy orbit of a representation. -/
def conjOrbit (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    Set (G →* SpecialLinearGroup (Fin 2) ℂ) :=
  Set.range fun A => conjRep A ρ

/-- **A finite reduced character scheme has no tangent vectors.** Every point of it with values
in the dual numbers is constant. -/
theorem eq_algebraMap_fst_of_finite_of_isReduced [Group.FG G]
    [IsReduced (CharRing ℂ G)] [Finite (CharRing ℂ G →ₐ[ℂ] ℂ)]
    (φ : CharRing ℂ G →ₐ[ℂ] DualNumber ℂ) (x : CharRing ℂ G) :
    φ x = algebraMap ℂ (DualNumber ℂ) (φ x).fst :=
  algHom_eq_algebraMap_of_isReduced (fstHom ℂ ℂ ℂ)
    (fun b hb => ⟨2, by
      have hb' : b.fst = 0 := hb
      ext <;> simp [pow_two, hb']⟩) φ x

variable {ρ : G →* SpecialLinearGroup (Fin 2) ℂ}
  {σ : G →* SpecialLinearGroup (Fin 2) (DualNumber ℂ)}

/-- The derivative of a first-order deformation obeys the product rule along the
representation. -/
theorem map_snd_mul (hσ : ∀ g, (σ g).1.map fst = (ρ g).1) (g h : G) :
    (σ (g * h)).1.map snd = (σ g).1.map snd * (ρ h).1 + (ρ g).1 * (σ h).1.map snd := by
  ext i j
  simp only [map_mul, SpecialLinearGroup.coe_mul, ← hσ, Matrix.map_apply, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_two, snd_add, DualNumber.snd_mul]
  ring

/-- Over a finite reduced character scheme the traces of a first-order deformation are
constant. -/
theorem trace_map_snd_eq_zero [Group.FG G] [IsReduced (CharRing ℂ G)]
    [Finite (CharRing ℂ G →ₐ[ℂ] ℂ)] (g : G) : ((σ g).1.map snd).trace = 0 := by
  have h := congrArg snd (eq_algebraMap_fst_of_finite_of_isReduced
    ((RepRing.liftHom σ).comp (CharRing ℂ G).val) (CharRing.tr ℂ G g))
  simp only [AlgHom.comp_apply, algebraMap_eq_inl, snd_inl] at h
  change (RepRing.liftHom (k := ℂ) σ (RepRing.univMatrix ℂ G g).trace).snd = 0 at h
  rw [RepRing.liftHom_trace_univMatrix, Matrix.trace_fin_two, snd_add] at h
  simpa [Matrix.trace_fin_two] using h

/-- **Rigidity.** Over a finite reduced character scheme every first-order deformation of a
representation without common eigenvector is the first-order conjugation by exactly one
traceless matrix. -/
theorem existsUnique_deformation_eq_commutator [Group.FG G] [IsReduced (CharRing ℂ G)]
    [Finite (CharRing ℂ G →ₐ[ℂ] ℂ)]
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v)
    (hσ : ∀ g, (σ g).1.map fst = (ρ g).1) :
    ∃! A : Matrix (Fin 2) (Fin 2) ℂ,
      A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ g).1 - (ρ g).1 * A := by
  obtain ⟨A, hA, hD⟩ := exists_commutator_eq_of_forall_trace_eq_zero hρ (map_snd_mul hσ)
    trace_map_snd_eq_zero
  exact ⟨A, ⟨hA, hD⟩, fun B hB =>
    eq_of_forall_commutator_eq hρ hB.1 hA fun g => (hB.2 g).symm.trans (hD g)⟩

/-- The trivial representation of a perfect group has no first-order deformation. -/
theorem deformation_one_eq_zero [Group.IsPerfect G]
    (hσ : ∀ g, (σ g).1.map fst = (1 : Matrix (Fin 2) (Fin 2) ℂ)) (g : G) :
    (σ g).1.map snd = 0 :=
  eq_zero_of_map_mul_eq_add (f := fun g => (σ g).1.map snd)
    (fun g h => by
      simpa using map_snd_mul (ρ := (1 : G →* SpecialLinearGroup (Fin 2) ℂ))
        (fun k => by simpa using hσ k) g h) g

end FarTopology.SkeinFloer
