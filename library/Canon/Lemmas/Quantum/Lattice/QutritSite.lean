/-
One qutrit with the symmetry of clock and shift.
-/
import Canon.Analysis.CStarAlgebra.Representation
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.RepresentationTheory.ClockShift
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# One qutrit

The operators of one site with three levels form a quasi-local algebra. In the representation on
the three levels, which is irreducible and the GNS representation of the first basis vector, the
conjugations by the clock and shift matrices are implemented by these matrices, whose class has
order three: it tells a multiplier from its inverse.

## Main results

* `Quantum.Lattice.QutritSite.isQuasiLocalAlgebra`: the qutrit.
* `Quantum.Lattice.QutritSite.isIrreducibleRep`: its representation is irreducible.
* `Quantum.Lattice.QutritSite.clockShift_mul`: the phases of the unitaries.
-/

namespace Quantum.Lattice.QutritSite

/-- The operators of the qutrit. -/
abbrev Op : Type := VolumeOp (fun _ : Unit => 3) Finset.univ

/-- The operators of a set of sites inside those of the qutrit. -/
noncomputable def embed (X : Finset Unit) : VolumeOp (fun _ : Unit => 3) X →⋆ₐ[ℂ] Op :=
  includeHom (Finset.subset_univ X)

/-- Including the site in itself changes nothing. -/
theorem embed_univ (a : Op) : embed Finset.univ a = a := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [embed, includeHom_apply, opMatrix_includeOp, if_pos fun i hi => by simp at hi]

/-- The qutrit is a quasi-local algebra. -/
theorem isQuasiLocalAlgebra : IsQuasiLocalAlgebra (fun _ : Unit => 3) embed := by
  refine ⟨fun X a b h => ?_, fun {X Λ} h a => ?_, ?_⟩
  · refine opMatrix_injective (Matrix.ext fun u v => ?_)
    let e : (∀ _ : X, Fin 3) → ∀ _ : (Finset.univ : Finset Unit), Fin 3 := fun w x =>
      if hx : x.1 ∈ X then w ⟨x.1, hx⟩ else 0
    have he : ∀ w, (fun i : X => e w ⟨i.1, Finset.mem_univ _⟩) = w := fun w =>
      funext fun i => dif_pos i.2
    have h1 := congrFun (congrFun (congrArg opMatrix h) (e u)) (e v)
    rw [embed, includeHom_apply, includeHom_apply, opMatrix_includeOp, opMatrix_includeOp,
      if_pos fun i hi => by simp [e, hi], if_pos fun i hi => by simp [e, hi], he u, he v] at h1
    exact h1
  · refine opMatrix_injective (Matrix.ext fun u v => ?_)
    simp only [embed, includeHom_apply, opMatrix_includeOp]
    rw [← ite_and]
    refine if_congr ⟨fun hh i hi => ?_, fun hh => ⟨fun i hi => hh i fun hx => hi (h hx),
      fun j hj => hh ⟨j.1, Finset.mem_univ _⟩ hj⟩⟩ rfl rfl
    by_cases hy : (i : Unit) ∈ Λ
    · exact hh.2 ⟨i.1, hy⟩ hi
    · exact hh.1 i hy
  · exact Dense.mono (fun x _ => Set.mem_iUnion.2 ⟨Finset.univ, x, embed_univ x⟩) dense_univ

/-- The algebra of the site is everything. -/
theorem mem_regionAlgebra (x : Op) : x ∈ isQuasiLocalAlgebra.regionAlgebra Set.univ :=
  embed_univ x ▸ isQuasiLocalAlgebra.apply_mem_regionAlgebra (Set.subset_univ _) x

/-- The representation on the three levels. -/
noncomputable def rep : isQuasiLocalAlgebra.regionAlgebra Set.univ →⋆ₐ[ℂ] Op :=
  (isQuasiLocalAlgebra.regionAlgebra Set.univ).subtype

/-- The first basis vector. -/
noncomputable def vec : EuclideanSpace ℂ (∀ _ : (Finset.univ : Finset Unit), Fin 3) :=
  EuclideanSpace.single (fun _ => 0) 1

/-- Its functional. -/
noncomputable def state : Op →ₗ[ℂ] ℂ where
  toFun a := inner ℂ vec (a vec)
  map_add' a b := by rw [add_apply, inner_add_right]
  map_smul' r a := by rw [smul_apply, inner_smul_right]; rfl

/-- Every vector is the image of the first basis vector. -/
theorem cyclic (v : EuclideanSpace ℂ (∀ _ : (Finset.univ : Finset Unit), Fin 3)) :
    ∃ a : Op, a vec = v :=
  ⟨(innerSL ℂ vec).smulRight v, by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    simp [vec]⟩

/-- The representation is irreducible. -/
theorem isIrreducibleRep : rep.IsIrreducibleRep := by
  refine ⟨⟨0, vec, fun h => ?_⟩, fun T _ hT => or_iff_not_imp_left.2 fun hne =>
    Submodule.eq_top_iff'.2 fun y => ?_⟩
  · simpa [vec] using congrArg (fun v => v fun _ => (0 : Fin 3)) h
  obtain ⟨x, hx, hx0⟩ := T.exists_mem_ne_zero_of_ne_bot hne
  have key := hT ⟨(innerSL ℂ x).smulRight y, mem_regionAlgebra _⟩ x hx
  rw [rep, StarSubalgebra.coe_subtype, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply] at key
  exact (T.smul_mem_iff (by simpa using hx0)).1 key

/-- The clock and shift matrix of `g`. -/
noncomputable def matrix (g : Multiplicative (ZMod 3 × ZMod 3)) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨Representation.clockShiftMatrix 3 g, Representation.clockShiftMatrix_mem 3 g⟩

/-- The clock and shift unitary of the qutrit. -/
noncomputable def clockShift (g : Multiplicative (ZMod 3 × ZMod 3)) : unitary Op :=
  ⟨productOp fun _ : (Finset.univ : Finset Unit) =>
      (matrix g : Matrix (Fin 3) (Fin 3) ℂ), by
    have h := Unitary.mem_iff.1 (matrix g).2
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> rw [star_productOp, productOp_mul] <;>
      refine Eq.trans (congrArg productOp (funext fun _ => ?_)) productOp_one
    · exact h.1
    · exact h.2⟩

/-- The unitaries multiply up to the phases of clock and shift. -/
theorem clockShift_mul (g h : Multiplicative (ZMod 3 × ZMod 3)) :
    (clockShift g : Op) * clockShift h =
      (Representation.clockShiftPhase 3 g h : ℂ) • (clockShift (g * h) : Op) := by
  simp only [clockShift, productOp_mul]
  have hm : (matrix g : Matrix (Fin 3) (Fin 3) ℂ) * (matrix h : Matrix (Fin 3) (Fin 3) ℂ) =
      (Representation.clockShiftPhase 3 g h : ℂ) • (matrix (g * h) : Matrix (Fin 3) (Fin 3) ℂ) :=
    Representation.clockShiftMatrix_mul 3 g h
  rw [hm, productOp, productOp, ← map_smul]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  simp [Finset.prod_mul_distrib]

/-- The symmetry: conjugation by clock and shift. -/
noncomputable def symmetry (g : Multiplicative (ZMod 3 × ZMod 3)) : Op ≃⋆ₐ[ℂ] Op :=
  Unitary.conjStarAlgAut ℂ Op (clockShift g)

/-- It keeps the algebra of the site. -/
theorem symmetry_image (g : Multiplicative (ZMod 3 × ZMod 3)) :
    symmetry g '' (isQuasiLocalAlgebra.regionAlgebra Set.univ : Set Op) =
      (isQuasiLocalAlgebra.regionAlgebra Set.univ : Set Op) :=
  Set.Subset.antisymm (fun x _ => mem_regionAlgebra x)
    fun x _ => ⟨(symmetry g).symm x, mem_regionAlgebra _, (symmetry g).apply_symm_apply x⟩

/-- The representation turns it into the conjugation. -/
theorem rep_symmetry (g : Multiplicative (ZMod 3 × ZMod 3))
    (a b : isQuasiLocalAlgebra.regionAlgebra Set.univ) (hab : (b : Op) = symmetry g a) :
    rep b = (clockShift g : Op) * rep a * star (clockShift g : Op) :=
  hab.trans (Unitary.conjStarAlgAut_apply _ _)

end Quantum.Lattice.QutritSite
