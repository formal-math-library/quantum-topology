/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.OblomkovRozansky.Shift
import Canon.Lemmas.MatrixFactorization.CopyMap
import Canon.Lemmas.MatrixFactorization.FibrePush
import Canon.OblomkovRozansky.BorelProduct
import Canon.OblomkovRozansky.Convolution
import Canon.OblomkovRozansky.KnorrerReduction

/-!
# Kernels on the reduced space of three copies

A point of the reduced space `𝒳̄_3` is a point `(X, g₁₃, Y)` of `𝒳̄_2` with another matrix `g₁₂`.
The points `(X, 1, A₁, g₁₂, A₂, g₁₃, Y)` of `𝒳_3` with `X` upper triangular lie over it, with the
fibre `𝔫 × 𝔫`.  A factorization on `𝒳_3` is restricted to these points and pushed forward to `𝒳̄_3`.
For the kernel of a convolution this is the kernel of the convolution on the reduced space.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `FurtherTheory.IsTripleProjection`: the projections `π̄₁₃ : 𝒳̄_3 → 𝒳̄_2`.
* `FurtherTheory.reducedKernel`: the kernel of a factorization on `𝒳_3`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

variable {n : ℕ} {T : BorelSpace Unit unitFunctions n 3}

/-- A projection to the reduced space is a map `π̄₁₃ : 𝒳̄_3 → 𝒳̄_2` if it forgets the second copy of
`B` and its fibre is `G` with the coordinate `g₁₂`, on which the first two copies act. -/
structure IsTripleProjection (Q : T.Projection (reducedSpace n))
    (g₁₂ : Q.fibre.Point ≃ GL (Fin n) ℂ) : Prop where
  copy_eq : Q.copy = 1
  smul (h : EquivGroup Unit n 3) (y : Q.fibre.Point) :
    g₁₂ (h • y) = (h.2.1 0 : GL (Fin n) ℂ) * g₁₂ y * (h.2.1 1 : GL (Fin n) ℂ)⁻¹
  regular (a : GL (Fin n) ℂ → ℂ) :
    a ∈ regularFunctions (Fin n) ℂ ↔ (fun y => a (g₁₂ y)) ∈ Q.fibre.ring

variable {Q : T.Projection (reducedSpace n)} {g₁₂ : Q.fibre.Point ≃ GL (Fin n) ℂ}

/-- The space `𝔫` with the action of the first copy of `B`. -/
abbrev firstUpper (n : ℕ) : BorelSpace Unit unitFunctions n 3 :=
  (sliceFibre n).withCopies Fin.castSuccOrderEmb

/-- The space `𝔫` with the action of the second copy of `B`. -/
abbrev secondUpper (n : ℕ) : BorelSpace Unit unitFunctions n 3 :=
  (sliceFibre n).withCopies (Fin.succOrderEmb 2)

/-- The first copy of `B` as a part of `G`. -/
def firstCopy (n : ℕ) : EquivGroup Unit n 3 →* GL (Fin n) ℂ where
  toFun h := h.2.1 0
  map_one' := rfl
  map_mul' _ _ := rfl

theorem comp_firstCopy_mem {a : GL (Fin n) ℂ → ℂ} (ha : a ∈ regularFunctions (Fin n) ℂ) :
    (fun h => a (firstCopy n h)) ∈ equivGroupRing unitFunctions n 3 :=
  mem_equivGroupRing_comp_restrictHom Fin.castSuccOrderEmb (comp_sliceHom_mem (a := fun h => a h.1)
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))))

/-- The point `(X, 1, A₁, g₁₂, A₂, g₁₃, Y)` of `𝒳_3`. -/
def triplePoint (r : ReducedPoint n) (g : GL (Fin n) ℂ) (A₁ A₂ : strictUpper n) :
    ConfigPoint n 3 where
  X := r.X
  g := ![1, g, r.g]
  Y := ![A₁.1, A₂.1, r.Y]
  Y_strict k i j h := by
    fin_cases k
    exacts [A₁.2 i j h, A₂.2 i j h, r.strictlyUpper i j h]

theorem comp_triplePoint_mem {Z : Type*} {S : Subalgebra ℂ (Z → ℂ)} {r : Z → ReducedPoint n}
    {g : Z → GL (Fin n) ℂ} {A₁ A₂ : Z → strictUpper n}
    (hr : ∀ a ∈ reducedRing n, (fun z => a (r z)) ∈ S)
    (hg : ∀ a ∈ regularFunctions (Fin n) ℂ, (fun z => a (g z)) ∈ S)
    (h₁ : ∀ a ∈ strictRing n, (fun z => a (A₁ z)) ∈ S)
    (h₂ : ∀ a ∈ strictRing n, (fun z => a (A₂ z)) ∈ S) {a : ConfigPoint n 3 → ℂ}
    (ha : a ∈ configRing n 3) : (fun z => a (triplePoint (r z) (g z) (A₁ z) (A₂ z))) ∈ S := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
    · exact hr _ (X_mem_reducedRing p.1 p.2)
    · fin_cases k
      · exact S.algebraMap_mem ((1 : GL (Fin n) ℂ).val i j)
      · exact hg _ (Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩))
      · exact hr _ (g_mem_reducedRing i j)
    · fin_cases k
      · exact S.algebraMap_mem (((1 : GL (Fin n) ℂ).val).det)⁻¹
      · exact hg _ (Algebra.subset_adjoin (Or.inr rfl))
      · exact hr _ detInv_mem_reducedRing
    · fin_cases k
      · exact h₁ _ (entry_mem_strictRing i j)
      · exact h₂ _ (entry_mem_strictRing i j)
      · exact hr _ (Y_mem_reducedRing i j)
  | algebraMap c => exact S.algebraMap_mem c
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | mul x y _ _ hx hy => exact S.mul_mem hx hy

/-- The slice of `𝒳_3`: the points `(X, 1, A₁, g₁₂, A₂, g₁₃, Y)` over the points of `𝒳̄_3`. -/
def tripleSlice (hQ : IsTripleProjection Q g₁₂) :
    CopyMap ((T.prod (secondUpper n)).prod (firstUpper n)) (configurationSpace n 3) where
  toFun p := triplePoint (Q.equiv p.1.1).1 (g₁₂ (Q.equiv p.1.1).2) p.2 p.1.2
  copies := id
  groupPart := firstCopy n
  groupPart_regular _ := comp_firstCopy_mem
  regular a ha := comp_triplePoint_mem (Z := (T.Point × strictUpper n) × strictUpper n)
    (r := fun p => (Q.equiv p.1.1).1) (g := fun p => g₁₂ (Q.equiv p.1.1).2) (A₁ := fun p => p.2)
    (A₂ := fun p => p.1.2)
    (fun a ha => fst_mem_prodRing (fst_mem_prodRing (Q.mem_ring_of_mem_prodRing
      (fst_mem_prodRing ha))))
    (fun a ha => fst_mem_prodRing (fst_mem_prodRing (Q.mem_ring_of_mem_prodRing
      (snd_mem_prodRing ((hQ.regular a).1 ha)))))
    (fun a ha => snd_mem_prodRing ha) (fun a ha => fst_mem_prodRing (snd_mem_prodRing ha)) ha
  map_smul h p := by
    have e : Q.equiv (h • p.1.1) = (restrictHom Unit n (Fin.succAboveOrderEmb 1) h •
        (Q.equiv p.1.1).1, h • (Q.equiv p.1.1).2) := by rw [Q.equiv_smul, hQ.copy_eq]
    show triplePoint (Q.equiv (h • p.1.1)).1 (g₁₂ (Q.equiv (h • p.1.1)).2) (h • p.2) (h • p.1.2) = _
    rw [e]
    refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_)
    · fin_cases k
      · show (1 : GL (Fin n) ℂ) = (h.2.1 0 : GL (Fin n) ℂ) * 1 * (h.2.1 0 : GL (Fin n) ℂ)⁻¹
        simp
      · exact hQ.smul h _
      · rfl
    · fin_cases k <;> rfl

/-- A vector extends to a regular map on `𝒳_3` that is fixed by `G` and constant on the slice. -/
theorem exists_fixed_triplePoint {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) W}
    (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (w : W) :
    ∃ f ∈ regularMaps (configurationSpace n 3).ring W,
      (∀ g : GL (Fin n) ℂ, (configurationSpace n 3).mapRep ρ (g, 1, 1) f = f) ∧
        ∀ r g A₁ A₂, f (triplePoint r g A₁ A₂) = w := by
  obtain ⟨f, hf, hfix, h⟩ := exists_lift_slicePoint (ρ := ρ.comp (extendHom _ n 2))
    (fun w => comp_mem_regularMaps _ (fun _ => mem_equivGroupRing_comp_extendHom 2) (hρ w))
    (⟨fun _ => w, const_mem_regularMaps w⟩ : fibreMaps n W)
  have e (g : GL (Fin n) ℂ) : extendHom _ n 2 (groupIncl g) = (g, 1, 1) :=
    Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl)
  refine ⟨fun z => f ((proj12 n).toFun z), comp_mem_regularMaps _ (proj12 n).regular hf,
    fun g => funext fun z => ?_, fun r g A₁ A₂ => ?_⟩
  · refine Eq.trans ?_ (congrFun (hfix g) ((proj12 n).toFun z))
    rw [mapRep_apply, mapRep_apply, (proj12 n).map_smul, MonoidHom.comp_apply, e]
    rfl
  · refine Eq.trans (congrArg f ?_) (h (.mk r.X g A₂.1 r.upper A₂.2) A₁)
    exact ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
      (funext fun k => by fin_cases k <;> rfl)

/-- The character of the normal bundle of the slice, of the first copy of `B`. -/
def tripleCharacter (n : ℕ) : EquivGroup Unit n 3 →* ℂˣ :=
  (topCharacter n).toHomUnits.comp (restrictHom Unit n (Fin.succAboveOrderEmb 1))

theorem tripleCharacter_mem :
    (fun h => (tripleCharacter n h : ℂ)) ∈ equivGroupRing unitFunctions n 3 :=
  mem_equivGroupRing_comp_restrictHom (Fin.succAboveOrderEmb 1) topCharacter_mem

variable (K : MixedFactorization (configurationSpace n 3)
  fun z => potential n ((proj13 n).toMorphism.toFun z))

/-- The potential of the kernels on `𝒳̄_3`. -/
abbrev kernelPotential (Q : T.Projection (reducedSpace n)) (z : T.Point) : ℂ :=
  -reducedPotential n (Q.toMorphism.toFun z)

/-- On the slice the potential of `π₁₃` is minus the reduced potential. -/
theorem potential_tripleSlice (hQ : IsTripleProjection Q g₁₂)
    (p : ((T.prod (secondUpper n)).prod (firstUpper n)).Point) :
    potential n ((proj13 n).toMorphism.toFun ((tripleSlice hQ).toFun p)) =
      kernelPotential Q p.1.1 := by
  refine Eq.trans (congrArg (potential n) ?_) (potential_slicePoint (Q.equiv p.1.1).1 p.2)
  exact ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
    (funext fun k => by fin_cases k <;> rfl)

/-- The restriction of a factorization on `𝒳_3` to the slice, twisted by the determinant of the
normal bundle. -/
def tripleRestriction (hQ : IsTripleProjection Q g₁₂) :
    MixedFactorization ((T.prod (secondUpper n)).prod (firstUpper n))
      fun p => kernelPotential Q p.1.1 :=
  EquivariantFactorization.ofPotentialEqObj (potential_tripleSlice hQ)
    ((characterTwist (tripleCharacter n) tripleCharacter_mem).obj
      ((shiftParity (Module.finrank ℂ (strictUpper n))).obj
        ((tripleSlice hQ).pullbackObj K fun w => by
          obtain ⟨f, hf, hfix, h⟩ := exists_fixed_triplePoint K.rational w
          exact ⟨f, hf, fun r t => hfix _, fun p => h _ _ _ _⟩)))

theorem rep_tripleRestriction (hQ : IsTripleProjection Q g₁₂) (h : EquivGroup Unit n 3)
    (w : K.carrier) : (tripleRestriction K hQ).rep h w =
      topCharacter n (restrictHom Unit n (Fin.succAboveOrderEmb 1) h) •
        K.rep ((tripleSlice hQ).groupHom h) w :=
  rfl

/-- The push-forward of the restriction along the map that forgets `A₁`. -/
def firstPush (hQ : IsTripleProjection Q g₁₂) :
    MixedFactorization (T.prod (secondUpper n)) fun p => kernelPotential Q p.1 :=
  fibrePush (φ := fun p : (T.prod (secondUpper n)).Point => kernelPotential Q p.1)
    (tripleRestriction K hQ)

/-- The kernel on `𝒳̄_3` of a factorization on `𝒳_3`: the push-forward of its restriction to the
slice. -/
def reducedKernel (hQ : IsTripleProjection Q g₁₂) : MixedFactorization T (kernelPotential Q) :=
  fibrePush (φ := kernelPotential Q) (firstPush K hQ)

/-- A form with values in the kernel, as a form on the slice. -/
def sliceValues (hQ : IsTripleProjection Q g₁₂)
    (f : Finset (Root n 3) → T.Point → (reducedKernel K hQ).carrier) :
    Finset (Root n 3) → ((T.prod (secondUpper n)).prod (firstUpper n)).Point →
      (tripleRestriction K hQ).carrier :=
  fibreForm (φ := fun p : (T.prod (secondUpper n)).Point => kernelPotential Q p.1)
    (tripleRestriction K hQ) (fibreForm (φ := kernelPotential Q) (firstPush K hQ) f)

variable {K} {hQ : IsTripleProjection Q g₁₂}
  {f f' : Finset (Root n 3) → T.Point → (reducedKernel K hQ).carrier}

theorem sliceValues_injective (h : sliceValues K hQ f = sliceValues K hQ f') : f = f' :=
  fibreForm_injective (φ := kernelPotential Q) (firstPush K hQ)
    (fibreForm_injective (φ := fun p : (T.prod (secondUpper n)).Point => kernelPotential Q p.1)
      (tripleRestriction K hQ) h)

/-- The total operators of the kernel and of the restriction correspond. -/
theorem sliceValues_total (hf : f ∈ T.cochains (reducedKernel K hQ).carrier) :
    sliceValues K hQ ((reducedKernel K hQ).total f) =
      (tripleRestriction K hQ).total (sliceValues K hQ f) :=
  (congrArg (fibreForm (φ := fun p : (T.prod (secondUpper n)).Point => kernelPotential Q p.1)
      (tripleRestriction K hQ))
    (fibreForm_total (φ := kernelPotential Q) (firstPush K hQ) hf)).trans
    (fibreForm_total (φ := fun p : (T.prod (secondUpper n)).Point => kernelPotential Q p.1)
      (tripleRestriction K hQ) (fibreForm_mem (φ := kernelPotential Q) (firstPush K hQ) hf))

end FurtherTheory
