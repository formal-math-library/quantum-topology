import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology

/-!
# Animated algebras that are complete along functions

A module `M` is derived complete along a function `f` when series in the powers of `f` have unique
compatible sums in `M`: for every sequence `b` there is exactly one sequence `c` whose terms are
`b n + f c (n + 1)`, so that `c n` stands for the sum of the `f ^ i b (n + i)`.  An animated algebra
is complete along a set of functions when all its homotopy groups are complete along each of them.

## Main definitions

* `SatakeTheory.SumsPowers f M`: the module `M` is complete along `f`;
* `SatakeTheory.IsCompleteAlong A t`: the animated algebra `A` is complete along `t`;
* `SatakeTheory.SumsCycles R a n`: the homology of degree `n` of a dg algebra is complete along `a`.

## Main results

* `SatakeTheory.isCompleteAlong_toAnimated`: completeness read on the homology of a dg algebra.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry CommDGAlgCat

noncomputable section

namespace SatakeTheory

/-- Series in the powers of `f` have unique compatible sums in `M`. -/
def SumsPowers {R : Type*} (f : R) (M : Type*) [AddCommGroup M] [SMul R M] : Prop :=
  ∀ b : ℕ → M, ∃! c : ℕ → M, ∀ n, c n = b n + f • c (n + 1)

variable {k : Type u} [CommRing k]

/-- An animated algebra is complete along functions when its homotopy groups are complete along
each of them. -/
def IsCompleteAlong (A : (animatedAlgebras k) _⦋0⦌)
    (t : Set ((animatedAlgebras.piZeroChain A).obj 0)) : Prop :=
  ∀ f ∈ t, ∀ n, SumsPowers f (animatedAlgebras.homotopyGroup n A 0)

/-- Completeness along a family of functions. -/
theorem isCompleteAlong_range_iff {ι : Type*} {A : (animatedAlgebras k) _⦋0⦌}
    (f : ι → (animatedAlgebras.piZeroChain A).obj 0) :
    IsCompleteAlong A (Set.range f) ↔
      ∀ i n, SumsPowers (f i) (animatedAlgebras.homotopyGroup n A 0) :=
  Set.forall_mem_range

/-- Series in the powers of a cycle of degree zero have unique compatible sums in the homology of
degree `n` of a dg algebra. -/
structure SumsCycles (R : CommDGAlgCat.{u} k) (a : zeroCycles R) (n : ℤ) : Prop where
  exists_sum (b : ℕ → homogeneousCycles R n) : ∃ c : ℕ → homogeneousCycles R n, ∀ m,
    (c m).1 - ((b m).1 + (c (m + 1)).1 * a.1) ∈ homogeneousBoundaries R n
  mem_boundaries (c : ℕ → homogeneousCycles R n)
    (h : ∀ m, (c m).1 - (c (m + 1)).1 * a.1 ∈ homogeneousBoundaries R n) (m : ℕ) :
    (c m).1 ∈ homogeneousBoundaries R n

section Homology

variable (σ : (DGAlgebra k) _⦋0⦌) (a : zeroCycles (simplexAlgebra σ 0).1)

/-- A cycle of degree zero acts on homotopy groups through its component. -/
theorem piZeroClass_smul_homotopyClass (n : ℕ)
    (c : homogeneousCycles (simplexAlgebra σ 0).1 (n : ℤ)) :
    piZeroClass σ 0 a • homotopyClass σ 0 n c =
      homotopyClass σ 0 n ⟨c.1 * a.1, mul_zeroCycle_mem_cycles c.2 a⟩ := by
  refine Subtype.ext ?_
  show ((animatedAlgebras.sphereConstants n ((toAnimated k).app (op ⦋0⦌) σ)).app 0).hom
    (piZeroClass σ 0 a) * sphereClass σ 0 n (sphereCycle 0 c) = sphereClass σ 0 n (sphereCycle 0 _)
  rw [sphereConstants_piZeroClass, ← map_mul, mul_comm, sphereCycle_mul]

variable [Algebra ℚ k]

/-- Completeness of the homology groups is that of the homotopy groups. -/
theorem SumsCycles.sumsPowers {n : ℕ} (h : SumsCycles (simplexAlgebra σ 0).1 a (n : ℤ)) :
    SumsPowers (piZeroClass σ 0 a)
      (animatedAlgebras.homotopyGroup n ((toAnimated k).app (op ⦋0⦌) σ) 0) := fun b => by
  have key (x y z : homogeneousCycles (simplexAlgebra σ 0).1 (n : ℤ)) :
      homotopyClass σ 0 n x = homotopyClass σ 0 n y +
        piZeroClass σ 0 a • homotopyClass σ 0 n z ↔
      x.1 - (y.1 + z.1 * a.1) ∈ homogeneousBoundaries (simplexAlgebra σ 0).1 (n : ℤ) := by
    rw [piZeroClass_smul_homotopyClass, ← map_add, ← sub_eq_zero, ← map_sub,
      homotopyClass_eq_zero_iff]
    rfl
  choose b' hb' using fun m => surjective_homotopyClass σ 0 n (b m)
  obtain ⟨c, hc⟩ := h.exists_sum b'
  refine ⟨fun m => homotopyClass σ 0 n (c m), fun m => ?_, fun c' hc' => funext fun m => ?_⟩
  · rw [← hb']
    exact (key _ _ _).2 (hc m)
  · choose e he using fun m => surjective_homotopyClass σ 0 n (c' m)
    rw [← he m, ← sub_eq_zero, ← map_sub, homotopyClass_eq_zero_iff]
    refine h.mem_boundaries (fun m => e m - c m) (fun m => ?_) m
    have h₁ := hc' m
    rw [← he m, ← hb' m, ← he (m + 1)] at h₁
    have h₂ := sub_mem ((key _ _ _).1 h₁) (hc m)
    have e : (e m).1 - ((b' m).1 + (e (m + 1)).1 * a.1) - ((c m).1 - ((b' m).1 +
        (c (m + 1)).1 * a.1)) = (e m - c m).1 - (e (m + 1) - c (m + 1)).1 * a.1 := by
      simp only [AddSubgroupClass.coe_sub, sub_mul]
      abel
    exact e ▸ h₂

/-- The animated algebra of a dg algebra is complete along the components of cycles along which
the homology is complete. -/
theorem isCompleteAlong_toAnimated {ι : Type*} (a : ι → zeroCycles (simplexAlgebra σ 0).1)
    (h : ∀ i, ∀ n : ℕ, SumsCycles (simplexAlgebra σ 0).1 (a i) (n : ℤ)) :
    IsCompleteAlong ((toAnimated k).app (op ⦋0⦌) σ) (Set.range fun i => piZeroClass σ 0 (a i)) :=
  (isCompleteAlong_range_iff _).2 fun i _ => (h i _).sumsPowers

end Homology

end SatakeTheory

end
