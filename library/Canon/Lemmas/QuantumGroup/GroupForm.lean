/-
The form and the roots of a reductive group as data of its h-adic quantum group.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.ClassicalLimit

/-!
# The data of the quantum group of a reductive group

Let `G` be a reductive group, `T` a maximal torus, `κ` a nondegenerate invariant symmetric form on
the Lie algebra of `G` and `α` a base of the roots.  The form that `κ` induces on the weights is a
Cartan form for `α`, the simple roots lie in the character lattice of `T`, and the coroots of the
form are those of `G`.

## Main results

* `LinearAlgebraicGroup.IsMaximalTorus.isCartanForm_dualForm`: the induced form is a Cartan form.
* `LinearAlgebraicGroup.IsMaximalTorus.root_mem`: the simple roots are characters.
* `LinearAlgebraicGroup.IsMaximalTorus.isGroupData`: the data are those of the group.
-/

open LinearAlgebraicGroup QuantumGroup Lie.SplitReductive

noncomputable section

namespace LinearAlgebraicGroup.IsMaximalTorus

variable {n : Type} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι]
  {G T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)}

/-- **An invariant form of a reductive group induces a Cartan form on the weights.** -/
theorem isCartanForm_dualForm (hT : IsMaximalTorus G T) (hG : IsReductive G)
    (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : (lieSubalgebra G T).IsRootBase α) :
    IsCartanForm ((lieSubalgebra G T).dualForm κ) α := by
  have S := hT.isDatum hG hκ hsymm hinv
  obtain ⟨C⟩ := nonempty_chevalley S hα
  exact
    { isSymm := ⟨S.dualForm_comm⟩
      linearIndependent := hα.2.2.1
      root_self_ne_zero := C.length_ne_zero
      exists_coroot := fun i => exists_coroot_of_finiteDimensional _ (C.length_ne_zero i)
      cartan_nonpos := fun i j hij => ⟨(-C.cartan i j).toNat, by
        have h := C.apply_h_eq i (α j)
        rw [C.apply_h, eq_div_iff (C.length_ne_zero i), S.dualForm_comm (α j) (α i)] at h
        have e : ((-C.cartan i j).toNat : ℂ) = -(C.cartan i j : ℂ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.2 (C.cartan_nonpos hij)),
            Int.cast_neg]
        rw [← h, mul_div_cancel_right₀ _ (C.length_ne_zero i), e, neg_neg]⟩ }

/-- The simple roots of a reductive group are characters of the maximal torus. -/
theorem root_mem (hT : IsMaximalTorus G T) (hα : (lieSubalgebra G T).IsRootBase α) (i : ι) :
    α i ∈ characterLattice G T := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  obtain ⟨-, e, -, he0, he⟩ := hα.2.1 i
  exact root_mem_characterLattice hP hT.1.1 (mem_rootVectors.2 he) he0

/-- **The data of the quantum group are those of the group.** For Chevalley generators `e`, `f` of
a connected reductive group the coroots `⁅e i, f i⁆` are those of the form induced by any
invariant form. -/
theorem isGroupData [DecidableEq ι] (hT : IsMaximalTorus G T) (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hκ : κ.Nondegenerate)
    (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G)) {e f : ι → lieAlgebra G}
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f) :
    HadicWeightRep.IsGroupData G T ((lieSubalgebra G T).dualForm κ) α e f := by
  have := hT.isCartanForm_dualForm hG hκ hsymm hinv hef.1
  obtain ⟨C, rfl, rfl⟩ := DefectTQFT.FockRosly.exists_chevalley_of_isChevalleyGenerators
    (hT.isDatum hG hκ hsymm hinv) hef.1 hef
  exact DefectTQFT.FockRosly.isGroupData_chevalley C hG hconn hT

end LinearAlgebraicGroup.IsMaximalTorus
