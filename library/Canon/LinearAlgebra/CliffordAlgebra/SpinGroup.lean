import Canon.LinearAlgebra.CliffordAlgebra.PinGroup

/-!
# The spin group of a real inner product space

The pin group `Pin(V)` of a real inner product space `V` lies in the group of units of the
Clifford algebra `Cl(V)`, which is graded by `ℤ/2`. The spin group `Spin(V)` consists of the
elements of `Pin(V)` that lie in the even part of `Cl(V)`.

## Main definitions

* `InnerProductSpace.spinGroup`: the spin group `Spin(V)`.
-/

namespace InnerProductSpace

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inverse of an even unit of `Cl(V)` is even. -/
theorem inv_mem_evenOdd_zero (x : (Clifford V)ˣ)
    (hx : (x : Clifford V) ∈ CliffordAlgebra.evenOdd (cliffordForm V) 0) :
    ((x⁻¹ : (Clifford V)ˣ) : Clifford V) ∈ CliffordAlgebra.evenOdd (cliffordForm V) 0 := by
  obtain ⟨y₀, hy₀, y₁, hy₁, hy⟩ := Submodule.mem_sup.1
    ((CliffordAlgebra.evenOdd_isCompl (cliffordForm V)).sup_eq_top ▸ Submodule.mem_top :
      ((x⁻¹ : (Clifford V)ˣ) : Clifford V) ∈
        CliffordAlgebra.evenOdd (cliffordForm V) 0 ⊔ CliffordAlgebra.evenOdd (cliffordForm V) 1)
  have h1 : (x : Clifford V) * y₁ ∈ CliffordAlgebra.evenOdd (cliffordForm V) 1 :=
    zero_add (1 : ZMod 2) ▸ SetLike.mul_mem_graded hx hy₁
  have h0 : (x : Clifford V) * y₁ ∈ CliffordAlgebra.evenOdd (cliffordForm V) 0 := by
    have h : (x : Clifford V) * y₁ = 1 - x * y₀ := by
      rw [eq_sub_iff_add_eq', ← mul_add, hy, Units.mul_inv]
    rw [h]
    exact Submodule.sub_mem _ (SetLike.one_mem_graded _)
      (zero_add (0 : ZMod 2) ▸ SetLike.mul_mem_graded hx hy₀)
  have hz : (x : Clifford V) * y₁ = 0 :=
    Submodule.disjoint_def.1 (CliffordAlgebra.evenOdd_isCompl (cliffordForm V)).disjoint _ h0 h1
  have hy1 : y₁ = 0 := by
    rw [← Units.inv_mul_cancel_left x y₁, hz, mul_zero]
  rw [← hy, hy1, add_zero]
  exact hy₀

/-- The spin group `Spin(V)` of a real inner product space `V`: the subgroup of the group of
units of the Clifford algebra `Cl(V)`, in which `v * v = -‖v‖²`, formed by the elements of the
pin group `Pin(V)` that lie in the even part `Cl(V)^ev` of the Clifford algebra, the span of the
products of an even number of vectors.

See more: schwede-global-homotopy-theory p.156
See more: lurie-elliptic-survey p.36
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.227.
See more: Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766, Definition 1.3.5; Definition 1.2.1;
Schwede, Global homotopy theory, arXiv:1802.09382
Convention: `V` may have infinite dimension, which the sources do not consider. -/
noncomputable def spinGroup : Subgroup (Clifford V)ˣ where
  carrier := {x | x ∈ pinGroup V ∧
    (x : Clifford V) ∈ CliffordAlgebra.evenOdd (cliffordForm V) 0}
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1,
    zero_add (0 : ZMod 2) ▸ SetLike.mul_mem_graded ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, SetLike.one_mem_graded _⟩
  inv_mem' := fun ha => ⟨inv_mem ha.1, inv_mem_evenOdd_zero V _ ha.2⟩

end InnerProductSpace
