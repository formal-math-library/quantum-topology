import Canon.MatrixFactorization.Equivariant.Category

/-!
# The plane with a weight on the second coordinate

The space of the factorizations of `x y`, as in the tests of the unit and of the crossings.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky.PlaneSpace

/-- The plane, on which `μ` scales the second coordinate by `μ²`. -/
def plane : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0 where
  Point := ℂ × ℂ
  action :=
    { smul := fun h z => (z.1, (h.2.2.2 : ℂ) ^ 2 * z.2)
      one_smul := fun z => Prod.ext rfl (by
        show ((1 : EquivGroup Unit 0 0).2.2.2 : ℂ) ^ 2 * z.2 = z.2
        simp)
      mul_smul := fun g h z => Prod.ext rfl (by
        show ((g * h).2.2.2 : ℂ) ^ 2 * z.2 = (g.2.2.2 : ℂ) ^ 2 * ((h.2.2.2 : ℂ) ^ 2 * z.2)
        simp; ring) }
  ring := Algebra.adjoin ℂ {Prod.fst, Prod.snd}
  variety := by
    refine isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩)
      (fun z z' h => Prod.ext (h _ (Or.inl rfl)) (h _ (Or.inr rfl))) fun χ =>
        ⟨(χ ⟨_, Algebra.subset_adjoin (Or.inl rfl)⟩, χ ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩), ?_⟩
    rintro _ (rfl | rfl) <;> rfl
  regular_inv _ _ := Algebra.mem_top
  regular_smul a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | rfl
      · exact snd_mem_prodRing (Algebra.subset_adjoin (Set.mem_insert _ _))
      · have hμ : (fun h : EquivGroup Unit 0 0 => (h.2.2.2 : ℂ)) ∈
            equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0 :=
          Algebra.subset_adjoin (Or.inr (by simp))
        exact mul_mem (fst_mem_prodRing (pow_mem hμ 2))
          (snd_mem_prodRing (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)))
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add f g _ _ hf hg => exact add_mem hf hg
    | mul f g _ _ hf hg => exact mul_mem hf hg

/-- The first coordinate of the plane. -/
def first (z : plane.Point) : ℂ := z.1

/-- The second coordinate of the plane. -/
def second (z : plane.Point) : ℂ := z.2

theorem first_smul (h : EquivGroup Unit 0 0) (z : plane.Point) : first (h • z) = first z :=
  rfl

theorem second_smul (h : EquivGroup Unit 0 0) (z : plane.Point) :
    second (h • z) = (h.2.2.2 : ℂ) ^ 2 * second z :=
  rfl

end OblomkovRozansky.PlaneSpace

end
