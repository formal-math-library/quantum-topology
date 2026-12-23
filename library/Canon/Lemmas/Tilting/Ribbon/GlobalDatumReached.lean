/-
The members of a global datum reached by an embedding of `V(n)`.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumMember

/-!
# The members of a global datum in the image of `V(n)`

Let `D` be a global datum on a module `M` of the generic quantum group and `φ : V(n) → M` a
homomorphism that sends every member of a global family `g` of `V(n)` to a member of the basis
of `D`.

* `Tilting.GlobalDatum.reached D φ`: the members of the basis in the image of `φ`.
* `Tilting.GlobalDatum.image_range_eq_image_reached`: they are the images of the members
  of `g`.
* `Tilting.GlobalDatum.range_eq_span_reached_of_forall_exists`: the image of `φ` is their span
  over `ℚ(q)`, and the image of the lattice `U_A' v_n` is their span over `A' = ℚ[q, q⁻¹]`.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} {C : CartanDatum I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]

namespace GlobalDatum

/-- The members of the basis of a global datum that lie in the image of a homomorphism `φ`
from `V(n)`. -/
def reached (D : GlobalDatum C M) {n : I → ℕ}
    (φ : IntegrableModule.RootForm C n →ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)] M) : Set D.ι :=
  {b | D.G b ∈ LinearMap.range φ}

/-- If `φ` sends every member of a global family `g` of `V(n)` to a member of the basis of a
global datum, the images of the members of `g` are exactly the reached members. -/
theorem image_range_eq_image_reached (D : GlobalDatum C M) {n : I → ℕ}
    (φ : IntegrableModule.RootForm C n →ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)] M)
    {β : Type} {g : β → IntegrableModule.RootForm C n} (hg : IsGlobalFamily C n g)
    (h : ∀ b, ∃ b', φ (g b) = D.G b') :
    φ '' Set.range g = D.G '' D.reached φ := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    obtain ⟨b', hb'⟩ := h b
    exact ⟨b', ⟨g b, hb'⟩, hb'.symm⟩
  · rintro _ ⟨b', ⟨x, hx⟩, rfl⟩
    by_contra hb'
    have hb'' : b' ∉ {c | ∃ b, φ (g b) = D.G c} := by
      rintro ⟨b, hb⟩
      exact hb' ⟨g b, ⟨b, rfl⟩, hb⟩
    refine D.linearIndependent.notMem_span_image hb'' ?_
    have hx' : x ∈ Submodule.span (RatFunc ℚ) (Set.range g) := by
      rw [hg.span_eq_top]
      trivial
    rw [← hx]
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      obtain ⟨c, hc⟩ := h b
      rw [hc]
      exact Submodule.subset_span ⟨c, ⟨b, hc⟩, rfl⟩
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [map_add]
      exact add_mem hy hz
    | smul a y _ hy =>
      have h1 : φ (a • y) = a • φ y := (φ.restrictScalars (RatFunc ℚ)).map_smul a y
      rw [h1]
      exact Submodule.smul_mem _ a hy

/-- If `φ` sends every member of a global family `g` of `V(n)` to a member of the basis of a
global datum, the image of `φ` is the span over `ℚ(q)` of the reached members and the image
of the lattice `U_A' v_n` is their span over `ℚ[q, q⁻¹]`. -/
theorem range_eq_span_reached_of_forall_exists (D : GlobalDatum C M) {n : I → ℕ}
    (φ : IntegrableModule.RootForm C n →ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)] M)
    {β : Type} {g : β → IntegrableModule.RootForm C n} (hg : IsGlobalFamily C n g)
    (h : ∀ b, ∃ b', φ (g b) = D.G b') :
    (LinearMap.range φ : Set M) = Submodule.span (RatFunc ℚ) (D.G '' D.reached φ) ∧
      φ '' (Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
          {IntegrableModule.RootForm.vector C n} : Set (IntegrableModule.RootForm C n)) =
        Submodule.span (laurentSubalgebra ℚ ℚ) (D.G '' D.reached φ) := by
  have himg := D.image_range_eq_image_reached φ hg h
  constructor
  · have h1 : (LinearMap.range φ : Set M) =
        ((Submodule.span (RatFunc ℚ) (Set.range g)).map (φ.restrictScalars (RatFunc ℚ)) :
          Set M) := by
      rw [hg.span_eq_top, Submodule.map_top]
      rfl
    rw [h1, Submodule.map_span]
    exact congrArg (fun s : Set M => (Submodule.span (RatFunc ℚ) s : Set M)) himg
  · have h1 : (Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
          {IntegrableModule.RootForm.vector C n} : Set (IntegrableModule.RootForm C n)) =
        (Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range g) :
          Set (IntegrableModule.RootForm C n)) := by
      ext x
      rw [hg.span_eq_rationalForm]
      exact (hg.mem_rationalForm_iff x).symm
    have h2 : φ '' (Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range g) :
          Set (IntegrableModule.RootForm C n)) =
        ((Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range g)).map
          ((φ.restrictScalars (RatFunc ℚ)).restrictScalars (laurentSubalgebra ℚ ℚ)) :
            Set M) := rfl
    rw [h1, h2, Submodule.map_span]
    exact congrArg (fun s : Set M => (Submodule.span (laurentSubalgebra ℚ ℚ) s : Set M)) himg

end GlobalDatum

end Tilting
