/-
The state sum does not depend on the dual bases at the faces.
-/
import Canon.Lemmas.RelativeModular.StateSum.Bridge.Contraction
import Canon.RelativeModular.Spherical.StateSum

/-!
# Independence of the dual bases

Each state of an admissible colouring colours the edges by generic simple objects, so its
contraction is the one in the dual vectors of the coloured triangles, whatever dual bases write
the state sum.

## Main results

* `TuraevViro.HTriangulation.stateSum_eq_finsum_stateContraction`.
* `TuraevViro.HTriangulation.stateSum_eq_of_faceBases`: independence of the dual bases.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold

universe w₁ w v u

noncomputable section

namespace TuraevViro.HTriangulation

open PivotalCategoryB RelativeModular

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d b : C → k} {Φ : H.Colouring G} {ε : H.EdgeDirection} {A : RepresentativeSystem k 𝒞 X}

/-- A state of an admissible colouring colours every edge by a generic simple object. -/
private theorem isGenericSimple_of_state (hΦ : Φ.IsAdmissible X) {c : H.tri.Edge → C}
    (hc : c ∈ H.states Φ ε A) (e : H.tri.Edge) : IsGenericSimple k 𝒞 X (c e) := by
  have hs : ∀ i : Σ g, A.reps g, ModifiedTrace.IsSimple k (i.2 : C) :=
    fun i => A.isSimple i.1 i.2 i.2.2
  obtain ⟨t, x, y, h, hf, rfl⟩ : ∃ (t : H.tri.Tet) (x y : Fin 4) (h : x ≠ y),
      ε.forward t x y ∧ H.edgeBetween t x y h = e := by
    first
      | exact H.exists_forward ε e
      | (obtain ⟨⟨t, s, hs⟩, rfl⟩ := Quot.exists_rep e
         obtain ⟨x, y, h, rfl⟩ := Finset.card_eq_two.1 hs
         cases hf : ε.forward t x y
         · exact ⟨t, y, x, h.symm, by rw [ε.forward_swap t x y h, hf]; rfl,
             congrArg (H.tri.edge t) (Subtype.ext (Finset.pair_comm y x))⟩
         · exact ⟨t, x, y, h, hf, rfl⟩)
  have hm := hc t x y h hf
  exact ⟨hs ⟨_, _, hm⟩, _, hΦ t x y h, A.mem_degree _ _ hm⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}

open Classical in
/-- The state sum with the contraction of each state in the dual vectors of its coloured
triangles. -/
theorem stateSum_eq_finsum_stateContraction (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hb : IsStateSumWeight k 𝒞 X b) (hΦ : Φ.IsAdmissible X) (hπ : H.tri.IsPositiveNumbering o π)
    (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π) :
    H.stateSum o d b Φ hΦ ε π hπ A B hC.1 = ∑ᶠ c : H.states Φ ε A,
      (∏ e, if e ∈ H.linkEdges then b (c.1 e) else d (c.1 e)) *
        stateContraction (isGenericSimple_of_state hΦ c.2) ε π hC hπ :=
  finsum_congr fun c => congrArg _ (sum_faceBases_eq _ _ _ hC hπ (B c.1 c.2))

/-- The state sum does not depend on the dual bases at the faces. -/
theorem stateSum_eq_of_faceBases (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hb : IsStateSumWeight k 𝒞 X b) (hΦ : Φ.IsAdmissible X) (hπ : H.tri.IsPositiveNumbering o π)
    (B B' : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π) :
    H.stateSum o d b Φ hΦ ε π hπ A B hC.1 = H.stateSum o d b Φ hΦ ε π hπ A B' hC.1 := by
  rw [stateSum_eq_finsum_stateContraction hC hb, stateSum_eq_finsum_stateContraction hC hb]

end TuraevViro.HTriangulation

end
