/-
The auxiliary data of the state sum of modified 6j-symbols.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical
import Canon.RelativeModular.Spherical.StateSum

/-!
# The auxiliary data of the state sum exist

An H-triangulation has directions of its edges, an admissible colouring has finitely many states and
every colouring becomes admissible after adding a coboundary.

## Main results

* `TuraevViro.HTriangulation.nonempty_edgeDirection`: directions of the edges exist.
* `TuraevViro.HTriangulation.states_finite`: an admissible colouring has finitely many states.
* `TuraevViro.HTriangulation.Colouring.exists_isAdmissible_of_represents`: a class with a
  representative has an admissible one.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Pointwise

universe w₁ w v u

noncomputable section

namespace TuraevViro.HTriangulation

variable {M : Type*} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)

/-- The vertex `a` of the tetrahedron `t`, as a point of the tetrahedron. -/
def cornerPoint (t : H.tri.Tet) (a : Fin 4) : truncatedTetrahedron (H.tri.ideal t) :=
  ⟨Pi.single a 1, single_mem_stdSimplex ℝ a, fun b hb => (H.quasiRegular.1 t b hb).elim⟩

/-- The point of the manifold at the vertex `a` of the tetrahedron `t`. -/
def vertexPoint (t : H.tri.Tet) (a : Fin 4) : M :=
  H.tri.tetrahedronMap t (H.cornerPoint t a)

/-- The vertices of a tetrahedron are distinct points. -/
theorem vertexPoint_ne (t : H.tri.Tet) {a b : Fin 4} (h : a ≠ b) :
    H.vertexPoint t a ≠ H.vertexPoint t b := fun e => by
  have := congrArg (fun p : truncatedTetrahedron (H.tri.ideal t) => (p : Fin 4 → ℝ) a)
    (H.quasiRegular.2 t e)
  simp [cornerPoint, h] at this

/-- Glued vertices are one point. -/
theorem vertexPoint_perm (f : H.tri.Face) {b : Fin 4} (hb : b ≠ (H.tri.side (f, false)).2) :
    H.vertexPoint (H.tri.side (f, true)).1 (H.tri.perm f b) =
      H.vertexPoint (H.tri.side (f, false)).1 b :=
  (congrArg H.tri.homeo (Quot.sound ⟨f, rfl, Pi.single_eq_of_ne hb.symm _, rfl, by
    ext c
    simp [cornerPoint, Pi.single_apply, Equiv.symm_apply_eq]⟩)).symm

/-- Every H-triangulation has directions of its edges: from the first to the second end in some
order of the points of the manifold. -/
theorem nonempty_edgeDirection : Nonempty H.EdgeDirection := by
  classical
  let : LinearOrder M := linearOrderOfSTO WellOrderingRel
  refine ⟨⟨fun t a b => decide (H.vertexPoint t a < H.vertexPoint t b), fun t a => by simp,
    fun t a b h => ?_, fun f a b ha hb => ?_⟩⟩
  · rcases lt_or_gt_of_ne (H.vertexPoint_ne t h) with h' | h' <;> simp [h', h'.not_gt]
  · simp only [H.vertexPoint_perm f ha, H.vertexPoint_perm f hb]

section Colouring

variable {H} {G : Type*} [AddCommGroup G]

/-- A colouring is odd in the direction of an edge. -/
theorem Colouring.value_swap (Φ : H.Colouring G) (t : H.tri.Tet) (a b : Fin 4) :
    Φ.value t b a = -Φ.value t a b := by
  have h₀ : Φ.value t a a = 0 := left_eq_add.1 (Φ.value_add t a a a)
  have h := Φ.value_add t a b a
  rw [h₀] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The colouring `Φ + δu` of a function `u` on the points of the manifold. -/
def Colouring.addCoboundary (Φ : H.Colouring G) (u : M → G) : H.Colouring G where
  value t a b := Φ.value t a b + (u (H.vertexPoint t b) - u (H.vertexPoint t a))
  value_perm f a b ha hb := by rw [Φ.value_perm f a b ha hb, H.vertexPoint_perm f ha,
    H.vertexPoint_perm f hb]
  value_add t a b c := by rw [Φ.value_add t a b c]; abel

/-- Adding a coboundary does not change the class. -/
theorem Colouring.Represents.addCoboundary {Φ : H.Colouring G} {φ : FirstCohomologyClass M G}
    (h : Φ.Represents φ) (u : M → G) : (Φ.addCoboundary u).Represents φ := by
  obtain ⟨ψ, hh, ht, hl, he⟩ := h
  refine ⟨fun {x y} γ => ψ γ + (u y - u x), fun {x y} γ γ' h => ?_, fun {x y z} γ γ' => ?_,
    fun {x} γ => ?_, fun t a b x y γ hγ => ?_⟩
  · change ψ γ + _ = ψ γ' + _
    rw [hh γ γ' h]
  · change ψ (γ.trans γ') + _ = ψ γ + _ + (ψ γ' + _)
    rw [ht γ γ']
    abel
  · change ψ γ + (u x - u x) = _
    rw [sub_self, add_zero, hl γ]
  obtain ⟨p, hp, hx⟩ := hγ 0
  obtain ⟨q, hq, hy⟩ := hγ 1
  obtain rfl : p = H.cornerPoint t a := Subtype.ext (by simpa [cornerPoint] using hp)
  obtain rfl : q = H.cornerPoint t b := Subtype.ext (by simpa [cornerPoint] using hq)
  rw [γ.source] at hx
  rw [γ.target] at hy
  simp only [Colouring.addCoboundary, he t a b γ hγ, vertexPoint, hx, hy]

/-- Every colouring becomes admissible for a small symmetric set after adding a coboundary. -/
theorem Colouring.exists_addCoboundary_isAdmissible {X : Set G}
    (hX : RelativeModular.IsSmallSymmetric X) (Φ : H.Colouring G) :
    ∃ u : M → G, (Φ.addCoboundary u).IsAdmissible X := by
  classical
  suffices key : ∀ S : Finset M, ∃ u : M → G, ∀ t a b, a ≠ b → H.vertexPoint t a ∈ S →
      H.vertexPoint t b ∈ S → (Φ.addCoboundary u).value t a b ∉ X by
    obtain ⟨u, hu⟩ := key (Finset.univ.image fun p : H.tri.Tet × Fin 4 => H.vertexPoint p.1 p.2)
    exact ⟨u, fun t a b h => hu t a b h (Finset.mem_image.2 ⟨(t, a), Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.2 ⟨(t, b), Finset.mem_univ _, rfl⟩)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨0, fun _ _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  | insert p S hp ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨g, hg⟩ := (Set.ne_univ_iff_exists_notMem _).1
      (hX.2 (Finset.univ.image fun i : H.tri.Tet × Fin 4 × Fin 4 =>
        u (H.vertexPoint i.1 i.2.1) - Φ.value i.1 i.2.1 i.2.2))
    have hnew : ∀ t a b, H.vertexPoint t a ∈ S → H.vertexPoint t b = p →
        (Φ.addCoboundary (Function.update u p g)).value t a b ∉ X := by
      intro t a b ha hb hmem
      refine hg (Set.mem_biUnion (Finset.mem_image.2 ⟨(t, a, b), Finset.mem_univ _, rfl⟩)
        ⟨_, hmem, ?_⟩)
      simp only [Colouring.addCoboundary, hb, Function.update_self,
        Function.update_of_ne (ne_of_mem_of_not_mem ha hp), vadd_eq_add]
      abel
    refine ⟨Function.update u p g, fun t a b hab ha hb => ?_⟩
    rcases Finset.mem_insert.1 ha with ha | ha
    · rcases Finset.mem_insert.1 hb with hb | hb
      · exact absurd (ha.trans hb.symm) (H.vertexPoint_ne t hab)
      · intro hmem
        refine hnew t b a hb ha ?_
        rw [Colouring.value_swap, ← hX.1]
        simpa using hmem
    · rcases Finset.mem_insert.1 hb with hb | hb
      · exact hnew t a b ha hb
      · simpa only [Colouring.addCoboundary, Function.update_of_ne (ne_of_mem_of_not_mem ha hp),
          Function.update_of_ne (ne_of_mem_of_not_mem hb hp)] using hu t a b hab ha hb

/-- A class with a representative has an admissible one. -/
theorem Colouring.exists_isAdmissible_of_represents {X : Set G}
    (hX : RelativeModular.IsSmallSymmetric X) {Φ : H.Colouring G}
    {φ : FirstCohomologyClass M G} (h : Φ.Represents φ) :
    ∃ Φ' : H.Colouring G, Φ'.IsAdmissible X ∧ Φ'.Represents φ :=
  have ⟨u, hu⟩ := Φ.exists_addCoboundary_isAdmissible hX
  ⟨_, hu, h.addCoboundary u⟩

end Colouring

/-- Every edge joins two vertices of a tetrahedron, in the chosen direction. -/
theorem exists_forward (ε : H.EdgeDirection) (e : H.tri.Edge) :
    ∃ (t : H.tri.Tet) (a b : Fin 4) (h : a ≠ b),
      ε.forward t a b = true ∧ H.edgeBetween t a b h = e := by
  obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep e
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.2
  cases h : ε.forward t a b
  · exact ⟨t, b, a, hab.symm, by rw [ε.forward_swap t a b hab, h]; rfl,
      congrArg (H.tri.edge t) (Subtype.ext ((Finset.pair_comm b a).trans hs.symm))⟩
  · exact ⟨t, a, b, hab, h, congrArg (H.tri.edge t) (Subtype.ext hs.symm)⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

/-- An admissible colouring has finitely many states. -/
theorem states_finite {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X) (ε : H.EdgeDirection)
    (A : RelativeModular.RepresentativeSystem k 𝒞 X) : (H.states Φ ε A).Finite := by
  have hU : (⋃ i : H.tri.Tet × Fin 4 × Fin 4, if i.2.1 = i.2.2 then (∅ : Set C) else
      A.reps (Φ.value i.1 i.2.1 i.2.2)).Finite := Set.finite_iUnion fun i => by
    split_ifs with h
    · exact Set.finite_empty
    · exact A.finite _ (hΦ _ _ _ h)
  refine (Set.Finite.pi fun _ : H.tri.Edge => hU).subset fun c hc => Set.mem_univ_pi.2 fun e => ?_
  obtain ⟨t, a, b, hab, hf, rfl⟩ := H.exists_forward ε e
  exact Set.mem_iUnion.2 ⟨(t, a, b), by simpa [hab] using hc t a b hab hf⟩

end TuraevViro.HTriangulation

end
