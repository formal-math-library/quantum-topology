import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

/-!
# Diagrams without trivalent vertices are not zero

On the empty skeleton, the function that sends a Jacobi diagram without trivalent vertices (a
disjoint union of struts) to `1` and every other diagram to `0` respects the relations: a
renaming keeps trivalent vertices, all the diagrams of an AS or IHX relation have one, and there
is no STU relation without feet. It gives a linear form on the space of diagrams and an algebra
map on the algebra of diagrams under disjoint union, and shows that the classes of the unions of
struts are not zero over a nontrivial ring.
-/

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {Y : Type*}

private theorem mem_ends_of_isRelabel {σ : Equiv.Perm (HalfEdge (.twist 0) Y)}
    {D D' : JacobiDiagram (.twist 0) Y} (h : IsRelabel σ D D') (e : HalfEdge (.twist 0) Y) :
    σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

private theorem vertexFree_iff_of_isRelabel {σ : Equiv.Perm (HalfEdge (.twist 0) Y)}
    {D D' : JacobiDiagram (.twist 0) Y} (h : IsRelabel σ D D')
    (hi : ∀ e, (σ e).isInner = e.isInner) :
    (∀ e ∈ D'.ends, e.isInner = false) ↔ ∀ e ∈ D.ends, e.isInner = false := by
  constructor
  · intro hD' e he
    rw [← hi]
    exact hD' _ ((mem_ends_of_isRelabel h e).2 he)
  · intro hD e he
    obtain ⟨x, rfl⟩ := σ.surjective e
    rw [hi]
    exact hD _ ((mem_ends_of_isRelabel h x).1 he)

private theorem not_vertexFree {D : JacobiDiagram (.twist 0) Y} {v : ℕ} {k : Fin 3}
    (h : HalfEdge.inner v k ∈ D.ends) : ¬ ∀ e ∈ D.ends, e.isInner = false := fun hD =>
  Bool.noConfusion (hD _ h)

open Classical in
/-- The indicator of the diagrams without trivalent vertices vanishes on the relators of the space
of Jacobi diagrams on the empty skeleton. -/
theorem linearCombination_vertexFree_of_relator (R : Type*) [CommRing R]
    {r : JacobiDiagram (.twist 0) Y →₀ R} (h : Relator R true r) :
    Finsupp.linearCombination R (fun D : JacobiDiagram (.twist 0) Y =>
      if ∀ e ∈ D.ends, e.isInner = false then (1 : R) else 0) r = 0 := by
  have hfix : ∀ (inst : DecidableEq (HalfEdge (.twist 0) Y)) (a b c : HalfEdge (.twist 0) Y),
      c ≠ a → c ≠ b → @Equiv.swap _ inst a b c = c := fun inst a b c h1 h2 =>
    @Equiv.swap_apply_of_ne_of_ne _ inst a b c h1 h2
  cases h with
  | @iso D D' hD =>
    obtain ⟨σ, hσ, hv, hlg, -⟩ := hD
    have hi : ∀ e, (σ e).isInner = e.isInner := by
      rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
      · obtain ⟨w, s, hw⟩ := hv v
        rw [hw]
        rfl
      · obtain ⟨m, hm⟩ := hlg y n
        rw [hm]
        rfl
      · exact j.elim Fin.elim0 Fin.elim0
    simp only [map_sub, Finsupp.linearCombination_single, one_smul]
    simp only [vertexFree_iff_of_isRelabel hσ hi, sub_self]
  | @as D D' _ hD =>
    obtain ⟨v, hv, hσ⟩ := hD
    have hv' : HalfEdge.inner v 0 ∈ D'.ends := by
      have := (mem_ends_of_isRelabel hσ (.inner v 0)).2 hv
      rwa [hfix _ (.inner v 1) (.inner v 2) (.inner v 0) (by simp) (by simp)] at this
    simp only [map_add, Finsupp.linearCombination_single, one_smul]
    simp only [if_neg (not_vertexFree hv), if_neg (not_vertexFree hv'), add_zero]
  | @ihx D₁ D₂ D₃ _ hD =>
    obtain ⟨u, w, huw, h₁, h₂, h₃⟩ := hD
    have hu1 : HalfEdge.inner u 0 ∈ D₁.ends := by
      by_contra hc
      exact huw (HalfEdge.inner.inj (h₁.symm.trans ((D₁.pair_eq_self _).2 hc))).1.symm
    have hu2 : HalfEdge.inner u 0 ∈ D₂.ends := by
      have := (mem_ends_of_isRelabel h₂ (.inner u 0)).2 hu1
      rwa [Equiv.Perm.mul_apply, hfix _ (.inner u 2) (.inner w 1) (.inner u 0) (by simp)
        (by simp), hfix _ (.inner u 1) (.inner u 2) (.inner u 0) (by simp) (by simp)] at this
    have hu3 : HalfEdge.inner u 0 ∈ D₃.ends := by
      have := (mem_ends_of_isRelabel h₃ (.inner u 0)).2 hu2
      rwa [Equiv.Perm.mul_apply, hfix _ (.inner u 2) (.inner w 1) (.inner u 0) (by simp)
        (by simp), hfix _ (.inner u 1) (.inner u 2) (.inner u 0) (by simp) (by simp)] at this
    simp only [map_add, Finsupp.linearCombination_single, one_smul]
    simp only [if_neg (not_vertexFree hu1), if_neg (not_vertexFree hu2),
      if_neg (not_vertexFree hu3), add_zero]
  | @stu S T U hS =>
    obtain ⟨v, j, -⟩ := hS
    exact j.elim Fin.elim0 Fin.elim0

end JacobiDiagram

namespace JacobiSpace

open JacobiDiagram

variable (R : Type*) [CommRing R] (Y : Type*)

/-- There is a linear form on the space of Jacobi diagrams on the empty skeleton that takes the
value `1` on every diagram without trivalent vertices and `0` on every diagram with one. -/
theorem exists_vertexFree_form :
    ∃ φ : JacobiSpace R (.twist 0) Y →ₗ[R] R,
      (∀ D : JacobiDiagram (.twist 0) Y, (∀ e ∈ D.ends, e.isInner = false) →
        φ (Submodule.Quotient.mk (Finsupp.single D 1)) = 1) ∧
      ∀ (D : JacobiDiagram (.twist 0) Y) (v : ℕ) (k : Fin 3), HalfEdge.inner v k ∈ D.ends →
        φ (Submodule.Quotient.mk (Finsupp.single D 1)) = 0 := by
  classical
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R (fun D : JacobiDiagram (.twist 0) Y =>
      if ∀ e ∈ D.ends, e.isInner = false then (1 : R) else 0))
    (Submodule.span_le.2 fun r hr => ?_), fun D hD => ?_, fun D v k hv => ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    convert linearCombination_vertexFree_of_relator R hr
  · rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul, if_pos hD]
  · rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul,
      if_neg fun hD => Bool.noConfusion (hD _ hv)]

/-- Over a nontrivial ring the class of a diagram without trivalent vertices is not zero. -/
theorem mk_single_ne_zero_of_vertexFree [Nontrivial R] (D : JacobiDiagram (.twist 0) Y)
    (hD : ∀ e ∈ D.ends, e.isInner = false) :
    (Submodule.Quotient.mk (Finsupp.single D 1) : JacobiSpace R (.twist 0) Y) ≠ 0 := fun h => by
  obtain ⟨φ, hφ, -⟩ := exists_vertexFree_form R Y
  have h1 := hφ D hD
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end JacobiSpace

namespace JacobiAlgebra

open JacobiDiagram

variable (R : Type*) [CommRing R] (L : Type*)

/-- There is an algebra map from the algebra of open Jacobi diagrams to the ground ring that takes
the value `1` on every diagram without trivalent vertices and `0` on every diagram with one. -/
theorem exists_vertexFree_algHom :
    ∃ φ : JacobiAlgebra R L →ₐ[R] R,
      (∀ D : JacobiDiagram (.twist 0) L, (∀ e ∈ D.ends, e.isInner = false) →
        φ (RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) = 1) ∧
      ∀ (D : JacobiDiagram (.twist 0) L) (v : ℕ) (k : Fin 3), HalfEdge.inner v k ∈ D.ends →
        φ (RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) = 0 := by
  classical
  let f : JacobiDiagram (.twist 0) L → R := fun D =>
    if ∀ e ∈ D.ends, e.isInner = false then 1 else 0
  have key : ∀ ⦃a b : FreeAlgebra R (JacobiDiagram (.twist 0) L)⦄, AlgRel R L a b →
      FreeAlgebra.lift R f a = FreeAlgebra.lift R f b := by
    intro a b h
    induction h with
    | @union D E F h =>
      have hF : (∀ e ∈ F.ends, e.isInner = false) ↔
          (∀ e ∈ D.ends, e.isInner = false) ∧ ∀ e ∈ E.ends, e.isInner = false := by
        constructor
        · intro hPF
          exact ⟨fun e he => hPF e ((h.2.1 e).2 (Or.inl he)),
            fun e he => hPF e ((h.2.1 e).2 (Or.inr he))⟩
        · rintro ⟨hD, hE⟩ e he
          rcases (h.2.1 e).1 he with he | he
          · exact hD e he
          · exact hE e he
      simp only [map_mul, FreeAlgebra.lift_ι_apply, f]
      by_cases hD : ∀ e ∈ D.ends, e.isInner = false
      · by_cases hE : ∀ e ∈ E.ends, e.isInner = false
        · rw [if_pos hD, if_pos hE, if_pos (hF.2 ⟨hD, hE⟩), mul_one]
        · rw [if_neg hE, mul_zero, if_neg fun h => hE (hF.1 h).2]
      · rw [if_neg hD, zero_mul, if_neg fun h => hD (hF.1 h).1]
    | @empty D h =>
      have hD : ∀ e ∈ D.ends, e.isInner = false := fun e he => by simp [h] at he
      simp only [FreeAlgebra.lift_ι_apply, map_one, f, if_pos hD]
    | @relator r h =>
      have h1 := Finsupp.apply_linearCombination R (FreeAlgebra.lift R f).toLinearMap
        (FreeAlgebra.ι R) r
      simp only [AlgHom.toLinearMap_apply] at h1
      rw [map_zero, h1]
      have h2 : (FreeAlgebra.lift R f).toLinearMap ∘ FreeAlgebra.ι R = f :=
        funext fun D => by simp
      rw [h2]
      exact linearCombination_vertexFree_of_relator R h
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, key⟩, fun D hD => ?_, fun D v k hv => ?_⟩
  · rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    exact if_pos hD
  · rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    exact if_neg fun hD => Bool.noConfusion (hD _ hv)

/-- Over a nontrivial ring the algebra of open Jacobi diagrams is not the zero ring. -/
theorem nontrivial_of_nontrivial [Nontrivial R] : Nontrivial (JacobiAlgebra R L) := by
  obtain ⟨φ, -, -⟩ := exists_vertexFree_algHom R L
  exact ⟨⟨1, 0, fun h => one_ne_zero (α := R) (by rw [← map_one φ, h, map_zero])⟩⟩

end JacobiAlgebra
