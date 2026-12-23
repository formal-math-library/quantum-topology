/-
The terms of the extended Levin-Wen model are commuting projectors with a common fixed state.
-/
import Canon.Lemmas.StringNet.GappedBoundary.Additivity
import Canon.Lemmas.StringNet.GappedBoundary.ColourPositivity
import Canon.Lemmas.StringNet.GappedBoundary.ColourMatch
import Canon.Lemmas.StringNet.GappedBoundary.LoopColour
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The extended model is a commuting projector model with a ground state

A loop in a plaquette is the operator of a colouring at its vertices, so the plaquette terms are
the normalised regular elements of an algebra of colourings.

* `StringNet.SurfaceLattice.isIdempotentElem_term`, `commute_term`: commuting projectors.
* `StringNet.SurfaceLattice.exists_ne_zero_term_fixed`: a nonzero state fixed by all terms.
* `StringNet.SurfaceLattice.exists_natCast_of_hasEigenvalue`: the spectrum of the Hamiltonian.
* `StringNet.GappedBoundary.latticeModel`: the statement on the lattice model in the theorem of
  Kitaev and Kong.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory TensorCat GappedBoundary
open PivotalCategoryB (scalarDim)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsModuleCategory k C M] [IsSemisimple M]
  {V W E : Type*} {L : SurfaceLattice V W E}

open Classical in
/-- The colouring of one plaquette. -/
abbrev onePlaquette (L : SurfaceLattice V W E) (p : L.Plaquette) (X : C) : L.Plaquette → C :=
  fun q => if q = p then X else 𝟙_ C

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- The colouring of one plaquette is trivial outside the vertices of the plaquette. -/
theorem trivialOutside_onePlaquette (p : L.Plaquette) (X : C) {act : V → Prop} {actB : W → Prop}
    (h : ∀ v, L.OnPlaquette p v → act v) (hB : ∀ w, L.BoundaryOnPlaquette p w → actB w) :
    L.TrivialOutside act actB (L.onePlaquette p X) := by
  classical
  rintro q (⟨v, hv, hq⟩ | ⟨w, hw, hq⟩) <;> refine if_neg ?_ <;> rintro rfl
  exacts [hv (h v hq), hw (hB w hq)]

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- The trivial colouring is trivial outside any vertices. -/
theorem trivialOutside_one {act : V → Prop} {actB : W → Prop} :
    L.TrivialOutside act actB fun _ => 𝟙_ C :=
  fun _ _ => rfl

variable [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

/-- A loop in a plaquette is the operator of a colouring of one plaquette. -/
theorem plaquetteLoop_eq_onePlaquette (p : L.Plaquette) (X : C) :
    L.plaquetteLoop k C M p X =
      L.colourOperator k C M (L.onePlaquette p X) (L.OnPlaquette p) (L.BoundaryOnPlaquette p) := by
  classical
  rw [plaquetteLoop_eq_colourOperator]
  congr 1
  funext q
  simp [onePlaquette, Function.update_apply]

/-- A colour operator is additive in the colour of one plaquette. -/
theorem colourOperator_onePlaquette_eq_sum {act : V → Prop} {actB : W → Prop} (p : L.Plaquette)
    (h : ∀ v, L.OnPlaquette p v → act v) (hB : ∀ w, L.BoundaryOnPlaquette p w → actB w) (X : C) :
    L.colourOperator k C M (L.onePlaquette p X) act actB =
      ∑ᶠ b : SimpleClass C, Module.finrank k (b.out ⟶ X) •
        L.colourOperator k C M (L.onePlaquette p b.out) act actB := by
  classical
  rw [finsum_eq_sum_of_fintype, colourOperator_eq_sum (p := p) h hB]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : Function.update (L.onePlaquette p X) p b.out = L.onePlaquette p b.out := by
    funext q
    by_cases hq : q = p
    · subst hq; simp [onePlaquette]
    · simp [onePlaquette, hq]
  simp only [onePlaquette] at e ⊢
  rw [e]
  exact congrArg (· • _) (congrArg (fun Y : C => Module.finrank k (b.out ⟶ Y)) (if_pos rfl))

/-- The trivial colouring enlarges the set of vertices on the right. -/
theorem colourOperator_mul_trivial {act act' : V → Prop} {actB actB' : W → Prop}
    {s : L.Plaquette → C} (hs : L.TrivialOutside act actB s) :
    L.colourOperator k C M s act actB * L.colourOperator k C M (fun _ => 𝟙_ C) act' actB' =
      L.colourOperator k C M s (fun v => act v ∨ act' v) fun w => actB w ∨ actB' w := by
  rw [colourOperator_one, colourOperator_mul_matchOperator hs]

/-- The trivial colouring enlarges the set of vertices on the left. -/
theorem trivial_mul_colourOperator {act act' : V → Prop} {actB actB' : W → Prop}
    {s : L.Plaquette → C} (hs : L.TrivialOutside act actB s) :
    L.colourOperator k C M (fun _ => 𝟙_ C) act' actB' * L.colourOperator k C M s act actB =
      L.colourOperator k C M s (fun v => act' v ∨ act v) fun w => actB' w ∨ actB w := by
  rw [colourOperator_one, matchOperator_mul_colourOperator hs]
  simp only [or_comm]

/-- The trivial colouring is a unit on the left. -/
theorem colourOperator_one_mul {act : V → Prop} {actB : W → Prop} {s : L.Plaquette → C}
    (hs : L.TrivialOutside act actB s) :
    L.colourOperator k C M (fun _ => 𝟙_ C) act actB * L.colourOperator k C M s act actB =
      L.colourOperator k C M s act actB :=
  colourOperator_mul trivialOutside_one hs hs fun _ => ⟨λ_ _⟩

/-- The trivial colouring is a unit on the right. -/
theorem colourOperator_mul_one {act : V → Prop} {actB : W → Prop} {s : L.Plaquette → C}
    (hs : L.TrivialOutside act actB s) :
    L.colourOperator k C M s act actB * L.colourOperator k C M (fun _ => 𝟙_ C) act actB =
      L.colourOperator k C M s act actB :=
  colourOperator_mul hs trivialOutside_one hs fun _ => ⟨ρ_ _⟩

/-- The product of loops in two plaquettes is the operator of a colouring of both. -/
theorem plaquetteLoop_mul_plaquetteLoop {p q : L.Plaquette} (X Y : C) {u : L.Plaquette → C}
    (hu : L.TrivialOutside (fun v => L.OnPlaquette p v ∨ L.OnPlaquette q v)
      (fun w => L.BoundaryOnPlaquette p w ∨ L.BoundaryOnPlaquette q w) u)
    (hφ : ∀ r, Nonempty (L.onePlaquette p X r ⊗ L.onePlaquette q Y r ≅ u r)) :
    L.plaquetteLoop k C M p X * L.plaquetteLoop k C M q Y =
      L.colourOperator k C M u (fun v => L.OnPlaquette p v ∨ L.OnPlaquette q v)
        fun w => L.BoundaryOnPlaquette p w ∨ L.BoundaryOnPlaquette q w := by
  have hp := L.trivialOutside_onePlaquette p X (act := L.OnPlaquette p)
    (actB := L.BoundaryOnPlaquette p) (fun _ => id) fun _ => id
  have hq := L.trivialOutside_onePlaquette q Y (act := L.OnPlaquette q)
    (actB := L.BoundaryOnPlaquette q) (fun _ => id) fun _ => id
  have hp' := L.trivialOutside_onePlaquette p X
    (act := fun v => L.OnPlaquette p v ∨ L.OnPlaquette q v)
    (actB := fun w => L.BoundaryOnPlaquette p w ∨ L.BoundaryOnPlaquette q w)
    (fun _ => Or.inl) fun _ => Or.inl
  have hq' := L.trivialOutside_onePlaquette q Y
    (act := fun v => L.OnPlaquette p v ∨ L.OnPlaquette q v)
    (actB := fun w => L.BoundaryOnPlaquette p w ∨ L.BoundaryOnPlaquette q w)
    (fun _ => Or.inr) fun _ => Or.inr
  have hq₂ := trivial_mul_colourOperator (k := k) (M := M)
    (act' := fun v => L.OnPlaquette p v ∨ L.OnPlaquette q v)
    (actB' := fun w => L.BoundaryOnPlaquette p w ∨ L.BoundaryOnPlaquette q w) hq
  simp only [or_assoc, or_self] at hq₂
  rw [plaquetteLoop_eq_onePlaquette, plaquetteLoop_eq_onePlaquette, ← colourOperator_one_mul hq,
    ← mul_assoc, colourOperator_mul_trivial hp, ← colourOperator_mul_one hp', mul_assoc, hq₂]
  exact colourOperator_mul hp' hq' hu hφ

/-- Two loops in one plaquette are the loop of the tensor product. -/
theorem plaquetteLoop_mul (p : L.Plaquette) (X Y : C) :
    L.plaquetteLoop k C M p X * L.plaquetteLoop k C M p Y =
      L.plaquetteLoop k C M p (X ⊗ Y) := by
  classical
  rw [plaquetteLoop_eq_onePlaquette (p := p) (X := X ⊗ Y), plaquetteLoop_eq_onePlaquette,
    plaquetteLoop_eq_onePlaquette]
  refine colourOperator_mul (L.trivialOutside_onePlaquette p X (fun _ => id) fun _ => id)
    (L.trivialOutside_onePlaquette p Y (fun _ => id) fun _ => id)
    (L.trivialOutside_onePlaquette p (X ⊗ Y) (fun _ => id) fun _ => id) fun r => ?_
  by_cases h : r = p
  · simp only [onePlaquette, if_pos h]
    exact ⟨Iso.refl _⟩
  · simp only [onePlaquette, if_neg h]
    exact ⟨λ_ _⟩

/-- Loops in different plaquettes commute. -/
theorem commute_plaquetteLoop {p q : L.Plaquette} (h : p ≠ q) (X Y : C) :
    Commute (L.plaquetteLoop k C M p X) (L.plaquetteLoop k C M q Y) := by
  classical
  let u : L.Plaquette → C := fun r => if r = p then X else if r = q then Y else 𝟙_ C
  have hφ : ∀ r, Nonempty (L.onePlaquette p X r ⊗ L.onePlaquette q Y r ≅ u r) ∧
      Nonempty (L.onePlaquette q Y r ⊗ L.onePlaquette p X r ≅ u r) := fun r => by
    by_cases hp : r = p
    · simp only [onePlaquette, u, if_pos hp, if_neg (hp.trans_ne h)]
      exact ⟨⟨ρ_ X⟩, ⟨λ_ X⟩⟩
    · simp only [onePlaquette, u, if_neg hp]
      exact ⟨⟨λ_ _⟩, ⟨ρ_ _⟩⟩
  have hu : ∀ {act : V → Prop} {actB : W → Prop},
      (∀ v, L.OnPlaquette p v → act v) → (∀ v, L.OnPlaquette q v → act v) →
      (∀ w, L.BoundaryOnPlaquette p w → actB w) → (∀ w, L.BoundaryOnPlaquette q w → actB w) →
      L.TrivialOutside act actB u := fun h₁ h₂ h₃ h₄ r hr => by
    have e₁ := L.trivialOutside_onePlaquette p X h₁ h₃ r hr
    have e₂ := L.trivialOutside_onePlaquette q Y h₂ h₄ r hr
    by_cases hp : r = p
    · simpa [u, hp] using e₁
    · simpa [u, hp] using e₂
  have h₁ := plaquetteLoop_mul_plaquetteLoop (k := k) (M := M) X Y
    (hu (fun _ => Or.inl) (fun _ => Or.inr) (fun _ => Or.inl) fun _ => Or.inr) fun r => (hφ r).1
  have h₂ := plaquetteLoop_mul_plaquetteLoop (k := k) (M := M) Y X
    (hu (fun _ => Or.inr) (fun _ => Or.inl) (fun _ => Or.inr) fun _ => Or.inl) fun r => (hφ r).2
  rw [Commute, SemiconjBy, h₁, h₂]
  simp only [or_comm]

omit [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W] [Fintype (SimpleClass C)] in
/-- A plaquette term is the normalised regular element of the loops. -/
theorem plaquetteTerm_eq_loopProjector [IsSpherical C] (p : L.Plaquette) :
    L.plaquetteTerm k C M p = loopProjector k fun X : C => L.plaquetteLoop k C M p X :=
  rfl

/-- The plaquette terms commute. -/
theorem commute_plaquetteTerm [IsSpherical C] (p q : L.Plaquette) :
    Commute (L.plaquetteTerm k C M p) (L.plaquetteTerm k C M q) := by
  rcases eq_or_ne p q with rfl | h
  · exact Commute.refl _
  simp only [plaquetteTerm, finsum_eq_sum_of_fintype]
  refine (Commute.smul_right ?_ _).smul_left _
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    ((commute_plaquetteLoop h i.out j.out).smul_right _).smul_left _

variable [IsSpherical C] [CharZero k]

/-- The plaquette terms are idempotent. -/
theorem isIdempotentElem_plaquetteTerm (p : L.Plaquette) :
    IsIdempotentElem (L.plaquetteTerm k C M p) := by
  rw [plaquetteTerm_eq_loopProjector]
  refine isIdempotentElem_loopProjector_of_forall k _ fun a =>
    mul_loopProjector_of_forall k _ (fun X => ?_) _ (Or.inl fun b => plaquetteLoop_mul p _ _)
  simp only [plaquetteLoop_eq_onePlaquette]
  exact colourOperator_onePlaquette_eq_sum p (fun _ => id) (fun _ => id) X

/-- **Every term is a projector.** -/
theorem isIdempotentElem_term (i : V ⊕ W ⊕ L.Plaquette) :
    IsIdempotentElem (L.term k C M i) := by
  rcases i with v | w | p
  exacts [isIdempotentElem_vertexTerm v, isIdempotentElem_boundaryVertexTerm w,
    isIdempotentElem_plaquetteTerm p]

omit [CharZero k] in
/-- **The terms commute.** -/
theorem commute_term (i j : V ⊕ W ⊕ L.Plaquette) :
    Commute (L.term k C M i) (L.term k C M j) := by
  rcases i with v | w | p <;> rcases j with v' | w' | q
  exacts [commute_vertexTerm_vertexTerm v v', commute_vertexTerm_boundaryVertexTerm v w',
    commute_vertexTerm_plaquetteTerm q v, (commute_vertexTerm_boundaryVertexTerm v' w).symm,
    commute_boundaryVertexTerm_boundaryVertexTerm w w',
    commute_boundaryVertexTerm_plaquetteTerm q w, (commute_vertexTerm_plaquetteTerm p v').symm,
    (commute_boundaryVertexTerm_plaquetteTerm p w').symm, commute_plaquetteTerm p q]

/-- **The eigenvalues of the Hamiltonian are natural numbers.** -/
theorem exists_natCast_of_hasEigenvalue [Fintype V] {z : k}
    (hz : Module.End.HasEigenvalue (L.hamiltonian k C M) z) : ∃ n : ℕ, z = (n : k) := by
  let _ : Fintype L.Plaquette := Fintype.ofFinite _
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have h := Module.End.mem_eigenspace_iff.1 hx.1
  rw [hamiltonian, finsum_eq_sum_of_fintype] at h
  exact exists_natCast_of_sum_one_sub_apply isIdempotentElem_term commute_term _ hx.2 h

end StringNet.SurfaceLattice

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory TensorCat GappedBoundary
open PivotalCategoryB (scalarDim)
open scoped ComplexOrder

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor
  IsFusion.toIsMultifusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion ℂ C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [IsModuleCategory ℂ C M] [IsSemisimple M]
  {V W E : Type*} {L : SurfaceLattice V W E} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq W] [DecidableEq E] [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

/-- **A state fixed by all terms.** -/
theorem exists_ne_zero_term_fixed (m₀ : SimpleClass M)
    (hd : ∀ x : SimpleClass C, 0 < scalarDim ℂ x.out) :
    ∃ ψ : L.Space ℂ C M, ψ ≠ 0 ∧ ∀ i, L.term ℂ C M i ψ = ψ := by
  classical
  let _ : Fintype L.Plaquette := Fintype.ofFinite _
  let J := fun s : L.Plaquette → C => L.colourOperator ℂ C M s (fun _ => True) fun _ => True
  have ht : ∀ s : L.Plaquette → C, L.TrivialOutside (fun _ => True) (fun _ => True) s := by
    rintro s q (⟨v, hv, -⟩ | ⟨w, hw, -⟩)
    exacts [absurd trivial hv, absurd trivial hw]
  have hloop : ∀ p X, L.plaquetteLoop ℂ C M p X * J (fun _ => 𝟙_ C) = J (L.onePlaquette p X) :=
    fun p X => by
      rw [plaquetteLoop_eq_onePlaquette, colourOperator_mul_trivial
        (L.trivialOutside_onePlaquette p X (fun _ => id) fun _ => id)]
      simp only [or_true, J]
  have hproj : ∀ p, L.plaquetteTerm ℂ C M p * J (fun _ => 𝟙_ C) = plaquetteProjector ℂ J p :=
    fun p => by
      rw [plaquetteTerm_eq_loopProjector, plaquetteProjector, loopProjector, loopProjector,
        finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, smul_mul_assoc, Finset.sum_mul]
      simp only [smul_mul_assoc, hloop]
  have hone : ∀ p, J (fun _ => 𝟙_ C) * plaquetteProjector ℂ J p = plaquetteProjector ℂ J p :=
    fun p => by
      simp only [plaquetteProjector, loopProjector, finsum_eq_sum_of_fintype, mul_smul_comm,
        Finset.mul_sum]
      simp only [J, colourOperator_one_mul (ht _)]
  obtain ⟨y, hy, hfix⟩ := L.exists_ne_zero_colour_fixed m₀
    (fun s t => colourOperator_mul (ht s) (ht t) (ht _) fun _ => ⟨Iso.refl _⟩)
    (fun s t h => colourOperator_congr (ht s) (ht t) h)
    (fun p X => colourOperator_onePlaquette_eq_sum p (fun _ _ => trivial) (fun _ _ => trivial) X) hd
  have hB : ∀ p, L.plaquetteTerm ℂ C M p y = y := fun p => by
    have h1 : J (fun _ => 𝟙_ C) y = y := by
      conv_lhs => rw [← hfix p, ← Module.End.mul_apply, hone, hfix p]
    conv_lhs => rw [← h1, ← Module.End.mul_apply, hproj, hfix p]
  refine ⟨y, hy, ?_⟩
  rintro (v | w | p)
  · let p := L.plaquetteAt (L.cornerSides (.inl (v, 0))).1
    have hv : L.OnPlaquette p v := ⟨0, rfl⟩
    change L.vertexTerm ℂ C M v y = y
    conv_lhs => rw [← hB p, ← Module.End.mul_apply]
    conv_rhs => rw [← hB p]
    congr 1
    simp only [plaquetteTerm, mul_smul_comm, finsum_eq_sum_of_fintype, Finset.mul_sum,
      vertexTerm_mul_plaquetteLoop p _ hv]
  · let p := L.plaquetteAt (L.cornerSides (.inr (w, true))).1
    have hw : L.BoundaryOnPlaquette p w := ⟨true, rfl⟩
    change L.boundaryVertexTerm ℂ C M w y = y
    conv_lhs => rw [← hB p, ← Module.End.mul_apply]
    conv_rhs => rw [← hB p]
    congr 1
    simp only [plaquetteTerm, mul_smul_comm, finsum_eq_sum_of_fintype, Finset.mul_sum,
      boundaryVertexTerm_mul_plaquetteLoop p _ hw]
  · exact hB p

end StringNet.SurfaceLattice

namespace StringNet.GappedBoundary

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [IsSpherical C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [IsModuleCategory ℂ C M] [IsSemisimple M] [Finite (SimpleClass M)]

/-- **The lattice model.** On a finite lattice with boundary the terms are commuting projectors,
each supported near a plaquette, some nonzero state is fixed by all of them and the eigenvalues
of the Hamiltonian are natural numbers. -/
theorem latticeModel
    (hdim : ∀ X : C, Simple X →
      ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.dim X = (r : ℂ) • 𝟙 (𝟙_ C))
    (m₀ : SimpleClass M) (V W E : Type) [Finite V] [Finite W] [Finite E]
    (L : SurfaceLattice V W E) :
    (∀ i, IsIdempotentElem (L.term ℂ C M i)) ∧
      (∀ i j, Commute (L.term ℂ C M i) (L.term ℂ C M j)) ∧
      (∀ p, L.IsSupportedNear ℂ C M p (L.term ℂ C M (.inr (.inr p)))) ∧
      (∀ i, ∃ p, L.IsSupportedNear ℂ C M p (L.term ℂ C M i)) ∧
      (∃ ψ : L.Space ℂ C M, ψ ≠ 0 ∧ ∀ i, L.term ℂ C M i ψ = ψ) ∧
      ∀ z, Module.End.HasEigenvalue (L.hamiltonian ℂ C M) z → ∃ n : ℕ, z = (n : ℂ) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype W := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite _
  exact ⟨SurfaceLattice.isIdempotentElem_term, SurfaceLattice.commute_term,
    fun p => SurfaceLattice.isSupportedNear_plaquetteTerm p,
    SurfaceLattice.exists_isSupportedNear_term,
    SurfaceLattice.exists_ne_zero_term_fixed m₀ (SurfaceLattice.scalarDim_pos_of_dim_eq hdim),
    fun z hz => SurfaceLattice.exists_natCast_of_hasEigenvalue hz⟩

end StringNet.GappedBoundary
