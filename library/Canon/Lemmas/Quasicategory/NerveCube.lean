import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Canon.Lemmas.Quasicategory.NerveLimit

/-!
# Limit diagrams, colimit diagrams and cubes in the nerve of a preorder

A map `q : N(P) ⟶ N(Q)` of nerves of preorders exhibits the value at `b` as a limit of its
restriction to a set `A` above `b` exactly when that value is a greatest lower bound of the
values on `A`, and dually for colimits.  So a cube in `N(Q)` is cartesian exactly when its
initial vertex is a greatest lower bound of the others, and strongly cocartesian exactly when
each vertex is a least upper bound of the vertices on the subsets with at most one element
below it.

## Main results

* `SSet.NerveCube.isLimitOver_iff`, `SSet.NerveCube.isColimitOver_iff`: limits and colimits
  over a set, as greatest lower bounds and least upper bounds.
* `SSet.NerveCube.isCartesianCube_iff`, `SSet.NerveCube.isStronglyCocartesianCube_iff`: the
  cartesian and the strongly cocartesian cubes.
* `SSet.NerveCube.isCartesianCube_square_iff`,
  `SSet.NerveCube.isStronglyCocartesianCube_square_iff`: the squares, in a semilattice.
* `SSet.NerveCube.preservesCartesianSquares_iff`: the maps of nerves of lattices preserving
  cartesian squares are those preserving binary meets.
* `SSet.NerveCube.mem_spectrumObjects_nerve_iff`: the spectrum objects of the nerve of a preorder
  are the diagrams of greatest elements.
* `SSet.NerveCube.isLimitOver_iff_of_isEmpty`, `SSet.NerveCube.isColimitOver_iff_of_isEmpty`:
  in any simplicial set, a limit over the empty set is a terminal vertex and a colimit over it
  an initial vertex.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

namespace SSet

namespace NerveCube

open InitialVertex NerveLimit

/-- The vertices of the legs map are the values of the legs. -/
lemma legsMap_app {K X : SSet.{u}} (v : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌)
    (t : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) :
    (legsMap v).app _ (t, k) =
      ((ihom.ev Δ[1]).app X).app _ (t, ((ihom.ev K).app ((ihom Δ[1]).obj X)).app _ (k, v)) :=
  legs_app v t k

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- The element of `Q` that a map `q : N(P) ⟶ N(Q)` assigns to the element `a` of `P`. -/
def value (q : nerve P ⟶ nerve Q) (a : P) : Q :=
  nerveEquiv (q.app (op ⦋0⦌) (nerveEquiv.symm a))

/-- The map of elements `value q` of a map `q` of nerves of preorders is monotone. -/
lemma value_monotone (q : nerve P ⟶ nerve Q) : Monotone (value q) := fun _ _ h ↦
  monotone_app q h

/-- On vertices a map `q` of nerves of preorders is given by its map of elements `value q`. -/
lemma app_eq_value (q : nerve P ⟶ nerve Q) (x : (nerve P) _⦋0⦌) :
    q.app _ x = nerveEquiv.symm (value q (nerveEquiv x)) :=
  (Equiv.symm_apply_apply nerveEquiv (q.app _ x)).symm.trans
    (congrArg (fun z ↦ nerveEquiv.symm (nerveEquiv (q.app (op ⦋0⦌) z)))
      (Equiv.symm_apply_apply nerveEquiv x).symm)

/-- The map of elements of the nerve of a monotone map `f` is `f`. -/
lemma value_nerveMap (f : P →o Q) (a : P) : value (nerveMap f.monotone.functor) a = f a :=
  rfl

/-- The map of elements of the identity of a nerve is the identity. -/
lemma value_id (a : P) : value (𝟙 (nerve P)) a = a :=
  rfl

/-- The map of elements of a composite of maps of nerves of preorders is the composite of their maps
of elements. -/
lemma value_comp {R : Type u} [Preorder R] (q : nerve P ⟶ nerve Q) (F : nerve Q ⟶ nerve R)
    (a : P) : value (q ≫ F) a = value F (value q a) :=
  congrArg (fun z ↦ nerveEquiv (F.app (op ⦋0⦌) z))
    (Equiv.symm_apply_apply nerveEquiv (q.app (op ⦋0⦌) (nerveEquiv.symm a))).symm

/-- A map `q` of nerves of preorders sends the vertex of an element `a` to the vertex of `value q
a`. -/
lemma app_symm (q : nerve P ⟶ nerve Q) (a : P) :
    q.app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (value q a) :=
  (Equiv.symm_apply_apply nerveEquiv _).symm

/-- A value of a map of nerves of preorders is a terminal vertex exactly when it is a greatest
element. -/
lemma isHomTerminal_app_iff (q : nerve P ⟶ nerve Q) (a : P) :
    IsHomTerminal (nerve Q) (q.app (op ⦋0⦌) (nerveEquiv.symm a)) ↔ ∀ b : Q, b ≤ value q a :=
  (congrArg (IsHomTerminal (nerve Q)) (app_symm q a)).to_iff.trans (isHomTerminal_nerve_iff _)

/-- A map of nerves of preorders is the nerve of its map of elements. -/
lemma eq_nerveMap (q : nerve P ⟶ nerve Q) :
    q = nerveMap (value_monotone q).functor :=
  nerve_hom_ext_of_vertices fun x ↦ (app_eq_value q x).trans (ComposableArrows.ext₀ rfl)

/-- The map `prodNerveMap f` sends the pair of the vertex `i` of `Δ[1]` and a vertex `k` of the
nerve of `A` to the vertex of the value of `f` at `i` and the element of `k`. -/
lemma prodNerveMap_app {A : Type u} [Preorder A] (f : Fin 2 × A →o P) (i : Fin 2)
    (k : (nerve A) _⦋0⦌) :
    (prodNerveMap f).app _ (V i, k) = nerveEquiv.symm (f (i, nerveEquiv k)) :=
  ComposableArrows.ext₀ rfl

/-- The inclusion of the nerve of a subset `A` of `P` sends the vertex of an element of `A` to the
vertex of the same element of `P`. -/
lemma nerveIncl_app (A : Set P) (k : (nerve A) _⦋0⦌) :
    (nerveIncl A).app _ k = nerveEquiv.symm (nerveEquiv k).1 :=
  ComposableArrows.ext₀ rfl

/-- The restriction of `q` to the nerve of a subset `A` sends the vertex of an element `a` of `A` to
the vertex of `value q a`. -/
lemma nerveIncl_comp_app (q : nerve P ⟶ nerve Q) (A : Set P) (k : (nerve A) _⦋0⦌) :
    nerveEquiv ((nerveIncl A ≫ q).app _ k) = value q (nerveEquiv k).1 :=
  congrArg (fun z ↦ nerveEquiv (q.app (op ⦋0⦌) z)) (nerveIncl_app A k)

/-- The elements of `Q` at the vertices in the image of the restriction of `q` to the nerve of a
subset `A` form the image of `A` under `value q`. -/
lemma range_nerveIncl_comp (q : nerve P ⟶ nerve Q) (A : Set P) :
    (Set.range fun k : (nerve A) _⦋0⦌ ↦ nerveEquiv ((nerveIncl A ≫ q).app _ k)) =
      value q '' A := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(nerveEquiv k).1, (nerveEquiv k).2, (nerveIncl_comp_app q A k).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨nerveEquiv.symm ⟨a, ha⟩, nerveIncl_comp_app q A _⟩

/-- A map `q` of nerves of preorders exhibits its value at `b` as a limit of its restriction to
`A` exactly when that value is a greatest lower bound of the values on `A`. -/
theorem isLimitOver_iff (q : nerve P ⟶ nerve Q) (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a) :
    IsLimitOver q A b hb ↔ IsGLB (value q '' A) (value q b) := by
  constructor
  · rintro ⟨c, hc, -, hl⟩
    have h := (isLimitCone_iff_isGLB (nerveIncl A ≫ q) c).1 hl
    rwa [range_nerveIncl_comp, hc] at h
  · intro h
    have hlb : ∀ k : (nerve A) _⦋0⦌, nerveEquiv (q.app (op ⦋0⦌) (nerveEquiv.symm b)) ≤
        nerveEquiv ((nerveIncl A ≫ q).app _ k) := fun k ↦
      h.1 ⟨(nerveEquiv k).1, (nerveEquiv k).2, (nerveIncl_comp_app q A k).symm⟩
    obtain ⟨c, hc⟩ := (exists_coneApex_eq_iff (nerveIncl A ≫ q) _).2 hlb
    refine ⟨c, hc, nerve_hom_ext_of_vertices ?_, (isLimitCone_iff_isGLB _ c).2 ?_⟩
    · rintro ⟨t, k⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      refine (legsMap_app (coneLegs c) _ k).trans ?_
      fin_cases i
      · exact (ev₂_coneLegs_zero (nerveIncl A ≫ q) c k).trans hc
      · exact ev₂_coneLegs_one (nerveIncl A ≫ q) c k
    · rw [range_nerveIncl_comp, hc]
      exact h

/-- A map `q` of nerves of preorders exhibits its value at `t` as a colimit of its restriction
to `A` exactly when that value is a least upper bound of the values on `A`. -/
theorem isColimitOver_iff (q : nerve P ⟶ nerve Q) (A : Set P) (t : P) (ht : ∀ a ∈ A, a ≤ t) :
    IsColimitOver q A t ht ↔ IsLUB (value q '' A) (value q t) := by
  constructor
  · rintro ⟨c, hc, -, hl⟩
    have h := (isColimitCocone_iff_isLUB (nerveIncl A ≫ q) c).1 hl
    rwa [range_nerveIncl_comp, hc] at h
  · intro h
    have hub : ∀ k : (nerve A) _⦋0⦌, nerveEquiv ((nerveIncl A ≫ q).app _ k) ≤
        nerveEquiv (q.app (op ⦋0⦌) (nerveEquiv.symm t)) := fun k ↦
      h.1 ⟨(nerveEquiv k).1, (nerveEquiv k).2, (nerveIncl_comp_app q A k).symm⟩
    obtain ⟨c, hc⟩ := (exists_coconeApex_eq_iff (nerveIncl A ≫ q) _).2 hub
    refine ⟨c, hc, nerve_hom_ext_of_vertices ?_, (isColimitCocone_iff_isLUB _ c).2 ?_⟩
    · rintro ⟨s, k⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      refine (legsMap_app (coconeLegs c) _ k).trans ?_
      fin_cases i
      · exact ChainColimit.ev₂_legs_zero (nerveIncl A ≫ q) c k
      · exact (ChainColimit.ev₂_legs_one (nerveIncl A ≫ q) c k).trans hc
    · rw [range_nerveIncl_comp, hc]
      exact h

/-- A cube in the nerve of a preorder is cartesian exactly when its initial vertex is a
greatest lower bound of the other vertices. -/
theorem isCartesianCube_iff {k : ℕ} (q : cube.{u} k ⟶ nerve Q) :
    IsCartesianCube q ↔ IsGLB (value q '' {U | U.down.Nonempty}) (value q ⟨∅⟩) :=
  isLimitOver_iff q _ _ _

/-- A cube in the nerve of a preorder is strongly cocartesian exactly when each vertex is a
least upper bound of the vertices on the subsets with at most one element below it. -/
theorem isStronglyCocartesianCube_iff {k : ℕ} (q : cube.{u} k ⟶ nerve Q) :
    IsStronglyCocartesianCube q ↔
      ∀ T, IsLUB (value q '' {U | U ≤ T ∧ U.down.card ≤ 1}) (value q T) :=
  forall_congr' fun T ↦ isColimitOver_iff q _ T _

/-- A nonempty subset of `Fin 2` contains `0` or contains `1`. -/
lemma singleton_le_of_nonempty {U : ULift.{u} (Finset (Fin 2))} (h : U.down.Nonempty) :
    (⟨{0}⟩ : ULift.{u} (Finset (Fin 2))) ≤ U ∨ (⟨{1}⟩ : ULift.{u} (Finset (Fin 2))) ≤ U := by
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · exact Or.inl (ULift.down_le.1 (Finset.singleton_subset_iff.2 hi))
  · exact Or.inr (ULift.down_le.1 (Finset.singleton_subset_iff.2 hi))

/-- A square in the nerve of a semilattice is cartesian exactly when its initial vertex is the
meet of the two middle vertices. -/
theorem isCartesianCube_square_iff {Q : Type u} [SemilatticeInf Q] (q : cube.{u} 2 ⟶ nerve Q) :
    IsCartesianCube q ↔ value q ⟨∅⟩ = value q ⟨{0}⟩ ⊓ value q ⟨{1}⟩ := by
  have hlb : value q ⟨{0}⟩ ⊓ value q ⟨{1}⟩ ∈ lowerBounds (value q '' {U | U.down.Nonempty}) := by
    rintro _ ⟨U, hU, rfl⟩
    rcases singleton_le_of_nonempty hU with h | h
    · exact inf_le_left.trans (value_monotone q h)
    · exact inf_le_right.trans (value_monotone q h)
  rw [isCartesianCube_iff]
  constructor
  · intro h
    exact le_antisymm (le_inf (h.1 ⟨_, Finset.singleton_nonempty 0, rfl⟩)
      (h.1 ⟨_, Finset.singleton_nonempty 1, rfl⟩)) (h.2 hlb)
  · intro h
    rw [h]
    exact ⟨hlb, fun y hy ↦ le_inf (hy ⟨_, Finset.singleton_nonempty 0, rfl⟩)
      (hy ⟨_, Finset.singleton_nonempty 1, rfl⟩)⟩

/-- A square in the nerve of a semilattice is strongly cocartesian exactly when its final
vertex is the join of the two middle vertices. -/
theorem isStronglyCocartesianCube_square_iff {Q : Type u} [SemilatticeSup Q]
    (q : cube.{u} 2 ⟶ nerve Q) :
    IsStronglyCocartesianCube q ↔
      value q ⟨Finset.univ⟩ = value q ⟨{0}⟩ ⊔ value q ⟨{1}⟩ := by
  have hub : value q ⟨{0}⟩ ⊔ value q ⟨{1}⟩ ∈
      upperBounds (value q '' {U | U ≤ ⟨Finset.univ⟩ ∧ U.down.card ≤ 1}) := by
    rintro _ ⟨U, ⟨-, hU⟩, rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hU with h | h
    · refine (value_monotone q ?_).trans le_sup_left
      rw [Finset.card_eq_zero] at h
      exact ULift.down_le.1 (h ▸ Finset.empty_subset _)
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
      have hU' : U = ⟨{i}⟩ := ULift.ext _ _ hi
      subst hU'
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
  rw [isStronglyCocartesianCube_iff]
  constructor
  · intro h
    exact le_antisymm ((h ⟨Finset.univ⟩).2 hub) (sup_le
      ((h ⟨Finset.univ⟩).1 ⟨_, ⟨ULift.down_le.1 (Finset.subset_univ _), by simp⟩, rfl⟩)
      ((h ⟨Finset.univ⟩).1 ⟨_, ⟨ULift.down_le.1 (Finset.subset_univ _), by simp⟩, rfl⟩))
  · intro h T
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rintro _ ⟨U, ⟨hUT, -⟩, rfl⟩
      exact value_monotone q hUT
    · by_cases hT : T.down.card ≤ 1
      · exact hy ⟨T, ⟨le_rfl, hT⟩, rfl⟩
      · have hT' : T = ⟨Finset.univ⟩ := by
          refine ULift.ext _ _ (Finset.eq_univ_of_card _ ?_)
          have h2 := Finset.card_le_univ T.down
          rw [Fintype.card_fin] at h2 ⊢
          omega
        subst hT'
        rw [h]
        exact sup_le (hy ⟨_, ⟨ULift.down_le.1 (Finset.subset_univ _), by simp⟩, rfl⟩)
          (hy ⟨_, ⟨ULift.down_le.1 (Finset.subset_univ _), by simp⟩, rfl⟩)

/-- The square with the vertices `a ⊓ b`, `a`, `b` and `a ⊔ b` in a lattice. -/
def latticeSquare {P : Type u} [Lattice P] (a b : P) : ULift.{u} (Finset (Fin 2)) →o P where
  toFun U := (if 0 ∈ U.down then a else a ⊓ b) ⊔ (if 1 ∈ U.down then b else a ⊓ b)
  monotone' U V h := by
    have hUV : U.down ⊆ V.down := h
    refine sup_le_sup ?_ ?_
    · split_ifs with h₁ h₂ h₂
      exacts [le_rfl, absurd (hUV h₁) h₂, inf_le_left, le_rfl]
    · split_ifs with h₁ h₂ h₂
      exacts [le_rfl, absurd (hUV h₁) h₂, inf_le_right, le_rfl]

/-- The lattice square of `a` and `b` has the vertex `a ⊓ b` at the empty set. -/
lemma latticeSquare_empty {P : Type u} [Lattice P] (a b : P) :
    latticeSquare a b ⟨∅⟩ = a ⊓ b := by
  show (if (0 : Fin 2) ∈ (∅ : Finset (Fin 2)) then a else a ⊓ b) ⊔
    (if (1 : Fin 2) ∈ (∅ : Finset (Fin 2)) then b else a ⊓ b) = a ⊓ b
  simp

/-- The lattice square of `a` and `b` has the vertex `a` at `{0}`. -/
lemma latticeSquare_zero {P : Type u} [Lattice P] (a b : P) : latticeSquare a b ⟨{0}⟩ = a := by
  show (if (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) then a else a ⊓ b) ⊔
    (if (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) then b else a ⊓ b) = a
  simp

/-- The lattice square of `a` and `b` has the vertex `b` at `{1}`. -/
lemma latticeSquare_one {P : Type u} [Lattice P] (a b : P) : latticeSquare a b ⟨{1}⟩ = b := by
  show (if (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) then a else a ⊓ b) ⊔
    (if (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) then b else a ⊓ b) = b
  simp

/-- A map from the nerve of a lattice to the nerve of a semilattice preserves cartesian squares
exactly when it preserves binary meets. -/
theorem preservesCartesianSquares_iff {P Q : Type u} [Lattice P] [SemilatticeInf Q]
    (F : nerve P ⟶ nerve Q) :
    PreservesCartesianSquares F ↔ ∀ a b : P, value F (a ⊓ b) = value F a ⊓ value F b := by
  constructor
  · intro hF a b
    have h := (isCartesianCube_square_iff _).1 (hF (nerveMap (latticeSquare a b).monotone.functor)
      ((isCartesianCube_square_iff _).2 (by
        rw [value_nerveMap, value_nerveMap, value_nerveMap, latticeSquare_empty,
          latticeSquare_zero, latticeSquare_one])))
    rwa [value_comp, value_comp, value_comp, value_nerveMap, value_nerveMap, value_nerveMap,
      latticeSquare_empty, latticeSquare_zero, latticeSquare_one] at h
  · intro hF q hq
    rw [isCartesianCube_square_iff] at hq ⊢
    rw [value_comp, value_comp, value_comp, hq, hF]

section Spectrum

/-- The map `Ω^∞` takes a spectrum object to its value at `(0, 0)`. -/
theorem omegaInfty_app (C : SSet.{u}) (E : (spectrumObjects C : SSet.{u}) _⦋0⦌) :
    (omegaInfty C).app _ E = (homOfVertex E.1).app (op ⦋0⦌) (nerveEquiv.symm ⟨(0, 0)⟩) :=
  (evalAt_app _ E.1).trans (homOfVertex_app E.1 _).symm

/-- The vertices of the complex of spectrum objects. -/
theorem mem_spectrumObjects_iff (C : SSet.{u})
    (E : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C) _⦋0⦌) :
    E ∈ (spectrumObjects C).obj (op ⦋0⦌) ↔
      (∀ i j : ℤ, i ≠ j →
        IsHomTerminal C ((homOfVertex E).app (op ⦋0⦌) (nerveEquiv.symm ⟨(i, j)⟩))) ∧
      ∀ i : ℤ, IsCartesianCube (nerveMap (diagSquare i).monotone.functor ≫ homOfVertex E) :=
  mem_fullSubcomplex_zero

/-- The diagonal square at `i` has the vertex `(i, i)` at the empty set. -/
lemma diagSquare_empty (i : ℤ) : diagSquare.{u} i ⟨∅⟩ = ⟨(i, i)⟩ := by
  show (⟨(i + if (0 : Fin 2) ∈ (∅ : Finset (Fin 2)) then 1 else 0,
    i + if (1 : Fin 2) ∈ (∅ : Finset (Fin 2)) then 1 else 0)⟩ : ULift.{u} (ℤ × ℤ)) = _
  simp

/-- The diagonal square at `i` has the vertex `(i + 1, i)` at `{0}`. -/
lemma diagSquare_zero (i : ℤ) : diagSquare.{u} i ⟨{0}⟩ = ⟨(i + 1, i)⟩ := by
  show (⟨(i + if (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) then 1 else 0,
    i + if (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) then 1 else 0)⟩ : ULift.{u} (ℤ × ℤ)) = _
  simp

/-- The diagonal square at `i` has the vertex `(i, i + 1)` at `{1}`. -/
lemma diagSquare_one (i : ℤ) : diagSquare.{u} i ⟨{1}⟩ = ⟨(i, i + 1)⟩ := by
  show (⟨(i + if (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) then 1 else 0,
    i + if (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) then 1 else 0)⟩ : ULift.{u} (ℤ × ℤ)) = _
  simp

/-- In the nerve of a preorder, the spectrum objects are the diagrams all of whose values are
greatest elements. -/
theorem mem_spectrumObjects_nerve_iff
    (E : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj (nerve Q)) _⦋0⦌) :
    E ∈ (spectrumObjects (nerve Q)).obj (op ⦋0⦌) ↔
      ∀ (p : ULift.{u} (ℤ × ℤ)) (b : Q), b ≤ value (homOfVertex E) p := by
  rw [mem_spectrumObjects_iff]
  have hterm : ∀ p : ULift.{u} (ℤ × ℤ),
      IsHomTerminal (nerve Q) ((homOfVertex E).app (op ⦋0⦌) (nerveEquiv.symm p)) ↔
        ∀ b : Q, b ≤ value (homOfVertex E) p := fun p ↦ isHomTerminal_app_iff _ p
  constructor
  · rintro ⟨h₁, h₂⟩ ⟨i, j⟩ b
    by_cases hij : i = j
    · subst hij
      have hg := (isCartesianCube_iff _).1 (h₂ i)
      have hb : b ≤ value (nerveMap (diagSquare i).monotone.functor ≫ homOfVertex E) ⟨∅⟩ := by
        refine hg.2 ?_
        rintro _ ⟨U, hU, rfl⟩
        rw [value_comp, value_nerveMap]
        rcases singleton_le_of_nonempty hU with hU' | hU'
        · refine le_trans ?_ (value_monotone _ ((diagSquare i).monotone hU'))
          rw [diagSquare_zero]
          exact (hterm ⟨(i + 1, i)⟩).1 (h₁ (i + 1) i (by omega)) b
        · refine le_trans ?_ (value_monotone _ ((diagSquare i).monotone hU'))
          rw [diagSquare_one]
          exact (hterm ⟨(i, i + 1)⟩).1 (h₁ i (i + 1) (by omega)) b
      rwa [value_comp, value_nerveMap, diagSquare_empty] at hb
    · exact (hterm ⟨(i, j)⟩).1 (h₁ i j hij) b
  · intro h
    refine ⟨fun i j _ ↦ (hterm _).2 (h _), fun i ↦ (isCartesianCube_iff _).2 ⟨?_, fun b _ ↦ ?_⟩⟩
    · rintro _ ⟨U, -, rfl⟩
      exact value_monotone _ (ULift.down_le.1 (Finset.empty_subset _))
    · rw [value_comp, value_nerveMap]
      exact h _ b

end Spectrum

section Derivative

/-- Evaluation at a vertex commutes with composition with a map. -/
lemma ihom_map_evalAt {K C D : SSet.{u}} (F : C ⟶ D) (k : K _⦋0⦌) :
    (ihom K).map F ≫ evalAt D k = evalAt C k ≫ F := by
  rw [evalAt, evalAt, Category.assoc, ← ihom.ev_naturality, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The derivative of a left exact functor commutes with `Ω^∞`. -/
theorem leftExactDerivative_omegaInfty {C D : SSet.{u}} (F : C ⟶ D)
    (hF : PreservesTerminalVertices F) (hF' : PreservesCartesianSquares F) :
    leftExactDerivative F hF hF' ≫ omegaInfty D = omegaInfty C ≫ F := by
  have h : leftExactDerivative F hF hF' ≫ (spectrumObjects D).ι =
      (spectrumObjects C).ι ≫ (ihom _).map F := Subcomplex.lift_ι _ _
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalAt D _) h)).trans
    ((Category.assoc _ _ _).trans ((congrArg (fun z ↦ (spectrumObjects C).ι ≫ z)
      (ihom_map_evalAt F _)).trans (Category.assoc _ _ _).symm))

end Derivative

section Slice

variable {ι : Type u} (C : ι → SSet.{u})

/-- The slice through `x` in the direction `i` is a section of the projection to `C i`. -/
theorem sliceIncl_π_self (x : (∏ᶜ C) _⦋0⦌) (i : ι) : sliceIncl C x i ≫ Pi.π C i = 𝟙 (C i) := by
  classical
  rw [sliceIncl, Pi.lift_π, dif_pos rfl, eqToHom_refl]

/-- The slice through `x` in the direction `i` is constant at `x` in the other directions. -/
theorem sliceIncl_π_of_ne (x : (∏ᶜ C) _⦋0⦌) {i j : ι} (h : i ≠ j) :
    sliceIncl C x i ≫ Pi.π C j = const ((Pi.π C j).app _ x) := by
  classical
  rw [sliceIncl, Pi.lift_π, dif_neg h]

/-- A map into the product that is a section of the projection to `C i` and is constant at `x`
in the other directions is the slice through `x` in the direction `i`. -/
theorem eq_sliceIncl (x : (∏ᶜ C) _⦋0⦌) (i : ι) (s : C i ⟶ ∏ᶜ C) (h₁ : s ≫ Pi.π C i = 𝟙 (C i))
    (h₂ : ∀ j, i ≠ j → s ≫ Pi.π C j = const ((Pi.π C j).app _ x)) : s = sliceIncl C x i := by
  refine Pi.hom_ext _ _ fun j ↦ ?_
  by_cases h : i = j
  · subst h
    rw [h₁, sliceIncl_π_self]
  · rw [h₂ j h, sliceIncl_π_of_ne C x h]

/-- The slice through `x` passes through `x`. -/
theorem sliceIncl_app (x : (∏ᶜ C) _⦋0⦌) (i : ι) :
    (sliceIncl C x i).app _ ((Pi.π C i).app _ x) = x := by
  have h : yonedaEquiv.symm ((Pi.π C i).app _ x) ≫ sliceIncl C x i = yonedaEquiv.symm x := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [Category.assoc, sliceIncl_π_self, Category.comp_id, yonedaEquiv_symm_comp]
    · rw [Category.assoc, sliceIncl_π_of_ne C x hij, comp_const, yonedaEquiv_symm_comp]
      exact yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, yonedaEquiv_const])
  have h' := congrArg yonedaEquiv h
  rwa [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'

end Slice

section Empty

/-- The nerve of an empty preorder is an initial simplicial set. -/
def isInitialNerveOfIsEmpty (E : Type u) [Preorder E] [IsEmpty E] : IsInitial (nerve E) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ { app := fun _ ↦ ↾fun x ↦ isEmptyElim (x.obj 0)
               naturality := fun _ _ _ ↦ by ext x; exact isEmptyElim (x.obj 0) })
    (fun Y m ↦ by ext n x; exact isEmptyElim (x.obj 0))

variable {X : SSet.{u}}

/-- A map exhibits its value at `b` as a limit of its restriction to an empty set exactly when
that value is a terminal vertex. -/
theorem isLimitOver_iff_of_isEmpty (q : nerve P ⟶ X) (A : Set P) [IsEmpty A] (b : P)
    (hb : ∀ a ∈ A, b ≤ a) :
    IsLimitOver q A b hb ↔ IsHomTerminal X (q.app (op ⦋0⦌) (nerveEquiv.symm b)) := by
  have hK : IsInitial (nerve A) := isInitialNerveOfIsEmpty A
  constructor
  · rintro ⟨c, hc, -, hl⟩
    have h := (isHomTerminal_coneSpace_iff_of_isInitial hK _ c).1 hl
    rwa [hc] at h
  · intro h
    obtain ⟨c, hc⟩ := exists_coneApex_eq_of_isInitial hK (nerveIncl A ≫ q)
      (q.app (op ⦋0⦌) (nerveEquiv.symm b))
    refine ⟨c, hc, curry_injective (hK.hom_ext _ _),
      (isHomTerminal_coneSpace_iff_of_isInitial hK _ c).2 ?_⟩
    rw [hc]
    exact h

/-- A map exhibits its value at `t` as a colimit of its restriction to an empty set exactly when
that value is an initial vertex. -/
theorem isColimitOver_iff_of_isEmpty (q : nerve P ⟶ X) (A : Set P) [IsEmpty A] (t : P)
    (ht : ∀ a ∈ A, a ≤ t) :
    IsColimitOver q A t ht ↔ IsHomInitial X (q.app (op ⦋0⦌) (nerveEquiv.symm t)) := by
  have hK : IsInitial (nerve A) := isInitialNerveOfIsEmpty A
  have := ChainColimit.isIso_coconeSpace_snd_of_isInitial hK (nerveIncl A ≫ q)
  have hiff : ∀ c : (coconeSpace (nerveIncl A ≫ q)) _⦋0⦌,
      IsColimitCocone c ↔ IsHomInitial X (coconeApex c) := fun c ↦
    (isHomInitial_iff_of_iso (asIso (pullback.snd _ _ : coconeSpace (nerveIncl A ≫ q) ⟶ X))
      c).symm
  constructor
  · rintro ⟨c, hc, -, hl⟩
    have h := (hiff c).1 hl
    rwa [hc] at h
  · intro h
    obtain ⟨c, hc⟩ := ChainColimit.exists_coconeApex_eq_of_isInitial hK (nerveIncl A ≫ q)
      (q.app (op ⦋0⦌) (nerveEquiv.symm t))
    refine ⟨c, hc, curry_injective (hK.hom_ext _ _), (hiff c).2 ?_⟩
    rw [hc]
    exact h

/-- A cube of dimension `0` is cartesian exactly when its vertex is terminal. -/
theorem isCartesianCube_zero_iff (q : cube.{u} 0 ⟶ X) :
    IsCartesianCube q ↔ IsHomTerminal X (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩)) := by
  have : IsEmpty {U : ULift.{u} (Finset (Fin 0)) | U.down.Nonempty} :=
    ⟨fun U ↦ by
      obtain ⟨i, -⟩ := U.2
      exact i.elim0⟩
  exact isLimitOver_iff_of_isEmpty q _ _ _

end Empty

end NerveCube

end SSet
