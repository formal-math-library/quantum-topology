/-
Hedgehog fibrations of odd symplectic manifolds.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.OddSymplectic
import Canon.Lemmas.Supergeometry.ConstantHom

/-!
# Hedgehog fibrations of odd symplectic manifolds

An odd symplectic fibre bundle is locally the projection of a product of its base with an odd
symplectic manifold, the fibre.  It is a hedgehog fibration if the changes of the local products are
connected to the identity by odd symplectic changes.

## Main definitions

* `QuantisationTheory.BVBFV.OddSymplecticStructure.sub s O`: the structure of an open subset.
* `QuantisationTheory.BVBFV.IsProduct s s' t f g`: the product of two odd symplectic manifolds.
* `QuantisationTheory.BVBFV.IsHedgehogFibration s s' π`: hedgehog fibrations.
-/

open TopologicalSpace Supermanifold Topology

noncomputable section

namespace QuantisationTheory.BVBFV

variable {M N Y Y' F : Supermanifold.{0}}

/-- A morphism is an open embedding if its composite with an open embedding is one. -/
theorem isOpenEmbeddingOn_of_comp {A : Supermanifold.{0}} {a : Hom M N} {i : Hom A M}
    (ha : a.IsOpenEmbeddingOn ⊤) (h : (a.comp i).IsOpenEmbeddingOn ⊤) : i.IsOpenEmbeddingOn ⊤ := by
  refine .of_existsUnique (.of_comp _ ha.isOpenEmbedding h.isOpenEmbedding) fun T k hk => ?_
  obtain ⟨g, hg, -⟩ := h.existsUnique (a.comp k) fun t => by
    obtain ⟨x, hx⟩ := hk t
    exact ⟨x, congrArg a hx⟩
  exact ⟨g, ha.cancel hg, fun g' hg' => h.cancel ((congrArg a.comp hg').trans hg.symm)⟩

/-- The inclusion of a part of an open subset in a part of the whole. -/
def innerIncl {O : Opens M.space} (U : Opens M.space) :
    Hom ((M.sub O).sub (Opens.comap (M.incl O).toContinuousMap U)) (M.sub U) :=
  ((M.incl O).comp ((M.sub O).incl _)).lift fun x => x.2

theorem isOpenEmbeddingOn_innerIncl {O : Opens M.space} (U : Opens M.space) :
    (innerIncl (O := O) U).IsOpenEmbeddingOn ⊤ :=
  isOpenEmbeddingOn_of_comp (isOpenEmbeddingOn_incl U) ((incl_comp_lift _ _).symm ▸
    (isOpenEmbeddingOn_incl O).comp (isOpenEmbeddingOn_incl _))

theorem subImage_subImage_le {O : Opens M.space} (U : Opens M.space) :
    subImage (subImage (⊤ : Opens (Opens.comap (M.incl O).toContinuousMap U))) ≤
      subImage (⊤ : Opens U) := by
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  exact ⟨⟨x.1.1, x.2⟩, trivial, rfl⟩

theorem onGlobal_innerIncl {O : Opens M.space} (U : Opens M.space) (a : (M.sub U).functions ⊤) :
    (innerIncl (O := O) U).onGlobal a = M.restrict (subImage_subImage_le U) a :=
  (congrArg (((M.sub O).sub _).restrict _) ((congrArg (((M.sub O).sub _).restrict _)
    (M.restrict_restrict _ _ a)).trans (M.restrict_restrict _ _ a))).trans
      (M.restrict_restrict _ _ a)

theorem onGlobal_comp_innerIncl {O U : Opens M.space} (c : Hom (M.sub U) N) (a : N.functions ⊤) :
    (c.comp (innerIncl (O := O) U)).onGlobal a =
      M.restrict (subImage_subImage_le U) (c.onGlobal a) :=
  (onGlobal_comp _ _ a).trans (onGlobal_innerIncl U _)

/-- The odd symplectic structure of an open subset. -/
def OddSymplecticStructure.sub (s : OddSymplecticStructure M) (O : Opens M.space) :
    OddSymplecticStructure (M.sub O) where
  euler V := s.euler (subImage V)
  bracket V := s.bracket (subImage V)
  euler_restrict h := s.euler_restrict (subImage_mono h)
  bracket_restrict h := s.bracket_restrict (subImage_mono h)
  parity_euler V := s.parity_euler (subImage V)
  parity_bracket V := s.parity_bracket (subImage V)
  euler_mul V := s.euler_mul (subImage V)
  euler_bracket V := s.euler_bracket (subImage V)
  bracket_comm_of_even V := s.bracket_comm_of_even (subImage V)
  bracket_comm_of_odd V := s.bracket_comm_of_odd (subImage V)
  bracket_mul_of_even V := s.bracket_mul_of_even (subImage V)
  bracket_mul_of_odd V := s.bracket_mul_of_odd (subImage V)
  exists_homogeneous := by
    obtain ⟨d, e, h⟩ := s.exists_homogeneous
    refine ⟨d, e, fun x => ?_⟩
    obtain ⟨U, c, hx, hc, hE, hO⟩ := h x.1
    refine ⟨_, c.comp (innerIncl U), hx, hc.comp (isOpenEmbeddingOn_innerIncl U), fun i => ?_,
      fun j => ?_⟩
    · rw [onGlobal_comp_innerIncl]
      exact (s.euler_restrict _ _).trans ((congrArg _ (hE i)).trans (map_smul _ _ _))
    · rw [onGlobal_comp_innerIncl]
      exact (s.euler_restrict _ _).trans ((congrArg _ (hO j)).trans (map_smul _ _ _))
  exists_darboux x := by
    obtain ⟨U, n, c, hx, hc, h⟩ := s.exists_darboux x.1
    refine ⟨_, n, c.comp (innerIncl U), hx, hc.comp (isOpenEmbeddingOn_innerIncl U),
      fun i j => ⟨?_, ?_, ?_⟩⟩
    · rw [onGlobal_comp_innerIncl, onGlobal_comp_innerIncl]
      refine (s.bracket_restrict _ _ _).trans ((congrArg _ (h i j).1).trans ?_)
      split_ifs
      exacts [map_one _, map_zero _]
    · rw [onGlobal_comp_innerIncl, onGlobal_comp_innerIncl]
      exact (s.bracket_restrict _ _ _).trans ((congrArg _ (h i j).2.1).trans (map_zero _))
    · rw [onGlobal_comp_innerIncl, onGlobal_comp_innerIncl]
      exact (s.bracket_restrict _ _ _).trans ((congrArg _ (h i j).2.2).trans (map_zero _))

/-- The morphism `f` keeps the degrees and the brackets of functions. -/
structure IsCompatible (s : OddSymplecticStructure M) (s' : OddSymplecticStructure N)
    (f : Hom M N) : Prop where
  euler : ∀ V a, s.euler _ (f.pullback V a) = f.pullback V (s'.euler V a)
  bracket : ∀ V a b,
    s.bracket _ (f.pullback V a) (f.pullback V b) = f.pullback V (s'.bracket V a b)

/-- The odd symplectic manifold `M`, with the projections `f` and `g`, is the **product** of `N` and
`F`: it is their product as a supermanifold, with the degrees of functions on the factors, and its
form is the sum of theirs, so that the brackets are those of the factors and functions on different
factors have bracket zero.

See more: cmr-perturbative-quantum-gauge p.15 -/
structure IsProduct (s : OddSymplecticStructure M) (s' : OddSymplecticStructure N)
    (t : OddSymplecticStructure F) (f : Hom M N) (g : Hom M F) : Prop where
  existsUnique : ∀ {T : Supermanifold.{0}} (a : Hom T N) (b : Hom T F),
    ∃! c : Hom T M, f.comp c = a ∧ g.comp c = b
  left : IsCompatible s s' f
  right : IsCompatible s t g
  bracket_eq_zero : ∀ {O V W} (h : O ≤ Opens.comap f.toContinuousMap V)
    (h' : O ≤ Opens.comap g.toContinuousMap W) a b,
    s.bracket O (M.restrict h (f.pullback V a)) (M.restrict h' (g.pullback W b)) = 0

/-- The part of a morphism over an open subset of its target. -/
def overOpen (f : Hom M N) (U : Opens N.space) :
    Hom (M.sub (Opens.comap f.toContinuousMap U)) (N.sub U) :=
  (f.comp (M.incl _)).lift fun x => x.2

/-- A smooth path of morphisms from `M` to `F`: a morphism to `F` from the product of `M` with the
line, given by its values on the points of this product. -/
structure MorphismPath (M F : Supermanifold.{0}) where
  /-- The value at a point of `M` and a time. -/
  apply {T : Supermanifold.{0}} (x : Hom T M) (t : Hom T (superDomain 1 0 ⊤)) : Hom T F
  apply_comp : ∀ {T T' : Supermanifold.{0}} (x : Hom T M) (t : Hom T (superDomain 1 0 ⊤))
    (y : Hom T' T), apply (x.comp y) (t.comp y) = (apply x t).comp y

/-- The morphism at the time `r`. -/
def MorphismPath.at (P : MorphismPath M F) (r : ℝ) : Hom M F :=
  P.apply (Hom.id M) (Hom.const M ⟨EuclideanSpace.single 0 r, trivial⟩)

/-- The morphism `π` of odd symplectic manifolds is a **hedgehog fibration**:

* it is onto, and over the members of an open cover of its target it is the projection of a product
  with an odd symplectic manifold `F`, the fibre, which is the same for all members, so that it is a
  submersion;
* over the intersection of two members the two projections to the fibre are joined by a smooth path
  of such projections, so that the change between the products is connected to the identity.  The
  path is defined for all times, as every smooth path on an interval is after a change of its speed.

See more: cmr-perturbative-quantum-gauge p.17 -/
def IsHedgehogFibration (s : OddSymplecticStructure Y) (s' : OddSymplecticStructure Y')
    (π : Hom Y Y') : Prop :=
  Function.Surjective π.toContinuousMap ∧
  ∃ (F : Supermanifold.{0}) (t : OddSymplecticStructure F) (ι : Type) (U : ι → Opens Y'.space)
    (q : ∀ i, Hom (Y.sub (Opens.comap π.toContinuousMap (U i))) F),
    (∀ y, ∃ i, y ∈ U i) ∧
    (∀ i, IsProduct (s.sub _) (s'.sub (U i)) t (overOpen π (U i)) (q i)) ∧
    ∀ i j, ∃ P : MorphismPath (Y.sub (Opens.comap π.toContinuousMap (U i ⊓ U j))) F,
      P.at 0 = (q i).comp (Y.inclusion (OrderHomClass.mono _ inf_le_left)) ∧
      P.at 1 = (q j).comp (Y.inclusion (OrderHomClass.mono _ inf_le_right)) ∧
      ∀ r, IsProduct (s.sub _) (s'.sub (U i ⊓ U j)) t (overOpen π (U i ⊓ U j)) (P.at r)

end QuantisationTheory.BVBFV
