import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LowestAgreement

/-!
# Classes that act as the vectors of the centraliser

Let the families `x n` of classes of the levels in the spaces `C a` act on the representations of
a pinned group by natural endomorphisms of degree `a` that commute with `e ⊗ 1`, locally in the
level. Let a class be determined at each level by its action on finitely many lowest vectors of a
family that is cofinal in every class modulo the root lattice, and let some class take the value
of a vector of the centraliser of `e` on any finitely many of them. Then that vector is the action
of a class.

## Main results

* `SatakeTheory.ClassAction.exists_act_eq_differential`: every such vector is a class.
-/

noncomputable section

open CategoryTheory HopfAlgebra Module RootPairing WithConv

open scoped TensorProduct

universe u v w

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {ι : Type u} [Fintype ι]
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base} {P : Pinning k H X}

/-- The data of the action of classes on the representations: `C a` are the classes of degree `a`,
`act` their action, `Obj n` the representations living on level `n`. -/
structure ClassAction (A : TopFamily.{u, v} P b) (L : ℕ → ℕ → Type w)
    [∀ a n, AddCommGroup (L a n)] [∀ a n, Module k (L a n)] where
  /-- The classes of each degree. -/
  C : ∀ a, Submodule k (∀ n, L a n)
  /-- The relation of being the action of a class. -/
  act : ∀ a, (∀ n, L a n) → (∀ V : FDComod k H, Module.End k V) → Prop
  /-- The representations that live on a level. -/
  Obj : ℕ → Set (FDComod k H)
  exists_act : ∀ a, ∀ x ∈ C a, ∃ T, act a x T
  act_sub : ∀ {a x x' T T'}, act a x T → act a x' T' → act a (x - x') fun V => T V - T' V
  natural : ∀ {a x T}, x ∈ C a → act a x T → ∀ {V W : FDComod k H} (f : V ⟶ W),
    FDComod.Hom.toLinearMap f ∘ₗ T V = T W ∘ₗ FDComod.Hom.toLinearMap f
  degree : ∀ {a x T}, x ∈ C a → act a x T → ∀ V : FDComod k H,
    PointDerivation.differential V (torusLie P.torus (twoRhoCheckMap k b)) * T V -
        T V * PointDerivation.differential V (torusLie P.torus (twoRhoCheckMap k b)) =
      (a : k) • T V
  commute : ∀ {a x T}, x ∈ C a → act a x T → ∀ V W : FDComod k H,
    T (V.tensorObj W) ∘ₗ
        LinearMap.rTensor W.carrier (PointDerivation.differential V P.principalNilpotent) =
      LinearMap.rTensor W.carrier (PointDerivation.differential V P.principalNilpotent) ∘ₗ
        T (V.tensorObj W)
  local_eq : ∀ {a n x x' T T'}, x ∈ C a → x' ∈ C a → act a x T → act a x' T' → x n = x' n →
    ∀ V ∈ Obj n, T V = T' V
  fill : ∀ V : FDComod k H, ∃ n, V ∈ Obj n
  mem_of_pairs : ∀ a (x : ∀ n, L a n),
    (∀ n, ∃ y ∈ C a, y n = x n ∧ y (n + 1) = x (n + 1)) → x ∈ C a
  detect : ∀ n, ∃ (Q : Finset A.Idx) (N : ℕ), ∀ {a x T}, x ∈ C a → act a x T →
    (∀ q ∈ Q, T (A.obj q N) (A.vec q N) = 0) → x n = 0

variable {A : TopFamily.{u, v} P b} {L : ℕ → ℕ → Type w} [∀ a n, AddCommGroup (L a n)]
  [∀ a n, Module k (L a n)] (D : ClassAction A L)

/-- On each class of irreducible representations the action of a class less a vector of the
centraliser is in the algebra of the centraliser. -/
theorem ClassAction.exists_centralizerAlgebra_sub (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) {a : ℕ} {x : ∀ n, L a n}
    {T : ∀ V : FDComod k H, Module.End k V} (hx : x ∈ D.C a) (hT : D.act a x T)
    {ξ : PointDerivation k H} (hξ : ξ ∈ principalCentralizer P) (x₀ : X) :
    ∃ u ∈ centralizerAlgebra P,
      ∀ (V : FDComod k H) [Simple V] (χ : X), FDComod.weightSpace P.torus V χ ≠ ⊥ →
        χ - x₀ ∈ AddSubgroup.closure (R.root '' b.support) →
          T V - PointDerivation.differential V ξ = FDComod.act u.ofConv V := by
  obtain ⟨u, hu, -, -, h⟩ := exists_mem_adjoin_principalCentralizer_act_eq hH hR a T
    (fun f => D.natural hx hT f) (D.degree hx hT) (D.commute hx hT) x₀
  refine ⟨u - PointDerivation.toConvLieHom k H ξ,
    sub_mem hu (Algebra.subset_adjoin ⟨ξ, hξ, rfl⟩), fun V _ χ hχ hcl => ?_⟩
  rw [h V χ hχ hcl]
  exact (map_sub V.toRightComodule.convAction u (PointDerivation.toConvLieHom k H ξ)).symm

/-- **A vector of the centraliser whose values on any finitely many of the lowest vectors are
those of a class is the action of one class.** -/
theorem ClassAction.exists_act_eq_differential (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) {a : ℕ} {ξ : PointDerivation k H}
    (hξ : ξ ∈ principalCentralizer P)
    (hlift : ∀ (Q : Finset A.Idx) (N : ℕ), ∃ y ∈ D.C a, ∃ T, D.act a y T ∧ ∀ q ∈ Q,
      T (A.obj q N) (A.vec q N) = PointDerivation.differential (A.obj q N) ξ (A.vec q N)) :
    ∃ x ∈ D.C a, ∃ T, D.act a x T ∧ ∀ V, T V = PointDerivation.differential V ξ := by
  classical
  let S : ∀ (_ : ∀ V : FDComod k H, Module.End k V), Finset A.Idx → ℕ → Prop := fun T Q N =>
    ∀ q ∈ Q, T (A.obj q N) (A.vec q N) = PointDerivation.differential (A.obj q N) ξ (A.vec q N)
  -- agreement passes to the shorter vectors
  have hdown : ∀ {y T}, y ∈ D.C a → D.act a y T → ∀ {Q Q' : Finset A.Idx} {M N : ℕ},
      S T Q' M → Q ⊆ Q' → N ≤ M → S T Q N := fun {y T} hy hT {Q Q' M N} h hQ hN q hq =>
    sub_eq_zero.1 <| A.apply_eq_zero_of_le hH hR
      (T := fun V => T V - PointDerivation.differential V ξ)
      (fun f => by
        rw [LinearMap.comp_sub, LinearMap.sub_comp, D.natural hy hT f]
        exact congrArg _ (FDComod.act_comm (PointDerivation.toForm k H ξ) f))
      (D.exists_centralizerAlgebra_sub hH hR hy hT hξ)
      (sub_eq_zero.2 (h q (hQ hq))) hN
  choose Q N hdet using D.detect
  choose y hy T hT hyT using fun (Q : Finset A.Idx) (N : ℕ) => hlift Q N
  -- classes that agree on enough vectors agree at the level
  have hsame : ∀ n (Q' : Finset A.Idx) (M : ℕ), Q n ⊆ Q' → N n ≤ M →
      y Q' M n = y (Q n) (N n) n := fun n Q' M hQ hM => by
    refine sub_eq_zero.1 (hdet n (sub_mem (hy Q' M) (hy _ _)) (D.act_sub (hT Q' M) (hT _ _))
      fun q hq => ?_)
    rw [LinearMap.sub_apply, hdown (hy Q' M) (hT Q' M) (hyT Q' M) hQ hM q hq,
      hyT (Q n) (N n) q hq, sub_self]
  let x : ∀ n, L a n := fun n => y (Q n) (N n) n
  have hx : x ∈ D.C a := D.mem_of_pairs a x fun n =>
    ⟨_, hy (Q n ∪ Q (n + 1)) (max (N n) (N (n + 1))),
      hsame n _ _ Finset.subset_union_left (le_max_left _ _),
      hsame (n + 1) _ _ Finset.subset_union_right (le_max_right _ _)⟩
  obtain ⟨T', hT'⟩ := D.exists_act a x hx
  refine ⟨x, hx, T', hT', fun V => sub_eq_zero.1 (A.eq_zero_of_forall_apply_eq_zero hH hR
    (T := fun V => T' V - PointDerivation.differential V ξ) (fun f => by
      rw [LinearMap.comp_sub, LinearMap.sub_comp, D.natural hx hT' f]
      exact congrArg _ (FDComod.act_comm (PointDerivation.toForm k H ξ) f))
    (D.exists_centralizerAlgebra_sub hH hR hx hT' hξ) (fun q n => sub_eq_zero.2 ?_) V)⟩
  obtain ⟨m, hm⟩ := D.fill (A.obj q n)
  rw [D.local_eq hx (hy _ _) hT' (hT _ _)
    (hsame m (insert q (Q m)) (max n (N m)) (Finset.subset_insert _ _) (le_max_right _ _)).symm
    _ hm]
  exact hdown (hy _ _) (hT _ _) (hyT _ _) (Finset.singleton_subset_iff.2
    (Finset.mem_insert_self q _)) (le_max_left _ _) q (Finset.mem_singleton_self q)

end SatakePackage.SatakeTheory

end
