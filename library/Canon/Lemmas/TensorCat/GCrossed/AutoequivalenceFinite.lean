/-
Finitely many tensor autoequivalences of a fusion category, from the rigidity of the monoidal
structures of the identity functor.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.GCrossed.IdentityMonoidalFinite
import Canon.Lemmas.TensorCat.GCrossed.PlainIso
import Canon.Lemmas.TensorCat.GCrossed.TwistedHalfBraiding
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.Combinatorics.Pigeonhole

/-!
# Finitely many tensor autoequivalences

Monoidal structures on an equivalence `T` of a monoidal category are compared through monoidal
structures on the identity functor: with `V` an inverse of `T`, monoidal through a reference
structure on `T`, a structure `m` on `T` gives the structure of `(T, m) ⋙ V` carried to `𝟭`
along `T ⋙ V ≅ 𝟭`, and two structures on `T` are monoidally isomorphic as soon as the structures
on `𝟭` are.  So a bound for the monoidal structures of the identity functor up to monoidal
isomorphism bounds those of every equivalence (`TensorCat.exists_isMonoidalIso_of_forall_id`).

In a fusion category over an algebraically closed field an additive linear autoequivalence is
determined up to isomorphism by the map it induces on the classes of simple objects
(`TensorCat.nonempty_iso_of_forall_out_iso`), and there are finitely many such maps.  Hence a
bound for the monoidal structures of the identity functor gives a bound for the tensor
autoequivalences up to monoidal isomorphism
(`TensorCat.exists_bound_isMonoidalIso_equivalence_of`); in characteristic zero the rigidity of
the monoidal structures of the identity functor (`TensorCat.exists_bound_isMonoidalIso_id`)
provides the former (`TensorCat.exists_bound_isMonoidalIso_equivalence`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v v' v'' u u' u''

section MonoidalIso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E]

/-- A monoidal structure carried along an isomorphism of functors is monoidally isomorphic to
the given one. -/
theorem isMonoidalIso_transport {F G : C ⥤ D} (m : F.Monoidal) (e : F ≅ G) :
    IsMonoidalIso F G m (@Functor.Monoidal.transport _ _ _ _ _ _ F G m e) :=
  ⟨e, @Functor.Monoidal.natTransIsMonoidal_of_transport _ _ _ _ _ _ F G m e⟩

/-- Monoidally isomorphic functors stay so when composed with a monoidal functor. -/
theorem IsMonoidalIso.comp_right {F F' : C ⥤ D} {m : F.Monoidal} {m' : F'.Monoidal}
    (h : IsMonoidalIso F F' m m') (G : D ⥤ E) (n : G.Monoidal) :
    IsMonoidalIso (F ⋙ G) (F' ⋙ G) (@Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ F G m n)
      (@Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ F' G m' n) := by
  let := m
  let := m'
  let := n
  obtain ⟨e, he⟩ := h
  exact ⟨Functor.isoWhiskerRight e G,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight e.hom G))⟩

/-- A monoidal functor `F`, composed with the inverse of a monoidal equivalence and then with the
equivalence, is monoidally isomorphic to `F`. -/
theorem isMonoidalIso_comp_inverse_comp_functor (e : D ≌ E) (m₀ : e.functor.Monoidal)
    {F : C ⥤ E} (m : F.Monoidal) :
    IsMonoidalIso ((F ⋙ e.inverse) ⋙ e.functor) F
      (@Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ (F ⋙ e.inverse) e.functor
        (@Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ F e.inverse m
          (@Equivalence.inverseMonoidal _ _ _ _ _ _ e m₀)) m₀) m := by
  let := m₀
  let := e.inverseMonoidal
  let := m
  have := isMonoidal_inverseMonoidal e
  exact ⟨Functor.associator F e.inverse e.functor ≪≫ Functor.isoWhiskerLeft F e.counitIso ≪≫
    F.rightUnitor, inferInstanceAs (NatTrans.IsMonoidal
      ((Functor.associator F e.inverse e.functor).hom ≫ Functor.whiskerLeft F e.counit ≫
        F.rightUnitor.hom))⟩

/-- **Structures on an equivalence through structures on the identity.**  If among any `M + 1`
monoidal structures on the identity functor two are monoidally isomorphic, the same holds for
the monoidal structures on every equivalence of the category with itself. -/
theorem exists_isMonoidalIso_of_forall_id {M : ℕ}
    (hM : ∀ m : Fin (M + 1) → (𝟭 C).Monoidal,
      ∃ i j, i ≠ j ∧ IsMonoidalIso (𝟭 C) (𝟭 C) (m i) (m j))
    (T : C ⥤ C) [T.IsEquivalence] (m : Fin (M + 1) → T.Monoidal) :
    ∃ i j, i ≠ j ∧ IsMonoidalIso T T (m i) (m j) := by
  obtain ⟨e, rfl⟩ : ∃ e : C ≌ C, e.functor = T := ⟨T.asEquivalence, rfl⟩
  obtain ⟨i, j, hij, h⟩ := hM fun i => @Functor.Monoidal.transport _ _ _ _ _ _
    (e.functor ⋙ e.inverse) (𝟭 C) (@Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ e.functor
      e.inverse (m i) (@Equivalence.inverseMonoidal _ _ _ _ _ _ e (m 0))) e.unitIso.symm
  have h1 := fun i : Fin (M + 1) => isMonoidalIso_transport
    (@Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ e.functor e.inverse (m i)
      (@Equivalence.inverseMonoidal _ _ _ _ _ _ e (m 0))) e.unitIso.symm
  have h2 := (((h1 i).trans h).trans (h1 j).symm).comp_right e.functor (m 0)
  have h3 := fun i : Fin (M + 1) => isMonoidalIso_comp_inverse_comp_functor e (m 0) (m i)
  exact ⟨i, j, hij, ((h3 i).symm.trans h2).trans (h3 j)⟩

end MonoidalIso

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- **Finitely many tensor autoequivalences, from the rigidity of the identity functor.**
Suppose that among any `M + 1` monoidal structures on the identity functor of a fusion category
over an algebraically closed field two are monoidally isomorphic.  Then there is a bound such
that among more additive linear monoidal autoequivalences than the bound two are monoidally
isomorphic. -/
theorem exists_bound_isMonoidalIso_equivalence_of
    (hid : ∃ M : ℕ, ∀ m : Fin (M + 1) → (𝟭 C).Monoidal,
      ∃ i j, i ≠ j ∧ IsMonoidalIso (𝟭 C) (𝟭 C) (m i) (m j)) :
    ∃ M : ℕ, ∀ (T : Fin (M + 1) → C ⥤ C) (m : ∀ i, (T i).Monoidal),
      (∀ i, (T i).IsEquivalence) → (∀ i, (T i).Additive) → (∀ i, Functor.Linear k (T i)) →
      ∃ i j, i ≠ j ∧ IsMonoidalIso (T i) (T j) (m i) (m j) := by
  classical
  obtain ⟨M₁, hM₁⟩ := hid
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C → SimpleClass C)
  refine ⟨Fintype.card (SimpleClass C → SimpleClass C) * M₁, fun T m hE hA hL => ?_⟩
  -- the maps of the classes of simple objects
  have hsimple : ∀ i (a : SimpleClass C), Simple ((T i).obj a.out) := fun i a =>
    simple_obj (T i) a.out
  obtain ⟨s, hs⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun (i : Fin (Fintype.card (SimpleClass C → SimpleClass C) * M₁ + 1)) (a : SimpleClass C) =>
      SimpleClass.mk ((T i).obj a.out)) (n := M₁) (by simp)
  -- `M₁ + 1` of the functors with the same map
  obtain ⟨ι, hι, hιs⟩ : ∃ ι : Fin (M₁ + 1) →
      Fin (Fintype.card (SimpleClass C → SimpleClass C) * M₁ + 1), Function.Injective ι ∧
        ∀ x, (fun a : SimpleClass C => SimpleClass.mk ((T (ι x)).obj a.out)) = s :=
    ⟨fun x => Finset.orderEmbOfCardLe _ (Nat.succ_le_of_lt hs) x,
      (Finset.orderEmbOfCardLe _ (Nat.succ_le_of_lt hs)).injective,
      fun x => (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ (Nat.succ_le_of_lt hs) x)).2⟩
  -- they are isomorphic to the first of them
  have hplain : ∀ x : Fin (M₁ + 1), Nonempty (T (ι x) ≅ T (ι 0)) := fun x =>
    nonempty_iso_of_forall_out_iso k (T (ι x)) (T (ι 0)) fun a =>
      (SimpleClass.mk_eq_mk_iff _ _).1 (congrFun ((hιs x).trans (hιs 0).symm) a)
  obtain ⟨x, y, hxy, h⟩ := exists_isMonoidalIso_of_forall_id hM₁ (T (ι 0)) fun x =>
    @Functor.Monoidal.transport _ _ _ _ _ _ (T (ι x)) (T (ι 0)) (m (ι x)) (hplain x).some
  exact ⟨ι x, ι y, fun h' => hxy (hι h'),
    ((isMonoidalIso_transport (m (ι x)) (hplain x).some).trans h).trans
      (isMonoidalIso_transport (m (ι y)) (hplain y).some).symm⟩

/-- **Finitely many tensor autoequivalences.**  A fusion category over an algebraically closed
field of characteristic zero has, up to monoidal isomorphism, only finitely many additive linear
monoidal autoequivalences: there is a bound such that among more of them than the bound two are
monoidally isomorphic. -/
theorem exists_bound_isMonoidalIso_equivalence [CharZero k] :
    ∃ M : ℕ, ∀ (T : Fin (M + 1) → C ⥤ C) (m : ∀ i, (T i).Monoidal),
      (∀ i, (T i).IsEquivalence) → (∀ i, (T i).Additive) → (∀ i, Functor.Linear k (T i)) →
      ∃ i j, i ≠ j ∧ IsMonoidalIso (T i) (T j) (m i) (m j) :=
  exists_bound_isMonoidalIso_equivalence_of k (exists_bound_isMonoidalIso_id k)

end Fusion

end TensorCat
