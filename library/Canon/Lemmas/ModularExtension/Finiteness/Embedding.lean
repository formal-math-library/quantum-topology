/-
Finitely many tensor embeddings of a fusion category in another, up to monoidal isomorphism.
-/
import Canon.Lemmas.CategoryTheory.MonoidalOfComp
import Canon.Lemmas.HigherFusion.GappedBoundary.AgreementFullFaithful
import Canon.Lemmas.TensorCat.GCrossed.AutoequivalenceFinite

/-!
# Finitely many tensor embeddings

Two monoidal structures on a fully faithful functor differ by a monoidal structure on the identity
functor of its source.  By the rigidity of the latter a fusion category over an algebraically closed
field of characteristic zero has, up to monoidal isomorphism, only finitely many linear tensor
embeddings in a given fusion category.

## Main results

* `TensorCat.exists_isMonoidalIso_of_full_of_faithful`: structures on an embedding through
  structures on the identity.
* `TensorCat.exists_isMonoidalIso_of_infinite`: among infinitely many embeddings two are monoidally
  isomorphic.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v' u' v u

namespace TensorCat

section Structures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D]

/-- The monoidal structure on a functor that comes from one on its composite with a fully faithful
monoidal functor gives back the structure of the composite. -/
theorem isMonoidalIso_monoidalOfComp {B : Type*} [Category* B] [MonoidalCategory B] (F : B ⥤ C)
    (G : C ⥤ D) (n : G.Monoidal) [G.Full] [G.Faithful] (m : (F ⋙ G).Monoidal) :
    IsMonoidalIso (F ⋙ G) (F ⋙ G)
      (@Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ F G (F.monoidalOfComp G) n) m := by
  let := F.monoidalOfComp G
  have hε : G.map (ε F) = η G ≫ m.ε := G.map_preimage _
  have hμ (X Y : B) : G.map (μ F X Y) = δ G _ _ ≫ m.μ X Y := G.map_preimage _
  refine ⟨Iso.refl _, @NatTrans.IsMonoidal.mk _ _ _ _ _ _ _ _ _ (_) (_) ?_ fun X Y => ?_⟩
  · change (ε G ≫ G.map (ε F)) ≫ 𝟙 _ = m.ε
    rw [hε, Category.comp_id, ε_η_assoc]
  · change (μ G _ _ ≫ G.map (μ F X Y)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ m.μ X Y
    rw [hμ, Category.comp_id, μ_δ_assoc, id_tensorHom_id, Category.id_comp]

/-- **Structures on an embedding through structures on the identity.**  If among any `M + 1`
monoidal structures on the identity functor two are monoidally isomorphic, the same holds for the
monoidal structures on every fully faithful functor. -/
theorem exists_isMonoidalIso_of_full_of_faithful {M : ℕ}
    (hM : ∀ m : Fin (M + 1) → (𝟭 C).Monoidal,
      ∃ i j, i ≠ j ∧ IsMonoidalIso (𝟭 C) (𝟭 C) (m i) (m j))
    (T : C ⥤ D) [T.Full] [T.Faithful] (m : Fin (M + 1) → T.Monoidal) :
    ∃ i j, i ≠ j ∧ IsMonoidalIso T T (m i) (m j) := by
  obtain ⟨i, j, hij, h⟩ := hM fun i =>
    @Functor.monoidalOfComp _ _ _ _ _ _ _ _ _ (𝟭 C) T (m 0) _ _ (m i)
  have h1 (i : Fin (M + 1)) := isMonoidalIso_monoidalOfComp (𝟭 C) T (m 0) (m i)
  exact ⟨i, j, hij, ((h1 i).symm.trans (h.comp_right T (m 0))).trans (h1 j)⟩

end Structures

/-- **Finitely many tensor embeddings.**  Among infinitely many linear tensor embeddings of a fusion
category in another one, over an algebraically closed field of characteristic zero, two are
monoidally isomorphic. -/
theorem exists_isMonoidalIso_of_infinite (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
    {α : Type*} [Infinite α] (T : α → C ⥤ D) (m : ∀ i, (T i).Monoidal) [∀ i, (T i).Full]
    [∀ i, (T i).Faithful] [∀ i, (T i).Additive] [∀ i, (T i).Linear k] :
    ∃ i j, i ≠ j ∧ IsMonoidalIso (T i) (T j) (m i) (m j) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  have (i : α) (a : SimpleClass C) : Simple ((T i).obj a.out) :=
    HigherFusion.simple_obj_of_full_faithful k (T i) a.out
  obtain ⟨M, hM⟩ := exists_bound_isMonoidalIso_id k (C := C)
  -- infinitely many of the embeddings have the same values on the simple objects
  let v (i : α) (a : SimpleClass C) : SimpleClass D := SimpleClass.mk ((T i).obj a.out)
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber v
  let g := Infinite.natEmbedding (v ⁻¹' {s})
  let f (x : Fin (M + 1)) : α := (g x).1
  have hf : Function.Injective f := fun x y h => Fin.ext (g.injective (Subtype.ext h))
  have hplain (x : Fin (M + 1)) : Nonempty (T (f x) ≅ T (f 0)) :=
    (exists_iso_of_forall_out_iso k (T (f x)) (T (f 0)) fun a => ((SimpleClass.mk_eq_mk_iff _ _).1
      (congrFun ((g x).2.trans (g (0 : Fin (M + 1))).2.symm) a)).some).elim fun τ _ => ⟨τ⟩
  obtain ⟨x, y, hxy, h⟩ := exists_isMonoidalIso_of_full_of_faithful hM (T (f 0)) fun x =>
    @Functor.Monoidal.transport _ _ _ _ _ _ (T (f x)) (T (f 0)) (m (f x)) (hplain x).some
  exact ⟨f x, f y, hf.ne hxy, ((isMonoidalIso_transport (m (f x)) (hplain x).some).trans h).trans
    (isMonoidalIso_transport (m (f y)) (hplain y).some).symm⟩

end TensorCat
