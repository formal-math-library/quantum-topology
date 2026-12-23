/-
Finitely many braided G-crossed structures on a fixed fusion category.
-/
import Canon.Lemmas.TensorCat.GCrossed.GradingFinite
import Canon.Lemmas.TensorCat.GCrossed.TwistedHalfBraidingFinite
import Canon.Lemmas.TensorCat.GCrossed.MonoidalAutFinite
import Canon.Lemmas.TensorCat.GCrossed.AutoequivalenceFinite
import Canon.Lemmas.TensorCat.GCrossed.IdentityWitness
import Canon.Lemmas.TensorCat.GCrossed.Pigeonhole

/-!
# Finitely many braided G-crossed structures on a fixed fusion category

Let `C` be a fusion category over an algebraically closed field `k` of characteristic zero and
`G` a finite group.  Up to equivalence of braided `G`-crossed categories there are only finitely
many braided `G`-crossed structures on `C`
(`TensorCat.BraidedGCrossed.exists_bound_isEquivalent`): for some `K`, among `K + 1` of them
two are equivalent, by the identity functor.

The structures are sorted three times.

* By the grading, of which there are finitely many (`TensorCat.Grading.finite`), and by the
  classes of the monoidal autoequivalences `T_g` up to monoidal isomorphism, of which there are
  finitely many (`TensorCat.exists_bound_isMonoidalIso_equivalence`): this is the relation
  `TensorCat.BraidedGCrossed.SameShape`, with boundedly many classes
  (`TensorCat.BraidedGCrossed.exists_bound_sameShape`).
* For the structures of the shape of a reference structure `S₀`, choose monoidal isomorphisms
  `e_g : T_g ≅ T⁰_g`.  The isomorphisms `γ_{g,h}` carried to the functors `T⁰` are monoidal
  isomorphisms `T⁰_g T⁰_h ≅ T⁰_{gh}`, of which there are finitely many
  (`TensorCat.finite_setOf_isMonoidal_iso`); the crossed braidings `c_{X,-}` of the simple
  representatives, composed with `e_g`, are half-braidings twisted by `T⁰_g`, of which there
  are finitely many (`TensorCat.finite_setOf_isTwistedHalfBraiding`).
* Two structures with the same data are equivalent
  (`TensorCat.BraidedGCrossed.isEquivalent_of_iso`).
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Two braided `G`-crossed structures on a category have the same shape when they have the same
grading and, for every `g`, monoidally isomorphic functors `T_g`. -/
def SameShape (S S' : BraidedGCrossed k G C) : Prop :=
  S.grading = S'.grading ∧ ∀ g : G,
    IsMonoidalIso (S.action.F g) (S'.action.F g) (S.action.monoidal g) (S'.action.monoidal g)

/-- Having the same shape is symmetric. -/
theorem SameShape.symm {S S' : BraidedGCrossed k G C} (h : S.SameShape S') : S'.SameShape S :=
  ⟨h.1.symm, fun g => (h.2 g).symm⟩

/-- The functors of the action of a braided `G`-crossed structure are additive. -/
theorem additive_action (S : BraidedGCrossed k G C) (g : G) : (S.action.F g).Additive :=
  ⟨fun {_ _ f f'} => S.map_add g f f'⟩

/-- The functors of the action of a braided `G`-crossed structure are linear. -/
theorem linear_action (S : BraidedGCrossed k G C) (g : G) : Functor.Linear k (S.action.F g) :=
  ⟨fun f a => S.map_smul g a f⟩

section Shape

variable (k) (G) (C) [IsAlgClosed k] [CharZero k] [Finite G] [IsFusion k C]

/-- **Boundedly many shapes.**  Among sufficiently many braided `G`-crossed structures on a
fusion category two have the same shape. -/
theorem exists_bound_sameShape :
    ∃ B : ℕ, ∀ S : Fin (B + 1) → BraidedGCrossed k G C,
      ∃ i j, i ≠ j ∧ (S i).SameShape (S j) := by
  classical
  -- representatives of the additive linear monoidal autoequivalences
  let AE := {p : Σ T : C ⥤ C, T.Monoidal //
    p.1.IsEquivalence ∧ p.1.Additive ∧ Functor.Linear k p.1}
  let r : AE → AE → Prop := fun p q => IsMonoidalIso p.1.1 q.1.1 p.1.2 q.1.2
  obtain ⟨M, hM⟩ := exists_bound_isMonoidalIso_equivalence k (C := C)
  obtain ⟨m, y, hy⟩ := exists_fin_forall_exists_rel r M fun f =>
    hM (fun i => (f i).1.1) (fun i => (f i).1.2) (fun i => (f i).2.1) (fun i => (f i).2.2.1)
      fun i => (f i).2.2.2
  have hy' : ∀ x : AE, ∃ p, r (y p) x := fun x => by
    obtain ⟨p, hp | hp⟩ := hy x
    · exact ⟨p, hp.symm⟩
    · exact ⟨p, hp⟩
  choose cls hcls using hy'
  let ae : BraidedGCrossed k G C → G → AE := fun S g =>
    ⟨⟨S.action.F g, S.action.monoidal g⟩, S.action.isEquivalence g, S.additive_action g,
      S.linear_action g⟩
  have := Grading.finite k (G := G) (C := C)
  have := Fintype.ofFinite (Grading G C × (G → Fin m))
  refine ⟨Fintype.card (Grading G C × (G → Fin m)), fun S => ?_⟩
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨(S i).grading, fun g => cls (ae (S i) g)⟩ : Grading G C × (G → Fin m)))
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  refine ⟨i, j, hij, congrArg Prod.fst h, fun g => ?_⟩
  have h1 := hcls (ae (S i) g)
  have h2 := hcls (ae (S j) g)
  have h3 : cls (ae (S i) g) = cls (ae (S j) g) := congrFun (congrArg Prod.snd h) g
  rw [h3] at h1
  exact h1.symm.trans h2

omit [CharZero k] in
/-- **Finitely many structures of a given shape.**  Among sufficiently many braided `G`-crossed
structures on a fusion category with the shape of a given one, two are equivalent. -/
theorem exists_bound_isEquivalent_of_sameShape (S₀ : BraidedGCrossed k G C) :
    ∃ K : ℕ, ∀ S : Fin (K + 1) → BraidedGCrossed k G C, (∀ i, S₀.SameShape (S i)) →
      ∃ i j, i ≠ j ∧ (S i).IsEquivalent (S j) := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨deg, hdeg⟩ := Grading.exists_degree k S₀.grading
  -- the two finite sets in which the data of a structure lie
  let Γset : ∀ p : G × G,
      Set (S₀.action.F p.2 ⋙ S₀.action.F p.1 ≅ S₀.action.F (p.1 * p.2)) :=
    fun p => {ε | NatTrans.IsMonoidal ε.hom}
  have hΓ : ∀ p, Finite (Γset p) := fun p => by
    have := S₀.additive_action (k := k) (p.1 * p.2)
    exact (finite_setOf_isMonoidal_iso k _ _).to_subtype
  let Hset : ∀ a : SimpleClass C,
      Set (∀ Y : C, a.out ⊗ Y ⟶ (S₀.action.F (deg a)).obj Y ⊗ a.out) :=
    fun a => {β | IsTwistedHalfBraiding a.out (S₀.action.F (deg a)) β}
  have hH : ∀ a, Finite (Hset a) := fun a =>
    (finite_setOf_isTwistedHalfBraiding k a.out (S₀.action.F (deg a))).to_subtype
  have := Fintype.ofFinite ((∀ p : G × G, Γset p) × (∀ a : SimpleClass C, Hset a))
  refine ⟨Fintype.card ((∀ p : G × G, Γset p) × (∀ a : SimpleClass C, Hset a)),
    fun S hS => ?_⟩
  -- monoidal isomorphisms from the functors of the reference structure
  have hex : ∀ (i : Fin _) (g : G), ∃ e : S₀.action.F g ≅ (S i).action.F g,
      NatTrans.IsMonoidal e.hom := fun i g => (hS i).2 g
  choose e he using hex
  have hd : ∀ i a, (S i).grading.component (deg a) a.out := fun i a => (hS i).1 ▸ hdeg a
  -- the data of the structure `S i`
  let Γ : ∀ (i : Fin _) (p : G × G), Γset p := fun i p =>
    ⟨Functor.isoWhiskerRight (e i p.2) (S₀.action.F p.1) ≪≫
      Functor.isoWhiskerLeft ((S i).action.F p.2) (e i p.1) ≪≫ (S i).action.γ p.1 p.2 ≪≫
      (e i (p.1 * p.2)).symm, by
        have := he i p.1
        have := he i p.2
        have := he i (p.1 * p.2)
        change NatTrans.IsMonoidal _
        simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
          Iso.symm_hom]
        infer_instance⟩
  let β : ∀ (i : Fin _) (a : SimpleClass C), Hset a := fun i a =>
    ⟨fun Y => ((S i).braiding (deg a) a.out (hd i a) Y).hom ≫
      (e i (deg a)).inv.app Y ▷ a.out, by
        have := he i (deg a)
        have : NatTrans.IsMonoidal (e i (deg a)).symm.hom :=
          inferInstanceAs (NatTrans.IsMonoidal (e i (deg a)).inv)
        exact ((S i).isTwistedHalfBraiding (deg a) a.out (hd i a)).comp_iso (e i (deg a)).symm⟩
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => ((Γ i, β i) : (∀ p : G × G, Γset p) × (∀ a : SimpleClass C, Hset a)))
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have hΓij : ∀ (g h' : G) (X : C),
      (S₀.action.F g).map ((e i h').hom.app X) ≫
          (e i g).hom.app (((S i).action.F h').obj X) ≫
          ((S i).action.γ g h').hom.app X ≫ (e i (g * h')).inv.app X =
        (S₀.action.F g).map ((e j h').hom.app X) ≫
          (e j g).hom.app (((S j).action.F h').obj X) ≫
          ((S j).action.γ g h').hom.app X ≫ (e j (g * h')).inv.app X := fun g h' X => by
    have h1 := congrArg (fun ε : S₀.action.F h' ⋙ S₀.action.F g ≅ S₀.action.F (g * h') =>
      ε.hom.app X) (congrArg Subtype.val (congrFun (congrArg Prod.fst h) (g, h')))
    simpa [Γ] using h1
  have hβij : ∀ (a : SimpleClass C) (Y : C),
      ((S i).braiding (deg a) a.out (hd i a) Y).hom ≫ (e i (deg a)).inv.app Y ▷ a.out =
        ((S j).braiding (deg a) a.out (hd j a) Y).hom ≫ (e j (deg a)).inv.app Y ▷ a.out :=
    fun a Y => congrFun (congrArg Subtype.val (congrFun (congrArg Prod.snd h) a)) Y
  have hgr : (S i).grading = (S j).grading := (hS i).1.symm.trans (hS j).1
  refine ⟨i, j, hij, isEquivalent_of_iso k (S i) (S j) hgr
    (fun g => (e i g).symm ≪≫ e j g) (fun g => ?_) (fun g h' X => ?_) (fun a g ha Y => ?_)⟩
  · have := he i g
    have := he j g
    simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  · have n := (e j g).hom.naturality ((e i h').inv.app X ≫ (e j h').hom.app X)
    have key := hΓij g h' X
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    rw [← cancel_epi ((S₀.action.F g).map ((e i h').hom.app X) ≫
      (e i g).hom.app (((S i).action.F h').obj X)), ← cancel_mono ((e j (g * h')).inv.app X)]
    simp only [Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc, Category.comp_id]
    rw [key, ← reassoc_of% n, ← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]
  · obtain rfl : g = deg a :=
      (S i).grading.eq_of_mem_of_mem (Simple.not_isZero _) ha (hd i a)
    have key := hβij a Y
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, comp_whiskerRight]
    rw [reassoc_of% key, ← comp_whiskerRight, Iso.inv_hom_id_app, id_whiskerRight,
      Category.comp_id]

/-- **Finitely many braided `G`-crossed structures on a fusion category.**  Let `C` be a fusion
category over an algebraically closed field of characteristic zero and `G` a finite group.
Some bound `K` exists such that among `K + 1` braided `G`-crossed structures on `C` two are
equivalent. -/
theorem exists_bound_isEquivalent :
    ∃ K : ℕ, ∀ S : Fin (K + 1) → BraidedGCrossed k G C,
      ∃ i j, i ≠ j ∧ (S i).IsEquivalent (S j) := by
  obtain ⟨B, hB⟩ := exists_bound_sameShape k G C
  exact exists_bound_of_forall_exists_bound SameShape (fun S S' => S.IsEquivalent S')
    (fun _ _ h => h.symm) B hB fun S₀ => exists_bound_isEquivalent_of_sameShape k G C S₀

end Shape

end BraidedGCrossed

end TensorCat
