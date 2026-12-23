import Canon.Bridge.Proofs.InfinityCat.TheoremA
import Canon.Lemmas.PointedMorita.CutSet
import Canon.Lemmas.SSet.PreorderContraction

/-!
# Cofinal functors from finite sets of cuts

A functor from the finite sets of natural numbers is cofinal if the morphisms from its values can be
extended, one number after the other.

## Main results

* `FactorizationHomology.CutSet.isCofinal_of_extension`
-/

universe u

open CategoryTheory Opposite InfinityCat

namespace FactorizationHomology.CutSet

variable {J : Type u} [Category.{0} J] (Φ : CutSet.{u} ⥤ J)

/-- The morphisms from the values of `Φ` to `y`. -/
def Extension (y : J) : Type := Σ κ : CutSet.{0}, (Φ.obj ⟨κ.cuts, κ.nonempty⟩ ⟶ y)

variable {Φ} {y : J}

/-- A morphism is below its restrictions to smaller sets. -/
instance : Preorder (Extension Φ y) where
  le x x' := ∃ h : x'.1.cuts ⊆ x.1.cuts, Φ.map ⟨h⟩ ≫ x.2 = x'.2
  le_refl x := ⟨subset_rfl, (congrArg (· ≫ x.2) (Φ.map_id _)).trans (Category.id_comp _)⟩
  le_trans x x' x'' := fun ⟨h, e⟩ ⟨h', e'⟩ => ⟨h'.trans h, by
    rw [← e', ← e, ← Category.assoc, ← Φ.map_comp]
    rfl⟩

variable (Φ y) in
/-- The comma category of `Φ` is this ordered set. -/
def toComma : Extension Φ y ⥤ StructuredArrow (op y) Φ.op where
  obj x := StructuredArrow.mk (Y := op (⟨x.1.cuts, x.1.nonempty⟩ : CutSet.{u})) (T := Φ.op) x.2.op
  map {x x'} f := StructuredArrow.homMk (Quiver.Hom.op ⟨(leOfHom f).1⟩)
    (congrArg Quiver.Hom.op (leOfHom f).2)

instance : (toComma Φ y).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun f => ⟨homOfLE ⟨f.right.unop.down, congrArg Quiver.Hom.unop (StructuredArrow.w f)⟩,
    StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj rfl)⟩⟩
  essSurj := ⟨fun X => ⟨⟨⟨X.right.unop.cuts, X.right.unop.nonempty⟩, X.hom.unop⟩, ⟨Iso.refl _⟩⟩⟩

/-- **A criterion for cofinal functors.**  Let a morphism from a value `Φ (κ ∪ {N})` be determined
by its restrictions to `κ` and to `{N}`, and let every object `y` have a morphism from every `Φ {N}`
such that the morphisms from values `Φ κ` with `κ < N` to `y` can be extended by it.  Then `Φᵒᵖ` is
cofinal. -/
theorem isCofinal_of_extension
    (hu : ∀ {κ : CutSet.{u}} {N : ℕ} {y : J} {f g : Φ.obj (add κ.cuts N) ⟶ y},
      Φ.map (κ.left N) ≫ f = Φ.map (κ.left N) ≫ g →
        Φ.map (right κ.cuts N) ≫ f = Φ.map (right κ.cuts N) ≫ g → f = g)
    (ht : ∀ y : J, ∃ t : ∀ N, Φ.obj (add ∅ N) ⟶ y, ∀ (κ : CutSet.{u}) (N : ℕ),
      (∀ k ∈ κ.cuts, k < N) → ∀ g : Φ.obj κ ⟶ y, ∃ f : Φ.obj (add κ.cuts N) ⟶ y,
        Φ.map (κ.left N) ≫ f = g ∧ Φ.map (right κ.cuts N) ≫ f = t N) :
    InfinityCat.IsCofinal (nerveMap Φ.op) := by
  refine isCofinal_nerveMap_of_isContractible.{0, u} _ fun ⟨y⟩ =>
    isContractible_nerve_of_adjunction (toComma Φ y).asEquivalence.toAdjunction
      (SSet.isContractible_iff_isWeakEquivalence_toUnit.1
        (SSet.isContractible_nerve_of_finite fun A hA => ?_))
  obtain ⟨t, ht⟩ := ht y
  obtain ⟨N, hN⟩ := (hA.biUnion fun x _ => x.1.cuts.finite_toSet).bddAbove
  let B : Set (Extension Φ y) := {x | ∀ m ∈ x.1.cuts, m ≤ N}
  choose e he he' using fun x : B => ht ⟨x.1.1.cuts, x.1.1.nonempty⟩ (N + 1)
    (fun m hm => Nat.lt_succ_of_le (x.2 m hm)) x.1.2
  let E : B →o Extension Φ y :=
    { toFun := fun x => ⟨add x.1.1.cuts (N + 1), e x⟩
      monotone' := fun x x' ⟨h, hx⟩ => ⟨Finset.insert_subset_insert _ h, hu
        (κ := ⟨x'.1.1.cuts, x'.1.1.nonempty⟩) (by
          rw [he, ← hx, ← he x, ← Category.assoc, ← Category.assoc, ← Φ.map_comp, ← Φ.map_comp]
          rfl) (by
          rw [he', ← he' x, ← Category.assoc, ← Φ.map_comp]
          rfl)⟩ }
  exact ⟨B, ⟨add ∅ (N + 1), t (N + 1)⟩, fun x hx m hm => hN (Set.mem_biUnion hx hm),
    .trans _ E _ (.symm _ _ (.rel _ _ fun x => ⟨_, he x⟩)) (.rel _ _ fun x => ⟨_, he' x⟩)⟩

end FactorizationHomology.CutSet
