import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder
import Canon.Lemmas.StatementNotions.Supercohomology.ReducedPairs

/-!
# Topological orders with emergent fermions and reduced classes of `sW`

The topological orders with emergent fermions and a gapped boundary are classified by finite
supergroups with a reduced class of the spectrum `sW` whose anomaly is trivial exactly when they are
classified by finite supergroups with a supercohomology class modulo the point.

The reduced classes enter through their properties alone: supercohomology classes modulo the point
embed into them, compatibly with isomorphisms of supergroups, and the image consists of the classes
whose anomaly is trivial.  These properties are hypotheses here.
-/

open CategoryTheory HigherFusion

namespace StatementNotions

open Bicategory in
/-- A linear braided monoidal 2-category has a **gapped boundary** when it is the Drinfeld centre of a
fusion 2-category, that of the operators on the boundary. -/
abbrev HasGappedBoundary.{w, v, u} {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear ℂ (a ⟶ b)] {MB : MonoidalBicategory B}
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors) : Prop :=
  ∃ (C : Type 1) (_ : Bicategory.{0, 1} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
    (_ : ∀ a b : C, Linear ℂ (a ⟶ b)) (MC : MonoidalBicategory C),
    IsFusionTwoCategory ℂ MC ∧ IsLinearDrinfeldCentre Br ℂ MC

/-- A classification of topological orders by finite supergroups with a class remains one when the
classes are renamed. -/
theorem exists_orders_of_equiv {K L : FiniteSupergroup.{0} → Type} (b : ∀ S, K S ≃ L S)
    {r : ∀ S S', FiniteSupergroup.Iso S S' → K S → K S' → Prop}
    {r' : ∀ S S', FiniteSupergroup.Iso S S' → L S → L S' → Prop}
    (hr : ∀ S S' e x y, r S S' e x y ↔ r' S S' e (b S x) (b S' y))
    (h : ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic → K S → TopologicalOrder,
      (∀ S hS ω, HasGappedBoundary (Φ S hS ω).braiding ∧
        HasPointParticles ℂ (Φ S hS ω).monoidal S) ∧
      (∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasEmergentFermions ℂ A.monoidal →
        ∃ S hS ω, AreBraidedEquivalent ℂ A.braiding (Φ S hS ω).braiding) ∧
      ∀ S hS ω S' hS' ω',
        AreBraidedEquivalent ℂ (Φ S hS ω).braiding (Φ S' hS' ω').braiding ↔ ∃ e, r S S' e ω ω') :
    ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic → L S → TopologicalOrder,
      (∀ S hS ω, HasGappedBoundary (Φ S hS ω).braiding ∧
        HasPointParticles ℂ (Φ S hS ω).monoidal S) ∧
      (∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasEmergentFermions ℂ A.monoidal →
        ∃ S hS ω, AreBraidedEquivalent ℂ A.braiding (Φ S hS ω).braiding) ∧
      ∀ S hS ω S' hS' ω', AreBraidedEquivalent ℂ (Φ S hS ω).braiding (Φ S' hS' ω').braiding ↔
        ∃ e, r' S S' e ω ω' := by
  obtain ⟨Φ, h1, h2, h3⟩ := h
  refine ⟨fun S hS ω => Φ S hS ((b S).symm ω), fun S hS ω => h1 S hS _, fun A hA hA' => ?_,
    fun S hS ω S' hS' ω' => (h3 _ _ _ _ _ _).trans (exists_congr fun e => ?_)⟩
  · obtain ⟨S, hS, ω, hω⟩ := h2 A hA hA'
    obtain ⟨x, rfl⟩ := (b S).symm.surjective ω
    exact ⟨S, hS, x, hω⟩
  · rw [hr, (b S).apply_symm_apply, (b S').apply_symm_apply]

namespace SuperWittTheory.Delooping

variable {R : FiniteSupergroup.{0} → Type} {P : ∀ S, R S → Prop}
  {i : ∀ S, SupercohomologyModPoint S → R S}
  {pull : ∀ S S', FiniteSupergroup.Iso S S' → R S' → R S}
  (hi : ∀ S, Function.Injective (i S))
  (hr : ∀ S x, P S x ↔ ∃ a, i S a = x)
  (hn : ∀ S S' (e : FiniteSupergroup.Iso S S') (ω' : SupercohomologyModPoint S'),
    i S (SupercohomologyModPoint.pullback ⟨e.1.toMonoidHom, e.2⟩ ω') = pull S S' e (i S' ω'))

include hi hr hn

/-- Supercohomology classes modulo the point are the reduced classes without an anomaly.  An
isomorphism of supergroups carries one class to another exactly when it carries the reduced class of
the one to that of the other. -/
theorem exists_equiv_anomalyFreeClass :
    ∃ b : ∀ S, SupercohomologyModPoint S ≃ {x : R S // P S x},
      ∀ S S' (e : FiniteSupergroup.Iso S S') (ω : SupercohomologyModPoint S)
        (ω' : SupercohomologyModPoint S'),
        SupercohomologyModPoint.pullback ⟨e.1.toMonoidHom, e.2⟩ ω' = ω ↔
          pull S S' e (b S' ω').1 = (b S ω).1 := by
  refine ⟨fun S => .ofBijective (fun a => Subtype.mk (i S a) ((hr S _).2 ⟨a, rfl⟩))
    ⟨fun a b h => hi S (congrArg Subtype.val h), ?_⟩, fun S S' e ω ω' => ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := (hr S x).1 hx
    exact ⟨a, Subtype.ext ha⟩
  · rw [← (hi S).eq_iff, hn]
    rfl

/-- **The classification by reduced classes of `sW`.**  The topological orders with emergent
fermions and a gapped boundary are classified by finite supergroups with a supercohomology class
modulo the point exactly when they are classified by finite supergroups with a reduced class of `sW`
whose anomaly is trivial. -/
theorem exists_orders_iff :
    (∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic → SupercohomologyModPoint S →
        TopologicalOrder,
      (∀ S hS ω, HasGappedBoundary (Φ S hS ω).braiding ∧
        HasPointParticles ℂ (Φ S hS ω).monoidal S) ∧
      (∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasEmergentFermions ℂ A.monoidal →
        ∃ S hS ω, AreBraidedEquivalent ℂ A.braiding (Φ S hS ω).braiding) ∧
      ∀ S hS ω S' hS' ω',
        AreBraidedEquivalent ℂ (Φ S hS ω).braiding (Φ S' hS' ω').braiding ↔
          ∃ e : FiniteSupergroup.Iso S S',
            SupercohomologyModPoint.pullback ⟨e.1.toMonoidHom, e.2⟩ ω' = ω) ↔
    ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic → {x : R S // P S x} → TopologicalOrder,
      (∀ S hS x, HasGappedBoundary (Φ S hS x).braiding ∧
        HasPointParticles ℂ (Φ S hS x).monoidal S) ∧
      (∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasEmergentFermions ℂ A.monoidal →
        ∃ S hS x, AreBraidedEquivalent ℂ A.braiding (Φ S hS x).braiding) ∧
      ∀ S hS x S' hS' x',
        AreBraidedEquivalent ℂ (Φ S hS x).braiding (Φ S' hS' x').braiding ↔
          ∃ e : FiniteSupergroup.Iso S S',
            pull S S' e x'.1 = x.1 := by
  obtain ⟨b, hb⟩ := exists_equiv_anomalyFreeClass hi hr hn
  refine ⟨exists_orders_of_equiv b fun S S' e x y => hb S S' e x y,
    exists_orders_of_equiv (fun S => (b S).symm) fun S S' e x y => ?_⟩
  rw [hb, (b S).apply_symm_apply, (b S').apply_symm_apply]

end SuperWittTheory.Delooping

end StatementNotions
