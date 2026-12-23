/-
The moves of framed tangles keep the reading up to front boundary equivalence.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwistFactor
import Canon.Lemmas.StatementNotions.RelativeCobordism.CurledCircle
import Canon.Lemmas.StatementNotions.RelativeCobordism.Drawn

/-!
# The moves keep the reading

Framed tangles joined by isotopies with fixed ends, reversals of closed components and twist moves
are read as classes of Kirby diagrams that are front boundary equivalent.

Route: a twist pair factors through a circle twisted with some strands, whose reading is blown
down.

## Main results

* `StatementNotions.KirbyReading.frontBoundaryRel_of_eqvGen`: the moves keep the reading up to front
  boundary equivalence.
-/

open CategoryTheory MonoidalCategory
open FiniteTypeFoundations.RelativeKirby (IsTwistPair TangleMove)
open TangleB (RibbonCat FramedHom)
open TangleB.RibbonCat (ofList)
open Kirby Kirby.KirbyTangleCat

noncomputable section

namespace StatementNotions

/-- Reversing twice is the identity. -/
theorem reverse_reverse_circles {a c : ℕ} (T : FramedTangleB a c) (r : Fin c → Bool) :
    (T.reverse (fun _ => false) r).reverse (fun _ => false) r = T := by
  have h : ∀ b t, TangleB.negParam b (TangleB.negParam b t) = t := fun b t => by
    cases b <;> simp [TangleB.negParam]
  refine FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun _ _ => rfl) fun j t => ?_)
    (fun _ _ => rfl) fun j t => ?_
  · exact congrArg (T.circle j) (h (r j) t)
  · exact congrArg (T.circleFrame j) (h (r j) t)

namespace KirbyReading

variable {a k k' s t : ℕ} {x y : KirbyTangleCat.mk s ⟶ KirbyTangleCat.mk t}

/-- Front boundary equivalence of heterogeneously equal classes. -/
theorem frontBoundaryRel_of_heq {A A' B B' : KirbyTangleCat} {f g : A ⟶ B} {f' g' : A' ⟶ B'}
    (hA : A = A') (hB : B = B') (hf : HEq f f') (hg : HEq g g') (h : FrontBoundaryRel f' g') :
    FrontBoundaryRel f g := by
  subst hA hB hf hg
  exact h

/-- **A twist move keeps the reading** up to front boundary equivalence. -/
theorem exists_isReadAs_of_isTwistPair {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k}
    (h : IsTwistPair S S') :
    (∀ x : KirbyTangleCat.mk s ⟶ KirbyTangleCat.mk t, IsReadAs S x →
      ∃ y, IsReadAs S' y ∧ FrontBoundaryRel x y) ∧
    ∀ y : KirbyTangleCat.mk s ⟶ KirbyTangleCat.mk t, IsReadAs S' y →
      ∃ x, IsReadAs S x ∧ FrontBoundaryRel y x := by
  obtain ⟨r, ε, v, t', w, p, L, U, hε, hS, hS'⟩ := h.exists_factorisation
  obtain ⟨b, rfl⟩ : ∃ b : Bool, ε = if b then 1 else -1 := by
    rcases hε with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  have hc : FrontBoundaryRel
      (reading.map (RibbonCat.twistedCircle (if b then 1 else -1) w ▷ ofList p)) (𝟙 _) := by
    refine frontBoundaryRel_of_heq (reading_obj_tensor _ _) (reading_obj_tensor _ _)
      (reading_whiskerRight _ _) (id_heq (reading_obj_tensor _ _)) ?_
    rw [← id_whiskerRight, ← tensorHom_id, ← tensorHom_id]
    exact (frontBoundaryRel_reading_twistedCircle b w).tensor (.refl _)
  have hLU : FrontBoundaryRel
      (reading.map (L ≫ RibbonCat.twistedCircle (if b then 1 else -1) w ▷ ofList p ≫ U))
      (reading.map (L ≫ U)) := by
    have h := (FrontBoundaryRel.refl (reading.map L)).comp (hc.comp (.refl (reading.map U)))
    rw [Category.id_comp] at h
    rw [reading.map_comp, reading.map_comp, reading.map_comp]
    exact h
  constructor
  · intro x hx
    obtain ⟨rfl, rfl, e⟩ := (hx.reverse (fun _ => false) r).heq hS
    obtain rfl := eq_of_heq e
    exact ⟨_, ⟨_, _, _, rfl, rfl, hS', HEq.rfl⟩, hLU⟩
  · intro y hy
    obtain ⟨rfl, rfl, e⟩ := hy.heq hS'
    obtain rfl := eq_of_heq e
    have hx := IsReadAs.reverse ⟨_, _, _, rfl, rfl, hS, HEq.rfl⟩ (fun _ => false) r
    rw [reverse_reverse_circles] at hx
    exact ⟨_, hx, frontBoundaryRel_symm hLU⟩

/-- **The moves keep the reading** up to front boundary equivalence. -/
theorem frontBoundaryRel_of_eqvGen {S : FramedTangleB a k} {S' : FramedTangleB a k'}
    (h : Relation.EqvGen TangleMove ⟨k, S⟩ ⟨k', S'⟩) (hx : IsReadAs S x) (hy : IsReadAs S' y) :
    FrontBoundaryRel x y := by
  suffices key : ∀ p q : Σ k, FramedTangleB a k, Relation.EqvGen TangleMove p q →
      (∀ x : KirbyTangleCat.mk s ⟶ KirbyTangleCat.mk t, IsReadAs p.2 x →
        ∃ y, IsReadAs q.2 y ∧ FrontBoundaryRel x y) ∧
      ∀ y : KirbyTangleCat.mk s ⟶ KirbyTangleCat.mk t, IsReadAs q.2 y →
        ∃ x, IsReadAs p.2 x ∧ FrontBoundaryRel y x by
    obtain ⟨y', hy', hr⟩ := (key _ _ h).1 x hx
    exact hy'.eq hy ▸ hr
  intro p q h
  induction h with
  | rel p q h =>
    cases h with
    | isotopy r h =>
      refine ⟨fun x hx => ⟨x, ?_, .refl _⟩, fun y hy => ⟨y, ?_, .refl _⟩⟩
      · exact (hx.reverse (fun _ => false) r).of_freeEndIsotopic h.isotopic.freeEndIsotopic
      · have hy' := (hy.of_freeEndIsotopic h.isotopic.freeEndIsotopic.symm).reverse
          (fun _ => false) r
        rwa [reverse_reverse_circles] at hy'
    | twist h => exact exists_isReadAs_of_isTwistPair h
  | refl p => exact ⟨fun x hx => ⟨x, hx, .refl _⟩, fun x hx => ⟨x, hx, .refl _⟩⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' =>
    constructor
    · intro x hx
      obtain ⟨y, hy, hr⟩ := ih.1 x hx
      obtain ⟨z, hz, hr'⟩ := ih'.1 y hy
      exact ⟨z, hz, frontBoundaryRel_trans hr hr'⟩
    · intro z hz
      obtain ⟨y, hy, hr⟩ := ih'.2 z hz
      obtain ⟨x, hx, hr'⟩ := ih.2 y hy
      exact ⟨x, hx, frontBoundaryRel_trans hr hr'⟩

end KirbyReading

end StatementNotions

end
