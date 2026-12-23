import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMoveChain
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMoveTurn
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpBlock

/-!
# Turns and chains of jumps of blocks

Turns commute with the identification of blocks when they give the turns of the blocks. A chain of
jumps of discs which are blocks of their own commutes with it when at every stage the keys list the
blocks as neighbours.

## Main results

* `Canon.ListedMove.turnValue_blockValueIso`, `Canon.ListedMove.chain_blockValueIso`
-/

open CategoryTheory MonoidalCategory Function

noncomputable section

namespace Canon.ListedMove

universe v u t t' w

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] {a : Mon A}
  {r r' : ℕ} {B : Fin r → List (Fin r')} {G : (Fin r' → A) ⥤ (Fin r → A)}
  (e : ∀ b, tensorListFunctor A (B b) ≅ G ⋙ Pi.eval (fun _ => A) b)

/-- Turns of blocks. -/
theorem turnValue_blockValueIso [BalancedBraided A] {m : Fin r → ℤ} {m' : Fin r' → ℤ}
    (hG : ∀ (X : Fin r' → A) b, G.map (X := X) (Y := X) (fun i => (twistPower (m' i) (X i)).hom) b =
      (twistPower (m b) (G.obj X b)).hom)
    {L : List (Fin r)} {L' : List (Fin r')} (h : L' = L.flatMap B) :
    turnValue a m' L' ≪≫ blockValueIso a e h =
      blockValueIso a e h ≪≫ Functor.isoWhiskerLeft G (turnValue a m L) := by
  ext X : 3
  refine ((blockValueIso a e h).hom.naturality
    (X := X) (Y := X) fun i => (twistPower (m' i) (X i)).hom).trans ?_
  exact congrArg (fun φ => (blockValueIso a e h).hom.app X ≫ (value a L).map φ) (funext (hG X))

variable {ι : Type w} {K : Type t} [LinearOrder K] {K' : Type t'} [LinearOrder K']
  (J : ι → (freeModule a ≅ freeModule a)) (place : Fin r → Option ι → K)
  (place' : Fin r' → Option ι → K') (σ : Fin r → Fin r')
  (lift : (Fin r → Option ι) → Fin r' → Option ι) {t : Fin r → K} {t' : Fin r' → K'}

/-- A chain of jumps of discs which are blocks of their own. -/
theorem chain_blockValueIso (Q : List (Fin r × ι) → (Fin r → Option ι) → Prop)
    (hnext : ∀ b p l o, Q ((b, p) :: l) o →
      Q l (update o b (some p)) ∧ lift (update o b (some p)) = update (lift o) (σ b) (some p) ∧
        B b = [σ b] ∧ ∀ c, c ≠ b → σ b ∉ B c)
    (hkeys : ∀ l o, Q l o →
      keyList (keysOf place' (lift o)) = (keyList (keysOf place o)).flatMap B)
    (ht : keyList t' = (keyList t).flatMap B) :
    ∀ (l : List (Fin r × ι)) (o : Fin r → Option ι) (h : Q l o) (o' : Fin r' → Option ι)
      (eo : o' = lift o),
      chain J place' (l.map fun x => (σ x.1, x.2)) o' t' ≪≫ blockValueIso a e ht =
        blockValueIso a e ((congrArg (fun x => keyList (keysOf place' x)) eo).trans
            (hkeys l o h)) ≪≫
          Functor.isoWhiskerLeft G (chain J place l o t)
  | [], o, h, o', eo => by subst eo; exact braid_blockValueIso e _ ht
  | (b, p) :: l, o, h, o', eo => by
    subst eo
    obtain ⟨h', el, hb, hi⟩ := hnext b p l o h
    have hs := step_blockValueIso (a := a) e (J p) hb hi (hkeys _ _ h)
      ((congrArg (fun x => keyList (keysOf place' x)) el.symm).trans (hkeys _ _ h'))
    simp only [List.map_cons, chain]
    rw [Iso.trans_assoc, chain_blockValueIso Q hnext hkeys ht l _ h' _ el.symm, ← Iso.trans_assoc,
      hs, Iso.trans_assoc]
    congr 1

end Canon.ListedMove

end
