import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.SelectedJumps
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Subfamily
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValue

/-!
# Small moves of selected points

The value of a small move of selected points of a family is that of the move of the family at the
labels of the blocks.

## Main results

* `Canon.GluingPattern.moveValue_subfamily`
-/

open CategoryTheory MonoidalCategory Function

noncomputable section

namespace Canon.GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r r' : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  {B : Fin r → List (Fin r')} {G : (Fin r' → A) ⥤ (Fin r → A)} {S : Fin r' → Fin r}
  {e : ∀ b, tensorListFunctor A (B b) ≅ G ⋙ Pi.eval (fun _ => A) b}

/-- The selected points jump in the order of their indices or in that of the indices selecting
them. -/
theorem chain_subfamily_perm (hJ : P.JumpsExchange J)
    (h : SelectsBlocks S e J (ℝ ×ₗ ℝ)) (c : P.PointFamily r) {f : Fin r → Option (Fin n)}
    (hf : ∀ i, P.CanLand c i (f i)) (t : Fin r' → ℝ ×ₗ ℝ) :
    chain J (P.landKey (P.subfamily S h.injective c)) (jumpList (f ∘ S)) (fun _ => none) t =
      chain J (P.landKey (P.subfamily S h.injective c)) (selectedList B (jumpList f))
        (fun _ => none) t := by
  obtain ⟨hp, hn⟩ := h.selectedList_jumpList_perm f
  refine (chain_perm J (P.landKey (P.subfamily S h.injective c))
    (P.CanLand (P.subfamily S h.injective c))
    (fun o ho => lexKey_injective.comp (P.injective_landing ho))
    (fun i j p q hij _ _ hi hj => hJ.comm _ hij hi hj) hp (fun _ => none) hn (fun _ => trivial)
    fun x hx => ⟨?_, rfl⟩).symm
  have e₁ : f (S x.1) = some x.2 := mem_jumpList.1 (hp.mem_iff.1 hx)
  have e₂ := hf (S x.1)
  rw [e₁] at e₂
  exact e₂

/-- The value of a small move of selected points is that of the move of the family. -/
theorem moveValue_subfamily (hJ : P.JumpsExchange J) (h : SelectsBlocks S e J (ℝ ×ₗ ℝ))
    {c y : P.PointFamily r} {c' y' : P.PointFamily r'} (ec : P.subfamily S h.injective c = c')
    (ey : P.subfamily S h.injective y = y') (hy : y ∈ P.moveNhd c) (hy' : y' ∈ P.moveNhd c')
    (hc : keyList (P.key c') = (keyList (P.key c)).flatMap B)
    (he : keyList (P.key y') = (keyList (P.key y)).flatMap B) :
    moveValue J c' y' ≪≫ blockValueIso a e he =
      blockValueIso a e hc ≪≫ Functor.isoWhiskerLeft G (moveValue J c y) := by
  subst ec ey
  have ej : P.jumps (P.subfamily S h.injective c) (P.subfamily S h.injective y) = P.jumps c y ∘ S :=
    funext (P.jumps_subfamily h.injective hy hy')
  have hchain := h.chain_blockValueIso (P.landKey c) (P.CanLand c)
    (fun o ho => lexKey_injective.comp (P.injective_landing ho)) (P.injective_key y)
    (jumpList (P.jumps c y)) (fun _ => none) (fun _ => trivial)
    (fun x hx => mem_jumpList.1 hx ▸ (canLand_jumps hy x.1).1) (fun _ => none) rfl
  have hperm := chain_subfamily_perm hJ h c (fun i => (canLand_jumps hy i).1)
    (P.key (P.subfamily S h.injective y))
  have hturn := turnValue_blockValueIso (a := a) e
    (h.map_twistPower (turns c y)) hc
  have key : ∀ {U U' : (Fin r' → A) ⥤ (actionMonad a A).Algebra}
      {V V' : (Fin r → A) ⥤ (actionMonad a A).Algebra} {t : U ≅ U} {p : U ≅ U'}
      {t₀ : V ≅ V} {p₀ : V ≅ V'} {b : U ≅ G ⋙ V}
      {b' : U' ≅ G ⋙ V'},
      t ≪≫ b = b ≪≫ Functor.isoWhiskerLeft _ t₀ → p ≪≫ b' = b ≪≫ Functor.isoWhiskerLeft _ p₀ →
        (t ≪≫ p) ≪≫ b' = b ≪≫ Functor.isoWhiskerLeft _ (t₀ ≪≫ p₀) := by
    intro U U' V V' t p t₀ p₀ b b' h₁ h₂
    rw [Iso.trans_assoc, h₂, ← Iso.trans_assoc, h₁, Iso.trans_assoc, Functor.isoWhiskerLeft_trans]
  refine key hturn ?_
  rw [ej, hperm]
  exact hchain

end Canon.GluingPattern

end
