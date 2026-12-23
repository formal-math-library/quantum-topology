import Canon.Other.Proofs.Lemmas.Knot.Tangle.NestedGluing

/-!
# Gluings with corresponding paths

Two gluings of pairings into arc diagrams whose places are mapped to each other, compatibly with
the steps and back up to classes, have the same paths and as many loops.

## Main results

* `Canon.ArcCode.pathPartner_of_map`: the paths correspond;
* `Canon.ArcCode.card_loops_of_maps`: the loops are as many.
-/

namespace Canon.ArcCode

open Function Sum Relation

variable {d d' : ℕ} {k : Fin d → ℕ} {k' : Fin d' → ℕ} {l l' : ℕ}
  {A : Fin d → Type*} {A' : Fin d' → Type*}
  {D : ArcCode k l} {D' : ArcCode k' l'} {e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))}
  {e' : ∀ i, Equiv.Perm (A' i ⊕ Fin (k' i))} {f : GluePlace k l A → GluePlace k' l' A'}
  {g : GluePlace k' l' A' → GluePlace k l A}

/-- A map that sends each step to related places sends related places to related places. -/
theorem glueSetoid_map (harc : ∀ x, D'.glueSetoid e' (f x) (f (D.glueArc e x)))
    (hswap : ∀ x, D'.glueSetoid e' (f x) (f (glueSwap x))) {x y : GluePlace k l A}
    (h : D.glueSetoid e x y) : D'.glueSetoid e' (f x) (f y) := by
  refine (Setoid.eqvGen_le (s := (D'.glueSetoid e').comap f) ?_ : D.glueSetoid e ≤ _) h
  rintro a b (rfl | rfl)
  exacts [harc a, hswap a]

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (A' i)]
  [∀ i, DecidableEq (A' i)] (he : ∀ i x, e i (e i x) = x) (he' : ∀ i x, e' i (e' i x) = x)
  (hne : ∀ i x, e i x ≠ x) (hne' : ∀ i x, e' i x ≠ x)
  (harc : ∀ x, D'.glueSetoid e' (f x) (f (D.glueArc e x)))
  (hswap : ∀ x, D'.glueSetoid e' (f x) (f (glueSwap x)))
  (ρ : Remaining l A ≃ Remaining l' A')
  (hρ : ∀ a, D'.glueSetoid e' (f (remainingIncl k a)) (remainingIncl k' (ρ a)))

include harc hswap hρ in
/-- A map of the places carries paths to paths. -/
theorem pathPartner_of_map (a : Remaining l A) :
    D'.pathPartner he' hne' (ρ a) = ρ (D.pathPartner he hne a) := by
  obtain ⟨h₁, h₂⟩ := D.pathJoins_pathPartner he hne a
  refine (D'.pathPartner_eq_iff he' hne').2
    ⟨fun h => h₁ (ρ.injective h), (D'.mem_glueClass_iff he').2 ?_⟩
  exact .trans _ _ _ (.symm _ _ (hρ a))
    (.trans _ _ _ (glueSetoid_map harc hswap ((D.mem_glueClass_iff he).1 h₂)) (hρ _))

include he he' harc hswap hρ in
/-- Maps in both directions that are inverse up to classes leave the number of loops. -/
theorem card_loops_of_maps (harc' : ∀ y, D.glueSetoid e (g y) (g (D'.glueArc e' y)))
    (hswap' : ∀ y, D.glueSetoid e (g y) (g (glueSwap y)))
    (hfg : ∀ y, D'.glueSetoid e' (f (g y)) y) (hgf : ∀ x, D.glueSetoid e (g (f x)) x) :
    (D'.loops e').card = (D.loops e).card := by
  rw [D.card_loops_eq he, D'.card_loops_eq he']
  let E : Quotient (D.glueSetoid e) ≃ Quotient (D'.glueSetoid e') :=
    { toFun := Quotient.map' f fun _ _ h => glueSetoid_map harc hswap h
      invFun := Quotient.map' g fun _ _ h => glueSetoid_map harc' hswap' h
      left_inv := by rintro ⟨x⟩; exact Quotient.sound (hgf x)
      right_inv := by rintro ⟨y⟩; exact Quotient.sound (hfg y) }
  refine (Nat.card_congr (E.subtypeEquiv fun c => ?_)).symm
  have key : ∀ a, E (Quotient.mk _ (remainingIncl k a)) =
      Quotient.mk _ (remainingIncl k' (ρ a)) := fun a => Quotient.sound (hρ a)
  refine ⟨fun h b hb => ?_, fun h a ha => h (ρ a) ?_⟩
  · refine h (ρ.symm b) (E.injective ?_)
    rw [key, Equiv.apply_symm_apply, hb]
  · rw [← key, ha]

end Canon.ArcCode
