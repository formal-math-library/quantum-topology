/-
Relations that do not follow from the axioms of a Habiro Hopf algebra.
-/
import Canon.Lemmas.FurtherTheory.HabiroHopf.Universal
import Canon.Lemmas.StatementNotions.HabiroHopf.Pairs

/-!
# Relations that do not follow from the axioms of a Habiro Hopf algebra

Words that are congruent in the free category agree in the pairs over the symmetric group on three
letters, whose braiding is not symmetric.

* `StatementNotions.FreeHabiroHopfCat.braid_not_congr_braidInv`: the crossing is not its inverse.
* `StatementNotions.FreeHabiroHopfCat.mul_not_comm`: the product is not commutative.
* `StatementNotions.FreeHabiroHopfCat.cocommutative_braid_not_congr`: `(h0)` with the other crossing.
* `StatementNotions.FreeHabiroHopfCat.antipode_braidInv_not_congr`: `(h9)` with the other crossing.
* `StatementNotions.FreeHabiroHopfCat.copairing_exchange_not_congr`: `(h5)` with the ribbon element
  and its inverse exchanged.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.CrossedSetRel
open scoped MonObj ComonObj HopfObj

namespace StatementNotions.FreeHabiroHopfCat

open PROB HabiroHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- Congruent words agree in every Habiro Hopf algebra. -/
theorem interp_eq (A : HabiroHopfObj X) {a b : ℕ} {f g : Word Op a b} (h : Congr Relation f g) :
    Word.interp X A.opInterp f = Word.interp X A.opInterp g :=
  Word.interp_congr X A.opInterp (fun hr => A.interp_relation _ _ _ _ hr) h

theorem braid_not_congr_braidInv : ¬ Congr Relation (.braid 1 1) (.braidInv 1 1) := fun h => by
  have e := interp_eq (pairHabiro (Equiv.Perm (Fin 3))) h
  rw [interp_braid_one, interp_braidInv_one] at e
  exact pairs_braiding_ne_inv ((cancel_mono _).1 ((cancel_epi _).1 e))

/-- If the product is commutative as a word, it is so in every Habiro Hopf algebra. -/
theorem mul_comm_of_congr (A : HabiroHopfObj X) (h : Congr Relation ((Word.braid 1 1).comp μw) μw) :
    letI := A.hopf
    (β_ X X).hom ≫ μ[X] = μ[X] := by
  let := A.hopf
  refine (cancel_epi ((λ_ X).hom ▷ X)).1 ((cancel_mono (λ_ X).inv).1 ?_)
  refine (?_ : _ = Word.interp X A.opInterp _).trans ((interp_eq A h).trans ?_)
  all_goals simp only [↓interp_braid_one, Word.interp, opInterp]
  all_goals monoidal

theorem mul_not_comm : ¬ Congr Relation ((Word.braid 1 1).comp μw) μw := fun h => by
  have e : (β_ (pairs (Equiv.Perm (Fin 3))) _).hom ≫ pairMul = pairMul :=
    mul_comm_of_congr (pairHabiro (Equiv.Perm (Fin 3))) h
  have := congrArg (fun r => Hom.rel r
    (((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 3) 1), ((1 : Equiv.Perm (Fin 3)),
      Equiv.swap (1 : Fin 3) 2))
    ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)) e
  simp [smul_pairs] at this
  revert this
  decide

/-- If `(h0)` with the crossing in place of its inverse follows from the axioms, it holds in every
Habiro Hopf algebra. -/
theorem cocommutative_braid_of_congr (A : HabiroHopfObj X)
    (h : Congr Relation (splitWord.comp (adjointWord.tensor iw))
      ((Δw.tensor iw).comp ((iw.tensor adjointWord).comp (Word.braid 1 1)))) :
    letI := A.hopf
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAction X ▷ X =
      Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAction X ≫ (β_ X X).hom := by
  let := A.hopf
  refine (cancel_epi ((λ_ X).hom ▷ X)).1 ((cancel_mono ((λ_ X).inv ▷ X)).1 ?_)
  refine (?_ : _ = Word.interp X A.opInterp _).trans ((interp_eq A h).trans ?_)
  all_goals simp only [↓interp_braid_one, Word.interp, opInterp, adjointAction, tpowAdd, tpow,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  all_goals monoidal

/-- The two sides of `(h0)` with the braiding at the pairs `(a, b)` and `(1, d)`. -/
theorem conj_eq_of_cocommutative_braid {G : Type} [Group G] (e : letI := pairHopf (G := G)
      (pairComul (G := G)) ▷ pairs G ≫ (α_ _ _ _).hom ≫ pairs G ◁ (β_ (pairs G) (pairs G)).hom ≫
        (α_ _ _ _).inv ≫ adjointAction (pairs G) ▷ pairs G =
      pairComul ▷ pairs G ≫ (α_ _ _ _).hom ≫ pairs G ◁ adjointAction (pairs G) ≫ (β_ _ _).hom)
    (a b d : G) :
    b * d * b⁻¹ = (b * a * b⁻¹ * a⁻¹) * (b * d * b⁻¹) * (b * a * b⁻¹ * a⁻¹)⁻¹ := by
  have e' := congrArg (fun q => q.rel ((a, b), ((1 : G), d)) (((1 : G), b * d * b⁻¹), (a, b))) e
  simp [smul_pairs, CrossedSetRel.commutator, adjointAction_rel] at e'
  obtain ⟨x, ⟨h₁, h₂⟩, -, -, h₃⟩ := e'.1 ⟨by group, by group⟩
  have h₂' : b * x * b⁻¹ * x⁻¹ = 1 := by
    have := congrArg (·⁻¹) h₂
    simpa [mul_assoc] using this
  rw [h₂, h₂'] at h₁
  obtain rfl : x = 1 := by simpa using h₁
  exact h₃.trans (by group)

theorem cocommutative_braid_not_congr :
    ¬ Congr Relation (splitWord.comp (adjointWord.tensor iw))
      ((Δw.tensor iw).comp ((iw.tensor adjointWord).comp (Word.braid 1 1))) := fun h =>
  absurd (conj_eq_of_cocommutative_braid
    (cocommutative_braid_of_congr (pairHabiro (Equiv.Perm (Fin 3))) h)
    (Equiv.swap 0 1) (Equiv.swap 1 2) (Equiv.swap 0 1)) (by decide)

/-- If `(h9)` with the inverse crossing follows from the axioms, it holds in every Habiro Hopf
algebra. -/
theorem antipode_braidInv_of_congr (A : HabiroHopfObj X)
    (h : Congr Relation (Sw.comp Sw)
      ((iw.tensor ww).comp (((Word.braidInv 1 1).tensor iw).comp (iw.tensor pw)))) :
    letI := A.hopf
    𝒮[X] ≫ 𝒮[X] = (ρ_ X).inv ≫ X ◁ A.copairing ≫ (α_ X X X).inv ≫ (β_ X X).inv ▷ X ≫
      (α_ X X X).hom ≫ X ◁ A.pairing ≫ (ρ_ X).hom := by
  let := A.hopf
  refine (cancel_epi (λ_ X).hom).1 ((cancel_mono (λ_ X).inv).1 ?_)
  refine (?_ : _ = Word.interp X A.opInterp _).trans ((interp_eq A h).trans ?_)
  all_goals simp only [↓interp_braidInv_one, Word.interp, opInterp, tpowAdd, tpow, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  all_goals monoidal

/-- The two sides of `(h9)` with the inverse braiding at the pair `(a, b)`. -/
theorem conj_eq_of_antipode_braidInv {G : Type} [Group G]
    {p : pairs G ⊗ pairs G ⟶ 𝟙_ (CrossedSetRel G)}
    (h : (ρ_ (pairs G)).inv ≫ pairs G ◁ pairCopairing ≫ (α_ _ _ _).inv ≫ p ▷ pairs G ≫
      (λ_ _).hom = 𝟙 (pairs G))
    (e : (pairAntipode (G := G)) ≫ pairAntipode = (ρ_ (pairs G)).inv ≫ pairs G ◁ pairCopairing ≫
      (α_ _ _ _).inv ≫ (β_ (pairs G) (pairs G)).inv ▷ pairs G ≫ (α_ _ _ _).hom ≫
        pairs G ◁ p ≫ (ρ_ _).hom) (a b : G) :
    (b * a * b⁻¹ * a⁻¹) * a * (b * a * b⁻¹ * a⁻¹)⁻¹ =
      (b * a * b⁻¹ * a⁻¹)⁻¹ * a * (b * a * b⁻¹ * a⁻¹) := by
  have q : ∀ x y : G × G, _ := fun x y => congrArg (fun q => q.rel x y) h
  simp at q
  have p' : ∀ a b x y : G, p.rel ((a, b), (x, y)) PUnit.unit ↔
      y * x * y⁻¹ * x⁻¹ * y⁻¹ = a ∧ y * x⁻¹ * y⁻¹ = b := fun a b x y => by
    have e := q a b (y * x * y⁻¹ * x⁻¹ * y⁻¹) (y * x⁻¹ * y⁻¹)
    rwa [show y * x⁻¹ * y⁻¹ * (y * x * y⁻¹ * x⁻¹ * y⁻¹) * (y * x⁻¹ * y⁻¹)⁻¹ *
        (y * x * y⁻¹ * x⁻¹ * y⁻¹)⁻¹ * (y * x⁻¹ * y⁻¹)⁻¹ = x by group,
      show y * x⁻¹ * y⁻¹ * (y * x * y⁻¹ * x⁻¹ * y⁻¹)⁻¹ * (y * x⁻¹ * y⁻¹)⁻¹ = y by group] at e
  have e₉ := congrArg (fun q => q.rel (a, b) ((b * a * b⁻¹ * a⁻¹) * a * (b * a * b⁻¹ * a⁻¹)⁻¹,
    (b * a * b⁻¹ * a⁻¹) * b * (b * a * b⁻¹ * a⁻¹)⁻¹)) e
  simp [CrossedSetRel.commutator, smul_pairs] at e₉
  obtain ⟨x, y, ⟨h₁, h₃⟩, hp⟩ := e₉.1 (by group)
  obtain ⟨k, -⟩ := (p' _ _ _ _).1 hp
  have k' : ∀ c d : G, c = y * x * y⁻¹ * x⁻¹ * y⁻¹ → d = y * x⁻¹ * y⁻¹ →
      c = c * d * c⁻¹ * d⁻¹ * a * (c * d * c⁻¹ * d⁻¹)⁻¹ := by
    rintro _ _ rfl rfl
    exact k.trans (by group)
  exact (by group : _ = b * a * b⁻¹ * (a * (b * (a⁻¹ * b⁻¹)))).trans
    ((k' _ _ h₁ h₃).trans (by group))

theorem antipode_braidInv_not_congr :
    ¬ Congr Relation (Sw.comp Sw)
      ((iw.tensor ww).comp (((Word.braidInv 1 1).tensor iw).comp (iw.tensor pw))) := fun h =>
  absurd (conj_eq_of_antipode_braidInv (pairHabiro (Equiv.Perm (Fin 3))).pairing_copairing
    (antipode_braidInv_of_congr (pairHabiro (Equiv.Perm (Fin 3))) h)
    (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

/-- If `(h5)` with the ribbon element and its inverse exchanged follows from the axioms, it holds in
every Habiro Hopf algebra. -/
theorem copairing_exchange_of_congr (A : HabiroHopfObj X)
    (h : Congr Relation ww
      (v'w.comp (Δw.comp (((vw.tensor iw).comp μw).tensor ((iw.tensor vw).comp μw))))) :
    letI := A.hopf
    A.copairing = A.ribbonInv ≫ Δ[X] ≫
      (((λ_ X).inv ≫ A.ribbon ▷ X ≫ μ[X]) ⊗ₘ ((ρ_ X).inv ≫ X ◁ A.ribbon ≫ μ[X])) := by
  let := A.hopf
  refine (cancel_mono ((λ_ X).inv ▷ X)).1 ?_
  refine (?_ : _ = Word.interp X A.opInterp _).trans ((interp_eq A h).trans ?_)
  all_goals simp only [Word.interp, opInterp, tpowAdd, tpow, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    MonoidalCategory.tensorHom_def]
  all_goals monoidal

/-- The two sides of `(h5)` with the ribbon element and its inverse exchanged, at the pairs
`(x⁻¹, 1)` and `(1, x)`. -/
theorem inv_eq_of_copairing_exchange {G : Type} [Group G]
    (e : pairCopairing = (pairOne ≫ pairRibbon.hom) ≫ pairComul ≫
      (((λ_ (pairs G)).inv ≫ (pairOne ≫ pairRibbon.inv) ▷ pairs G ≫ pairMul) ⊗ₘ
        ((ρ_ (pairs G)).inv ≫ pairs G ◁ (pairOne ≫ pairRibbon.inv) ≫ pairMul))) (x : G) :
    x⁻¹ = x := by
  have := congrArg (fun q => q.rel PUnit.unit ((x⁻¹, (1 : G)), ((1 : G), x))) e
  simp [CrossedSetRel.commutator] at this
  exact this.1

theorem copairing_exchange_not_congr :
    ¬ Congr Relation ww
      (v'w.comp (Δw.comp (((vw.tensor iw).comp μw).tensor ((iw.tensor vw).comp μw)))) := fun h =>
  absurd (inv_eq_of_copairing_exchange
    (copairing_exchange_of_congr (pairHabiro (Equiv.Perm (Fin 3))) h) (finRotate 3)) (by decide)

end StatementNotions.FreeHabiroHopfCat
