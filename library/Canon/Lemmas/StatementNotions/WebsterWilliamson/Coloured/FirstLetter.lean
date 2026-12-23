import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterTerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelComplex

/-!
# The first letter of a word

The open web of a word is glued from the web of its first letter and the web of the other letters.
So its ring is a tensor product.

## Main definitions

* `WebsterWilliamson.levelWeb`: the open web of a word, for any number of indices.

## Main results

* `WebsterWilliamson.levelWeb.exists_balancedEquiv`: the ring of the web.
-/

open Soergel Soergel.Singular Braid Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {n N : ℕ} {μ : Fin n → ℕ} {l : Fin (n - 1) × Bool} {w : List (Fin (n - 1) × Bool)}

namespace Levels

/-- The levels of the letters after the first one. -/
def tail (I : Levels μ (l :: w)) : Levels (μ ∘ adjSwap n l.1) w := fun t ↦ I t.succ

/-- The levels of a first letter and of the other letters. -/
def cons (i : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1)) (I : Levels (μ ∘ adjSwap n l.1) w) :
    Levels μ (l :: w) :=
  Fin.cons (α := fun t ↦ Fin (maxLevel μ (l :: w) t + 1)) i I

end Levels

variable (μ) in
/-- The starts of the strands of the web of one letter. -/
def letterStarts (j : Fin (n - 1)) (i : ℕ) : Fin 3 → Set ℕ :=
  ![colourStarts μ, colourStarts (levelColours μ j i), colourStarts (μ ∘ adjSwap n j)]

theorem isLetterWeb_letterStarts {j : Fin (n - 1)} (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1)) :
    IsLetterWeb μ j i (letterStarts μ j i) where
  start := rfl
  middle := rfl
  last := rfl
  le_lo := by omega
  le_hi := by omega

variable (N μ w) in
/-- The open web of a word at given levels, for any number of indices. -/
abbrev levelWeb (I : Levels μ w) : Web N :=
  openWeb fun a ↦ colourStarts (wordColours μ w (fun t ↦ I t) a)

namespace levelWeb

section Outer

variable (k : Type) [CommRing k] (hN : ∑ a, μ a = N) (I : Levels μ w)

theorem edge_zero_eq_iff {x y : Fin N} : (levelWeb N μ w I).edge (0 : Fin (2 * w.length + 2)) x =
    (levelWeb N μ w I).edge (0 : Fin (2 * w.length + 2)) y ↔
      cableBlock μ hN x = cableBlock μ hN y := by
  refine openWeb.edge_zero_eq_iff.trans ?_
  rw [← intervals_colourStarts_eq_iff]
  exact .of_eq (congrArg (fun ν ↦ intervals (colourStarts ν) x = intervals (colourStarts ν) y)
    (wordColours_letterStart μ w _ 0))

theorem edge_last_eq_iff {x y : Fin N} : (levelWeb N μ w I).edge (Fin.last (2 * w.length + 1)) x =
    (levelWeb N μ w I).edge (Fin.last (2 * w.length + 1)) y ↔
      cableBlock _ (sum_endColours μ hN w) x = cableBlock _ (sum_endColours μ hN w) y := by
  refine openWeb.edge_last_eq_iff.trans ?_
  rw [← intervals_colourStarts_eq_iff]
  refine .of_eq (congrArg (fun ν ↦ intervals (colourStarts ν) x = intervals (colourStarts ν) y)
    ((wordColours_letterStart μ w _ (Fin.last w.length)).trans ?_))
  rw [Fin.val_last, List.take_length]

/-- A variable of the colours before the word, as a class of the first edge. -/
def leftVar (y : ColourVar μ) : (levelWeb N μ w I).ring k :=
  (levelWeb N μ w I).edgeClass k (0 : Fin (2 * w.length + 2)) ⟨cableVar k μ hN y,
    blockInvariants_mono (fun _ _ ↦ (edge_zero_eq_iff hN I).1) (blockVar_mem_blockInvariants _ y)⟩

/-- A variable of the colours after the word, as a class of the last edge. -/
def rightVar (y : ColourVar (endColours w μ)) : (levelWeb N μ w I).ring k :=
  (levelWeb N μ w I).edgeClass k (Fin.last (2 * w.length + 1))
    ⟨cableVar k _ (sum_endColours μ hN w) y, blockInvariants_mono
      (fun _ _ ↦ (edge_last_eq_iff hN I).1) (blockVar_mem_blockInvariants _ y)⟩

end Outer

end levelWeb

theorem wordColours_cons (I : Fin (l :: w).length → ℕ) (a : Fin (2 * w.length + 1))
    (h : 2 + (a : ℕ) < 2 * (w.length + 1) + 1) : wordColours μ (l :: w) I ⟨2 + a, h⟩ =
      wordColours (μ ∘ adjSwap n l.1) w (fun t ↦ I t.succ) a := by
  rw [wordColours, wordColours]
  have h₁ : (2 + (a : ℕ)) % 2 = a % 2 := by omega
  have h₂ : (2 + (a : ℕ)) / 2 = a / 2 + 1 := by omega
  simp only [h₁, h₂]
  rfl

namespace levelWeb

variable (i : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1)) (I : Levels (μ ∘ adjSwap n l.1) w)

/-- The map to the web of the first letter. -/
def toFirst : (levelWeb N μ (l :: w) (.cons i I)).Hom (openWeb (letterStarts μ l.1 i)) :=
  openWeb.part 0 (show 0 + 3 ≤ 2 * (w.length + 1) + 1 by omega) fun a ↦ match a with
    | 0 => congrArg colourStarts (wordColours_letterStart μ (l :: w) _ (0 : Fin (w.length + 2)))
    | 1 => congrArg colourStarts (wordColours_letterMiddle μ (l :: w) _ (0 : Fin (w.length + 1)))
    | 2 => congrArg colourStarts (wordColours_letterStart μ (l :: w) _ (1 : Fin (w.length + 2)))

/-- The map to the web of the other letters. -/
def toRest : (levelWeb N μ (l :: w) (.cons i I)).Hom (levelWeb N (μ ∘ adjSwap n l.1) w I) :=
  openWeb.part 2 (show 2 + (2 * w.length + 1) ≤ 2 * (w.length + 1) + 1 by omega) fun a ↦
    congrArg colourStarts (wordColours_cons (fun t ↦ (Levels.cons i I t : ℕ)) a _)

theorem isGlued : Web.IsGlued (toFirst (N := N) i I) (toRest i I) := by
  have h : 2 + (2 * w.length + 1) = 2 * (w.length + 1) + 1 := by omega
  exact openWeb.isGlued_part (s := 2) (by omega) h _ _

end levelWeb

section LetterEquiv

variable (k : Type) [CommRing k] [IsDomain k] (hN : ∑ a, μ a = N) {j : Fin (n - 1)}
  (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1))

include hN in
theorem sum_levelColours_eq : ∑ a, levelColours μ j i a = N :=
  sum_univ_levelColours hN (by omega)

theorem exists_firstLetterEquiv :
    ∃ Φ : (openWeb (N := N) (letterStarts μ j i)).ring k ≃ₐ[k] LetterRing k μ j i,
      IsLetterWeb.Agree _ hN (sum_adjSwap μ hN j) (sum_levelColours_eq hN i) Φ.toAlgHom (.id k _) :=
  (isLetterWeb_letterStarts i).exists_equiv _ _ _

/-- The ring of the web of a letter is the bimodule of the crossing, with further variables. -/
def firstLetterEquiv : (openWeb (N := N) (letterStarts μ j i)).ring k ≃ₐ[k] LetterRing k μ j i :=
  (exists_firstLetterEquiv k hN i).choose

theorem agree_firstLetterEquiv : IsLetterWeb.Agree _ hN (sum_adjSwap μ hN j)
    (sum_levelColours_eq hN i) (firstLetterEquiv k hN i).toAlgHom (.id k _) :=
  (exists_firstLetterEquiv k hN i).choose_spec

end LetterEquiv

namespace levelWeb

variable (k : Type) [CommRing k] [IsDomain k] (hN : ∑ a, μ a = N)
  (i : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1)) (I : Levels (μ ∘ adjSwap n l.1) w)

/-- The bimodule of the crossing of the first letter in the ring of the web of a word. -/
def fromFirst : LetterRing k μ l.1 i →ₐ[k] (levelWeb N μ (l :: w) (.cons i I)).ring k :=
  ((toFirst i I).ringMap k).comp (firstLetterEquiv k hN i).symm.toAlgHom

/-- The ring of the web of the other letters in the ring of the web of a word. -/
def fromRest : (levelWeb N (μ ∘ adjSwap n l.1) w I).ring k →ₐ[k]
    (levelWeb N μ (l :: w) (.cons i I)).ring k :=
  (toRest i I).ringMap k

theorem fromFirst_firstLetterEquiv (x : (openWeb (N := N) (letterStarts μ l.1 i)).ring k) :
    fromFirst k hN i I (firstLetterEquiv k hN i x) = (toFirst i I).ringMap k x :=
  congrArg ((toFirst i I).ringMap k) ((firstLetterEquiv k hN i).symm_apply_apply x)

/-- **The ring of the web** of a word is the tensor product of the ring of its first letter and the
ring of the web of the other letters. -/
theorem exists_balancedEquiv : ∃ E : Balanced k (LetterRing.rightVar k μ l.1 i)
      (leftVar k (sum_adjSwap μ hN l.1) I) ≃ₐ[k] (levelWeb N μ (l :: w) (.cons i I)).ring k,
    (∀ x, E (Balanced.left _ _ x) = fromFirst k hN i I x) ∧
      ∀ x, E (Balanced.right _ _ x) = fromRest k i I x := by
  let Φ := firstLetterEquiv k hN i
  have hΦ := agree_firstLetterEquiv k hN i
  suffices h : ∃ E : Balanced k (LetterRing.rightVar k μ l.1 i)
      (leftVar k (sum_adjSwap μ hN l.1) I) ≃ₐ[k] (levelWeb N μ (l :: w) (.cons i I)).ring k,
      (∀ x, E (Balanced.left _ _ (Φ x)) = (toFirst i I).ringMap k x) ∧
        ∀ x, E (Balanced.right _ _ x) = (toRest i I).ringMap k x by
    obtain ⟨E, h₁, h₂⟩ := h
    refine ⟨E, fun x ↦ ?_, h₂⟩
    obtain ⟨x, rfl⟩ := Φ.surjective x
    exact (h₁ x).trans (fromFirst_firstLetterEquiv k hN i I x).symm
  let W := levelWeb N μ (l :: w) (.cons i I)
  let W₁ := openWeb (N := N) (letterStarts μ l.1 i)
  let W₂ := levelWeb N (μ ∘ adjSwap n l.1) w I
  have hN' := sum_adjSwap μ hN l.1
  have hb₁ (x y : Fin N) : W₁.edge (3 : Fin 4) x = W₁.edge (3 : Fin 4) y ↔
      cableBlock _ hN' x = cableBlock _ hN' y :=
    openWeb.edge_last_eq_iff.trans (intervals_colourStarts_eq_iff hN')
  have hb₂ (x y : Fin N) := edge_zero_eq_iff hN' I (x := x) (y := y)
  have h₁ {p : MvPolynomial (Fin N) k} (hp : p ∈ blockInvariants k (cableBlock _ hN')) :
      p ∈ blockInvariants k (W₁.edge (3 : Fin 4)) :=
    blockInvariants_mono (fun x y ↦ (hb₁ x y).1) hp
  have h₂ {p : MvPolynomial (Fin N) k} (hp : p ∈ blockInvariants k (cableBlock _ hN')) :
      p ∈ blockInvariants k (W₂.edge (0 : Fin (2 * w.length + 2))) :=
    blockInvariants_mono (fun x y ↦ (hb₂ x y).1) hp
  have hr (y) : Φ (W₁.edgeClass k (3 : Fin 4) ⟨cableVar k _ hN' y,
      h₁ (blockVar_mem_blockInvariants _ y)⟩) = LetterRing.rightVar k μ l.1 i y :=
    hΦ.apply_right (isLetterWeb_letterStarts i) y _
  refine (isGlued i I).exists_balancedEquiv Φ .refl _ _ (fun y ↦ ?_) fun y₁ y₂ hy p q₁ q₂ ↦ ?_
  · refine (congrArg ((toFirst i I).ringMap k) (Φ.symm_apply_eq.2 (hr y).symm)).trans ?_
    let v : W.Vertex := letterStart (l :: w) (1 : Fin (w.length + 2))
    have hv (x y : Fin N) : W.vertex v x = W.vertex v y ↔
        cableBlock _ hN' x = cableBlock _ hN' y := by
      rw [← intervals_colourStarts_eq_iff]
      exact .of_eq (congrArg (fun ν ↦ intervals (colourStarts ν) x = intervals (colourStarts ν) y)
        (wordColours_letterStart μ (l :: w) _ (1 : Fin (w.length + 2))))
    have hp := W.edgeClass_left_eq_right (R := k) v (blockInvariants_mono (fun x y ↦ (hv x y).1)
      (blockVar_mem_blockInvariants _ y))
    have e₁ : (toFirst (N := N) (l := l) i I).edge (3 : Fin 4) = W.right v := Fin.ext rfl
    have e₂ : W.left v = (toRest (N := N) (l := l) i I).edge (0 : Fin (2 * w.length + 2)) :=
      Fin.ext rfl
    have hy := blockVar_mem_blockInvariants (k := k) (cableBlock _ hN') y
    have hy₁ := blockInvariants_mono ((toFirst i I).edge_eq (3 : Fin 4)) (h₁ hy)
    have hy₂ := blockInvariants_mono ((toRest i I).edge_eq (0 : Fin (2 * w.length + 2))) (h₂ hy)
    have := ((toFirst i I).ringMap_edgeClass (3 : Fin 4) ⟨_, h₁ hy⟩ hy₁).trans
      ((Web.edgeClass_congr e₁ _ _).trans hp.symm)
    have := this.trans ((Web.edgeClass_congr e₂ _ hy₂).trans
      ((toRest i I).ringMap_edgeClass (0 : Fin (2 * w.length + 2)) ⟨_, h₂ hy⟩ hy₂).symm)
    exact this
  · have hv₁ (x y : Fin N) (h : W₁.vertex (2 : Fin 3) x = W₁.vertex (2 : Fin 3) y) :
        cableBlock _ hN' x = cableBlock _ hN' y := (intervals_colourStarts_eq_iff hN').1 h
    have hv₂ (x y : Fin N) (h : W₂.vertex (0 : Fin (2 * w.length + 1)) x =
        W₂.vertex (0 : Fin (2 * w.length + 1)) y) : cableBlock _ hN' x = cableBlock _ hN' y :=
      (hb₂ x y).1 (openWeb.edge_zero_eq_iff.2 h)
    have key (hp : p ∈ blockInvariants k (cableBlock _ hN')) :
        ∃ g : MvPolynomial _ k, Φ (W₁.edgeClass k (3 : Fin 4) ⟨p, h₁ hp⟩) =
          MvPolynomial.aeval (LetterRing.rightVar k μ l.1 i) g ∧
            W₂.edgeClass k (0 : Fin (2 * w.length + 2)) ⟨p, h₂ hp⟩ =
              MvPolynomial.aeval (leftVar k hN' I) g := by
      obtain ⟨g, rfl⟩ := exists_aeval_blockVar_eq _ (card_cableBlock _ hN') hp
      refine ⟨g, ?_, Web.edgeClass_aeval _ g _⟩
      rw [Web.edgeClass_aeval fun y ↦ h₁ (blockVar_mem_blockInvariants _ y),
        ← funext hr]
      exact MvPolynomial.comp_aeval_apply _ Φ.toAlgHom g
    have hy' : 0 + (y₁ : Fin 4).val = 2 + (y₂ : Fin (2 * w.length + 2)).val :=
      congrArg (Fin.val (n := 2 * (w.length + 1) + 2)) hy
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (y₁ = (2 : Fin 4) ∧ y₂ = (0 : Fin (2 * w.length + 2))) ∨
        y₁ = (3 : Fin 4) ∧ y₂ = (1 : Fin (2 * w.length + 2)) := by
      have h₄ := (y₁ : Fin 4).2
      have : (y₁ : Fin 4).val = 2 ∧ (y₂ : Fin (2 * w.length + 2)).val = 0 ∨
          (y₁ : Fin 4).val = 3 ∧ (y₂ : Fin (2 * w.length + 2)).val = 1 := by omega
      exact this.imp (fun h ↦ ⟨Fin.ext h.1, Fin.ext h.2⟩) fun h ↦
        ⟨Fin.ext h.1, Fin.ext (h.2.trans (Fin.val_one _).symm)⟩
    · have hp : p ∈ blockInvariants k (cableBlock _ hN') :=
        blockInvariants_mono (fun x y ↦ (hb₂ x y).2) q₂
      obtain ⟨g, hg₁, hg₂⟩ := key hp
      exact ⟨g, (congrArg Φ (W₁.edgeClass_left_eq_right (2 : Fin 3)
        (blockInvariants_mono hv₁ hp))).trans hg₁, hg₂⟩
    · have hp : p ∈ blockInvariants k (cableBlock _ hN') :=
        blockInvariants_mono (fun x y ↦ (hb₁ x y).2) q₁
      obtain ⟨g, hg₁, hg₂⟩ := key hp
      exact ⟨g, hg₁, (W₂.edgeClass_left_eq_right (0 : Fin (2 * w.length + 1))
        (blockInvariants_mono hv₂ hp)).symm.trans hg₂⟩

end levelWeb

end WebsterWilliamson
