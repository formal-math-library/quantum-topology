/-
Path idempotents of different labels are orthogonal in the Verlinde category.
-/
import Canon.Lemmas.KazhdanWenzl.PathOrthogonality
import Canon.Lemmas.VerlindeSL.RankOne
import Canon.Lemmas.VerlindeSL.WordEnd

/-!
# Orthogonality of path idempotents in the Verlinde category

Let `x s` be elements of the Hecke algebras, one for every path `s` of labels, that act on the
comodules of words of `O_q(SL_n)` by orthogonal idempotents `p s` of rank one for the quantum
trace, with the idempotent of a path under that of its truncation, whose classes in the
Verlinde category have sum `𝟙`, and on which the multiplicative Jucys–Murphy element of the
last strand acts by a scalar that depends on the last edge of the path only. If the graph of
labels with these scalars admits no symmetric relation between different labels that is
carried along the edges with their scalars, then `p s ≫ f ≫ p s'` is negligible for all paths
`s`, `s'` to different labels and all endomorphisms `f` of the comodule of words
(`VerlindeSL.wordEnd_comp_comp_eq_zero`).

This is `KazhdanWenzl.pathIdempotents_comp_comp_eq_zero` for the vector object of the Verlinde
category: the Jucys–Murphy elements commute with `f ⊗ V` for all endomorphisms `f` of the
tensor powers of the vector comodule (`VerlindeSL.whiskerRight_comp_lpowHecke_jmMul`), and a
morphism that is not negligible between the images of two idempotents of rank one has an
inverse modulo negligible morphisms.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl TraceRankOne

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

section Generic

variable {X : FDComod ℂ (OqSL ℂ q n).1} {D : Type*} [Category D] [Preadditive D] [Linear ℂ D]
  {Y : D} (ψ : End X →ₐ[ℂ] End Y)

/-- An algebra homomorphism between endomorphism algebras respects composition. -/
theorem map_comp_end (a b : End X) : ψ (a ≫ b) = ψ a ≫ ψ b :=
  map_mul ψ b a

variable (hψ : ∀ f : End X, ψ f = 0 ↔ ∀ g : End X, quantumTraceB X (f ≫ g) = 0)
  (hsurj : Function.Surjective ψ)

include hψ in
/-- Modulo the negligible endomorphisms, a nonzero `p ≫ a` with `p` idempotent can be completed
to a nonzero `p ≫ a ≫ g ≫ p`. -/
theorem exists_map_comp_ne_zero {p : End X} (hp : p ≫ p = p) (a : End X)
    (ha : ψ (p ≫ a) ≠ 0) : ∃ g : End X, ψ (p ≫ a ≫ g ≫ p) ≠ 0 := by
  have h1 : ¬ ∀ g : End X, quantumTraceB X ((p ≫ a) ≫ g) = 0 := fun h => ha ((hψ _).2 h)
  obtain ⟨g, hg⟩ := not_forall.1 h1
  refine ⟨g, fun h0 => hg ?_⟩
  have h2 := (hψ _).1 h0 (𝟙 X)
  have h3 : (p ≫ a ≫ g ≫ p) ≫ 𝟙 X = ((p ≫ a) ≫ g) ≫ p := by
    simp only [Category.assoc, Category.comp_id]
  have h4 : p ≫ (p ≫ a) ≫ g = (p ≫ a) ≫ g := by
    rw [Category.assoc, ← Category.assoc, hp]
  rw [h3, quantumTrace_comp_comm, h4] at h2
  exact h2

include hψ hsurj in
/-- Modulo the negligible endomorphisms, a nonzero morphism between the images of two
idempotents has a nonzero composite with a morphism back. -/
theorem exists_comp_ne_zero_of_map_comp_ne_zero {p p' : End X} (hp : p ≫ p = p) (F : Y ⟶ Y)
    (hF : ψ p ≫ F ≫ ψ p' ≠ 0) : ∃ G : Y ⟶ Y, ψ p ≫ F ≫ ψ p' ≫ G ≫ ψ p ≠ 0 := by
  obtain ⟨f, rfl⟩ := hsurj F
  rw [← map_comp_end, ← map_comp_end] at hF
  obtain ⟨g, hg⟩ := exists_map_comp_ne_zero ψ hψ hp (f ≫ p') hF
  refine ⟨ψ g, ?_⟩
  rw [← map_comp_end, ← map_comp_end, ← map_comp_end, ← map_comp_end]
  simpa only [Category.assoc] using hg

include hψ hsurj in
/-- Modulo the negligible endomorphisms, an idempotent of rank one for the quantum trace
compresses every endomorphism of the target to a scalar. -/
theorem exists_comp_comp_eq_smul_of_isRankOne {p : End X}
    (hp : IsRankOne (quantumTraceB X) p) (F : Y ⟶ Y) : ∃ c : ℂ, ψ p ≫ F ≫ ψ p = c • ψ p := by
  obtain ⟨f, rfl⟩ := hsurj F
  obtain ⟨c, hc⟩ := exists_map_eq_smul_of_isRankOne ψ hψ hp f
  exact ⟨c, by rw [← map_comp_end, ← map_comp_end, hc]⟩

end Generic

/-- In the Verlinde category the class of the multiplicative Jucys–Murphy element of the last
strand commutes with `U ⊗ X` for every endomorphism `U` of a tensor power of the vector
object `X`. -/
theorem Ver.whiskerRight_comp_wordEnd_jmMul (hn : n ≠ 0) (m : ℕ)
    (U : lpow (vectorClass q n) m ⟶ lpow (vectorClass q n) m) :
    U ▷ vectorClass q n ≫ Ver.wordEnd q n (m + 1) (OqSL.heckeEnd q n (m + 1)
        (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m)) =
      Ver.wordEnd q n (m + 1) (OqSL.heckeEnd q n (m + 1)
        (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m)) ≫ U ▷ vectorClass q n := by
  obtain ⟨f, rfl⟩ := Ver.powEnd_surjective q n m U
  rw [Ver.wordEnd_heckeEnd, ← Ver.powEnd_whiskerRight, ← map_comp_end, ← map_comp_end,
    whiskerRight_comp_lpowHecke_jmMul hn f]

/-- **Orthogonality of path idempotents in the Verlinde category.** Let the elements `x s` of
the Hecke algebras, one for every path `s` of labels, act on the comodules of words by
orthogonal idempotents of rank one for the quantum trace, the idempotent of a path under that
of its truncation, with classes in the Verlinde category of sum `𝟙`, and let the
multiplicative Jucys–Murphy element of the last strand act on the idempotent of a path by the
scalar `ξ` of its last edge. If every symmetric relation between labels of equal levels that
is carried along the edges with their scalars relates equal labels only, then for paths `s`,
`s'` to different labels the endomorphisms `p s ≫ f ≫ p s'` are negligible. -/
theorem wordEnd_comp_comp_eq_zero (hn : n ≠ 0)
    {I : ℕ → Type} [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}
    (x : ∀ (m : ℕ) (i : I m), PieriPath edge m i →
      HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m)
    (h_idem : ∀ m i s, OqSL.heckeEnd q n m (x m i s) ≫ OqSL.heckeEnd q n m (x m i s) =
      OqSL.heckeEnd q n m (x m i s))
    (h_orth : ∀ m (a b : Σ i : I m, PieriPath edge m i), a ≠ b →
      OqSL.heckeEnd q n m (x m a.1 a.2) ≫ OqSL.heckeEnd q n m (x m b.1 b.2) = 0)
    (h_sum : ∀ m, ∑ a : Σ i : I m, PieriPath edge m i,
      Ver.wordEnd q n m (OqSL.heckeEnd q n m (x m a.1 a.2)) = 𝟙 (lpow (vectorClass q n) m))
    (h_rank : ∀ m i s, IsRankOne (quantumTraceB (OqSL.wordComodule q n m))
      (OqSL.heckeEnd q n m (x m i s)))
    (h_succ : ∀ m (i : I m) (j : I (m + 1)) (h : edge m i j) (s : PieriPath edge m i),
      OqSL.heckeEnd q n (m + 1) (x (m + 1) j ⟨⟨i, h⟩, s⟩) ≫ OqSL.heckeEnd q n (m + 1)
          (HeckeAlgebraB.incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (x m i s)) =
        OqSL.heckeEnd q n (m + 1) (x (m + 1) j ⟨⟨i, h⟩, s⟩) ∧
      OqSL.heckeEnd q n (m + 1)
          (HeckeAlgebraB.incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (x m i s)) ≫
          OqSL.heckeEnd q n (m + 1) (x (m + 1) j ⟨⟨i, h⟩, s⟩) =
        OqSL.heckeEnd q n (m + 1) (x (m + 1) j ⟨⟨i, h⟩, s⟩))
    (ξ : ∀ m (i : I m) (j : I (m + 1)), edge m i j → ℂ)
    (hξ : ∀ m (i : I m) (j : I (m + 1)) (h : edge m i j) (s : PieriPath edge m i),
      OqSL.heckeEnd q n (m + 1) (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) ≫
          OqSL.heckeEnd q n (m + 1) (x (m + 1) j ⟨⟨i, h⟩, s⟩) =
        ξ m i j h • OqSL.heckeEnd q n (m + 1) (x (m + 1) j ⟨⟨i, h⟩, s⟩))
    (h_sep : ∀ R : ∀ m, I m → I m → Prop, (∀ m i i', R m i i' → R m i' i) →
      (∀ m i i', R m i i' → ∀ (j : I (m + 1)) (h : edge m i j),
        ∃ (j' : I (m + 1)) (h' : edge m i' j'), ξ m i j h = ξ m i' j' h' ∧ R (m + 1) j j') →
      ∀ m i i', R m i i' → i = i')
    (m : ℕ) (i i' : I m) (hi : i ≠ i') (s : PieriPath edge m i) (s' : PieriPath edge m i')
    (f : End (OqSL.wordComodule q n m)) :
    Ver.wordEnd q n m
      (OqSL.heckeEnd q n m (x m i s) ≫ f ≫ OqSL.heckeEnd q n m (x m i' s')) = 0 := by
  have h := pathIdempotents_comp_comp_eq_zero (k := ℂ) (vectorClass q n)
    (fun m i s => Ver.wordEnd q n m (OqSL.heckeEnd q n m (x m i s)))
    (fun m i s => (map_comp_end (Ver.wordEnd q n m) _ _).symm.trans (congrArg _ (h_idem m i s)))
    (fun m a b hab => (map_comp_end (Ver.wordEnd q n m) _ _).symm.trans
      ((congrArg _ (h_orth m a b hab)).trans (map_zero _)))
    h_sum
    (fun m i s => map_ne_zero_of_isRankOne _ (Ver.wordEnd_eq_zero_iff q n m) (h_rank m i s))
    (fun m i j h s =>
      ⟨(congrArg (_ ≫ ·) (Ver.wordEnd_heckeEnd_incl q n m (x m i s)).symm).trans
          ((map_comp_end (Ver.wordEnd q n (m + 1)) _ _).symm.trans
            (congrArg _ (h_succ m i j h s).1)),
        (congrArg (· ≫ _) (Ver.wordEnd_heckeEnd_incl q n m (x m i s)).symm).trans
          ((map_comp_end (Ver.wordEnd q n (m + 1)) _ _).symm.trans
            (congrArg _ (h_succ m i j h s).2))⟩)
    (fun m i s F => exists_comp_comp_eq_smul_of_isRankOne _ (Ver.wordEnd_eq_zero_iff q n m)
      (Ver.wordEnd_surjective q n m) (h_rank m i s) F)
    (fun m i i' s s' F hF => exists_comp_ne_zero_of_map_comp_ne_zero _
      (Ver.wordEnd_eq_zero_iff q n m) (Ver.wordEnd_surjective q n m) (h_idem m i s) F hF)
    (fun m => Ver.wordEnd q n (m + 1) (OqSL.heckeEnd q n (m + 1)
      (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m)))
    (Ver.whiskerRight_comp_wordEnd_jmMul hn)
    ξ
    (fun m i j h s => (map_comp_end (Ver.wordEnd q n (m + 1)) _ _).symm.trans
      ((congrArg _ (hξ m i j h s)).trans (map_smul _ _ _)))
    h_sep m i i' hi s s' (Ver.wordEnd q n m f)
  exact (map_comp_end (Ver.wordEnd q n m) _ _).trans
    ((congrArg (_ ≫ ·) (map_comp_end (Ver.wordEnd q n m) _ _)).trans h)

end VerlindeSL
