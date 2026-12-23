/-
The alcove Pieri system of the Verlinde category, with its Hecke maps.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveTableaux
import Canon.Lemmas.KazhdanWenzl.PathIdempotents
import Canon.Lemmas.KazhdanWenzl.PieriAssembly
import Canon.Lemmas.KazhdanWenzl.PieriGenerate
import Canon.Lemmas.VerlindeSL.AlcoveIdem
import Canon.Lemmas.VerlindeSL.AlcoveIdemOrthogonal
import Canon.Lemmas.VerlindeSL.AlcoveOrthogonality
import Canon.Lemmas.VerlindeSL.AlcoveRankOne
import Canon.Lemmas.VerlindeSL.AlcoveRetract
import Canon.Lemmas.VerlindeSL.AlcoveSwap
import Canon.Lemmas.VerlindeSL.Negligible
import Canon.Lemmas.VerlindeSL.RankOne
import Canon.Lemmas.VerlindeSL.RetractPower
import Canon.Lemmas.VerlindeSL.UnitRetract
import Canon.Lemmas.VerlindeSL.VectorObject
import Canon.Lemmas.VerlindeSL.WallRemainder
import Canon.Lemmas.VerlindeSL.WordEnd

/-!
# The alcove Pieri system of the Verlinde category

Let `q` be a root of unity with `t = q ^ 2` of order `l > n ≥ 2`, and `X` the vector object of
the Verlinde category of `SL_n` at `q`. The endomorphism algebras of the tensor powers of `X`
are the quotients of those of the comodules of words by the negligible endomorphisms
(`VerlindeSL.Ver.wordEnd`). This file assembles the Pieri system of `X` on the alcove diagrams
from the properties of the idempotents `VerlindeSL.alcoveIdem` of the paths of alcove diagrams
on the comodules of words: the classes of these idempotents are orthogonal idempotents with sum
`𝟙` and the properties of Schur's lemma.

* `VerlindeSL.Ver.isIdempotentComplete`: idempotents split in the Verlinde category.
* `VerlindeSL.Ver.exists_alcovePieri_of_wordEnd`: the Pieri system, its cyclic type and its
  Hecke maps, from the properties of the classes of the idempotents under any family of
  surjections `ψ m : End (words of length m) → End (lpow X m)` compatible with the Hecke
  algebras.
* `VerlindeSL.Ver.exists_alcovePieri_idem`: the Pieri system of the vector object in which
  the summand of a path is cut out by the class of the idempotent of the path on words.
* `VerlindeSL.Ver.exists_alcovePieri`: the Pieri system of the vector object on the alcove
  diagrams, of cyclic type `n`, with the Hecke maps onto the endomorphism algebras of its tensor
  powers, for the surjections `VerlindeSL.Ver.wordEnd`: the idempotents of the paths are
  orthogonal idempotents of rank one for the quantum trace, the maps between paths to different
  diagrams and the wall remainders are negligible.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat QuantumGroup KazhdanWenzl

namespace VerlindeSL

/-- Idempotents split in the Verlinde category: it is abelian. -/
theorem Ver.isIdempotentComplete (q : ℂˣ) (n : ℕ) : IsIdempotentComplete (Ver q n).1 := by
  have h : IsLocallyFinite ℂ (Ver q n).1 := Ver.isLocallyFinite
  have := IsLocallyFinite.hasKernels ℂ (Ver q n).1
  exact (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels _).2
    fun X p _ => inferInstance

/-- A root of unity `q` with `q ^ 2` of order greater than `2` has `1 + q ^ 2 ≠ 0`. -/
theorem one_add_sq_ne_zero_of_orderOf {q : ℂˣ} {l : ℕ} (hl : orderOf (q ^ 2) = l) (h2 : 2 < l) :
    1 + (q : ℂ) ^ 2 ≠ 0 := by
  intro h
  have h1 : ((q ^ 2 : ℂˣ) : ℂ) = -1 := by
    rw [Units.val_pow_eq_pow_val]
    linear_combination h
  have h3 : (q ^ 2) ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, h1]
    norm_num
  have h4 := orderOf_dvd_of_pow_eq_one h3
  rw [hl] at h4
  exact absurd (Nat.le_of_dvd two_pos h4) (by omega)

/-- The alcove diagram without cells is the only one of level `0`. -/
theorem Alc.eq_colLabel_zero {n l : ℕ} (hnl : n < l) (μ : Alc n l 0) :
    μ = Alc.colLabel n l hnl (Nat.zero_le n) :=
  Alc.ext ((YoungDiagram.eq_bot_of_card_eq_zero μ.1.2.1).trans
    (YoungDiagram.eq_bot_of_card_eq_zero (Alc.colLabel n l hnl (Nat.zero_le n)).1.2.1).symm)

variable (q : ℂˣ) (n : ℕ)

/-- The idempotent of a path followed by a step lies under the idempotent of the path on one
more strand, on both sides, when the element of the path acts on words as an idempotent: the
element of the longer path is the element of the path times a polynomial in the Jucys–Murphy
element of the last strand, which commutes with the endomorphisms of the first strands. -/
theorem alcoveIdem_succ_of_comp_self (hn : n ≠ 0) (hq : (q : ℂ) ^ 2 ≠ 1) {l m : ℕ}
    (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
    (s : PieriPath (Alc.edge n l) m μ)
    (hidem : alcoveIdem q n l m μ s ≫ alcoveIdem q n l m μ s = alcoveIdem q n l m μ s) :
    alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ ≫ OqSL.heckeEnd q n (m + 1)
        (HeckeAlgebraB.incl _ _ (Nat.le_succ m) (alcoveElt q n l m μ s)) =
      alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ ∧
    OqSL.heckeEnd q n (m + 1)
        (HeckeAlgebraB.incl _ _ (Nat.le_succ m) (alcoveElt q n l m μ s)) ≫
        alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ =
      alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ := by
  obtain ⟨y, hy, hs⟩ := exists_alcoveElt_succ q n hq l m μ ν h
  have hW : OqSL.heckeEnd q n (m + 1)
      (HeckeAlgebraB.incl _ _ (Nat.le_succ m) (alcoveElt q n l m μ s)) =
        wordWhisker q n m (alcoveIdem q n l m μ s) :=
    heckeEnd_incl_eq_wordWhisker m _
  have h1 : alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ = OqSL.heckeEnd q n (m + 1) y ≫
      wordWhisker q n m (alcoveIdem q n l m μ s) :=
    (congrArg (OqSL.heckeEnd q n (m + 1)) (hs s)).trans (by rw [map_mul, hW]; rfl)
  have h2 : wordWhisker q n m (alcoveIdem q n l m μ s) ≫
      wordWhisker q n m (alcoveIdem q n l m μ s) =
        wordWhisker q n m (alcoveIdem q n l m μ s) := by
    have h3 := map_mul (wordWhisker q n m) (alcoveIdem q n l m μ s) (alcoveIdem q n l m μ s)
    rw [End.mul_def, hidem] at h3
    exact h3.symm
  have h4 := wordWhisker_comp_heckeEnd_of_mem_adjoin hn m (alcoveIdem q n l m μ s) hy
  rw [hW, h1]
  refine ⟨by rw [Category.assoc, h2], ?_⟩
  rw [← Category.assoc, h4, Category.assoc, h2]

/-- **The alcove Pieri system from the classes of the idempotents of the paths.** Let
`ψ m : End (words of length m) → End (lpow X m)` be surjective algebra homomorphisms,
compatible with tensoring with the vector object, sending the generators of the Hecke algebra
to `t - (1 + t) e_i` for an endomorphism `e` of `X ⊗ X`, with isomorphisms
`X ⊗ lpow X m ≅ lpow X m ⊗ X` that carry `X ◁ g` to `g ▷ X`. Let the elements of the paths of
alcove diagrams act on words by orthogonal idempotents `p s`, each under the idempotent of its
truncation, the idempotent of the path to the column with two cells being the antisymmetrizer.
Let the classes `ψ (p s)` be nonzero, with `ψ (p s ≫ f ≫ p s)` a multiple of `ψ (p s)`, with
`ψ (p s ≫ f ≫ p s') = 0` for paths to different diagrams, and with endomorphisms that carry
`ψ (p s)` isomorphically to `ψ (p s')` for paths to one diagram; for two diagrams `μ ≠ μ'`
under one diagram `ν` let some element of the Hecke algebra have a nonzero component between
the classes of two paths to `ν` through `μ` and through `μ'`; let the classes of the wall
remainders vanish, and let the unit object be a retract of `lpow X n` through the class of the
idempotent of a path to the column with `n` cells. Then `X` has a Pieri system on the alcove
diagrams of cyclic type `n`, and for `l ≥ n + 2` the Hecke maps `T_i ↦ t - (1 + t) e_i`
through the idempotent `e` of its column chain are onto. -/
theorem Ver.exists_alcovePieri_of_wordEnd (hn : 2 ≤ n) {l : ℕ} (hl : orderOf (q ^ 2) = l)
    (hnl : n < l)
    (ψ : ∀ m, End (OqSL.wordComodule q n m) →ₐ[ℂ] End (lpow (Ver.vectorObj q n) m))
    (e : Ver.vectorObj q n ⊗ Ver.vectorObj q n ⟶ Ver.vectorObj q n ⊗ Ver.vectorObj q n)
    (swap : ∀ m, Ver.vectorObj q n ⊗ lpow (Ver.vectorObj q n) m ≅
      lpow (Ver.vectorObj q n) m ⊗ Ver.vectorObj q n)
    (hψ : ∀ m, Function.Surjective (ψ m))
    (hincl : ∀ m (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m),
      ψ (m + 1) (OqSL.heckeEnd q n (m + 1) (HeckeAlgebraB.incl _ _ (Nat.le_succ m) x)) =
        ψ m (OqSL.heckeEnd q n m x) ▷ Ver.vectorObj q n)
    (hT : ∀ (m : ℕ) (i : Fin (m - 1)),
      ψ m (OqSL.heckeEnd q n m (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i)) =
        (q : ℂ) ^ 2 • 𝟙 (lpow (Ver.vectorObj q n) m) - (1 + (q : ℂ) ^ 2) • ePlace e m i)
    (hswap : ∀ m (g : lpow (Ver.vectorObj q n) m ⟶ lpow (Ver.vectorObj q n) m),
      (Ver.vectorObj q n ◁ g) ≫ (swap m).hom = (swap m).hom ≫ (g ▷ Ver.vectorObj q n))
    (hidem : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ),
      alcoveIdem q n l m μ s ≫ alcoveIdem q n l m μ s = alcoveIdem q n l m μ s)
    (horth : ∀ m (a b : Σ μ : Alc n l m, PieriPath (Alc.edge n l) m μ), a ≠ b →
      alcoveIdem q n l m a.1 a.2 ≫ alcoveIdem q n l m b.1 b.2 = 0)
    (hsucc : ∀ m (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
      (s : PieriPath (Alc.edge n l) m μ),
      alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ ≫ OqSL.heckeEnd q n (m + 1)
          (HeckeAlgebraB.incl _ _ (Nat.le_succ m) (alcoveElt q n l m μ s)) =
        alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ ∧
      OqSL.heckeEnd q n (m + 1)
          (HeckeAlgebraB.incl _ _ (Nat.le_succ m) (alcoveElt q n l m μ s)) ≫
          alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ =
        alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩)
    (hcol : ∀ s : PieriPath (Alc.edge n l) 2 (Alc.colLabel n l hnl hn),
      alcoveIdem q n l 2 (Alc.colLabel n l hnl hn) s =
        OqSL.heckeEnd q n 2 ((1 + (q : ℂ) ^ 2)⁻¹ • ((q : ℂ) ^ 2 • 1 -
          HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (n := 2) ⟨0, by omega⟩)))
    (hscalar : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ)
      (f : End (OqSL.wordComodule q n m)), ∃ c : ℂ,
        ψ m (alcoveIdem q n l m μ s ≫ f ≫ alcoveIdem q n l m μ s) =
          c • ψ m (alcoveIdem q n l m μ s))
    (hzero : ∀ m (μ μ' : Alc n l m), μ ≠ μ' → ∀ (s : PieriPath (Alc.edge n l) m μ)
      (s' : PieriPath (Alc.edge n l) m μ') (f : End (OqSL.wordComodule q n m)),
        ψ m (alcoveIdem q n l m μ s ≫ f ≫ alcoveIdem q n l m μ' s') = 0)
    (hiso : ∀ m (μ : Alc n l m) (s s' : PieriPath (Alc.edge n l) m μ),
      ∃ u u' : lpow (Ver.vectorObj q n) m ⟶ lpow (Ver.vectorObj q n) m,
        ψ m (alcoveIdem q n l m μ s) ≫ u ≫ ψ m (alcoveIdem q n l m μ s') ≫ u' ≫
          ψ m (alcoveIdem q n l m μ s) = ψ m (alcoveIdem q n l m μ s))
    (hconn : ∀ m (ν : Alc n l (m + 1)) (μ μ' : Alc n l m) (h : Alc.edge n l m μ ν)
      (h' : Alc.edge n l m μ' ν), μ ≠ μ' →
      ∃ (s : PieriPath (Alc.edge n l) m μ) (s' : PieriPath (Alc.edge n l) m μ')
        (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1)),
        ψ (m + 1) (alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ ≫ OqSL.heckeEnd q n (m + 1) x ≫
          alcoveIdem q n l (m + 1) ν ⟨⟨μ', h'⟩, s'⟩) ≠ 0)
    (hwall : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ),
      ψ (m + 1) (wallIdem q n l m μ s) = 0)
    (hne : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ),
      ψ m (alcoveIdem q n l m μ s) ≠ 0)
    (hdet : ∃ (s : PieriPath (Alc.edge n l) n (Alc.colLabel n l hnl le_rfl))
        (ν : 𝟙_ (Ver q n).1 ⟶ lpow (Ver.vectorObj q n) n)
        (ν' : lpow (Ver.vectorObj q n) n ⟶ 𝟙_ (Ver q n).1),
        ν ≫ ν' = 𝟙 _ ∧ ν' ≫ ν = ψ n (alcoveIdem q n l n (Alc.colLabel n l hnl le_rfl) s)) :
    ∃ P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l),
      P.IsCyclicType n (Alc.colLabel n l hnl le_rfl) ∧
      (∀ m μ (s : PieriPath (Alc.edge n l) m μ),
        P.proj m μ s ≫ P.incl m μ s = ψ m (alcoveIdem q n l m μ s)) ∧
      ∀ hl2 : n + 2 ≤ l,
        ∃ φ : ∀ m, HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m →ₐ[ℂ]
            End (lpow (Ver.vectorObj q n) m),
          (∀ (m : ℕ) (i : Fin (m - 1)),
            φ m (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) =
              (q : ℂ) ^ 2 • 𝟙 (lpow (Ver.vectorObj q n) m) -
                (1 + (q : ℂ) ^ 2) • ePlace (P.chainIdem (Alc.colChain n l hn hl2)) m i) ∧
          ∀ m, Function.Surjective (φ m) := by
  classical
  have hic : IsIdempotentComplete (Ver q n).1 := Ver.isIdempotentComplete q n
  have ht : 1 + (q : ℂ) ^ 2 ≠ 0 := one_add_sq_ne_zero_of_orderOf hl (by omega)
  have hpath := Alc.nonempty_pieriPath (n := n) (l := l) hn hnl
  -- `ψ` respects composition
  have hcomp : ∀ m (f g : End (OqSL.wordComodule q n m)), ψ m (f ≫ g) = ψ m f ≫ ψ m g :=
    fun m f g => map_mul (ψ m) g f
  -- the hypotheses of the abstract assembly
  have h_idem : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ),
      ψ m (alcoveIdem q n l m μ s) ≫ ψ m (alcoveIdem q n l m μ s) =
        ψ m (alcoveIdem q n l m μ s) := fun m μ s => by
    rw [← hcomp, hidem]
  have h_orth : ∀ m (a b : Σ μ : Alc n l m, PieriPath (Alc.edge n l) m μ), a ≠ b →
      ψ m (alcoveIdem q n l m a.1 a.2) ≫ ψ m (alcoveIdem q n l m b.1 b.2) = 0 :=
    fun m a b hab => by rw [← hcomp, horth m a b hab, map_zero]
  have h_step : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ),
      ψ m (alcoveIdem q n l m μ s) ▷ Ver.vectorObj q n =
        ∑ ν : Alc n l (m + 1), if h : Alc.edge n l m μ ν then
          ψ (m + 1) (alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩) else 0 := fun m μ s => by
    have h1 := hwall m μ s
    rw [wallIdem, wallElt, map_sub, map_sub, map_sum, map_sum, sub_eq_zero] at h1
    rw [alcoveIdem, ← hincl, h1]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : Alc.edge n l m μ ν
    · rw [dif_pos h, dif_pos h]
      rfl
    · rw [dif_neg h, dif_neg h, map_zero, map_zero]
  have h_sum : ∀ m, ∑ a : Σ μ : Alc n l m, PieriPath (Alc.edge n l) m μ,
      ψ m (alcoveIdem q n l m a.1 a.2) = 𝟙 (lpow (Ver.vectorObj q n) m) := by
    refine sum_sigma_pieriPath_eq_id (fun m μ s => ψ m (alcoveIdem q n l m μ s)) ?_ h_step
    rw [Fintype.sum_sigma, Fintype.sum_eq_single (Alc.colLabel n l hnl (Nat.zero_le n))
      fun μ hμ => absurd (Alc.eq_colLabel_zero hnl μ) hμ, Fintype.sum_unique,
      alcoveIdem_zero]
    exact map_one (ψ 0)
  have h_succ : ∀ m (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
      (s : PieriPath (Alc.edge n l) m μ),
      ψ (m + 1) (alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩) ≫
          (ψ m (alcoveIdem q n l m μ s) ▷ Ver.vectorObj q n) =
        ψ (m + 1) (alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩) ∧
      (ψ m (alcoveIdem q n l m μ s) ▷ Ver.vectorObj q n) ≫
          ψ (m + 1) (alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩) =
        ψ (m + 1) (alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩) := fun m μ ν h s => by
    obtain ⟨h1, h2⟩ := hsucc m μ ν h s
    rw [alcoveIdem, ← hincl, ← hcomp, ← hcomp]
    exact ⟨congrArg (ψ (m + 1)) h1, congrArg (ψ (m + 1)) h2⟩
  have h_scalar : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ)
      (f : lpow (Ver.vectorObj q n) m ⟶ lpow (Ver.vectorObj q n) m), ∃ c : ℂ,
        ψ m (alcoveIdem q n l m μ s) ≫ f ≫ ψ m (alcoveIdem q n l m μ s) =
          c • ψ m (alcoveIdem q n l m μ s) := fun m μ s f => by
    obtain ⟨f', rfl⟩ := hψ m f
    obtain ⟨c, hc⟩ := hscalar m μ s f'
    exact ⟨c, by rw [← hcomp, ← hcomp, hc]⟩
  have h_zero : ∀ m (μ μ' : Alc n l m) (s : PieriPath (Alc.edge n l) m μ)
      (s' : PieriPath (Alc.edge n l) m μ')
      (f : lpow (Ver.vectorObj q n) m ⟶ lpow (Ver.vectorObj q n) m), μ ≠ μ' →
        ψ m (alcoveIdem q n l m μ s) ≫ f ≫ ψ m (alcoveIdem q n l m μ' s') = 0 :=
    fun m μ μ' s s' f hμ => by
      obtain ⟨f', rfl⟩ := hψ m f
      rw [← hcomp, ← hcomp, hzero m μ μ' hμ s s' f']
  -- the Pieri system
  obtain ⟨P, hP⟩ := PieriSystem.exists_of_pathIdempotents (k := ℂ) (Ver.vectorObj q n)
    (Alc.colLabel n l hnl (Nat.zero_le n)) (Alc.eq_colLabel_zero hnl) hpath
    (fun m μ s => ψ m (alcoveIdem q n l m μ s)) h_idem h_orth h_sum hne h_succ h_scalar h_zero
    hiso swap (fun m μ s => hswap m _)
  refine ⟨P, ?_, hP, fun hl2 => ?_⟩
  · -- the cyclic type
    refine P.isCyclicType_of_retract hpath (fun Z hZ => Ver.exists_retract_lpow (by omega)
      (.inr (by omega)) Z) ?_
      fun m m' f hf => Ver.modEq_of_hom_ne_zero q n hn f hf
    obtain ⟨s, ν, ν', h1, h2⟩ := hdet
    exact ⟨s, ν, ν', h1, h2.trans (hP n _ s).symm⟩
  · -- the Hecke maps
    have he : P.chainIdem (Alc.colChain n l hn hl2) = e := by
      have key : ∀ (μ : Alc n l 2), μ = Alc.colLabel n l hnl hn →
          ∀ s : PieriPath (Alc.edge n l) 2 μ,
            lastTwo e (lpow (Ver.vectorObj q n) 0) = P.proj 2 μ s ≫ P.incl 2 μ s := by
        rintro μ rfl s
        rw [hP, hcol s]
        simp only [map_smul, map_sub, map_one]
        rw [hT 2, ePlace_last e 0, End.one_def, sub_sub_cancel, smul_smul, inv_mul_cancel₀ ht,
          one_smul]
      obtain ⟨s⟩ := hpath 2 ((Alc.colChain n l hn hl2).c 2)
      exact P.chainIdem_eq_of_lastTwo_eq _ (by exact_mod_cast hn) s
        (key _ (Alc.colChain_c n l hn hl2 hn) s)
    rw [he]
    refine ⟨fun m => (ψ m).comp (OqSL.heckeEnd q n m), fun m i => hT m i, fun m => ?_⟩
    rw [← AlgHom.range_eq_top]
    refine P.subalgebra_eq_top (fun m => ((ψ m).comp (OqSL.heckeEnd q n m)).range)
      (fun m f hf => ?_) (fun m μ s => ?_) (fun m ν μ μ' hμ => ?_) m
    · obtain ⟨x, rfl⟩ := hf
      exact ⟨HeckeAlgebraB.incl _ _ (Nat.le_succ m) x, hincl m x⟩
    · rw [hP]
      exact ⟨alcoveElt q n l m μ s, rfl⟩
    · obtain ⟨s, s', x, hx⟩ := hconn m ν μ.1 μ'.1 μ.2 μ'.2 fun h => hμ (Subtype.ext h)
      refine ⟨s, s', ψ (m + 1) (OqSL.heckeEnd q n (m + 1) x), ⟨x, rfl⟩, fun h0 => hx ?_⟩
      have h1 : (P.proj (m + 1) ν ⟨μ, s⟩ ≫ P.incl (m + 1) ν ⟨μ, s⟩) ≫
          ψ (m + 1) (OqSL.heckeEnd q n (m + 1) x) ≫
            P.proj (m + 1) ν ⟨μ', s'⟩ ≫ P.incl (m + 1) ν ⟨μ', s'⟩ = 0 := by
        calc (P.proj (m + 1) ν ⟨μ, s⟩ ≫ P.incl (m + 1) ν ⟨μ, s⟩) ≫
              ψ (m + 1) (OqSL.heckeEnd q n (m + 1) x) ≫
                P.proj (m + 1) ν ⟨μ', s'⟩ ≫ P.incl (m + 1) ν ⟨μ', s'⟩
            = P.proj (m + 1) ν ⟨μ, s⟩ ≫ (P.incl (m + 1) ν ⟨μ, s⟩ ≫
                ψ (m + 1) (OqSL.heckeEnd q n (m + 1) x) ≫ P.proj (m + 1) ν ⟨μ', s'⟩) ≫
                  P.incl (m + 1) ν ⟨μ', s'⟩ := by simp only [Category.assoc]
          _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]
      rw [hP (m + 1) ν ⟨μ, s⟩, hP (m + 1) ν ⟨μ', s'⟩] at h1
      rw [hcomp, hcomp]
      exact h1

/-- **The alcove Pieri system of the Verlinde category, with its path idempotents.** For a root
of unity `q` with `q ^ 2` of order `l > n ≥ 2`, the vector object of the Verlinde category of
`SL_n` at `q` has a Pieri system on the alcove diagrams, of cyclic type `n`, in which the summand
of a path is cut out by the class of the idempotent `alcoveIdem` of the path on the comodule of
words, and which has the Hecke maps of `VerlindeSL.Ver.exists_alcovePieri`. -/
theorem Ver.exists_alcovePieri_idem (hn : 2 ≤ n) {l : ℕ} (hl : orderOf (q ^ 2) = l) (hnl : n < l) :
    ∃ P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l),
      P.IsCyclicType n (Alc.colLabel n l hnl le_rfl) ∧
      (∀ m μ (s : PieriPath (Alc.edge n l) m μ),
        P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s)) ∧
      ∀ hl2 : n + 2 ≤ l,
        ∃ φ : ∀ m, HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m →ₐ[ℂ]
            End (lpow (Ver.vectorObj q n) m),
          (∀ (m : ℕ) (i : Fin (m - 1)),
            φ m (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) =
              (q : ℂ) ^ 2 • 𝟙 (lpow (Ver.vectorObj q n) m) -
                (1 + (q : ℂ) ^ 2) • ePlace (P.chainIdem (Alc.colChain n l hn hl2)) m i) ∧
          ∀ m, Function.Surjective (φ m) := by
  have ht : 1 + (q : ℂ) ^ 2 ≠ 0 := one_add_sq_ne_zero_of_orderOf hl (by omega)
  have hq : (q : ℂ) ^ 2 ≠ 1 := sq_ne_one_of_one_lt_orderOf (by omega)
  have hker := Ver.wordEnd_eq_zero_iff q n
  have hcomp : ∀ m (f g : End (OqSL.wordComodule q n m)),
      Ver.wordEnd q n m (f ≫ g) = Ver.wordEnd q n m f ≫ Ver.wordEnd q n m g :=
    fun m f g => map_mul (Ver.wordEnd q n m) g f
  -- the facts about the idempotents of the paths on words
  have hidem := alcoveIdem_comp_self (q := q) hl hnl
  have horth := alcoveIdem_comp_of_ne (q := q) hl hnl
  have hsucc : ∀ m (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
      (s : PieriPath (Alc.edge n l) m μ), _ :=
    fun m μ ν h s => alcoveIdem_succ_of_comp_self q n (by omega) hq μ ν h s (hidem m μ s)
  have hiso := exists_alcoveIdem_iso (q := q) hn hl hnl
  have hwall := isNegligible_wallIdem (q := q) hn hl hnl
  have hrank := isRankOne_alcoveIdem (q := q) hn hl hnl
  have hzero := isNegligible_alcoveIdem_comp_comp_of_forall hn hl hnl hidem horth hsucc
    (heckeEnd_jmMul_comp_alcoveIdem hl hnl) hrank hwall
  -- the assembly
  refine Ver.exists_alcovePieri_of_wordEnd q n hn hl hnl (Ver.wordEnd q n)
    (Ver.squareEnd q n (OqSL.vectorAntisym q n)) (fun m => (Ver.exists_swap q n m).choose)
    (Ver.wordEnd_surjective q n) (Ver.wordEnd_heckeEnd_incl q n) (Ver.wordEnd_heckeEnd_T q n ht)
    (fun m => (Ver.exists_swap q n m).choose_spec) hidem horth hsucc
    (alcoveIdem_col_two hn hnl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun m μ s f =>
      exists_map_eq_smul_of_isRankOne (Ver.wordEnd q n m) (hker m) (hrank m μ s) f
  · exact fun m μ μ' hμ s s' f => (hker m _).2 (hzero m μ μ' hμ s s' f)
  · intro m μ s s'
    obtain ⟨u, u', h⟩ := hiso m μ s s'
    refine ⟨Ver.wordEnd q n m u, Ver.wordEnd q n m u', ?_⟩
    have h1 := congrArg (Ver.wordEnd q n m) h
    simp only [hcomp] at h1
    exact h1
  · intro m ν μ μ' h h' hμ
    cases m with
    | zero =>
      exact absurd ((Alc.eq_colLabel_zero hnl μ).trans (Alc.eq_colLabel_zero hnl μ').symm) hμ
    | succ m =>
      obtain ⟨κ, h₁, h₁'⟩ := Alc.exists_edge_edge_of_ne h h' hμ
      obtain ⟨r⟩ := Alc.nonempty_pieriPath (n := n) (l := l) hn hnl m κ
      obtain ⟨γ, hγ, hsw⟩ := exists_alcoveIdem_swap hn hl hnl m κ μ μ' ν h₁ h h₁' h' hμ r
      refine ⟨⟨⟨κ, h₁⟩, r⟩, ⟨⟨κ, h₁'⟩, r⟩,
        HeckeAlgebraB.T _ _ (n := m + 2) ⟨m, Nat.lt_succ_self m⟩, fun h0 => ?_⟩
      have h1 := congrArg (Ver.wordEnd q n (m + 2)) hsw
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (alcoveIdem q n l (m + 2) ν
        ⟨⟨μ', h'⟩, ⟨⟨κ, h₁'⟩, r⟩⟩), hcomp,
        show Ver.wordEnd q n (m + 2) (alcoveIdem q n l (m + 2) ν ⟨⟨μ, h⟩, ⟨⟨κ, h₁⟩, r⟩⟩ ≫
          OqSL.heckeEnd q n (m + 2) (HeckeAlgebraB.T _ _ (n := m + 2) ⟨m, Nat.lt_succ_self m⟩) ≫
            alcoveIdem q n l (m + 2) ν ⟨⟨μ', h'⟩, ⟨⟨κ, h₁'⟩, r⟩⟩) = 0 from h0,
        Limits.zero_comp, map_smul] at h1
      exact map_ne_zero_of_isRankOne (Ver.wordEnd q n (m + 2)) (hker _) (hrank _ ν _)
        ((smul_eq_zero.1 h1.symm).resolve_left hγ)
  · exact fun m μ s => (hker (m + 1) _).2 (hwall m μ s)
  · exact fun m μ s => map_ne_zero_of_isRankOne (Ver.wordEnd q n m) (hker m) (hrank m μ s)
  · obtain ⟨s⟩ := Alc.nonempty_pieriPath (n := n) (l := l) hn hnl n (Alc.colLabel n l hnl le_rfl)
    obtain ⟨ν, ν', h1, h2⟩ := Ver.exists_unit_retract_colLabel q n hl hnl s
    exact ⟨s, ν, ν', h1, h2⟩

/-- **The alcove Pieri system of the Verlinde category, with its Hecke maps.** For a root of
unity `q` with `q ^ 2` of order `l > n ≥ 2`, the vector object of the Verlinde category of
`SL_n` at `q` has a Pieri system on the alcove diagrams, of cyclic type `n` with the column of
`n` cells as determinant label, and if `l ≥ n + 2` the Hecke algebras with parameter
`t = q ^ 2` map onto the endomorphism algebras of its tensor powers by
`T_i ↦ t - (1 + t) e_i`, where `e` is the idempotent of the column chain.

The summands are the classes of the idempotents `alcoveIdem` of the paths of alcove diagrams
on the comodules of words: these are orthogonal idempotents of rank one for the quantum trace,
the maps between the idempotents of paths to different diagrams and the wall remainders are
negligible, the idempotents of two paths to one diagram are equivalent, and the generator of
the last two strands exchanges the idempotents of two paths that differ in their last two
steps, up to a nonzero factor. -/
theorem Ver.exists_alcovePieri (hn : 2 ≤ n) {l : ℕ} (hl : orderOf (q ^ 2) = l) (hnl : n < l) :
    ∃ P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l),
      P.IsCyclicType n (Alc.colLabel n l hnl le_rfl) ∧
      ∀ hl2 : n + 2 ≤ l,
        ∃ φ : ∀ m, HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m →ₐ[ℂ]
            End (lpow (Ver.vectorObj q n) m),
          (∀ (m : ℕ) (i : Fin (m - 1)),
            φ m (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) =
              (q : ℂ) ^ 2 • 𝟙 (lpow (Ver.vectorObj q n) m) -
                (1 + (q : ℂ) ^ 2) • ePlace (P.chainIdem (Alc.colChain n l hn hl2)) m i) ∧
          ∀ m, Function.Surjective (φ m) := by
  obtain ⟨P, hP, -, hφ⟩ := Ver.exists_alcovePieri_idem q n hn hl hnl
  exact ⟨P, hP, hφ⟩

end VerlindeSL
