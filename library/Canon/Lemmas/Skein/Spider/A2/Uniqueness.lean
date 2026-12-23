/-
Interpretations of the A2 spider are unique up to normalisation.
-/
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.Skein.Spider.A2.Equivalence
import Canon.Lemmas.WebCategory.ScaledPieces

/-!
# Interpretations of the A2 spider are unique up to normalisation

The invariants of a strand and its dual, and those of the legs of a vertex, form a line.  So the
values of two interpretations on the cups and the vertices agree up to scalars.  The turns of the
vertices and the bigon relation leave two free scalars, and the invariants of a web agree up to a
product of their powers that depends only on the ends of the web.  In particular any two
interpretations are isomorphic functors, and each of them is full and faithful.

## Main definitions

* `Skein.A2.normalisation`: the scalar of a word.

## Main results

* `Skein.A2.SpiderFunctor.exists_smul_invariant_eq`: the comparison of the invariants.
* `Skein.A2.SpiderFunctor.nonempty_iso`: interpretations are isomorphic.
* `Skein.A2.SpiderFunctor.full_and_faithful`: every interpretation is full and faithful.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.A2Layers

/-- There is at most one returning path with two given letters. -/
instance (x y : A2.signature.Colour) : Subsingleton (WordPath [x, y]) where
  allEq := by
    have key {x y : Bool} {i j : Fin 3} (h : Fits 0 [(x, i), (y, j)] 0) : i = 0 ∧ j = 2 := by
      simp only [Fits, Prod.le_def] at h
      revert x y i j
      decide +kernel
    rintro ⟨π, hl, hf⟩ ⟨π', hl', hf'⟩
    obtain ⟨⟨a, i⟩, ⟨b, j⟩, rfl⟩ := List.length_eq_two.1 (by simpa using congrArg List.length hl)
    obtain ⟨⟨a', i'⟩, ⟨b', j'⟩, rfl⟩ :=
      List.length_eq_two.1 (by simpa using congrArg List.length hl')
    obtain ⟨rfl, rfl⟩ := key hf
    obtain ⟨rfl, rfl⟩ := key hf'
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using hl.trans hl'.symm
    rfl

/-- There is at most one returning path with three given letters. -/
instance (x y z : A2.signature.Colour) : Subsingleton (WordPath [x, y, z]) where
  allEq := by
    have key {x y z : Bool} {i j k : Fin 3} (h : Fits 0 [(x, i), (y, j), (z, k)] 0) :
        i = 0 ∧ j = 1 ∧ k = 2 := by
      simp only [Fits, Prod.le_def] at h
      revert x y z i j k
      decide +kernel
    rintro ⟨π, hl, hf⟩ ⟨π', hl', hf'⟩
    obtain ⟨⟨a, i⟩, ⟨b, j⟩, ⟨c, k⟩, rfl⟩ :=
      List.length_eq_three.1 (by simpa using congrArg List.length hl)
    obtain ⟨⟨a', i'⟩, ⟨b', j'⟩, ⟨c', k'⟩, rfl⟩ :=
      List.length_eq_three.1 (by simpa using congrArg List.length hl')
    obtain ⟨rfl, rfl, rfl⟩ := key hf
    obtain ⟨rfl, rfl, rfl⟩ := key hf'
    obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ b = b' ∧ c = c' := by simpa using hl.trans hl'.symm
    rfl

variable {K : Type} [Field K] {q : Kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- If a word has at most one returning path, its invariants are multiples of any that is not
zero. -/
theorem exists_eq_smul {s : List A2.signature.Colour} [Subsingleton (WordPath s)]
    (φ : 𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))) ⟶
      tensorWord (A2.strandRep q) s) {ψ : 𝟙_ _ ⟶ tensorWord (A2.strandRep q) s} (h : ψ ≠ 0) :
    ∃ a : K, φ = a • ψ := by
  let i := (invariantEquiv q s).symm
  obtain ⟨π, hπ⟩ : ∃ π : WordPath s, invariantCoord q s (i ψ) π.1 ≠ 0 := by
    by_contra! h'
    exact h (i.map_eq_zero_iff.1 (invariant_eq_zero_of_paths q _ h'))
  refine ⟨invariantCoord q s (i φ) π.1 / invariantCoord q s (i ψ) π.1,
    i.injective (sub_eq_zero.1 (invariant_eq_zero_of_paths q _ fun π' => ?_))⟩
  rw [Subsingleton.elim π' π]
  simp [div_mul_cancel₀ _ hπ]

end Skein.A2Layers

namespace Skein.A2

open PlanarWebSignature PlanarWebCategory PresentedBicategory

variable {K : Type} [Field K]

/-- The scalar of a word for the scalar `a` of a strand and its dual and the scalar `b` of three
strands upwards. -/
def normalisation (a b : Kˣ) (x : List signature.Colour) : Kˣ :=
  a ^ x.count (-1) * b ^ ((x.map fun e => (e : ℤ)).sum / 3)

variable {q : Kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

namespace SpiderFunctor

/-- The value of a cup is not zero. -/
theorem wordMap_cup_ne_zero (Φ : SpiderFunctor q) (e : signature.Colour) :
    wordMap Φ.functor Φ.strandIso (piece _ (.cup e)) ≠ 0 := by
  have h := PlanarWebCategory.wordMap_cup_ne_zero (v := (-e : ℤˣ)) (c := (-e : ℤˣ)) rfl
    (wordMap_vertex_ne_zero (e := Φ.strandIso) (Φ.map_vertex_ne_zero _))
  rwa [signature.dual_dual] at h

/-- The values of two interpretations on the pieces agree up to scalars, and these are the quotients
of the scalars of words. -/
theorem exists_scalars (Φ Ψ : SpiderFunctor q) :
    ∃ (a b : Kˣ) (κ : signature.Piece → K), (∀ p, wordMap Φ.functor Φ.strandIso (piece _ p) =
      κ p • wordMap Ψ.functor Ψ.strandIso (piece _ p)) ∧ ∀ p l r,
        κ p * normalisation a b (l ++ p.dom ++ r) = normalisation a b (l ++ p.cod ++ r) := by
  choose α hα using fun e : signature.Colour => A2Layers.exists_eq_smul (s := [e, -e])
    (wordMap Φ.functor Φ.strandIso (piece _ (.cup e))) (Ψ.wordMap_cup_ne_zero e)
  choose m hm using fun e : signature.Vertex => A2Layers.exists_eq_smul (s := [e, e, e])
    (wordMap Φ.functor Φ.strandIso (piece _ (.vertex e)))
    (wordMap_vertex_ne_zero (e := Ψ.strandIso) (Ψ.map_vertex_ne_zero e))
  have hα0 (e : signature.Colour) : α e ≠ 0 := fun h =>
    Φ.wordMap_cup_ne_zero e ((hα e).trans (smul_eq_zero_of_left h _))
  have hm0 (e : signature.Vertex) : m e ≠ 0 := fun h => wordMap_vertex_ne_zero
    (Φ.map_vertex_ne_zero e) ((hm e).trans (smul_eq_zero_of_left h _))
  let κ : signature.Piece → K
    | .cup e => α e
    | .cap e => (α (-e))⁻¹
    | .vertex e => m e
  have hκ (p : signature.Piece) : wordMap Φ.functor Φ.strandIso (piece _ p) =
      κ p • wordMap Ψ.functor Ψ.strandIso (piece _ p) := by
    rcases p with e | e | e
    · exact hα e
    · exact (eq_inv_smul_iff₀ (hα0 (-e))).2 (smul_wordMap_cap (hα (-e)))
    · exact hm e
  have hturn (e : signature.Vertex) : α (-e) = α e := by
    have h := smul_left_injective K
      (wordMap_vertex_ne_zero (e := Ψ.strandIso) (Ψ.map_vertex_ne_zero e))
      ((hm e).symm.trans (wordMap_turn hκ (v := e) rfl))
    have h₁ : m e = α (-e) * m e * (α (- -e))⁻¹ := h
    rw [neg_neg, mul_right_comm, eq_comm, mul_eq_right₀ (hm0 e)] at h₁
    exact (mul_inv_eq_one₀ (hα0 e)).1 h₁
  have hbigon : m 1 * m (-1) = α 1 ^ 3 := by
    have h₁ := prod_eq_one hκ (bigonLayers_isWeb 1)
      (qInt_ne_zero q (fun n hn => not_not.1 fun h => hq.out _
        (Int.natAbs_ne_zero.2 h) (pow_natAbs_eq_one.2 hn)) two_ne_zero) (Relation.bigon (v := q) 1)
      (id_ne_zero_of_cup (Ψ.wordMap_cup_ne_zero 1))
    have h₂ : m (-1) * ((α 1)⁻¹ * (m 1 * ((α 1)⁻¹ * (α 1)⁻¹))) = 1 := by
      simpa [bigonLayers, κ, hturn] using h₁
    have h₃ := hα0 1
    field_simp at h₂
    rw [mul_comm, h₂]
  obtain ⟨a, ha⟩ : ∃ a : Kˣ, ∀ e, α e = a := ⟨.mk0 _ (hα0 1), fun e => by
    obtain rfl | rfl := Int.units_eq_one_or e
    · rfl
    · exact hturn 1⟩
  obtain ⟨b, hb⟩ : ∃ b : Kˣ, m 1 = b := ⟨.mk0 _ (hm0 1), rfl⟩
  have hb' : m (-1) = a ^ 3 / b := by
    rw [eq_div_iff b.ne_zero, mul_comm, ← hb, hbigon, ha]
  have hn (i j : ℤ) : (i + (1 + (1 + (1 + j)))) / 3 = (i + j) / 3 + 1 := by omega
  have hn' (i j : ℤ) : (i + (-1 + (-1 + (-1 + j)))) / 3 = (i + j) / 3 - 1 := by omega
  refine ⟨a, b, κ, hκ, fun p l r => ?_⟩
  rcases p with e | e | e
  · obtain rfl | rfl := Int.units_eq_one_or e <;>
      simp [κ, normalisation, Piece.dom, Piece.cod, ha] <;> ring
  · obtain rfl | rfl := Int.units_eq_one_or e <;>
      simp [κ, normalisation, Piece.dom, Piece.cod, ha] <;> field_simp <;> ring
  · obtain rfl | rfl := Int.units_eq_one_or e
    · simp [κ, normalisation, Piece.dom, Piece.cod, hb, hn, zpow_add_one₀ b.ne_zero]
      ring
    · simp [κ, normalisation, Piece.dom, Piece.cod, hb', hn', zpow_sub_one₀ b.ne_zero]
      field_simp
      ring

/-- **An interpretation of the A2 spider is unique up to normalisation**: there are scalars `a` and
`b` by whose powers the invariants of two interpretations differ, and the exponents depend only on
the ends of the web. -/
theorem exists_smul_invariant_eq (Φ Ψ : SpiderFunctor q) :
    ∃ a b : Kˣ, ∀ {s : List signature.Colour} (w : (⟨[]⟩ : Spider q) ⟶ ⟨s⟩),
      Φ.invariant w = normalisation a b s • Ψ.invariant w := by
  obtain ⟨a, b, κ, hκ, h⟩ := Φ.exists_scalars Ψ
  refine ⟨a, b, fun {s} w => ?_⟩
  have h₁ := smul_wordMap_eq (χ := fun x => (normalisation a b x : K)) hκ h w
  have h₂ : normalisation a b [] = 1 := by simp [normalisation]
  rw [h₂, Units.val_one, one_smul] at h₁
  exact h₁

/-- Any two interpretations of the A2 spider are isomorphic functors. -/
theorem nonempty_iso (Φ Ψ : SpiderFunctor q) : Nonempty (Φ.functor ≅ Ψ.functor) := by
  obtain ⟨a, b, κ, hκ, h⟩ := Φ.exists_scalars Ψ
  exact nonempty_iso_of_scaledPieces hκ h

/-- Every interpretation of the A2 spider is full and faithful. -/
theorem full_and_faithful (Φ : SpiderFunctor q) : Φ.functor.Full ∧ Φ.functor.Faithful := by
  obtain ⟨i⟩ := (A2Layers.interpretation q).nonempty_iso Φ
  obtain ⟨_, _⟩ := A2Layers.full_and_faithful_interpretation q
  exact ⟨.of_iso i, .of_iso i⟩

end SpiderFunctor

end Skein.A2
