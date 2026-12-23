/-
Interpretations of the B2 spider are unique up to normalisation.
-/
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.Skein.Spider.B2.Basis
import Canon.Lemmas.Skein.Spider.B2.Encode
import Canon.Lemmas.WebCategory.ScaledPieces

/-!
# Interpretations of the B2 spider are unique up to normalisation

The invariants of two equal strands, and those of the legs of a vertex, form a line.  So the values
of two interpretations on the cups and the vertices agree up to scalars.  The turns of the vertex
and the bigon relation leave two free scalars, one for each kind of strand, and the invariants of a
web agree up to a product of their powers that depends only on the ends of the web.  In particular
any two interpretations are isomorphic functors, and each of them is full and faithful.

## Main definitions

* `Skein.B2.normalisation`: the scalar of a word.

## Main results

* `Skein.B2.SpiderFunctor.exists_smul_invariant_eq`: the comparison of the invariants.
* `Skein.B2.SpiderFunctor.nonempty_iso`: interpretations are isomorphic.
* `Skein.B2.SpiderFunctor.full_and_faithful`: every interpretation is full and faithful.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.B2

open PlanarWebSignature PlanarWebCategory PresentedBicategory

variable {K : Type} [Field K]

/-- The scalar of a word for the scalars `a` of two single strands and `b` of a double strand. -/
def normalisation (a b : Kˣ) (x : List Strand) : Kˣ :=
  a ^ (x.count .single / 2) * b ^ x.count .double

/-- The layers of the bigon fit together. -/
theorem isWeb_bigonLayers : signature.IsWeb [.double] [.double] bigonLayers := by
  simp [bigonLayers, isDiag_cons_iff, isDiag_nil_iff, Piece.dom, Piece.cod]

variable {q : Kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- If a word has at most one path to zero, its invariants are multiples of any that is not zero. -/
theorem exists_eq_smul {x : List Strand} (hx : (pathsTo x).card ≤ 1)
    (φ : 𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
      tensorWord (strandRep q) x) {ψ : 𝟙_ _ ⟶ tensorWord (strandRep q) x} (h : ψ ≠ 0) :
    ∃ a : K, φ = a • ψ := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 ((finrank_invariants_le q x).trans hx)
  obtain ⟨a, rfl⟩ := hv φ
  obtain ⟨b, rfl⟩ := hv ψ
  exact ⟨a / b, by rw [← mul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul h)]⟩

namespace SpiderFunctor

/-- The value of a cup is not zero. -/
theorem wordMap_cup_ne_zero (Φ : SpiderFunctor q) (c : Strand) :
    wordMap Φ.functor Φ.strandIso (piece _ (.cup c)) ≠ 0 := by
  obtain ⟨v, t, hv⟩ : ∃ v t, signature.legs v = c :: t := by
    cases c
    · exact ⟨0, _, rfl⟩
    · exact ⟨2, _, rfl⟩
  exact PlanarWebCategory.wordMap_cup_ne_zero hv
    (wordMap_vertex_ne_zero (Φ.map_vertex_ne_zero _))

/-- The values of two interpretations on the pieces agree up to scalars, and these are the quotients
of the scalars of words. -/
theorem exists_scalars (Φ Ψ : SpiderFunctor q) :
    ∃ (a b : Kˣ) (κ : signature.Piece → K), (∀ p, wordMap Φ.functor Φ.strandIso (piece _ p) =
      κ p • wordMap Ψ.functor Ψ.strandIso (piece _ p)) ∧ ∀ p l r,
        κ p * normalisation a b (l ++ p.dom ++ r) = normalisation a b (l ++ p.cod ++ r) := by
  choose α hα using fun c : Strand => exists_eq_smul (x := [c, c]) (by cases c <;> decide +kernel)
    (wordMap Φ.functor Φ.strandIso (piece _ (.cup c))) (Ψ.wordMap_cup_ne_zero c)
  choose m hm using fun i : signature.Vertex => exists_eq_smul (x := signature.legs i)
    (by revert i; decide +kernel)
    (wordMap Φ.functor Φ.strandIso (piece _ (.vertex i)))
    (wordMap_vertex_ne_zero (Ψ.map_vertex_ne_zero i))
  have hα0 (c : Strand) : α c ≠ 0 := fun h =>
    Φ.wordMap_cup_ne_zero c ((hα c).trans (smul_eq_zero_of_left h _))
  have hm0 : m 0 ≠ 0 := fun h =>
    wordMap_vertex_ne_zero (Φ.map_vertex_ne_zero 0) ((hm 0).trans (smul_eq_zero_of_left h _))
  let κ : signature.Piece → K
    | .cup c => α c
    | .cap c => (α c)⁻¹
    | .vertex i => m i
  have hκ (p : signature.Piece) : wordMap Φ.functor Φ.strandIso (piece _ p) =
      κ p • wordMap Ψ.functor Ψ.strandIso (piece _ p) := by
    rcases p with c | c | i
    · exact hα c
    · exact (eq_inv_smul_iff₀ (hα0 c)).2 (smul_wordMap_cap (hα c))
    · exact hm i
  have hturn (i : signature.Vertex) : m (i + 1) = m i := by
    obtain ⟨c, t, hc⟩ : ∃ c t, signature.legs i = c :: t := by
      fin_cases i <;> exact ⟨_, _, rfl⟩
    refine (smul_left_injective K (wordMap_vertex_ne_zero (Ψ.map_vertex_ne_zero (i + 1)))
      ((hm (i + 1)).symm.trans (wordMap_turn hκ hc))).trans ?_
    change α c * m i * (α c)⁻¹ = m i
    rw [mul_right_comm, mul_inv_cancel₀ (hα0 c), one_mul]
  have hbigon : m 0 ^ 2 = α .single ^ 2 * α .double := by
    have h₁ := prod_eq_one hκ isWeb_bigonLayers
      (pow_ne_zero 2 (qInt_ne_zero q (fun n hn => not_not.1 fun h => hq.out _
        (Int.natAbs_ne_zero.2 h) (pow_natAbs_eq_one.2 hn)) two_ne_zero)) (Relation.bigon (v := q))
      (id_ne_zero_of_cup (Ψ.wordMap_cup_ne_zero .double))
    have h₂ : m 0 * ((α .double)⁻¹ * (m 0 * ((α .single)⁻¹ * (α .single)⁻¹))) = 1 := by
      have : m 2 = m 0 := (hturn 1).trans (hturn 0)
      simpa [bigonLayers, κ, this] using h₁
    have h₃ := hα0 .single
    have h₄ := hα0 .double
    field_simp at h₂
    rw [h₂, mul_comm]
  obtain ⟨a, ha⟩ : ∃ a : Kˣ, α .single = a := ⟨.mk0 _ (hα0 .single), rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Kˣ, m 0 = a * b :=
    ⟨.mk0 _ (div_ne_zero hm0 (hα0 .single)), by simp [ha, mul_div_cancel₀]⟩
  have hd : α .double = b ^ 2 := by
    rw [hb, ha, mul_pow] at hbigon
    exact (mul_left_cancel₀ (pow_ne_zero 2 a.ne_zero) hbigon).symm
  have hi (i : signature.Vertex) : m i = a * b := by
    fin_cases i
    · exact hb
    · exact (hturn 0).trans hb
    · exact (hturn 1).trans ((hturn 0).trans hb)
  have hn (i j : ℕ) : (i + (j + 1 + 1)) / 2 = (i + j) / 2 + 1 := by omega
  refine ⟨a, b, κ, hκ, fun p l r => ?_⟩
  rcases p with (_ | _) | (_ | _) | i
  · simp [κ, normalisation, Piece.dom, Piece.cod, hn, pow_succ, ha]
    ring
  · simp [κ, normalisation, Piece.dom, Piece.cod, pow_succ, hd]
    ring
  · simp [κ, normalisation, Piece.dom, Piece.cod, hn, pow_succ, ha]
    field_simp
  · simp [κ, normalisation, Piece.dom, Piece.cod, pow_succ, hd]
    field_simp
    ring
  · fin_cases i <;> simp [κ, normalisation, Piece.dom, Piece.cod, hn, pow_succ, hi] <;> ring

/-- **An interpretation of the B2 spider is unique up to normalisation**: there are scalars `a` and
`b` by whose powers the invariants of two interpretations differ, and the exponents depend only on
the ends of the web. -/
theorem exists_smul_invariant_eq (Φ Ψ : SpiderFunctor q) :
    ∃ a b : Kˣ, ∀ {s : List Strand} (w : extendedSignature.WebClass [] s),
      Φ.invariant w = normalisation a b s • Ψ.invariant w := by
  obtain ⟨a, b, κ, hκ, h⟩ := Φ.exists_scalars Ψ
  refine ⟨a, b, fun {s} w => ?_⟩
  have h₁ := smul_wordMap_eq (χ := fun x => (normalisation a b x : K)) hκ h
    (expandClass q w : (⟨[]⟩ : Spider q) ⟶ ⟨s⟩)
  have h₂ : normalisation a b [] = 1 := by simp [normalisation]
  rw [h₂, Units.val_one, one_smul] at h₁
  exact h₁

/-- Any two interpretations of the B2 spider are isomorphic functors. -/
theorem nonempty_iso (Φ Ψ : SpiderFunctor q) : Nonempty (Φ.functor ≅ Ψ.functor) := by
  obtain ⟨a, b, κ, hκ, h⟩ := Φ.exists_scalars Ψ
  exact nonempty_iso_of_scaledPieces hκ h

/-- Every interpretation of the B2 spider is full and faithful. -/
theorem full_and_faithful (Φ : SpiderFunctor q) : Φ.functor.Full ∧ Φ.functor.Faithful := by
  obtain ⟨i⟩ : Nonempty (interpretationFunctor q ≅ Φ.functor) := (interpretation q).nonempty_iso Φ
  obtain ⟨_, _⟩ := full_and_faithful_of_code (q := q) exists_code_nonElliptic
  exact ⟨.of_iso i, .of_iso i⟩

end SpiderFunctor

end Skein.B2
