import Canon.Lemmas.SingularHomology.TopPairSequence

/-!
# Integer multiples of the connecting map of a pair

For a pair of spaces `P = (X, A)`, the connecting map of the short exact sequence
`0 → C(A) → C(X) → C(X, A) → 0` sends the class of a chain `α` of `X` whose boundary is a chain
`β` of `A` to the class of `β` (`TopPair.chainSequence_δ_class`).  Over `ℚ` no other integer
multiple of a nonzero connecting map does so.

## Main results

* `TopPair.chainSequence_δ_eq_zero_of_zsmul_formula`: over `ℚ`, if the multiple of the
  connecting map by an integer `m ≠ 1` satisfies the formula `∂[α] = [∂α]`, then the connecting
  map is zero.
-/

noncomputable section

open CategoryTheory Limits

namespace TopPair

/-- Over `ℚ`, if the multiple `m • ∂` of the connecting map of a pair by an integer `m ≠ 1` sends
the class of every chain `α` of `X` whose boundary is a chain `β` of `A` to the class of `β`, then
the connecting map `∂` is zero: it satisfies the same formula, so that `(m - 1) • ∂` vanishes on
every relative class. -/
theorem chainSequence_δ_eq_zero_of_zsmul_formula (P : TopPair.{0}) (n : ℕ) (m : ℤ) (hm : m ≠ 1)
    (H : ∀ (α : ((TopCat.singularChainComplex ℚ).obj P.fst).X (n + 1))
      (β : ((TopCat.singularChainComplex ℚ).obj P.snd).X n),
      (((TopCat.singularChainComplex ℚ).map P.map).f n).hom β =
        (((TopCat.singularChainComplex ℚ).obj P.fst).d (n + 1) n).hom α →
      ∃ (a : (P.singularChainComplex ℚ).cycles (n + 1))
        (b : ((TopCat.singularChainComplex ℚ).obj P.snd).cycles n),
        ((P.singularChainComplex ℚ).iCycles (n + 1)).hom a =
          ((cokernel.π ((TopCat.singularChainComplex ℚ).map P.map)).f (n + 1)).hom α ∧
        (((TopCat.singularChainComplex ℚ).obj P.snd).iCycles n).hom b = β ∧
        (m • (chainSequence_shortExact ℚ P).δ (n + 1) n rfl).hom
            (((P.singularChainComplex ℚ).homologyπ (n + 1)).hom a) =
          (((TopCat.singularChainComplex ℚ).obj P.snd).homologyπ n).hom b) :
    (chainSequence_shortExact ℚ P).δ (n + 1) n rfl = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  obtain ⟨α, β, a, h, hα, rfl⟩ := exists_chain_of_relativeClass ℚ P n c
  obtain ⟨a', b', ha', hb', e'⟩ := H α β h
  obtain ⟨a'', b'', ha'', hb'', e''⟩ := chainSequence_δ_class ℚ P n α β h
  have hinjX := (ModuleCat.mono_iff_injective ((P.singularChainComplex ℚ).iCycles (n + 1))).1
    inferInstance
  have hinjA := (ModuleCat.mono_iff_injective
    (((TopCat.singularChainComplex ℚ).obj P.snd).iCycles n)).1 inferInstance
  have ea' : a' = a := hinjX (ha'.trans hα.symm)
  have ea'' : a'' = a := hinjX (ha''.trans hα.symm)
  have eb : b' = b'' := hinjA (hb'.trans hb''.symm)
  rw [ea', eb] at e'
  rw [ea''] at e''
  have hx : m • ((chainSequence_shortExact ℚ P).δ (n + 1) n rfl).hom
      (((P.singularChainComplex ℚ).homologyπ (n + 1)).hom a) =
      ((chainSequence_shortExact ℚ P).δ (n + 1) n rfl).hom
        (((P.singularChainComplex ℚ).homologyπ (n + 1)).hom a) := e'.trans e''.symm
  have h2 : ((m - 1 : ℤ) : ℚ) • ((chainSequence_shortExact ℚ P).δ (n + 1) n rfl).hom
      (((P.singularChainComplex ℚ).homologyπ (n + 1)).hom a) = 0 := by
    rw [Int.cast_smul_eq_zsmul, sub_smul, one_smul, hx, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (Int.cast_ne_zero.2 (sub_ne_zero.2 hm))

end TopPair
