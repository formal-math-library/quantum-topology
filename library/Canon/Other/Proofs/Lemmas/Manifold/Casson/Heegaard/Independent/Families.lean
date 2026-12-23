import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.System
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SmoothTuple
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Flow

/-!
# The family of maps joining two moved images of a handlebody

Restrictions of the representations of a handlebody form a constant equivariant family, and
isotopies carry equivariant families to equivariant families. For a splitting pair the meetings
of a family so moved with the second handlebody stay, over a compact interval of times, in a
compact set of pairs of irreducible tuples: outside the supports of the isotopies they lie in the
compact intersection of the two images.

## Main definitions

* `Canon.CassonHeegaard.irreduciblePairs`

## Main results

* `Canon.CassonHeegaard.IsEquivariantFamily.comp_isotopy`
* `Canon.CassonHeegaard.IsSplittingPair.isCompact_isotopy_meetings`
-/

noncomputable section

open Set Function Topology
open scoped ContDiff

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The restriction along words sending irreducible tuples to representations of the surface is
an equivariant family. -/
theorem isEquivariantFamily_restriction {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : handlebodyImage w ⊆ surfaceRepresentations g) :
    IsEquivariantFamily fun _ => restriction w := by
  obtain ⟨F, hF, hFw⟩ := isSmoothFamily_iff.1 (isSmoothFamily_wordMap w)
  exact ⟨⟨F, hF, fun t u _ => hFw t u⟩, fun _ u hu => hw ⟨u, hu, rfl⟩,
    fun _ u _ k => wordMap_conjugate w k u⟩

/-- An isotopy, at smoothly varying times, carries an equivariant family to one. -/
theorem IsEquivariantFamily.comp_isotopy
    {f : ℝ → SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hf : IsEquivariantFamily f) (hΦ : IsEquivariantIsotopy Φ) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) : IsEquivariantFamily fun t u => Φ (τ t) (f t u) where
  smooth := by
    obtain ⟨F, hF, hFf⟩ := hf.smooth
    obtain ⟨G, _, hG, -, hGΦ⟩ := hΦ.smooth
    exact ⟨fun t e => G (τ t) (F t e), hG.comp ((hτ.comp contDiff_fst).prodMk hF),
      fun t u hu => by beta_reduce; rw [hFf t u hu, (hGΦ _ _ (hf.mem t u hu)).1]⟩
  mem t u hu := (hΦ.bijOn _).mapsTo (hf.mem t u hu)
  map_conjugate t u hu k := by rw [hf.map_conjugate t u hu k, hΦ.map_conjugate _ _ (hf.mem t u hu)]

/-- The pairs of irreducible tuples. -/
def irreduciblePairs (g : ℕ) : Set (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) :=
  {p | IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2}

theorem isOpen_irreduciblePairs : IsOpen (irreduciblePairs g) :=
  ((isOpen_setOf_isIrreducibleTuple _).preimage continuous_fst).inter
    ((isOpen_setOf_isIrreducibleTuple _).preimage continuous_snd)

theorem conjugate_mem_irreduciblePairs {p : SUTwoTuple (Fin g) × SUTwoTuple (Fin g)}
    (hp : p ∈ irreduciblePairs g) (k : SUTwoGroup) :
    (conjugate k p.1, conjugate k p.2) ∈ irreduciblePairs g :=
  ⟨hp.1.conj k, hp.2.conj k⟩

/-- Tuples with the same entries are equal. -/
theorem entries_injective {ι : Type*} : Injective (entries (ι := ι)) := fun _ _ h =>
  funext fun i => Subtype.ext (Matrix.ext fun r c => congrFun (congrFun (congrFun h i) r) c)

/-- The meetings of the first handlebody, moved by the first isotopy backwards and the second
forwards, with the second handlebody form a compact set over a compact interval of times. -/
theorem IsSplittingPair.isCompact_isotopy_meetings {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
    (h : IsSplittingPair wU wV)
    {Φ Ψ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hΦ : IsEquivariantIsotopy Φ) (hΨ : IsEquivariantIsotopy Ψ) :
    IsCompact {q : ℝ × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) | q.1 ∈ Icc 0 1 ∧
      q.2 ∈ irreduciblePairs g ∧
        Ψ q.1 (Φ (1 - q.1) (restriction wU q.2.1)) = restriction wV q.2.2} := by
  have := CharacterVariety.compactSpace_suTwo
  obtain ⟨C₁, hC₁s, hC₁, hfix₁⟩ := hΦ.compactSupport
  obtain ⟨C₂, hC₂s, hC₂, hfix₂⟩ := hΨ.compactSupport
  obtain ⟨F, _, hF, -, hFΦ⟩ := hΦ.smooth
  obtain ⟨G, _, hG, -, hGΨ⟩ := hΨ.smooth
  set C := C₁ ∪ C₂ ∪ handlebodyImage wU ∩ handlebodyImage wV with hCdef
  have hC : IsClosed C := ((hC₁.union hC₂).union h.isCompact_inter).isClosed
  have hCs : C ⊆ surfaceRepresentations g :=
    union_subset (union_subset hC₁s hC₂s) (inter_subset_left.trans h.handlebodyImage_left_subset)
  have hirr : ∀ {w : Fin g × Fin 2 → FreeGroup (Fin g)}, Subgroup.closure (range w) = ⊤ →
      ∀ u, restriction w u ∈ C → IsIrreducibleTuple u := fun hw u hu =>
    (isIrreducibleTuple_restriction_iff hw u).1 (hCs hu).2
  let E : ℝ × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ :=
    fun q => G q.1 (F (1 - q.1) (entries (restriction wU q.2.1)))
  have hE : ∀ q : ℝ × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)), IsIrreducibleTuple q.2.1 →
      E q = entries (Ψ q.1 (Φ (1 - q.1) (restriction wU q.2.1))) := fun q hq => by
    have hx := h.handlebodyImage_left_subset ⟨q.2.1, hq, rfl⟩
    simp only [E, (hFΦ _ _ hx).1, (hGΨ _ _ ((hΦ.bijOn _).mapsTo hx)).1]
  have hEc : Continuous E := hG.continuous.comp (continuous_fst.prodMk (hF.continuous.comp
    ((continuous_const.sub continuous_fst).prodMk (Transverse.continuous_entries.comp
      ((continuous_restriction wU).comp (continuous_fst.comp continuous_snd))))))
  suffices e : {q : ℝ × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) | q.1 ∈ Icc 0 1 ∧
      q.2 ∈ irreduciblePairs g ∧
        Ψ q.1 (Φ (1 - q.1) (restriction wU q.2.1)) = restriction wV q.2.2} =
      Icc (0 : ℝ) 1 ×ˢ ((restriction wU ⁻¹' C) ×ˢ (restriction wV ⁻¹' C)) ∩
        {q | E q = entries (restriction wV q.2.2)} by
    rw [e]
    exact (isCompact_Icc.prod ((hC.preimage (continuous_restriction wU)).isCompact.prod
      (hC.preimage (continuous_restriction wV)).isCompact)).inter_right
        (isClosed_eq hEc (Transverse.continuous_entries.comp
          ((continuous_restriction wV).comp (continuous_snd.comp continuous_snd))))
  ext ⟨t, u, v⟩
  constructor
  · rintro ⟨ht, ⟨hu, hv⟩, he⟩
    refine ⟨⟨ht, ?_⟩, (hE _ hu).trans (congrArg entries he)⟩
    have hx := h.handlebodyImage_left_subset ⟨u, hu, rfl⟩
    set x := restriction wU u with hxdef
    set y := restriction wV v with hydef
    have hz := (hΦ.bijOn (1 - t)).mapsTo hx
    refine ⟨?_, ?_⟩ <;> by_contra hn
    · obtain ⟨hn₁₂, hnI⟩ := not_or.1 (show ¬(x ∈ C₁ ∪ C₂ ∨ _) from hn)
      obtain ⟨hn₁, hn₂⟩ := not_or.1 hn₁₂
      rw [hfix₁ _ _ hx hn₁, hfix₂ _ _ hx hn₂] at he
      exact hnI ⟨⟨u, hu, rfl⟩, v, hv, he.symm⟩
    · obtain ⟨hn₁₂, hnI⟩ := not_or.1 (show ¬(y ∈ C₁ ∪ C₂ ∨ _) from hn)
      obtain ⟨hn₁, hn₂⟩ := not_or.1 hn₁₂
      have hy := h.handlebodyImage_right_subset ⟨v, hv, rfl⟩
      have e₂ : Φ (1 - t) x = y :=
        (hΨ.bijOn t).injOn hz hy (he.trans (hfix₂ t y hy hn₂).symm)
      exact hnI ⟨⟨u, hu, (hΦ.bijOn _).injOn hx hy (e₂.trans (hfix₁ _ y hy hn₁).symm)⟩, v, hv, rfl⟩
  · rintro ⟨⟨ht, hu, hv⟩, he⟩
    have hu' := hirr h.closure_range_left u hu
    exact ⟨ht, ⟨hu', hirr h.closure_range_right v hv⟩,
      entries_injective ((hE (t, u, v) hu').symm.trans he)⟩

end Canon.CassonHeegaard

end
