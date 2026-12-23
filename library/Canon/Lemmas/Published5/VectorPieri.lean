/-
The summands of the tensor powers of the vector comodule of quantum `SL_n` obey the Pieri rule.
-/
import Canon.Lemmas.KazhdanWenzl.PieriTransfer
import Canon.Lemmas.KazhdanWenzl.WordPieriLR
import Canon.Lemmas.KazhdanWenzl.WordSemisimple
import Canon.Lemmas.Published5.WordSummand
import Canon.Published5.PieriLabelling

/-!
# The Pieri rule for the summands of standard tableaux

Let `q²` be generic. The summands that the row reading tableaux of the Young diagrams with at most
`n` rows cut out of the tensor powers of the vector comodule of `O_q(SL_n)` obey the Pieri rule.

## Main results

* `Published5.OqSL.isPieriLabelling_tableauSummand`: **the Pieri rule.**
* `Published5.OqSL.eq_of_tableauSummand_iso`: isomorphic summands of the same tensor power belong to
  the same Young diagram.
-/

universe u

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl

/-- A nonzero semisimple object whose endomorphisms are scalars is simple. -/
theorem simple_of_forall_eq_smul {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X : C} (hX : TensorCat.IsSemisimpleObject X) (h0 : 𝟙 X ≠ 0)
    (h : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) : Simple X := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hX
  obtain ⟨i⟩ : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 : 𝟙 b.pt = 0 := hb.isLimit.hom_ext fun j => hn.elim j.as
    refine h0 ?_
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, h1, zero_comp, comp_zero]
  have := hS i
  have h1 : (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i = 𝟙 _ := by simp
  obtain ⟨c, hc⟩ := h ((e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv)
  have hc0 : c ≠ 0 := fun h => id_nonzero (S i) (by
    have h2 := congrArg (fun x => (b.ι i ≫ e.inv) ≫ x ≫ e.hom ≫ b.π i) hc
    simpa [h] using h2)
  have h2 : (e.hom ≫ b.π i) ≫ (c⁻¹ • (b.ι i ≫ e.inv)) = 𝟙 X := by
    rw [Linear.comp_smul, hc, inv_smul_smul₀ hc0]
  have := IsSplitEpi.mk' ⟨_, h1⟩
  have := (IsSplitMono.mk' ⟨_, h2⟩).mono
  have := isIso_of_mono_of_isSplitEpi (e.hom ≫ b.π i)
  exact Simple.of_iso (asIso (e.hom ≫ b.π i))

namespace OqSL

open QuantumGroup QuantumGroup.OqSL HeckeAlgebraB.Seminormal BraidRep Links5.Hecke

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- The summand of a standard tableau is the object of its shape in the Pieri system of the vector
comodule. -/
theorem nonempty_tableauSummand_iso (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2))
    (hq : IsGeneric ((q : k) ^ 2)) {m m' : ℕ} {μ : YoungDiagram} (hμ : μ.card = m)
    (T : StandardYoungTableau μ) (l : YDn n m') (hl : l.1 = μ) :
    Nonempty (tableauSummand n hq hμ T ≅ (wordPieri q n ht).T m' l) := by
  obtain rfl : m = m' := by rw [← hμ, ← hl, l.2.1]
  exact ⟨summandIso ht hq hμ T ≪≫
    (wordPieriIsoSummandOfShape q ht l ((Tableau.shape_cellSeq hμ T).trans hl.symm)).symm⟩

/-- Isomorphic summands of the same tensor power of the vector comodule belong to the same Young
diagram, if the diagrams have at most `n` rows. -/
theorem eq_of_tableauSummand_iso (hq : IsGeneric ((q : k) ^ 2)) {m m' : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.card = m) (hν : ν.card = m') (h : μ.card = ν.card) (hμn : μ.colLen 0 ≤ n)
    (hνn : ν.colLen 0 ≤ n) (S : StandardYoungTableau μ) (T : StandardYoungTableau ν)
    (e : tableauSummand n hq hμ S ≅ tableauSummand n hq hν T) : μ = ν := by
  have ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2) :=
    (isGeneric_iff_admissible (q ^ 2)).1 hq
  let l : YDn n μ.card := ⟨μ, rfl, hμn⟩
  let l' : YDn n μ.card := ⟨ν, h.symm, hνn⟩
  obtain ⟨a⟩ := nonempty_tableauSummand_iso ht hq hμ S l rfl
  obtain ⟨b⟩ := nonempty_tableauSummand_iso ht hq hν T l' rfl
  by_contra hne
  have h1 := ((wordPieri q n ht).orth μ.card).eq_zero (i := l) (j := l')
    (fun h => hne (congrArg Subtype.val h)) (a.symm ≪≫ e ≪≫ b).hom
  refine (wordPieri q n ht).ne_zero μ.card l ?_
  rw [← (a.symm ≪≫ e ≪≫ b).hom_inv_id, h1, zero_comp]

/-- **The Pieri rule for the summands of standard tableaux.** If `q²` is generic, then the summands
that the row reading tableaux of the Young diagrams with at most `n` rows cut out of the tensor
powers of the vector comodule of `O_q(SL_n)` are simple, and tensoring with the vector comodule adds
one box in all possible ways. -/
theorem isPieriLabelling_tableauSummand (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) :
    IsPieriLabelling {μ | μ.colLen 0 ≤ n} (vectorComodule q n)
      fun μ => tableauSummand n hq rfl μ.rowReadingTableau := by
  have ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2) :=
    (isGeneric_iff_admissible (q ^ 2)).1 hq
  let P := wordPieri q n ht
  refine ⟨?_, fun μ hμ => ?_, fun μ hμ => ?_⟩
  · have h0 := YoungDiagram.eq_bot_of_card_eq_zero P.root.2.1
    obtain ⟨a⟩ := nonempty_tableauSummand_iso ht hq rfl P.root.1.rowReadingTableau P.root rfl
    have h1 := P.root.2.2
    rw [h0] at a h1
    exact ⟨h1, ⟨(a ≪≫ P.unitIso).symm⟩⟩
  · have := isSemisimple_fdComod q n ht
    obtain ⟨a⟩ := nonempty_tableauSummand_iso ht hq rfl μ.rowReadingTableau ⟨μ, rfl, hμ⟩ rfl
    have := simple_of_forall_eq_smul (TensorCat.IsSemisimple.isSemisimpleObject _)
      (P.ne_zero _ ⟨μ, rfl, hμ⟩) (P.scalar _ ⟨μ, rfl, hμ⟩)
    exact Simple.of_iso a
  · classical
    let l : YDn n μ.card := ⟨μ, rfl, hμ⟩
    let E : {ν : YoungDiagram // ν ∈ {μ : YoungDiagram | μ.colLen 0 ≤ n} ∧ μ ≤ ν ∧
        ν.card = μ.card + 1} ≃ {j : YDn n (μ.card + 1) // YDn.edge n _ l j} :=
      { toFun ν := ⟨⟨ν.1, ν.2.2.2, ν.2.1⟩, ν.2.2.1⟩
        invFun j := ⟨j.1.1, j.1.2.2, j.2, j.1.2.1⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have := Fintype.ofEquiv _ E.symm
    obtain ⟨a⟩ := nonempty_tableauSummand_iso ht hq rfl μ.rowReadingTableau l rfl
    have b ν : tableauSummand n hq rfl ν.1.rowReadingTableau ≅ P.T _ (E ν).1 :=
      (nonempty_tableauSummand_iso ht hq rfl _ (E ν).1 rfl).some
    let B : Bicone fun ν : {ν : YoungDiagram // ν ∈ {μ : YoungDiagram | μ.colLen 0 ≤ n} ∧ μ ≤ ν ∧
        ν.card = μ.card + 1} => tableauSummand n hq rfl ν.1.rowReadingTableau :=
      { pt := tableauSummand n hq rfl μ.rowReadingTableau ⊗ vectorComodule q n
        π ν := a.hom ▷ _ ≫ P.projR l (E ν).1 ≫ (b ν).inv
        ι ν := (b ν).hom ≫ P.inclR l (E ν).1 ≫ a.inv ▷ _
        ι_π ν ν' := by
          have h1 : ((b ν).hom ≫ P.inclR l (E ν).1 ≫ a.inv ▷ _) ≫ a.hom ▷ _ ≫
              P.projR l (E ν').1 ≫ (b ν').inv = (b ν).hom ≫
                (P.inclR l (E ν).1 ≫ P.projR l (E ν').1) ≫ (b ν').inv := by
            simp only [Category.assoc, inv_hom_whiskerRight_assoc]
          rw [h1]
          by_cases h : ν = ν'
          · subst h
            rw [P.inclR_projR l _ (E ν).2]
            simp
          · rw [(P.orth _).eq_zero (fun h2 => h (E.injective (Subtype.ext h2)))
              (P.inclR l (E ν).1 ≫ P.projR l (E ν').1), zero_comp, comp_zero, dif_neg h] }
    have hB : B.IsBilimit := isBilimitOfTotal B (by
      have h1 : ∀ ν, B.π ν ≫ B.ι ν =
          a.hom ▷ _ ≫ (P.projR l (E ν).1 ≫ P.inclR l (E ν).1) ≫ a.inv ▷ _ := fun ν => by
        simp only [B, Category.assoc, Iso.inv_hom_id_assoc]
      rw [Finset.sum_congr rfl fun ν _ => h1 ν, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        E.sum_comp fun j => P.projR l j.1 ≫ P.inclR l j.1,
        sum_subtype_of_forall_eq_zero (YDn.edge n _ l) (fun j => P.projR l j ≫ P.inclR l j)
          fun j hj => by rw [P.projR_eq_zero l j hj, zero_comp],
        P.sum_projR_inclR, Category.id_comp, hom_inv_whiskerRight])
    have := HasBiproduct.mk ⟨B, hB⟩
    exact ⟨this, ⟨biproduct.uniqueUpToIso _ hB⟩⟩

end OqSL

end Published5
