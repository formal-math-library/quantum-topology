/-
A part of a glued surface replaced through a relative complex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Replacement

/-!
# Replacement in a glued surface

A relative complex from `S` to `S'` attached along `S` to a surface glued from `S` and `R` along
common circles is also attached along `S'` to the surface glued from `S'` and `R`, so that this
surface, with the order of the union, is a replacement.

## Main results

* `TuraevViro.Excision.isPushout_replaced`: the union seen from the glued surface of `S'`.
* `TuraevViro.Excision.IsReplacement.of_glued`: it is a replacement.
-/

noncomputable section

namespace TuraevViro.Excision

open PreAbstractSimplicialComplex RelativeComplex

variable {nJ nR n₁ n₂ nS nS' mW mM : ℕ} {ι ι' : Type}
  {J : PreAbstractSimplicialComplex (Fin nJ)} {KR : PreAbstractSimplicialComplex (Fin nR)}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {KS' : PreAbstractSimplicialComplex (Fin nS')}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {M : PreAbstractSimplicialComplex (Fin mM)}
  {a : Fin nJ → Fin nS} {a' : Fin nJ → Fin nS'} {b : Fin nJ → Fin nR}
  {e : Fin nS → Fin n₁} {iR : Fin nR → Fin n₁} {e' : Fin nS' → Fin n₂} {iR' : Fin nR → Fin n₂}
  {src : Fin nS → Fin mW} {tgt : Fin nS' → Fin mW} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM}
  {g : Fin mW → Fin mM}

/-- The union of `S`, `R` and `W` is the union of the surface glued from `S'` and `R` with `W`
along `S'`. -/
theorem isPushout_replaced (hT : IsPushout J KS KR K₁ a b e iR)
    (hT' : IsPushout J KS' KR K₂ a' b e' iR') (hM : IsPushout KS K₁ LW M e src q g)
    (htgt : StrictMono tgt) (htgtW : ∀ s ∈ KS'.faces, s.image tgt ∈ LW.faces)
    (hJ : ∀ z, src (a z) = tgt (a' z)) (hq' : StrictMono q')
    (he' : ∀ x, q' (e' x) = g (tgt x)) (hR : ∀ x, q' (iR' x) = q (iR x)) :
    IsPushout KS' K₂ LW M e' tgt q' g where
  strictMono_left := hT'.strictMono_inl
  strictMono_right := htgt
  strictMono_inl := hq'
  strictMono_inr := hM.strictMono_inr
  image_left_mem := hT'.image_inl_mem
  image_right_mem := htgtW
  comp_eq := he'
  singleton_mem_left := hT'.singleton_mem
  singleton_mem_right := hM.singleton_mem_right
  singleton_mem := hM.singleton_mem
  faces_iff s := by
    rw [hM.faces_iff]
    constructor
    · rintro (⟨t, ht, rfl⟩ | h)
      · rcases (hT.faces_iff t).1 ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · refine Or.inr ⟨u.image src, hM.image_right_mem u hu, ?_⟩
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun x _ => (hM.comp_eq x).symm
        · refine Or.inl ⟨u.image iR', hT'.image_inr_mem u hu, ?_⟩
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun x _ => hR x
      · exact Or.inr h
    · rintro (⟨t, ht, rfl⟩ | h)
      · rcases (hT'.faces_iff t).1 ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · refine Or.inr ⟨u.image tgt, htgtW u hu, ?_⟩
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun x _ => (he' x).symm
        · refine Or.inl ⟨u.image iR, hT.image_inr_mem u hu, ?_⟩
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun x _ => (hR x).symm
      · exact Or.inr h
  common t ht t' ht' he := by
    rcases (hT'.faces_iff t).1 ht with h | ⟨u, hu, rfl⟩
    · exact h
    have hu' : (u.image iR).image q = t'.image g := by
      rw [← he, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => (hR x).symm
    obtain ⟨s, hs, hs'⟩ := hM.common _ (hT.image_inr_mem u hu) t' ht' hu'
    obtain ⟨w, hw, rfl⟩ := hT.common s hs u hu hs'
    refine ⟨w.image a', hT'.image_left_mem w hw, ?_⟩
    refine Finset.image_injective hq'.injective (Eq.trans ?_ he.symm)
    rw [← hu', ← hs']
    simp only [Finset.image_image]
    exact Finset.image_congr fun z _ =>
      (he' (a' z)).trans ((congrArg g (hJ z)).symm.trans (hM.comp_eq (a z)).symm)

variable {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁} {P₂ : Set (Fin 3 → Fin n₂)}
  {v₂ : ι → Fin n₂} {PS : Set (Fin 3 → Fin nS)} {vS : ι' → Fin nS}
  {PS' : Set (Fin 3 → Fin nS')} {vS' : ι' → Fin nS'}
  {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'} {QW : Set (Fin 4 → Fin mW)}
  {W : RelativeComplex S S' LW QW}

/-- **A surface glued from `S'` and `R` with the order of the union is a replacement of the one
glued from `S` and `R`.** -/
theorem IsReplacement.of_glued (hT : IsPushout J KS KR K₁ a b e iR)
    (hT' : IsPushout J KS' KR K₂ a' b e' iR') (hM : IsPushout KS K₁ LW M e W.source q g)
    (hJ : ∀ z, W.source (a z) = W.target (a' z)) (hq' : StrictMono q')
    (he' : ∀ x, q' (e' x) = g (W.target x)) (hR : ∀ x, q' (iR' x) = q (iR x))
    (hdiscs : ∀ j : ι,
      (StringNet.walk T.toMap (T.base.1 (Sum.inr j))).map (fun d => (q d.1.1, q d.1.2)) =
        (StringNet.walk T'.toMap (T'.base.1 (Sum.inr j))).map fun d => (q' d.1.1, q' d.1.2)) :
    IsReplacement W T T' M e e' q q' g :=
  ⟨hM, isPushout_replaced hT hT' hM W.target_strictMono W.image_target_mem hJ hq' he' hR, hdiscs⟩

end TuraevViro.Excision
