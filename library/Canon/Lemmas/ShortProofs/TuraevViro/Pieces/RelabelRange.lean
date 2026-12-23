/-
Relabellings on the images of the operators of the cylinders.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.RangeUnion
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelUnion

/-!
# Relabelled images

A relabelling of surfaces carries the image of the operator of the cylinder to that image, and
relabellings of the parts of two disjoint unions have a relabelling of the unions which carries
the union of two vectors to the union of their relabellings.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.rangeRelabel`: the map of the images.

## Main results

* `IsRelabelling.exists_union`: relabelled parts make a relabelled union.
* `IsRelabelling.rangeRelabel_rangeUnion`: **the union commutes with the relabellings.**
-/

open CategoryTheory MonoidalCategory TensorCat TuraevViro
open TuraevViro.Excision (spaceCast bijOn_spaceCast)
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped TensorProduct

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {n n' n₁ n₁' n₂ n₂' : ℕ} {ι ι' ι₁ ι₁' ι₂ ι₂' : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}

/-- **The images of the operators of the cylinders, relabelled.** -/
def rangeRelabel (R : IsRelabelling S S' σ e) (Y : ι' → Center C) :
    LinearMap.range (S.projector k (Y ∘ e) r) ≃ₗ[k] LinearMap.range (S'.projector k Y r) :=
  ((R.relabel k Y r).submoduleMap _).trans (LinearEquiv.ofEq _ _ (R.map_range_relabel k Y r))

@[simp]
theorem coe_rangeRelabel (R : IsRelabelling S S' σ e) (Y : ι' → Center C)
    (x : LinearMap.range (S.projector k (Y ∘ e) r)) :
    (R.rangeRelabel k r Y x : S'.space k Y) = R.relabel k Y r x.1 :=
  rfl

variable
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₁' : PreAbstractSimplicialComplex (Fin n₁')} {P₁' : Set (Fin 3 → Fin n₁')}
  {v₁' : ι₁' → Fin n₁'}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K₂' : PreAbstractSimplicialComplex (Fin n₂')} {P₂' : Set (Fin 3 → Fin n₂')}
  {v₂' : ι₂' → Fin n₂'}
  {S₁ : DiscClosure K₁ P₁ v₁} {S₁' : DiscClosure K₁' P₁' v₁'} {S₂ : DiscClosure K₂ P₂ v₂}
  {S₂' : DiscClosure K₂' P₂' v₂'} {σ₁ : Fin n₁ ≃ Fin n₁'} {σ₂ : Fin n₂ ≃ Fin n₂'}
  {e₁ : ι₁ ≃ ι₁'} {e₂ : ι₂ ≃ ι₂'} {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι}
  {j₂ : ι₂ → ι} {i₁' : Fin n₁' → Fin n'} {i₂' : Fin n₂' → Fin n'} {j₁' : ι₁' → ι'}
  {j₂' : ι₂' → ι'}

/-- **Relabelled parts make a relabelled union.** -/
theorem exists_union (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂)
    (h' : IsDisjointUnion S' S₁' S₂' i₁' i₂' j₁' j₂') (R₁ : IsRelabelling S₁ S₁' σ₁ e₁)
    (R₂ : IsRelabelling S₂ S₂' σ₂ e₂) :
    ∃ (σ : Fin n ≃ Fin n') (e : ι ≃ ι'), IsRelabelling S S' σ e ∧
      (∀ x, σ (i₁ x) = i₁' (σ₁ x)) ∧ (∀ x, σ (i₂ x) = i₂' (σ₂ x)) ∧
      (∀ c, e (j₁ c) = j₁' (e₁ c)) ∧ ∀ c, e (j₂ c) = j₂' (e₂ c) := by
  let V := Equiv.ofBijective _ h.bijective_vert
  let V' := Equiv.ofBijective _ h'.bijective_vert
  let J := Equiv.ofBijective _ h.discs
  let J' := Equiv.ofBijective _ h'.discs
  have hσ₁ : ∀ x, (V.symm.trans ((σ₁.sumCongr σ₂).trans V')) (i₁ x) = i₁' (σ₁ x) := fun x => by
    simp [show V.symm (i₁ x) = Sum.inl x from V.symm_apply_eq.2 rfl, V']
  have hσ₂ : ∀ x, (V.symm.trans ((σ₁.sumCongr σ₂).trans V')) (i₂ x) = i₂' (σ₂ x) := fun x => by
    simp [show V.symm (i₂ x) = Sum.inr x from V.symm_apply_eq.2 rfl, V']
  have he₁ : ∀ c, (J.symm.trans ((e₁.sumCongr e₂).trans J')) (j₁ c) = j₁' (e₁ c) := fun c => by
    simp [show J.symm (j₁ c) = Sum.inl c from J.symm_apply_eq.2 rfl, J']
  have he₂ : ∀ c, (J.symm.trans ((e₁.sumCongr e₂).trans J')) (j₂ c) = j₂' (e₂ c) := fun c => by
    simp [show J.symm (j₂ c) = Sum.inr c from J.symm_apply_eq.2 rfl, J']
  exact ⟨_, _, union h h' hσ₁ hσ₂ he₁ he₂ R₁ R₂, hσ₁, hσ₂, he₁, he₂⟩

/-- **The union commutes with the relabellings.** -/
theorem rangeRelabel_rangeUnion (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (h' : IsDisjointUnion S' S₁' S₂' i₁' i₂' j₁' j₂')
    (hσ₁ : ∀ x, σ (i₁ x) = i₁' (σ₁ x)) (hσ₂ : ∀ x, σ (i₂ x) = i₂' (σ₂ x))
    (he₁ : ∀ c, e (j₁ c) = j₁' (e₁ c)) (he₂ : ∀ c, e (j₂ c) = j₂' (e₂ c))
    (R : IsRelabelling S S' σ e) (R₁ : IsRelabelling S₁ S₁' σ₁ e₁)
    (R₂ : IsRelabelling S₂ S₂' σ₂ e₂) (Y : ι' → Center C)
    (a : LinearMap.range (S₁.projector k ((Y ∘ e) ∘ j₁) r))
    (b : LinearMap.range (S₂.projector k ((Y ∘ e) ∘ j₂) r)) :
    R.rangeRelabel k r Y (h.rangeUnion k (Y ∘ e) r (a ⊗ₜ b)) =
      h'.rangeUnion k Y r
        (R₁.rangeRelabel k r (Y ∘ j₁') ⟨spaceCast k S₁ (colours_comp_part he₁ Y) a.1,
            (bijOn_spaceCast k r S₁ _).mapsTo a.2⟩ ⊗ₜ
          R₂.rangeRelabel k r (Y ∘ j₂') ⟨spaceCast k S₂ (colours_comp_part he₂ Y) b.1,
            (bijOn_spaceCast k r S₂ _).mapsTo b.2⟩) :=
  Subtype.ext (LinearMap.congr_fun
    (relabel_comp_spaceUnion h h' hσ₁ hσ₂ he₁ he₂ R R₁ R₂ k r Y hr) (a.1 ⊗ₜ b.1))

end ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

end
