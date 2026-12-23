/-
The maps of stages of bands are insertions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.IteratedBands
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStages
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesRelabel

/-!
# Stages of bands and insertions

The composite of the bands of some circles is an insertion along their pairs of discs, and an
insertion stays one when the surfaces on both sides are relabelled.

## Main results

* `TuraevViro.Excision.IsInsertion.relabel`: insertions of relabelled surfaces.
* `TuraevViro.Excision.BandStages.exists_isInsertion`: **the bands of a set of circles are an
  insertion.**
-/

universe s w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended ShortProofs.TuraevViroExtended.Pieces

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

section Relabel

variable {n₀ n₀' n n' : ℕ} {ι₀ ι₀' ι ι' : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K₀' : PreAbstractSimplicialComplex (Fin n₀')}
  {P₀' : Set (Fin 3 → Fin n₀')} {v₀' : ι₀' → Fin n₀'} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'} {U : DiscClosure K₀ P₀ v₀}
  {U' : DiscClosure K₀' P₀' v₀'} {T : DiscClosure K P v} {T' : DiscClosure K' P' v'}
  {σ₀ : Fin n₀ ≃ Fin n₀'} {e₀ : ι₀ ≃ ι₀'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}

/-- The insertion `ins` between relabelled surfaces. -/
def relabelInsertion (h₀ : IsRelabelling U U' σ₀ e₀) (h : IsRelabelling T T' σ e) {Q : Type}
    {A B : Q → ι₀} {j : ι → ι₀} {j' : ι' → ι₀'} (hj : j' ∘ e = e₀ ∘ j)
    (ins : ∀ Y : ι₀ → Center C, (∀ q, Y (B q) ⊗ Y (A q) ⟶ 𝟙_ (Center C)) →
      (U.space k Y →ₗ[k] T.space k (Y ∘ j)))
    (Y : ι₀' → Center C) (π : ∀ q, Y (e₀ (B q)) ⊗ Y (e₀ (A q)) ⟶ 𝟙_ (Center C)) :
    U'.space k Y →ₗ[k] T'.space k (Y ∘ j') :=
  (h.relabel k (Y ∘ j') r).toLinearMap ∘ₗ
    spaceCast k T (congrArg (Y ∘ ·) hj.symm : (Y ∘ e₀) ∘ j = (Y ∘ j') ∘ e) ∘ₗ
      ins (Y ∘ e₀) π ∘ₗ (h₀.relabel k Y r).symm.toLinearMap

set_option maxRecDepth 4096 in
-- the sums over the families of colours are compared up to definitional unfolding
/-- **An insertion between relabelled surfaces.** -/
theorem IsInsertion.relabel (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (h₀ : IsRelabelling U U' σ₀ e₀) (h : IsRelabelling T T' σ e) {Q : Type} {A B : Q → ι₀}
    {j : ι → ι₀} {j' : ι' → ι₀'} (hj : j' ∘ e = e₀ ∘ j)
    {ins : ∀ Y : ι₀ → Center C, (∀ q, Y (B q) ⊗ Y (A q) ⟶ 𝟙_ (Center C)) →
      (U.space k Y →ₗ[k] T.space k (Y ∘ j))}
    (hins : IsInsertion.{s} k r U T A B j ins) :
    IsInsertion.{s} k r U' T' (e₀ ∘ A) (e₀ ∘ B) j' (relabelInsertion k r h₀ h hj ins) where
  injective x y hxy := by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    exact congrArg e (hins.injective (e₀.injective
      (((congrFun hj x).symm.trans hxy).trans (congrFun hj y))))
  projector_comp Y π := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := (h₀.relabel k Y r).surjective x
    have hc : ∀ {Y₁ Y₂ : ι → Center C} (hY : Y₁ = Y₂) (w : T.space k Y₁),
        T.projector k Y₂ r (spaceCast k T hY w) = spaceCast k T hY (T.projector k Y₁ r w) := by
      intro Y₁ Y₂ hY w
      subst hY
      rfl
    have h₁ := fun w => (LinearMap.congr_fun (h.relabel_comp_projector k (Y ∘ j') r) w).symm
    have h₂ := fun w => (LinearMap.congr_fun (h₀.relabel_comp_projector k Y r) w).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h₁ h₂
    simp only [relabelInsertion, LinearMap.comp_apply, LinearEquiv.coe_coe, h₂,
      LinearEquiv.symm_apply_apply, h₁, hc]
    exact congrArg _ (congrArg _ (LinearMap.congr_fun (hins.projector_comp (Y ∘ e₀) π) z))
  natural {Y Y'} g π π' hg := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := (h₀.relabel k Y r).surjective x
    have hc : ∀ {Y₁ Y₂ Z₁ Z₂ : ι → Center C} (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
        (g₁ : ∀ c, Y₁ c ⟶ Z₁ c) (g₂ : ∀ c, Y₂ c ⟶ Z₂ c) (_ : ∀ c, HEq (g₁ c) (g₂ c))
        (w : T.space k Y₁),
        T.colourMap k g₂ (spaceCast k T hY w) = spaceCast k T hZ (T.colourMap k g₁ w) := by
      intro Y₁ Y₂ Z₁ Z₂ hY hZ g₁ g₂ hg w
      subst hY hZ
      obtain rfl : g₁ = g₂ := funext fun c => eq_of_heq (hg c)
      rfl
    have h₁ := fun w => LinearMap.congr_fun
      (h.colourMap_comp_relabel k (Y ∘ j') r hdual fun c => g (j' c)) w
    have h₂ := fun w => LinearMap.congr_fun (h₀.colourMap_comp_relabel k Y r hdual g) w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h₁ h₂
    simp only [relabelInsertion, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, h₁, h₂]
    refine congrArg _ (Eq.trans (hc (congrArg (Y ∘ ·) hj.symm) (congrArg (Y' ∘ ·) hj.symm)
      (fun c => g (e₀ (j c))) (fun c => g (j' (e c)))
      (fun c => congr_arg_heq g (congrFun hj c).symm) _)
      (congrArg _ (LinearMap.congr_fun (hins.natural (fun d => g (e₀ d)) π π' hg) z)))
  bijOn {I} _ _ z₁ z₂ π hglue Y Y' ha hb hY := by
    have hY₁ : ∀ l, (Y l ∘ e₀) ∘ j = Y' ∘ e := fun l =>
      (congrArg (Y l ∘ ·) hj.symm).trans (congrArg (· ∘ e) (hY l))
    have key := hins.bijOn z₁ z₂ π hglue (fun l => Y l ∘ e₀) (Y' ∘ e) ha hb hY₁
    have hsum : ∀ x : ∀ l, U.space k (Y l ∘ e₀),
        (∑ l, spaceCast k T' (hY l) (relabelInsertion k r h₀ h hj ins (Y l)
          (fun q => castPairing (ha l q) (hb l q) (π (l q))) (h₀.relabel k (Y l) r (x l)))) =
        h.relabel k Y' r (∑ l, spaceCast k T (hY₁ l) (ins (Y l ∘ e₀)
          (fun q => castPairing (ha l q) (hb l q) (π (l q))) (x l))) := fun x => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [relabelInsertion, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      refine (spaceCast_relabel k r h (hY l) _).trans (congrArg _ ?_)
      rw [spaceCast_spaceCast]
    have hmem : ∀ l (x : U.space k (Y l ∘ e₀)),
        h₀.relabel k (Y l) r x ∈ LinearMap.range (U'.projector k (Y l) r) ↔
          x ∈ LinearMap.range (U.projector k (Y l ∘ e₀) r) := fun l x => by
      rw [← h₀.map_range_relabel k (Y l) r]
      exact ⟨fun ⟨w, hw, e⟩ => (h₀.relabel k (Y l) r).injective e ▸ hw,
        fun hx => ⟨x, hx, rfl⟩⟩
    refine ⟨fun y hy => ?_, fun y hy y' hy' he => ?_, fun z hz => ?_⟩
    · choose x hx using fun l => (h₀.relabel k (Y l) r).surjective (y l)
      obtain rfl : (fun l => h₀.relabel k (Y l) r (x l)) = y := funext hx
      refine Set.mem_of_eq_of_mem (hsum x) ?_
      rw [SetLike.mem_coe, ← h.map_range_relabel k Y' r]
      exact ⟨_, key.mapsTo fun l => (hmem l (x l)).1 (hy l), rfl⟩
    · choose x hx using fun l => (h₀.relabel k (Y l) r).surjective (y l)
      choose x' hx' using fun l => (h₀.relabel k (Y l) r).surjective (y' l)
      obtain rfl : (fun l => h₀.relabel k (Y l) r (x l)) = y := funext hx
      obtain rfl : (fun l => h₀.relabel k (Y l) r (x' l)) = y' := funext hx'
      have := key.injOn (fun l => (hmem l (x l)).1 (hy l)) (fun l => (hmem l (x' l)).1 (hy' l))
        ((h.relabel k Y' r).injective ((hsum x).symm.trans (he.trans (hsum x'))))
      rw [this]
    · rw [SetLike.mem_coe, ← h.map_range_relabel k Y' r] at hz
      obtain ⟨z, hz, rfl⟩ := hz
      obtain ⟨x, hx, rfl⟩ := key.surjOn hz
      exact ⟨fun l => h₀.relabel k (Y l) r (x l), fun l => (hmem l (x l)).2 (hx l), hsum x⟩

end Relabel

namespace BandStages

variable {n : ℕ} {ι₀ J : Type} [DecidableEq J] {α I : J → Type}
  {word : ∀ j, I j → List (α j)} {L : ∀ j, List (α j)} {Pl : ∀ j, MergePlan (word j) (L j)}
  (B : BandStages n ι₀ Pl)

/-- **The bands of a set of circles are an insertion** along their pairs of discs. -/
theorem exists_isInsertion (S : Finset J) :
    ∃ (Q : Type) (_ : Finite Q) (q : Q → J) (A A' : Q → B.Disc ∅) (j : B.Disc S → B.Disc ∅)
      (ins : ∀ Y : B.Disc ∅ → Center C, (∀ x, Y (A' x) ⊗ Y (A x) ⟶ 𝟙_ (Center C)) →
        ((B.closure ∅).space k Y →ₗ[k] (B.closure S).space k (Y ∘ j)))
      (hA : ∀ x, B.disc ∅ (A x) = B.left (q x)) (hA' : ∀ x, B.disc ∅ (A' x) = B.right (q x))
      (hj : B.disc ∅ ∘ j = B.disc S),
      Function.Injective q ∧ Set.range q = S ∧
      IsInsertion.{s} k r (B.closure ∅) (B.closure S) A A' j ins ∧
      ∀ Y (π : ∀ i, Y (B.right i) ⊗ Y (B.left i) ⟶ 𝟙_ (Center C)),
        B.family k r Y π S = spaceCast k (B.closure S) (congrArg (Y ∘ ·) hj) ∘ₗ
          ins (Y ∘ B.disc ∅) fun x =>
            castPairing (congrArg Y (hA x)) (congrArg Y (hA' x)) (π (q x)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, id,
      fun _ _ => LinearMap.id, fun x => x.elim, fun x => x.elim, rfl, fun x => x.elim, ?_,
      isInsertion_id k r (B.closure ∅) _ _,
      fun Y π => (B.isStepFamily_family k r Y π).empty.trans rfl⟩
    simp [Set.range_eq_empty]
  | insert i S hi ih =>
    obtain ⟨Q, _, q, A, A', j, ins, hA, hA', hj, hq, hqS, hins, hfam⟩ := ih
    obtain ⟨a, b, jD, emb, tri, c, hcl, ha, hb, hd, hside, hc⟩ :=
      (B.nonempty_band (T := insert i S) i hi rfl).some
    have hnone : ∀ x, q x ≠ i := fun x e => hi (by
      rw [← Finset.mem_coe, ← hqS]
      exact ⟨x, e⟩)
    refine ⟨Option Q, inferInstance, fun x => x.elim i q, fun x => x.elim (j a) A,
      fun x => x.elim (j b) A', j ∘ jD,
      fun Y π => hcl.isBandGluing.bandMap k (B.spokes_ne i) (Y ∘ j) r (π none) ∘ₗ
        ins Y fun x => π (some x), ?_, ?_, ?_, ?_, ?_,
      hins.comp_bandMap k r hcl.isBandGluing (B.spokes_ne i), fun Y π => ?_⟩
    · rintro (_ | x)
      exacts [(congrFun hj a).trans ha, hA x]
    · rintro (_ | x)
      exacts [(congrFun hj b).trans hb, hA' x]
    · exact (congrArg (· ∘ jD) hj).trans hd
    · rintro (_ | x) (_ | y) e
      · rfl
      · exact absurd e.symm (hnone y)
      · exact absurd e (hnone x)
      · exact congrArg some (hq e)
    · ext x
      rw [Finset.coe_insert]
      refine ⟨?_, ?_⟩
      · rintro ⟨_ | y, rfl⟩
        exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (hqS ▸ ⟨y, rfl⟩)]
      · rintro (rfl | hx)
        · exact ⟨none, rfl⟩
        · obtain ⟨y, rfl⟩ := hqS.symm ▸ hx
          exact ⟨some y, rfl⟩
    · refine ((B.isStepFamily_family k r Y π).step_comp i hi rfl).trans ?_
      rw [B.step_eq k r Y π i hi rfl ⟨a, b, jD, emb, tri, c, hcl, ha, hb, hd, hside, hc⟩, hfam Y π]
      refine LinearMap.ext fun x => ?_
      have hYj : (Y ∘ B.disc ∅) ∘ j = Y ∘ B.disc S := congrArg (Y ∘ ·) hj
      simp only [StageBand.map, LinearMap.comp_apply]
      rw [hcl.isBandGluing.bandMap_spaceCast k r (B.spokes_ne i) hYj
          ((congrFun hYj a).trans (congrArg Y ha)) ((congrFun hYj b).trans (congrArg Y hb)),
        spaceCast_spaceCast]
      rfl

end BandStages

end TuraevViro.Excision
