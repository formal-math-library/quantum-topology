/-
Bands on the tube between two decompositions under moves of the two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMovesSum
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMovesTube

/-!
# Bands on a tube between two decompositions

Moves inside bands of two decompositions carry a band on the tube between a disc of the one and a
disc of the other to a band of the same shape on the tube below.  On the graph with the tube over
two graphs side by side the functional is that of the graph with the tube over the two graphs
below, times the weights of the vertices erased.

## Main results

* `BandMoves.exists_band_tube_sum`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D₁ V₁ E₁ F₁ D₁' V₁' E₁' F₁' D₂ V₂ E₂ F₂ D₂' V₂' E₂' F₂' : Type t} [Finite D₁] [Finite D₁']
  [Finite D₂] [Finite D₂'] {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {M₂' : CombinatorialMapB D₂' V₂' E₂' F₂'} {o₁ : Orientation M₁} {o₁' : Orientation M₁'}
  {o₂ : Orientation M₂} {o₂' : Orientation M₂'}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₁' : {b : F₁' → D₁' // ∀ f, M₁'.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {base₂' : {b : F₂' → D₂' // ∀ f, M₂'.face (b f) = f}} {Y₁ : F₁ → Option (Center C)}
  {Y₁' : F₁' → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Y₂' : F₂' → Option (Center C)}
  {Γ₁ : Set E₁} {Γ₁' : Set E₁'} {Γ₂ : Set E₂} {Γ₂' : Set E₂'} {ι₁ : D₁' → D₁} {ι₂ : D₂' → D₂}
  {m n : ℕ} {L₁ : extendedSpace k C M₁ o₁ base₁.1 (leftDualColours Y₁) →ₗ[k]
    extendedSpace k C M₁' o₁' base₁'.1 (leftDualColours Y₁')}
  {L₂ : extendedSpace k C M₂ o₂ base₂.1 (leftDualColours Y₂) →ₗ[k]
    extendedSpace k C M₂' o₂' base₂'.1 (leftDualColours Y₂')}
  {Rm κ : Type t} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ}
  {z₁ z₂ : Center C} (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

open Classical in
/-- **Moves of the two decompositions below a band on the tube between them.** -/
theorem BandMoves.exists_band_tube_sum
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (P : BandMoves k C M₁ o₁ base₁ Y₁ Γ₁ M₁' o₁' base₁' Y₁' Γ₁' ι₁ m L₁)
    (Q : BandMoves k C M₂ o₂ base₂ Y₂ Γ₂ M₂' o₂' base₂' Y₂' Γ₂' ι₂ n L₂) {f : F₁} {g : F₂}
    {f' : F₁'} {g' : F₂'} (hif : ι₁ (base₁'.1 f') = base₁.1 f)
    (hig : ι₂ (base₂'.1 g') = base₂.1 g) (hf : Y₁ f = some z₁) (hg : Y₂ g = some z₂)
    (hf' : Y₁' f' = some z₁) (hg' : Y₂' g' = some z₂)
    (hΓf : ∀ x, M₁.face x = f → M₁.edge x ∈ Γ₁) (hΓg : ∀ x, M₂.face x = g → M₂.edge x ∈ Γ₂)
    {Γ₀ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
    {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr g}}
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := f) (b := g)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl f) (Sum.inr g) (Sum.elim Y₁ Y₂)) Γ₀ j disc)
    (hsub : ∀ e, Sum.inl (Sum.inl e) ∈ Γ₀ → e ∈ Γ₁)
    (hsub' : ∀ e, Sum.inl (Sum.inr e) ∈ Γ₀ → e ∈ Γ₂) (hs : h.cutRim.IsCutSphere k C _ _) :
    ∃ (Γ₀' : Set ((E₁' ⊕ E₂') ⊕ PUnit.{t + 1})) (j' : Rm → (D₁' ⊕ D₂') ⊕ Bool)
      (disc' : κ → {a : F₁' ⊕ F₂' // a ≠ Sum.inr g'})
      (h' : IsBandIn S (tubeMap (sumMap M₁' M₂') ⟨sumBase base₁'.1 base₂'.1,
          face_sumBase base₁'.2 base₂'.2⟩ (Sum.inl_ne_inr (a := f') (b := g')))
        (tubeOrientation _ (sumOrientation o₁' o₂') Sum.inl_ne_inr)
        (tubeBase _ _ Sum.inl_ne_inr)
        (tubeColours (Sum.inl f') (Sum.inr g') (Sum.elim Y₁' Y₂')) Γ₀' j' disc')
      (hs' : h'.cutRim.IsCutSphere k C _ _),
      (∀ z : (D₁' ⊕ D₂') ⊕ Bool, Sum.map (Sum.map M₁'.edge M₂'.edge) (fun _ => PUnit.unit) z ∈ Γ₀' ↔
        Sum.map (Sum.map M₁.edge M₂.edge) (fun _ => PUnit.unit)
          (Sum.map (Sum.map ι₁ ι₂) id z) ∈ Γ₀) ∧
        (∀ b, Sum.map (Sum.map ι₁ ι₂) id (j' b) = j b) ∧
        ∀ (p : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q)
          (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) (w : k)
          (x : extendedSpace k C M₁ o₁ base₁.1 (leftDualColours Y₁))
          (y : extendedSpace k C M₂ o₂ base₂.1 (leftDualColours Y₂)),
          h.bandNet hs p θ r w (tubeNet (sumOrientation o₁ o₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
              hf hg π r (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
                (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k x y)) =
            w ^ (m + n) * h'.bandNet hs' p θ r w
              (tubeNet (sumOrientation o₁' o₂') Sum.inl_ne_inr (Sum.elim Y₁' Y₂') k hf' hg' π r
                (netUnion (isUnion_sumMap o₁' o₂' base₁'.1 base₂'.1)
                  (Y := leftDualColours (Sum.elim Y₁' Y₂')) (fun _ => rfl) (fun _ => rfl) k
                  (L₁ x) (L₂ y))) := by
  obtain ⟨A, PA, hA⟩ := P.sum_left M₂ o₂ base₂ Y₂ Γ₂
  obtain ⟨B, PB, hB⟩ := Q.sum_right M₁' o₁' base₁' Y₁' Γ₁'
  have hPQ := PA.trans PB
  rw [Sum.map_comp_map, Function.comp_id, Function.id_comp] at hPQ
  have hΓ : ∀ x, (sumMap M₁ M₂).face x = Sum.inl f ∨ (sumMap M₁ M₂).face x = Sum.inr g →
      (sumMap M₁ M₂).edge x ∈ {e | Sum.elim (· ∈ Γ₁) (· ∈ Γ₂) e} := by
    rintro (x | x) (e | e)
    exacts [hΓf x (Sum.inl_injective e), absurd e Sum.inl_ne_inr, absurd e Sum.inr_ne_inl,
      hΓg x (Sum.inr_injective e)]
  obtain ⟨L, PL, hL⟩ := hPQ.tube π r (f := Sum.inl f) (g := Sum.inr g) (f' := Sum.inl f')
    (g' := Sum.inr g') Sum.inl_ne_inr Sum.inl_ne_inr (congrArg Sum.inl hif)
    (congrArg Sum.inr hig) hf hg hf' hg' hΓ
  have hsub₀ : Γ₀ ⊆ {e | Sum.elim (· ∈ {e | Sum.elim (· ∈ Γ₁) (· ∈ Γ₂) e})
      (fun _ => True) e} := by
    rintro ((e | e) | e) he
    exacts [hsub e he, hsub' e he, trivial]
  obtain ⟨Γ₀', j', disc', h', hs', hΓ', hj, -, hval⟩ := PL.exists_band hdim h hsub₀ hs
  refine ⟨Γ₀', j', disc', h', hs', hΓ', hj, fun p θ w x y => ?_⟩
  rw [hval p θ r w, hL]
  exact congrArg (fun z => w ^ (m + n) * h'.bandNet hs' p θ r w
    (tubeNet (sumOrientation o₁' o₂') Sum.inl_ne_inr (Sum.elim Y₁' Y₂') k hf' hg' π r z))
    ((congrArg B (hA x y)).trans (hB _ y))

end ShortProofs.TuraevViroExtended

end
