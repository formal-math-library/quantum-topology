/-
The functional of a band passes through the map of a flip.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandInvariance
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipMap

/-!
# A band and a flip inside it

A flip of a diagonal off the spine carries a band of a surface to a band of the flipped surface
with the same shape.  The functional of the new band after the map of the flip is the functional
of the old one.

## Main results

* `IsBandIn.bandFunctional_eraseCut`: the functional passes through the erasure of a diagonal.
* `IsBandIn.exists_flip`: the band and its functional after a flip.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open TuraevViro (DiscClosure RelativeComplex)
open TuraevViro.Excision (rebaseState eraseEdgeState IsReplacement)

variable {Rm : Type} {ι' : Type*}

/-- A band with equal colours of the 2-cells. -/
theorem IsBandIn.of_colours_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {Sh : BandShape C Rm ι'} {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}
    {o : StringNet.Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {Y Y' : F → Option (Center C)} {Γ : Set E} {j : Rm → D} {disc : ι' → F}
    (h : IsBandIn Sh M o base Y Γ j disc) (hY : ∀ f, Y f = Y' f) :
    IsBandIn Sh M o base Y' Γ j disc :=
  (funext hY : Y = Y') ▸ h

/-- A band with equal colours has a sphere value with the band. -/
theorem IsBandIn.isCutSphere_of_colours_eq {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [Finite Rm]
    {Sh : BandShape C Rm ι'} {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}
    {o : StringNet.Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {Y Y' : F → Option (Center C)} {Γ : Set E} {j : Rm → D} {disc : ι' → F}
    (h : IsBandIn Sh M o base Y Γ j disc) (h' : IsBandIn Sh M o base Y' Γ j disc)
    (hY : ∀ f, Y f = Y' f) (hs : h.cutRim.IsCutSphere k C o base) :
    h'.cutRim.IsCutSphere k C o base := by
  obtain rfl : Y = Y' := funext hY
  exact hs

section Erase

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type} [Finite Rm] {ι' : Type*} {Sh : BandShape C Rm ι'} [Fintype ι']
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} {S : DiscClosure K P v}
  {D₀ V₀ E₀ F₀ : Type} [Finite D₀] {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {ι₀ : D₀ → K.Dart} {d : K.Dart} {o₀ : StringNet.Orientation M₀}
  {b₁ : {b : K.OrdTriangle ⊕ ι → K.Dart // ∀ f, S.toMap.face (b f) = f}}
  {b₀ : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f}} {Y : ι → Center C}
  (hc : EraseCompatible S.toMap M₀ ι₀ d S.orientation o₀ b₁.1 b₀.1)
  (hb : ∀ j : ι, S.base.1 (Sum.inr j) = b₁.1 (Sum.inr j)) {Y₀ : F₀ → Option (Center C)}
  (hY₀ : ∀ f, S.colours Y f = Y₀ (hc.1.faceMap f))
  (hY : Y₀ (hc.1.faceMap (S.toMap.face d)) = none)
  {Γ : Set K.OrdEdge} {Γ₀ : Set E₀} {j : Rm → K.Dart} {j₀ : Rm → D₀}
  {disc : ι' → K.OrdTriangle ⊕ ι}
  (h : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ j disc)
  (hΓ : S.toMap.edge d ∉ Γ) (hΓ₀ : ∀ e, e ∈ Γ₀ ↔ hc.1.edgeMap e ∈ Γ)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Finite Rm] [Fintype ι'] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
include hb hY₀ h in
/-- The band read from the first sides and colours of an erasure. -/
theorem IsBandIn.toErasure :
    IsBandIn Sh S.toMap S.orientation b₁ (fun f => Y₀ (hc.1.faceMap f)) Γ j disc :=
  (h.rebase (base_eq_of_colours_ne_none S Y hb)).of_colours_eq hY₀

variable (h₀ : IsBandIn Sh M₀ o₀ b₀ Y₀ Γ₀ j₀ fun i => hc.1.faceMap (disc i))
  (hj : ∀ b, ι₀ (j₀ b) = j b) (hs : h.cutRim.IsCutSphere k C S.orientation S.base)
  (hs₀ : h₀.cutRim.IsCutSphere k C o₀ b₀)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
  (g : ∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k)

omit [IsSpherical C] in
include hY hΓ hΓ₀ hj in
/-- **The functional of a band passes through the erasure of a diagonal inside it.** -/
theorem IsBandIn.bandFunctional_eraseCut :
    (h₀.bandFunctional hs₀ g θ r.1 w).comp (eraseCut k S Y hc hb hY₀ hY r).toLinearMap =
      h.bandFunctional hs g θ r.1 w := by
  have h₁ := h.rebase (base_eq_of_colours_ne_none S Y hb)
  have hs₁ := h.cutRim.isCutSphere_rebase (base' := b₁) hs
  have hs₂ := h₁.isCutSphere_of_colours_eq (h.toErasure hc hb hY₀) hY₀ hs₁
  rw [← h.bandFunctional_rebaseState h₁ hs hs₁ g θ (base_eq_of_colours_ne_none S Y hb) (r := r),
    ← h₁.bandFunctional_colourCast hs₁ g θ hY₀ (h.toErasure hc hb hY₀) hs₂ (r := r),
    ← IsBandIn.bandFunctional_eraseEdgeState hc hY (h.toErasure hc hb hY₀) hΓ hΓ₀ h₀ hj hs₂ hs₀
      g θ]
  rfl

end Erase

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']
  {n₁ n₂ mM : ℕ} {ι ι' : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  {KS KS' : PreAbstractSimplicialComplex (Fin 4)} {PS PS' : Set (Fin 3 → Fin 4)}
  {vS vS' : ι' → Fin 4} {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin 4)} {QW : Set (Fin 4 → Fin 4)}
  {M : PreAbstractSimplicialComplex (Fin mM)} {W : RelativeComplex S S' LW QW}
  {e : Fin 4 → Fin n₁} {e' : Fin 4 → Fin n₂} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM}
  {g : Fin 4 → Fin mM} {π : Equiv.Perm (Fin 4)}
  {D₀ V₀ E₀ F₀ : Type} [Finite D₀] {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {o₀ : StringNet.Orientation M₀} {ι₁ : D₀ → K₁.Dart} {ι₂ : D₀ → K₂.Dart}
  {dT : K₁.Dart} {dT' : K₂.Dart}
  {b₁ : {b : K₁.OrdTriangle ⊕ ι → K₁.Dart // ∀ f, T.toMap.face (b f) = f}}
  {b₂ : {b : K₂.OrdTriangle ⊕ ι → K₂.Dart // ∀ f, T'.toMap.face (b f) = f}}
  {b₀ b₀' : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f}}

/-- **A band and its functional after a flip off the spine.** -/
theorem IsBandIn.exists_flip (h : IsReplacement W T T' M e e' q q' g)
    (hK : IsFirstCut π KS) (hK' : IsSecondCut π KS')
    (hL : (Finset.univ : Finset (Fin 4)) ∈ LW.faces)
    (hQ : (id : Fin 4 → Fin 4) ∈ QW ↔ Equiv.Perm.sign π = 1)
    (hdT : dT.1 = (e (π 1), e (π 3)))
    (hdTu : ((T.rot⁻¹ * Dart.flip K₁) dT).1 = (e (π 3), e (π 2)))
    (hdTw : ((T.rot⁻¹ * Dart.flip K₁) (T.toMap.flip dT)).1 = (e (π 1), e (π 0)))
    (hdT' : dT'.1 = (e' (π 0), e' (π 2)))
    (hdTu' : ((T'.rot⁻¹ * Dart.flip K₂) dT').1 = (e' (π 2), e' (π 1)))
    (hdTw' : ((T'.rot⁻¹ * Dart.flip K₂) (T'.toMap.flip dT')).1 = (e' (π 0), e' (π 3)))
    (hι : ∀ x, q (ι₁ x).1.1 = q' (ι₂ x).1.1 ∧ q (ι₁ x).1.2 = q' (ι₂ x).1.2)
    (hc₁ : EraseCompatible T.toMap M₀ ι₁ dT T.orientation o₀ b₁.1 b₀.1)
    (hc₂ : EraseCompatible T'.toMap M₀ ι₂ dT' T'.orientation o₀ b₂.1 b₀'.1)
    (hb₁ : ∀ j : ι, T.base.1 (Sum.inr j) = b₁.1 (Sum.inr j))
    (hb₂ : ∀ j : ι, T'.base.1 (Sum.inr j) = b₂.1 (Sum.inr j))
    (hb₀ : ∀ f, f ≠ hc₁.1.faceMap (T.toMap.face dT) → b₀.1 f = b₀'.1 f)
    (hdisc : ∀ j : ι, hc₂.1.faceMap (Sum.inr j) = hc₁.1.faceMap (Sum.inr j))
    (Y : ι → Center C) (Y₀ : F₀ → Option (Center C))
    (hY₁ : ∀ f, T.colours Y f = Y₀ (hc₁.1.faceMap f))
    (hnone₁ : Y₀ (hc₁.1.faceMap (T.toMap.face dT)) = none)
    (hY₂ : ∀ f, T'.colours Y f = Y₀ (hc₂.1.faceMap f))
    (hnone₂ : Y₀ (hc₂.1.faceMap (T'.toMap.face dT')) = none)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D})
    {Γ : Set K₁.OrdEdge} {j : Rm → K₁.Dart} {σ : ι'' → ι}
    (hband : IsBandIn Sh T.toMap T.orientation T.base (T.colours Y) Γ j fun i => Sum.inr (σ i))
    (hs : hband.cutRim.IsCutSphere k C T.orientation T.base) (hΓ : T.toMap.edge dT ∉ Γ) :
    ∃ (j' : Rm → K₂.Dart)
      (h' : IsBandIn Sh T'.toMap T'.orientation T'.base (T'.colours Y)
        (hc₂.1.edgeMap '' (hc₁.1.edgeMap ⁻¹' Γ)) j' fun i => Sum.inr (σ i))
      (hs' : h'.cutRim.IsCutSphere k C T'.orientation T'.base),
      (∀ b, q (j b).1.1 = q' (j' b).1.1 ∧ q (j b).1.2 = q' (j' b).1.2) ∧
        ∀ (g : ∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q)
          (θ : ∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) (w : k),
          (h'.bandFunctional hs' g θ r.1 w).comp (h.partialMap k Y r D) =
            hband.bandFunctional hs g θ r.1 w := by
  have hb := base_eq_of_colours_ne_none T Y hb₁
  have h₁ := hband.toErasure hc₁ hb₁ hY₁
  have hs₁ := (hband.rebase hb).isCutSphere_of_colours_eq h₁ hY₁
    (hband.cutRim.isCutSphere_rebase (base' := b₁) hs)
  obtain ⟨j₀, hj₀, h₀⟩ := h₁.exists_erase (base' := b₀) hc₁ hnone₁ hΓ
    (Γ' := hc₁.1.edgeMap ⁻¹' Γ) (fun _ => Iff.rfl)
  have hs₀ := (h₁.cutRim.isCutSphere_erase_iff h₀.cutRim hc₁
    (IsBandIn.keepsSpine hc₁ hnone₁ hΓ fun _ => Iff.rfl) hj₀).1 hs₁
  have hb' : ∀ f, Y₀ f ≠ none → b₀.1 f = b₀'.1 f := fun f hf =>
    hb₀ f fun hn => hf (hn ▸ hnone₁)
  have h₀' : IsBandIn Sh M₀ o₀ b₀' Y₀ (hc₁.1.edgeMap ⁻¹' Γ) j₀ fun i =>
      hc₂.1.faceMap (Sum.inr (σ i)) := by
    simp only [hdisc]
    exact h₀.rebase hb'
  have hs₀' := h₀.cutRim.isCutSphere_rebase (base' := b₀') hs₀
  have hΓ' : T'.toMap.edge dT' ∉ hc₂.1.edgeMap '' (hc₁.1.edgeMap ⁻¹' Γ) := by
    rintro ⟨e, -, he⟩
    exact (hc₂.1.range_edgeMap ▸ (⟨e, rfl⟩ : hc₂.1.edgeMap e ∈ Set.range hc₂.1.edgeMap) :
      hc₂.1.edgeMap e ∈ ({T'.toMap.edge dT'}ᶜ : Set _)) he
  have hk₂ : ∀ e, e ∈ hc₁.1.edgeMap ⁻¹' Γ ↔
      hc₂.1.edgeMap e ∈ hc₂.1.edgeMap '' (hc₁.1.edgeMap ⁻¹' Γ) :=
    fun e => (hc₂.1.edgeMap_injective.mem_set_image).symm
  have h₂ := h₀'.of_erase (base := b₂) hc₂ hnone₂ hΓ' hk₂
  have hbT' := base_eq_of_colours_ne_none T' Y hb₂
  have h' := (h₂.of_colours_eq fun f => (hY₂ f).symm).rebase (base₂ := T'.base)
    fun f hf => (hbT' f hf).symm
  have hs₂ := (h₂.cutRim.isCutSphere_erase_iff h₀'.cutRim hc₂
    (IsBandIn.keepsSpine hc₂ hnone₂ hΓ' hk₂) fun _ => rfl).2 hs₀'
  have hs' := (h₂.of_colours_eq fun f => (hY₂ f).symm).cutRim.isCutSphere_rebase (base' := T'.base)
    (h₂.isCutSphere_of_colours_eq (h₂.of_colours_eq fun f => (hY₂ f).symm)
      (fun f => (hY₂ f).symm) hs₂)
  refine ⟨_, h', hs', fun b => ?_,
    fun g θ w => ?_⟩
  · rw [← hj₀ b]
    exact hι _
  rw [← IsBandIn.bandFunctional_eraseCut hc₂ hb₂ hY₂ hnone₂ h' hΓ' hk₂ h₀' (fun _ => rfl) _
    hs₀' ⟨r.1, r.2.1⟩ w g θ, LinearMap.comp_assoc,
    eraseCut_comp_partialMap k h hK hK' hL hQ hdT hdTu hdTw hdT' hdTu' hdTw' hι hc₁ hc₂ hb₁ hb₂
      hb₀ Y Y₀ hY₁ hnone₁ hY₂ hnone₂ r D,
    ← LinearMap.comp_assoc,
    ← IsBandIn.bandFunctional_eraseCut hc₁ hb₁ hY₁ hnone₁ hband hΓ (fun _ => Iff.rfl) h₀ hj₀ hs
      hs₀ ⟨r.1, r.2.1⟩ w g θ]
  congr 1
  have hre := h₀.bandFunctional_rebaseState (h₀.rebase hb') hs₀ hs₀' g θ hb' (w := w)
    (r := ⟨r.1, r.2.1⟩)
  simp only [hdisc]
  exact hre

end ShortProofs.TuraevViroExtended
