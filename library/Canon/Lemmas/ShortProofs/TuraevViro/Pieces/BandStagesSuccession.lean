/-
The bands of some circles and then those of others.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscsTrans

/-!
# Successive families of bands

When stages of bands are stages of a larger family from the beginning, and further stages start
where they end, what the further stages start with is the map of the bands put in so far.

## Main results

* `TuraevViro.Excision.BandStages.family_between`: **the start of the further stages.**
* `TuraevViro.Excision.BandStages.family_succession`: **the bands of both.**
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Excision.BandStages

open ShortProofs.TuraevViroExtended ShortProofs.TuraevViroExtended.Pieces

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {n : ℕ} {ι₀ κ₁ κ₂ κ J J₁ J₂ : Type} [DecidableEq J] [DecidableEq J₁] [DecidableEq J₂]
  {α I : J → Type} {word : ∀ j, I j → List (α j)} {L : ∀ j, List (α j)}
  {Pl : ∀ j, MergePlan (word j) (L j)} {α₁ I₁ : J₁ → Type}
  {word₁ : ∀ j, I₁ j → List (α₁ j)} {L₁ : ∀ j, List (α₁ j)}
  {Pl₁ : ∀ j, MergePlan (word₁ j) (L₁ j)} {α₂ I₂ : J₂ → Type}
  {word₂ : ∀ j, I₂ j → List (α₂ j)} {L₂ : ∀ j, List (α₂ j)}
  {Pl₂ : ∀ j, MergePlan (word₂ j) (L₂ j)}
  (B : BandStages n ι₀ Pl) (B₁ : BandStages n κ₁ Pl₁) (B₂ : BandStages n κ₂ Pl₂)
  {p₁ : κ₁ → ι₀} {p₂ : κ₂ → ι₀} {S₁ : Finset J₁} {A : Finset J}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : κ → Fin n}
  {V : DiscClosure K P v}

omit [IsAlgClosed k] [IsFusion k C] [IsSpherical C] [MonoidalLinear k C]
  [MonoidalPreadditive C] in
/-- States read at the same colours stay. -/
theorem spaceCast_self {m : ℕ} {ι' : Type} {K' : PreAbstractSimplicialComplex (Fin m)}
    {P' : Set (Fin 3 → Fin m)} {v' : ι' → Fin m} (T' : DiscClosure K' P' v') {Y : ι' → Center C}
    (h : Y = Y) (x : T'.space k Y) : spaceCast k T' h x = x :=
  rfl

/-- **The start of the further stages.**  The end `S₁` of the stages `B₁` and the beginning of
`B₂` are both the surface `V`, and both are the stage `A` of `B`. -/
theorem family_between (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hK₂ : B₂.complex ∅ = B₁.complex S₁) (hP₂ : B₂.orient ∅ = B₁.orient S₁)
    (hV : K = B₁.complex S₁) (hVP : P = B₁.orient S₁) (hA : B.complex A = B₁.complex S₁)
    (hAP : B.orient A = B₁.orient S₁) {eb : B₁.Disc S₁ ≃ κ} {ea : B₂.Disc ∅ ≃ κ}
    {E₁ : B₁.Disc S₁ ≃ B.Disc A} {E₂ : B₂.Disc ∅ ≃ B.Disc A}
    (b : IsRelabelling (B₁.closure S₁) V (Equiv.refl _) eb)
    (a : IsRelabelling (B₂.closure ∅) V (Equiv.refl _) ea)
    (d : IsRelabelling (B₁.closure S₁) (B.closure A) (Equiv.refl _) E₁)
    (c : IsRelabelling (B₂.closure ∅) (B.closure A) (Equiv.refl _) E₂)
    (hd₁ : B.disc A ∘ E₁ = p₁ ∘ B₁.disc S₁) (hd₂ : B.disc A ∘ E₂ = p₂ ∘ B₂.disc ∅)
    (he : ∀ x y, eb x = ea y → p₁ (B₁.disc S₁ x) = p₂ (B₂.disc ∅ y))
    (Y : ι₀ → Center C) (π : ∀ j, Y (B.right j) ⊗ Y (B.left j) ⟶ 𝟙_ (Center C))
    (z : B.States k Y ∅) (y : B₁.States k (Y ∘ p₁) S₁)
    (hy : d.relabel k (Y ∘ B.disc A) r (spaceCast k _ (congrArg (Y ∘ ·) hd₁).symm y) =
      B.family k r Y π A z)
    {YV : κ → Center C} (hYa : YV ∘ ea = (Y ∘ p₂) ∘ B₂.disc ∅)
    (hYb : (Y ∘ p₁) ∘ B₁.disc S₁ = YV ∘ eb) :
    B.family k r Y π A z = c.relabel k (Y ∘ B.disc A) r
      (spaceCast k _ (congrArg (Y ∘ ·) hd₂).symm (spaceCast k (B₂.closure ∅) hYa
        ((a.relabel k YV r).symm
          (b.relabel k YV r (spaceCast k (B₁.closure S₁) hYb y))))) := by
  rw [← hy, spaceCast_spaceCast]
  refine (IsRelabelling.relabel_square_discs k (Y ∘ B.disc A) r hdual hK₂ hP₂ hV hVP hA hAP
    b a c d (fun x x' e => B.injective_disc A (((congrFun hd₁ x).trans (he x x' e)).trans
      (congrFun hd₂ x').symm)) (hYa.trans (congrArg (Y ∘ ·) hd₂).symm)
    ((congrArg (Y ∘ ·) hd₁).trans hYb) _).symm.trans ?_
  rw [spaceCast_spaceCast]

section Succession

variable {f₁ : J₁ → J} {f₂ : J₂ → J} {κU κG κV κT : Type}
  (C₁ : BandStages n κ₁ fun j => Pl (f₁ j)) (C₂ : BandStages n κ₂ fun j => Pl (f₂ j))
  {S₁ : Finset J₁} {S₂ : Finset J₂} {e₁ : Finset J₁ → Finset J} {e₂ : Finset J₂ → Finset J}
  {KU KG KV KT : PreAbstractSimplicialComplex (Fin n)} {PU PG PV PT : Set (Fin 3 → Fin n)}
  {vU : κU → Fin n} {vG : κG → Fin n} {vV : κV → Fin n} {vT : κT → Fin n}
  {U : DiscClosure KU PU vU} {G : DiscClosure KG PG vG} {V : DiscClosure KV PV vV}
  {T : DiscClosure KT PT vT}

set_option maxRecDepth 4096 in
-- the stages are compared up to definitional unfolding
/-- **The bands of some circles and then of others are the bands of all**, between the surfaces
`U` or `G` at the start, `V` in between and `T` at the end. -/
theorem family_succession (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hnot₁ : ∀ {S : Finset J₁} {j}, j ∉ S → f₁ j ∉ e₁ S)
    (hnot₂ : ∀ {S : Finset J₂} {j}, j ∉ S → f₂ j ∉ e₂ S)
    (he₁ : ∀ S j, e₁ (insert j S) = insert (f₁ j) (e₁ S))
    (he₂ : ∀ S j, e₂ (insert j S) = insert (f₂ j) (e₂ S))
    (h0 : e₁ ∅ = ∅) (h12 : e₂ ∅ = e₁ S₁)
    (hl₁ : ∀ j, p₁ (C₁.left j) = B.left (f₁ j)) (hr₁ : ∀ j, p₁ (C₁.right j) = B.right (f₁ j))
    (hl₂ : ∀ j, p₂ (C₂.left j) = B.left (f₂ j)) (hr₂ : ∀ j, p₂ (C₂.right j) = B.right (f₂ j))
    (hside₁ : ∀ j x, B.side (f₁ j) x = C₁.side j x) (hside₂ : ∀ j x, B.side (f₂ j) x = C₂.side j x)
    (hcut₁ : ∀ j, B.cut (f₁ j) = C₁.cut j) (hcut₂ : ∀ j, B.cut (f₂ j) = C₂.cut j)
    (E₁ : ∀ S, C₁.Disc S ≃ B.Disc (e₁ S)) (E₂ : ∀ S, C₂.Disc S ≃ B.Disc (e₂ S))
    (hd₁ : ∀ S, B.disc (e₁ S) ∘ E₁ S = p₁ ∘ C₁.disc S)
    (hd₂ : ∀ S, B.disc (e₂ S) ∘ E₂ S = p₂ ∘ C₂.disc S)
    (hR₁ : ∀ S, IsRelabelling (C₁.closure S) (B.closure (e₁ S)) (Equiv.refl _) (E₁ S))
    (hR₂ : ∀ S, IsRelabelling (C₂.closure S) (B.closure (e₂ S)) (Equiv.refl _) (E₂ S))
    (hU : C₁.complex ∅ = KU ∧ C₁.orient ∅ = PU ∧ B.complex ∅ = KU ∧ B.orient ∅ = PU ∧
      KG = KU ∧ PG = PU)
    (hV : C₂.complex ∅ = C₁.complex S₁ ∧ C₂.orient ∅ = C₁.orient S₁ ∧ KV = C₁.complex S₁ ∧
      PV = C₁.orient S₁ ∧ B.complex (e₁ S₁) = C₁.complex S₁ ∧ B.orient (e₁ S₁) = C₁.orient S₁)
    (hT : B.complex (e₂ S₂) = C₂.complex S₂ ∧ B.orient (e₂ S₂) = C₂.orient S₂ ∧
      KT = C₂.complex S₂ ∧ PT = C₂.orient S₂)
    {eU : C₁.Disc ∅ ≃ κU} (a₁ : IsRelabelling (C₁.closure ∅) U (Equiv.refl _) eU)
    {eG : B.Disc ∅ ≃ κG} (a₀ : IsRelabelling (B.closure ∅) G (Equiv.refl _) eG)
    {eR : κU ≃ κG} (R : IsRelabelling U G (Equiv.refl _) eR)
    (heG : ∀ x y, B.disc ∅ y = p₁ (C₁.disc ∅ x) → eR (eU x) = eG y)
    {eb : C₁.Disc S₁ ≃ κV} (b : IsRelabelling (C₁.closure S₁) V (Equiv.refl _) eb)
    {ea : C₂.Disc ∅ ≃ κV} (a : IsRelabelling (C₂.closure ∅) V (Equiv.refl _) ea)
    (heV : ∀ x y, eb x = ea y → p₁ (C₁.disc S₁ x) = p₂ (C₂.disc ∅ y))
    {eT : B.Disc (e₂ S₂) ≃ κT} (t : IsRelabelling (B.closure (e₂ S₂)) T (Equiv.refl _) eT)
    {eT₂ : C₂.Disc S₂ ≃ κT} (t₂ : IsRelabelling (C₂.closure S₂) T (Equiv.refl _) eT₂)
    (heT : ∀ x, eT (E₂ S₂ x) = eT₂ x)
    (Y : ι₀ → Center C) (π : ∀ j, Y (B.right j) ⊗ Y (B.left j) ⟶ 𝟙_ (Center C))
    (π₁ : ∀ j, (Y ∘ p₁) (C₁.right j) ⊗ (Y ∘ p₁) (C₁.left j) ⟶ 𝟙_ (Center C))
    (π₂ : ∀ j, (Y ∘ p₂) (C₂.right j) ⊗ (Y ∘ p₂) (C₂.left j) ⟶ 𝟙_ (Center C))
    (hπ₁ : ∀ j, π₁ j = castPairing (congrArg Y (hl₁ j)) (congrArg Y (hr₁ j)) (π (f₁ j)))
    (hπ₂ : ∀ j, π₂ j = castPairing (congrArg Y (hl₂ j)) (congrArg Y (hr₂ j)) (π (f₂ j)))
    {ZU : κU → Center C} {ZG : κG → Center C} {ZV : κV → Center C} {ZT : κT → Center C}
    (hZU : ZU ∘ eU = (Y ∘ p₁) ∘ C₁.disc ∅) (hZR : ZU = ZG ∘ eR)
    (hZG : ZG ∘ eG = Y ∘ B.disc ∅) (hZb : (Y ∘ p₁) ∘ C₁.disc S₁ = ZV ∘ eb)
    (hZa : ZV ∘ ea = (Y ∘ p₂) ∘ C₂.disc ∅) (hZt : Y ∘ B.disc (e₂ S₂) = ZT ∘ eT)
    (hZt₂ : (Y ∘ p₂) ∘ C₂.disc S₂ = ZT ∘ eT₂) (x : U.space k ZU) :
    t.relabel k ZT r (spaceCast k _ hZt (B.family k r Y π (e₂ S₂)
      (spaceCast k _ hZG ((a₀.relabel k ZG r).symm
        (R.relabel k ZG r (spaceCast k U hZR x)))))) =
      t₂.relabel k ZT r (spaceCast k _ hZt₂ (C₂.family k r (Y ∘ p₂) π₂ S₂
        (spaceCast k _ hZa ((a.relabel k ZV r).symm (b.relabel k ZV r
          (spaceCast k _ hZb (C₁.family k r (Y ∘ p₁) π₁ S₁
            (spaceCast k _ hZU ((a₁.relabel k ZU r).symm x))))))))) := by
  obtain ⟨x₁, rfl⟩ := (a₁.relabel k ZU r).surjective x
  simp only [LinearEquiv.symm_apply_apply]
  obtain rfl : π₁ = fun j => castPairing (congrArg Y (hl₁ j)) (congrArg Y (hr₁ j)) (π (f₁ j)) :=
    funext hπ₁
  obtain rfl : π₂ = fun j => castPairing (congrArg Y (hl₂ j)) (congrArg Y (hr₂ j)) (π (f₂ j)) :=
    funext hπ₂
  obtain ⟨E₀, d₀, hd₀⟩ : ∃ (E : C₁.Disc ∅ ≃ B.Disc ∅)
      (_ : IsRelabelling (C₁.closure ∅) (B.closure ∅) (Equiv.refl _) E),
      B.disc ∅ ∘ E = p₁ ∘ C₁.disc ∅ := h0 ▸ ⟨E₁ ∅, hR₁ ∅, hd₁ ∅⟩
  let y₁ := spaceCast k (C₁.closure ∅) hZU x₁
  let z : B.States k Y ∅ := d₀.relabel k (Y ∘ B.disc ∅) r
    (spaceCast k _ (congrArg (Y ∘ ·) hd₀).symm y₁)
  have hz₁ : ∀ (A : Finset J) (_ : A = ∅) (E : C₁.Disc ∅ ≃ B.Disc A)
      (d : IsRelabelling (C₁.closure ∅) (B.closure A) (Equiv.refl _) E)
      (hdA : B.disc A ∘ E = p₁ ∘ C₁.disc ∅), B.family k r Y π A z =
        d.relabel k (Y ∘ B.disc A) r (spaceCast k _ (congrArg (Y ∘ ·) hdA).symm y₁) := by
    rintro _ rfl E d hdA
    obtain rfl : E = E₀ := Equiv.ext fun w =>
      B.injective_disc ∅ ((congrFun hdA w).trans (congrFun hd₀ w).symm)
    exact LinearMap.congr_fun (B.isStepFamily_family k r Y π).empty z
  have key₁ := C₁.family_relabel k r B (σ := Equiv.refl _) hnot₁ he₁ hl₁ hr₁
    (fun j w => hside₁ j w) (fun j w => Iff.rfl) (fun j => hcut₁ j) hd₁ Y π hdual hR₁ z y₁
    (hz₁ _ h0 (E₁ ∅) (hR₁ ∅) (hd₁ ∅)) S₁
  have hz₂ : ∀ (A : Finset J) (_ : A = e₁ S₁) (E : C₂.Disc ∅ ≃ B.Disc A)
      (d : IsRelabelling (C₂.closure ∅) (B.closure A) (Equiv.refl _) E)
      (hdA : B.disc A ∘ E = p₂ ∘ C₂.disc ∅), B.family k r Y π A z =
        d.relabel k (Y ∘ B.disc A) r (spaceCast k _ (congrArg (Y ∘ ·) hdA).symm
          (spaceCast k _ hZa ((a.relabel k ZV r).symm (b.relabel k ZV r
            (spaceCast k _ hZb (C₁.family k r (Y ∘ p₁)
              (fun j => castPairing (congrArg Y (hl₁ j)) (congrArg Y (hr₁ j)) (π (f₁ j)))
              S₁ y₁)))))) := by
    rintro _ rfl E d hdA
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hV
    exact B.family_between k r C₁ C₂ hdual h₁ h₂ h₃ h₄ h₅ h₆ b a (hR₁ S₁) d (hd₁ S₁) hdA heV Y π
      z _ key₁ hZa hZb
  have key₂ := C₂.family_relabel k r B (σ := Equiv.refl _) hnot₂ he₂ hl₂ hr₂
    (fun j w => hside₂ j w) (fun j w => Iff.rfl) (fun j => hcut₂ j) hd₂ Y π hdual hR₂ z _
    (hz₂ _ h12 (E₂ ∅) (hR₂ ∅) (hd₂ ∅)) S₂
  have hz : spaceCast k _ hZG ((a₀.relabel k ZG r).symm
      (R.relabel k ZG r (spaceCast k U hZR (a₁.relabel k ZU r x₁)))) = z := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hU
    have hcol : ∀ w, eG (E₀ w) = eR (eU w) := fun w =>
      (heG w (E₀ w) (congrFun hd₀ w)).symm
    have hR' : IsRelabelling (C₁.closure ∅) G (Equiv.refl _) (eU.trans eR) :=
      IsRelabelling.of_marked_eq _ _ (h₅.trans h₁.symm) (h₆.trans h₂.symm) _ fun w => by
        rw [Equiv.trans_apply, R.marked_apply, a₁.marked_apply]
    have hY' : ZU ∘ eU = ZG ∘ eU.trans eR := congrArg (· ∘ eU) hZR
    have e₁ := IsRelabelling.relabel_cast_trans k ZG r hdual h₁.symm h₂.symm
      (h₅.trans h₁.symm) (h₆.trans h₂.symm) a₁ R hR' (fun w => rfl) (Y₁ := ZU ∘ eU)
      (Y₂ := ZU) rfl hZR hY' x₁
    rw [spaceCast_self] at e₁
    have e₂ := IsRelabelling.relabel_cast_trans k ZG r hdual (h₃.trans h₁.symm)
      (h₄.trans h₂.symm) (h₅.trans h₁.symm) (h₆.trans h₂.symm) d₀ a₀ hR' hcol
      (Y₁ := (Y ∘ p₁) ∘ C₁.disc ∅) (Y₂ := Y ∘ B.disc ∅)
      (congrArg (Y ∘ ·) hd₀).symm hZG.symm (hZU.symm.trans hY') y₁
    have e₃ : spaceCast k (C₁.closure ∅) (hZU.symm.trans hY') y₁ =
        spaceCast k (C₁.closure ∅) hY' x₁ := spaceCast_spaceCast k _ _ _ x₁
    rw [e₁, ← e₃, ← e₂, LinearEquiv.symm_apply_apply, spaceCast_spaceCast, spaceCast_self]
  rw [hz]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hT
  generalize C₂.family k r (Y ∘ p₂) _ S₂ _ = y₂ at key₂ ⊢
  generalize B.family k r Y π (e₂ S₂) z = w at key₂ ⊢
  subst key₂
  have key := IsRelabelling.relabel_cast_trans k ZT r hdual h₁ h₂ h₃ h₄ (hR₂ S₂) t t₂ heT
    (Y₁ := (Y ∘ p₂) ∘ C₂.disc S₂) (Y₂ := Y ∘ B.disc (e₂ S₂))
    (congrArg (Y ∘ ·) (hd₂ S₂)).symm hZt hZt₂ y₂
  with_reducible exact key

end Succession

end TuraevViro.Excision.BandStages

end
