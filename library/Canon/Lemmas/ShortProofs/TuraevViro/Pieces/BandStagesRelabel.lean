/-
The bands of several circles of relabelled surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStages
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelBand

/-!
# Stages of bands relabelled

When the stages of bands of some circles are stages of a larger family under renamed vertices and
discs, the renamings keeping the order along the bands, the maps of the bands of the two families
correspond.  In particular the bands of some circles and then those of the others are the bands
of all.

## Main results

* `TuraevViro.Excision.StageBand.map_comp_relabel`: one band.
* `TuraevViro.Excision.BandStages.family_relabel`: **all bands.**
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended ShortProofs.TuraevViroExtended.Pieces

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- A relabelling at equal colours. -/
theorem spaceCast_relabel [IsSpherical C] {n n' : ℕ} {ι ι' : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
    {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
    (h : IsRelabelling S S' σ e) {Y Y' : ι' → Center C} (hY : Y = Y') (x : S.space k (Y ∘ e)) :
    spaceCast k S' hY (h.relabel k Y r x) =
      h.relabel k Y' r (spaceCast k S (congrArg (· ∘ e) hY) x) := by
  subst hY
  rfl

namespace StageBand

variable {m n : ℕ} {ι₀ κ₀ ι₁ ι ι₁' ι' α I : Type} {word : I → List α} {L : List α}
  {Pl : MergePlan word L}
  {K₁ K : PreAbstractSimplicialComplex (Fin m)} {P₁ P : Set (Fin 3 → Fin m)}
  {v₁ : ι₁ → Fin m} {v : ι → Fin m}
  {K₁' K' : PreAbstractSimplicialComplex (Fin n)} {P₁' P' : Set (Fin 3 → Fin n)}
  {v₁' : ι₁' → Fin n} {v' : ι' → Fin n}
  {U₁ : DiscClosure K₁ P₁ v₁} {T₁ : DiscClosure K P v} {U : DiscClosure K₁' P₁' v₁'}
  {T : DiscClosure K' P' v'}
  {d₁ : ι₁ → κ₀} {e₁ : ι → κ₀} {d : ι₁' → ι₀} {e : ι' → ι₀} {l₁ r₁ : κ₀} {l r' : ι₀}
  {side₁ : α → Fin m × Fin m} {side : α → Fin n × Fin n} {cut₁ : Fin m × Fin m}
  {cut : Fin n × Fin n} {σ : Fin m ≃ Fin n} {E : ι₁ ≃ ι₁'} {E' : ι ≃ ι'}

/-- **A band of relabelled surfaces.** -/
theorem map_comp_relabel (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (A₁ : StageBand Pl U₁ T₁ d₁ e₁ l₁ r₁ side₁ cut₁) (A : StageBand Pl U T d e l r' side cut)
    (hs : Pl.spokes ≠ []) (hd : Function.Injective d) {p : κ₀ → ι₀}
    (h₀ : IsRelabelling U₁ U σ E) (h : IsRelabelling T₁ T σ E') (hl : p l₁ = l) (hrr : p r₁ = r')
    (hside : ∀ x, side x = Prod.map σ σ (side₁ x))
    (hmono : ∀ x, σ (side₁ x).2 < σ (side₁ x).1 ↔ (side₁ x).2 < (side₁ x).1)
    (hcut : cut = Prod.map σ σ cut₁) (hd₁ : d ∘ E = p ∘ d₁) (he₁ : e ∘ E' = p ∘ e₁)
    (Y : ι₀ → Center C) (π : Y r' ⊗ Y l ⟶ 𝟙_ (Center C)) (x : U₁.space k ((Y ∘ p) ∘ d₁)) :
    A.map k r hs Y π (h₀.relabel k (Y ∘ d) r (spaceCast k U₁ (congrArg (Y ∘ ·) hd₁).symm x)) =
      h.relabel k (Y ∘ e) r (spaceCast k T₁ (congrArg (Y ∘ ·) he₁).symm
        (A₁.map k r hs (Y ∘ p) (castPairing (congrArg Y hl) (congrArg Y hrr) π) x)) := by
  obtain ⟨a₁, b₁, j, emb₁, tri₁, c₁, h₁, ha₁, hb₁, hj, hs₁, hc₁⟩ := A₁
  obtain ⟨a, b, jb, emb, tri, c, hA, ha, hb, hjb, hsd, hc⟩ := A
  obtain rfl : a = E a₁ :=
    hd (ha.trans (((congrFun hd₁ a₁).trans (congrArg p ha₁)).trans hl).symm)
  obtain rfl : b = E b₁ :=
    hd (hb.trans (((congrFun hd₁ b₁).trans (congrArg p hb₁)).trans hrr).symm)
  have hcc : c = h.cells.dart c₁ := Subtype.ext
    (hc.trans (hcut.trans (congrArg (Prod.map σ σ) hc₁.symm)))
  have hband : IsBandRelabelling h₀ h a₁ b₁ (E a₁) (E b₁) j jb emb₁ emb h₁.dartMap hA.dartMap :=
    ⟨rfl, rfl,
      fun z => hd ((congrFun hjb (E' z)).trans ((congrFun he₁ z).trans
        ((congrArg p (congrFun hj z).symm).trans (congrFun hd₁ (j z)).symm))),
      fun z => Subtype.ext ((hsd z).trans ((hside z).trans
        (congrArg (Prod.map σ σ) (hs₁ z).symm))),
      fun z => by
        rcases z with z | (_ | _)
        · exact Subtype.ext rfl
        · exact hcc
        · exact congrArg Dart.swap hcc,
      fun z => decide_eq_decide.2 (by
        rw [hsd z, hside z, hs₁ z]
        exact (hmono z).symm)⟩
  have key := LinearMap.congr_fun (hband.relabel_comp_bandMap h₁.isBandGluing hA.isBandGluing k r
    hr hs (Y ∘ d) (castPairing (congrArg Y ha) (congrArg Y hb) π))
    (spaceCast k U₁ (congrArg (Y ∘ ·) hd₁).symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at key
  simp only [map, LinearMap.comp_apply]
  refine (congrArg (spaceCast k T (congrArg (Y ∘ ·) hjb)) key).trans ?_
  refine (spaceCast_relabel k r h _ _).trans (congrArg _ ?_)
  have hYd : (Y ∘ p) ∘ d₁ = (Y ∘ d) ∘ E := (congrArg (Y ∘ ·) hd₁).symm
  rw [castPairing_castPairing, castPairing_castPairing,
    h₁.isBandGluing.bandMap_spaceCast k r hs hYd
      ((congrArg (Y ∘ p) ha₁).trans (congrArg Y hl))
      ((congrArg (Y ∘ p) hb₁).trans (congrArg Y hrr)),
    spaceCast_spaceCast, spaceCast_spaceCast, spaceCast_spaceCast]

end StageBand

namespace BandStages

variable {m n : ℕ} {ι₀ κ₀ J J₁ : Type} [DecidableEq J] [DecidableEq J₁]
  {α I : J → Type} {word : ∀ j, I j → List (α j)} {L : ∀ j, List (α j)}
  {Pl : ∀ j, MergePlan (word j) (L j)} {f : J₁ → J}
  (B₁ : BandStages m κ₀ fun j => Pl (f j)) (B : BandStages n ι₀ Pl) {p : κ₀ → ι₀}
  {σ : Fin m ≃ Fin n} {e : Finset J₁ → Finset J} (hnot : ∀ {S j}, j ∉ S → f j ∉ e S)
  (he : ∀ S j, e (insert j S) = insert (f j) (e S))
  (hl : ∀ j, p (B₁.left j) = B.left (f j)) (hr : ∀ j, p (B₁.right j) = B.right (f j))
  (hside : ∀ j x, B.side (f j) x = Prod.map σ σ (B₁.side j x))
  (hmono : ∀ j x, σ (B₁.side j x).2 < σ (B₁.side j x).1 ↔ (B₁.side j x).2 < (B₁.side j x).1)
  (hcut : ∀ j, B.cut (f j) = Prod.map σ σ (B₁.cut j))
  {E : ∀ S, B₁.Disc S ≃ B.Disc (e S)}
  (hd₁ : ∀ S, B.disc (e S) ∘ E S = p ∘ B₁.disc S)
  (Y : ι₀ → Center C) (π : ∀ j, Y (B.right j) ⊗ Y (B.left j) ⟶ 𝟙_ (Center C))

include hnot he hside hmono hcut in
/-- **The bands of relabelled stages correspond.** -/
theorem family_relabel (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hR : ∀ S, IsRelabelling (B₁.closure S) (B.closure (e S)) σ (E S))
    (z : B.States k Y ∅) (x : B₁.States k (Y ∘ p) ∅)
    (hz : B.family k r Y π (e ∅) z = (hR ∅).relabel k (Y ∘ B.disc (e ∅)) r
      (spaceCast k _ (congrArg (Y ∘ ·) (hd₁ ∅)).symm x))
    (S : Finset J₁) :
    (hR S).relabel k (Y ∘ B.disc (e S)) r (spaceCast k _ (congrArg (Y ∘ ·) (hd₁ S)).symm
      (B₁.family k r (Y ∘ p) (fun j => castPairing (congrArg Y (hl j)) (congrArg Y (hr j))
        (π (f j))) S x)) = B.family k r Y π (e S) z := by
  have hF := B.isStepFamily_family k r Y π
  have hF₁ := B₁.isStepFamily_family k r (Y ∘ p)
    fun j => castPairing (congrArg Y (hl j)) (congrArg Y (hr j)) (π (f j))
  induction S using Finset.induction_on with
  | empty => rw [hF₁.empty, LinearMap.id_apply, hz]
  | insert j S hj ih =>
    rw [hF₁.step_comp j hj rfl, hF.step_comp (f j) (hnot hj) (he S j), LinearMap.comp_apply,
      LinearMap.comp_apply, ← ih]
    exact (StageBand.map_comp_relabel k r hdual (B₁.nonempty_band j hj rfl).some
      (B.nonempty_band (f j) (hnot hj) (he S j)).some (B.spokes_ne (f j)) (B.injective_disc _)
      (hR S) (hR (insert j S)) (hl j) (hr j) (hside j) (hmono j) (hcut j) (hd₁ S) (hd₁ _) Y
      (π (f j)) _).symm

end BandStages

end TuraevViro.Excision
