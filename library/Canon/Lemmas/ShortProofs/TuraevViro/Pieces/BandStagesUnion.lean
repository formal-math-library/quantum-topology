/-
The bands of several circles beside a bystander.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandBystander
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStages

/-!
# Stages of bands beside a bystander

When stages of bands are those of one part united with a fixed bystander, before or after it, the
maps of their bands are those of the part united with the bystander.

## Main results

* `ShortProofs.TuraevViro.IsDisjointUnion.symm`,
  `ShortProofs.TuraevViro.IsDisjointUnion.spaceUnion_symm`: the parts in the other order.
* `TuraevViro.Excision.StageBand.map_comp_spaceUnion`: one band beside a bystander.
* `TuraevViro.Excision.BandStages.family_spaceUnion`,
  `TuraevViro.Excision.BandStages.family_spaceUnion_right`: **all bands beside a bystander.**
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex StringNet
open scoped TensorProduct

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViro

open _root_.TuraevViro

variable {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

/-- The parts of a disjoint union in the other order. -/
theorem IsDisjointUnion.symm (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) :
    IsDisjointUnion S S₂ S₁ i₂ i₁ j₂ j₁ where
  left := h.right
  right := h.left
  disjoint x y e := h.disjoint y x e.symm
  cover s hs := (h.cover s hs).symm
  discs := by
    have e : Sum.elim j₂ j₁ = Sum.elim j₁ j₂ ∘ Equiv.sumComm ι₂ ι₁ := by
      funext z
      cases z <;> rfl
    rw [e]
    exact h.discs.comp (Equiv.bijective _)

open Excision in
/-- **The union of two states in the other order.** -/
theorem IsDisjointUnion.spaceUnion_symm (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (k : Type w)
    [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsAlgClosed k] [IsSpherical C] [IsFusion k C] (Y : ι → Center C)
    (x : S₁.space k (Y ∘ j₁)) (y : S₂.space k (Y ∘ j₂)) :
    h.symm.spaceUnion k Y (y ⊗ₜ x) = h.spaceUnion k Y (x ⊗ₜ y) := by
  suffices h.symm.spaceUnion k Y ∘ₗ
      (TensorProduct.comm k (S₁.space k (Y ∘ j₁)) (S₂.space k (Y ∘ j₂))).toLinearMap =
        h.spaceUnion k Y from LinearMap.congr_fun this (x ⊗ₜ y)
  refine CellEmbedding.spaceUnion_hom_ext k fun l₁ y₁ l₂ y₂ => ?_
  induction y₁ using PiTensorProduct.induction_on with
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | smul_tprod c₁ ψ₁ =>
  induction y₂ using PiTensorProduct.induction_on with
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | smul_tprod c₂ ψ₂ =>
    simp only [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
    congr 2
    let l := (CellEmbedding.splitEdges h.isUnion_embedding (SimpleClass C)).symm (l₁, l₂)
    have h₁ : ∀ e, l₁ e = l (h.left.embedding.edge e) := fun e =>
      (CellEmbedding.splitEdges_symm_fst h.isUnion_embedding (l₁, l₂) e).symm
    have h₂ : ∀ e, l₂ e = l (h.right.embedding.edge e) := fun e =>
      (CellEmbedding.splitEdges_symm_snd h.isUnion_embedding (l₁, l₂) e).symm
    obtain ⟨z, hz, hz₁, hz₂⟩ := exists_union_tprod (hU := h) k Y h₁ h₂ ψ₁ ψ₂
    obtain ⟨z', hz', hz₁', hz₂'⟩ := exists_union_tprod (hU := h.symm) k Y h₂ h₁ ψ₂ ψ₁
    rw [hz, hz']
    refine congrArg _ (congrArg _ (funext fun f => ?_))
    obtain ⟨f₁ | f₂, rfl⟩ := h.isUnion_embedding.face.2 f
    · have q := (h.left.embedding.discWord_eq (X := fun e => (l e).out)
        (fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e)) (h.left.colours_eq Y) f₁).symm
      exact (cancel_mono (eqToHom q)).1 ((hz₂' f₁ q).trans (hz₁ f₁ q).symm)
    · have q := (h.right.embedding.discWord_eq (X := fun e => (l e).out)
        (fun e => congrArg (fun i : SimpleClass C => i.out) (h₂ e)) (h.right.colours_eq Y) f₂).symm
      exact (cancel_mono (eqToHom q)).1 ((hz₁' f₂ q).trans (hz₂ f₂ q).symm)

end ShortProofs.TuraevViro

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended ShortProofs.TuraevViroExtended.Pieces
open ShortProofs.TuraevViro (IsDisjointUnion)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] [IsSpherical C]
  [IsFusion k C] in
/-- A union of states at equal colours. -/
theorem spaceCast_spaceUnion {n n₁ n₂ : ℕ}
    {ι ι₁ ι₂ : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    {v : ι → Fin n} {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)}
    {v₁ : ι₁ → Fin n₁} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
    {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂} {S : DiscClosure K P v}
    {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n}
    {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
    (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) {Y Y' : ι → Center C} (e : Y = Y')
    (x : S₁.space k (Y ∘ j₁)) (y : S₂.space k (Y ∘ j₂)) :
    spaceCast k S e (h.spaceUnion k Y (x ⊗ₜ y)) = h.spaceUnion k Y'
      (spaceCast k S₁ (congrArg (· ∘ j₁) e) x ⊗ₜ spaceCast k S₂ (congrArg (· ∘ j₂) e) y) := by
  subst e
  rfl

namespace StageBand

variable {n m mS : ℕ} {ι₀ κ₀ ι₁ ι ι₁' ι' ιS α I : Type} {word : I → List α} {L : List α}
  {Pl : MergePlan word L}
  {K₁ K : PreAbstractSimplicialComplex (Fin m)} {P₁ P : Set (Fin 3 → Fin m)}
  {v₁ : ι₁ → Fin m} {v : ι → Fin m}
  {K₁' K' : PreAbstractSimplicialComplex (Fin n)} {P₁' P' : Set (Fin 3 → Fin n)}
  {v₁' : ι₁' → Fin n} {v' : ι' → Fin n}
  {KS : PreAbstractSimplicialComplex (Fin mS)} {PS : Set (Fin 3 → Fin mS)} {vS : ιS → Fin mS}
  {U₁ : DiscClosure K₁ P₁ v₁} {T₁ : DiscClosure K P v} {U : DiscClosure K₁' P₁' v₁'}
  {T : DiscClosure K' P' v'} {S : DiscClosure KS PS vS}
  {d₁ : ι₁ → κ₀} {e₁ : ι → κ₀} {d : ι₁' → ι₀} {e : ι' → ι₀} {l₁ r₁ : κ₀} {l r' : ι₀}
  {side₁ : α → Fin m × Fin m} {side : α → Fin n × Fin n} {cut₁ : Fin m × Fin m}
  {cut : Fin n × Fin n} {i₁ : Fin m → Fin n} {i₂ : Fin mS → Fin n} {j₁ : ι₁ → ι₁'}
  {j₂ : ιS → ι₁'} {j₁' : ι → ι'} {j₂' : ιS → ι'}

/-- **A band beside a bystander.** -/
theorem map_comp_spaceUnion (A₁ : StageBand Pl U₁ T₁ d₁ e₁ l₁ r₁ side₁ cut₁)
    (A : StageBand Pl U T d e l r' side cut) (hs : Pl.spokes ≠ []) (hall : ∀ i, i ∈ Pl.faces)
    (hcov : ∀ x, ∃ i, x ∈ word i) (hd : Function.Injective d) {p : κ₀ → ι₀} {g : ιS → ι₀}
    (hU : IsDisjointUnion U U₁ S i₁ i₂ j₁ j₂) (hV : IsDisjointUnion T T₁ S i₁ i₂ j₁' j₂')
    (hl : p l₁ = l) (hr : p r₁ = r') (hside : ∀ x, side x = Prod.map i₁ i₁ (side₁ x))
    (hd₁ : d ∘ j₁ = p ∘ d₁) (hd₂ : d ∘ j₂ = g) (he₁ : e ∘ j₁' = p ∘ e₁) (he₂ : e ∘ j₂' = g)
    (Y : ι₀ → Center C) (π : Y r' ⊗ Y l ⟶ 𝟙_ (Center C)) (x : U₁.space k ((Y ∘ p) ∘ d₁))
    (y : S.space k (Y ∘ g)) :
    A.map k r hs Y π (hU.spaceUnion k (Y ∘ d)
        (spaceCast k U₁ (congrArg (Y ∘ ·) hd₁).symm x ⊗ₜ
          spaceCast k S (congrArg (Y ∘ ·) hd₂).symm y)) =
      hV.spaceUnion k (Y ∘ e)
        (spaceCast k T₁ (congrArg (Y ∘ ·) he₁).symm
            (A₁.map k r hs (Y ∘ p) (castPairing (congrArg Y hl) (congrArg Y hr) π) x) ⊗ₜ
          spaceCast k S (congrArg (Y ∘ ·) he₂).symm y) := by
  obtain ⟨a₁, b₁, j, emb₁, tri₁, c₁, h₁, ha₁, hb₁, hj, hs₁, -⟩ := A₁
  obtain ⟨a, b, jb, emb, tri, c, h, ha, hb, hjb, hsd, -⟩ := A
  obtain rfl : a = j₁ a₁ :=
    hd (ha.trans (((congrFun hd₁ a₁).trans (congrArg p ha₁)).trans hl).symm)
  obtain rfl : b = j₁ b₁ :=
    hd (hb.trans (((congrFun hd₁ b₁).trans (congrArg p hb₁)).trans hr).symm)
  have hbeside : IsBandBeside hU hV jb j emb emb₁ h.dartMap h₁.dartMap :=
    ⟨fun z => Subtype.ext ((hsd z).trans ((hside z).trans
        (congrArg (Prod.map i₁ i₁) (hs₁ z).symm))),
      fun z => Subtype.ext rfl, fun z => Subtype.ext rfl,
      fun z => hd ((congrFun hjb (j₁' z)).trans ((congrFun he₁ z).trans
        ((congrArg p (congrFun hj z).symm).trans (congrFun hd₁ (j z)).symm))),
      fun z => hd ((congrFun hjb (j₂' z)).trans ((congrFun he₂ z).trans
        (congrFun hd₂ z).symm))⟩
  have key := LinearMap.congr_fun (hbeside.bandMap_comp_spaceUnion h₁.isBandGluing h.isBandGluing
    k hall hcov hs (Y ∘ d) r (castPairing (congrArg Y ha) (congrArg Y hb) π))
    (spaceCast k U₁ (congrArg (Y ∘ ·) hd₁).symm x ⊗ₜ
      spaceCast k S (congrArg (Y ∘ ·) hd₂).symm y)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at key
  simp only [map, LinearMap.comp_apply]
  have e₁' : (Y ∘ p) ∘ d₁ = (Y ∘ d) ∘ j₁ := (congrArg (Y ∘ ·) hd₁).symm
  refine (congrArg (spaceCast k T (congrArg (Y ∘ ·) hjb)) key).trans ?_
  refine (spaceCast_spaceUnion k hV (congrArg (Y ∘ ·) hjb) _ _).trans ?_
  rw [spaceCast_spaceCast, spaceCast_spaceCast,
    h₁.isBandGluing.bandMap_spaceCast k r hs e₁' ((congrArg (Y ∘ p) ha₁).trans (congrArg Y hl))
      ((congrArg (Y ∘ p) hb₁).trans (congrArg Y hr)),
    spaceCast_spaceCast, spaceCast_spaceCast, castPairing_castPairing, spaceCast_spaceCast]

end StageBand

namespace BandStages

variable {n m mS : ℕ} {ι₀ κ₀ J J₁ ιS : Type} [DecidableEq J] [DecidableEq J₁]
  {α I : J → Type} {word : ∀ j, I j → List (α j)} {L : ∀ j, List (α j)}
  {Pl : ∀ j, MergePlan (word j) (L j)} {f : J₁ → J}
  {KS : PreAbstractSimplicialComplex (Fin mS)} {PS : Set (Fin 3 → Fin mS)} {vS : ιS → Fin mS}
  (B₁ : BandStages m κ₀ fun j => Pl (f j)) (B : BandStages n ι₀ Pl) {S₂ : DiscClosure KS PS vS}
  {i₁ : Fin m → Fin n} {i₂ : Fin mS → Fin n} {p : κ₀ → ι₀} {g : ιS → ι₀}
  {e : Finset J₁ → Finset J} (hnot : ∀ {S j}, j ∉ S → f j ∉ e S)
  (he : ∀ S j, e (insert j S) = insert (f j) (e S))
  (hl : ∀ j, p (B₁.left j) = B.left (f j)) (hr : ∀ j, p (B₁.right j) = B.right (f j))
  (hside : ∀ j x, B.side (f j) x = Prod.map i₁ i₁ (B₁.side j x))
  {j₁ : ∀ S, B₁.Disc S → B.Disc (e S)} {j₂ : ∀ S, ιS → B.Disc (e S)}
  (hd₁ : ∀ S, B.disc (e S) ∘ j₁ S = p ∘ B₁.disc S) (hd₂ : ∀ S, B.disc (e S) ∘ j₂ S = g)
  (Y : ι₀ → Center C) (π : ∀ j, Y (B.right j) ⊗ Y (B.left j) ⟶ 𝟙_ (Center C))
  (y : S₂.space k (Y ∘ g))

include hnot he hside in
/-- **All bands beside a bystander that comes after.** -/
theorem family_spaceUnion
    (hU : ∀ S, IsDisjointUnion (B.closure (e S)) (B₁.closure S) S₂ i₁ i₂ (j₁ S) (j₂ S))
    (z : B.States k Y ∅) (x : B₁.States k (Y ∘ p) ∅)
    (hz : B.family k r Y π (e ∅) z = (hU ∅).spaceUnion k (Y ∘ B.disc (e ∅))
      (spaceCast k _ (congrArg (Y ∘ ·) (hd₁ ∅)).symm x ⊗ₜ
        spaceCast k _ (congrArg (Y ∘ ·) (hd₂ ∅)).symm y))
    (S : Finset J₁) :
    (hU S).spaceUnion k (Y ∘ B.disc (e S))
      (spaceCast k _ (congrArg (Y ∘ ·) (hd₁ S)).symm
          (B₁.family k r (Y ∘ p) (fun j => castPairing (congrArg Y (hl j)) (congrArg Y (hr j))
            (π (f j))) S x) ⊗ₜ
        spaceCast k _ (congrArg (Y ∘ ·) (hd₂ S)).symm y) = B.family k r Y π (e S) z := by
  have hF := B.isStepFamily_family k r Y π
  have hF₁ := B₁.isStepFamily_family k r (Y ∘ p)
    fun j => castPairing (congrArg Y (hl j)) (congrArg Y (hr j)) (π (f j))
  induction S using Finset.induction_on with
  | empty => rw [hF₁.empty, LinearMap.id_apply, hz]
  | insert j S hj ih =>
    rw [hF₁.step_comp j hj rfl, hF.step_comp (f j) (hnot hj) (he S j), LinearMap.comp_apply,
      LinearMap.comp_apply, ← ih]
    exact (StageBand.map_comp_spaceUnion k r (B₁.nonempty_band j hj rfl).some
      (B.nonempty_band (f j) (hnot hj) (he S j)).some (B.spokes_ne (f j)) (B.mem_faces (f j))
      (B.exists_mem_word (f j)) (B.injective_disc _) (hU S) (hU (insert j S)) (hl j) (hr j)
      (hside j) (hd₁ S) (hd₂ S) (hd₁ _) (hd₂ _) Y (π (f j)) _ y).symm

include hnot he hside in
/-- **All bands beside a bystander that comes before.** -/
theorem family_spaceUnion_right
    (hU : ∀ S, IsDisjointUnion (B.closure (e S)) S₂ (B₁.closure S) i₂ i₁ (j₂ S) (j₁ S))
    (z : B.States k Y ∅) (x : B₁.States k (Y ∘ p) ∅)
    (hz : B.family k r Y π (e ∅) z = (hU ∅).spaceUnion k (Y ∘ B.disc (e ∅))
      (spaceCast k _ (congrArg (Y ∘ ·) (hd₂ ∅)).symm y ⊗ₜ
        spaceCast k _ (congrArg (Y ∘ ·) (hd₁ ∅)).symm x))
    (S : Finset J₁) :
    (hU S).spaceUnion k (Y ∘ B.disc (e S))
      (spaceCast k _ (congrArg (Y ∘ ·) (hd₂ S)).symm y ⊗ₜ
        spaceCast k _ (congrArg (Y ∘ ·) (hd₁ S)).symm
          (B₁.family k r (Y ∘ p) (fun j => castPairing (congrArg Y (hl j)) (congrArg Y (hr j))
            (π (f j))) S x)) = B.family k r Y π (e S) z :=
  ((hU S).spaceUnion_symm k _ _ _).symm.trans (B₁.family_spaceUnion k r B hnot he hl hr hside hd₁
    hd₂ Y π y (fun S => (hU S).symm) z x (hz.trans ((hU ∅).spaceUnion_symm k _ _ _).symm) S)

end BandStages

end TuraevViro.Excision
