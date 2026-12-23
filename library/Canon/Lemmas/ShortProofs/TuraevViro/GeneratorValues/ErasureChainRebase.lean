/-
First sides through chains of vertex erasures.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseRebase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# First sides and chains of vertex erasures

Two changes of first sides make one, and other first sides that are kept along a chain of vertex
erasures give a chain that commutes with the change.

## Main results

* `extendedRebase_trans`: two changes.
* `VertexChain.exists_rebase`: other first sides through a chain.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}

/-- Two changes of first sides are one. -/
theorem extendedRebase_trans {base₂ base₃ : F → D} (h : ∀ f, M.face (base f) = M.face (base₂ f))
    (hY : ∀ f, Z f ≠ none → base f = base₂ f) (h' : ∀ f, M.face (base₂ f) = M.face (base₃ f))
    (hY' : ∀ f, Z f ≠ none → base₂ f = base₃ f) (x : extendedSpace k C M o base Z) :
    extendedRebase k o h' hY' (extendedRebase k o h hY x) =
      extendedRebase k o (fun f => (h f).trans (h' f))
        (fun f hf => (hY f hf).trans (hY' f hf)) x := by
  suffices key : (extendedRebase k o h' hY').toLinearMap ∘ₗ (extendedRebase k o h hY).toLinearMap =
      (extendedRebase k o (fun f => (h f).trans (h' f))
        (fun f hf => (hY f hf).trans (hY' f hf))).toLinearMap from LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedRebase_mk]
  refine congrArg _ (funext fun f => ?_)
  have key : ∀ (y : Option (Center C)) {a b c : D} (p : M.face a = M.face b)
      (q : M.face b = M.face c) (hp : y ≠ none → a = b) (hq : y ≠ none → b = c)
      (φ : discSource y ⟶ listObj (leg M o X) (walk M a)),
      discTurn M (leg M o X) q y hq (discTurn M (leg M o X) p y hp φ) =
        discTurn M (leg M o X) (p.trans q) y (fun hy => (hp hy).trans (hq hy)) φ := by
    intro y a b c p q hp hq φ
    cases y with
    | none => exact turnWalk_trans _ p q φ
    | some y =>
      cases hp (Option.some_ne_none y)
      cases hq (Option.some_ne_none y)
      simp [discTurn]
  exact key _ _ _ _ _ _

/-- **Other first sides that a chain keeps give a chain that commutes with the change.** -/
theorem VertexChain.exists_rebase
    {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
    (P : VertexChain k M o base Z M' o' base' Z' ι l T) {c : F → D} (hc : ∀ f, M.face (c f) = f)
    (h : ∀ f, M.face (base f) = M.face (c f)) (hY : ∀ f, Z f ≠ none → base f = c f)
    (hk : ∀ f, c f ∈ Set.range ι) :
    ∃ (c' : F' → D') (T' : extendedSpace k C M o c Z →ₗ[k] extendedSpace k C M' o' c' Z')
      (h' : ∀ f, M'.face (base' f) = M'.face (c' f))
      (hY' : ∀ f, Z' f ≠ none → base' f = c' f),
      VertexChain k M o c Z M' o' c' Z' ι l T' ∧ ∀ x, extendedRebase k o' h' hY' (T x) =
        T' (extendedRebase k o h hY x) := by
  induction P with
  | refl => exact ⟨c, LinearMap.id, h, hY, .refl .., fun _ => rfl⟩
  | step he ho hb hb₁ hW P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ v ι l T
    have hex : ∀ f₁, ∃ y, κ y = c (M.face (κ (base₁ f₁))) := fun f₁ => by
      obtain ⟨z, hz⟩ := hk (M.face (κ (base₁ f₁)))
      exact ⟨ι z, hz⟩
    choose c₁ hc₁ using hex
    have hc₁f : ∀ f, M₁.face (c₁ f) = f := fun f => by
      rw [← hb₁ f, he.face_eq_iff, hc₁, hc, hb₁]
    have hb₂ : ∀ f, c (M.face (κ (c₁ f))) = κ (c₁ f) := fun f => by rw [hc₁, hc]
    have hW₂ : ∀ f, Z (M.face (κ (c₁ f))) = Z₁ f := fun f => by rw [hc₁, hc, hW]
    have h₁ : ∀ f, M₁.face (base₁ f) = M₁.face (c₁ f) := fun f => (hb₁ f).trans (hc₁f f).symm
    have hY₁ : ∀ f, Z₁ f ≠ none → base₁ f = c₁ f := fun f hf => he.injective (by
      rw [hc₁, ← hY _ (by rw [hW]; exact hf), hb])
    have hk₁ : ∀ f, c₁ f ∈ Set.range ι := fun f => by
      obtain ⟨z, hz⟩ := hk (M.face (κ (base₁ f)))
      exact ⟨z, he.injective (hz.trans (hc₁ f).symm)⟩
    obtain ⟨c', T', h', hY', P', heq⟩ := ih hc₁f h₁ hY₁ hk₁
    refine ⟨c', T' ∘ₗ extendedEraseVertexNet k he ho hb₂ hc₁f hW₂, h', hY',
      .step he ho hb₂ hc₁f hW₂ P', fun x => (heq _).trans (congrArg T' ?_)⟩
    exact (extendedEraseVertexNet_extendedRebase he ho k hb hb₁ hb₂ hc₁f hW hW₂ h hY h₁ hY₁ x).symm

end ShortProofs.TuraevViroExtended
