/-
The first sides along chains of vertex erasures.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain

/-!
# First sides along a chain

A chain of vertex erasures keeps every first side, and the first side below is the one above.

## Main results

* `VertexChain.base_mem_range`, `VertexChain.base'_face_eq`: the statements.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'} {Z : F → Option (Center C)}
  {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- A chain keeps the first sides. -/
theorem VertexChain.base_mem_range (P : VertexChain k M o base Z M' o' base' Z' ι l T)
    (hb : ∀ f, M.face (base f) = f) (f : F) : base f ∈ Set.range ι := by
  induction P with
  | refl => exact ⟨_, rfl⟩
  | step h ho hbase hbase₁ hY P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ v ι l T
    obtain ⟨x, rfl⟩ : ∃ x, M.face (κ x) = f := by
      obtain ⟨f₁, hf₁⟩ := h.faceEquiv.surjective f
      obtain ⟨x, rfl⟩ := M₁.face_surjective f₁
      exact ⟨x, (h.faceEquiv_face x).symm.trans hf₁⟩
    obtain ⟨y, hy⟩ := ih hbase₁ (M₁.face x)
    refine ⟨y, ?_⟩
    rw [Function.comp_apply, hy, ← hbase, (h.face_eq_iff _ _).1 (hbase₁ (M₁.face x))]

/-- Below a first side is a first side. -/
theorem VertexChain.base'_face_eq (P : VertexChain k M o base Z M' o' base' Z' ι l T)
    (hb : ∀ f, M.face (base f) = f) {x : D'} (hx : base (M.face (ι x)) = ι x) :
    base' (M'.face x) = x := by
  refine P.injective k ((P.base_eq k hb _).symm.trans ?_)
  rw [(P.face_eq_iff k _ _).1 (P.face_base' k hb (M'.face x)), hx]

end ShortProofs.TuraevViroExtended

end
