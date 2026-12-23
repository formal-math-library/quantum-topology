/-
Chains of vertex erasures off a spine.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain

/-!
# Chains as moves inside bands

A chain of vertex erasures whose vertices are off a spine consists of moves inside the bands of
the spine.

## Main results

* `VertexChain.exists_bandMoves`: **the chain as moves inside bands.**
* `VertexChain.flip_apply`: the edges off the erased vertices are kept.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'} {Z : F → Option (Center C)}
  {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- An edge at none of the erased vertices is kept with its two ends. -/
theorem VertexChain.flip_apply (P : VertexChain k M o base Z M' o' base' Z' ι l T) {x : D'}
    (hx : ∀ v ∈ l, M.edge (ι x) ≠ M.edge v ∧ M.edge (ι x) ≠ M.edge (M.rot v)) :
    ι (M'.flip x) = M.flip (ι x) := by
  induction P with
  | refl => rfl
  | step h ho hbase hbase₁ hY P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ v ι l T
    obtain ⟨hv, hv'⟩ := hx v List.mem_cons_self
    have hfl : κ (M₁.flip (ι x)) = M.flip (κ (ι x)) := h.flip_apply _
      (fun e => hv (by rw [Function.comp_apply, e, M.edge_flip_eq]))
      fun e => hv' (by rw [Function.comp_apply, e, M.edge_flip_eq])
    have hedge : ∀ z, M₁.edge (ι x) = M₁.edge z → M.edge (κ (ι x)) = M.edge (κ z) := fun z e => by
      rcases (M₁.edge_eq_iff _ _).1 e with rfl | e'
      · rfl
      · rw [e', hfl, M.edge_flip_eq]
    refine (congrArg κ (ih fun u hu => ?_)).trans hfl
    obtain ⟨a, b⟩ := hx (κ u) (List.mem_cons_of_mem _ (List.mem_map_of_mem hu))
    exact ⟨fun e => a (hedge u e), fun e => b (by rw [← h.rot_apply]; exact hedge _ e)⟩

section Bands

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  {W : F → Option (Center C)}
  {W' : F' → Option (Center C)}
  {A : extendedSpace k C M o base W →ₗ[k] extendedSpace k C M' o' base' W'}

/-- **A chain off a spine as moves inside bands.** -/
theorem VertexChain.exists_bandMoves (P : VertexChain k M o base W M' o' base' W' ι l A)
    (hb : ∀ f, M.face (base f) = f) (Y : F → Option (Center C)) (hW : W = leftDualColours Y)
    (Γ : Set E) (hl : ∀ v ∈ l, M.edge v ∉ Γ ∧ M.edge (M.rot v) ∉ Γ) :
    ∃ (hb' : ∀ f, M'.face (base' f) = f) (Y' : F' → Option (Center C))
      (_ : W' = leftDualColours Y') (Γ' : Set E')
      (L : extendedSpace k C M o base (leftDualColours Y) →ₗ[k]
        extendedSpace k C M' o' base' (leftDualColours Y')),
      BandMoves k C M o ⟨base, hb⟩ Y Γ M' o' ⟨base', hb'⟩ Y' Γ' ι l.length L ∧
        ∀ (x : extendedSpace k C M o base (leftDualColours Y))
          (x₀ : extendedSpace k C M o base W), HEq x₀ x → HEq (A x₀) (L x) := by
  induction P with
  | refl M o base W =>
    subst hW
    exact ⟨hb, Y, rfl, Γ, LinearMap.id, .refl _ _ _ _ _, fun x x₀ e => e⟩
  | step h ho hbase hbase₁ hY P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' W W₁ W'
      κ v ι l T
    subst hW
    obtain rfl : W₁ = leftDualColours fun f => Y (M.face (κ (base₁ f))) :=
      funext fun f => (hY f).symm
    obtain ⟨hv, hv'⟩ := hl v List.mem_cons_self
    have hflip : ∀ x, M.edge (κ (M₁.flip x)) ∈ Γ ↔ M.edge (κ x) ∈ Γ := fun x => by
      by_cases e₁ : κ x = M.flip v
      · rw [h.flip_apply_flip x e₁, e₁, M.edge_flip_eq, M.edge_flip_eq]
        exact iff_of_false hv' hv
      by_cases e₂ : κ x = M.flip (M.rot v)
      · rw [h.flip_apply_flip_rot x e₂, e₂, M.edge_flip_eq, M.edge_flip_eq]
        exact iff_of_false hv hv'
      rw [h.flip_apply x e₁ e₂, M.edge_flip_eq]
    have hΓ₁ : ∀ x, M₁.edge x ∈ M₁.edge '' {x | M.edge (κ x) ∈ Γ} ↔ M.edge (κ x) ∈ Γ :=
      fun x => ⟨fun ⟨y, hy, e⟩ => by
        rcases (M₁.edge_eq_iff _ _).1 e with rfl | rfl
        exacts [hy, (hflip y).2 hy], fun hx => ⟨x, hx, rfl⟩⟩
    obtain ⟨hb', Y', eW, Γ', L, PL, hL⟩ := ih hbase₁ _ rfl (M₁.edge '' {x | M.edge (κ x) ∈ Γ})
      fun u hu => by
        rw [hΓ₁, hΓ₁, h.rot_apply]
        exact hl (κ u) (List.mem_cons_of_mem _ (List.mem_map_of_mem hu))
    have hE := BandMoves.eraseVertex (k := k) (base := ⟨base, hb⟩) (base' := ⟨base₁, hbase₁⟩)
      (Y := Y) (Y' := fun f => Y (M.face (κ (base₁ f)))) h ho hbase (fun _ => rfl) hv hv' hΓ₁
    refine ⟨hb', Y', eW, Γ', L ∘ₗ extendedEraseVertexNet k h ho hbase hbase₁ hY, ?_,
      fun x x₀ e => ?_⟩
    · have := hE.trans PL
      rw [Nat.add_comm, ← List.length_map (f := κ)] at this
      exact this
    · obtain rfl := eq_of_heq e
      exact hL _ _ HEq.rfl

end Bands

end ShortProofs.TuraevViroExtended

end
