/-
The functionals of bands through forward moves away from their spines.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorErasures
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReadsBands
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReduceMoves

/-!
# Bands through forward moves

When a decomposition reduces to another one by forward moves away from a spine, there are an
orientation, first sides and an identification of the fixed coloured graphs for the latter that
read the bands with spines in the given one.  The orientation is the old one on the spine and the
first sides of the discs are the old ones.

## Main results

* `exists_orientation_eraseVertex`: orientations and first sides fit for a vertex erasure.
* `ReducesTo.exists_readsBands`: the identification.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {A : Set F} {Γ : Set E}

open Classical in
/-- For the erasure of a vertex off a spine there are an orientation that is the old one on the
spine and first sides that are the old ones off the kept cells, with compatible ones below. -/
theorem exists_orientation_eraseVertex (he : M.IsVertexErasure M' ι d) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (hd : M.edge (M.rot d) ∉ Γ)
    (hA : M.face d ∈ A) (hA' : M.face (M.rot d) ∈ A) :
    ∃ (o₁ : Orientation M) (o' : Orientation M') (b : {b : F → D // ∀ f, M.face (b f) = f})
      (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}),
      (∀ x, M.edge x ∈ Γ → o.1 x = o₁.1 x) ∧ (∀ f, f ∉ A → base.1 f = b.1 f) ∧
        (∀ x, o'.1 x = o₁.1 (ι x)) ∧
        ∀ f, b.1 (M.face (ι (base'.1 f))) = ι (base'.1 f) := by
  set e := M.rot d
  have hef : M.flip e ≠ e := M.flip_ne e
  let f₁ : D → Bool := fun x => if x = e then !o.1 d else if x = M.flip e then o.1 d else o.1 x
  have hf₁ : ∀ x, f₁ (M.flip x) = !f₁ x := fun x => by
    by_cases h₁ : x = e
    · simp [f₁, h₁, hef]
    · by_cases h₂ : x = M.flip e
      · simp [f₁, h₂, hef, M.flip_flip]
      · have h₃ : M.flip x ≠ e := fun k => h₂ (by rw [← k, M.flip_flip])
        have h₄ : M.flip x ≠ M.flip e := fun k => h₁ (M.flip.injective k)
        simp [f₁, h₁, h₂, h₃, h₄, o.2]
  let o₁ : Orientation M := ⟨f₁, hf₁⟩
  have hde : d ≠ e := he.rot_ne.symm
  have hfde : M.flip d ≠ e := he.rot_ne_flip.symm
  have hfdfe : M.flip d ≠ M.flip e := fun k => hde (M.flip.injective k)
  have hval : f₁ (M.flip d) = !o.1 d := by simp [f₁, hfde, hfdfe, o.2]
  have hval' : f₁ (M.flip e) = o.1 d := by simp [f₁, hef]
  have hf₂ : ∀ x, f₁ (ι (M'.flip x)) = !f₁ (ι x) := fun x => by
    by_cases h₁ : ι x = M.flip d
    · rw [he.flip_apply_flip x h₁, h₁, hval, hval', Bool.not_not]
    · by_cases h₂ : ι x = M.flip e
      · rw [he.flip_apply_flip_rot x h₂, h₂, hval, hval']
      · rw [he.flip_apply x h₁ h₂, hf₁]
  have H : ∀ f', ∃ z, M'.face z = f' ∧
      (he.faceEquiv f' ∉ A → ι z = base.1 (he.faceEquiv f')) := fun f' => by
    by_cases hf : he.faceEquiv f' ∈ A
    · obtain ⟨z, hz⟩ := M'.face_surjective f'
      exact ⟨z, hz, fun k => absurd hf k⟩
    · obtain ⟨z, hz⟩ := he.exists_eq (y := base.1 (he.faceEquiv f'))
        (fun k => hf (by rw [← base.2 (he.faceEquiv f'), k]; exact hA))
        fun k => hf (by rw [← base.2 (he.faceEquiv f'), k]; exact hA')
      refine ⟨z, he.faceEquiv.injective ?_, fun _ => hz⟩
      rw [he.faceEquiv_face, hz, base.2]
  choose b' hb' hb'' using H
  refine ⟨o₁, ⟨fun x => f₁ (ι x), hf₂⟩, ⟨fun f => ι (b' (he.faceEquiv.symm f)), fun f => ?_⟩,
    ⟨b', hb'⟩, fun x hx => ?_, fun f hf => ?_, fun _ => rfl, fun f => ?_⟩
  · rw [← he.faceEquiv_face, hb', Equiv.apply_symm_apply]
  · have h₁ : x ≠ e := fun k => hd (k ▸ hx)
    have h₂ : x ≠ M.flip e := fun k => hd (by rwa [k, M.edge_flip_eq] at hx)
    simp [o₁, f₁, h₁, h₂]
  · show base.1 f = ι (b' (he.faceEquiv.symm f))
    rw [hb'' _ (by rwa [Equiv.apply_symm_apply]), Equiv.apply_symm_apply]
  · show ι (b' (he.faceEquiv.symm (M.face (ι (b' f))))) = ι (b' f)
    rw [← he.faceEquiv_face, hb', Equiv.symm_apply_apply]

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
/-- **Forward moves away from a spine identify fixed coloured graphs and read its bands.** -/
theorem ReducesTo.exists_readsBands {Φ : F → F'} {A' : Set F'} {Γ' : Set E'}
    (h : ReducesTo M A Γ M' ι Φ A' Γ')
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) (ψ : F' → F)
      (n : ℕ), ReadsBands k C M o base A Γ M' o' base' ι ψ n ∧
        (∀ f, Φ (ψ f) = f) ∧ (∀ f, f ∈ A' ↔ ψ f ∈ A) ∧
        (∀ x, M'.edge x ∈ Γ' → o'.1 x = o.1 (ι x)) ∧
        ∀ f, ψ f ∉ A → ι (base'.1 f) = base.1 (ψ f) := by
  induction h with
  | refl =>
    exact ⟨o, base, id, 0, ReadsBands.refl, fun _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  | @eraseEdge D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ _ _ M₁ M₂ ι₁ Φ₁ A₁ Γ₁ ι₂ d A₂ Γ₂ h₁ he hk ih =>
    obtain ⟨o₁, base₁, ψ₁, n₁, hR, hψ, hA₁, ho, hb⟩ := ih
    let b : F₁ → D₁ := Function.update (Function.update base₁.1 (M₁.face d) d)
      (M₁.face (M₁.flip d)) (M₁.flip d)
    have hbf : ∀ f, M₁.face (b f) = f := fun f => by
      by_cases e₂ : f = M₁.face (M₁.flip d)
      · simp [b, e₂]
      · by_cases e₁ : f = M₁.face d
        · simp [b, e₁, he.face_ne]
        · simp [b, e₁, e₂, base₁.2]
    have hface : M₁.face (M₁.flip d) ∈ A₁ := by
      have e : he.faceMap (M₁.face d) = he.faceMap (M₁.face (M₁.flip d)) :=
        (he.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
      exact (hk.mem_cells _).1 (e ▸ (hk.mem_cells _).2 hk.face_erased)
    have hb₁ : ∀ f, f ∉ A₁ → base₁.1 f = b f := fun f hf => by
      have e₁ : f ≠ M₁.face d := fun e => hf (e ▸ hk.face_erased)
      have e₂ : f ≠ M₁.face (M₁.flip d) := fun e => hf (e ▸ hface)
      simp [b, e₁, e₂]
    obtain ⟨b₂, hc⟩ := exists_eraseCompatible he o₁ hbf
      (by simp [b, he.face_ne]) (by simp [b])
    have hR₁ : ReadsBands k C M₁ o₁ base₁ A₁ Γ₁ M₁ o₁ ⟨b, hbf⟩ id id 0 := readsBands_rebase hb₁
    have hψ₂ : ∀ f, he.faceMap (M₁.face (ι₂ (b₂ f))) = f := fun f => hc.faceMap_face_base' f
    have hR₂ := readsBands_eraseEdge (k := k) (C := C) (base := ⟨b, hbf⟩)
      (base' := ⟨b₂, hc.2.2.2.2.1⟩) hc hk.edge_notMem hk.face_erased hface hψ₂
    have hA₂ : ∀ f, f ∈ A₂ ↔ M₁.face (ι₂ (b₂ f)) ∈ A₁ := fun f => by
      rw [← hk.mem_cells, hψ₂]
    refine ⟨restrictOrientation he o₁, ⟨b₂, hc.2.2.2.2.1⟩, ψ₁ ∘ fun f => M₁.face (ι₂ (b₂ f)),
      n₁ + (0 + 0), hR.trans hA₁ h₁.mem_spine
        (hR₁.trans (fun _ => Iff.rfl) (fun _ => Iff.rfl) hR₂),
      fun f => (congrArg he.faceMap (hψ _)).trans (hψ₂ f), fun f => (hA₂ f).trans (hA₁ _),
      fun x hx => ?_, fun f hf => ?_⟩
    · exact (hc.2.1 x).trans (ho _ ((hk.edge_mem_iff x).1 hx))
    · have hf₁ : M₁.face (ι₂ (b₂ f)) ∉ A₁ := fun k => hf ((hA₁ _).1 k)
      have hnew : ι₂ (b₂ f) ≠ (M₁.rot⁻¹ * M₁.flip) d := fun e => hf₁ (by
        rw [e, (M₁.face_eq_iff _ _).2 ⟨-1, by
          rw [zpow_neg_one, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩]
        exact hk.face_erased)
      have e := (hc.2.2.2.2.2 f).resolve_left hnew
      show ι₁ (ι₂ (b₂ f)) = base.1 (ψ₁ (M₁.face (ι₂ (b₂ f))))
      rw [← hb _ (fun k => hf k), hb₁ _ hf₁, e]
  | @eraseVertex D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ _ _ M₁ M₂ ι₁ Φ₁ A₁ Γ₁ ι₂ d A₂ Γ₂ h₁ he hk ih =>
    obtain ⟨o₁, base₁, ψ₁, n₁, hR, hψ, hA₁, ho, hb⟩ := ih
    obtain ⟨o₂, o', b, base', ho₂, hb₁, ho', hb'⟩ := exists_orientation_eraseVertex he o₁ base₁
      hk.edge_rot_notMem hk.face_mem hk.face_rot_mem
    have hRo : ReadsBands k C M₁ o₁ base₁ A₁ Γ₁ M₁ o₂ base₁ id id 0 := readsBands_reorient ho₂
    have hRb : ReadsBands k C M₁ o₂ base₁ A₁ Γ₁ M₁ o₂ b id id 0 := readsBands_rebase hb₁
    have hRv := readsBands_eraseVertex (k := k) (C := C) (A := A₁) (Γ := Γ₁) hdim he ho' hb'
      hk.edge_notMem hk.edge_rot_notMem
    have hψ₂ : ∀ f, he.faceEquiv.symm (M₁.face (ι₂ (base'.1 f))) = f := fun f =>
      (Equiv.symm_apply_eq _).2 (by rw [← he.faceEquiv_face, base'.2])
    have hA₂ : ∀ f, f ∈ A₂ ↔ M₁.face (ι₂ (base'.1 f)) ∈ A₁ := fun f => by
      rw [← hk.face_mem_iff, base'.2]
    refine ⟨o', base', ψ₁ ∘ fun f => M₁.face (ι₂ (base'.1 f)), n₁ + (0 + (0 + 1)),
      hR.trans hA₁ h₁.mem_spine (hRo.trans (fun _ => Iff.rfl) (fun _ => Iff.rfl)
        (hRb.trans (fun _ => Iff.rfl) (fun _ => Iff.rfl) hRv)),
      fun f => (congrArg he.faceEquiv.symm (hψ _)).trans (hψ₂ f),
      fun f => (hA₂ f).trans (hA₁ _), fun x hx => ?_, fun f hf => ?_⟩
    · have hx₁ := (hk.edge_mem_iff x).1 hx
      exact (ho' x).trans ((ho₂ _ hx₁).symm.trans (ho _ hx₁))
    · have hf₁ : M₁.face (ι₂ (base'.1 f)) ∉ A₁ := fun k => hf ((hA₁ _).1 k)
      show ι₁ (ι₂ (base'.1 f)) = base.1 (ψ₁ (M₁.face (ι₂ (base'.1 f))))
      rw [← hb _ (fun k => hf k), hb₁ _ hf₁, hb' f]

end ShortProofs.TuraevViroExtended
