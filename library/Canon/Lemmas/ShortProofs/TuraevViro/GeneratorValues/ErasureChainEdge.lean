/-
A chain of vertex erasures and the erasure of an edge in either order.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseSquareNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain

/-!
# A chain of vertex erasures and an edge

When a chain of vertex erasures keeps both ends of an edge between two ordinary cells, the edge
can be erased after the chain, and the contraction along it commutes with the bundlings.

## Main results

* `VertexChain.exists_edgeSquare`: the square.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' Dn Vn En Fn : Type t} [Finite D] [Finite D'] [Finite Dn]
  {M : CombinatorialMapB D V E F} {N : CombinatorialMapB Dn Vn En Fn}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {p : Orientation N} {o' : Orientation M'}
  {base : F → D} {c : Fn → Dn} {base' : F' → D'}
  {Z : F → Option (Center C)} {W : Fn → Option (Center C)} {Z' : F' → Option (Center C)}
  {κ : Dn → D} {l : List D} {A : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C N p c W}

/-- **A chain and an edge whose ends it keeps.** -/
theorem VertexChain.exists_edgeSquare (Q : VertexChain k M o base Z N p c W κ l A)
    (hc : EraseCompatible M M' ι d o o' base base') (hn : Z' (hc.1.faceMap (M.face d)) = none)
    (hZ : ∀ f, Z' (hc.1.faceMap f) = Z f) (hd : d ∈ Set.range κ)
    (hd' : M.flip d ∈ Set.range κ) :
    ∃ (Dm Vm Em Fm : Type t) (_ : Finite Dm) (N' : CombinatorialMapB Dm Vm Em Fm)
      (p' : Orientation N') (c' : Fm → Dm) (W' : Fm → Option (Center C)) (κ' : Dm → D')
      (ι' : Dm → Dn) (d' : Dn) (l' : List D')
      (A' : extendedSpace k C M' o' base' Z' →ₗ[k] extendedSpace k C N' p' c' W')
      (hc' : EraseCompatible N N' ι' d' p p' c c') (hn' : W' (hc'.1.faceMap (N.face d')) = none)
      (hW : ∀ f, W' (hc'.1.faceMap f) = W f),
      VertexChain k M' o' base' Z' N' p' c' W' κ' l' A' ∧ (∀ x, ι (κ' x) = κ (ι' x)) ∧
        κ d' = d ∧ l'.map ι = l ∧ ∀ z,
          A' (extendedEraseEdgeNet k hc hn
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ f))) z)) =
            extendedEraseEdgeNet k hc' hn'
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hW f))) (A z)) := by
  induction Q generalizing D' V' E' F' M' o' base' Z' with
  | refl =>
    exact ⟨_, _, _, _, ‹_›, M', o', base', Z', id, ι, d, [], LinearMap.id, hc, hn, hZ, .refl ..,
      fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  | step h ho hbase hbase₁ hY Q₁ ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ Dn Vn En Fn _ _ _ M M₁ N o o₁ p base base₁ c Z Z₁ W κ v κ₂ l A _
    obtain ⟨y, hy⟩ := hd
    obtain ⟨y', hy'⟩ := hd'
    have hm : isMerged M κ v (κ₂ y) = false := by
      rw [Bool.eq_false_iff, Ne, isMerged_eq_true_iff]
      rintro (e | e)
      · exact h.ne_left (κ₂ y') (by rw [← Function.comp_apply (f := κ), hy', ← hy,
          Function.comp_apply, e, M.flip_flip])
      · exact h.ne_right (κ₂ y') (by rw [← Function.comp_apply (f := κ), hy', ← hy,
          Function.comp_apply, e, M.flip_flip])
    obtain rfl : Z = fun f => Z' (hc.1.faceMap f) := funext fun f => (hZ f).symm
    obtain ⟨D₂, V₂, E₂, F₂, _, M₂, κ', ι₁, v', o₂, base₂, h', hc₁, hι', hsq, hv', hbase', hface⟩ :=
      exists_eraseCompatible_square h hc ho hbase hbase₁ hy hm
    let Z₂ : F₂ → Option (Center C) := fun f => Z' (M'.face (κ' (base₂ f)))
    have hZ₁ : ∀ f, Z₂ (hc₁.1.faceMap f) = Z₁ f := fun f => by
      rw [← hY]
      exact congrArg Z' (hface f).symm
    obtain rfl : Z₁ = fun f => Z₂ (hc₁.1.faceMap f) := funext fun f => (hZ₁ f).symm
    have hn₁ : Z₂ (hc₁.1.faceMap (M₁.face (κ₂ y))) = none := by
      refine (congrArg Z' (hface _).symm).trans ?_
      rw [(h.face_eq_iff _ _).1 (hbase₁ _), show κ (κ₂ y) = d from hy, hn]
    have hfl : κ₂ y' = M₁.flip (κ₂ y) := h.injective
      (hy'.trans (apply_flip_of_isMerged_eq_false h (show κ (κ₂ y) = d from hy) hm).symm)
    obtain ⟨Dp, Vp, Ep, Fp, _, N', p', c', W', κ₃, ι', d', l', A', hc', hn', hW, hA', hsq₂, hd₂,
        hl, heq⟩ := ih hc₁ hn₁ hZ₁ ⟨y, rfl⟩ ⟨y', hfl⟩
    refine ⟨Dp, Vp, Ep, Fp, ‹_›, N', p', c', W', κ' ∘ κ₃, ι', d', v' :: l'.map κ',
      A' ∘ₗ extendedEraseVertexNet k h' hι' hbase' hc₁.2.2.2.2.1 (fun _ => rfl), hc', hn', hW,
      .step h' hι' hbase' hc₁.2.2.2.2.1 (fun _ => rfl) hA',
      fun x => (hsq _).trans (congrArg κ (hsq₂ x)), ?_, ?_, fun z => ?_⟩
    · exact (congrArg κ hd₂).trans hy
    · rw [← hl, List.map_cons, hv', List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun x _ => hsq x)
    · refine Eq.trans (congrArg A' ?_) (heq (extendedEraseVertexNet k h ho hbase hbase₁ hY z))
      simp only [eqToHom_refl, extendedPrecomp_id, LinearMap.id_apply]
      exact extendedEraseEdgeNet_extendedEraseVertexNet h h' hc hc₁ ho hι' hsq hy hv' hm k hn hn₁
        hbase hbase₁ hbase' hY (fun _ => rfl) z

end ShortProofs.TuraevViroExtended
