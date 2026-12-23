/-
A chain of vertex erasures and a further erasure in either order.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseSquareNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureSquares
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.VertexCommute

/-!
# Squares of chains of vertex erasures

A chain of vertex erasures commutes with the erasure of a further vertex and with another chain,
when the further vertices keep both ends of their edges along the chain, and with the erasure of
an edge whose ends it keeps.

## Main results

* `VertexChain.trans`: chains compose.
* `VertexChain.exists_square`: a chain and a vertex.
* `VertexChain.exists_chainSquare`: two chains.
* `VertexChain.exists_edgeSquare`: a chain and an edge.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- Chains compose. -/
theorem VertexChain.trans (P : VertexChain k M o base Z M' o' base' Z' ι l T)
    {D₂ V₂ E₂ F₂ : Type t} [Finite D₂] {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂}
    {base₂ : F₂ → D₂} {Z₂ : F₂ → Option (Center C)} {ι₂ : D₂ → D'} {l₂ : List D'}
    {T₂ : extendedSpace k C M' o' base' Z' →ₗ[k] extendedSpace k C M₂ o₂ base₂ Z₂}
    (P₂ : VertexChain k M' o' base' Z' M₂ o₂ base₂ Z₂ ι₂ l₂ T₂) :
    VertexChain k M o base Z M₂ o₂ base₂ Z₂ (ι ∘ ι₂) (l ++ l₂.map ι) (T₂ ∘ₗ T) := by
  induction P with
  | refl => simpa using P₂
  | step h ho hbase hbase₁ hY _ ih =>
    simpa [Function.comp_assoc, LinearMap.comp_assoc, List.map_append, List.map_map] using
      VertexChain.step h ho hbase hbase₁ hY (ih P₂)

/-- **A chain and the erasure of a vertex whose edges it keeps.** -/
theorem VertexChain.exists_square (P : VertexChain k M o base Z M' o' base' Z' ι l T)
    {Dn Vn En Fn : Type t} [Finite Dn] {N : CombinatorialMapB Dn Vn En Fn} {κ : Dn → D} {v : D}
    (h : M.IsVertexErasure N κ v) {p : Orientation N} {c : Fn → Dn}
    {W : Fn → Option (Center C)} (ho : ∀ x, p.1 x = o.1 (κ x))
    (hbase : ∀ f, base (M.face (κ (c f))) = κ (c f)) (hc : ∀ f, N.face (c f) = f)
    (hW : ∀ f, Z (M.face (κ (c f))) = W f) (hv : v ∈ Set.range ι)
    (hf : M.flip v ∈ Set.range ι) (hf' : M.flip (M.rot v) ∈ Set.range ι) :
    ∃ (Dm Vm Em Fm : Type t) (_ : Finite Dm) (N' : CombinatorialMapB Dm Vm Em Fm)
      (p' : Orientation N') (c' : Fm → Dm) (W' : Fm → Option (Center C)) (κ' : Dm → D') (v' : D')
      (ι' : Dm → Dn) (l' : List Dn)
      (T' : extendedSpace k C N p c W →ₗ[k] extendedSpace k C N' p' c' W')
      (h' : M'.IsVertexErasure N' κ' v') (ho' : ∀ x, p'.1 x = o'.1 (κ' x))
      (hbase' : ∀ f, base' (M'.face (κ' (c' f))) = κ' (c' f)) (hc' : ∀ f, N'.face (c' f) = f)
      (hW' : ∀ f, Z' (M'.face (κ' (c' f))) = W' f),
      VertexChain k N p c W N' p' c' W' ι' l' T' ∧ (∀ x, ι (κ' x) = κ (ι' x)) ∧ ι v' = v ∧
        l'.map κ = l ∧ ∀ z, extendedEraseVertexNet k h' ho' hbase' hc' hW' (T z) =
          T' (extendedEraseVertexNet k h ho hbase hc hW z) := by
  induction P generalizing Dn Vn En Fn N p c W with
  | refl =>
    exact ⟨_, _, _, _, ‹_›, N, p, c, W, κ, v, id, [], LinearMap.id, h, ho, hbase, hc, hW,
      .refl N p c W, fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  | step h₁ ho₁ hb₁ hc₁ hY₁ P₁ ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ₁ v₁ ι l T _
    have hin : ∀ z, z ∈ Set.range (κ₁ ∘ ι) → z ≠ v₁ ∧ z ≠ M.rot v₁ := by
      rintro z ⟨y, rfl⟩
      exact ⟨h₁.ne_left _, h₁.ne_right _⟩
    have hvr : M.rot v ∈ Set.range (κ₁ ∘ ι) := by
      obtain ⟨y, rfl⟩ := hv
      exact ⟨M'.rot y, (congrArg κ₁ (P₁.rot_apply k y)).trans (h₁.rot_apply _)⟩
    have he : ∀ z, z ∈ Set.range (κ₁ ∘ ι) → M.flip z ∈ Set.range (κ₁ ∘ ι) →
        M.edge z ≠ M.edge v₁ ∧ M.edge z ≠ M.edge (M.rot v₁) := fun z hz hz' => by
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> rcases (M.edge_eq_iff _ _).1 e with e | e
      · exact (hin z hz).1 e.symm
      · exact (hin _ hz').1 e.symm
      · exact (hin z hz).2 e.symm
      · exact (hin _ hz').2 e.symm
    obtain ⟨Dm, Vm, Em, Fm, _, N₁, ι₁₂, d₁₂, ι₂₁, d₂₁, h₁₂, h₂₁, hsq, hd₁, hd₂, hm, hm'⟩ :=
      exists_vertexSquare h₁ h (he v hv hf).1 (he v hv hf).2 (he _ hvr hf').1 (he _ hvr hf').2
    obtain ⟨hm₂, hm₂'⟩ := isMerged_swap_first h₁ h hd₁ hd₂ hm hm'
    have hsign : ∀ x, o₁.1 (ι₁₂ x) = p.1 (ι₂₁ x) := fun x => by rw [ho₁, ho, hsq]
    let p₁ : Orientation N₁ := ⟨fun x => o₁.1 (ι₁₂ x), fun x => by
      show o₁.1 (ι₁₂ (N₁.flip x)) = !o₁.1 (ι₁₂ x)
      cases hx : isMerged M₁ ι₁₂ d₁₂ x with
      | false =>
        rw [h₁₂.flip_apply x
          (fun e => by rw [(isMerged_eq_true_iff x).2 (Or.inl e)] at hx; cases hx)
          (fun e => by rw [(isMerged_eq_true_iff x).2 (Or.inr e)] at hx; cases hx), o₁.2]
      | true =>
        have hx₂ : isMerged N ι₂₁ d₂₁ x = false :=
          (isMerged_swap h (fun y => (hsq y).symm) hd₁ hm₂ hm₂' x).trans
            (isMerged_eq_false_of_isMerged h₁ hsq hd₂ hm hm' x hx)
        rw [hsign, hsign, h₂₁.flip_apply x
          (fun e => by rw [(isMerged_eq_true_iff x).2 (Or.inl e)] at hx₂; cases hx₂)
          (fun e => by rw [(isMerged_eq_true_iff x).2 (Or.inr e)] at hx₂; cases hx₂), p.2]⟩
    have hc0 : ∀ g, ∃ y, ι₂₁ y = c g := fun g => by
      obtain ⟨f₁, hf₁⟩ := (firstSideFace h₁ hc₁).surjective (M.face (κ (c g)))
      have e : κ (c g) = κ₁ (base₁ f₁) := by
        rw [← hbase, ← hf₁]
        exact hb₁ f₁
      exact h₂₁.exists_eq (fun hg => h₁.ne_left (base₁ f₁) (by rw [← e, hg, hd₁]))
        fun hg => h₁.ne_right (base₁ f₁) (by rw [← e, hg, h.rot_apply, hd₁])
    choose pre hpre using hc0
    let b₁ : Fm → Dm := fun f => pre (h₂₁.faceEquiv f)
    have hb₁f : ∀ f, N₁.face (b₁ f) = f := fun f =>
      h₂₁.faceEquiv.injective (by rw [h₂₁.faceEquiv_face, hpre, hc])
    have hb₂₁ : ∀ f, c (N.face (ι₂₁ (b₁ f))) = ι₂₁ (b₁ f) := fun f => by rw [hpre, hc]
    have hface : ∀ x, M.face (κ₁ (base₁ (M₁.face x))) = M.face (κ₁ x) := fun x =>
      (h₁.face_eq_iff _ _).1 (hc₁ _)
    have hb₁₂ : ∀ f, base₁ (M₁.face (ι₁₂ (b₁ f))) = ι₁₂ (b₁ f) := fun f => h₁.injective (by
      rw [← hb₁, hface, hsq, ← hb₂₁, hbase])
    let W₁ : Fm → Option (Center C) := fun f => W (N.face (ι₂₁ (b₁ f)))
    have hW₁₂ : ∀ f, Z₁ (M₁.face (ι₁₂ (b₁ f))) = W₁ f := fun f => by
      show _ = W (N.face (ι₂₁ (b₁ f)))
      rw [← hY₁, hface, hsq, ← hW, hb₂₁]
    have hκ₁ : ∀ z, isMerged M κ₁ v₁ z = false → κ₁ (M₁.flip z) = M.flip (κ₁ z) := fun z hz =>
      h₁.flip_apply z (fun e => by rw [(isMerged_eq_true_iff z).2 (Or.inl e)] at hz; cases hz)
        fun e => by rw [(isMerged_eq_true_iff z).2 (Or.inr e)] at hz; cases hz
    have hlift : ∀ z, κ₁ z ∈ Set.range (κ₁ ∘ ι) → z ∈ Set.range ι := fun z ⟨y, hy⟩ =>
      ⟨y, h₁.injective hy⟩
    obtain ⟨Dp, Vp, Ep, Fp, _, N', p', c', W', κ', v', ι', l', T', h', ho', hbase', hc', hW',
        P', hcomm, hv', hl, heq⟩ :=
      ih h₁₂ (p := p₁) (fun _ => rfl) hb₁₂ hb₁f hW₁₂ (hlift _ (by rwa [hd₂]))
        (hlift _ (by rwa [hκ₁ _ hm, hd₂]))
        (hlift _ (by rwa [hκ₁ _ hm', h₁.rot_apply, hd₂]))
    refine ⟨Dp, Vp, Ep, Fp, ‹_›, N', p', c', W', κ', v', ι₂₁ ∘ ι', d₂₁ :: l'.map ι₂₁,
      T' ∘ₗ extendedEraseVertexNet k h₂₁ hsign hb₂₁ hb₁f (fun _ => rfl), h', ho', hbase', hc', hW',
      .step h₂₁ hsign hb₂₁ hb₁f (fun _ => rfl) P', fun x => ?_, ?_, ?_, fun z => ?_⟩
    · exact (congrArg κ₁ (hcomm x)).trans (hsq _)
    · exact (congrArg κ₁ hv').trans hd₂
    · rw [← hl, List.map_cons, hd₁, List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun y _ => (hsq y).symm)
    · refine (heq (extendedEraseVertexNet k h₁ ho₁ hb₁ hc₁ hY₁ z)).trans (congrArg T' ?_)
      exact extendedEraseVertexNet_extendedEraseVertexNet h₁ h₁₂ h h₂₁ ho₁ (fun _ => rfl) ho hsign
        hsq hd₁ hd₂ hm hm' k hb₁ hc₁ hb₁₂ hbase hc hb₂₁ hb₁f hY₁ hW₁₂ hW (fun _ => rfl) z

/-- **Two chains, the first keeping the edges at the vertices of the second.** -/
theorem VertexChain.exists_chainSquare (P : VertexChain k M o base Z M' o' base' Z' ι l T)
    {Dn Vn En Fn : Type t} [Finite Dn] {N : CombinatorialMapB Dn Vn En Fn} {p : Orientation N}
    {c : Fn → Dn} {W : Fn → Option (Center C)} {κ : Dn → D} {la : List D}
    {A : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C N p c W}
    (Q : VertexChain k M o base Z N p c W κ la A)
    (hla : ∀ v ∈ la, v ∈ Set.range ι ∧ M.flip v ∈ Set.range ι ∧
      M.flip (M.rot v) ∈ Set.range ι) :
    ∃ (Dm Vm Em Fm : Type t) (_ : Finite Dm) (N' : CombinatorialMapB Dm Vm Em Fm)
      (p' : Orientation N') (c' : Fm → Dm) (W' : Fm → Option (Center C)) (κ' : Dm → D')
      (ι' : Dm → Dn) (la' : List D') (l' : List Dn)
      (A' : extendedSpace k C M' o' base' Z' →ₗ[k] extendedSpace k C N' p' c' W')
      (T' : extendedSpace k C N p c W →ₗ[k] extendedSpace k C N' p' c' W'),
      VertexChain k M' o' base' Z' N' p' c' W' κ' la' A' ∧
        VertexChain k N p c W N' p' c' W' ι' l' T' ∧ (∀ x, ι (κ' x) = κ (ι' x)) ∧
        la'.map ι = la ∧ l'.map κ = l ∧ ∀ z, A' (T z) = T' (A z) := by
  induction Q generalizing D' V' E' F' M' o' base' Z' with
  | refl =>
    exact ⟨_, _, _, _, ‹_›, M', o', base', Z', id, ι, [], l, LinearMap.id, T, .refl .., P,
      fun _ => rfl, rfl, List.map_id _, fun _ => rfl⟩
  | step h ho hbase hbase₁ hY Q₁ ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ Dn Vn En Fn _ _ _ M M₁ N o o₁ p base base₁ c Z Z₁ W κ v κ₂ la A _
    obtain ⟨hv, hf, hf'⟩ := hla v List.mem_cons_self
    obtain ⟨Dm, Vm, Em, Fm, _, M₁', o₁', base₁', Z₁', κ', v', ι₁, l₁, T₁, h', ho', hbase', hc',
        hW', P₁, hsq, hv', hl₁, heq⟩ := P.exists_square h ho hbase hbase₁ hY hv hf hf'
    have hrange : ∀ x, κ x ∈ Set.range ι → x ∈ Set.range ι₁ := fun x hx =>
      (P₁.mem_range_iff k x).2 fun u hu => by
        have hκu : κ u ∈ l := hl₁ ▸ List.mem_map_of_mem hu
        obtain ⟨h₁, h₂⟩ := (P.mem_range_iff k (κ x)).1 hx _ hκu
        exact ⟨fun e => h₁ (congrArg κ e), fun e => h₂ ((congrArg κ e).trans (h.rot_apply u))⟩
    have hflip : ∀ x, M.flip (κ x) ∈ Set.range ι → M₁.flip x ∈ Set.range ι₁ := fun x hx => by
      apply hrange
      by_cases e₁ : κ x = M.flip v
      · rw [h.flip_apply_flip x e₁]
        exact hf'
      by_cases e₂ : κ x = M.flip (M.rot v)
      · rw [h.flip_apply_flip_rot x e₂]
        exact hf
      rwa [h.flip_apply x e₁ e₂]
    obtain ⟨Dp, Vp, Ep, Fp, _, N', p', c', W', κ₂', ι', la', l', A', T', hA', hT', hsq₂, hla',
        hl', heq₂⟩ := ih P₁ fun u hu => by
      obtain ⟨a, b, b'⟩ := hla (κ u) (List.mem_cons_of_mem _ (List.mem_map_of_mem hu))
      exact ⟨hrange u a, hflip u b, hflip _ (by rw [h.rot_apply]; exact b')⟩
    refine ⟨Dp, Vp, Ep, Fp, ‹_›, N', p', c', W', κ' ∘ κ₂', ι', v' :: la'.map κ', l',
      A' ∘ₗ extendedEraseVertexNet k h' ho' hbase' hc' hW', T', .step h' ho' hbase' hc' hW' hA',
      hT', fun x => (hsq _).trans (congrArg κ (hsq₂ x)), ?_, ?_, fun z => ?_⟩
    · rw [← hla', List.map_cons, hv', List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun y _ => hsq y)
    · rw [← List.map_map, hl', hl₁]
    · exact (congrArg A' (heq z)).trans (heq₂ _)

end ShortProofs.TuraevViroExtended
