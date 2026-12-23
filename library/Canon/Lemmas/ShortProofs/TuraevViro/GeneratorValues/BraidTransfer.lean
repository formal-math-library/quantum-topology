/-
The two evaluations of the arcs of the braiding on subdivided paths.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidPaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainEdge
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainExists
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainRebase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainSquare

/-!
# The braiding on subdivided arcs

Let the edges of a decomposition be those of three circles and the three arcs of the braiding,
subdivided.  After the paths of two of the arcs have become single edges, either of these edges
may be erased, and chains of vertex erasures then lead to two tree spheres.  On every string net
the two evaluations differ by the braiding of the colours of the right and the left circle.

## Main results

* `VertexChain.exists_vertexChain_rest`: the vertices left after a chain form a chain.
* `IsBraidMap.exists_root_zero`: the first side of one of the tree spheres.
* `IsBraidPaths.exists_evaluations`: the two evaluations.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

section Rest

variable [RightRigidCategory C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- **The rest of the vertices after a chain.**  When the vertices in `lr` are kept and read along
paths from the darts in `S`, which are kept, they can be erased after the chain. -/
theorem VertexChain.exists_vertexChain_rest (P : VertexChain k M o base Z M' o' base' Z' ι l T)
    (hb : ∀ f, M.face (base f) = f) {S : List D} (hbS : ∀ f, base f ∈ S) {lr : List D}
    (hS : ∀ x, x ∈ S → ∀ v ∈ l ++ lr, x ≠ v ∧ x ≠ M.rot v)
    (hv : ∀ v ∈ lr, M.rot (M.rot v) = v ∧ M.rot v ≠ v ∧ o.1 (M.rot v) = !o.1 v)
    (hnd : (lr.map M.vert).Nodup) (hkept : ∀ v ∈ lr, v ∈ Set.range ι)
    (hpath : ∀ (a : List D) (v : D) (b : List D), lr = a ++ v :: b →
      M.flip v ∈ S ∨ ∃ w ∈ a, M.flip v = M.rot w) :
    ∃ (Dn Vn En Fn : Type t) (_ : Finite Dn) (N : CombinatorialMapB Dn Vn En Fn)
      (p : Orientation N) (c : Fn → Dn) (W : Fn → Option (Center C)) (κ : Dn → D') (lr' : List D')
      (R : extendedSpace k C M' o' base' Z' →ₗ[k] extendedSpace k C N p c W),
      VertexChain k M' o' base' Z' N p c W κ lr' R ∧ lr'.map ι = lr := by
  obtain ⟨l', rfl⟩ : ∃ l' : List D', l'.map ι = lr := by
    refine ⟨lr.attach.map fun v => (hkept v.1 v.2).choose, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← lr.attach_map_subtype_val]
    exact List.map_congr_left fun v _ => (hkept v.1 v.2).choose_spec
  have hSι : ∀ x ∈ S, x ∈ Set.range ι := fun x hx => (P.mem_range_iff k x).2 fun v hv' =>
    hS x hx v (List.mem_append_left _ hv')
  have hSne : ∀ x ∈ S, ∀ v ∈ l', x ≠ ι v ∧ x ≠ ι (M'.rot v) := fun x hx v hv' => by
    rw [P.rot_apply]
    exact hS x hx _ (List.mem_append_right _ (List.mem_map_of_mem hv'))
  have hι := VertexChain.injective k P
  obtain ⟨Dn, Vn, En, Fn, _, N, p, c, W, κ, R, hR⟩ := exists_vertexChain k M' o' base'
    (P.face_base' k hb) Z' l' (fun v hv' => by
      obtain ⟨a₁, a₂, a₃⟩ := hv (ι v) (List.mem_map_of_mem hv')
      refine ⟨hι ?_, fun e => a₂ ?_, ?_⟩
      · rw [P.rot_apply, P.rot_apply, a₁]
      · rw [← P.rot_apply, e]
      · rw [P.orientation_eq, P.orientation_eq, P.rot_apply, a₃])
    ((List.nodup_map_iff_inj_on (List.Nodup.of_map ι (List.Nodup.of_map M.vert hnd))).2
      fun v hv' v' hv'' e => hι (List.inj_on_of_nodup_map hnd (List.mem_map_of_mem hv')
        (List.mem_map_of_mem hv'') ((P.vert_eq_iff k _ _).1 e)))
    (fun f v hv' => by
      obtain ⟨h₁, h₂⟩ := hSne _ (hbS (M.face (ι (base' f)))) v hv'
      rw [P.base_eq k hb f] at h₁ h₂
      exact ⟨fun e => h₁ (congrArg ι e), fun e => h₂ (congrArg ι e)⟩)
    fun a v b hab => by
      have hl : l'.map ι = a.map ι ++ ι v :: b.map ι := by
        rw [hab, List.map_append, List.map_cons]
      rcases hpath _ _ _ hl with hS' | ⟨w, hw, e⟩
      · left
        intro w hw
        have hfl := P.flip_apply_of_mem k (hSι _ hS')
        obtain ⟨h₁, h₂⟩ := hSne _ hS' w hw
        rw [← hfl] at h₁ h₂
        exact ⟨fun e => h₁ (congrArg ι e), fun e => h₂ (congrArg ι e)⟩
      · obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
        rw [← P.rot_apply k] at e
        exact Or.inr ⟨w, hw', hι ((P.flip_apply_of_mem k ⟨_, e.symm⟩).trans e)⟩
  exact ⟨Dn, Vn, En, Fn, ‹_›, N, p, c, W, κ, l', R, hR, rfl⟩

end Rest

section Root

omit [Preadditive C] [Linear k C]

variable {D V E F D₁ V₁ E₁ F₁ : Type t} [Finite D] [Finite D₁] {M : CombinatorialMapB D V E F}
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o : Orientation M} {o₁ : Orientation M₁}
  {baseB : F → D} {base₁ : F₁ → D₁} {Y₁ : F₁ → Option (Center C)} {p e₀ e₁ e₂ l r : D}

/-- After `e₀` is erased the merged cell may start at `e₂`. -/
theorem IsBraidMap.exists_root_zero (h : IsBraidMap M p e₀ e₁ e₂ l r)
    (hc : EraseCompatible M M₁ ι₁ e₀ o o₁ baseB base₁)
    (hn : Y₁ (hc.1.faceMap (M.face e₀)) = none) :
    ∃ base₁' : F₁ → D₁, (∀ f, M₁.face (base₁' f) = f) ∧
      (∀ f, Y₁ f ≠ none → base₁ f = base₁' f) ∧
      ι₁ (base₁' (hc.1.faceMap (M.face e₀))) = e₂ := by
  classical
  have hN := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hN
  obtain ⟨s1, s2, -⟩ := h.steps
  have hface : ∀ x, M.face ((M.rot⁻¹ * M.flip) x) = M.face x := fun x =>
    ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
  obtain ⟨z, hz⟩ := hc.1.exists_eq (y := e₂) (by grind) (by grind)
  have hf : M.face e₂ = M.face (M.flip e₀) := by rw [← s2, hface, ← s1, hface]
  refine ⟨Function.update base₁ (hc.1.faceMap (M.face e₀)) z, fun f => ?_, fun f hne =>
    (Function.update_of_ne (fun e => hne (by rw [e, hn])) _ _).symm, by
      rw [Function.update_self, hz]⟩
  by_cases e : f = hc.1.faceMap (M.face e₀)
  · rw [e, Function.update_self]
    exact (hc.1.faceMap_face z).symm.trans ((congrArg (fun x => hc.1.faceMap (M.face x)) hz).trans
      ((congrArg hc.1.faceMap hf).trans hc.faceMap_face_flip))
  · rw [Function.update_of_ne e]
    exact hc.2.2.2.2.1 f

end Root

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  {D V E F D₀ V₀ E₀ F₀ D₂ V₂ E₂ F₂ Dn₀ Vn₀ En₀ Fn₀ Dn₂ Vn₂ En₂ Fn₂ : Type t}
  [Finite D] [Finite D₀] [Finite D₂] [Finite Dn₀] [Finite Dn₂]
  {M : CombinatorialMapB D V E F} {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {N₀ : CombinatorialMapB Dn₀ Vn₀ En₀ Fn₀}
  {N₂ : CombinatorialMapB Dn₂ Vn₂ En₂ Fn₂}
  {o : Orientation M} {o₀ : Orientation M₀} {o₂ : Orientation M₂} {p₀ : Orientation N₀}
  {p₂ : Orientation N₂} {base : F → D} {b₀ bB : F₀ → D₀} {b₂ : F₂ → D₂} {a₀ : Fn₀ → Dn₀}
  {a₂ : Fn₂ → Dn₂} {Z : F → Option (Center C)} {Z₀ : F₀ → Option (Center C)}
  {Z₂ : F₂ → Option (Center C)} {W₀ : Fn₀ → Option (Center C)} {W₂ : Fn₂ → Option (Center C)}
  {ι₀ : D₀ → D} {ι₂ : D₂ → D} {κ₀ : Dn₀ → D₀} {κ₂ : Dn₂ → D₂} {d₀ : D₀} {d₂ : D₂}
  {l₀ l₂ lr : List D}
  {T₀ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M₀ o₀ b₀ Z₀}
  {T₂ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M₂ o₂ b₂ Z₂}
  {u e₀ e₁ e₂ u' l c₁ l' r c₂ c₀ r' : D}

/-- **The two evaluations of subdivided arcs.**  After the chain at the path of `e₂` that edge is
erased, after the chain at the path of `e₀` that one.  Chains then lead to two tree spheres with
the blocks `S ⊗ (B ⊗ A)` and `B ⊗ (S ⊗ A)`, and the evaluations differ by `β_ B S`. -/
theorem IsBraidPaths.exists_evaluations
    (h : IsBraidPaths M u e₀ e₁ e₂ u' l c₁ l' r c₂ c₀ r') (hb : ∀ f, M.face (base f) = f)
    (hbS : ∀ f, base f ∈ [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'])
    (hS : ∀ x, x ∈ [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] ↔
      ∀ v ∈ l₀ ++ l₂ ++ lr, x ≠ v ∧ x ≠ M.rot v)
    (hsep : ∀ v ∈ l₀, ∀ w ∈ l₂, ∀ x ∈ [v, M.flip v, M.flip (M.rot v)], x ≠ w ∧ x ≠ M.rot w)
    (hv : ∀ v ∈ lr, M.rot (M.rot v) = v ∧ M.rot v ≠ v ∧ o.1 (M.rot v) = !o.1 v)
    (hnd : (lr.map M.vert).Nodup)
    (hdisj : ∀ v ∈ lr, ∀ w ∈ l₀ ++ l₂, v ≠ w ∧ v ≠ M.rot w)
    (hpath : ∀ (a : List D) (v : D) (b : List D), lr = a ++ v :: b →
      M.flip v ∈ [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] ∨ ∃ w ∈ a, M.flip v = M.rot w)
    (P₂ : VertexChain k M o base Z M₂ o₂ b₂ Z₂ ι₂ l₂ T₂) (hd₂ : ι₂ d₂ = c₂)
    (hd₂' : ι₂ (M₂.flip d₂) = e₂) (hc₂ : EraseCompatible M₂ N₂ κ₂ d₂ o₂ p₂ b₂ a₂)
    (hn₂ : W₂ (hc₂.1.faceMap (M₂.face d₂)) = none) (hW₂ : ∀ f, W₂ (hc₂.1.faceMap f) = Z₂ f)
    (P₀ : VertexChain k M o base Z M₀ o₀ b₀ Z₀ ι₀ l₀ T₀) (hd₀ : ι₀ d₀ = e₀)
    (hd₀' : ι₀ (M₀.flip d₀) = c₀) (hB : ∀ f, M₀.face (b₀ f) = M₀.face (bB f))
    (hBY : ∀ f, Z₀ f ≠ none → b₀ f = bB f)
    (hoff : ∀ f, f ≠ M₀.face d₀ → f ≠ M₀.face (M₀.flip d₀) → b₀ f = bB f)
    (hBS : ∀ f, ι₀ (bB f) ∈ [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'])
    (hc₀ : EraseCompatible M₀ N₀ κ₀ d₀ o₀ p₀ bB a₀)
    (hn₀ : W₀ (hc₀.1.faceMap (M₀.face d₀)) = none) (hW₀ : ∀ f, W₀ (hc₀.1.faceMap f) = Z₀ f) :
    ∃ (R₂ X₂ Y₂ J₂ : Type t) (_ : Finite R₂) (K₂ : CombinatorialMapB R₂ X₂ Y₂ J₂)
      (s₂ : Orientation K₂) (g₂ : J₂ → R₂) (U₂ : J₂ → Option (Center C)) (μ₂ : R₂ → Dn₂)
      (m₂ : List Dn₂)
      (A₂ : extendedSpace k C N₂ p₂ a₂ W₂ →ₗ[k] extendedSpace k C K₂ s₂ g₂ U₂)
      (f₂ : J₂) (h₂ : IsTreeSphere K₂ g₂ U₂ f₂ (spike (leaf nil) (spike (leaf nil) (leaf nil))))
      (R₀ X₀ Y₀ J₀ : Type t) (_ : Finite R₀) (K₀ : CombinatorialMapB R₀ X₀ Y₀ J₀)
      (s₀ : Orientation K₀) (g₀ g₀' : J₀ → R₀) (U₀ : J₀ → Option (Center C)) (μ₀ : R₀ → Dn₀)
      (m₀ : List Dn₀)
      (A₀ : extendedSpace k C N₀ p₀ a₀ W₀ →ₗ[k] extendedSpace k C K₀ s₀ g₀ U₀)
      (hg₀ : ∀ f, K₀.face (g₀ f) = K₀.face (g₀' f)) (hgY : ∀ f, U₀ f ≠ none → g₀ f = g₀' f)
      (f₀ : J₀) (h₀ : IsTreeSphere K₀ g₀' U₀ f₀ (spike (leaf nil) (spike (leaf nil) (leaf nil)))),
      VertexChain k N₂ p₂ a₂ W₂ K₂ s₂ g₂ U₂ μ₂ m₂ A₂ ∧
      m₂.map (ι₂ ∘ κ₂) = l₀ ++ lr ∧ ι₂ (κ₂ (μ₂ (g₂ f₂))) = e₁ ∧
      VertexChain k N₀ p₀ a₀ W₀ K₀ s₀ g₀ U₀ μ₀ m₀ A₀ ∧
      m₀.map (ι₀ ∘ κ₀) = l₂ ++ lr ∧ ι₀ (κ₀ (μ₀ (g₀' f₀))) = e₂ ∧
      let B := treeColour (Z (M.face r')) ⊗ 𝟙_ (Center C)
      let S := treeColour (Z (M.face l')) ⊗ 𝟙_ (Center C)
      let A := treeColour (Z (M.face u')) ⊗ 𝟙_ (Center C)
      ∃ (q₀ : treeBlock K₀ g₀' U₀ f₀ (spike (leaf nil) (spike (leaf nil) (leaf nil))) = B ⊗ (S ⊗ A))
        (q₂ : S ⊗ (B ⊗ A) =
          treeBlock K₂ g₂ U₂ f₂ (spike (leaf nil) (spike (leaf nil) (leaf nil)))),
        ∀ x : extendedSpace k C M o base Z,
          evalTree k s₂ h₂ (A₂ (extendedEraseEdgeNet k hc₂ hn₂
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hW₂ f))) (T₂ x)))) =
            evalTree k s₀ h₀ (extendedRebase k s₀ hg₀ hgY (A₀ (extendedEraseEdgeNet k hc₀ hn₀
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hW₀ f)))
                (extendedRebase k o₀ hB hBY (T₀ x)))))) ≫
              (eqToHom q₀ ≫ (α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom ≫ eqToHom q₂).f := by
  have hla : ∀ v ∈ l₀, v ∈ Set.range ι₂ ∧ M.flip v ∈ Set.range ι₂ ∧
      M.flip (M.rot v) ∈ Set.range ι₂ := fun v hv' =>
    ⟨(P₂.mem_range_iff k _).2 fun w hw => hsep v hv' w hw _ (by simp),
      (P₂.mem_range_iff k _).2 fun w hw => hsep v hv' w hw _ (by simp),
      (P₂.mem_range_iff k _).2 fun w hw => hsep v hv' w hw _ (by simp)⟩
  -- the common decomposition after both paths
  obtain ⟨Dm, Vm, Em, Fm, _, M', o', b', Z', κa, κb, la', lb', A', B', PA, PB, hsq, hla', hlb',
    hAB⟩ := P₂.exists_chainSquare P₀ hla
  have PT := P₂.trans PA
  have hlist : l₂ ++ la'.map ι₂ = l₂ ++ l₀ := by rw [hla']
  obtain ⟨Dn, Vn, En, Fn, _, K, s, g, U, ν, lr', R, PR, hlr'⟩ :=
    PT.exists_vertexChain_rest hb hbS (lr := lr)
      (fun x hx v hv' => (hS x).1 hx v (by
        simp only [hlist, List.mem_append] at hv' ⊢
        tauto))
      hv hnd (fun v hv' => (PT.mem_range_iff k v).2 fun w hw => hdisj v hv' w (by
        simp only [hlist, List.mem_append] at hw ⊢
        tauto)) hpath
  have PG := PT.trans PR
  have hlist' : (l₂ ++ la'.map ι₂) ++ lr'.map (ι₂ ∘ κa) = l₂ ++ l₀ ++ lr := by
    rw [hla', hlr']
  have hrange : ∀ x, x ∈ Set.range (ι₂ ∘ κa ∘ ν) ↔
      x ∈ [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'] := fun x => by
    rw [← Function.comp_assoc, PG.mem_range_iff k, hlist', hS]
    simp only [List.mem_append]
    exact forall_congr' fun v => imp_congr_left (or_congr_left or_comm)
  obtain ⟨U₁, E₀', E₁', E₂', L₁, R₁, hU₁, hE₀, hE₁, hE₂, hL₁, hR₁,
      ⟨fU, fE₀, fE₁, fE₂, fL, fR⟩, hK⟩ := h.isBraidMap_of_chain PG hrange
  have hinj₂ := VertexChain.injective k P₂
  have hinj₀ := VertexChain.injective k P₀
  have hinjK := VertexChain.injective k PG
  have hsq' : ∀ x, ι₀ (κb (ν x)) = ι₂ (κa (ν x)) := fun x => (hsq (ν x)).symm
  -- the side of `e₂`
  have Q := PA.trans PR
  obtain ⟨R₂, X₂, Y₂, J₂, _, K₂, s₂, g₂, U₂, μ₂, j₂, d₂', m₂, A₂, hk₂, hkn₂, hkW₂, hA₂, hμ₂, hd₂'',
      hm₂, heq₂⟩ := Q.exists_edgeSquare hc₂ hn₂ hW₂ ⟨K.flip E₂', hinj₂ (fE₂.trans hd₂.symm)⟩
        ⟨E₂', hinj₂ (hE₂.trans hd₂'.symm)⟩
  obtain rfl : d₂' = K.flip E₂' := hinjK
    ((congrArg ι₂ hd₂'').trans (hd₂.trans fE₂.symm))
  have h₂ := hK.isTreeSphere_two hk₂ hkn₂
  -- the side of `e₀`
  have Q' := PB.trans PR
  have hk : ∀ f, bB f ∈ Set.range (κb ∘ ν) := fun f => by
    obtain ⟨z, hz⟩ := (hrange _).2 (hBS f)
    exact ⟨z, hinj₀ ((hsq' z).trans hz)⟩
  obtain ⟨gB, T', hgB, hgBY, Q'', hQ''⟩ :=
    Q'.exists_rebase (fun f => (hB f).symm.trans (P₀.face_base' k hb f)) hB hBY hk
  obtain ⟨R₀, X₀, Y₀, J₀, _, K₀, s₀, g₀, U₀, μ₀, j₀, d₀', m₀, A₀, hk₀, hkn₀, hkW₀, hA₀, hμ₀, hd₀'',
      hm₀, heq₀⟩ := Q''.exists_edgeSquare hc₀ hn₀ hW₀
        ⟨E₀', hinj₀ ((hsq' E₀').trans (hE₀.trans hd₀.symm))⟩
        ⟨K.flip E₀', hinj₀ ((hsq' (K.flip E₀')).trans (fE₀.trans hd₀'.symm))⟩
  obtain rfl : E₀' = d₀' := hinjK
    (hE₀.trans (hd₀.symm.trans ((congrArg ι₀ hd₀'').symm.trans (hsq' d₀'))))
  -- the first side of the tree left by erasing `e₀`
  obtain ⟨g₀', hg₀', hg₀'Y, hKz⟩ := hK.exists_root_zero hk₀ hkn₀
  have h₀ := hK.isTreeSphere_zero hk₀ hg₀' hkn₀ hKz
  have hg₀f : ∀ f, K₀.face (g₀ f) = f := hk₀.2.2.2.2.1
  have hoffK : ∀ f, f ≠ K.face E₀' → f ≠ K.face (K.flip E₀') → g f = gB f := fun f hf hf' => by
    have e₁ := Q'.base_eq k (P₀.face_base' k hb) f
    have e₂ := Q''.base_eq k (fun f => (hB f).symm.trans (P₀.face_base' k hb f)) f
    have hff : M₀.face (κb (ν (g f))) = M₀.face (κb (ν (gB f))) :=
      (Q'.face_eq_iff k _ _).1 (hgB f)
    have hne : ∀ x, f ≠ K.face x → M₀.face (κb (ν (g f))) ≠ M₀.face (κb (ν x)) := fun x hx e =>
      hx ((Q'.face_base' k (P₀.face_base' k hb) f).symm.trans ((Q'.face_eq_iff k _ _).2 e))
    refine VertexChain.injective k Q' (e₁.symm.trans ((hoff _ ?_ ?_).trans ?_))
    · exact fun e => hne _ hf
        (e.trans (congrArg _ (hinj₀ ((hsq' _).trans (hE₀.trans hd₀.symm))).symm))
    · exact fun e => hne _ hf' (e.trans
        (congrArg _ (hinj₀ ((hsq' _).trans (fE₀.trans hd₀'.symm))).symm))
    · simp only [Function.comp_apply] at hff e₂ ⊢
      rw [hff, e₂]
  obtain ⟨q₀, q₂, heq⟩ := hK.evalTree_braid k hk₀ hkn₀ hkW₀ hgB hgBY hoffK
    (fun f => (hg₀f f).trans (hg₀' f).symm) hg₀'Y hKz h₀ hk₂ hkn₂ hkW₂ h₂
  have hcol : ∀ {x : Dn} {y : D}, ι₂ (κa (ν x)) = y → U (K.face x) = Z (M.face y) := by
    rintro x y rfl
    rw [← PG.colour_eq k hb (K.face x)]
    exact congrArg Z ((PG.face_eq_iff k _ _).1 (PG.face_base' k hb _))
  refine ⟨R₂, X₂, Y₂, J₂, ‹_›, K₂, s₂, g₂, U₂, μ₂, m₂, A₂, _, h₂, R₀, X₀, Y₀, J₀, ‹_›, K₀, s₀,
    g₀, g₀', U₀, μ₀, m₀, A₀, fun f => (hg₀f f).trans (hg₀' f).symm, hg₀'Y, _, h₀, hA₂, ?_, ?_,
    hA₀, ?_, ?_, ?_⟩
  · rw [← List.map_map, hm₂, List.map_append, List.map_map, hla', hlr']
  · obtain ⟨-, -, -, -, s5, -⟩ := hK.steps
    have hroot : j₂ (g₂ (hk₂.1.faceMap (K.face (K.flip E₂')))) = E₁' := by
      refine ((hk₂.new_iff _).1 ?_).trans s5
      have e := hk₂.1.faceMap_face (g₂ (hk₂.1.faceMap (K.face (K.flip E₂'))))
      rw [hk₂.2.2.2.2.1] at e
      rcases (hk₂.1.faceMap_eq_iff _ _).1 e with h' | ⟨h', -⟩
      · exact Or.inl h'
      · exact h'
    exact (congrArg ι₂ (hμ₂ _)).trans ((congrArg (fun z => ι₂ (κa (ν z))) hroot).trans hE₁)
  · rw [← List.map_map, hm₀, List.map_append, List.map_map, hlb']
    exact congrArg _ ((List.map_congr_left fun x _ => (hsq x).symm).trans hlr')
  · exact (congrArg ι₀ (hμ₀ _)).trans ((congrArg (fun z => ι₀ (κb (ν z))) hKz).trans
      ((hsq' _).trans hE₂))
  · revert q₀ q₂ heq
    rw [hcol fU, hcol fL, hcol fR]
    intro q₀ q₂ heq
    refine ⟨q₀, q₂, fun x => ?_⟩
    rw [heq₂, heq₀, ← hQ'']
    simp only [LinearMap.comp_apply]
    rw [hAB]
    exact heq _

end ShortProofs.TuraevViroExtended
