/-
The tree value of a band whose chains lead to a tube between two trees.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ChainSpine
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LoopsReads
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeLoops
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTree

/-!
# Bands that come down to a tube between two trees

Two chains, one off the spine of a band and one inside it, lead to a tube between the loop that
starts a first tree and the loop at a leaf of a second one, and leave the spine without these two
loops.  After merging along them the tree value of the band is that of the tube between the trees.

## Main results

* `IsMergeAlong.eq_of_ordinary`: the one ordinary 2-cell after the two merges.
* `IsBandIn.exists_bandTreeValue_tubeTrees`: **the tree value.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

section Colours

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M} {o' : Orientation M'} {base : F → D}
  {base' : F' → D'} {Z' : F' → Option (Center C)} {ι : D' → D} {d : D}
  {Y : F → Option (Center C)}
  {L : extendedSpace k C M o base (leftDualColours Y) →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- The colours below a merge are left duals if those above are. -/
theorem IsMergeAlong.exists_colours
    (hL : IsMergeAlong k M o base (leftDualColours Y) M' o' base' Z' ι d L) :
    ∃ Y' : F' → Option (Center C), Z' = leftDualColours Y' := by
  classical
  obtain ⟨-, -, -, -, -, _, g, _, _, -, hg, hY, -⟩ := hL
  refine ⟨fun f => if f = g then none else Y (M.face (ι (base' f))), funext fun f => ?_⟩
  by_cases hf : f = g
  · simp [leftDualColours, hf, hg]
    rfl
  · rw [← hY f hf]
    simp [leftDualColours, hf]
    rfl

variable {D₁ V₁ E₁ F₁ : Type t} [Finite D₁] {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {o₁ : Orientation M₁} {base₁ : F₁ → D₁} {Z₁ : F₁ → Option (Center C)} {ι₁ : D₁ → D'}
  {c : F' → D'} {d' : D'}
  {L' : extendedSpace k C M' o' c Z' →ₗ[k] extendedSpace k C M₁ o₁ base₁ Z₁}

/-- After merging along two loops at three ordinary 2-cells one ordinary 2-cell is left, the
merged one. -/
theorem IsMergeAlong.eq_of_ordinary
    (hL : IsMergeAlong k M o base (leftDualColours Y) M' o' base' Z' ι d L)
    (hL' : IsMergeAlong k M' o' c Z' M₁ o₁ base₁ Z₁ ι₁ d' L') {e : D} (he : ι d' = e)
    (hface : M.face e = M.face (M.flip d))
    (hcell : ∀ x, leftDualColours Y (M.face x) = none → M.face x = M.face d ∨
      M.face x = M.face (M.flip d) ∨ M.face x = M.face (M.flip e))
    {g : F₁} (hg : Z₁ g = none) {y : D₁} (hy : Z₁ (M₁.face y) = none) : M₁.face y = g := by
  obtain ⟨hr, -, -, -, -, _, g₁, K, K', hM, -, hY, hw, hw', -⟩ := hL
  obtain ⟨hr', hb, hb', -, -, _, g₂, H, H', hM', -, hY', hv, hv', -⟩ := hL'
  suffices key : ∀ x : D₁, Z₁ (M₁.face x) = none → M₁.face x = g₂ by
    obtain ⟨x, rfl⟩ := M₁.face_surjective g
    exact (key y hy).trans (key x hg).symm
  intro x hx
  by_contra hne
  have hne' : M'.face (M'.flip d') ≠ M'.face d' := fun e' =>
    M'.flip_ne d' (hb'.symm.trans ((congrArg c e').trans hb))
  have hg₁ : M'.face d' = g₁ :=
    hM.face_eq_new_of_face hw hw' hr (Or.inr (by rw [he]; exact hface))
  have hA : M'.face (ι₁ x) ≠ M'.face d' := fun e' => hne
    (hM'.face_eq_new_of_face hv hv' hr' (Or.inl e'))
  have hB : M'.face (ι₁ x) ≠ M'.face (M'.flip d') := fun e' => hne
    (hM'.face_eq_new_of_face hv hv' hr' (Or.inr e'))
  have hg₁x : M'.face (ι₁ x) ≠ g₁ := fun e' => hA (e'.trans hg₁.symm)
  have hx' : leftDualColours Y (M.face (ι (ι₁ x))) = none := by
    rw [← hM.face_old _ hg₁x, hY _ hg₁x, ← hM'.face_old _ hne, hY' _ hne, hx]
    rfl
  rcases hcell _ hx' with e' | e' | e'
  · exact hg₁x (hM.face_eq_new_of_face hw hw' hr (Or.inl e'))
  · exact hg₁x (hM.face_eq_new_of_face hw hw' hr (Or.inr e'))
  · exact hB (hM.face_eq_of_face_eq hg₁x (fun e'' => hne' (e''.trans hg₁.symm))
      (by rw [hM.flip_apply, he]; exact e'))

end Colours

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D₀ V₀ E₀ F₀ D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D₀] [Finite D₁]
  [Finite D₂] {M : CombinatorialMapB D V E F} {o p : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀} {p₀ : Orientation M₀} {base₀ : F₀ → D₀}
  {Z₀ : F₀ → Option (Center C)}
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {r₁ : Orientation N₁} {r₂ : Orientation N₂}
  {bn₁ : {b : F₁ → D₁ // ∀ f, N₁.face (b f) = f}} {bn₂ : {b : F₂ → D₂ // ∀ f, N₂.face (b f) = f}}
  {bT : F₂ → D₂} {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  {f₁ c₁ : F₁} {c₂ : F₂} {x₂ : D₂} {z₁ z₂ : Center C} {TP TQ : TreeShape}
  {Rm Kc : Type t} [Finite Rm] [Fintype Kc] {S : BandShape C Rm Kc} {Γ : Set E} {j : Rm → D}
  {disc : Kc → F} {pair : Rm → Rm} {b₀ : Rm} {sgn : Rm → Bool} {l : List Rm}
  {κ₀ : D₀ → D} {κn : (D₁ ⊕ D₂) ⊕ Bool → D₀} {ms : List D} {ln : List D₀}

open Classical in
/-- **The tree value of a band whose chains lead to a tube between two trees.** -/
theorem IsBandIn.exists_bandTreeValue_tubeTrees
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {w : k} (hw : w ≠ 0)
    (hS₁ : IsTreeSphere N₁ bn₁.1 (leftDualColours Y₁) f₁ (TreeShape.leaf TP))
    (hS₂ : IsTreeSphere N₂ bT (leftDualColours Y₂) (N₂.face x₂) TQ)
    (hl₂ : x₂ ∈ TQ.leaves (⇑(N₂.rot⁻¹ * N₂.flip)) (bT (N₂.face x₂)))
    (hb₂ : bn₂.1 (N₂.face x₂) = x₂) (hbT : ∀ c, N₂.face (bn₂.1 c) = N₂.face (bT c))
    (hbTY : ∀ c, leftDualColours Y₂ c ≠ none → bn₂.1 c = bT c)
    (hf₁ : N₁.face (N₁.flip (bn₁.1 f₁)) = c₁) (hne₁ : N₁.face (bn₁.1 f₁) ≠ c₁)
    (hloop₁ : N₁.vert (N₁.flip (bn₁.1 f₁)) = N₁.vert (bn₁.1 f₁))
    (hbc₁ : bn₁.1 c₁ = N₁.flip (bn₁.1 f₁)) (hwc₁ : walk N₁ (bn₁.1 c₁) = [N₁.flip (bn₁.1 f₁)])
    (hone₁ : ∀ f, Y₁ f = none → f = N₁.face (bn₁.1 f₁))
    (hf₂ : N₂.face (N₂.flip x₂) = c₂) (hne₂ : N₂.face x₂ ≠ c₂)
    (hloop₂ : N₂.vert (N₂.flip x₂) = N₂.vert x₂)
    (hwc₂ : walk N₂ (bn₂.1 c₂) = [N₂.flip x₂])
    (hone₂ : ∀ f, Y₂ f = none → f = N₂.face x₂)
    (hz₁ : Y₁ c₁ = some z₁) (hz₂ : Y₂ c₂ = some z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
    (h : IsBandIn S M o base Y Γ j disc) (hs : h.cutRim.IsCutSphere k C o base)
    (hp : ∀ b, p.1 (M.flip (j b)) = sgn b)
    {A₀ : extendedSpace k C M p base.1 (leftDualColours Y) →ₗ[k]
      extendedSpace k C M₀ p₀ base₀ Z₀}
    {A : extendedSpace k C M₀ p₀ base₀ Z₀ →ₗ[k] extendedSpace k C
      (tubeMap (sumMap N₁ N₂) ⟨sumBase bn₁.1 bn₂.1, face_sumBase bn₁.2 bn₂.2⟩
        (Sum.inl_ne_inr (a := c₁) (b := c₂)))
      (tubeOrientation _ (sumOrientation r₁ r₂) Sum.inl_ne_inr)
      (tubeBase _ _ Sum.inl_ne_inr).1
      (leftDualColours (tubeColours (Sum.inl c₁) (Sum.inr c₂) (Sum.elim Y₁ Y₂)))}
    (P : VertexChain k M p base.1 (leftDualColours Y) M₀ p₀ base₀ Z₀ κ₀ ms A₀)
    (hm : ∀ v ∈ ms, M.edge v ∉ Γ ∧ M.edge (M.rot v) ∉ Γ)
    (Q : VertexChain k M₀ p₀ base₀ Z₀ _ _ _ _ κn ln A)
    (hln : ∀ v ∈ ln, M.edge (κ₀ v) ∈ Γ ∧ M.edge (κ₀ (M₀.rot v)) ∈ Γ)
    (hκΓ : ∀ u, M.edge (κ₀ (κn u)) ∈ Γ ↔ u ∉ ({Sum.inl (Sum.inl (bn₁.1 f₁)),
      Sum.inl (Sum.inl (N₁.flip (bn₁.1 f₁))), Sum.inl (Sum.inr (N₂.flip x₂)),
      Sum.inl (Sum.inr x₂)} : Set ((D₁ ⊕ D₂) ⊕ Bool)))
    (hl : ln.map κ₀ = l.map j)
    (hy₀ : κ₀ (κn (if bT (N₂.face x₂) = x₂ then Sum.inr true
      else Sum.inl (Sum.inr (bT (N₂.face x₂))))) = j b₀)
    (hfull : ∀ x, M.edge x ∈ Γ → Y (M.face x) = none ∨ Y (M.face (M.flip x)) = none)
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hv₀ : M.vert (j b₀) ≠ M.vert (M.flip (j b₀))) {σ pp : Rm → Rm} {dd : Rm → Kc}
    (hT : IsTreePathShape { S with sign := sgn } pair l b₀
      (TQ.graft (⇑(N₂.rot⁻¹ * N₂.flip)) x₂ TP (bT (N₂.face x₂))) σ pp dd)
    {z : D₂ → Center C}
    (hz₀ : z x₂ = TP.block (⇑(N₁.rot⁻¹ * N₁.flip))
      (fun i => treeColour (leftDualColours Y₁ (N₁.face (N₁.flip i))))
      ((N₁.rot⁻¹ * N₁.flip) (bn₁.1 f₁)))
    (hz : ∀ y, y ≠ x₂ → z y = treeColour (leftDualColours Y₂ (N₂.face (N₂.flip y)))) :
    ∃ hb : TQ.block (⇑(N₂.rot⁻¹ * N₂.flip)) z (bT (N₂.face x₂)) =
        (TQ.graft (⇑(N₂.rot⁻¹ * N₂.flip)) x₂ TP (bT (N₂.face x₂))).block σ
          (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (dd b))) b₀,
      ∀ x ∈ fixedNets k M o base.1 (leftDualColours Y),
      ∀ (y₁ : extendedSpace k C N₁ r₁ bn₁.1 (leftDualColours Y₁))
        (y₂ : extendedSpace k C N₂ r₂ bn₂.1 (leftDualColours Y₂)),
        A (A₀ (extendedReorient k M o p base.1 (leftDualColours Y) x)) =
          tubeNet (base := ⟨sumBase bn₁.1 bn₂.1, face_sumBase bn₁.2 bn₂.2⟩) (sumOrientation r₁ r₂)
            Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k (f := Sum.inl c₁) (g := Sum.inr c₂) hz₁ hz₂ π r
            (netUnion (isUnion_sumMap r₁ r₂ bn₁.1 bn₂.1) (Y := leftDualColours (Sum.elim Y₁ Y₂))
              (fun _ => rfl) (fun _ => rfl) k y₁ y₂) →
        ∀ (m : (z₂ : Center C) ⟶ TP.block (⇑(N₁.rot⁻¹ * N₁.flip))
            (fun i => treeColour (leftDualColours Y₁ (N₁.face (N₁.flip i))))
            ((N₁.rot⁻¹ * N₁.flip) (bn₁.1 f₁)))
          (_ : m.f = contractLeg π.f (evalTree k r₁ hS₁ y₁ ≫
            (eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₁
                ((congrArg Y₁ hf₁).trans hz₁))) ≫
              (DrinfeldCenter.forget C).map (leafColourIso z₁).hom) ▷ _))
          (η : ∀ y, treeColour (leftDualColours Y₂ (N₂.face (N₂.flip y))) ⟶ z y)
          (_ : (η x₂).f = eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₂
                ((congrArg Y₂ hf₂).trans hz₂))) ≫
              (DrinfeldCenter.forget C).map (leafColourIso z₂).hom ≫ m.f ≫
                eqToHom (congrArg (·.1) hz₀.symm))
          (_ : ∀ y (hy : y ≠ x₂), (η y).f = eqToHom (congrArg (·.1) (hz y hy).symm)),
          IsBandTreeValue k r w S pair b₀ sgn l
            (TQ.graft (⇑(N₂.rot⁻¹ * N₂.flip)) x₂ TP (bT (N₂.face x₂)))
            (fun g θ => h.bandNet hs g θ r w x) _
            ((w ^ ms.length * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) •
              (evalTree k r₂ hS₂ (extendedRebase k r₂ hbT hbTY y₂) ≫
                (TreeShape.blockMap (⇑(N₂.rot⁻¹ * N₂.flip)) η TQ (bT (N₂.face x₂))).f ≫
                  eqToHom (congrArg (·.1) hb))) := by
  have hY₁x : Y₁ (N₁.face (bn₁.1 f₁)) = none := by
    rw [bn₁.2]
    exact Option.map_eq_none_iff.1 hS₁.ordinary
  obtain ⟨hne, hface, hne', hne'', hZ₁, hZ₂, hZ₃, hv₁, hv₁', hv₂', hcell⟩ :=
    cells_loops_tube (b₁ := bn₁) (b₂ := bn₂) hf₁ hne₁ hf₂ hne₂ hY₁x hone₁
      (Option.map_eq_none_iff.1 hS₂.ordinary) hone₂
  set N := tubeMap (sumMap N₁ N₂) ⟨sumBase bn₁.1 bn₂.1, face_sumBase bn₁.2 bn₂.2⟩
    (Sum.inl_ne_inr (a := c₁) (b := c₂))
  set e₁ : (D₁ ⊕ D₂) ⊕ Bool := Sum.inl (Sum.inl (bn₁.1 f₁))
  set e₂ : (D₁ ⊕ D₂) ⊕ Bool := Sum.inl (Sum.inr (N₂.flip x₂))
  have hflip₂ : N.flip e₂ = Sum.inl (Sum.inr x₂) :=
    congrArg (fun x => Sum.inl (Sum.inr x)) (N₂.flip_flip x₂)
  have hκΓ' : ∀ u, M.edge (κ₀ (κn u)) ∈ Γ ↔
      u ∉ ({e₁, N.flip e₁, e₂, N.flip e₂} : Set ((D₁ ⊕ D₂) ⊕ Bool)) := by
    rw [hflip₂]
    exact hκΓ
  have hfl₁ : κn (N.flip e₁) = M₀.flip (κn e₁) :=
    P.flip_apply_of_spine hm Q hln fun e => (hκΓ' e₁).1 e (by simp)
  have hfl₂ : κn (N.flip e₂) = M₀.flip (κn e₂) :=
    P.flip_apply_of_spine hm Q hln fun e => (hκΓ' e₂).1 e (by simp)
  have hΓ₀ : ∀ x, M.edge (κ₀ x) ∈ Γ ↔
      x ∉ ({κn e₁, M₀.flip (κn e₁), κn e₂, M₀.flip (κn e₂)} : Set D₀) := fun x => by
    rw [Q.mem_spine_iff hln hκΓ', ← hfl₁, ← hfl₂, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_insert_eq, Set.image_singleton]
  have hwalk₁ : walk N e₁ = e₁ :: (List.iterate (⇑(N₁.rot⁻¹ * N₁.flip))
      ((N₁.rot⁻¹ * N₁.flip) (bn₁.1 f₁)) (TP.len 0)).map (fun x => Sum.inl (Sum.inl x)) := by
    refine (walk_tubeMap_inl (h := Sum.inl_ne_inr) (f := Sum.inl c₁) (g := Sum.inr c₂)
      (fun e => hne₁ (Sum.inl_injective e)) Sum.inl_ne_inr).trans ?_
    refine (congrArg (List.map Sum.inl)
      ((sumInl r₁ r₂ bn₁.1 bn₂.1).walk_map f₁).symm).trans ?_
    rw [hS₁.word_eq, List.map_map]
    rfl
  have hb₁' : (tubeBase (sumMap N₁ N₂) ⟨sumBase bn₁.1 bn₂.1, face_sumBase bn₁.2 bn₂.2⟩
      (Sum.inl_ne_inr (a := c₁) (b := c₂))).1 (N.face e₁) = e₁ := by
    show Sum.inl (sumBase bn₁.1 bn₂.1 (N.face e₁).1) = e₁
    rw [hv₁]
    exact congrArg (fun x => Sum.inl (Sum.inl (bn₁.1 x))) (bn₁.2 f₁)
  obtain ⟨D', V', E', F', _, N', o', base', baseB, Z', hB, hBY, ι, L₁, d', D'', V'', E'',
      F'', _, N'', o'', base'', baseR, Z'', hbR, hbY, ι', L₂, y, hL₁, hL₂, hd', hoff, hy, hyb,
      -, hread⟩ :=
    IsBandIn.exists_bandTreeValue_mergedTwice (pair := pair) (b₀ := b₀) (sgn := sgn) hdim r hw h hs
      hp P hm Q hl hfl₁ hfl₂ hy₀
      ((congrArg M₀.vert hfl₁).symm.trans ((Q.vert_eq_iff k _ _).1 (congrArg Sum.inl hloop₁)))
      ((congrArg M₀.vert hfl₂).symm.trans ((Q.vert_eq_iff k _ _).1 (congrArg Sum.inr
        (by rw [N₂.flip_flip]; exact hloop₂.symm))))
      (fun e => Sum.inr_ne_inl ((Q.vert_eq_iff k _ _).2 e)) hne hface hne' hne'' hZ₁ hZ₂ hZ₃
      hb₁'
      (by
        show Sum.inl (sumBase bn₁.1 bn₂.1 (N.face (N.flip e₁)).1) = N.flip e₁
        rw [hv₁']
        exact congrArg (fun x => Sum.inl (Sum.inl x)) hbc₁)
      (by
        show Sum.inl (sumBase bn₁.1 bn₂.1 (N.face (N.flip e₂)).1) = N.flip e₂
        rw [hv₂']
        exact congrArg (fun x => Sum.inl (Sum.inr x)) (hb₂.trans (N₂.flip_flip x₂).symm))
      hΓ₀ hcell hfull hpair hpair' hroot hv₀
  obtain ⟨hTS, hobj, hvalue⟩ := hread hT
  obtain ⟨Yv, rfl⟩ := hL₁.exists_colours
  obtain ⟨Yw, rfl⟩ := hL₂.exists_colours
  have hgy : ∀ g, leftDualColours Yw g = none → N''.face y = g := fun g hg =>
    hL₁.eq_of_ordinary hL₂ hd' hface hcell hg hTS.ordinary
  obtain ⟨-, -, -, -, -, em, g₁, K, K', hM, hg₁', hY', hwK, hwK', hform₁⟩ := hL₁
  obtain ⟨hr₂, hd'b, hd'b', -, -, em', g₂, H₁, H₂, hM', hg₂, hY'', hwd', hwf', hform₂⟩ := hL₂
  obtain rfl : K = _ := (List.cons.inj (hwK.symm.trans hwalk₁)).2
  obtain rfl : K' = [Sum.inr false, Sum.inl (Sum.inr (N₂.flip x₂)), Sum.inr true] :=
    (List.cons.inj (hwK'.symm.trans (walk_loop_tube (b₁ := bn₁) (b₂ := bn₂) hwc₁ hwc₂))).2
  have hndd' : N'.face (N'.flip d') ≠ N'.face d' := fun e =>
    N'.flip_ne d' (hd'b'.symm.trans ((congrArg baseB e).trans hd'b))
  have hnot : ∀ x : D'', ι' x ≠ d' ∧ ι' x ≠ N'.flip d' := fun x => by
    have : ι' x ∈ ({d', N'.flip d'}ᶜ : Set D') := hr₂ ▸ ⟨x, rfl⟩
    simpa using this
  obtain rfl : N''.face y = g₂ := hgy g₂ hg₂
  have hsign : ι (ι' (baseR (N''.face y))) = if bT (N₂.face x₂) = x₂ then Sum.inr true
      else Sum.inl (Sum.inr (bT (N₂.face x₂))) := by rw [hyb, hy]
  obtain ⟨hb, hEval⟩ := evalTree_tube (k := k) r (b₁ := bn₁) (b₂ := bn₂)
    (o := sumOrientation r₁ r₂) (base := ⟨sumBase bn₁.1 bn₂.1, face_sumBase bn₁.2 bn₂.2⟩)
    (Y := Sum.elim Y₁ Y₂) (h := Sum.inl_ne_inr) (a₂ := x₂) hS₁ hS₂ hl₂ hb₂ hbT hbTY
    (isUnion_sumMap r₁ r₂ bn₁.1 bn₂.1) (fun _ => rfl) (fun _ => rfl) (congrArg Sum.inl hf₁)
    (congrArg Sum.inr hf₂) hz₁ hz₂ π hM hg₁' hY' hB hBY hM' hg₂ hY'' hd' hd'b hd'b'
    (hoff _ hndd') hwd' hwf'
    (fun c hc e => (hnot _).1 ((hM'.base_old c hc).symm.trans ((congrArg baseB e).trans hd'b)))
    (fun ⟨x, hx⟩ => (hnot x).2 hx) hbR hbY hsign hTS hz₀ hz L₁ hform₁ L₂ hform₂
  refine ⟨hb.trans hobj, fun x hx y₁ y₂ hA m hm' η hη₀ hη => ?_⟩
  refine (congrArg (IsBandTreeValue k r w S pair b₀ sgn l _ _ _) ?_).mp (hvalue x hx _ hobj)
  rw [hA, map_smul]
  refine (congrArg (fun t => (w ^ ms.length • t) ≫ _) (hEval y₁ y₂ m hm' η hη₀ hη)).trans ?_
  simp only [Linear.smul_comp, Category.assoc, eqToHom_trans, smul_smul]

end ShortProofs.TuraevViroExtended

end
