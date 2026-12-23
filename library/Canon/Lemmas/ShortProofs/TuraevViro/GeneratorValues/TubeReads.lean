/-
The tree value of a band on the tube between two bands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LeafTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeLeafMaps
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeChains
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetReorient
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeSumBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeReads
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.UnionNetMoves

/-!
# Tree values across a tube

A band on the tube between a disc of one band and a disc of another leaves out the two circles.
When the circle of the first band starts its tree and the circle of the second one is a leaf of
its tree, the first tree is grafted at this leaf, and the tree value of the band on the tube is
that of the second band with the bent value of the first one at the leaf, times the dimension of
the category and the weights of the vertices on the circles.

## Main results

* `IsBandIn.exists_bandTreeValue_tube`: **the tree value of a band on a tube.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours base_eq_of_leftDualColours_ne_none)

section Reading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Rm D D' V' E' F' : Type t} [Nonempty Rm] [Finite D']

/-- The leaves of a tree read the leaves of its shape, with their colours. -/
theorem mem_leaves_reading {N : CombinatorialMapB D' V' E' F'} {x : D'} {T : TreeShape}
    {σ : Rm → Rm} {b : Rm} {j : Rm → D} (hj : Function.Injective j) {ι : D' → D}
    {Z : F' → Option (Center C)} {cl : Rm → Option (Center C)}
    (hword : ∀ m < T.len 0, ι ((⇑(N.rot⁻¹ * N.flip))^[m] x) = j (σ^[m] b))
    (hcol : ∀ m < T.len 0, σ^[m] b ∈ T.leaves σ b →
      Z (N.face (N.flip ((⇑(N.rot⁻¹ * N.flip))^[m] x))) = cl (σ^[m] b))
    {y : D'} (hy : y ∈ T.leaves (⇑(N.rot⁻¹ * N.flip)) x) :
    Function.invFun j (ι y) ∈ T.leaves σ b ∧ j (Function.invFun j (ι y)) = ι y ∧
      Z (N.face (N.flip y)) = cl (Function.invFun j (ι y)) := by
  have hjj : ∀ m < T.len 0, (Function.invFun j ∘ ι) ((⇑(N.rot⁻¹ * N.flip))^[m] x) = σ^[m] b :=
    fun m hm => by
      rw [Function.comp_apply, hword m hm]
      exact Function.leftInverse_invFun hj _
  obtain ⟨m, hm, rfl⟩ := List.mem_iterate.1 (T.mem_word_of_mem_leaves _ _ hy)
  have hmem : (Function.invFun j ∘ ι) ((⇑(N.rot⁻¹ * N.flip))^[m] x) ∈ T.leaves σ b := by
    rw [← TreeShape.map_leaves _ σ _ T 0 hjj]
    exact List.mem_map_of_mem hy
  have hb := hjj m hm
  rw [Function.comp_apply] at hb hmem
  refine ⟨hmem, ?_, ?_⟩
  · rw [hb, hword m hm]
  · rw [hb]
    exact hcol m hm (hb ▸ hmem)

end Reading

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm Rm₁ Rm₂ κ κ₁ κ₂ : Type t} [Finite Rm] [Finite Rm₁] [Finite Rm₂] [Fintype κ] [Fintype κ₁]
  [Fintype κ₂] {S : BandShape C Rm κ} {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂}
  {pair : Rm → Rm} {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₀ : Rm} {b₁ : Rm₁} {b₂ : Rm₂}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ q₁ : Orientation M₁} {o₂ q₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂}
  {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂} {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂}
  {sgn : Rm → Bool} {sgn₁ : Rm₁ → Bool} {sgn₂ : Rm₂ → Bool} {l : List Rm}
  {U₁ K₁ T₁ : List Rm₁} {U₂ K₂ T₂ : List Rm₂} {TP TQ : TreeShape} {σ p : Rm → Rm}
  {σ₁ p₁ : Rm₁ → Rm₁} {σ₂ p₂ : Rm₂ → Rm₂} {d : Rm → κ} {d₁ : Rm₁ → κ₁} {d₂ : Rm₂ → κ₂}
  {i₁ : κ₁} {i₂ : κ₂} {a₂ : Rm₂}

open Classical in
/-- **The tree value of a band on the tube between two bands.** -/
theorem IsBandIn.exists_bandTreeValue_tube
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {w : k} (hw : w ≠ 0)
    (h₁ : IsOneCellBand k S₁ pair₁ b₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁)
    (hq₁ : ∀ b, q₁.1 (M₁.flip (j₁ b)) = sgn₁ b)
    (hS₁ : IsTreePathShape { S₁ with sign := sgn₁ } pair₁ (U₁ ++ K₁ ++ T₁) b₁
      (TreeShape.leaf TP) σ₁ p₁ d₁)
    (hi₁ : ∀ b, b ∈ S₁.side i₁ ↔ b = b₁ ∨ b ∈ K₁) (hK₁ : ∀ b ∈ K₁, S₁.next b ∈ S₁.side i₁)
    (hoff₁ : ∀ b ∈ U₁ ++ T₁, b ∉ S₁.side i₁ ∧ S₁.next b ∉ S₁.side i₁) (hd₁ : d₁ b₁ = i₁)
    (h₂ : IsOneCellBand k S₂ pair₂ b₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂)
    (hq₂ : ∀ b, q₂.1 (M₂.flip (j₂ b)) = sgn₂ b)
    (hS₂ : IsTreePathShape { S₂ with sign := sgn₂ } pair₂ (U₂ ++ K₂ ++ T₂) b₂ TQ σ₂ p₂ d₂)
    (ha₂ : a₂ ∈ TQ.leaves σ₂ b₂) (hi₂ : ∀ b, b ∈ S₂.side i₂ ↔ b = a₂ ∨ b ∈ K₂)
    (hK₂ : ∀ b ∈ K₂, S₂.next b ∈ S₂.side i₂)
    (hoff₂ : ∀ b ∈ U₂ ++ T₂, b ∉ S₂.side i₂ ∧ S₂.next b ∉ S₂.side i₂) (hd₂ : d₂ a₂ = i₂)
    (hT₂ : T₂ ≠ []) (π : S₂.colour i₂ ⊗ S₁.colour i₁ ⟶ 𝟙_ (Center C))
    {Γ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
    {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr (disc₂ i₂)}}
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)) Γ j disc)
    (hs : h.cutRim.IsCutSphere k C _ _)
    (hΓ₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ Γ ↔
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓ₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ Γ ↔
      ¬(M₂.face x = disc₂ i₂ ∨ M₂.face (M₂.flip x) = disc₂ i₂))
    (hΓt : Sum.inr PUnit.unit ∈ Γ)
    (hp : ∀ b, (tubeOrientation ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
      (sumOrientation q₁ q₂) (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).1
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).flip (j b)) = sgn b)
    (hl : l.map j = (((U₁ ++ T₁).map j₁).map Sum.inl ++
      ((U₂ ++ T₂).map j₂).map Sum.inr).map Sum.inl)
    (hj₀ : j b₀ = if b₂ = a₂ then Sum.inr true else Sum.inl (Sum.inr (j₂ b₂)))
    (hpair : ∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂))
      (Sum.elim Y₁ Y₂) ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).face
          (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hT : IsTreePathShape { S with sign := sgn } pair l b₀ (TQ.graft σ₂ a₂ TP b₂) σ p d)
    {z : Rm₂ → Center C}
    (hz₀ : z a₂ = TP.block σ₁ (fun b => treeColour
      (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))) (σ₁ b₁))
    (hz : ∀ b, b ≠ a₂ → z b = treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))) :
    ∃ hb : TQ.block σ₂ z b₂ = (TQ.graft σ₂ a₂ TP b₂).block σ
        (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀,
      ∀ x₁ ∈ fixedNets k M₁ o₁ base₁.1 (leftDualColours Y₁),
      ∀ x₂ ∈ fixedNets k M₂ o₂ base₂.1 (leftDualColours Y₂),
      ∃ (f₁ : 𝟙_ C ⟶ ((TreeShape.leaf TP).block σ₁ (fun b => treeColour
          (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))) b₁).1)
        (f₂ : 𝟙_ C ⟶ (TQ.block σ₂ (fun b => treeColour
          (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))) b₂).1),
        IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁ (U₁ ++ K₁ ++ T₁) (TreeShape.leaf TP)
          (fun g θ => h₁.band.bandNet h₁.sphere g θ r w x₁) _ f₁ ∧
        IsBandTreeValue k r w S₂ pair₂ b₂ sgn₂ (U₂ ++ K₂ ++ T₂) TQ
          (fun g θ => h₂.band.bandNet h₂.sphere g θ r w x₂) _ f₂ ∧
        ∀ (m : (S₂.colour i₂ : Center C) ⟶ TP.block σ₁ (fun b => treeColour
            (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))) (σ₁ b₁))
          (_ : m.f = contractLeg π.f (f₁ ≫
            (eqToHom (congrArg (·.1) (treeColour_leftDualColours (fun i => some (S₁.colour i))
                (a := d₁ b₁) (congrArg (fun i => some (S₁.colour i)) hd₁))) ≫
              (DrinfeldCenter.forget C).map (leafColourIso (S₁.colour i₁)).hom) ▷ _))
          (η : ∀ b, treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b)) ⟶ z b)
          (_ : (η a₂).f = eqToHom (congrArg (·.1) (treeColour_leftDualColours
              (fun i => some (S₂.colour i)) (a := d₂ a₂)
              (congrArg (fun i => some (S₂.colour i)) hd₂))) ≫
            (DrinfeldCenter.forget C).map (leafColourIso (S₂.colour i₂)).hom ≫ m.f ≫
              eqToHom (congrArg (·.1) hz₀.symm))
          (_ : ∀ b (hb' : b ≠ a₂), (η b).f = eqToHom (congrArg (·.1) (hz b hb').symm)),
          IsBandTreeValue k r w S pair b₀ sgn l (TQ.graft σ₂ a₂ TP b₂)
            (fun g θ => h.bandNet hs g θ r w
              (tubeNet (sumOrientation o₁ o₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
                (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ i₂)) (h₁.band.colour_eq i₁)
                (h₂.band.colour_eq i₂) π r
                (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
                  (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k x₁ x₂)))
            _ ((w ^ (K₂.length + K₁.length) *
                PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) •
              (f₂ ≫ (TreeShape.blockMap σ₂ η TQ b₂).f ≫ eqToHom (congrArg (·.1) hb))) := by
  have : Nonempty Rm₁ := ⟨b₁⟩
  have : Nonempty Rm₂ := ⟨b₂⟩
  -- the second band read from the leaf
  let base₂' : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f} :=
    ⟨Function.update base₂.1 (M₂.face (j₂ a₂)) (j₂ a₂), fun f => by
      by_cases hf : f = M₂.face (j₂ a₂)
      · subst hf
        simp
      · rw [Function.update_of_ne hf, base₂.2]⟩
  have hbb : ∀ f, Y₂ f ≠ none → base₂.1 f = base₂'.1 f := fun f hf =>
    (Function.update_of_ne (fun e : f = M₂.face (j₂ a₂) => hf (by
      rw [e]; exact h₂.band.cutRim.face_rim a₂)) _ _).symm
  obtain ⟨Γ', j', disc', h', hs', hΓ', hj', hval'⟩ :=
    BandMoves.exists_band_tube_sum π r hdim (BandMoves.refl M₁ o₁ base₁ Y₁ Set.univ)
      (BandMoves.rebase o₂ Set.univ hbb) (f := disc₁ i₁) (g := disc₂ i₂) (f' := disc₁ i₁)
      (g' := disc₂ i₂) rfl ((hbb _ (by rw [h₂.band.colour_eq]; exact Option.some_ne_none _)).symm)
      (h₁.band.colour_eq i₁) (h₂.band.colour_eq i₂) (h₁.band.colour_eq i₁) (h₂.band.colour_eq i₂)
      (fun _ _ => trivial) (fun _ _ => trivial) h (fun _ _ => trivial) (fun _ _ => trivial) hs
  have hid : ∀ x : (D₁ ⊕ D₂) ⊕ Bool, Sum.map (Sum.map id id) id x = x := fun x => by
    rcases x with (x | x) | x <;> rfl
  obtain rfl : j' = j := funext fun b => (hid _).symm.trans (hj' b)
  -- the two trees
  obtain ⟨D₁', V₁', E₁', F₁', _, N₁, r₁, bR₁, bn₁, W₁, ι₁, hR₁, hRY₁, AR₁, A₁, x₁', c₁', PR₁, P₁,
      hA₁, hTR₁, hword₁, hcol₁, hobj₁, hleaf₁, hx₁, hc₁, hne₁, hf₁, hbc₁, hbx₁, hloop₁, hwc₁,
      hone₁, hdisc₁⟩ :=
    hS₁.exists_leafTree (h₁.reorient hq₁) (base' := base₁) (fun _ _ => rfl)
      (List.mem_cons_self (a := b₁)) h₁.base_root hi₁ hK₁ hoff₁
  obtain ⟨D₂', V₂', E₂', F₂', _, N₂, r₂, bR₂, bn₂, W₂, ι₂, hR₂, hRY₂, AR₂, A₂, x₂', c₂', PR₂, P₂,
      hA₂, hTR₂, hword₂, hcol₂, hobj₂, hleaf₂, hx₂, hc₂, hne₂, hf₂, hbc₂, hbx₂, hloop₂, hwc₂,
      hone₂, hdisc₂⟩ :=
    hS₂.exists_leafTree (h₂.reorient hq₂) (base' := base₂') hbb ha₂ (by simp [base₂']) hi₂ hK₂
      hoff₂
  have hinj₁ := P₁.injective k
  have hinj₂ := P₂.injective k
  have hjinj₁ : Function.Injective j₁ := h₁.band.cutRim.injective
  have hjinj₂ : Function.Injective j₂ := h₂.band.cutRim.injective
  have hroot₁ : bR₁ (N₁.face x₁') = x₁' :=
    hinj₁ ((hword₁ 0 (Nat.succ_pos _)).trans hx₁.symm)
  obtain rfl : bn₁ = bR₁ := funext fun f => by
    by_cases hf : W₁ f = none
    · rw [hone₁ f hf, hroot₁, hbx₁]
    · exact (hRY₁ f hf).symm
  have hA₁' : ∀ u, A₁ u = AR₁ u := fun u =>
    ((congrArg A₁ (extendedRebase_self q₁ _ _ u)).symm.trans (hA₁ u).symm).trans
      (extendedRebase_self r₁ _ _ _)
  obtain ⟨f₁', hf₁'⟩ : ∃ f, N₁.face x₁' = f := ⟨_, rfl⟩
  rw [hf₁'] at hTR₁ hword₁ hcol₁ hobj₁ hleaf₁ hbx₁
  subst hbx₁
  have hTC :=
    exists_tubeChains π r (h₁.reorient hq₁) hS₁ (h₂.reorient hq₂) hS₂
      (fun a ha => ⟨(hi₁ a).2 (Or.inr ha), hK₁ a ha⟩)
      (fun a ha => ⟨(hi₂ a).2 (Or.inr ha), hK₂ a ha⟩) hoff₁ hoff₂ hT₂ P₁ P₂
      (h₁.band.colour_eq i₁) (h₂.band.colour_eq i₂)
  obtain ⟨hn₁, hn₂, Y₁', hW₁, Y₂', hW₂, c₁, c₂, hcf, hcg, D₀, V₀, E₀, F₀, _, M₀, p₀, bM₀, Z₀, κ₀,
    κn, ln, A₀, A, hic₁, hic₂, PA, QA, hln, hκ, hAval⟩ := hTC
  subst hW₁ hW₂
  obtain rfl : c₁' = c₁ := by
    rw [← hn₁ c₁', ← hn₁ c₁, hinj₁ (hc₁.trans hic₁.symm)]
  obtain rfl : c₂' = c₂ := by
    rw [← hn₂ c₂', ← hn₂ c₂, hinj₂ (hc₂.trans hic₂.symm)]
  set N := tubeMap (sumMap N₁ N₂) ⟨sumBase bn₁ bn₂, face_sumBase hn₁ hn₂⟩
    (Sum.inl_ne_inr (a := c₁') (b := c₂'))
  -- the spine
  have hedge : ∀ u : (D₁ ⊕ D₂) ⊕ Bool,
      Sum.map (Sum.map M₁.edge M₂.edge) (fun _ => PUnit.unit) u ∈ Γ' ↔
        Sum.map (Sum.map M₁.edge M₂.edge) (fun _ => PUnit.unit) u ∈ Γ := fun u =>
    (hΓ' u).trans (by rw [hid])
  have hoffd₁ : ∀ a ∈ U₁ ++ T₁,
      ¬(M₁.face (j₁ a) = disc₁ i₁ ∨ M₁.face (M₁.flip (j₁ a)) = disc₁ i₁) ∧
      ¬(M₁.face (M₁.rot (j₁ a)) = disc₁ i₁ ∨ M₁.face (M₁.flip (M₁.rot (j₁ a))) = disc₁ i₁) :=
    fun a ha => by
      rw [h₁.rot_rim, M₁.flip_flip, h₁.onDisc_iff,
        or_comm (a := M₁.face (M₁.flip (j₁ (S₁.next a))) = disc₁ i₁), h₁.onDisc_iff]
      exact hoff₁ a ha
  have hoffd₂ : ∀ a ∈ U₂ ++ T₂,
      ¬(M₂.face (j₂ a) = disc₂ i₂ ∨ M₂.face (M₂.flip (j₂ a)) = disc₂ i₂) ∧
      ¬(M₂.face (M₂.rot (j₂ a)) = disc₂ i₂ ∨ M₂.face (M₂.flip (M₂.rot (j₂ a))) = disc₂ i₂) :=
    fun a ha => by
      rw [h₂.rot_rim, M₂.flip_flip, h₂.onDisc_iff,
        or_comm (a := M₂.face (M₂.flip (j₂ (S₂.next a))) = disc₂ i₂), h₂.onDisc_iff]
      exact hoff₂ a ha
  have hond₁ : ∀ a ∈ K₁,
      (M₁.face (j₁ a) = disc₁ i₁ ∨ M₁.face (M₁.flip (j₁ a)) = disc₁ i₁) ∧
      (M₁.face (M₁.rot (j₁ a)) = disc₁ i₁ ∨ M₁.face (M₁.flip (M₁.rot (j₁ a))) = disc₁ i₁) :=
    fun a ha => by
      rw [h₁.rot_rim, M₁.flip_flip, h₁.onDisc_iff,
        or_comm (a := M₁.face (M₁.flip (j₁ (S₁.next a))) = disc₁ i₁), h₁.onDisc_iff]
      exact ⟨(hi₁ a).2 (Or.inr ha), hK₁ a ha⟩
  have hond₂ : ∀ a ∈ K₂,
      (M₂.face (j₂ a) = disc₂ i₂ ∨ M₂.face (M₂.flip (j₂ a)) = disc₂ i₂) ∧
      (M₂.face (M₂.rot (j₂ a)) = disc₂ i₂ ∨ M₂.face (M₂.flip (M₂.rot (j₂ a))) = disc₂ i₂) :=
    fun a ha => by
      rw [h₂.rot_rim, M₂.flip_flip, h₂.onDisc_iff,
        or_comm (a := M₂.face (M₂.flip (j₂ (S₂.next a))) = disc₂ i₂), h₂.onDisc_iff]
      exact ⟨(hi₂ a).2 (Or.inr ha), hK₂ a ha⟩
  -- the erased darts are at neither first side of the two discs
  have hbase₁ : ∀ a ∈ U₁ ++ K₁ ++ T₁, j₁ a ≠ base₁.1 (disc₁ i₁) := fun a ha e =>
    (((P₁.mem_range_iff k _).1 ⟨_, hic₁⟩) _ (List.mem_map_of_mem ha)).1 e.symm
  have hbase₂ : ∀ a ∈ U₂ ++ K₂ ++ T₂, j₂ a ≠ base₂'.1 (disc₂ i₂) := fun a ha e =>
    (((P₂.mem_range_iff k _).1 ⟨_, hic₂⟩) _ (List.mem_map_of_mem ha)).1 e.symm
  have hrot₁ : ∀ a ∈ U₁ ++ K₁ ++ T₁,
      tubeRot (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂'.1, face_sumBase base₁.2 base₂'.2⟩
        (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.inl (Sum.inl (j₁ a))) =
        Sum.inl (Sum.inl (M₁.rot (j₁ a))) := fun a ha =>
    tubeRot_of_ne (fun e => hbase₁ a ha (Sum.inl_injective e)) Sum.inl_ne_inr
  have hrot₂ : ∀ a ∈ U₂ ++ K₂ ++ T₂,
      tubeRot (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂'.1, face_sumBase base₁.2 base₂'.2⟩
        (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.inl (Sum.inr (j₂ a))) =
        Sum.inl (Sum.inr (M₂.rot (j₂ a))) := fun a ha =>
    tubeRot_of_ne Sum.inr_ne_inl (fun e => hbase₂ a ha (Sum.inr_injective e))
  set M := tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂'.1, face_sumBase base₁.2 base₂'.2⟩
    (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))
  have hedge₁ : ∀ x, M.edge (Sum.inl (Sum.inl x)) ∈ Γ' ↔
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁) := fun x =>
    (hedge (Sum.inl (Sum.inl x))).trans (hΓ₁ x)
  have hedge₂ : ∀ x, M.edge (Sum.inl (Sum.inr x)) ∈ Γ' ↔
      ¬(M₂.face x = disc₂ i₂ ∨ M₂.face (M₂.flip x) = disc₂ i₂) := fun x =>
    (hedge (Sum.inl (Sum.inr x))).trans (hΓ₂ x)
  have hedget : ∀ b, M.edge (Sum.inr b) ∈ Γ' := fun b => (hedge (Sum.inr b)).2 hΓt
  have hm : ∀ v ∈ ((K₂.map j₂).map Sum.inr ++ (K₁.map j₁).map Sum.inl).map Sum.inl,
      M.edge v ∉ Γ' ∧ M.edge (M.rot v) ∉ Γ' := by
    intro v hv
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨fun e => (hedge₂ _).1 e (hond₂ a ha).1, fun e => ?_⟩
      rw [show M.rot ((Sum.inl ∘ Sum.inr ∘ j₂) a) = _ from hrot₂ a (by simp [ha])] at e
      exact (hedge₂ _).1 e (hond₂ a ha).2
    · refine ⟨fun e => (hedge₁ _).1 e (hond₁ a ha).1, fun e => ?_⟩
      rw [show M.rot ((Sum.inl ∘ Sum.inl ∘ j₁) a) = _ from hrot₁ a (by simp [ha])] at e
      exact (hedge₁ _).1 e (hond₁ a ha).2
  have hlist : ∀ v ∈ ln, M.edge (κ₀ v) ∈ Γ' ∧ M.edge (κ₀ (M₀.rot v)) ∈ Γ' := by
    intro v hv
    have hv' := List.mem_map_of_mem (f := κ₀) hv
    rw [hln] at hv'
    rw [PA.rot_apply]
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map] at hv'
    rcases hv' with (⟨a, ha, e⟩ | ⟨a, ha, e⟩) | ⟨a, ha, e⟩ | ⟨a, ha, e⟩ <;> rw [← e]
    iterate 2
      refine ⟨(hedge₁ _).2 ((hoffd₁ a (by simp [ha])).1), ?_⟩
      rw [show M.rot ((Sum.inl ∘ Sum.inl ∘ j₁) a) = _ from hrot₁ a (by simp [ha])]
      exact (hedge₁ _).2 ((hoffd₁ a (by simp [ha])).2)
    iterate 2
      refine ⟨(hedge₂ _).2 ((hoffd₂ a (by simp [ha])).1), ?_⟩
      rw [show M.rot ((Sum.inl ∘ Sum.inr ∘ j₂) a) = _ from hrot₂ a (by simp [ha])]
      exact (hedge₂ _).2 ((hoffd₂ a (by simp [ha])).2)
  have hκΓ : ∀ u, M.edge (κ₀ (κn u)) ∈ Γ' ↔ u ∉ ({Sum.inl (Sum.inl (bn₁ f₁')),
      Sum.inl (Sum.inl (N₁.flip (bn₁ f₁'))), Sum.inl (Sum.inr (N₂.flip x₂')),
      Sum.inl (Sum.inr x₂')} : Set ((D₁' ⊕ D₂') ⊕ Bool)) := by
    intro u
    rw [hκ]
    rcases u with (u | u) | u
    · refine (hedge₁ _).trans ?_
      rw [hdisc₁]
      simp
    · refine (hedge₂ _).trans ?_
      rw [hdisc₂]
      simp [and_comm]
    · exact iff_of_true (hedget _) (by simp)
  have hbT : bR₂ (N₂.face x₂') = x₂' ↔ b₂ = a₂ := by
    have h0 : ι₂ (bR₂ (N₂.face x₂')) = j₂ b₂ := hword₂ 0 (by
      cases TQ with
      | nil => simp [TreeShape.leaves] at ha₂
      | leaf r => simp [TreeShape.len]
      | spike a r => simp [TreeShape.len])
    exact ⟨fun e => hjinj₂ (h0.symm.trans ((congrArg ι₂ e).trans hx₂)),
      fun e => hinj₂ (h0.trans ((congrArg j₂ e).trans hx₂.symm))⟩
  have hy₀ : κ₀ (κn (if bR₂ (N₂.face x₂') = x₂' then Sum.inr true
      else Sum.inl (Sum.inr (bR₂ (N₂.face x₂'))))) = j' b₀ := by
    rw [hκ, hj₀, if_congr hbT rfl rfl]
    split_ifs
    · rfl
    · exact congrArg (fun x => Sum.inl (Sum.inr x)) (hword₂ 0 (by
        cases TQ with
        | nil => simp [TreeShape.leaves] at ha₂
        | leaf r => simp [TreeShape.len]
        | spike a r => simp [TreeShape.len]))
  have hnone : ∀ u, (sumMap M₁ M₂).face u ≠ Sum.inr (disc₂ i₂) →
      Sum.elim Y₁ Y₂ ((sumMap M₁ M₂).face u) = none →
      tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)
        (M.face (Sum.inl u)) = none := fun u hu hY => by
    rw [show M.face (Sum.inl u) = _ from face_tubeMap_inl _ hu, tubeColours]
    split_ifs <;> [rfl; exact hY]
  have hfull : ∀ x, M.edge x ∈ Γ' →
      tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂) (M.face x) = none ∨
        tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)
          (M.face (M.flip x)) = none := by
    rintro ((x | x) | x) hx
    · by_cases hY : Y₁ (M₁.face x) = none
      · exact Or.inl (hnone _ Sum.inl_ne_inr hY)
      · exact Or.inr (hnone (Sum.inl (M₁.flip x)) Sum.inl_ne_inr (h₁.colour_flip_eq_none hY))
    · have hx' := (hedge₂ x).1 hx
      by_cases hY : Y₂ (M₂.face x) = none
      · exact Or.inl (hnone _ (fun e => hx' (Or.inl (Sum.inr_injective e))) hY)
      · exact Or.inr (hnone (Sum.inr (M₂.flip x)) (fun e => hx' (Or.inr (Sum.inr_injective e)))
          (h₂.colour_flip_eq_none hY))
    · left
      have hv : (M.face (Sum.inr x)).1 = Sum.inl (disc₁ i₁) :=
        (coe_tubeFace _ _ _).trans (if_neg Sum.inl_ne_inr)
      rw [tubeColours, if_pos hv]
  have hv₀ : M.vert (j' b₀) ≠ M.vert (M.flip (j' b₀)) := by
    rw [hj₀]
    split_ifs
    · exact Sum.inr_ne_inl
    · exact fun e => h₂.vert_ne (Sum.inr_injective e)
  -- the grafted shape on the darts of the second tree
  have hgraft : TQ.graft (⇑(N₂.rot⁻¹ * N₂.flip)) x₂' TP (bR₂ (N₂.face x₂')) =
      TQ.graft σ₂ a₂ TP b₂ :=
    TreeShape.graft_eq_of_maps _ _ hinj₂ hjinj₂ hx₂ TP TQ hword₂
  rw [← hgraft] at hT ⊢
  -- colours of the two trees
  set s₁ := ⇑(N₁.rot⁻¹ * N₁.flip)
  set s₂ := ⇑(N₂.rot⁻¹ * N₂.flip)
  set jj₁ := Function.invFun j₁ ∘ ι₁
  set jj₂ := Function.invFun j₂ ∘ ι₂
  set cl₁ : Rm₁ → Center C := fun b =>
    treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
  set cl₂ : Rm₂ → Center C := fun b =>
    treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
  have hjj₁ : ∀ m < (TreeShape.leaf TP).len 0, jj₁ (s₁^[m] (bn₁ f₁')) = σ₁^[m] b₁ := fun m hm => by
    have := hword₁ m hm
    simp only [jj₁, Function.comp_apply]
    rw [this]
    exact Function.leftInverse_invFun hjinj₁ _
  have hjj₂ : ∀ m < TQ.len 0, jj₂ (s₂^[m] (bR₂ (N₂.face x₂'))) = σ₂^[m] b₂ := fun m hm => by
    simp only [jj₂, Function.comp_apply]
    rw [hword₂ m hm]
    exact Function.leftInverse_invFun hjinj₂ _
  have hTP : TP.block s₁ (fun i => treeColour (leftDualColours Y₁' (N₁.face (N₁.flip i))))
      (s₁ (bn₁ f₁')) = TP.block σ₁ cl₁ (σ₁ b₁) := by
    rw [← TreeShape.block_map s₁ σ₁ jj₁ cl₁ TP 0 (i' := σ₁ b₁) fun m hm =>
      hjj₁ (m + 1) (by simp only [TreeShape.len]; omega)]
    refine TreeShape.block_congr s₁ TP _ fun u hu => congrArg treeColour ?_
    refine (mem_leaves_reading (T := TreeShape.leaf TP) (x := bn₁ f₁') hjinj₁
      (cl := fun b => leftDualColours (fun i => some (S₁.colour i)) (d₁ b)) hword₁ hcol₁ ?_).2.2
    exact List.mem_cons_of_mem _ hu
  let z' : D₂' → Center C := fun u => if u = x₂' then
      TP.block s₁ (fun i => treeColour (leftDualColours Y₁' (N₁.face (N₁.flip i))))
        (s₁ (bn₁ f₁'))
    else treeColour (leftDualColours Y₂' (N₂.face (N₂.flip u)))
  have hz'₀ : z' x₂' = _ := if_pos rfl
  have hz' : ∀ u, u ≠ x₂' →
      z' u = treeColour (leftDualColours Y₂' (N₂.face (N₂.flip u))) := fun u hu => if_neg hu
  have hjj₂x : jj₂ x₂' = a₂ := by
    simp only [jj₂, Function.comp_apply, hx₂]
    exact Function.leftInverse_invFun hjinj₂ _
  have hleaves₂ : ∀ u ∈ TQ.leaves s₂ (bR₂ (N₂.face x₂')), treeColour
      (leftDualColours Y₂' (N₂.face (N₂.flip u))) = cl₂ (jj₂ u) ∧
      (u ≠ x₂' → jj₂ u ≠ a₂) := fun u hu => by
    obtain ⟨-, hj₂u, hcu⟩ := mem_leaves_reading (T := TQ) hjinj₂
      (cl := fun b => leftDualColours (fun i => some (S₂.colour i)) (d₂ b)) hword₂ hcol₂ hu
    exact ⟨congrArg treeColour hcu, fun hne e => hne (hinj₂ (hj₂u.symm.trans
      ((congrArg j₂ e).trans hx₂.symm)))⟩
  have hzz : ∀ u ∈ TQ.leaves s₂ (bR₂ (N₂.face x₂')), z (jj₂ u) = z' u := fun u hu => by
    by_cases hux : u = x₂'
    · rw [hux, hjj₂x, hz₀, hz'₀, hTP]
    · rw [hz _ ((hleaves₂ u hu).2 hux), hz' u hux, (hleaves₂ u hu).1]
  obtain ⟨hb', hval⟩ := h'.exists_bandTreeValue_tubeTrees
    (p := tubeOrientation _ (sumOrientation q₁ q₂) (Sum.inl_ne_inr (a := disc₁ i₁)
      (b := disc₂ i₂))) (pair := pair) (b₀ := b₀) (sgn := sgn)
    (bn₁ := ⟨bn₁, hn₁⟩) (bn₂ := ⟨bn₂, hn₂⟩) (Y₁ := Y₁') (Y₂ := Y₂') (f₁ := f₁')
    hdim r hw hTR₁ hTR₂ hleaf₂ hbx₂ (fun c => (hR₂ c).symm) (fun c hc => (hRY₂ c hc).symm)
    hf₁ hne₁ hloop₁ hbc₁ hwc₁
    (fun f hf => (hone₁ f (Option.map_eq_none_iff.2 hf)))
    hf₂ hne₂ hloop₂ hwc₂ (fun f hf => hone₂ f (Option.map_eq_none_iff.2 hf)) hcf hcg π hs' hp PA
    hm QA hlist hκΓ (hln.trans hl.symm) hy₀ hfull hpair hpair' hroot hv₀ hT hz'₀ hz'
  have hbz : TQ.block σ₂ z b₂ = TQ.block s₂ z' (bR₂ (N₂.face x₂')) :=
    (TreeShape.block_map s₂ σ₂ jj₂ z TQ 0 hjj₂).symm.trans
      (TreeShape.block_congr s₂ TQ _ hzz)
  refine ⟨hbz.trans hb', fun u₁ hu₁ u₂ hu₂ => ?_⟩
  -- the values of the two bands
  set v₁ := extendedReorient k M₁ o₁ q₁ base₁.1 (leftDualColours Y₁) u₁
  set v₂ := extendedReorient k M₂ o₂ q₂ base₂.1 (leftDualColours Y₂) u₂
  refine ⟨evalTree k r₁ hTR₁ (AR₁ v₁) ≫ eqToHom (congrArg (·.1) hobj₁),
    evalTree k r₂ hTR₂ (AR₂ v₂) ≫ eqToHom (congrArg (·.1) hobj₂),
    ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, o₁, base₁, Y₁, Γ₁, j₁, disc₁, h₁, q₁, hq₁, ⟨u₁, hu₁⟩,
      fun g θ => rfl, D₁', V₁', E₁', F₁', ‹_›, N₁, r₁, bn₁, leftDualColours Y₁', ι₁, AR₁, _, hTR₁,
      hobj₁, PR₁, rfl⟩,
    ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, o₂, base₂, Y₂, Γ₂, j₂, disc₂, h₂, q₂, hq₂, ⟨u₂, hu₂⟩,
      fun g θ => rfl, D₂', V₂', E₂', F₂', ‹_›, N₂, r₂, bR₂, leftDualColours Y₂', ι₂, AR₂, _, hTR₂,
      hobj₂, PR₂, rfl⟩, fun m hm' η hη₀ hη => ?_⟩
  -- the morphisms at the leaves of the second tree
  have hi₂' : Y₂' (N₂.face (N₂.flip x₂')) = some (S₂.colour i₂) := by rw [hf₂]; exact hcg
  have hi₁' : Y₁' (N₁.face (N₁.flip (bn₁ f₁'))) = some (S₁.colour i₁) := by
    rw [hf₁]; exact hcf
  let m' : (S₂.colour i₂ : Center C) ⟶
      TP.block s₁ (fun i => treeColour (leftDualColours Y₁' (N₁.face (N₁.flip i))))
        (s₁ (bn₁ f₁')) := m ≫ eqToHom hTP.symm
  have hm'' : m'.f = contractLeg π.f (evalTree k r₁ hTR₁ (AR₁ v₁) ≫
      (eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₁' hi₁')) ≫
        (DrinfeldCenter.forget C).map (leafColourIso (S₁.colour i₁)).hom) ▷ _) := by
    show (m ≫ eqToHom hTP.symm).f = _
    rw [Center.comp_f, Center.eqToHom_f, hm']
    refine (contractLeg_eqToHom (congrArg (·.1) ((treeColour_leftDualColours Y₁' hi₁').trans
      (treeColour_leftDualColours (fun i => some (S₁.colour i)) (a := d₁ b₁)
        (congrArg (fun i => some (S₁.colour i)) hd₁)).symm)) (congrArg (·.1) hTP) _ _ _ _).trans ?_
    erw [eqToHom_trans_assoc]
    rfl
  obtain ⟨η', hη'a, hη'o, hP, hQ, hmap⟩ := TreeShape.exists_leafMaps s₂ σ₂ jj₂ TQ hjj₂ hleaf₂ hjj₂x
    (fun u hu => (hleaves₂ u hu).1) hzz (fun u hu => (hleaves₂ u hu).2) hz' hz η hη
  have hη'₀ : (η' x₂').f = eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₂' hi₂')) ≫
      (DrinfeldCenter.forget C).map (leafColourIso (S₂.colour i₂)).hom ≫ m'.f ≫
        eqToHom (congrArg (·.1) hz'₀.symm) := by
    rw [hη'a (congrArg (·.1) ((treeColour_leftDualColours Y₂' hi₂').trans
      (treeColour_leftDualColours (fun i => some (S₂.colour i)) (a := d₂ a₂)
        (congrArg (fun i => some (S₂.colour i)) hd₂)).symm))
      (congrArg (·.1) ((hz₀.trans hTP.symm).trans hz'₀.symm)), hη₀]
    show _ = _ ≫ _ ≫ (m ≫ eqToHom hTP.symm).f ≫ _
    simp only [Center.comp_f, Center.eqToHom_f, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    erw [Category.assoc, Category.assoc, eqToHom_trans]
  -- the band on the tube below
  have hu₁₂ := netUnion_mem_fixedNets (k := k) (h := isUnion_sumMap o₁ o₂ base₁.1 base₂'.1)
    (base₁ := base₁)
    (base₂ := base₂') (base := ⟨sumBase base₁.1 base₂'.1, face_sumBase base₁.2 base₂'.2⟩)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y := Sum.elim Y₁ Y₂) (fun _ => rfl) (fun _ => rfl) r hdim hu₁
    (extendedRebase_mem_fixedNets k (fun f => (base₂.2 f).trans (base₂'.2 f).symm)
      (base_eq_of_leftDualColours_ne_none Y₂ hbb) hu₂)
  have hre := tubeNet_extendedReorient k (sumOrientation o₁ o₂)
    (base := ⟨sumBase base₁.1 base₂'.1, face_sumBase base₁.2 base₂'.2⟩)
    (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)) (Sum.elim Y₁ Y₂) (h₁.band.colour_eq i₁)
    (h₂.band.colour_eq i₂) π r (sumOrientation q₁ q₂)
    (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂'.1) (Y := leftDualColours (Sum.elim Y₁ Y₂))
      (fun _ => rfl) (fun _ => rfl) k u₁ (extendedRebase k o₂
        (fun f => (base₂.2 f).trans (base₂'.2 f).symm)
        (base_eq_of_leftDualColours_ne_none Y₂ hbb) u₂))
  have hre' := hre.trans (congrArg
    (fun t => tubeNet (sumOrientation q₁ q₂) (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))
      (base := ⟨sumBase base₁.1 base₂'.1, face_sumBase base₁.2 base₂'.2⟩)
      (Sum.elim Y₁ Y₂) k (h₁.band.colour_eq i₁) (h₂.band.colour_eq i₂) π r t)
    (netUnion_extendedReorient k (isUnion_sumMap o₁ o₂ base₁.1 base₂'.1)
      (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl)
      (isUnion_sumMap q₁ q₂ base₁.1 base₂'.1) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) u₁ _).symm)
  have hv₂ : extendedRebase k r₂ (fun c => (hR₂ c).symm) (fun c hc => (hRY₂ c hc).symm)
      (A₂ (extendedReorient k M₂ o₂ q₂ base₂'.1 (leftDualColours Y₂)
        (extendedRebase k o₂ (fun f => (base₂.2 f).trans (base₂'.2 f).symm)
          (base_eq_of_leftDualColours_ne_none Y₂ hbb) u₂))) = AR₂ v₂ := by
    refine (congrArg (fun t => extendedRebase k r₂ _ _ (A₂ t))
      (extendedReorient_extendedRebase _ _ _)).trans ?_
    refine (congrArg (fun t => extendedRebase k r₂ _ _ t) (hA₂ v₂).symm).trans ?_
    exact (extendedRebase_trans hR₂ hRY₂ _ _ _).trans (extendedRebase_self r₂ _ _ _)
  have hV := hval _ (tubeNet_mem_fixedNets k (sumOrientation o₁ o₂) Sum.inl_ne_inr
    (Sum.elim Y₁ Y₂) (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ i₂)) (h₁.band.colour_eq i₁)
    (h₂.band.colour_eq i₂) π r hdim hu₁₂) _ _
    ((congrArg (fun t => A (A₀ t)) hre').trans (hAval _ _ _ _ HEq.rfl HEq.rfl)) m'
    (hm''.trans (congrArg (fun t => contractLeg π.f (evalTree k r₁ hTR₁ t ≫ _))
      (hA₁' v₁).symm)) η' hη'₀ hη'o
  refine (congrArg₂ (fun Φ f => IsBandTreeValue k r w S pair b₀ sgn l _ Φ _ f)
    (funext fun g => funext fun θ => ?_) ?_).mp hV
  · refine ((hval' g θ w u₁ u₂).trans ?_).symm
    simp
    rfl
  refine (congrArg (fun t => _ • (evalTree k r₂ hTR₂ t ≫ _)) hv₂).trans ?_
  rw [hmap]
  simp only [Category.assoc, eqToHom_trans, List.length_map, List.length_append]
  erw [eqToHom_trans_assoc]
  have key : ∀ {A B Q : C} (v : 𝟙_ C ⟶ A) (e : A = A) (f : A ⟶ B) (g : B ⟶ Q),
      v ≫ f ≫ g = v ≫ eqToHom e ≫ f ≫ g := by simp
  exact congrArg (_ • ·) (key _ _ _ _)

end ShortProofs.TuraevViroExtended

end
