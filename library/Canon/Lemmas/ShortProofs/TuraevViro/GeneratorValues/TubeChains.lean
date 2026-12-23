/-
The chains of two bands under a tube, the two circles first.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CircleChain
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainSwap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainTube

/-!
# Two chains under a tube

Two decompositions with a band carry chains that leave their trees.  On the tube between a disc of
the one and a disc of the other the two chains make one, which may erase the vertices on the two
circles first and does on two coloured graphs side by side what the two chains do on each.

## Main results

* `exists_tubeChains`: **the two parts of the chain on the tube.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {Rm₁ κ₁ Rm₂ κ₂ : Type t} [Finite Rm₁] [Finite Rm₂] {S₁ : BandShape C Rm₁ κ₁}
  {S₂ : BandShape C Rm₂ κ₂} {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ : Rm₂}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₁' V₁' E₁' F₁' D₂' V₂' E₂' F₂' : Type t}
  [Finite D₁] [Finite D₂] [Finite D₁'] [Finite D₂']
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N₁ : CombinatorialMapB D₁' V₁' E₁' F₁'} {N₂ : CombinatorialMapB D₂' V₂' E₂' F₂'}
  {o₁ q₁ : Orientation M₁} {o₂ q₂ : Orientation M₂} {r₁ : Orientation N₁} {r₂ : Orientation N₂}
  {baseR₁ base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {baseR₂ base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}} {bn₁ : F₁' → D₁'} {bn₂ : F₂' → D₂'}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {W₁ : F₁' → Option (Center C)}
  {W₂ : F₂' → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂} {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂}
  {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂} {ι₁ : D₁' → D₁} {ι₂ : D₂' → D₂}
  {U₁ K₁ T₁ : List Rm₁} {U₂ K₂ T₂ : List Rm₂} {TP TQ : TreeShape} {σ₁ p₁ : Rm₁ → Rm₁}
  {σ₂ p₂ : Rm₂ → Rm₂} {d₁ : Rm₁ → κ₁} {d₂ : Rm₂ → κ₂} {i₁ : κ₁} {i₂ : κ₂}
  {A₁ : extendedSpace k C M₁ q₁ base₁.1 (leftDualColours Y₁) →ₗ[k]
    extendedSpace k C N₁ r₁ bn₁ W₁}
  {A₂ : extendedSpace k C M₂ q₂ base₂.1 (leftDualColours Y₂) →ₗ[k]
    extendedSpace k C N₂ r₂ bn₂ W₂}
  {z₁ z₂ : Center C} (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

open Classical in
/-- **The chains of two bands under a tube, the circles of its two discs first.** -/
theorem exists_tubeChains
    (h₁ : IsOneCellBand k S₁ pair₁ b₁ M₁ o₁ baseR₁ Y₁ Γ₁ j₁ disc₁)
    (hS₁ : IsTreePathShape S₁ pair₁ (U₁ ++ K₁ ++ T₁) b₁ TP σ₁ p₁ d₁)
    (h₂ : IsOneCellBand k S₂ pair₂ b₂ M₂ o₂ baseR₂ Y₂ Γ₂ j₂ disc₂)
    (hS₂ : IsTreePathShape S₂ pair₂ (U₂ ++ K₂ ++ T₂) b₂ TQ σ₂ p₂ d₂)
    (hK₁ : ∀ a ∈ K₁, a ∈ S₁.side i₁ ∧ S₁.next a ∈ S₁.side i₁)
    (hK₂ : ∀ a ∈ K₂, a ∈ S₂.side i₂ ∧ S₂.next a ∈ S₂.side i₂)
    (hoff₁ : ∀ a ∈ U₁ ++ T₁, a ∉ S₁.side i₁ ∧ S₁.next a ∉ S₁.side i₁)
    (hoff₂ : ∀ a ∈ U₂ ++ T₂, a ∉ S₂.side i₂ ∧ S₂.next a ∉ S₂.side i₂) (hT₂ : T₂ ≠ [])
    (P₁ : VertexChain k M₁ q₁ base₁.1 (leftDualColours Y₁) N₁ r₁ bn₁ W₁ ι₁
      ((U₁ ++ K₁ ++ T₁).map j₁) A₁)
    (P₂ : VertexChain k M₂ q₂ base₂.1 (leftDualColours Y₂) N₂ r₂ bn₂ W₂ ι₂
      ((U₂ ++ K₂ ++ T₂).map j₂) A₂)
    (hf : Y₁ (disc₁ i₁) = some z₁) (hg : Y₂ (disc₂ i₂) = some z₂) :
    ∃ (hn₁ : ∀ f, N₁.face (bn₁ f) = f) (hn₂ : ∀ f, N₂.face (bn₂ f) = f)
      (Y₁' : F₁' → Option (Center C)) (_ : W₁ = leftDualColours Y₁')
      (Y₂' : F₂' → Option (Center C)) (_ : W₂ = leftDualColours Y₂') (c₁ : F₁') (c₂ : F₂')
      (hf' : Y₁' c₁ = some z₁) (hg' : Y₂' c₂ = some z₂)
      (D₀ V₀ E₀ F₀ : Type t) (_ : Finite D₀) (M₀ : CombinatorialMapB D₀ V₀ E₀ F₀)
      (p₀ : Orientation M₀) (base₀ : F₀ → D₀) (Z₀ : F₀ → Option (Center C))
      (κ₀ : D₀ → (D₁ ⊕ D₂) ⊕ Bool) (κn : (D₁' ⊕ D₂') ⊕ Bool → D₀) (ln : List D₀)
      (A₀ : extendedSpace k C
          (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
            (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)))
          (tubeOrientation _ (sumOrientation q₁ q₂) Sum.inl_ne_inr)
          (tubeBase _ _ Sum.inl_ne_inr).1
          (leftDualColours (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂))
            (Sum.elim Y₁ Y₂))) →ₗ[k]
        extendedSpace k C M₀ p₀ base₀ Z₀)
      (A : extendedSpace k C M₀ p₀ base₀ Z₀ →ₗ[k] extendedSpace k C
          (tubeMap (sumMap N₁ N₂) ⟨sumBase bn₁ bn₂, face_sumBase hn₁ hn₂⟩
            (Sum.inl_ne_inr (a := c₁) (b := c₂)))
          (tubeOrientation _ (sumOrientation r₁ r₂) Sum.inl_ne_inr)
          (tubeBase _ _ Sum.inl_ne_inr).1
          (leftDualColours (tubeColours (Sum.inl c₁) (Sum.inr c₂) (Sum.elim Y₁' Y₂')))),
      ι₁ (bn₁ c₁) = base₁.1 (disc₁ i₁) ∧ ι₂ (bn₂ c₂) = base₂.1 (disc₂ i₂) ∧
      VertexChain k _ _ _ _ M₀ p₀ base₀ Z₀ κ₀
          (((K₂.map j₂).map Sum.inr ++ (K₁.map j₁).map Sum.inl).map Sum.inl) A₀ ∧
      VertexChain k M₀ p₀ base₀ Z₀ _ _ _ _ κn ln A ∧
      ln.map κ₀ = (((U₁ ++ T₁).map j₁).map Sum.inl ++
        ((U₂ ++ T₂).map j₂).map Sum.inr).map Sum.inl ∧
      (∀ x, κ₀ (κn x) = Sum.map (Sum.map ι₁ ι₂) id x) ∧
      ∀ (u₁ : extendedSpace k C M₁ q₁ base₁.1 (leftDualColours Y₁))
        (u₂ : extendedSpace k C M₂ q₂ base₂.1 (leftDualColours Y₂))
        (y₁ : extendedSpace k C N₁ r₁ bn₁ (leftDualColours Y₁'))
        (y₂ : extendedSpace k C N₂ r₂ bn₂ (leftDualColours Y₂')),
        HEq (A₁ u₁) y₁ → HEq (A₂ u₂) y₂ →
        A (A₀ (tubeNet (sumOrientation q₁ q₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
          (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ i₂)) hf hg π r
          (netUnion (isUnion_sumMap q₁ q₂ base₁.1 base₂.1) (Y := leftDualColours (Sum.elim Y₁ Y₂))
            (fun _ => rfl) (fun _ => rfl) k u₁ u₂))) =
          tubeNet (base := ⟨sumBase bn₁ bn₂, face_sumBase hn₁ hn₂⟩) (sumOrientation r₁ r₂)
            Sum.inl_ne_inr (Sum.elim Y₁' Y₂') k (f := Sum.inl c₁) (g := Sum.inr c₂) hf' hg' π r
            (netUnion (isUnion_sumMap r₁ r₂ bn₁ bn₂) (Y := leftDualColours (Sum.elim Y₁' Y₂'))
              (fun _ => rfl) (fun _ => rfl) k y₁ y₂) := by
  -- the circles alone
  obtain ⟨_, _, _, _, _, C₁, oC₁, bC₁, ZC₁, μ₁, B₁, PC₁⟩ := hS₁.exists_circleChain h₁ hK₁ hoff₁ P₁
  obtain ⟨_, _, _, _, _, C₂, oC₂, bC₂, ZC₂, μ₂, B₂, PC₂⟩ := hS₂.exists_circleChain h₂ hK₂ hoff₂ P₂
  obtain ⟨_, _, _, LC₁, PC₁', -⟩ := PC₁.exists_sum_left base₁.2 Y₁ rfl M₂ q₂ base₂ Y₂
  obtain ⟨_, _, _, LC₂, PC₂', -⟩ := PC₂.exists_sum_right base₂.2 Y₂ rfl M₁ q₁ base₁ Y₁
  -- the two chains side by side
  obtain ⟨hn₁, Ya, rfl, La, Pa, hLa⟩ := P₁.exists_sum_left base₁.2 Y₁ rfl M₂ q₂ base₂ Y₂
  obtain ⟨hn₂, Yb, rfl, Lb, Pb, hLb⟩ :=
    P₂.exists_sum_right base₂.2 Y₂ rfl N₁ r₁ ⟨bn₁, hn₁⟩ Ya
  have PS := Pa.trans Pb
  rw [Sum.map_comp_map, Function.comp_id, Function.id_comp] at PS
  have hlift : ∀ l : List D₂, (l.map Sum.inr).map (Sum.map ι₁ id) = l.map Sum.inr := fun l => by
    rw [List.map_map]
    rfl
  rw [hlift] at PS
  -- the circles first
  let L : List Rm₁ → List (D₁ ⊕ D₂) := fun l => (l.map j₁).map Sum.inl
  let R : List Rm₂ → List (D₁ ⊕ D₂) := fun l => (l.map j₂).map Sum.inr
  have hsep₁ : ∀ v ∈ L K₁, ∀ u ∈ L U₁, ∀ x ∈ [v, (sumMap M₁ M₂).flip v,
      (sumMap M₁ M₂).flip ((sumMap M₁ M₂).rot v)], x ≠ u ∧ x ≠ (sumMap M₁ M₂).rot u := by
    intro v hv u hu
    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
    have := h₁.sep_circle hK₁ hoff₁ v hv' u hu'
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, sumMap,
      Equiv.Perm.sumCongr_apply, Sum.map_inl, ne_eq, Sum.inl.injEq] at this ⊢
    exact this
  obtain ⟨T', PS₁, hT'⟩ := VertexChain.exists_swap (a := L U₁) (b := L K₁)
    (c := L T₁ ++ (R U₂ ++ (R K₂ ++ R T₂)))
    (by simpa [L, R, List.map_append, List.append_assoc] using PS) (by simp [R, hT₂]) PC₁' hsep₁
  have hsep₂ : ∀ v ∈ R K₂, ∀ u ∈ L K₁ ++ L U₁ ++ L T₁ ++ R U₂, ∀ x ∈ [v, (sumMap M₁ M₂).flip v,
      (sumMap M₁ M₂).flip ((sumMap M₁ M₂).rot v)], x ≠ u ∧ x ≠ (sumMap M₁ M₂).rot u := by
    intro v hv u hu
    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
    simp only [L, List.mem_append, List.mem_map] at hu
    rcases hu with ((⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | ⟨u, -, rfl⟩) | hu
    iterate 3 simp [sumMap]
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
    have := h₂.sep_circle hK₂ hoff₂ v hv' u hu'
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, sumMap,
      Equiv.Perm.sumCongr_apply, Sum.map_inr, ne_eq, Sum.inr.injEq] at this ⊢
    exact this
  obtain ⟨T'', PS₂, hT''⟩ := VertexChain.exists_swap (a := L K₁ ++ L U₁ ++ L T₁ ++ R U₂)
    (b := R K₂) (c := R T₂) (by simpa [List.append_assoc] using PS₁) (by simp [R, hT₂]) PC₂' hsep₂
  -- under the tube
  obtain ⟨_, Y', hY', f', g', hne, hf', hg', Lt, hif, hig, Pt, hLt⟩ :=
    PS₂.exists_tube (face_sumBase base₁.2 base₂.2) (Sum.elim Y₁ Y₂) rfl
      (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)) π r hf hg
  obtain ⟨c₁, rfl⟩ : ∃ c, Sum.inl c = f' := by
    rcases f' with c | c
    · exact ⟨c, rfl⟩
    · exact absurd hif Sum.inr_ne_inl
  obtain ⟨c₂, rfl⟩ : ∃ c, Sum.inr c = g' := by
    rcases g' with c | c
    · exact absurd hig Sum.inl_ne_inr
    · exact ⟨c, rfl⟩
  obtain ⟨Y₁', Y₂', rfl⟩ : ∃ A B, Sum.elim A B = Y' := ⟨_, _, Sum.elim_comp_inl_inr Y'⟩
  have e₁ : leftDualColours Ya = leftDualColours Y₁' := funext fun a => congrFun hY' (Sum.inl a)
  have e₂ : leftDualColours Yb = leftDualColours Y₂' := funext fun a => congrFun hY' (Sum.inr a)
  obtain ⟨D₀, V₀, E₀, F₀, _, M₀, p₀, base₀, Z₀, κ₀, κn, ln, A₀, A, PA, PB, hln, hκ, hA⟩ :=
    Pt.exists_split ((R K₂ ++ L K₁).map Sum.inl) ((L U₁ ++ L T₁ ++ (R U₂ ++ R T₂)).map Sum.inl)
      (by simp [List.map_append, List.append_assoc])
  refine ⟨hn₁, hn₂, Y₁', e₁, Y₂', e₂, c₁, c₂, hf', hg', D₀, V₀, E₀, F₀, ‹_›, M₀, p₀, base₀, Z₀,
    κ₀, κn, ln, A₀, A, Sum.inl_injective hif, Sum.inr_injective hig, PA, PB,
    by rw [hln]; simp [L, R, List.map_append, List.append_assoc], fun x => (hκ x).symm,
    fun u₁ u₂ y₁ y₂ hu₁ hu₂ => (hA _).symm.trans (hLt _ _ _ HEq.rfl ?_)⟩
  have key : ∀ (Za : F₁' → Option (Center C)) (Zb : F₂' → Option (Center C))
      (Z Z' : F₁' ⊕ F₂' → Option (Center C)) (ha : ∀ a, Za a = Z (Sum.inl a))
      (hb : ∀ a, Zb a = Z (Sum.inr a)) (Za' : F₁' → Option (Center C))
      (Zb' : F₂' → Option (Center C)) (ha' : ∀ a, Za' a = Z' (Sum.inl a))
      (hb' : ∀ a, Zb' a = Z' (Sum.inr a)) (x₁ : extendedSpace k C N₁ r₁ bn₁ Za)
      (x₂ : extendedSpace k C N₂ r₂ bn₂ Zb) (y₁ : extendedSpace k C N₁ r₁ bn₁ Za')
      (y₂ : extendedSpace k C N₂ r₂ bn₂ Zb'), Za = Za' → Zb = Zb' → Z = Z' → HEq x₁ y₁ →
      HEq x₂ y₂ → HEq (netUnion (isUnion_sumMap r₁ r₂ bn₁ bn₂) ha hb k x₁ x₂)
        (netUnion (isUnion_sumMap r₁ r₂ bn₁ bn₂) ha' hb' k y₁ y₂) := by
    intro Za Zb Z Z' ha hb Za' Zb' ha' hb' x₁ x₂ y₁ y₂ e e' e'' h h'
    subst e e' e''
    obtain rfl := eq_of_heq h
    obtain rfl := eq_of_heq h'
    rfl
  rw [hT'' _, hT' _, LinearMap.comp_apply, hLa u₁ u₁ (A₁ u₁) u₂ HEq.rfl HEq.rfl,
    hLb (A₁ u₁) u₂ u₂ (A₂ u₂) HEq.rfl HEq.rfl]
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₂ hY' hu₁ hu₂

end ShortProofs.TuraevViroExtended

end
