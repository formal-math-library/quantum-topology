/-
Chains of vertex erasures through the merging of two 2-cells along a loop.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LoopMerge
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeCommute

/-!
# Chains through merges

A linear map is a merge along a side `d` when it takes out the edge of `d`, makes one 2-cell of
the two at that edge and contracts their two vertices along it.  The merge along a loop commutes
with every chain of erasures of vertices off the loop: the chain goes on below, and the merge
along the loop that the chain keeps follows it.

## Main definitions

* `IsMergeAlong`: the merges.

## Main results

* `IsMergeAlong.comp_eraseVertexNet`: a merge and the erasure of a vertex.
* `VertexChain.exists_mergeSquare`: **a chain and a merge along a loop.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']

/-- `L` merges the two 2-cells at `d`: `M'` is on the darts off the edge of `d`, with the merged
2-cell, and `L` puts on it the contraction of the two vertices along `d`. -/
def IsMergeAlong (M : CombinatorialMapB D V E F) (o : Orientation M) (base : F → D)
    (Z : F → Option (Center C)) (M' : CombinatorialMapB D' V' E' F') (o' : Orientation M')
    (base' : F' → D') (Z' : F' → Option (Center C)) (ι : D' → D) (d : D)
    (L : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z') : Prop :=
  Set.range ι = {d, M.flip d}ᶜ ∧ base (M.face d) = d ∧ base (M.face (M.flip d)) = M.flip d ∧
    Z (M.face d) = none ∧ Z (M.face (M.flip d)) = none ∧
    ∃ (em : E' → E) (g : F') (K₁ K₂ : List D)
      (hM : HasMergedCell M M' ι o o' base base' em g (K₁ ++ K₂)) (hg : Z' g = none)
      (hY : ∀ f, f ≠ g → Z (M.face (ι (base' f))) = Z' f),
      walk M d = d :: K₁ ∧ walk M (M.flip d) = M.flip d :: K₂ ∧
        ∀ (X : E → C) (ψ : ∀ f, discSource (Z f) ⟶ boundaryWord M o base X f)
          (p₁ : boundaryWord M o base X (M.face d) = listObj (leg M o X) (d :: K₁))
          (p₂ : boundaryWord M o base X (M.face (M.flip d)) =
            listObj (leg M o X) (M.flip d :: K₂)),
          L (extendedMk k M o base Z X ψ) =
            extendedMk k M' o' base' Z' (fun e => X (em e))
              (hM.vertices hg hY X
                ((hollowVertex Z ψ (M.face (M.flip d)) ≫ eqToHom p₂) ≫
                  contractLeg (legPairing o X d) (hollowVertex Z ψ (M.face d) ≫ eqToHom p₁) ▷
                    listObj (leg M o X) K₂ ≫ (appIso (leg M o X) K₁ K₂).inv) ψ)

variable {k} {D₁ V₁ E₁ F₁ D₁' V₁' E₁' F₁' : Type t} [Finite D₁] [Finite D₁']
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M' : CombinatorialMapB D' V' E' F'} {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'}
  {o : Orientation M} {o₁ : Orientation M₁} {o' : Orientation M'} {o₁' : Orientation M₁'}
  {base : F → D} {base₁ : F₁ → D₁} {base' : F' → D'} {base₁' : F₁' → D₁'}
  {Z : F → Option (Center C)} {Z₁ : F₁ → Option (Center C)} {Z' : F' → Option (Center C)}
  {Z₁' : F₁' → Option (Center C)} {κ : D₁ → D} {v : D} {ι : D' → D} {d : D} {ι₁ : D₁' → D₁}
  {d₁ : D₁} {L : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
  {L₁ : extendedSpace k C M₁ o₁ base₁ Z₁ →ₗ[k] extendedSpace k C M₁' o₁' base₁' Z₁'}

/-- **A merge and the erasure of a vertex off its side commute.** -/
theorem IsMergeAlong.comp_eraseVertexNet (hL : IsMergeAlong k M o base Z M' o' base' Z' ι d L)
    (hL₁ : IsMergeAlong k M₁ o₁ base₁ Z₁ M₁' o₁' base₁' Z₁' ι₁ d₁ L₁)
    (h : M.IsVertexErasure M₁ κ v) (ho : ∀ x, o₁.1 x = o.1 (κ x))
    (hbase : ∀ f, base (M.face (κ (base₁ f))) = κ (base₁ f))
    (hbase₁ : ∀ f, M₁.face (base₁ f) = f) (hY₀ : ∀ f, Z (M.face (κ (base₁ f))) = Z₁ f)
    (hd : κ d₁ = d) (hm : isMerged M κ v d₁ = false) :
    ∃ (κ' : D₁' → D') (v' : D') (h' : M'.IsVertexErasure M₁' κ' v')
      (ho' : ∀ x, o₁'.1 x = o'.1 (κ' x))
      (hbase' : ∀ f, base' (M'.face (κ' (base₁' f))) = κ' (base₁' f))
      (hb' : ∀ f, M₁'.face (base₁' f) = f)
      (hY' : ∀ f, Z' (M'.face (κ' (base₁' f))) = Z₁' f),
      (∀ x, ι (κ' x) = κ (ι₁ x)) ∧ ι v' = v ∧ ∀ z,
        extendedEraseVertexNet k h' ho' hbase' hb' hY' (L z) =
          L₁ (extendedEraseVertexNet k h ho hbase hbase₁ hY₀ z) := by
  obtain ⟨hr, hb₁, hb₂, -, -, em, g, K₁, K₂, hM, hg, hY, hw₁, hw₂, hf⟩ := hL
  obtain ⟨hr₁, hb₁', hb₂', hn₁, hn₂, em₁, g₁, K₁', K₂', hM₁, hg₁, hY₁, hw₁', hw₂', hf₁⟩ := hL₁
  obtain ⟨κ', v', h', hsq, hv, hrv, ho', hbase', hnew, hY'⟩ :=
    hM.exists_vertexSquare hM₁ h ho hbase hbase₁ hd hm hr hr₁ hb₁ hb₂ hw₁ hw₂ hw₁' hw₂' hY₀ hg hg₁
      hY hY₁
  refine ⟨κ', v', h', ho', hbase', hM₁.face_base, hY', hsq, hv, fun z => ?_⟩
  suffices key : extendedEraseVertexNet k h' ho' hbase' hM₁.face_base hY' ∘ₗ L =
      L₁ ∘ₗ extendedEraseVertexNet k h ho hbase hbase₁ hY₀ from LinearMap.congr_fun key z
  refine extendedHom_ext fun X ψ => ?_
  have hK : K₁ ++ K₂ = (K₁' ++ K₂').flatMap fun y => sides M (isMerged M κ v y) (κ y) := by
    rw [List.flatMap_append, eq_flatMap_of_walk h hd hm hw₁ hw₁',
      eq_flatMap_of_walk h (apply_flip_of_isMerged_eq_false h hd hm)
        ((isMerged_flip h d₁).trans hm) hw₂ hw₂']
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    hf X ψ (by rw [boundaryWord, hb₁, hw₁]) (by rw [boundaryWord, hb₂, hw₂]),
    hM.eraseVertexNet_vertices hM₁ h h' ho ho' hsq hv hrv k hbase hbase' hnew hY₀ hg hg₁ hY hY₁
      hY' X ψ hK,
    extendedEraseVertexNet_mk,
    hf₁ _ _ (by rw [boundaryWord, hb₁', hw₁']) (by rw [boundaryWord, hb₂', hw₂'])]
  rw [contractLeg_restrict_wordIso h ho hbase hY₀ hd hm hb₁' hb₂' hn₁ hn₂ hw₁ hw₂ hw₁' hw₂']

variable [IsAlgClosed k] [MonoidalLinear k C]

/-- **A chain and a merge along a loop that it keeps.** -/
theorem VertexChain.exists_mergeSquare {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {Dn Vn En Fn : Type t} [Finite Dn] {N : CombinatorialMapB Dn Vn En Fn} {p : Orientation N}
    {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {c : Fn → Dn}
    {W : Fn → Option (Center C)} {κ : Dn → D} {l : List D}
    {A : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C N p c W}
    {L : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
    (Q : VertexChain k M o base Z N p c W κ l A) (hbase : ∀ f, M.face (base f) = f)
    (hZ : ∃ Y : F → Option (Center C), Z = leftDualColours Y)
    (hL : IsMergeAlong k M o base Z M' o' base' Z' ι d L)
    (hloop : M.vert (M.flip d) = M.vert d) (hne : M.face d ≠ M.face (M.flip d))
    (hd : d ∈ Set.range κ) (hd' : M.flip d ∈ Set.range κ)
    (hK : ∃ x ∈ Set.range κ, (M.face x = M.face d ∨ M.face x = M.face (M.flip d)) ∧
      M.vert x ≠ M.vert d) :
    ∃ (Dm Vm Em Fm : Type t) (_ : Finite Dm) (N' : CombinatorialMapB Dm Vm Em Fm)
      (p' : Orientation N') (c' : Fm → Dm) (W' : Fm → Option (Center C)) (κ' : Dm → D')
      (ι' : Dm → Dn) (d' : Dn) (l' : List D')
      (A' : extendedSpace k C M' o' base' Z' →ₗ[k] extendedSpace k C N' p' c' W')
      (L' : extendedSpace k C N p c W →ₗ[k] extendedSpace k C N' p' c' W'),
      VertexChain k M' o' base' Z' N' p' c' W' κ' l' A' ∧
        IsMergeAlong k N p c W N' p' c' W' ι' d' L' ∧ κ d' = d ∧
        (∀ x, ι (κ' x) = κ (ι' x)) ∧ l'.map ι = l ∧ ∀ z, A' (L z) = L' (A z) := by
  induction Q generalizing D' V' E' F' M' o' base' Z' with
  | refl =>
    exact ⟨_, _, _, _, ‹_›, M', o', base', Z', id, ι, d, [], LinearMap.id, L, .refl .., hL, rfl,
      fun _ => rfl, rfl, fun _ => rfl⟩
  | step h ho hbase₀ hbase₁ hY Q₁ ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ Dn Vn En Fn _ _ _ M M₁ N o o₁ p base base₁ c Z Z₁ W κ v κ₂ l A _
    obtain ⟨Y, rfl⟩ := hZ
    obtain rfl : Z₁ = leftDualColours fun f => Y (M.face (κ (base₁ f))) :=
      funext fun f => (hY f).symm
    obtain ⟨y, hy⟩ := hd
    obtain ⟨y', hy'⟩ := hd'
    have hm : isMerged M κ v (κ₂ y) = false := by
      rw [Bool.eq_false_iff, Ne, isMerged_eq_true_iff]
      rintro (e | e)
      · exact h.ne_left (κ₂ y') (by rw [← Function.comp_apply (f := κ), hy', ← hy,
          Function.comp_apply, e, M.flip_flip])
      · exact h.ne_right (κ₂ y') (by rw [← Function.comp_apply (f := κ), hy', ← hy,
          Function.comp_apply, e, M.flip_flip])
    have hy₀ : κ (κ₂ y) = d := hy
    have hfl : κ (M₁.flip (κ₂ y)) = M.flip d := apply_flip_of_isMerged_eq_false h hy₀ hm
    obtain ⟨-, hb₁, hb₂, hn₁, hn₂, -⟩ := id hL
    have hfirst : ∀ z, base (M.face (κ z)) = κ (base₁ (M₁.face z)) := fun z => by
      rw [← hbase₀, (h.face_eq_iff _ _).1 (hbase₁ (M₁.face z))]
    have hcol : ∀ z, leftDualColours (fun f => Y (M.face (κ (base₁ f)))) (M₁.face z) =
        leftDualColours Y (M.face (κ z)) := fun z => by
      rw [← hY, (h.face_eq_iff _ _).1 (hbase₁ (M₁.face z))]
    have hnone : ∀ z, leftDualColours Y (M.face (κ z)) = none →
        Y (M.face (κ (base₁ (M₁.face z)))) = none := fun z hz => by
      have := (hcol z).trans hz
      exact Option.map_eq_none_iff.1 this
    have hw : ∀ z, walk M₁ z = z :: (walk M₁ z).tail := fun z =>
      CombinatorialMapB.iterate_eq_cons_tail _ _ (Function.minimalPeriod_pos_of_mem_periodicPts
        ((M₁.rot⁻¹ * M₁.flip).injective.mem_periodicPts z))
    have hloop₁ : M₁.vert (M₁.flip (κ₂ y)) = M₁.vert (κ₂ y) :=
      (h.vert_eq_iff _ _).2 (by rw [hfl, hy₀, hloop])
    have hne₁ : M₁.face (κ₂ y) ≠ M₁.face (M₁.flip (κ₂ y)) := by
      rw [Ne, h.face_eq_iff, hfl, hy₀]
      exact hne
    obtain ⟨x, ⟨u, hu⟩, hxf, hxv⟩ := hK
    have hxv₁ : M₁.vert (κ₂ u) ≠ M₁.vert (κ₂ y) := by
      rw [Ne, h.vert_eq_iff, hy₀]
      exact (show κ (κ₂ u) = x from hu) ▸ hxv
    have hxf₁ : M₁.face (κ₂ u) = M₁.face (κ₂ y) ∨
        M₁.face (κ₂ u) = M₁.face (M₁.flip (κ₂ y)) := by
      rw [h.face_eq_iff, h.face_eq_iff, hfl, hy₀]
      exact (show κ (κ₂ u) = x from hu) ▸ hxf
    have hK₁ : ∃ z ∈ (walk M₁ (κ₂ y)).tail ++ (walk M₁ (M₁.flip (κ₂ y))).tail,
        M₁.vert z ≠ M₁.vert (κ₂ y) := by
      refine ⟨κ₂ u, ?_, hxv₁⟩
      rcases hxf₁ with e | e
      · have hmem := (mem_walk_iff M₁ (κ₂ y) (κ₂ u)).2 e
        rw [hw, List.mem_cons] at hmem
        exact List.mem_append_left _ (hmem.resolve_left fun e => hxv₁ (by rw [e]))
      · have hmem := (mem_walk_iff M₁ _ (κ₂ u)).2 e
        rw [hw, List.mem_cons] at hmem
        exact List.mem_append_right _ (hmem.resolve_left fun e => hxv₁ (by rw [e, hloop₁]))
    obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, base₂, Y₂, ι₁, em₁, g₁, hM₁, hg₁, hY₂, L₁, hr₁, -, hf₁,
        -⟩ :=
      exists_loopMerge k (C := C) (M := M₁) (o := o₁) (base := ⟨base₁, hbase₁⟩)
        (Y := fun f => Y (M.face (κ (base₁ f)))) (Γ := ∅) hdim hloop₁ hne₁
        (hnone _ (by rw [hy₀]; exact hn₁)) (hnone _ (by rw [hfl]; exact hn₂))
        (h.injective (by rw [← hfirst, hy₀, hb₁])) (h.injective (by rw [← hfirst, hfl, hb₂]))
        (fun e => e) (hw _) (hw _) hK₁
    have hL₁ : IsMergeAlong k M₁ o₁ base₁ (leftDualColours fun f => Y (M.face (κ (base₁ f))))
        M₂ o₂ base₂.1 (leftDualColours Y₂) ι₁ (κ₂ y) L₁ :=
      ⟨hr₁, h.injective (by rw [← hfirst, hy₀, hb₁]), h.injective (by rw [← hfirst, hfl, hb₂]),
        by rw [hcol, hy₀, hn₁], by rw [hcol, hfl, hn₂],
        em₁, g₁, _, _, hM₁, hg₁, hY₂, hw _, hw _, hf₁⟩
    obtain ⟨κ', v', h', ho', hbase', hb', hY', hsq, hv', heq₁⟩ :=
      hL.comp_eraseVertexNet hL₁ h ho hbase₀ hbase₁ hY hy₀ hm
    have hfl' : κ₂ y' = M₁.flip (κ₂ y) := h.injective (hy'.trans hfl.symm)
    obtain ⟨Dp, Vp, Ep, Fp, _, N', p', c', W', κ₃, ι', d', l', A', L', hA', hL', hd₂, hsq₂, hl,
        heq⟩ := ih hbase₁ ⟨_, rfl⟩ hL₁ hloop₁ hne₁ ⟨y, rfl⟩ ⟨y', hfl'⟩
          ⟨κ₂ u, ⟨u, rfl⟩, hxf₁, hxv₁⟩
    refine ⟨Dp, Vp, Ep, Fp, ‹_›, N', p', c', W', κ' ∘ κ₃, ι', d', v' :: l'.map κ',
      A' ∘ₗ extendedEraseVertexNet k h' ho' hbase' hb' hY', L',
      .step h' ho' hbase' hb' hY' hA', hL', ?_, fun x => (hsq _).trans (congrArg κ (hsq₂ x)), ?_,
      fun z => ?_⟩
    · exact (congrArg κ hd₂).trans hy₀
    · rw [← hl, List.map_cons, hv', List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun z _ => hsq z)
    · exact (congrArg A' (heq₁ z)).trans (heq _)

end ShortProofs.TuraevViroExtended

end
