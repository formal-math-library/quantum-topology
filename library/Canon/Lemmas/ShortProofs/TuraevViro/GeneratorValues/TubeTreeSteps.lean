/-
The steps of the cell left by merging a tube between two trees twice.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.WalkTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergedCell
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeParts
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeTransport
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeWords

/-!
# The steps along the cell of a tube between two trees

A tube joins the disc of the first leaf `b` of a tree sphere to the disc of a leaf `a` of another
one.  Merging along the loop of `b` and then along that of `a` leaves one cell; on the darts of
the decomposition with the tube it steps as the word of the second tree with the rest of the first
one grafted at `a` between the two sides of the new edge.

## Main results

* `exists_tubeSteps`: the statement.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet
open ShortProofs.TuraevViro (CellEmbedding)
open TuraevViro.Excision (leftDualColours)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F D' V' E' F' D'' V'' E'' F'' : Type t}
  [Finite D₁] [Finite D₂] [Finite D] [Finite D'] [Finite D'']
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁} {b₁ : F₁ → D₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂}
  {b₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}} {bT : F₂ → D₂}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {ι₁ : CellEmbedding M₁ o₁ b₁ M o base.1} {ι₂ : CellEmbedding M₂ o₂ b₂.1 M o base.1}
  {f g : F} {h : f ≠ g} {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'}
  {base' baseB : F' → D'} {M'' : CombinatorialMapB D'' V'' E'' F''} {o'' : Orientation M''}
  {base'' baseR : F'' → D''} {ι : D' → D ⊕ Bool} {ι' : D'' → D'} {em : E' → E ⊕ PUnit.{t + 1}}
  {em' : E'' → E'} {g₁ : F'} {g₂ : F''} {d' : D'} {H₁ H₂ : List D'} {TP TQ : TreeShape} {b : D₁}
  {a₂ : D₂} {Z₂ : F₂ → Option (Center C)} {f₂ : F₂}

open Classical in
/-- **The steps of the cell of a tube between two trees.** -/
theorem exists_tubeSteps (hS₂ : IsTreeSphere M₂ bT Z₂ f₂ TQ)
    (hl₂ : a₂ ∈ TQ.leaves (⇑(M₂.rot⁻¹ * M₂.flip)) (bT f₂)) (hb₂ : b₂.1 f₂ = a₂)
    (hU : CellEmbedding.IsUnion ι₁ ι₂) {c₁ : F₁} (hf : ι₁.face c₁ = f)
    (hg : ι₂.face (M₂.face (M₂.flip a₂)) = g)
    (hM : HasMergedCell (tubeMap M base h) M' ι (tubeOrientation base o h) o'
      (tubeBase M base h).1 base' em g₁
      ((List.iterate (⇑(M₁.rot⁻¹ * M₁.flip)) ((M₁.rot⁻¹ * M₁.flip) b) (TP.len 0)).map
          (fun x => Sum.inl (ι₁.dart x)) ++
        [Sum.inr false, Sum.inl (ι₂.dart (M₂.flip a₂)), Sum.inr true]))
    (hM' : HasMergedCell M' M'' ι' o' o'' baseB base'' em' g₂ (H₁ ++ H₂))
    (hd : ι d' = Sum.inl (ι₂.dart (M₂.flip a₂))) (hold : M'.face (M'.flip d') ≠ g₁)
    (hf' : baseB (M'.face (M'.flip d')) = M'.flip d')
    (hoff : baseB (M'.face (M'.flip d')) = base' (M'.face (M'.flip d')))
    (hwd' : walk M' d' = d' :: H₁) (hwf' : walk M' (M'.flip d') = M'.flip d' :: H₂)
    (hrange : M'.flip d' ∉ Set.range ι')
    (hR : ι (ι' (baseR g₂)) =
      if bT f₂ = a₂ then Sum.inr true else Sum.inl (ι₂.dart (bT f₂))) :
    ι (M'.flip d') = Sum.inl (ι₂.dart a₂) ∧
    ∃ (σ σ₂ : D ⊕ Bool → D ⊕ Bool) (P₁ P₂ : List D₂),
      walk M₂ (bT f₂) = P₁ ++ a₂ :: P₂ ∧ a₂ ∉ P₁ ∧ a₂ ∉ P₂ ∧
      (∀ x, σ (ι (ι' x)) = ι (ι' ((M''.rot⁻¹ * M''.flip) x))) ∧
      walk (tubeMap M base h) (Sum.inl (ι₂.dart a₂)) =
        Sum.inl (ι₂.dart a₂) :: (P₂ ++ P₁).map (fun x => Sum.inl (ι₂.dart x)) ∧
      (∀ y, y ≠ Sum.inl (ι₂.dart a₂) →
        σ y = if σ₂ y = Sum.inl (ι₂.dart a₂) then Sum.inr true else σ₂ y) ∧
      σ (Sum.inr false) = (if σ₂ (Sum.inl (ι₂.dart a₂)) = Sum.inl (ι₂.dart a₂) then Sum.inr true
        else σ₂ (Sum.inl (ι₂.dart a₂))) ∧
      (∀ m < TP.len 0, Sum.inl (ι₁.dart ((⇑(M₁.rot⁻¹ * M₁.flip))^[m] ((M₁.rot⁻¹ * M₁.flip) b))) =
        σ^[m] (σ (Sum.inr true))) ∧
      TP.last σ (σ (Sum.inr true)) = Sum.inr false ∧
      (∀ m < TQ.len 0, Sum.inl (ι₂.dart ((⇑(M₂.rot⁻¹ * M₂.flip))^[m] (bT f₂))) =
        σ₂^[m] (Sum.inl (ι₂.dart (bT f₂)))) ∧
      TQ.OffEdges σ₂ (Sum.inl (ι₂.dart a₂)) (Sum.inl (ι₂.dart (bT f₂))) ∧
      TQ.Paired σ₂ (tubeMap M base h).flip (Sum.inl (ι₂.dart (bT f₂))) ∧
      TQ.graft σ₂ (Sum.inl (ι₂.dart a₂)) TP (Sum.inl (ι₂.dart (bT f₂))) =
        TQ.graft (⇑(M₂.rot⁻¹ * M₂.flip)) a₂ TP (bT f₂) ∧
      ι (ι' (baseR g₂)) = (if (Sum.inl (ι₂.dart (bT f₂)) : D ⊕ Bool) = Sum.inl (ι₂.dart a₂) then Sum.inr true
        else Sum.inl (ι₂.dart (bT f₂))) := by
  set s₂ := ⇑(M₂.rot⁻¹ * M₂.flip) with hs₂
  set j : D₂ → D ⊕ Bool := fun x => Sum.inl (ι₂.dart x) with hjdef
  have hj : Function.Injective j := Sum.inl_injective.comp ι₂.dart_injective
  have hfd : ι (M'.flip d') = j a₂ := by
    rw [hM.flip_apply, hd]
    show Sum.inl (M.flip (ι₂.dart (M₂.flip a₂))) = _
    rw [← ι₂.map_flip, M₂.flip_flip]
  -- the 2-cell of `a₂`
  have hmem : a₂ ∈ walk M₂ (bT f₂) := by
    rw [hS₂.word_eq]
    exact TQ.mem_word_of_mem_leaves _ _ hl₂
  have hface : M₂.face a₂ = f₂ := ((mem_walk_iff M₂ _ _).1 hmem).trans (hS₂.face_base f₂)
  obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hmem
  have hPn := nodup_walk M₂ (bT f₂)
  rw [hP] at hPn
  obtain ⟨hn₁, hn₂, hnd⟩ := List.nodup_append'.1 hPn
  have ha₁ : a₂ ∉ P₁ := fun hm => hnd hm List.mem_cons_self
  have ha₂ : a₂ ∉ P₂ := (List.nodup_cons.1 hn₂).1
  have hWa : walk M₂ a₂ = a₂ :: (P₂ ++ P₁) := (TuraevViro.Excision.walk_eq_cons_of_split hP).2
  have hFa : M.face (ι₂.dart a₂) = ι₂.face f₂ := by
    rw [face_part_dart ι₂ b₂.2 base.2, hface]
  have hne_f : ι₂.face f₂ ≠ f := fun e =>
    absurd (hU.face.injective (a₁ := Sum.inr f₂) (a₂ := Sum.inl c₁) (e.trans hf.symm))
      Sum.inr_ne_inl
  have hne_g : ι₂.face f₂ ≠ g := fun e => hS₂.face_flip_ne hl₂ <| by
    have := hU.face.injective (a₁ := Sum.inr (M₂.face (M₂.flip a₂))) (a₂ := Sum.inr f₂)
      (hg.trans e.symm)
    exact Sum.inr_injective this
  have hWt : walk (tubeMap M base h) (j a₂) = j a₂ :: (P₂ ++ P₁).map j := by
    rw [walk_tubeMap_inl h (by rwa [hFa]) (by rwa [hFa]), ← map_walk_part ι₂, hWa,
      List.map_map]
    rfl
  -- the merged cell, read from the tube
  set WP := (List.iterate (⇑(M₁.rot⁻¹ * M₁.flip)) ((M₁.rot⁻¹ * M₁.flip) b) (TP.len 0)).map
    (fun x => (Sum.inl (ι₁.dart x) : D ⊕ Bool)) with hWP
  have hH₁ : H₁.map ι = Sum.inr true :: (WP ++ [Sum.inr false]) := by
    have hw₀ := hM.walk_new
    rw [show WP ++ [Sum.inr false, j (M₂.flip a₂), Sum.inr true] =
      (WP ++ [Sum.inr false]) ++ j (M₂.flip a₂) :: [Sum.inr true] by simp] at hw₀
    obtain ⟨Q₁, Q₂', hq, hQ₁, hQ₂⟩ := List.map_eq_append_iff.1 hw₀
    obtain ⟨y, Q₂, rfl, hy, hQ₂⟩ := List.map_eq_cons_iff.1 hQ₂
    obtain rfl : y = d' := hM.injective (hy.trans hd.symm)
    have h₁ := (TuraevViro.Excision.walk_eq_cons_of_split hq).2
    rw [hwd'] at h₁
    rw [(List.cons.inj h₁).2, List.map_append, hQ₁, hQ₂]
    rfl
  have hH₂ : H₂.map ι = (P₂ ++ P₁).map j := by
    have hb : base' (M'.face (M'.flip d')) = M'.flip d' := hoff.symm.trans hf'
    have hwo := hM.walk_old _ hold
    rw [hb, hfd, hwf', List.map_cons, hfd] at hwo
    have hbase : (tubeBase M base h).1 ((tubeMap M base h).face (j a₂)) = j a₂ := by
      show (tubeBase M base h).1 ((tubeMap M base h).face (Sum.inl (ι₂.dart a₂))) = _
      rw [face_tubeMap_inl h (by rwa [hFa])]
      show Sum.inl (base.1 (M.face (ι₂.dart a₂))) = _
      rw [hFa, ← ι₂.map_base, hb₂]
    rw [hbase, hWt] at hwo
    exact (List.cons.inj hwo).2
  -- the steps
  set κ := fun x => ι (ι' x) with hκ
  have hκi : Function.Injective κ := hM.injective.comp hM'.injective
  let σ := Function.extend κ (fun x => κ ((M''.rot⁻¹ * M''.flip) x)) fun _ => Sum.inr true
  have hσ : ∀ x, σ (κ x) = κ ((M''.rot⁻¹ * M''.flip) x) := fun x => hκi.extend_apply _ _ x
  have hσa : ∀ y, σ y ≠ j a₂ := fun y hy => by
    by_cases hyr : ∃ x, κ x = y
    · obtain ⟨x, rfl⟩ := hyr
      rw [hσ] at hy
      exact hrange ⟨_, hM.injective (hy.trans hfd.symm)⟩
    · rw [show σ y = _ from Function.extend_apply' _ _ _ hyr] at hy
      exact Sum.inr_ne_inl hy
  have hlen : (P₂ ++ P₁).length + 1 = TQ.len 0 := by
    have := congrArg List.length (hP.symm.trans hS₂.word_eq)
    simp at this ⊢
    omega
  set m := (P₂ ++ P₁).length with hm
  have hwk : (walk M'' (base'' g₂)).map κ =
      Sum.inr true :: (WP ++ Sum.inr false :: (P₂ ++ P₁).map j) := by
    rw [hκ, show (fun x => ι (ι' x)) = ι ∘ ι' from rfl, ← List.map_map, hM'.walk_new,
      List.map_append, hH₁, hH₂]
    simp
  have hper : Function.minimalPeriod (⇑(M''.rot⁻¹ * M''.flip)) (base'' g₂) =
      (WP.length + (1 + m)) + 1 := by
    have := congrArg List.length hwk
    simp [walk] at this
    rw [hm]
    simp
    omega
  have hit : ∀ i, κ ((⇑(M''.rot⁻¹ * M''.flip))^[i] (base'' g₂)) =
      σ^[i] (κ (base'' g₂)) := fun i =>
    Function.Semiconj.iterate_right (fun x => (hσ x).symm) i _
  have hst : κ (base'' g₂) = Sum.inr true := by
    have := congrArg List.head? hwk
    rw [List.head?_map, TuraevViro.Excision.head?_walk] at this
    exact Option.some.inj this
  have hWa₁ : (List.iterate s₂ (s₂ a₂) m) = P₂ ++ P₁ := by
    have h₁ : Function.minimalPeriod s₂ a₂ = m + 1 := by
      have := congrArg List.length hWa
      rw [walk, List.length_iterate] at this
      exact this
    have h₂ : List.iterate s₂ a₂ (m + 1) = a₂ :: (P₂ ++ P₁) := by rw [← h₁]; exact hWa
    exact (List.cons.inj h₂).2
  have hn : (List.iterate s₂ a₂ (m + 1)).Nodup := by
    show (a₂ :: List.iterate s₂ (s₂ a₂) m).Nodup
    rw [hWa₁, ← hWa]
    exact nodup_walk M₂ a₂
  have hpa : s₂^[m + 1] a₂ = a₂ := by
    have h₁ : Function.minimalPeriod s₂ a₂ = m + 1 := by
      have := congrArg List.length hWa
      rw [walk, List.length_iterate] at this
      exact this
    rw [← h₁]
    exact Function.iterate_minimalPeriod
  obtain ⟨σ₂, hstep, h₀, h₁, hWPi, hK⟩ := TreeShape.exists_graftedSteps s₂ σ j hj hn hpa
    (K' := Sum.inr true) (K := Sum.inr false) (WP := WP) (fun x => Sum.inl_ne_inr) hσa
    (by
      rw [hWa₁, ← hwk, ← hper, ← hst]
      exact (TreeShape.map_iterate _ σ κ fun i _ => hit i).symm)
    (by
      rw [← hper, ← hst, ← hit, Function.iterate_minimalPeriod])
  have hlenP : WP.length = TP.len 0 := by simp [hWP]
  have hσ₂ : ∀ i, j (s₂^[i] (bT f₂)) = σ₂^[i] (j (bT f₂)) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hx : s₂^[i] (bT f₂) ∈ List.iterate s₂ a₂ (m + 1) := by
        show _ ∈ a₂ :: List.iterate s₂ (s₂ a₂) m
        rw [hWa₁, ← hWa, mem_walk_iff, face_iterate, hS₂.face_base, hface]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hstep _ hx]
  refine ⟨hfd, σ, σ₂, P₁, P₂, hP, ha₁, ha₂, hσ, hWt, h₀, h₁, fun i hi => ?_, ?_, fun i _ => hσ₂ i,
    ?_, ?_, TreeShape.graft_map _ σ₂ j hj rfl TP TQ 0 fun i _ => hσ₂ i, ?_⟩
  · have := congrArg (fun l => l[i]?) hWPi
    rw [hlenP] at this
    simp [hi, hWP] at this
    exact this.symm
  · rw [← hK, hlenP]
    exact (TP.iterate_len σ 0 _).symm
  · refine TreeShape.offEdges_of_mem_leaves σ₂ TQ _ ?_ (Or.inl ?_)
    · rw [← TreeShape.map_iterate s₂ σ₂ j fun i _ => hσ₂ i]
      exact (hS₂.word_eq ▸ nodup_walk M₂ (bT f₂)).map hj
    · rw [← TreeShape.map_leaves s₂ σ₂ j TQ 0 fun i _ => hσ₂ i]
      exact List.mem_map_of_mem hl₂
  · exact TreeShape.paired_map s₂ σ₂ j TQ 0 (fun i _ => hσ₂ i) hS₂.paired
      fun x _ => (congrArg Sum.inl (ι₂.map_flip x)).symm
  · rw [hR]
    exact if_congr hj.eq_iff.symm rfl rfl

end ShortProofs.TuraevViroExtended
