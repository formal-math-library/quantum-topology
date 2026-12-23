/-
Bands with the same rim word have one shape.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CirclePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimOfTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand

/-!
# Bands with one rim word

Let two bands, on two decompositions, have rims made of segments, and let the darts of the two
spines carry labels, apart on each spine and reversed with the darts.  If the two rims read the
same labels and the discs in their orders start at the same labels with the same colours, a
bijection of the sides carries the one shape to the other: it follows the order of the rim, the
pairs and the sides of the discs.  So the first shape has a band on the second decomposition.

## Main results

* `IsSubdividedRim.side_map_eq`: the sides of the discs follow from their first sides.
* `IsBandIn.exists_sameShape`: **the band of the first shape on the second decomposition.**
* `IsBandIn.isCutSphere_of_spine`: its cut along the spine of a sphere is a sphere.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm Rm₂ κ κ₂ : Type t}

/-- Two lists of equal length which list two types once each give a bijection. -/
theorem exists_equiv_map_eq {α β : Type*} {L : List α} {L' : List β} (h : L.Nodup)
    (hall : ∀ a, a ∈ L) (h' : L'.Nodup) (hall' : ∀ b, b ∈ L') (hlen : L.length = L'.length) :
    ∃ e : α ≃ β, L.map e = L' := by
  classical
  refine ⟨(h.getEquivOfForallMemList L hall).symm.trans
    ((finCongr hlen).trans (h'.getEquivOfForallMemList L' hall')), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi' : i < L.length := by simpa using hi
  have e : (h.getEquivOfForallMemList L hall).symm L[i] = ⟨i, hi'⟩ :=
    (Equiv.symm_apply_eq _).2 rfl
  simp only [List.getElem_map, Equiv.trans_apply, e]
  rfl

namespace IsSubdividedRim

variable {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}
  {arcs : List (List Rm)} {cs : List κ} {segs : List (List Rm)}
  (h : IsSubdividedRim S pair b₀ T arcs cs segs)

include h

/-- A disc has a side. -/
theorem side_ne_nil (c : κ) : S.side c ≠ [] := fun e =>
  h.ne_nil _ (h.mem_segs.1 _ (List.mem_append_right _ (List.mem_map.2 ⟨c, h.covered c, rfl⟩)))
    (by simp [e])

/-- The sides of a disc occur once. -/
theorem nodup_side (c : κ) : (S.side c).Nodup :=
  List.nodup_reverse.1 (h.nodup_seg (h.mem_segs.1 _
    (List.mem_append_right _ (List.mem_map.2 ⟨c, h.covered c, rfl⟩))))

/-- A side is a side of one disc at most. -/
theorem eq_of_mem_side {c c' : κ} {x : Rm} (hx : x ∈ S.side c) (hx' : x ∈ S.side c') : c = c' :=
  List.inj_on_of_nodup_map h.nodup_circles (h.covered c) (h.covered c')
    (h.eq_of_mem (List.mem_append_right _ (List.mem_map.2 ⟨c, h.covered c, rfl⟩))
      (List.mem_append_right _ (List.mem_map.2 ⟨c', h.covered c', rfl⟩)) (List.mem_reverse.2 hx)
      (List.mem_reverse.2 hx'))

/-- The sides of a disc follow each other along the rim. -/
theorem side_getElem_succ (c : κ) (i : ℕ) (hi : i + 1 < (S.side c).length) :
    (S.side c)[i + 1] = S.next (S.side c)[i] := by
  have e : (S.side c).reverse = ((S.side c).drop (i + 2)).reverse ++
      (S.side c)[i + 1] :: (S.side c)[i] :: ((S.side c).take i).reverse := by
    conv_lhs => rw [← List.take_append_drop i (S.side c), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons hi]
    simp
  exact (h.next_eq (h.mem_segs.1 _
    (List.mem_append_right _ (List.mem_map.2 ⟨c, h.covered c, rfl⟩))) e).symm

/-- A side is paired with itself only at a disc. -/
theorem exists_side_of_pair_eq {b : Rm} (hb : pair b = b) : ∃ c, b ∈ S.side c := by
  obtain ⟨A, hA, hbA⟩ := List.mem_flatten.1 (h.cover b)
  rcases List.mem_append.1 (h.segWord.perm.mem_iff.1 hA) with hp | hp
  · rcases h.arc_or_circle hp with ⟨-, hne⟩ | ⟨-, c, hc⟩
    · exact absurd hb (hne b hbA).1
    · exact ⟨c, by rw [hc]; exact List.mem_reverse.2 hbA⟩
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hbA)
    rcases h.arc_or_circle (List.mem_append_left _ hB) with ⟨-, hne⟩ | ⟨hfix, -⟩
    · rw [(hne a ha).2] at hb
      exact absurd hb.symm (hne a ha).1
    · exact absurd (List.mem_map.2 ⟨a, List.mem_flatten.2 ⟨B, hB, ha⟩, hfix a ha⟩)
        (h.notMem_map_pair (List.mem_append_left _ hB) ha)

variable {S₂ : BandShape C Rm₂ κ₂} {pair₂ : Rm₂ → Rm₂} {b₂ : Rm₂} {T₂ : TreeShape}
  {arcs₂ : List (List Rm₂)} {cs₂ : List κ₂} {segs₂ : List (List Rm₂)}
  {e : Rm ≃ Rm₂} {f : κ ≃ κ₂}

/-- A disc is no longer than the disc with the same first side. -/
theorem length_side_le (h₂ : IsSubdividedRim S₂ pair₂ b₂ T₂ arcs₂ cs₂ segs₂)
    (hnext : ∀ b, e (S.next b) = S₂.next (e b)) (hpair : ∀ b, e (pair b) = pair₂ (e b))
    (hhead : ∀ c, (S₂.side (f c)).head? = (S.side c).head?.map e) (c : κ) :
    (S₂.side (f c)).length ≤ (S.side c).length := by
  by_contra hlt
  have hzero : ∀ c (h₁ : 0 < (S.side c).length) (h₁' : 0 < (S₂.side (f c)).length),
      e (S.side c)[0] = (S₂.side (f c))[0] := fun c h₁ h₁' => by
    have e' := hhead c
    rw [List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eq_getElem h₁',
      List.getElem?_eq_getElem h₁] at e'
    exact (Option.some.inj e').symm
  set L := (S.side c).length with hL
  have hpos : 0 < L := List.length_pos_iff.2 (h.side_ne_nil c)
  have hpos₂ : ∀ c, 0 < (S₂.side (f c)).length := fun c =>
    List.length_pos_iff.2 (h₂.side_ne_nil _)
  have hget : ∀ i (hi : i < L), e (S.side c)[i] = (S₂.side (f c))[i]'(by omega) := by
    intro i hi
    induction i with
    | zero => exact hzero c hpos (hpos₂ c)
    | succ i ih =>
      rw [h.side_getElem_succ c i hi, h₂.side_getElem_succ (f c) i (by omega), hnext, ih]
  set y := (S₂.side (f c))[L]'(by omega) with hy
  have hz : e (S.next ((S.side c)[L - 1]'(by omega))) = y := by
    rw [hnext, hget (L - 1) (by omega),
      ← h₂.side_getElem_succ (f c) (L - 1) (by omega)]
    simp only [hy, Nat.sub_add_cancel hpos]
  have hfix : pair (S.next ((S.side c)[L - 1]'(by omega))) =
      S.next ((S.side c)[L - 1]'(by omega)) := e.injective (by
    rw [hpair, hz]
    exact h₂.pair_circle _ _ (List.getElem_mem _))
  obtain ⟨c', hc'⟩ := h.exists_side_of_pair_eq hfix
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hc'
  rcases i with _ | i
  · have e₀ := hzero c' hi (hpos₂ c')
    rw [he, hz] at e₀
    obtain rfl : c = c' := f.injective (h₂.eq_of_mem_side (x := y)
      (List.getElem_mem _) (e₀ ▸ List.getElem_mem _))
    have := (h₂.nodup_side (f c)).getElem_inj_iff.1 e₀
    omega
  · rw [h.side_getElem_succ c' i hi] at he
    have he' := S.next.injective he
    obtain rfl : c' = c := h.eq_of_mem_side (x := (S.side c')[i]'(by omega)) (List.getElem_mem _)
      (by rw [he']; exact List.getElem_mem _)
    have := (h.nodup_side c').getElem_inj_iff.1 he'
    omega

/-- **The sides of the discs follow from their first sides.** -/
theorem side_map_eq (h₂ : IsSubdividedRim S₂ pair₂ b₂ T₂ arcs₂ cs₂ segs₂)
    (hnext : ∀ b, e (S.next b) = S₂.next (e b)) (hpair : ∀ b, e (pair b) = pair₂ (e b))
    (hhead : ∀ c, (S₂.side (f c)).head? = (S.side c).head?.map e) (c : κ) :
    S₂.side (f c) = (S.side c).map e := by
  have hle := h.length_side_le h₂ hnext hpair hhead c
  have hle' : (S.side c).length ≤ (S₂.side (f c)).length := by
    have := h₂.length_side_le h (e := e.symm) (f := f.symm)
      (fun b => by rw [Equiv.symm_apply_eq, hnext, e.apply_symm_apply])
      (fun b => by rw [Equiv.symm_apply_eq, hpair, e.apply_symm_apply])
      (fun c => by
        have e' := hhead (f.symm c)
        rw [f.apply_symm_apply] at e'
        rw [e', Option.map_map]
        simp) (f c)
    rwa [f.symm_apply_apply] at this
  refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
  rw [List.getElem_map]
  induction i with
  | zero =>
    have e' := hhead c
    rw [List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by simpa using hi')] at e'
    exact Option.some.inj e'
  | succ i ih =>
    rw [h₂.side_getElem_succ _ i hi, h.side_getElem_succ c i (by simpa using hi'), hnext,
      ih (by omega) (by simp at hi' ⊢; omega)]

end IsSubdividedRim

variable {X : Type*} {S₁ : BandShape C Rm κ} {S₂ : BandShape C Rm₂ κ₂}
  {D₁ V₁ E₁ F₁ : Type t} [Finite D₁] {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {o₁ : Orientation M₁} {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Γ₁ : Set E₁} {j₁ : Rm → D₁} {disc₁ : κ → F₁}
  {D₂ V₂ E₂ F₂ : Type t} [Finite D₂] {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₂ : Orientation M₂} {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₂ : F₂ → Option (Center C)} {Γ₂ : Set E₂} {j₂ : Rm₂ → D₂} {disc₂ : κ₂ → F₂}
  {pair₁ : Rm → Rm} {b₁ : Rm} {T₁ : TreeShape} {arcs₁ : List (List Rm)} {cs₁ : List κ}
  {segs₁ : List (List Rm)} {pair₂ : Rm₂ → Rm₂} {b₂ : Rm₂} {T₂ : TreeShape}
  {arcs₂ : List (List Rm₂)} {cs₂ : List κ₂} {segs₂ : List (List Rm₂)}
  {ℓ₁ : D₁ → X} {ℓ₂ : D₂ → X} {rev : X → X}

/-- **Bands with the same rim word have one shape.**  A bijection of the sides keeps the labels,
the order of the rim and the pairs, and makes the first shape a band on the second decomposition,
whose rim has the segments of the second. -/
theorem IsBandIn.exists_sameShape (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁)
    (hrim₁ : IsSubdividedRim S₁ pair₁ b₁ T₁ arcs₁ cs₁ segs₁)
    (hp₁ : ∀ b, pair₁ b ≠ b → M₁.flip (j₁ b) = j₁ (pair₁ b))
    (hp₁' : ∀ b, pair₁ b = b → Y₁ (M₁.face (M₁.flip (j₁ b))) ≠ none)
    (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂)
    (hrim₂ : IsSubdividedRim S₂ pair₂ b₂ T₂ arcs₂ cs₂ segs₂)
    (hp₂ : ∀ b, pair₂ b ≠ b → M₂.flip (j₂ b) = j₂ (pair₂ b))
    (hp₂' : ∀ b, pair₂ b = b → Y₂ (M₂.face (M₂.flip (j₂ b))) ≠ none)
    (hflip₁ : ∀ d, M₁.edge d ∈ Γ₁ → ℓ₁ (M₁.flip d) = rev (ℓ₁ d))
    (hflip₂ : ∀ d, M₂.edge d ∈ Γ₂ → ℓ₂ (M₂.flip d) = rev (ℓ₂ d))
    (hinj₁ : Set.InjOn ℓ₁ {d | M₁.edge d ∈ Γ₁}) (hinj₂ : Set.InjOn ℓ₂ {d | M₂.edge d ∈ Γ₂})
    (ho : ∀ d d', M₁.edge d ∈ Γ₁ → M₂.edge d' ∈ Γ₂ → ℓ₁ d = ℓ₂ d' → o₁.1 d = o₂.1 d')
    (hword : segs₁.flatten.map (ℓ₁ ∘ j₁) = segs₂.flatten.map (ℓ₂ ∘ j₂))
    (hcs : List.Forall₂ (fun c c' => S₂.colour c' = S₁.colour c ∧
      (S₂.side c').head?.map (ℓ₂ ∘ j₂) = (S₁.side c).head?.map (ℓ₁ ∘ j₁)) cs₁ cs₂) :
    ∃ (e : Rm ≃ Rm₂) (f : κ ≃ κ₂), (∀ b, ℓ₂ (j₂ (e b)) = ℓ₁ (j₁ b)) ∧ cs₁.map f = cs₂ ∧
      IsBandIn S₁ M₂ o₂ base₂ Y₂ Γ₂ (j₂ ∘ e) (disc₂ ∘ f) ∧
      (∀ b, e (pair₁ b) = pair₂ (e b)) ∧
      IsSubdividedRim S₁ pair₁ b₁ T₂ (arcs₂.map (·.map e.symm)) (cs₂.map f.symm)
        (segs₂.map (·.map e.symm)) ∧
      (∀ b, pair₁ b ≠ b → M₂.flip (j₂ (e b)) = j₂ (e (pair₁ b))) ∧
      ∀ b, pair₁ b = b → Y₂ (M₂.face (M₂.flip (j₂ (e b)))) ≠ none := by
  classical
  have hnodup : ∀ {R κ' : Type t} {S : BandShape C R κ'} {pr : R → R} {b₀ : R} {T : TreeShape}
      {as : List (List R)} {cs : List κ'} {ss : List (List R)},
      IsSubdividedRim S pr b₀ T as cs ss → ss.flatten.Nodup := fun h =>
    h.segWord.perm.flatten.nodup_iff.2 h.nodup
  -- the sides by their places along the rim
  have hlen : segs₁.flatten.length = segs₂.flatten.length := by
    simpa only [List.length_map] using congrArg List.length hword
  obtain ⟨e, he⟩ := exists_equiv_map_eq (hnodup hrim₁) hrim₁.cover (hnodup hrim₂) hrim₂.cover hlen
  have hlab : ∀ b, ℓ₂ (j₂ (e b)) = ℓ₁ (j₁ b) := fun b => by
    rw [← he, List.map_map] at hword
    exact (List.map_inj_left.1 hword b (hrim₁.cover b)).symm
  -- the discs by their places
  obtain ⟨f, hf⟩ := exists_equiv_map_eq hrim₁.nodup_discs hrim₁.covered hrim₂.nodup_discs hrim₂.covered
    hcs.length_eq
  have hdisc : ∀ c, S₂.colour (f c) = S₁.colour c ∧
      (S₂.side (f c)).head?.map (ℓ₂ ∘ j₂) = (S₁.side c).head?.map (ℓ₁ ∘ j₁) := fun c => by
    rw [← hf, List.forall₂_map_right_iff, List.forall₂_same] at hcs
    exact hcs c (hrim₁.covered c)
  -- the order of the rim
  have hnext : ∀ b, e (S₁.next b) = S₂.next (e b) := by
    have hmap : (List.iterate (⇑S₁.next⁻¹) b₁ (Function.minimalPeriod (⇑S₁.next⁻¹) b₁)).map e =
        List.iterate (⇑S₂.next⁻¹) b₂ (Function.minimalPeriod (⇑S₂.next⁻¹) b₂) := by
      rw [hrim₁.word, hrim₂.word, he]
    have hper : Function.minimalPeriod (⇑S₁.next⁻¹) b₁ =
        Function.minimalPeriod (⇑S₂.next⁻¹) b₂ := by
      simpa using congrArg List.length hmap
    set p := Function.minimalPeriod (⇑S₁.next⁻¹) b₁ with hp
    have hiter : ∀ i < p, e ((⇑S₁.next⁻¹)^[i] b₁) = (⇑S₂.next⁻¹)^[i] b₂ := fun i hi => by
      have := List.getElem_of_eq hmap (i := i) (by simpa using hi)
      simpa using this
    have hpos : 0 < p := by
      have hb := hrim₁.cover b₁
      rw [← hrim₁.word, List.mem_iterate] at hb
      obtain ⟨m, hm, -⟩ := hb
      omega
    have hstep : ∀ b, e (S₁.next⁻¹ b) = S₂.next⁻¹ (e b) := fun b => by
      have hb := hrim₁.cover b
      rw [← hrim₁.word, List.mem_iterate] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      rw [← Function.iterate_succ_apply' (⇑S₁.next⁻¹), hiter i hi,
        ← Function.iterate_succ_apply' (⇑S₂.next⁻¹)]
      rcases Nat.lt_or_ge (i + 1) p with h | h
      · exact hiter _ h
      · rw [show i.succ = p by omega]
        conv_rhs => rw [hper, Function.iterate_minimalPeriod]
        rw [hp, Function.iterate_minimalPeriod]
        simpa using hiter 0 hpos
    intro b
    have := congrArg S₂.next (hstep (S₁.next b))
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  -- the pairs, read from the labels
  have hed₁ : ∀ b, M₁.edge (j₁ b) ∈ Γ₁ := h₁.cutRim.edge_rim
  have hed₂ : ∀ b, M₂.edge (j₂ b) ∈ Γ₂ := h₂.cutRim.edge_rim
  have hpair : ∀ b, e (pair₁ b) = pair₂ (e b) := fun b => by
    have hlf : ℓ₂ (M₂.flip (j₂ (e b))) = ℓ₁ (M₁.flip (j₁ b)) := by
      rw [hflip₂ _ (hed₂ _), hflip₁ _ (hed₁ b), hlab]
    by_cases hb : pair₁ b = b
    · rw [hb]
      by_contra hne
      have hmv : pair₂ (e b) ≠ e b := fun h => hne h.symm
      rw [hp₂ _ hmv, ← e.apply_symm_apply (pair₂ (e b)), hlab] at hlf
      have h := hinj₁ (x₁ := j₁ (e.symm (pair₂ (e b)))) (hed₁ _)
        (show M₁.edge (M₁.flip (j₁ b)) ∈ Γ₁ by rw [M₁.edge_flip_eq]; exact hed₁ b) hlf
      exact hp₁' b hb (h ▸ h₁.cutRim.face_rim _ :)
    · rw [hp₁ b hb, ← hlab] at hlf
      have h := hinj₂ (x₁ := M₂.flip (j₂ (e b)))
        (show M₂.edge (M₂.flip (j₂ (e b))) ∈ Γ₂ by rw [M₂.edge_flip_eq]; exact hed₂ _)
        (hed₂ _) hlf
      by_cases hb₂ : pair₂ (e b) = e b
      · exact absurd (h ▸ h₂.cutRim.face_rim _ :) (hp₂' _ hb₂)
      · exact h₂.cutRim.injective (h.symm.trans (hp₂ _ hb₂))
  -- the sides of the discs
  have hhead : ∀ c, (S₂.side (f c)).head? = (S₁.side c).head?.map e := fun c => by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
      (mt List.head?_eq_none_iff.1 (hrim₂.side_ne_nil (f c)))
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
      (mt List.head?_eq_none_iff.1 (hrim₁.side_ne_nil c))
    have hl := (hdisc c).2
    rw [hx, hy, Option.map_some, Option.map_some, Option.some.injEq] at hl
    simp only [Function.comp_apply, ← hlab] at hl
    rw [hx, hy, Option.map_some, h₂.cutRim.injective (hinj₂ (hed₂ _) (hed₂ _) hl)]
  have hside : ∀ c, S₂.side (f c) = (S₁.side c).map e := fun c =>
    hrim₁.side_map_eq hrim₂ hnext hpair hhead c
  refine ⟨e, f, hlab, hf, ?_, hpair, ?_, fun b hb => ?_, fun b hb => ?_⟩
  · refine ⟨⟨h₂.cutRim.injective.comp e.injective, ?_, h₂.cutRim.face_mem, fun b => ?_⟩,
      fun b => ?_, h₂.disc_injective.comp f.injective, fun c => ?_, fun F hF => ?_, fun c => ?_⟩
    · rw [e.surjective.range_comp]
      exact h₂.cutRim.range_eq
    · obtain ⟨n, hn⟩ := h₂.cutRim.next (e b)
      exact ⟨n, by rw [Function.comp_apply, hnext]; exact hn.1, hn.2⟩
    · rw [← h₁.sign_eq b]
      refine (ho _ _ ?_ ?_ ?_).symm
      · rw [M₁.edge_flip_eq]; exact hed₁ b
      · rw [M₂.edge_flip_eq]; exact hed₂ _
      · rw [Function.comp_apply, hflip₁ _ (hed₁ b), hflip₂ _ (hed₂ _), hlab]
    · rw [Function.comp_apply, h₂.colour_eq, (hdisc c).1]
    · obtain ⟨c, rfl⟩ := h₂.exists_disc F hF
      exact ⟨f.symm c, congrArg disc₂ (f.apply_symm_apply c)⟩
    · show _ = walk M₂ (base₂.1 (disc₂ (f c)))
      rw [← h₂.side_eq, hside, List.map_map]
      rfl
  · have hsymm : ∀ b, pair₁ (e.symm b) = e.symm (pair₂ b) := fun b => by
      rw [Equiv.eq_symm_apply, hpair, e.apply_symm_apply]
    have hcirc : ((cs₂.map f.symm).map fun c => (S₁.side c).reverse) =
        (cs₂.map fun c => (S₂.side c).reverse).map (·.map e.symm) := by
      simp only [List.map_map]
      refine List.map_congr_left fun c _ => ?_
      have hc := hside (f.symm c)
      rw [f.apply_symm_apply] at hc
      simp [hc, List.map_reverse, List.map_map]
    refine ⟨?_, ?_, ?_, ?_, ?_, hrim₁.pair_circle, fun c => ?_⟩
    · rw [hcirc]
      refine hrim₂.segWord.map _ fun A _ => ?_
      simp [List.map_map, List.map_reverse, Function.comp_def, hsymm]
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
      simp [hrim₂.ne_nil B hB]
    · rw [hrim₁.word, ← List.map_flatten, ← he, List.map_map]
      simp
    · intro b
      rw [← List.map_flatten]
      exact List.mem_map.2 ⟨e b, hrim₂.cover _, e.symm_apply_apply b⟩
    · intro b hb
      rw [← List.map_flatten] at hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      rw [hsymm, hsymm, hrim₂.pair_arc b' hb']
    · exact List.mem_map.2 ⟨f c, hrim₂.covered _, f.symm_apply_apply c⟩
  · rw [hp₂ (e b) (fun h => hb (e.injective ((hpair b).trans h))), hpair]
  · exact hp₂' _ (by rw [← hpair, hb])

section Sphere

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] {R : Type} [Finite R] {K : Type} {S : BandShape C R K}
  {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
  {j : R → D} {disc : K → F}

open Classical in
/-- The cut of a band along the spine of a sphere is a sphere. -/
theorem IsBandIn.isCutSphere_of_spine
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (h : IsBandIn S M o base Y Γ j disc) (hs : IsSphereSpine M {f | Y f = none} Γ) :
    h.cutRim.IsCutSphere k C o base := by
  obtain ⟨b⟩ := h.cutRim.nonempty_of_spine hs
  exact hasSphereValue_of_componentEulerChar hdim (.inr b)
    (fun d => h.cutRim.component_cutMap_eq hs d _) (h.cutRim.componentEulerChar_cutMap hs _) _
    (h.cutRim.cutBase base).2

end Sphere

end ShortProofs.TuraevViroExtended

end
