import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainCobordism
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamLabels
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Operations

/-!
# Connectedness of products, juxtapositions and plain surfaces

The labels of a juxtaposition are those of its two surfaces, and both spanning, it is spanned. A
product on circles joins the two copies of each, a picture beside it keeps its labels, and the
labels of a plain surface are those constant on the components of its cobordism.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isLabelledBy_sideBySide_iff`,
  `ClarkMorrisonWalker.DisorientedSurface.isLabelledBy_insertPicture_iff`;
* `ClarkMorrisonWalker.DisorientedSurface.isLabelledBy_plainSurface_iff`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker.DisorientedSurface

open BarNatan LinkHomology Sum

variable {S T S' T' M : DisorientedSmoothing}

/-- The labels of a juxtaposition are those of the two surfaces. -/
theorem isLabelledBy_sideBySide_iff {Y : DisorientedSurface S T} {Y' : DisorientedSurface S' T'}
    {a : (S.Circle ⊕ S'.Circle) ⊕ (S.Mark ⊕ S'.Mark) → Bool}
    {b : (T.Circle ⊕ T'.Circle) ⊕ (T.Mark ⊕ T'.Mark) → Bool} :
    (Y.sideBySide Y').IsLabelledBy a b ↔
      Y.IsLabelledBy (a ∘ Sum.map inl inl) (b ∘ Sum.map inl inl) ∧
        Y'.IsLabelledBy (a ∘ Sum.map inr inr) (b ∘ Sum.map inr inr) := by
  have hl : ∀ c x, atomLabel a b c (leftAtom (Z := Y.Seam) (Z' := Y'.Seam) x) =
      atomLabel (a ∘ Sum.map inl inl) (b ∘ Sum.map inl inl) (fun z => c (inl z)) x := by
    intro c x; rcases x with x | x | x <;> rfl
  have hr : ∀ c x, atomLabel a b c (rightAtom (Z := Y.Seam) (Z' := Y'.Seam) x) =
      atomLabel (a ∘ Sum.map inr inr) (b ∘ Sum.map inr inr) (fun z => c (inr z)) x := by
    intro c x; rcases x with x | x | x <;> rfl
  constructor
  · rintro ⟨c, hc, ha, hb⟩
    refine ⟨⟨fun z => c (inl z), fun R hR x hx y hy => ?_, fun m => ha (inl m),
      fun m => hb (inl m)⟩, ⟨fun z => c (inr z), fun R hR x hx y hy => ?_, fun m => ha (inr m),
        fun m => hb (inr m)⟩⟩
    · exact (hl c x).symm.trans ((hc _ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hR))) _
        (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).trans (hl c y))
    · exact (hr c x).symm.trans ((hc _ (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hR))) _
        (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).trans (hr c y))
  · rintro ⟨⟨c, hc, ha, hb⟩, ⟨c', hc', ha', hb'⟩⟩
    refine ⟨Sum.elim c c', fun R hR x hx y hy => ?_, ?_, ?_⟩
    · rcases Multiset.mem_add.1 hR with h | h <;> obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 h <;>
        obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx <;>
        obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      · exact (hl _ x).trans ((hc P hP x hx' y hy').trans (hl (Sum.elim c c') y).symm)
      · exact (hr _ x).trans ((hc' P hP x hx' y hy').trans (hr (Sum.elim c c') y).symm)
    · rintro (m | m)
      exacts [ha m, ha' m]
    · rintro (m | m)
      exacts [hb m, hb' m]

/-- Spanned surfaces are spanned side by side. -/
theorem Spans.sideBySide {Y : DisorientedSurface S T} {Y' : DisorientedSurface S' T'}
    (h : Y.Spans) (h' : Y'.Spans) : (Y.sideBySide Y').Spans := by
  refine ⟨fun R hR => ?_, fun c hc hm => ?_⟩
  · rcases Multiset.mem_add.1 hR with hR | hR <;> obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hR
    exacts [(h.nonempty P hP).image _, (h'.nonempty P hP).image _]
  · have hl : ∀ x, atomLabel (fun _ => false) (fun _ => false) c
        (leftAtom (S := S) (T := T) (S' := S') (T' := T') (Z := Y.Seam) (Z' := Y'.Seam) x) =
          atomLabel (fun _ => false) (fun _ => false) (fun z => c (inl z)) x := by
      rintro (x | x | x) <;> rfl
    have hr : ∀ x, atomLabel (fun _ => false) (fun _ => false) c
        (rightAtom (S := S) (T := T) (S' := S') (T' := T') (Z := Y.Seam) (Z' := Y'.Seam) x) =
          atomLabel (fun _ => false) (fun _ => false) (fun z => c (inr z)) x := by
      rintro (x | x | x) <;> rfl
    rintro (z | z)
    · refine h.eq_false (fun w => c (inl w)) (fun R hR x hx y hy => ?_) ?_ z
      · exact (hl x).symm.trans ((hc _ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hR))) _
          (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).trans (hl y))
      · rintro (m | m)
        exacts [hm (inl (inl m)), hm (inr (inl m))]
    · refine h'.eq_false (fun w => c (inr w)) (fun R hR x hx y hy => ?_) ?_ z
      · exact (hr x).symm.trans ((hc _ (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hR))) _
          (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).trans (hr y))
      · rintro (m | m)
        exacts [hm (inl (inr m)), hm (inr (inr m))]

variable {Y : DisorientedSurface S T} (α : Relabelling S S') (β : Relabelling T T')

/-- Labels along relabellings. -/
theorem isLabelledBy_relabel_iff {a : S'.Circle ⊕ S'.Mark → Bool}
    {b : T'.Circle ⊕ T'.Mark → Bool} :
    (Y.relabel α β).IsLabelledBy a b ↔
      Y.IsLabelledBy (a ∘ Sum.map α.circle α.mark) (b ∘ Sum.map β.circle β.mark) := by
  have key : ∀ (c : Y.Seam → Bool) (x : SurfaceAtom S T Y.Seam),
      atomLabel a b c (Sum.map α.circle (Sum.map β.circle id) x) =
        atomLabel (a ∘ Sum.map α.circle α.mark) (b ∘ Sum.map β.circle β.mark) c x := by
    intro c x; rcases x with x | x | x <;> rfl
  constructor
  · rintro ⟨c, hc, ha, hb⟩
    refine ⟨c, fun R hR x hx y hy => (key c x).symm.trans ((hc _ (Multiset.mem_map_of_mem _ hR) _
      (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).trans (key c y)),
      fun m => ?_, fun m => ?_⟩
    · simpa [relabel] using ha (α.mark m)
    · simpa [relabel] using hb (β.mark m)
  · rintro ⟨c, hc, ha, hb⟩
    refine ⟨c, fun R hR x hx y hy => ?_, fun m => ?_, fun m => ?_⟩
    · obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hR
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      exact (key c x).trans ((hc P hP x hx' y hy').trans (key c y).symm)
    · simpa [relabel] using ha (α.mark.symm m)
    · simpa [relabel] using hb (β.mark.symm m)

/-- A relabelled spanned surface is spanned. -/
theorem Spans.relabel (h : Y.Spans) : (Y.relabel α β).Spans := by
  refine ⟨fun R hR => ?_, fun c hc hm => h.eq_false c (fun R hR x hx y hy => ?_) ?_⟩
  · obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hR
    exact (h.nonempty P hP).image _
  · have key : ∀ x : SurfaceAtom S T Y.Seam, atomLabel (fun _ => false) (fun _ => false) c
        (Sum.map α.circle (Sum.map β.circle id) x) =
          atomLabel (fun _ => false) (fun _ => false) c x := by
      rintro (x | x | x) <;> rfl
    exact (key x).symm.trans ((hc _ (Multiset.mem_map_of_mem _ hR) _
      (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).trans (key y))
  · rintro (m | m)
    · refine Eq.trans (congrArg c ?_) (hm (inl (α.mark m)))
      show Y.seamOf _ = Y.seamOf (Sum.map α.mark.symm β.mark.symm (inl (α.mark m)))
      simp
    · refine Eq.trans (congrArg c ?_) (hm (inr (β.mark m)))
      show Y.seamOf _ = Y.seamOf (Sum.map α.mark.symm β.mark.symm (inr (β.mark m)))
      simp

/-- A product is spanned. -/
theorem spans_refl (T : DisorientedSmoothing) : (DisorientedSurface.refl T).Spans := by
  classical
  refine ⟨fun R hR => ?_, fun c _ hm z => hm (inl z)⟩
  obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 (show R ∈ productRegions T from hR)
  obtain ⟨x | x, -, rfl⟩ := Finset.mem_image.1 hB <;> exact Finset.insert_nonempty _ _

/-- A product on circles joins the two copies of each. -/
theorem isLabelledBy_refl_iff [IsEmpty T.Mark] {a b : T.Circle ⊕ T.Mark → Bool} :
    (DisorientedSurface.refl T).IsLabelledBy a b ↔ a = b := by
  classical
  constructor
  · rintro ⟨c, hc, -, -⟩
    funext x
    rcases x with x | m
    · refine hc ⟨{inl x, inr (inl x)}, 0, 0⟩ ?_ (inl x) ?_ (inr (inl x)) ?_
      · exact Multiset.mem_map.2 ⟨_, Finset.mem_image.2 ⟨inl x, Finset.mem_univ _, rfl⟩, rfl⟩
      all_goals simp
    · exact isEmptyElim m
  · rintro rfl
    refine ⟨fun m => isEmptyElim (show T.Mark from m), fun R hR => ?_, isEmptyElim, isEmptyElim⟩
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 (show R ∈ productRegions T from hR)
    obtain ⟨x | x, -, rfl⟩ := Finset.mem_image.1 hB
    · intro u hu v hv
      rcases Finset.mem_insert.1 hu with rfl | hu <;>
        rcases Finset.mem_insert.1 hv with rfl | hv <;>
        first
        | (obtain rfl := Finset.mem_singleton.1 hu; obtain rfl := Finset.mem_singleton.1 hv; rfl)
        | (obtain rfl := Finset.mem_singleton.1 hu; rfl)
        | (obtain rfl := Finset.mem_singleton.1 hv; rfl)
        | rfl
    · exact isEmptyElim x.1

/-- A picture glued beside a product keeps the labels of both. -/
theorem isLabelledBy_insertPicture_iff [IsEmpty T.Mark]
    {P : DisorientedSurface M DisorientedSmoothing.empty}
    {a : (T.Circle ⊕ M.Circle) ⊕ (T.Mark ⊕ M.Mark) → Bool} {b : T.Circle ⊕ T.Mark → Bool} :
    (insertPicture T P).IsLabelledBy a b ↔
      a ∘ Sum.map inl inl = b ∧ P.IsLabelledBy (a ∘ Sum.map inr inr) fun _ => false := by
  rw [insertPicture_eq_relabel]
  refine (isLabelledBy_relabel_iff _ _).trans
    (isLabelledBy_sideBySide_iff.trans (and_congr ?_ (iff_of_eq (congrArg₂ _ ?_ ?_))))
  · refine isLabelledBy_refl_iff.trans (iff_of_eq (congrArg₂ _ ?_ ?_)) <;>
      funext x <;> rcases x with x | x <;> rfl
  · funext x; rcases x with x | x <;> rfl
  · funext x; rcases x with x | x <;> exact isEmptyElim x

/-- A spanned picture glued beside a product is spanned. -/
theorem Spans.insertPicture {P : DisorientedSurface M DisorientedSmoothing.empty} (h : P.Spans) :
    (ClarkMorrisonWalker.insertPicture T P).Spans := by
  rw [insertPicture_eq_relabel]
  exact ((spans_refl T).sideBySide h).relabel _ _

/-- The label of an atom of a cobordism between circles. -/
def componentLabel (a : S.Circle ⊕ S.Mark → Bool) (b : T.Circle ⊕ T.Mark → Bool) :
    S.Circle ⊕ (T.Circle ⊕ Fin 0) → Bool :=
  Sum.elim (a ∘ inl) (Sum.elim (b ∘ inl) Fin.elim0)

variable [IsEmpty S.Mark] [IsEmpty T.Mark]
  {g : Cobordism (Smoothing.ofCircles S.Circle)
    (Smoothing.ofCircles T.Circle)}

/-- The labels of a plain surface are those constant on its components. -/
theorem isLabelledBy_plainSurface_iff {a : S.Circle ⊕ S.Mark → Bool}
    {b : T.Circle ⊕ T.Mark → Bool} :
    (plainSurface g).IsLabelledBy a b ↔ ∀ p ∈ g.components, ∀ x ∈ p.boundary, ∀ y ∈ p.boundary,
      componentLabel a b x = componentLabel a b y := by
  have key : ∀ (c : Empty → Bool) x, atomLabel a b c (plainAtom x) = componentLabel a b x := by
    rintro c (x | x | x) <;> first | rfl | exact x.elim0
  constructor
  · rintro ⟨c, hc, -, -⟩ p hp x hx y hy
    exact (key c x).symm.trans ((hc _ (Multiset.mem_map_of_mem _ hp) _
      (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).trans (key c y))
  · intro h
    refine ⟨Empty.elim, fun R hR x hx y hy => ?_, isEmptyElim, isEmptyElim⟩
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hR
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    exact (key Empty.elim x).trans ((h p hp x hx' y hy').trans (key Empty.elim y).symm)

/-- A plain surface is spanned if its components have boundary. -/
theorem spans_plainSurface_iff :
    (plainSurface g).Spans ↔ ∀ p ∈ g.components, p.boundary.Nonempty := by
  refine ⟨fun h p hp => Finset.image_nonempty.1 (h.nonempty _ (Multiset.mem_map_of_mem _ hp)),
    fun h => ⟨fun R hR => ?_, fun _ _ _ z => z.elim⟩⟩
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hR
  exact (h p hp).image _

end Canon.ClarkMorrisonWalker.DisorientedSurface

end
