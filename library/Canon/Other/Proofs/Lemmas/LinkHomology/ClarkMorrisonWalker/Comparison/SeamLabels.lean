import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Regluing
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateColours
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Composition

/-!
# Connectedness of a surface across its seams

Labels of the circles and marks at the ends of a surface which extend to its seams, constantly on
each region, say how the ends are connected when seams are forgotten. A surface is spanned if each
of its regions has an atom and is so connected to an end. Both pass to stacks.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.IsLabelledBy`;
* `ClarkMorrisonWalker.DisorientedSurface.Spans`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isLabelledBy_stack_iff`,
  `ClarkMorrisonWalker.DisorientedSurface.spans_stack_iff`;
* `ClarkMorrisonWalker.DisorientedSurface.IsColouredBy.xor`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker.DisorientedSurface

open BarNatan Sum

variable {S T U : DisorientedSmoothing}

/-- The label of an atom, from those of the circles and of the seams. -/
def atomLabel {Z : Type} (a : S.Circle ⊕ S.Mark → Bool) (b : T.Circle ⊕ T.Mark → Bool)
    (c : Z → Bool) : SurfaceAtom S T Z → Bool :=
  Sum.elim (a ∘ inl) (Sum.elim (b ∘ inl) (c ∘ Prod.fst))

/-- The labels of the ends extend to the seams, constantly on each region. -/
def IsLabelledBy (f : DisorientedSurface S T) (a : S.Circle ⊕ S.Mark → Bool)
    (b : T.Circle ⊕ T.Mark → Bool) : Prop :=
  ∃ c : f.Seam → Bool,
    (∀ R ∈ f.regions, ∀ x ∈ R.boundary, ∀ y ∈ R.boundary, atomLabel a b c x = atomLabel a b c y) ∧
    (∀ m, c (f.seamOf (inl m)) = a (inr m)) ∧ ∀ m, c (f.seamOf (inr m)) = b (inr m)

/-- Each region has an atom and is connected to an end across seams. -/
structure Spans (f : DisorientedSurface S T) : Prop where
  /-- Each region has an atom. -/
  nonempty : ∀ R ∈ f.regions, R.boundary.Nonempty
  /-- Labels that are false at the ends are false. -/
  eq_false : ∀ c : f.Seam → Bool, (∀ R ∈ f.regions, ∀ x ∈ R.boundary, ∀ y ∈ R.boundary,
      atomLabel (fun _ => false) (fun _ => false) c x =
        atomLabel (fun _ => false) (fun _ => false) c y) →
    (∀ m, c (f.seamOf m) = false) → ∀ z, c z = false

/-- Each atom lies on a region. -/
theorem exists_mem_region (f : DisorientedSurface S T) (x : SurfaceAtom S T f.Seam) :
    ∃ R ∈ f.regions, x ∈ R.boundary :=
  Multiset.countP_pos.1 (Nat.one_pos.trans_eq (f.countP_eq_one x).symm)

variable {f : DisorientedSurface S T} {g : DisorientedSurface T U}

/-- Labels pass along homeomorphisms. -/
theorem IsHomeomorphic.isLabelledBy {f' : DisorientedSurface S T} (h : f.IsHomeomorphic f')
    {a : S.Circle ⊕ S.Mark → Bool} {b : T.Circle ⊕ T.Mark → Bool} (hf : f.IsLabelledBy a b) :
    f'.IsLabelledBy a b := by
  obtain ⟨e, he, hreg⟩ := h
  obtain ⟨c, hc, ha, hb⟩ := hf
  have key : ∀ x, atomLabel a b (c ∘ e.symm) (renameSeams e x) = atomLabel a b c x := by
    rintro (x | x | x) <;> simp [atomLabel, renameSeams]
  refine ⟨c ∘ e.symm, fun R hR x hx y hy => ?_, fun m => ?_, fun m => ?_⟩
  · rw [← hreg] at hR
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hR
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    rw [key, key, hc P hP x' hx' y' hy']
  all_goals simp [← he, ha, hb]

/-- Being spanned passes along homeomorphisms. -/
theorem IsHomeomorphic.spans {f' : DisorientedSurface S T} (h : f.IsHomeomorphic f')
    (hf : f.Spans) : f'.Spans := by
  obtain ⟨e, he, hreg⟩ := h
  refine ⟨fun R hR => ?_, fun c hc hm z => ?_⟩
  · rw [← hreg] at hR
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hR
    exact (hf.nonempty P hP).image _
  · have key : ∀ x, atomLabel (S := S) (T := T) (fun _ => false) (fun _ => false) c
        (renameSeams e x) = atomLabel (fun _ => false) (fun _ => false) (c ∘ e) x := by
      rintro (x | x | x) <;> simp [atomLabel, renameSeams]
    have := hf.eq_false (c ∘ e) (fun P hP x hx y hy => ?_) (fun m => by simp [he, hm]) (e.symm z)
    · simpa using this
    · rw [← key, ← key]
      exact hc _ (hreg ▸ Multiset.mem_map_of_mem _ hP) _ (Finset.mem_image_of_mem _ hx) _
        (Finset.mem_image_of_mem _ hy)

/-- The label of an atom of a stack, from those of the three diagrams and of its seams. -/
def stackLabel (a : S.Circle ⊕ S.Mark → Bool) (b : T.Circle ⊕ T.Mark → Bool)
    (d : U.Circle ⊕ U.Mark → Bool) (C : f.StackedSeam g → Bool) : f.StackAtom g → Bool :=
  Sum.elim (a ∘ inl) (Sum.elim (b ∘ inl) (Sum.elim (d ∘ inl) (C ∘ Prod.fst)))

/-- The atoms of the lower surface keep their labels in the stack. -/
theorem stackLabel_lowerAtom {a b} {d : U.Circle ⊕ U.Mark → Bool} (C : f.StackedSeam g → Bool)
    (x : SurfaceAtom S T f.Seam) : stackLabel a b d C (lowerAtom f g x) =
      atomLabel a b (fun z => C (Quot.mk _ (inl z))) x := by
  rcases x with x | x | x <;> rfl

/-- The atoms of the upper surface keep their labels in the stack. -/
theorem stackLabel_upperAtom {b d} {a : S.Circle ⊕ S.Mark → Bool} (C : f.StackedSeam g → Bool)
    (x : SurfaceAtom T U g.Seam) : stackLabel a b d C (upperAtom f g x) =
      atomLabel b d (fun z => C (Quot.mk _ (inr z))) x := by
  rcases x with x | x | x <;> rfl

/-- The outer atoms keep their labels in the stack. -/
theorem stackLabel_outerAtom {a d} {b : T.Circle ⊕ T.Mark → Bool} (C : f.StackedSeam g → Bool)
    (x : SurfaceAtom S U (f.StackedSeam g)) :
    stackLabel a b d C (outerAtom f g x) = atomLabel a d C x := by
  rcases x with x | x | x <;> rfl

/-- Labels of the stack that are constant on its regions come from labels of the middle which are
constant on the regions of both surfaces. -/
theorem exists_middle_label {a : S.Circle ⊕ S.Mark → Bool} {d : U.Circle ⊕ U.Mark → Bool}
    (C : f.StackedSeam g → Bool)
    (hC : ∀ R ∈ (f.stack g).regions, ∀ x ∈ R.boundary, ∀ y ∈ R.boundary,
      atomLabel a d C x = atomLabel a d C y) :
    ∃ b : T.Circle ⊕ T.Mark → Bool, (∀ m, b (inr m) = C (Quot.mk _ (inl (f.seamOf (inr m))))) ∧
      (∀ R ∈ f.regions, ∀ x ∈ R.boundary, ∀ y ∈ R.boundary,
        atomLabel a b (fun z => C (Quot.mk _ (inl z))) x =
          atomLabel a b (fun z => C (Quot.mk _ (inl z))) y) ∧
      ∀ R ∈ g.regions, ∀ x ∈ R.boundary, ∀ y ∈ R.boundary,
        atomLabel b d (fun z => C (Quot.mk _ (inr z))) x =
          atomLabel b d (fun z => C (Quot.mk _ (inr z))) y := by
  classical
  let M : f.StackAtom g → Bool := fun z => decide (∃ Q ∈ amalgamate (stackPieces f g),
    z ∈ Q.boundary ∧ ∃ x, outerAtom f g x ∈ Q.boundary ∧ atomLabel a d C x = true)
  have houter : ∀ x, M (outerAtom f g x) = atomLabel a d C x := by
    intro x
    obtain ⟨R, hR, hx⟩ := exists_mem_region (f.stack g) x
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨Q', hQ', hxQ', x', hx', hl⟩ := of_decide_eq_true h
      exact (hC _ (Multiset.mem_map_of_mem _ hQ') x ((ComponentData.mem_comap_boundary _).2 hxQ')
        x' ((ComponentData.mem_comap_boundary _).2 hx')).trans hl
    · exact decide_eq_true
        ⟨Q, hQ, (ComponentData.mem_comap_boundary _).1 hx, x,
          (ComponentData.mem_comap_boundary _).1 hx, h⟩
  let b : T.Circle ⊕ T.Mark → Bool := Sum.elim (fun t => M (inr (inl t)))
    fun m => C (Quot.mk _ (inl (f.seamOf (inr m))))
  have hM : ∀ z, M z = stackLabel a b d C z := by
    rintro (s | t | u | v)
    · exact houter (inl s)
    · rfl
    · exact houter (inr (inl u))
    · exact houter (inr (inr v))
  have hpiece : ∀ p ∈ stackPieces f g, ∀ x ∈ p.boundary, ∀ y ∈ p.boundary, M x = M y := by
    intro p hp x hx y hy
    refine decide_eq_decide.2 (exists_congr fun Q => and_congr_right fun hQ => ?_)
    rw [(GluedTogether.of_mem hp hx hy) Q hQ]
  refine ⟨b, fun _ => rfl, fun R hR x hx y hy => ?_, fun R hR x hx y hy => ?_⟩
  · rw [← stackLabel_lowerAtom (d := d) C, ← stackLabel_lowerAtom (d := d) C, ← hM, ← hM]
    exact hpiece _ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hR))) _
      (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
  · rw [← stackLabel_upperAtom (a := a) C, ← stackLabel_upperAtom (a := a) C, ← hM, ← hM]
    exact hpiece _ (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hR))) _
      (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)

/-- **Connectedness of a stack**: its labels are those of both surfaces that agree in the middle. -/
theorem isLabelledBy_stack_iff {a : S.Circle ⊕ S.Mark → Bool} {d : U.Circle ⊕ U.Mark → Bool} :
    (f.stack g).IsLabelledBy a d ↔ ∃ b, f.IsLabelledBy a b ∧ g.IsLabelledBy b d := by
  constructor
  · rintro ⟨C, hC, hS, hU⟩
    obtain ⟨b, hb, hf, hg⟩ := exists_middle_label C hC
    refine ⟨b, ⟨_, hf, hS, fun m => (hb m).symm⟩, ⟨_, hg, fun m => ?_, hU⟩⟩
    exact ((hb m).trans (congrArg C (Quot.sound ⟨m, rfl, rfl⟩))).symm
  · rintro ⟨b, ⟨c, hc, hcS, hcT⟩, ⟨c', hc', hcT', hcU⟩⟩
    let C : f.StackedSeam g → Bool := Quot.lift (Sum.elim c c') (by
      rintro _ _ ⟨m, rfl, rfl⟩
      exact (hcT m).trans (hcT' m).symm)
    have hpiece : ∀ p ∈ stackPieces f g, ∀ x ∈ p.boundary, ∀ y ∈ p.boundary,
        stackLabel a b d C x = stackLabel a b d C y := by
      intro p hp x hx y hy
      rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.1 h <;>
        obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx <;>
        obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      · rw [stackLabel_lowerAtom, stackLabel_lowerAtom]
        exact hc R hR x hx' y hy'
      · rw [stackLabel_upperAtom, stackLabel_upperAtom]
        exact hc' R hR x hx' y hy'
    refine ⟨C, fun R hR x hx y hy => ?_, hcS, hcU⟩
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    exact (stackLabel_outerAtom C x).symm.trans ((label_eq_of_mem_amalgamate _ hpiece hQ
      ((ComponentData.mem_comap_boundary _).1 hx) ((ComponentData.mem_comap_boundary _).1 hy)).trans
        (stackLabel_outerAtom C y))

/-- **Spanned stacks**: both surfaces being spanned, the stack is if and only if the middle is
connected to the outer ends. -/
theorem spans_stack_iff (hf : f.Spans) (hg : g.Spans) :
    (f.stack g).Spans ↔
      ∀ b, f.IsLabelledBy (fun _ => false) b → g.IsLabelledBy b (fun _ => false) →
        b = fun _ => false := by
  constructor
  · rintro hfg b ⟨c, hc, hcS, hcT⟩ ⟨c', hc', hcT', hcU⟩
    let C : f.StackedSeam g → Bool := Quot.lift (Sum.elim c c') (by
      rintro _ _ ⟨m, rfl, rfl⟩
      exact (hcT m).trans (hcT' m).symm)
    let L := stackLabel (f := f) (g := g) (fun _ => false) b (fun _ => false) C
    have hpiece : ∀ p ∈ stackPieces f g, ∀ x ∈ p.boundary, ∀ y ∈ p.boundary, L x = L y := by
      intro p hp x hx y hy
      rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.1 h <;>
        obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx <;>
        obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy <;> simp only [L]
      · rw [stackLabel_lowerAtom, stackLabel_lowerAtom]
        exact hc R hR x hx' y hy'
      · rw [stackLabel_upperAtom, stackLabel_upperAtom]
        exact hc' R hR x hx' y hy'
    have hC : ∀ z, C z = false := hfg.eq_false C (fun R hR x hx y hy => by
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
      exact (stackLabel_outerAtom C x).symm.trans ((label_eq_of_mem_amalgamate L hpiece hQ
        ((ComponentData.mem_comap_boundary _).1 hx) ((ComponentData.mem_comap_boundary _).1
          hy)).trans
          (stackLabel_outerAtom C y))) (by
      rintro (m | m)
      exacts [hcS m, hcU m])
    funext y
    rcases y with t | m
    · obtain ⟨p, hp, ht⟩ : ∃ p ∈ stackPieces f g, inr (inl t) ∈ p.boundary := by
        obtain ⟨R, hR, ht⟩ := Multiset.countP_pos.1
          (Nat.one_pos.trans_eq (f.countP_eq_one (inr (inl t))).symm)
        exact ⟨_, Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hR)),
          Finset.mem_image.2 ⟨_, ht, rfl⟩⟩
      obtain ⟨Q, hQ, htQ⟩ := exists_mem_amalgamate_iff.2 ⟨p, hp, ht⟩
      obtain ⟨x, hx⟩ := hfg.nonempty _ (Multiset.mem_map_of_mem _ hQ)
      have := label_eq_of_mem_amalgamate L hpiece hQ htQ
        ((ComponentData.mem_comap_boundary _).1 hx)
      refine this.trans ((stackLabel_outerAtom C x).trans ?_)
      rcases x with x | x | x <;> first | rfl | exact hC x.1
    · exact (hcT m).symm.trans (hC (Quot.mk _ (inl (f.seamOf (inr m)))))
  · intro h
    have hfalse : ∀ C : f.StackedSeam g → Bool, (∀ R ∈ (f.stack g).regions, ∀ x ∈ R.boundary,
        ∀ y ∈ R.boundary, atomLabel (fun _ => false) (fun _ => false) C x =
          atomLabel (fun _ => false) (fun _ => false) C y) →
        (∀ m, C ((f.stack g).seamOf m) = false) → ∀ z, C z = false := by
      intro C hC hends
      obtain ⟨b, hb, hfc, hgc⟩ := exists_middle_label C hC
      have hb' : ∀ m, C (Quot.mk _ (inr (g.seamOf (inl m)))) = b (inr m) := fun m =>
        ((hb m).trans (congrArg C (Quot.sound ⟨m, rfl, rfl⟩))).symm
      obtain rfl := h b ⟨_, hfc, fun m => hends (inl m), fun m => (hb m).symm⟩
        ⟨_, hgc, hb', fun m => hends (inr m)⟩
      refine Quot.ind fun w => ?_
      rcases w with w | w
      · refine hf.eq_false (fun w => C (Quot.mk _ (inl w))) hfc ?_ w
        rintro (m | m)
        exacts [hends (inl m), (hb m).symm]
      · refine hg.eq_false (fun w => C (Quot.mk _ (inr w))) hgc ?_ w
        rintro (m | m)
        exacts [hb' m, hends (inr m)]
    refine ⟨fun R hR => ?_, hfalse⟩
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    by_contra hne
    have hout : ∀ x, outerAtom f g x ∉ Q.boundary := fun x hx =>
      hne ⟨x, (ComponentData.mem_comap_boundary _).2 hx⟩
    obtain ⟨z, hz⟩ := nonempty_of_mem_amalgamate (fun p hp => by
      rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.1 h
      exacts [(hf.nonempty R hR).image _, (hg.nonempty R hR).image _]) hQ
    obtain ⟨t, rfl⟩ : ∃ t, z = inr (inl t) := by
      rcases z with s | t | u | v
      exacts [(hout (inl s) hz).elim, ⟨t, rfl⟩, (hout (inr (inl u)) hz).elim,
        (hout (inr (inr v)) hz).elim]
    let b : T.Circle ⊕ T.Mark → Bool :=
      Sum.elim (fun t' => decide (inr (inl t') ∈ Q.boundary)) fun _ => false
    have hL : ∀ x, stackLabel (f := f) (g := g) (fun _ => false) b (fun _ => false)
        (fun _ => false) x = decide (x ∈ Q.boundary) := by
      rintro (s | t' | u | v)
      · exact (decide_eq_false (hout (inl s))).symm
      · rfl
      · exact (decide_eq_false (hout (inr (inl u)))).symm
      · exact (decide_eq_false (hout (inr (inr v)))).symm
    have hsame : ∀ p ∈ stackPieces f g, ∀ x ∈ p.boundary, ∀ y ∈ p.boundary,
        stackLabel (f := f) (g := g) (fun _ => false) b (fun _ => false) (fun _ => false) x =
          stackLabel (fun _ => false) b (fun _ => false) (fun _ => false) y :=
      fun p hp x hx y hy => by
        rw [hL, hL]
        exact decide_eq_decide.2 ((GluedTogether.of_mem hp hx hy) Q hQ)
    have hfb : f.IsLabelledBy (fun _ => false) b := by
      refine ⟨fun _ => false, fun R hR x hx y hy => ?_, fun _ => rfl, fun _ => rfl⟩
      have := hsame _ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hR))) _
        (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
      rwa [stackLabel_lowerAtom, stackLabel_lowerAtom] at this
    have hgb : g.IsLabelledBy b (fun _ => false) := by
      refine ⟨fun _ => false, fun R hR x hx y hy => ?_, fun _ => rfl, fun _ => rfl⟩
      have := hsame _ (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hR))) _
        (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
      rwa [stackLabel_upperAtom, stackLabel_upperAtom] at this
    have := congrFun (h b hfb hgb) (inl t)
    simp [b, hz] at this

/-- Colours flipped by labels are colours. -/
theorem IsColouredBy.xor {cS : S.Circle ⊕ S.Mark × Bool → Bool}
    {cT : T.Circle ⊕ T.Mark × Bool → Bool} (h : f.IsColouredBy cS cT)
    {a : S.Circle ⊕ S.Mark → Bool} {b : T.Circle ⊕ T.Mark → Bool} (hl : f.IsLabelledBy a b) :
    f.IsColouredBy (fun x => cS x ^^ a (x.map id Prod.fst))
      (fun x => cT x ^^ b (x.map id Prod.fst)) := by
  obtain ⟨c, hc, hcS, hcT⟩ := h
  obtain ⟨l, hl, hlS, hlT⟩ := hl
  have key : ∀ x : SurfaceAtom S T f.Seam,
      atomColour (fun y => cS y ^^ a (y.map id Prod.fst))
          (fun y => cT y ^^ b (y.map id Prod.fst)) (fun z => c z ^^ l z) x =
        (atomColour cS cT c x ^^ atomLabel a b l x) := by
    rintro (x | x | ⟨z, s⟩) <;> [rfl; rfl; skip]
    cases s <;> simp [atomColour, atomLabel]
  refine ⟨fun z => c z ^^ l z, fun R hR x hx y hy => ?_, fun m s => ?_, fun m s => ?_⟩
  · rw [key, key, hc R hR x hx y hy, hl R hR x hx y hy]
  · rw [key, hcS]
    exact congrArg (cS (inr (m, s)) ^^ ·) (hlS m)
  · rw [key, hcT]
    exact congrArg (cT (inr (m, s)) ^^ ·) (hlT m)

end Canon.ClarkMorrisonWalker.DisorientedSurface

end
