import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourCriterion
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColouredStack
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamLabels
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamedColourRelations
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateColours
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Composition

/-!
# The weight of a coloured surface

A coloured surface has two numbers: the sign of its closed seams, one `-1` for each with a false
fringed side, and the sum of the degrees of its true regions. Under stacking the degrees add, and
the signs multiply with a further sign for each seam closed in the middle. Without marks at the
ends these numbers give the value of the surface at the colours.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.HasWeight`;
* `ClarkMorrisonWalker.DisorientedSurface.SpansFromBelow`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.HasWeight.stack`;
* `ClarkMorrisonWalker.DisorientedSurface.HasWeight.seamedColour_eq`;
* `ClarkMorrisonWalker.homColour_ofSurface_comp_eq_zero`,
  `ClarkMorrisonWalker.homColour_comp_ofSurface_eq_zero`.
-/

noncomputable section

open scoped Classical

namespace Canon.BarNatan

variable {A A' : Type*}

/-- The sum of the degrees of the components with a label of colour true. -/
def trueDegree (κ : A → Bool) (F : Multiset (ComponentData A)) : ℤ :=
  (F.map fun p => if ∃ a ∈ p.boundary, κ a = true then p.degree else 0).sum

/-- Families add. -/
theorem trueDegree_add (κ : A → Bool) (F G : Multiset (ComponentData A)) :
    trueDegree κ (F + G) = trueDegree κ F + trueDegree κ G := by
  simp [trueDegree]

/-- Renamed components have the degrees of the pulled back colours. -/
theorem trueDegree_map [DecidableEq A'] (φ : A → A') (κ : A' → Bool)
    (F : Multiset (ComponentData A)) :
    trueDegree κ (F.map (ComponentData.map φ)) = trueDegree (κ ∘ φ) F := by
  simp only [trueDegree, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
  simp

variable [DecidableEq A]

open ComponentData in
/-- Gluing keeps the true degree, if each component has one colour. -/
theorem trueDegree_amalgamate (κ : A → Bool) {F : Multiset (ComponentData A)}
    (hF : ∀ p ∈ F, ∀ a ∈ p.boundary, ∀ b ∈ p.boundary, κ a = κ b) :
    trueDegree κ (amalgamate F) = trueDegree κ F := by
  induction F using Multiset.induction with
  | empty => rfl
  | cons p F ih =>
    have hF' : ∀ q ∈ F, ∀ a ∈ q.boundary, ∀ b ∈ q.boundary, κ a = κ b :=
      fun q hq => hF q (Multiset.mem_cons_of_mem hq)
    have hG : ∀ q ∈ amalgamate F, ∀ a ∈ q.boundary, ∀ b ∈ q.boundary, κ a = κ b :=
      fun q hq a ha b hb => label_eq_of_mem_amalgamate κ hF' hq ha hb
    have hp := hF p (Multiset.mem_cons_self _ _)
    have hout : amalgamate (p ::ₘ F) = insertComponent p (amalgamate F) := by
      rw [amalgamate, Multiset.foldr_cons]
      rfl
    have hcons : trueDegree κ (p ::ₘ F) = trueDegree κ {p} + trueDegree κ (amalgamate F) := by
      rw [ih hF', ← trueDegree_add, Multiset.singleton_add]
    rw [hout, hcons, insertComponent]
    conv_rhs => rw [← Multiset.filter_add_not (Meets p) (amalgamate F)]
    rw [← Multiset.singleton_add, trueDegree_add, trueDegree_add, ← add_assoc]
    refine congrArg (· + _) ?_
    set M := (amalgamate F).filter (Meets p)
    have hcol : ∀ q ∈ M, ((∃ a ∈ q.boundary, κ a = true) ↔ ∃ a ∈ p.boundary, κ a = true) := by
      intro q hq
      obtain ⟨hq, hm⟩ := Multiset.mem_filter.1 hq
      obtain ⟨x, hxp, hxq⟩ := meets_iff.1 hm
      constructor
      · rintro ⟨a, ha, hat⟩
        exact ⟨x, hxp, (hG q hq x hxq a ha).trans hat⟩
      · rintro ⟨a, ha, hat⟩
        exact ⟨x, hxq, (hp x hxp a ha).trans hat⟩
    have hsum : ∀ G : Multiset (ComponentData A),
        G.sum.degree = (G.map ComponentData.degree).sum ∧
          ∀ a, a ∈ G.sum.boundary ↔ ∃ q ∈ G, a ∈ q.boundary := by
      intro G
      induction G using Multiset.induction with
      | empty => exact ⟨rfl, fun a => by simp⟩
      | cons q G ihG =>
        rw [Multiset.sum_cons]
        refine ⟨by rw [add_degree, ihG.1, Multiset.map_cons, Multiset.sum_cons], fun a => ?_⟩
        simp [ihG.2 a]
    obtain ⟨hdeg, hbd⟩ := hsum M
    have hmem : (∃ a ∈ (p + M.sum).boundary, κ a = true) ↔ ∃ a ∈ p.boundary, κ a = true := by
      constructor
      · rintro ⟨a, ha, hat⟩
        rw [add_boundary, Finset.mem_union, hbd] at ha
        rcases ha with ha | ⟨q, hq, ha⟩
        exacts [⟨a, ha, hat⟩, (hcol q hq).1 ⟨a, ha, hat⟩]
      · rintro ⟨a, ha, hat⟩
        exact ⟨a, by simp [ha], hat⟩
    simp only [trueDegree, Multiset.map_singleton, Multiset.sum_singleton]
    by_cases ht : ∃ a ∈ p.boundary, κ a = true
    · have hMsum : (M.map fun q => if ∃ a ∈ q.boundary, κ a = true then q.degree else 0) =
          M.map ComponentData.degree :=
        Multiset.map_congr rfl fun q hq => if_pos ((hcol q hq).2 ht)
      rw [if_pos (hmem.2 ht), if_pos ht, hMsum, add_degree, hdeg]
    · have hMsum : (M.map fun q => if ∃ a ∈ q.boundary, κ a = true then q.degree else 0) =
          M.map fun _ => 0 :=
        Multiset.map_congr rfl fun q hq => if_neg (mt (hcol q hq).1 ht)
      rw [if_neg (mt hmem.1 ht), if_neg ht, hMsum]
      simp

end Canon.BarNatan

namespace Canon.ClarkMorrisonWalker.DisorientedSurface

open BarNatan ComponentData Sum

variable {S T U : DisorientedSmoothing}

/-- The sign of a fringed side: `-1` if it is false. -/
def fringeSign (b : Bool) : ℂ :=
  if b = true then 1 else -1

/-- The seams without ends. -/
def closedSeams (f : DisorientedSurface S T) : Finset f.Seam :=
  Finset.univ.filter fun z => ∀ m, f.seamOf m ≠ z

/-- The surface has a colouring with these colours of the ends for which the closed seams have
this sign and the true regions these degrees in all. -/
def HasWeight (f : DisorientedSurface S T) (cS : S.Circle ⊕ S.Mark × Bool → Bool)
    (cT : T.Circle ⊕ T.Mark × Bool → Bool) (s : ℂ) (d : ℤ) : Prop :=
  ∃ c : f.Seam → Bool,
    (∀ R ∈ f.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary,
      atomColour cS cT c a = atomColour cS cT c b) ∧
    (∀ m b, atomColour cS cT c (inr (inr (f.seamOf (inl m), b))) = cS (inr (m, b))) ∧
    (∀ m b, atomColour cS cT c (inr (inr (f.seamOf (inr m), b))) = cT (inr (m, b))) ∧
    ∏ z ∈ f.closedSeams, fringeSign (c z) = s ∧
    trueDegree (atomColour cS cT c) f.regions = d

/-- The surface is spanned and each cell after it is connected to one before it. -/
structure SpansFromBelow (f : DisorientedSurface S T) : Prop where
  /-- It is spanned. -/
  spans : f.Spans
  /-- Labels that are false before are false after. -/
  eq_false : ∀ b, f.IsLabelledBy (fun _ => false) b → b = fun _ => false

variable {f : DisorientedSurface S T} {g : DisorientedSurface T U}
  {cS : S.Circle ⊕ S.Mark × Bool → Bool} {cT : T.Circle ⊕ T.Mark × Bool → Bool}
  {cU : U.Circle ⊕ U.Mark × Bool → Bool} {s t : ℂ} {d e : ℤ}

/-- A surface with a weight is coloured. -/
theorem HasWeight.isColouredBy (h : f.HasWeight cS cT s d) : f.IsColouredBy cS cT :=
  let ⟨c, h₁, h₂, h₃, _⟩ := h
  ⟨c, h₁, h₂, h₃⟩

/-- Every coloured surface has a weight. -/
theorem IsColouredBy.exists_hasWeight (h : f.IsColouredBy cS cT) :
    ∃ s d, f.HasWeight cS cT s d :=
  let ⟨c, h₁, h₂, h₃⟩ := h
  ⟨_, _, c, h₁, h₂, h₃, rfl, rfl⟩

/-- A stack of surfaces spanned from below is so. -/
theorem SpansFromBelow.stack (hf : f.SpansFromBelow) (hg : g.SpansFromBelow) :
    (f.stack g).SpansFromBelow :=
  ⟨(spans_stack_iff hf.spans hg.spans).2 fun b hb _ => hf.eq_false b hb, fun u hu => by
    obtain ⟨b, hb, hb'⟩ := isLabelledBy_stack_iff.1 hu
    obtain rfl := hf.eq_false b hb
    exact hg.eq_false u hb'⟩

section stack

variable (f g)

/-- A seam of one of two surfaces, if it has no ends. -/
def closedPart : f.Seam ⊕ g.Seam → Option (f.Seam ⊕ g.Seam) := fun x =>
  if (∀ m, Sum.map f.seamOf g.seamOf m ≠ x) then some x else none

theorem closedPart_eq_of_mk_eq {x y : f.Seam ⊕ g.Seam}
    (h : (Quot.mk _ x : f.StackedSeam g) = Quot.mk _ y) :
    closedPart f g x = closedPart f g y := by
  refine congrArg (Quot.lift (closedPart f g) ?_) h
  rintro _ _ ⟨m, rfl, rfl⟩
  simp only [closedPart]
  rw [if_neg fun h => h (inl (inr m)) rfl, if_neg fun h => h (inr (inl m)) rfl]

/-- A seam without ends stays one in the stack and is glued to no other. -/
theorem eq_of_mk_eq_of_closed {x y : f.Seam ⊕ g.Seam}
    (hx : ∀ m, Sum.map f.seamOf g.seamOf m ≠ x)
    (h : (Quot.mk _ y : f.StackedSeam g) = Quot.mk _ x) : y = x := by
  have := closedPart_eq_of_mk_eq f g h
  rw [closedPart, closedPart, if_pos hx] at this
  split_ifs at this
  exact Option.some_injective _ this

variable {f g}

/-- **The weight of a stack.** The true degrees add, and the signs multiply with one for each
middle seam closed in the stack, read at a set of marks that meets each such seam once. -/
theorem HasWeight.stack (hf : f.HasWeight cS cT s d) (hg : g.HasWeight cT cU t e)
    (hsp : (f.stack g).Spans) (reps : Finset T.Mark)
    (hinner : ∀ r ∈ reps, ∀ o, stackedSeamOf f g o ≠ stackedSeamAt f g (inl (inr r)))
    (hinj : ∀ r ∈ reps, ∀ r' ∈ reps,
      stackedSeamAt f g (inl (inr r)) = stackedSeamAt f g (inl (inr r')) → r = r')
    (hcover : ∀ m, (∃ o, stackedSeamOf f g o = stackedSeamAt f g (inl (inr m))) ∨
      ∃ r ∈ reps, stackedSeamAt f g (inl (inr r)) = stackedSeamAt f g (inl (inr m))) :
    (f.stack g).HasWeight cS cU (s * t * ∏ r ∈ reps, fringeSign (cT (inr (r, true))))
      (d + e) := by
  obtain ⟨c, hc, hcS, hcT, hs, hd⟩ := hf
  obtain ⟨c', hc', hcT', hcU, ht, he⟩ := hg
  let C := stackSeamColour hcT hcT'
  let M := stackAtomColour hcT hcT'
  have hlow : ∀ a, M (lowerAtom f g a) = atomColour cS cT c a := stackAtomColour_lower hcT hcT'
  have hupp : ∀ a, M (upperAtom f g a) = atomColour cT cU c' a := stackAtomColour_upper hcT hcT'
  have houter : ∀ a, atomColour cS cU C a = M (outerAtom f g a) := stackAtomColour_outer hcT hcT'
  have hpiece := stackAtomColour_eq_of_mem hcT hcT' hc hc'
  have hmerge : ∀ Q ∈ amalgamate (stackPieces f g), ∀ a ∈ Q.boundary, ∀ a' ∈ Q.boundary,
      M a = M a' := fun Q hQ a ha a' ha' => label_eq_of_mem_amalgamate M hpiece hQ ha ha'
  refine ⟨C, fun R hR a ha b hb => ?_, fun m b => hcS m b, fun m b => hcU m b, ?_, ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    exact (houter a).trans ((hmerge Q hQ _ ((ComponentData.mem_comap_boundary _).1 ha)
      _ ((ComponentData.mem_comap_boundary _).1 hb)).trans (houter b).symm)
  · let A : Finset (f.StackedSeam g) := f.closedSeams.image fun z => Quot.mk _ (inl z)
    let B : Finset (f.StackedSeam g) := g.closedSeams.image fun z => Quot.mk _ (inr z)
    let N : Finset (f.StackedSeam g) := reps.image fun r => stackedSeamAt f g (inl (inr r))
    have hA : ∀ z ∈ f.closedSeams, ∀ m, Sum.map f.seamOf g.seamOf m ≠ inl z := by
      rintro z hz (m | m)
      · exact fun h => (Finset.mem_filter.1 hz).2 m (Sum.inl_injective h)
      · exact Sum.inr_ne_inl
    have hB : ∀ z ∈ g.closedSeams, ∀ m, Sum.map f.seamOf g.seamOf m ≠ inr z := by
      rintro z hz (m | m)
      · exact Sum.inl_ne_inr
      · exact fun h => (Finset.mem_filter.1 hz).2 m (Sum.inr_injective h)
    have hend : ∀ x : StackMark S T U, ∃ y, stackedSeamAt f g x = Quot.mk _ y ∧
        ∃ m, Sum.map f.seamOf g.seamOf m = y := fun x => by
      rcases x with m | m
      exacts [⟨_, rfl, inl m, rfl⟩, ⟨_, rfl, inr m, rfl⟩]
    have heq : (f.stack g).closedSeams = (A ∪ B) ∪ N := by
      ext z
      obtain ⟨x, rfl⟩ := Quot.exists_rep z
      constructor
      · intro hz
        have hz' : ∀ o, stackedSeamOf f g o ≠ Quot.mk _ x := (Finset.mem_filter.1 hz).2
        have hmid : ∀ m, stackedSeamAt f g (inl (inr m)) = Quot.mk _ x →
            (Quot.mk _ x : f.StackedSeam g) ∈ N := fun m hm => by
          rcases hcover m with ⟨o, ho⟩ | ⟨r, hr, he'⟩
          · exact absurd (ho.trans hm) (hz' o)
          · exact Finset.mem_image.2 ⟨r, hr, he'.trans hm⟩
        rcases x with z | z
        · by_cases hcl : z ∈ f.closedSeams
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨z, hcl, rfl⟩))
          · obtain ⟨m, rfl⟩ : ∃ m, f.seamOf m = z := not_forall_not.1 fun h =>
              hcl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            rcases m with m | m
            · exact absurd rfl (hz' (inl m))
            · exact Finset.mem_union_right _ (hmid m rfl)
        · by_cases hcl : z ∈ g.closedSeams
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨z, hcl, rfl⟩))
          · obtain ⟨m, rfl⟩ : ∃ m, g.seamOf m = z := not_forall_not.1 fun h =>
              hcl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            rcases m with m | m
            · exact Finset.mem_union_right _ (hmid m (stackedSeamAt_otherCopy f g (inr (inl m))))
            · exact absurd rfl (hz' (inr m))
      · intro hz
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun o ho => ?_⟩
        obtain ⟨y, hy, m, hm⟩ := hend (outerMark o)
        replace ho := hy.symm.trans ho
        rcases Finset.mem_union.1 hz with hz | hz
        · rcases Finset.mem_union.1 hz with hz | hz <;>
            obtain ⟨z, hzc, hz⟩ := Finset.mem_image.1 hz
          · exact hA z hzc m (hm.trans (eq_of_mk_eq_of_closed f g (hA z hzc) (ho.trans hz.symm)))
          · exact hB z hzc m (hm.trans (eq_of_mk_eq_of_closed f g (hB z hzc) (ho.trans hz.symm)))
        · obtain ⟨r, hr, hz⟩ := Finset.mem_image.1 hz
          exact hinner r hr o ((hy.trans ho).trans hz.symm)
    have hAB : Disjoint A B := Finset.disjoint_left.2 fun z h h' => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h'
      exact Sum.inr_ne_inl (eq_of_mk_eq_of_closed f g (hA a ha) hb)
    have hN : Disjoint (A ∪ B) N := Finset.disjoint_left.2 fun z h h' => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h'
      obtain ⟨y, hy, m, hm⟩ := hend (inl (inr r))
      rcases Finset.mem_union.1 h with h | h <;> obtain ⟨a, ha, h⟩ := Finset.mem_image.1 h
      · exact hA a ha m (hm.trans (eq_of_mk_eq_of_closed f g (hA a ha) (hy.symm.trans h.symm)))
      · exact hB a ha m (hm.trans (eq_of_mk_eq_of_closed f g (hB a ha) (hy.symm.trans h.symm)))
    rw [heq]
    erw [Finset.prod_union hN, Finset.prod_union hAB]
    rw [Finset.prod_image fun a ha b _ h =>
        (Sum.inl_injective (eq_of_mk_eq_of_closed f g (hA a ha) h.symm)).symm,
      Finset.prod_image fun a ha b _ h =>
        (Sum.inr_injective (eq_of_mk_eq_of_closed f g (hB a ha) h.symm)).symm,
      Finset.prod_image fun a ha b hb h => hinj a ha b hb h]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) hs ht) (Finset.prod_congr rfl fun r _ => ?_)
    exact congrArg fringeSign (hcT r true)
  · show trueDegree (atomColour cS cU C) (stackedRegions f g) = d + e
    have hnonempty := hsp.nonempty
    have key : trueDegree (atomColour cS cU C) (stackedRegions f g) =
        trueDegree M (amalgamate (stackPieces f g)) := by
      rw [stackedRegions, trueDegree, Multiset.map_map]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun Q hQ => ?_)
      obtain ⟨a, ha⟩ := hnonempty _ (Multiset.mem_map_of_mem _ hQ)
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨b, hb, hbt⟩
        exact ⟨_, (ComponentData.mem_comap_boundary _).1 hb, (houter b).symm.trans hbt⟩
      · rintro ⟨x, hx, hxt⟩
        exact ⟨a, ha, (houter a).trans
          ((hmerge Q hQ _ ((ComponentData.mem_comap_boundary _).1 ha) x hx).trans hxt)⟩
    rw [key, trueDegree_amalgamate M hpiece, stackPieces, trueDegree_add, trueDegree_map,
      trueDegree_map, show M ∘ lowerAtom f g = atomColour cS cT c from funext hlow,
      show M ∘ upperAtom f g = atomColour cT cU c' from funext hupp, hd, he]

end stack

section value

variable [IsEmpty S.Mark] [IsEmpty T.Mark]

/-- **Without marks at the ends** the value of a spanned undotted surface at the colours is the
sign of its seams times `i` to a quarter of the true degree. -/
theorem HasWeight.seamedColour_eq (h : f.HasWeight cS cT s d) (hu : f.IsUndotted)
    (hsp : f.Spans) :
    ∃ n : ℤ, d = 4 * n ∧
      f.seamedColour (fun x => cS (inl x)) (fun y => cT (inl y)) = s * Complex.I ^ n := by
  obtain ⟨c, hc, -, -, hs, hd⟩ := h
  have hside : ∀ b : f.Seam → Bool, (sideColour (fun x => cS (inl x)) (fun y => cT (inl y)) b :
      SurfaceAtom S T f.Seam → Bool) = atomColour cS cT b := fun b => by
    funext a
    rcases a with a | a | a <;> rfl
  have hall : f.closedSeams = Finset.univ :=
    Finset.filter_true_of_mem fun z _ m => isEmptyElim m
  have hval : ∀ F : Multiset (ComponentData (SurfaceAtom S T f.Seam)),
      (∀ p ∈ F, p ∈ f.regions) →
        ∃ n : ℤ, trueDegree (atomColour cS cT c) F = 4 * n ∧
          dottedColourValue (atomColour cS cT c)
            (F.map fun p => ⟨p.boundary, p.degree / 4, p.dots⟩) = Complex.I ^ n := by
    intro F
    induction F using Multiset.induction with
    | empty => exact fun _ => ⟨0, rfl, by simp [dottedColourValue, colourValue]⟩
    | cons p F ih =>
      intro hF
      have hp := hF p (Multiset.mem_cons_self _ _)
      obtain ⟨n, hn, hv⟩ := ih fun q hq => hF q (Multiset.mem_cons_of_mem hq)
      obtain ⟨g, hg⟩ := f.exists_degree_eq_of_markless hp
      obtain ⟨a, ha⟩ := hsp.nonempty p hp
      set col := atomColour cS cT c
      have hconst : ∀ x ∈ p.boundary, col x = col a := fun x hx => hc p hp x hx a ha
      have hone : ∀ q : ComponentData (SurfaceAtom S T f.Seam), q.boundary = p.boundary →
          componentColourValue col q = colourWeight (col a) q.degree := fun q hq => by
        rw [componentColourValue_of_mem col (hq.symm ▸ ha), if_pos fun x hx => hconst x (hq ▸ hx)]
      rw [Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add,
        dottedColourValue_add, hv, trueDegree_add, hn]
      have hd0 : dottedColourValue col {(⟨p.boundary, p.degree / 4, p.dots⟩ : ComponentData _)} =
          GaussianInt.toComplex (colourWeight (col a) (p.degree / 4)) := by
        simp [dottedColourValue, colourValue, dropDots, hu p hp, hone]
      rw [hd0, toComplex_colourWeight]
      cases hcol : col a with
      | false =>
        refine ⟨n, ?_, by simp⟩
        simp only [trueDegree, Multiset.map_singleton, Multiset.sum_singleton]
        rw [if_neg]
        · simp
        · rintro ⟨x, hx, hxt⟩
          exact Bool.false_ne_true (hcol.symm.trans ((hconst x hx).symm.trans hxt))
      | true =>
        refine ⟨p.degree / 4 + n, ?_, by simp [zpow_add₀ Complex.I_ne_zero]⟩
        simp only [trueDegree, Multiset.map_singleton, Multiset.sum_singleton]
        rw [if_pos ⟨a, ha, hcol⟩]
        omega
  obtain ⟨n, hn, hv⟩ := hval f.regions fun _ h => h
  refine ⟨n, hd.symm.trans hn, ?_⟩
  rw [seamedColour, Finset.sum_eq_single c]
  · rw [hside, ← hs, hall]
    exact congrArg (_ * ·) hv
  · intro b _ hb
    refine mul_eq_zero_of_right _ ?_
    rw [hside, dottedColourValue]
    refine mul_eq_zero_of_left ?_ _
    by_contra h0
    refine hb (funext fun z => ?_)
    have hbc : ∀ R ∈ f.regions, ∀ x ∈ R.boundary, ∀ y ∈ R.boundary,
        atomColour cS cT b x = atomColour cS cT b y := by
      intro R hR x hx y hy
      by_contra hne
      refine h0 ((congrArg _ (colourValue_eq_zero _ ?_
        (componentColourValue_eq_zero _ (p := dropDots ⟨R.boundary, R.degree / 4, R.dots⟩)
          hx hy hne))).trans (map_zero _))
      exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hR)
    have key : ∀ x, atomLabel (fun _ => false) (fun _ => false) (fun w => b w ^^ c w) x =
        (atomColour cS cT b x ^^ atomColour cS cT c x) := by
      rintro (x | x | ⟨w, _ | _⟩) <;> simp [atomLabel, atomColour]
    have := hsp.eq_false (fun w => b w ^^ c w) (fun R hR x hx y hy => by
      rw [key, key, hbc R hR x hx y hy, hc R hR x hx y hy]) (fun m => isEmptyElim m) z
    revert this
    cases b z <;> cases c z <;> simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Seams have signs, so a weight has a sign that is not zero. -/
theorem HasWeight.sign_ne_zero {S T : DisorientedSmoothing} {f : DisorientedSurface S T}
    {cS : S.Circle ⊕ S.Mark × Bool → Bool} {cT : T.Circle ⊕ T.Mark × Bool → Bool} {s : ℂ} {d : ℤ}
    (h : f.HasWeight cS cT s d) : s ≠ 0 := by
  obtain ⟨c, -, -, -, rfl, -⟩ := h
  exact Finset.prod_ne_zero_iff.2 fun z _ => by unfold fringeSign; split <;> norm_num

end value

section lower

/-- A coloured stack has colours in the middle with which both surfaces are coloured. -/
theorem IsColouredBy.exists_middle (h : (f.stack g).IsColouredBy cS cU) :
    ∃ cT, f.IsColouredBy cS cT ∧ g.IsColouredBy cT cU := by
  obtain ⟨C, hC, hS, hU⟩ := h
  set col := atomColour cS cU C
  let M : f.StackAtom g → Bool := fun a => decide (∃ Q ∈ amalgamate (stackPieces f g),
    a ∈ Q.boundary ∧ ∃ b, outerAtom f g b ∈ Q.boundary ∧ col b = true)
  have houter : ∀ a, M (outerAtom f g a) = col a := by
    intro a
    refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => decide_eq_true ?_⟩
    · obtain ⟨Q, hQ, haQ, b, hb, hbt⟩ := of_decide_eq_true h
      exact (hC _ (Multiset.mem_map_of_mem _ hQ) a ((ComponentData.mem_comap_boundary _).2 haQ)
        b ((ComponentData.mem_comap_boundary _).2 hb)).trans hbt
    · obtain ⟨R, hR, ha⟩ := exists_mem_region (f.stack g) a
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
      exact ⟨Q, hQ, (ComponentData.mem_comap_boundary _).1 ha, a,
        (ComponentData.mem_comap_boundary _).1 ha, h⟩
  let cT : T.Circle ⊕ T.Mark × Bool → Bool := Sum.elim (fun t => M (inr (inl t)))
    fun m => col (inr (inr (Quot.mk _ (inl (f.seamOf (inr m.1))), m.2)))
  let c : f.Seam → Bool := fun w => C (Quot.mk _ (inl w))
  let c' : g.Seam → Bool := fun w => C (Quot.mk _ (inr w))
  have hlow : ∀ a, M (lowerAtom f g a) = atomColour cS cT c a := by
    rintro (a | a | ⟨w, b⟩)
    · exact houter (inl a)
    · rfl
    · exact houter (inr (inr (Quot.mk _ (inl w), b)))
  have hupp : ∀ a, M (upperAtom f g a) = atomColour cT cU c' a := by
    rintro (a | a | ⟨w, b⟩)
    · rfl
    · exact houter (inr (inl a))
    · exact houter (inr (inr (Quot.mk _ (inr w), b)))
  have hmid : ∀ m : T.Mark, (Quot.mk _ (inr (g.seamOf (inl m))) : f.StackedSeam g) =
      Quot.mk _ (inl (f.seamOf (inr m))) := fun m =>
    (stackedSeamAt_otherCopy f g (inl (inr m))).trans rfl
  have key : ∀ p ∈ stackPieces f g, ∀ a ∈ p.boundary, ∀ b ∈ p.boundary, M a = M b :=
    fun p hp a ha b hb =>
      decide_eq_decide.2 (exists_congr fun Q => and_congr_right fun hQ => by
        rw [(GluedTogether.of_mem hp ha hb) Q hQ])
  refine ⟨cT, ⟨c, fun R hR a ha b hb => ?_, hS, fun m b => rfl⟩,
    ⟨c', fun R hR a ha b hb => ?_, fun m b => ?_, hU⟩⟩
  · rw [← hlow, ← hlow]
    exact key _ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hR))) _
      (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
  · rw [← hupp, ← hupp]
    exact key _ (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hR))) _
      (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
  · show (bif b then C _ else !C _) = bif b then C _ else !C _
    rw [hmid]

variable [IsEmpty S.Mark]

/-- If a stack has a nonzero value, both surfaces are coloured by the colours at the outer ends and
some colours in the middle. -/
theorem exists_isColouredBy_of_ne_zero [IsEmpty U.Mark] {x : S.Circle → Bool}
    {z : U.Circle → Bool} (h : (f.stack g).seamedColour x z ≠ 0) :
    ∃ cT, f.IsColouredBy (Sum.elim x fun m => isEmptyElim m.1) cT ∧
      g.IsColouredBy cT (Sum.elim z fun m => isEmptyElim m.1) := by
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  replace hC := (mul_ne_zero_iff.1 hC).2
  refine IsColouredBy.exists_middle ⟨C, fun R hR a ha b hb => ?_, fun m => isEmptyElim m,
    fun m => isEmptyElim m⟩
  by_contra hne
  refine hC (mul_eq_zero_of_left ((congrArg _ (colourValue_eq_zero _ ?_
    (componentColourValue_eq_zero _ (p := dropDots ⟨R.boundary, R.degree / 4, R.dots⟩)
      ha hb hne))).trans (map_zero _)) _)
  exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hR)

end lower

end Canon.ClarkMorrisonWalker.DisorientedSurface

namespace Canon.ClarkMorrisonWalker

open CategoryTheory

/-- Behind a surface that no colours of its upper end extend the value is zero. -/
theorem homColour_ofSurface_comp_eq_zero {X Y Z : UndottedDisorientedCob GaussianInt gaussianUnitI}
    [IsEmpty X.smoothing.Mark] [IsEmpty Z.smoothing.Mark]
    {f : DisorientedSurface X.smoothing Y.smoothing} (hf : f.IsUndotted)
    {x : X.smoothing.Circle → Bool} (hno : ∀ cT, ¬f.IsColouredBy (Sum.elim x fun m =>
      isEmptyElim m.1) cT) (z : Z.smoothing.Circle → Bool) (q : Y ⟶ Z) :
    homColour x z (UndottedDisorientedCob.ofSurface f hf ≫ q) = 0 := by
  show localColour x z (DisorientedLocalCob.ofSurface f ≫ q.1) = 0
  refine Submodule.span_induction (p := fun q' _ =>
    localColour x z (DisorientedLocalCob.ofSurface f ≫ q') = 0) ?_ ?_ ?_ ?_ q.2
  · rintro _ ⟨g, -, rfl⟩
    rw [DisorientedLocalCob.ofSurface_comp, localColour_ofSurface]
    by_contra h
    obtain ⟨cT, hcT, -⟩ := DisorientedSurface.exists_isColouredBy_of_ne_zero h
    exact hno cT hcT
  · rw [Limits.comp_zero, map_zero]
  · intro a b _ _ ha hb
    rw [Preadditive.comp_add, map_add, ha, hb, add_zero]
  · intro r a _ ha
    rw [Linear.comp_smul, localColour_smul, ha, mul_zero]

/-- Before a surface that no colours of its lower end extend the value is zero. -/
theorem homColour_comp_ofSurface_eq_zero {X Y Z : UndottedDisorientedCob GaussianInt gaussianUnitI}
    [IsEmpty X.smoothing.Mark] [IsEmpty Z.smoothing.Mark]
    {f : DisorientedSurface Y.smoothing Z.smoothing} (hf : f.IsUndotted)
    {z : Z.smoothing.Circle → Bool} (hno : ∀ cT, ¬f.IsColouredBy cT (Sum.elim z fun m =>
      isEmptyElim m.1)) (x : X.smoothing.Circle → Bool) (q : X ⟶ Y) :
    homColour x z (q ≫ UndottedDisorientedCob.ofSurface f hf) = 0 := by
  show localColour x z (q.1 ≫ DisorientedLocalCob.ofSurface f) = 0
  refine Submodule.span_induction (p := fun q' _ =>
    localColour x z (q' ≫ DisorientedLocalCob.ofSurface f) = 0) ?_ ?_ ?_ ?_ q.2
  · rintro _ ⟨g, -, rfl⟩
    rw [DisorientedLocalCob.ofSurface_comp, localColour_ofSurface]
    by_contra h
    obtain ⟨cT, -, hcT⟩ := DisorientedSurface.exists_isColouredBy_of_ne_zero h
    exact hno cT hcT
  · rw [Limits.zero_comp, map_zero]
  · intro a b _ _ ha hb
    rw [Preadditive.add_comp, map_add, ha, hb, add_zero]
  · intro r a _ ha
    rw [Linear.smul_comp, localColour_smul, ha, mul_zero]

end Canon.ClarkMorrisonWalker

end
