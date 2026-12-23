/-
Cobordisms coloured by the elements of a group keep the total colour.
-/
import Canon.Lemmas.DGGPR.Operations.Gluing.FaceGerms
import Canon.Lemmas.DGGPR.OrderedColours

/-!
# Colours in a group

The elements of an abelian group, with identities as only morphisms and addition as product, form
a rigid monoidal category.  A ribbon takes its colour from one end to the other, and the legs on
the two bases of a coupon have the same sum of colours.  So the colours of the marked points, added
up with their signs, have the same sum at the two ends of a decorated cobordism.  Every element is
such a sum, for a sphere with one marked point.

## Main definitions

* `Supplements.GroupColours A`: the elements of `A` as colours.
* `Supplements.GroupColours.total S`: the signed sum of the colours of the marked points of `S`.

## Main results

* `Supplements.GroupColours.total_eq`: **both ends of a cobordism have the same signed sum.**
-/

open CategoryTheory MonoidalCategory RibbonGraphB BordismB DGGPR Set

noncomputable section

namespace Supplements

/-- An element of `A`, as a colour. -/
@[ext]
structure GroupColours (A : Type) where
  /-- The element. -/
  value : A

namespace GroupColours

variable {A : Type}

instance : Preorder (GroupColours A) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans

variable [AddCommGroup A]

instance : MonoidalCategoryStruct (GroupColours A) where
  tensorObj a b := ⟨a.value + b.value⟩
  tensorUnit := ⟨0⟩
  whiskerLeft a _ _ f := homOfLE (congrArg (fun x => mk (a.value + x.value)) f.le)
  whiskerRight f c := homOfLE (congrArg (fun x => mk (x.value + c.value)) f.le)
  tensorHom f g := homOfLE (congrArg₂ (fun x y => mk (x.value + y.value)) f.le g.le)
  associator a b c := eqToIso (GroupColours.ext (add_assoc a.value b.value c.value))
  leftUnitor a := eqToIso (GroupColours.ext (zero_add a.value))
  rightUnitor a := eqToIso (GroupColours.ext (add_zero a.value))

instance : MonoidalCategory (GroupColours A) where
  tensorHom_def := by intros; subsingleton

theorem value_tensorObj (a b : GroupColours A) : (a ⊗ b).value = a.value + b.value := rfl

instance : RightRigidCategory (GroupColours A) where
  rightDual a :=
    { rightDual := ⟨-a.value⟩
      exact :=
        { coevaluation' := homOfLE (GroupColours.ext
            (show (0 : A) = a.value + -a.value from (add_neg_cancel _).symm))
          evaluation' := homOfLE (GroupColours.ext
            (show -a.value + a.value = (0 : A) from neg_add_cancel _))
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

/-- The value of a product of a list. -/
theorem value_tensorList : ∀ L : List (GroupColours A), (tensorList L).value = (L.map value).sum
  | [] => rfl
  | [_] => (List.sum_singleton).symm
  | X :: Y :: L => by
    rw [tensorList, List.map_cons, List.sum_cons, ← value_tensorList (Y :: L), value_tensorObj]

/-- The value `x` with the sign `+` for `true` and `-` for `false`. -/
def signed (ε : Bool) (x : GroupColours A) : A :=
  if ε then x.value else -x.value

/-- The signed sum of the colours of the marked points of a surface. -/
def total (S : DecoratedSurface (GroupColours A)) : A :=
  ∑ᶠ p ∈ S.marks, signed p.positive p.colour

theorem total_empty : total (DecoratedSurface.empty : DecoratedSurface (GroupColours A)) = 0 :=
  finsum_mem_empty

/-- The signed sum of a disjoint union. -/
theorem total_sum (S T : DecoratedSurface (GroupColours A)) :
    total (S.sum T) = total S + total T := by
  have hd : Disjoint (MarkedPoint.inl (S' := T.surface) '' S.marks)
      (MarkedPoint.inr (S := S.surface) '' T.marks) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
    exact Sum.inr_ne_inl (congrArg MarkedPoint.pt h)
  refine (finsum_mem_union hd (S.finite_marks.image _) (T.finite_marks.image _)).trans ?_
  congr 1
  · refine finsum_mem_image fun p hp q hq h => S.injOn_pt hp hq ?_
    exact Sum.inl_injective (congrArg MarkedPoint.pt h)
  · refine finsum_mem_image fun p hp q hq h => T.injOn_pt hp hq ?_
    exact Sum.inr_injective (congrArg MarkedPoint.pt h)

/-- Every element is the signed sum of a sphere with one marked point. -/
theorem total_poleSphere (a : A) : total (poleSphere ⟨a⟩) = a :=
  finsum_mem_singleton

section Graph

variable {Γ : RibbonGraphB}

/-- The value that a base of a ribbon carries out of it. -/
def baseValue (col : Fin Γ.ribbons → GroupColours A) (b : Fin Γ.ribbons × Bool) : A :=
  signed (b.2 == Γ.dir b.1) (col b.1)

/-- The two bases of a ribbon carry opposite values. -/
theorem baseValue_add (col : Fin Γ.ribbons → GroupColours A) (r : Fin Γ.ribbons) :
    baseValue col (r, true) + baseValue col (r, false) = 0 := by
  cases h : Γ.dir r <;> simp [baseValue, signed, h]

/-- A leg below a coupon adds its value, one above it takes it away. -/
theorem value_legColour (col : Fin Γ.ribbons → GroupColours A) (below : Bool)
    (b : Fin Γ.ribbons × Bool) :
    (Γ.legColour col below b).value = if below then baseValue col b else -baseValue col b := by
  unfold legColour baseValue upward signed
  cases below <;> cases b.2 <;> cases Γ.dir b.1 <;> simp <;> rfl

/-- A coupon keeps the sum of the values. -/
theorem sum_legs (K : Γ.Colouring (GroupColours A)) (c : Fin Γ.coupons) :
    ∑ top, ∑ b ∈ (Γ.legs c top).toFinset, baseValue K.ribbon b = 0 := by
  have h : ∀ top, (Γ.baseColour K.ribbon c top).value =
      if top then -∑ b ∈ (Γ.legs c top).toFinset, baseValue K.ribbon b
      else ∑ b ∈ (Γ.legs c top).toFinset, baseValue K.ribbon b := fun top => by
    rw [baseColour, value_tensorList, List.map_map, List.sum_toFinset _ (Γ.legs_nodup c top)]
    cases top
    · simp [Function.comp_def, value_legColour]
    · simp [Function.comp_def, value_legColour, List.sum_neg, List.map_map]
  have h1 := congrArg value (show Γ.baseColour K.ribbon c false = Γ.baseColour K.ribbon c true from
    (K.coupon c).le)
  rw [h, h] at h1
  simp only [Bool.false_eq_true, if_true, if_false] at h1
  rw [Fintype.sum_bool, h1, add_neg_cancel]

/-- The free bases of a ribbon graph carry values with sum `0`. -/
theorem sum_free (K : Γ.Colouring (GroupColours A)) :
    ∑ᶠ b ∈ {b | Γ.IsFree b}, baseValue K.ribbon b = 0 := by
  classical
  let w := baseValue K.ribbon
  let legs := Finset.univ.biUnion fun ct : Fin Γ.coupons × Bool => (Γ.legs ct.1 ct.2).toFinset
  have hlegs : ∑ b ∈ legs, w b = 0 := by
    rw [Finset.sum_biUnion, Fintype.sum_prod_type]
    · exact Finset.sum_eq_zero fun c _ => sum_legs K c
    · intro x _ y _ hxy
      exact List.disjoint_toFinset_iff_disjoint.2 (Γ.legs_disjoint _ _ _ _ hxy)
  have hann : ∑ b : Fin Γ.ribbons × Bool with Γ.annular b.1 = true, w b = 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Fintype.sum_bool]
    cases Γ.annular r
    · simp
    · simpa using baseValue_add K.ribbon r
  have hall : ∑ b, w b = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun r _ => (Fintype.sum_bool _).trans (baseValue_add K.ribbon r)
  have hfree : ∑ b with Γ.IsFree b, w b = 0 := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : Fin Γ.ribbons × Bool => Γ.annular b.1 = true) w
    rw [hall, hann, zero_add] at h1
    rw [← h1]
    have h2 : (Finset.univ.filter fun b : Fin Γ.ribbons × Bool => ¬ Γ.annular b.1 = true) =
        legs ∪ Finset.univ.filter Γ.IsFree := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, IsFree, legs,
        Finset.mem_biUnion, List.mem_toFinset, Bool.not_eq_true, Prod.exists]
      constructor
      · intro hb
        by_cases h : ∃ c top, b ∈ Γ.legs c top
        · exact Or.inl h
        · exact Or.inr ⟨hb, fun c top hm => h ⟨c, top, hm⟩⟩
      · rintro (⟨c, top, hm⟩ | h)
        · by_contra hb
          exact Γ.annular_not_leg b.1 b.2 c top (Bool.eq_true_of_not_eq_false hb) hm
        · exact h.1
    rw [h2, Finset.sum_union, hlegs, zero_add]
    refine Finset.disjoint_left.2 fun b hb hf => ?_
    obtain ⟨ct, -, hm⟩ := Finset.mem_biUnion.1 hb
    exact (Finset.mem_filter.1 hf).2.2 ct.1 ct.2 (List.mem_toFinset.1 hm)
  rw [← hfree, ← finsum_mem_coe_finset]
  simp [w]

end Graph

/-- The two faces of a drawing have the same signed sum. -/
theorem sum_pts_eq {P Q : Boundary (GroupColours A)} (D : Diagram P Q) :
    ∑ᶠ a ∈ P.pts, signed a.2.2.2 a.2.2.1 = ∑ᶠ a ∈ Q.pts, signed a.2.2.2 a.2.2.1 := by
  -- the free bases are the points of the two faces
  let t : Set (Bool × (ℝ × ℝ) × (ℝ × ℝ) × GroupColours A × Bool) :=
    {x | x.2 ∈ (if x.1 then Q else P).pts}
  have hlevel : Function.Injective level := by
    intro e e' h
    cases e <;> cases e' <;> simp_all [level]
  have hmem : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have heq : ∀ x ∈ t, ∀ y ∈ t, (x.2.1.1, x.2.1.2, level x.1) = (y.2.1.1, y.2.1.2, level y.1) →
      x = y := by
    rintro ⟨top, a⟩ hx ⟨top', a'⟩ hy h
    simp only [Prod.mk.injEq] at h
    obtain rfl : top = top' := hlevel h.2.2
    exact Prod.ext rfl ((if top then Q else P).position_injective a hx a' hy
      (Prod.ext h.1 h.2.1))
  have hfree : ∀ b, D.graph.IsFree b → ∃ x ∈ t,
      D.strand b.1 (level b.2) = (x.2.1.1, x.2.1.2, level x.1) ∧
      baseValue D.colouring.ribbon b =
        if x.1 then signed x.2.2.2.2 x.2.2.2.1 else -signed x.2.2.2.2 x.2.2.2.1 := by
    intro b hb
    obtain ⟨top, a, ha, hc, hs, hend, -⟩ := D.free_end b hb
    refine ⟨(top, a), ha, hend, ?_⟩
    simp only [hs, ← hc, baseValue, upward]
    cases top <;> cases (b.2 == D.graph.dir b.1) <;> simp [signed]
  have : Nonempty (GroupColours A) := ⟨⟨0⟩⟩
  choose! g hg hpos hval using hfree
  have hbij : BijOn g {b | D.graph.IsFree b} t := by
    refine ⟨hg, fun b hb b' hb' h => ?_, fun x hx => ?_⟩
    · obtain ⟨hr, h | ⟨h, -⟩⟩ := D.strand_injective _ _ _ _ (hmem b.2) (hmem b'.2)
        ((hpos b hb).trans (by rw [h, hpos b' hb']))
      · exact Prod.ext hr (hlevel h)
      · exact absurd (hb.1.symm.trans h) Bool.false_ne_true
    · obtain ⟨b, hb, h⟩ := D.boundary_covered x.1 x.2 hx
      exact ⟨b, hb, heq _ (hg b hb) x hx ((hpos b hb).symm.trans h)⟩
  have h := (finsum_mem_eq_of_bijOn (g := fun x : Bool × (ℝ × ℝ) × (ℝ × ℝ) × GroupColours A × Bool =>
    if x.1 then signed x.2.2.2.2 x.2.2.2.1 else -signed x.2.2.2.2 x.2.2.2.1) g hbij hval).symm.trans
    (sum_free D.colouring)
  have ht : t = Prod.mk true '' Q.pts ∪ Prod.mk false '' P.pts := by
    ext ⟨top, a⟩
    cases top <;> simp [t]
  have hd : Disjoint (Prod.mk true '' Q.pts) (Prod.mk false '' P.pts) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    exact Bool.false_ne_true (congrArg Prod.fst h)
  rw [ht, finsum_mem_union hd (Q.finite.image _) (P.finite.image _),
    finsum_mem_image (Prod.mk_right_injective _).injOn,
    finsum_mem_image (Prod.mk_right_injective _).injOn] at h
  simp only [if_true, Bool.false_eq_true, if_false] at h
  rw [finsum_mem_neg_distrib _ P.finite] at h
  exact (add_neg_eq_zero.1 h).symm

variable {S T : DecoratedSurface (GroupColours A)}

/-- **The two ends of a cobordism have the same signed sum of colours.** -/
theorem total_eq (M : DecoratedCobordism S T) : total S = total T := by
  obtain ⟨-, -, a, ha, hinj, hc, -⟩ := Gluing.exists_bottomGerms M.graph
  obtain ⟨-, -, b, hb, hinj', hc', -⟩ := Gluing.exists_topGerms M.graph
  have h := sum_pts_eq M.graph.diagram
  rw [← ha, ← hb, finsum_mem_range hinj, finsum_mem_range hinj'] at h
  simp only [hc, hc'] at h
  rwa [total, total, ← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem]

end GroupColours

end Supplements
