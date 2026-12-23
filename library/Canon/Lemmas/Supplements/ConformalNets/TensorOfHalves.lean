/-
A net severed at the colour change.
-/
import Canon.Lemmas.ConformalNet.Dual.Exchanged
import Canon.Lemmas.ConformalNet.PaddedInterval
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.Lemmas.ConformalNet.TrivialEnds
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Over
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorDefectAxioms

/-!
# A net severed at the colour change

A conformal net on the white part of a bicoloured interval, and nothing on the black part, is a
defect to the trivial net; with the colours exchanged it is one from the trivial net. The tensor
product of these two halves is a defect from the net to itself whose two sides do not see each
other. It is natural in the net, but it is not the identity defect.

## Main definitions

* `Supplements.HalfNet.half A`: the net `A` on the white part alone.
* `Supplements.tensorOfHalves A`: the tensor product of the two halves of a finite net `A`.
* `Supplements.tensorOfHalvesMap α`: the action of an isomorphism of nets on it.

## Main results

* `Supplements.HalfNet.isDefect_half`, `Supplements.HalfNet.isDefect_otherHalf`: the halves are
  defects.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.TensorUnit FieldTheoryResults.ConformalNets

noncomputable section

namespace Supplements.HalfNet

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B : Net} {I J : BiInterval} {K : Interval}

/-- The white part of a bicoloured interval, as an oriented segment. -/
def whitePart (I : BiInterval) : Interval :=
  ⟨if I.positive then I.lo else 0, if I.positive then 0 else -I.lo, by
    cases I.positive <;> simp [I.lo_neg]⟩

/-- Its points. -/
theorem mem_whitePart {x : ℝ} :
    x ∈ (whitePart I).carrier ↔ I.lo ≤ I.sign * x ∧ I.sign * x ≤ 0 := by
  cases h : I.positive
  · simp only [whitePart, BiInterval.sign, Interval.carrier, h, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> simp at * <;> linarith
  · simp [whitePart, BiInterval.sign, Interval.carrier, h]

/-- The white part in the whole interval. -/
def inclWhite (I : BiInterval) : Interval.Emb (whitePart I) I.oriented :=
  Interval.Emb.incl
    (by cases h : I.positive <;> simp [whitePart, BiInterval.oriented, h, I.hi_pos.le])
    (by cases h : I.positive <;> simp [whitePart, BiInterval.oriented, h, I.hi_pos.le])

/-- An embedding of bicoloured intervals, between the white parts. -/
def mapWhite (f : BiInterval.Emb I J) : Interval.Emb (whitePart I) (whitePart J) :=
  (f.oriented.comp (inclWhite I)).corestrict (whitePart J) (by
    rintro _ ⟨x, rfl⟩
    rw [mem_whitePart]
    show J.lo ≤ J.sign * (J.sign * (f.toFun (I.ofOriented (inclWhite I x)) : ℝ)) ∧
      J.sign * (J.sign * (f.toFun (I.ofOriented (inclWhite I x)) : ℝ)) ≤ 0
    rw [BiInterval.sign_mul_sign_mul]
    exact ⟨(f.toFun _).2.1, f.apply_nonpos (mem_whitePart.1 x.2).2⟩)

/-- A white interval in the white part. -/
def partWhite (g : BiInterval.WhiteEmb K I) : Interval.Emb K (whitePart I) :=
  (I.toOriented.comp g.toEmb).corestrict (whitePart I) (by
    rintro _ ⟨x, rfl⟩
    rw [mem_whitePart]
    show I.lo ≤ I.sign * (I.sign * (g.toFun x : ℝ)) ∧ I.sign * (I.sign * (g.toFun x : ℝ)) ≤ 0
    rw [BiInterval.sign_mul_sign_mul]
    exact ⟨(g.toFun x).2.1, (g.neg x).le⟩)

/-- It preserves the orientation as the embedding does. -/
theorem isPreserving_mapWhite (f : BiInterval.Emb I J) :
    (mapWhite f).IsPreserving ↔ f.IsPreserving := by
  rw [← BiInterval.Emb.isPreserving_oriented]
  refine (show (mapWhite f).IsPreserving ↔ (f.oriented.comp (inclWhite I)).IsPreserving from
    Iff.rfl).trans ?_
  rw [Interval.Emb.isPreserving_comp]
  exact iff_true_right (Interval.Emb.isPreserving_incl _ _)

/-- The values of `mapWhite`. -/
theorem sign_mul_mapWhite (f : BiInterval.Emb I J) (t : (whitePart I).carrier)
    (u : I.toInterval.carrier) (h : (u : ℝ) = I.sign * t) :
    (mapWhite f t : ℝ) = J.sign * f.toFun u :=
  congrArg (fun v => J.sign * (f.toFun v : ℝ)) (Subtype.ext h.symm)

/-- **Half of a net**: `A` on the white part of a bicoloured interval, and nothing on the black
part. It goes from `A` to the trivial net. -/
def half (A : Net) : BicolouredNet A Net.trivial where
  alg I := A.alg (whitePart I)
  map f := A.map (mapWhite f)
  white g := A.map (partWhite g)
  black {_ I} _ := Exchange.unitMap (A.alg (whitePart I))
  map_oriented f := by
    rw [← isPreserving_mapWhite f]
    exact A.isOrientedHom _
  white_oriented g := by
    rw [show g.IsPreserving ↔ (partWhite g).IsPreserving from
      (BiInterval.isPreserving_toOriented_comp g.toEmb).symm]
    exact A.isOrientedHom _
  black_oriented g := ⟨Exchange.unitMap_one _, Exchange.unitMap_star _,
    fun _ => Exchange.unitMap_mul _, fun _ => Exchange.unitMap_mul_rev _,
    Exchange.isNormalMap_unitMap _⟩
  map_injective f := A.map_injective _
  map_id I x := (A.map_congr (fun t => I.sign_mul_sign_mul t) x).trans (A.map_id _ x)
  map_comp {I J K} g f x := by
    refine (A.map_map_eq _ _ _ (fun t => ?_) x).symm
    refine (sign_mul_mapWhite g _ (f.toFun (I.ofOriented (inclWhite I t))) ?_).trans rfl
    exact (J.sign_mul_sign_mul _).symm
  white_comp g f x := (A.map_map_eq _ _ _ (fun _ => rfl) x).symm
  black_comp _ _ _ := rfl
  map_white {_ I J} f g x := by
    refine (A.map_map_eq _ _ _ (fun t => ?_) x).symm
    exact sign_mul_mapWhite f _ (g.toFun t) (I.sign_mul_sign_mul _).symm
  map_black f _ x := by
    show Exchange.value x • (1 : (A.alg _).Elements) = A.map _ (Exchange.value x • 1)
    rw [map_smul, A.map_one]

/-- Sets with disjoint interiors keep this under an involution. -/
theorem disjoint_interior_of_involutive {φ : ℝ → ℝ} (hc : Continuous φ)
    (hφ : Function.Involutive φ) {R R' S S' : Set ℝ} (h : Disjoint (interior R) (interior R'))
    (hS : S ⊆ φ '' R) (hS' : S' ⊆ φ '' R') : Disjoint (interior S) (interior S') := by
  have key : ∀ {R S : Set ℝ}, S ⊆ φ '' R → ∀ {t}, t ∈ interior S → φ t ∈ interior R :=
    fun {R S} h {t} ht => interior_mono (fun u hu => by
      obtain ⟨r, hr, e⟩ := h hu
      exact hφ.injective e ▸ hr) (preimage_interior_subset_interior_preimage hc
        (show φ (φ t) ∈ interior S by rwa [hφ]))
  exact disjoint_left.2 fun t ht ht' => disjoint_left.1 h (key hS ht) (key hS' ht')

/-- The image of the white part lies in that of the interval. -/
theorem range_mapWhite_subset (f : BiInterval.Emb I J) :
    (mapWhite f).range ⊆ (fun t => J.sign * t) '' f.toEmb.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨I.ofOriented (inclWhite I x), rfl⟩, rfl⟩

/-- The image of a white interval in the white part. -/
theorem range_partWhite_subset (g : BiInterval.WhiteEmb K J) :
    (partWhite g).range ⊆ (fun t => J.sign * t) '' g.toEmb.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, rfl⟩

/-- A white point in the image of an embedding comes from the white part. -/
theorem mem_range_mapWhite {f : BiInterval.Emb I J} {t : ℝ} (ht : t ∈ (whitePart J).carrier)
    (h : J.sign * t ∈ f.toEmb.range) : t ∈ (mapWhite f).range := by
  obtain ⟨u, hu⟩ := h
  have hu : (f.toFun u : ℝ) = J.sign * t := hu
  have hu0 : (u : ℝ) ≤ 0 := le_of_not_gt fun h0 =>
    (hu.trans_le (mem_whitePart.1 ht).2).not_gt (f.apply_pos h0)
  refine ⟨⟨I.sign * u, mem_whitePart.2 ?_⟩, ?_⟩
  · rw [I.sign_mul_sign_mul]
    exact ⟨u.2.1, hu0⟩
  · refine (sign_mul_mapWhite f _ u (I.sign_mul_sign_mul _).symm).trans ?_
    rw [hu, J.sign_mul_sign_mul]

/-- A point in the image of a white interval. -/
theorem mem_range_partWhite {g : BiInterval.WhiteEmb K J} {t : ℝ}
    (h : J.sign * t ∈ g.toEmb.range) : t ∈ (partWhite g).range := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, (congrArg (J.sign * ·) hu).trans (J.sign_mul_sign_mul t)⟩

/-- The white part lies in the interval. -/
theorem sign_mul_mem {t : ℝ} (ht : t ∈ (whitePart J).carrier) :
    J.sign * t ∈ J.toInterval.carrier :=
  ⟨(mem_whitePart.1 ht).1, (mem_whitePart.1 ht).2.trans J.hi_pos.le⟩

/-- Scalars commute with everything. -/
theorem commute_unitMap {M : VonNeumannAlgCat.{0}} (z : M.Elements) (x : scalarAlgebra.Elements) :
    z * Exchange.unitMap M x = Exchange.unitMap M x * z := by
  show z * (Exchange.value x • (1 : M.Elements)) = Exchange.value x • (1 : M.Elements) * z
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- **Half of a conformal net is a defect** to the trivial net. -/
theorem isDefect_half (hA : A.IsConformal) : (half A).IsDefect where
  locality_white {_ J _} f g hd x y := hA.locality (mapWhite f) (partWhite g)
    (disjoint_interior_of_involutive (continuous_const.mul continuous_id) J.sign_mul_sign_mul hd
      (range_mapWhite_subset f) (range_partWhite_subset g)) x y
  locality_black _ _ _ _ _ := commute_unitMap _ _
  locality_white_white {_ _ J} f g hd x y := hA.locality (partWhite f) (partWhite g)
    (disjoint_interior_of_involutive (continuous_const.mul continuous_id) J.sign_mul_sign_mul hd
      (range_partWhite_subset f) (range_partWhite_subset g)) x y
  locality_black_black _ _ _ _ _ := commute_unitMap _ _
  locality_white_black _ _ _ _ := commute_unitMap _ _
  additivity f g hcov := hA.strongAdditivity (mapWhite f) (mapWhite g)
    (Subset.antisymm (union_subset (range_subset_iff.2 fun t => (mapWhite f t).2)
      (range_subset_iff.2 fun t => (mapWhite g t).2)) fun t ht =>
        (hcov.ge (sign_mul_mem ht)).imp (mem_range_mapWhite ht) (mem_range_mapWhite ht))
  additivity_white f g hcov := hA.strongAdditivity (mapWhite f) (partWhite g)
    (Subset.antisymm (union_subset (range_subset_iff.2 fun t => (mapWhite f t).2)
      (range_subset_iff.2 fun t => (partWhite g t).2)) fun t ht =>
        (hcov.ge (sign_mul_mem ht)).imp (mem_range_mapWhite ht) mem_range_partWhite)
  additivity_black {I K L} f g hcov := by
    have h := hA.strongAdditivity (mapWhite f) (mapWhite f)
      (Subset.antisymm (union_subset (range_subset_iff.2 fun t => (mapWhite f t).2)
        (range_subset_iff.2 fun t => (mapWhite f t).2)) fun t ht => Or.inl <|
          (hcov.ge (sign_mul_mem ht)).elim (mem_range_mapWhite ht) fun ⟨u, hu⟩ =>
            absurd (g.pos u) (hu.trans_le (mem_whitePart.1 ht).2).not_gt)
    refine ⟨union_subset (subset_union_left.trans h.1)
      (range_subset_iff.2 fun y => ((half A).black g y).2), fun U hU => h.2 ?_⟩
    exact union_subset (subset_union_left.trans hU) (subset_union_left.trans hU)
  vacuumSectorLo I m h h' hp := by
    obtain ⟨⟨lo, hi, hlt⟩, hw, hb, p⟩ := I
    obtain rfl : p = true := hp
    refine (congrArg (fun j => A.ExtendsToDouble (A.alg ⟨lo, 0, hw⟩) j _ _)
      (funext fun x => A.map_congr (fun t => ?_) x)).mp (hA.vacuumSectorLo ⟨lo, 0, hw⟩ h h')
    exact (one_mul _).symm
  vacuumSectorHi I m h h' hp := by
    have : TopologicalSpace.SeparableSpace ((half A).alg I).space := hA.separable (whitePart I)
    exact extendsToDouble_trivial ((half A).black_oriented (I.finalBlack h h')) _ _

/-- An embedding that covers together with another still does so with the colours exchanged. -/
theorem exchanged_cover {S S' T T' : Set ℝ} (hS : T = Neg.neg '' S) (hS' : T' = Neg.neg '' S')
    (h : S ∪ S' = J.toInterval.carrier) : T ∪ T' = J.exchanged.toInterval.carrier := by
  rw [hS, hS', ← image_union, h]
  exact image_neg_Icc J.lo J.hi

/-- The image of an embedding with the colours exchanged. -/
theorem range_exchanged (f : BiInterval.Emb I J) :
    f.exchanged.toEmb.range = Neg.neg '' f.toEmb.range := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨⟨-x, Interval.neg_mem_of_reverse x.2⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨-x, Interval.neg_mem_reverse x.2⟩, congrArg (fun u => -(f.toFun u : ℝ))
      (Subtype.ext (neg_neg (x : ℝ)))⟩

/-- The image of a white interval that becomes black. -/
theorem range_white_exchanged (g : BiInterval.WhiteEmb K I) :
    g.exchanged.toEmb.range = Neg.neg '' g.toEmb.range := by
  rw [Interval.Emb.range, Interval.Emb.range, ← range_comp]
  rfl

/-- The image of a black interval that becomes white. -/
theorem range_black_exchanged (g : BiInterval.BlackEmb K I) :
    g.exchanged.toEmb.range = Neg.neg '' g.toEmb.range := by
  rw [Interval.Emb.range, Interval.Emb.range, ← range_comp]
  rfl

/-- A defect with the colours exchanged is a defect, once its vacuum sectors exist. -/
theorem isDefect_exchanged {D : BicolouredNet A B} (hD : D.IsDefect)
    (hlo : ∀ (I : BiInterval) {m : ℝ} (h : I.lo < m) (h' : m < 0), I.positive →
      B.ExtendsToDouble (D.exchanged.alg I) (D.exchanged.white (I.initialWhite h h'))
        (Interval.Emb.incl (J := (I.toInterval.initial h).doubleLo)
          (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m))
        (I.toInterval.initial h).reflectLo)
    (hhi : ∀ (I : BiInterval) {m : ℝ} (h : 0 < m) (h' : m < I.hi), I.positive →
      A.ExtendsToDouble (D.exchanged.alg I) (D.exchanged.black (I.finalBlack h h'))
        (Interval.Emb.incl (J := (I.toInterval.final h').doubleHi) (le_refl m)
          (by simp only [Interval.doubleHi, Interval.final]; linarith))
        (I.toInterval.final h').reflectHi) : D.exchanged.IsDefect where
  locality_white f g hd := hD.locality_black f.exchanged g.exchanged
    (disjoint_interior_of_involutive continuous_neg neg_involutive hd (range_exchanged f).le
      (range_white_exchanged g).le)
  locality_black f g hd := hD.locality_white f.exchanged g.exchanged
    (disjoint_interior_of_involutive continuous_neg neg_involutive hd (range_exchanged f).le
      (range_black_exchanged g).le)
  locality_white_white f g hd := hD.locality_black_black f.exchanged g.exchanged
    (disjoint_interior_of_involutive continuous_neg neg_involutive hd (range_white_exchanged f).le
      (range_white_exchanged g).le)
  locality_black_black f g hd := hD.locality_white_white f.exchanged g.exchanged
    (disjoint_interior_of_involutive continuous_neg neg_involutive hd (range_black_exchanged f).le
      (range_black_exchanged g).le)
  locality_white_black f g x y := (hD.locality_white_black g.exchanged f.exchanged y x).symm
  additivity f g hcov := hD.additivity f.exchanged g.exchanged
    (exchanged_cover (range_exchanged f) (range_exchanged g) hcov)
  additivity_white f g hcov := hD.additivity_black f.exchanged g.exchanged
    (exchanged_cover (range_exchanged f) (range_white_exchanged g) hcov)
  additivity_black f g hcov := hD.additivity_white f.exchanged g.exchanged
    (exchanged_cover (range_exchanged f) (range_black_exchanged g) hcov)
  vacuumSectorLo := hlo
  vacuumSectorHi := hhi

/-- The vacuum sector axiom at a right end, for an interval known only up to equality. -/
theorem extendsToDouble_hi (hA : A.IsConformal) {P : Interval} {lo hi m : ℝ} (h : m < hi)
    (h' : lo < m) (hP : P = ⟨lo, hi, h'.trans h⟩) (g : Interval.Emb ⟨m, hi, h⟩ P)
    (hg : ∀ t, (g t : ℝ) = t)
    (σ : Interval.Emb ⟨m, hi, h⟩ (Interval.doubleHi ⟨m, hi, h⟩)) (hσ : ∀ t, (σ t : ℝ) = t) :
    A.ExtendsToDouble (A.alg P) (A.map g) σ (Interval.reflectHi ⟨m, hi, h⟩) := by
  subst hP
  obtain ⟨S, Φ, hΦ, h₁, h₂⟩ := hA.vacuumSectorHi ⟨lo, hi, h'.trans h⟩ h h'
  have hj : ∀ x, A.map g x = A.map (Interval.Emb.incl (I := Interval.final ⟨lo, hi, h'.trans h⟩ h)
      (J := ⟨lo, hi, h'.trans h⟩) h'.le (le_refl hi)) x := A.map_congr hg
  exact ⟨S, Φ, hΦ, fun x => (congrArg Φ (A.map_congr hσ x)).trans
    ((h₁ x).trans (congrArg S.rep (hj x)).symm),
    fun x => (h₂ x).trans (congrArg (fun y => (S.right y).unop) (hj x)).symm⟩

/-- **The other half of a conformal net** is a defect from the trivial net. -/
theorem isDefect_otherHalf (hA : A.IsConformal) : (half A).exchanged.IsDefect := by
  refine isDefect_exchanged (isDefect_half hA) (fun I m h h' _ => ?_) fun I m h h' hp => ?_
  · have : TopologicalSpace.SeparableSpace ((half A).exchanged.alg I).space :=
      hA.separable (whitePart I.exchanged)
    exact extendsToDouble_trivial ((half A).exchanged.white_oriented (I.initialWhite h h')) _ _
  · refine extendsToDouble_hi hA h' h (P := whitePart I.exchanged) (lo := 0) ?_ _ (fun t => ?_) _
      fun _ => rfl
    · simp [whitePart, BiInterval.exchanged, hp]
    · show I.exchanged.sign * -(t : ℝ) = t
      rw [BiInterval.sign_exchanged, neg_mul_neg, BiInterval.sign, if_pos hp, one_mul]

/-- An isomorphism of nets, on the white halves. -/
def halfIso (α : NetIso A B) : DefectIsoOver α (NetIso.id Net.trivial) (half A) (half B) where
  hom I := α.hom (whitePart I)
  bijective I := α.bijective (whitePart I)
  natural f x := α.natural (mapWhite f) x
  natural_white g x := α.natural (partWhite g) x
  natural_black _ x := by
    show α.hom _ (Exchange.value x • (1 : (A.alg _).Elements)) = Exchange.value x • 1
    rw [_root_.map_smul, _root_.map_one]

/-- An isomorphism of nets, on the black halves. -/
def otherHalfIso (α : NetIso A B) :
    DefectIsoOver (NetIso.id Net.trivial) α (half A).exchanged (half B).exchanged where
  hom I := (halfIso α).hom I.exchanged
  bijective I := (halfIso α).bijective I.exchanged
  natural f x := (halfIso α).natural f.exchanged x
  natural_white g x := (halfIso α).natural_black g.exchanged x
  natural_black g x := (halfIso α).natural_white g.exchanged x

attribute [local instance] nontrivial_scalarAlgebra

/-- An isomorphism of nets is its tensor product with the identity of the trivial net. -/
theorem isTensorMap_unitRight (α : NetIso A B) (I : Interval) :
    IsTensorMap ((unitRight A).iso I) ((unitRight B).iso I) (α.hom I)
      ((NetIso.id Net.trivial).hom I) (α.hom I) where
  left z x h := by
    rw [show z = x from injective_leftFactorHom h]
    rfl
  right z y h := by
    obtain ⟨c, rfl, rfl⟩ := eq_smul_one_of_leftFactor h
    rw [show α.hom I (c • 1) = c • 1 by rw [_root_.map_smul, _root_.map_one]]
    exact leftFactor_smul_one c
  source := (unitRight A).bijective I
  target := (unitRight B).bijective I

/-- The same on the left. -/
theorem isTensorMap_unitLeft (α : NetIso A B) (I : Interval) :
    IsTensorMap ((unitLeft A).iso I) ((unitLeft B).iso I) ((NetIso.id Net.trivial).hom I)
      (α.hom I) (α.hom I) where
  left z x h := by
    obtain ⟨c, rfl, rfl⟩ := eq_smul_one_of_rightFactor h
    rw [show α.hom I (c • 1) = c • 1 by rw [_root_.map_smul, _root_.map_one]]
    exact (leftFactor_smul_one c).symm
  right z y h := by
    rw [show z = y from injective_rightFactorHom h]
    rfl
  source := (unitLeft A).bijective I
  target := (unitLeft B).bijective I

end HalfNet

open HalfNet

variable {M N P : FiniteNet}

/-- The two halves of a net have a tensor product, a defect from the net to itself. -/
theorem exists_tensorOfHalves (A : FiniteNet) :
    ∃ F : Defect A A, Nonempty (BicolouredNet.TensorProduct (unitRight A.net) (unitLeft A.net)
      (half A.net) (half A.net).exchanged F.net) := by
  obtain ⟨F, hF, ⟨φ⟩⟩ := BicolouredNet.exists_tensorProduct_alg (unitRight A.net)
    (unitLeft A.net) (half A.net) (half A.net).exchanged
  have h₁ : ∀ I, TopologicalSpace.SeparableSpace ((half A.net).alg I).space :=
    fun I => A.isConformal.separable (whitePart I)
  have h₂ : ∀ I, TopologicalSpace.SeparableSpace ((half A.net).exchanged.alg I).space :=
    fun I => A.isConformal.separable (whitePart I.exchanged)
  exact ⟨⟨F, φ.isDefect (isDefect_half A.isConformal) (isDefect_otherHalf A.isConformal) h₁ h₂,
    fun I => by
      have := h₁ I
      have := h₂ I
      rw [hF]
      exact HilbertTensor.separableSpace⟩, ⟨φ⟩⟩

/-- **The two sides severed**: on a bicoloured interval, the tensor product of the values of the net
on the white part and on the black part. -/
def tensorOfHalves (A : FiniteNet) : Defect A A := (exists_tensorOfHalves A).choose

/-- Its identification with the tensor product. -/
def tensorOfHalvesProduct (A : FiniteNet) :
    BicolouredNet.TensorProduct (unitRight A.net) (unitLeft A.net) (half A.net)
      (half A.net).exchanged (tensorOfHalves A).net :=
  (exists_tensorOfHalves A).choose_spec.some

/-- An isomorphism of nets acts on the tensor products of the halves in exactly one way. -/
theorem existsUnique_tensorOfHalvesMap (α : NetIso M.net N.net) :
    ∃! η : DefectIsoOver α α (tensorOfHalves M).net (tensorOfHalves N).net,
      ∀ I, IsTensorMap ((tensorOfHalvesProduct M).iso I) ((tensorOfHalvesProduct N).iso I)
        ((halfIso α).hom I) ((otherHalfIso α).hom I) (η.hom I) :=
  existsUnique_defectIso_tensor (tensorOfHalvesProduct M) (tensorOfHalvesProduct N)
    (isTensorMap_unitRight α) (isTensorMap_unitLeft α) (halfIso α) (otherHalfIso α)

/-- The action of an isomorphism of nets on the tensor products of the halves. -/
def tensorOfHalvesMap (α : NetIso M.net N.net) :
    DefectIsoOver α α (tensorOfHalves M).net (tensorOfHalves N).net :=
  (existsUnique_tensorOfHalvesMap α).choose

/-- Identities act as identities. -/
theorem tensorOfHalvesMap_id (M : FiniteNet) :
    tensorOfHalvesMap (NetIso.id M.net) = DefectIsoOver.id (tensorOfHalves M).net :=
  (existsUnique_tensorOfHalvesMap (NetIso.id M.net)).unique
    (existsUnique_tensorOfHalvesMap (NetIso.id M.net)).choose_spec.1
    fun I => IsTensorMap.id ((tensorOfHalvesProduct M).bijective I)

/-- Composites act as composites. -/
theorem tensorOfHalvesMap_comp (α : NetIso M.net N.net) (β : NetIso N.net P.net) :
    tensorOfHalvesMap (α.comp β) = (tensorOfHalvesMap α).comp (tensorOfHalvesMap β) :=
  (existsUnique_tensorOfHalvesMap (α.comp β)).unique
    (existsUnique_tensorOfHalvesMap (α.comp β)).choose_spec.1
    fun I => ((existsUnique_tensorOfHalvesMap α).choose_spec.1 I).comp
      ((existsUnique_tensorOfHalvesMap β).choose_spec.1 I)

end Supplements
