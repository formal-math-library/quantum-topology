import Canon.Lemmas.Tangle.Ribbon.Classes
import Canon.Lemmas.Tangle.FramingPairs
import Canon.Lemmas.Tangle.ProductWords

/-!
# Classes of blackboard framings

The framing of a framed tangle with the blackboard framing is determined by its image. So every
product and every tensor product of the tangles of two framed tangles with the blackboard
framing carries the blackboard framing, and is then a product, or a tensor product, of the
framed tangles.

On classes: `f.IsBlackboardOn T₀` says that the class `f` is the class of a blackboard framing
on the tangle `T₀`. For operations on classes that take the composites and the tensor products
of classes, the tensor product of two such classes is the class of the blackboard framing on
every tensor product of the two tangles, and their composite is the class of the blackboard
framing on every product of the two tangles. Two such classes are equal as soon as the
blackboard framings on the two tangles are isotopic with free ends.

## Main results

* `FramedTangleB.isProduct_iff_of_isBlackboard`, `FramedTangleB.isTensor_iff_of_isBlackboard`
* `TangleB.FramedHom.IsBlackboardOn.of_isTensor`, `TangleB.FramedHom.IsBlackboardOn.of_isProduct`
* `TangleB.FramedHom.IsBlackboardOn.isClassOf`, `TangleB.FramedHom.IsBlackboardOn.eq`
-/

open Set

namespace FramedTangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- The velocity of a framed tangle with the blackboard framing is nowhere parallel to the
`y`-axis. -/
theorem IsBlackboard.fst_ne_zero_or_of_mem_orientedCarrier {T : FramedTangleB a c}
    (hT : T.IsBlackboard) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.toTangleB.orientedCarrier) :
    q.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0 := by
  have key : ∀ {d f : ℝ × ℝ × ℝ} {k : ℝ}, 0 < k → f = (0, -1, 0) → d ≠ 0 →
      (∀ r : ℝ, f ≠ r • d) → (k • d).1 ≠ 0 ∨ (k • d).2.2 ≠ 0 := by
    intro d f k hk hf hd hn
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have h1 : d.1 = 0 := by
      have := hcon.1
      simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero] at this
      exact this.resolve_left hk.ne'
    have h3 : d.2.2 = 0 := by
      have := hcon.2
      simp only [Prod.smul_snd, smul_eq_mul, mul_eq_zero] at this
      exact this.resolve_left hk.ne'
    have h2 : d.2.1 ≠ 0 := fun h2 => hd (Prod.ext h1 (Prod.ext h2 h3))
    refine hn (-1 / d.2.1) ?_
    rw [hf]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [h1]
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp [h3]
  rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
  · exact key hk (hT.1 i t ht) (T.arc_deriv_ne_zero i t ht) (T.arcFrame_not_tangent i t ht)
  · exact key hk (hT.2 j t) (T.circle_deriv_ne_zero j t) (T.circleFrame_not_tangent j t)

/-- A tangle whose velocity is nowhere parallel to the `y`-axis carries the blackboard
framing. -/
theorem exists_isBlackboard {T₀ : TangleB a c}
    (h : ∀ q ∈ T₀.orientedCarrier, q.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0) :
    ∃ T : FramedTangleB a c, T.toTangleB = T₀ ∧ T.IsBlackboard := by
  refine ⟨blackboard T₀ (fun i t ht => ?_) (fun j t => ?_), rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · simpa using h _ (T₀.mem_orientedCarrier_arc i ht one_pos)
  · simpa using h _ (T₀.mem_orientedCarrier_circle j t one_pos)

/-- A tensor product of the tangles of two framed tangles with the blackboard framing carries
the blackboard framing. -/
theorem exists_isBlackboard_of_isTensor {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    {V₀ : TangleB a c} (hS : S.IsBlackboard) (hT : T.IsBlackboard)
    (h : S.toTangleB.IsTensor T.toTangleB V₀) :
    ∃ V : FramedTangleB a c, V.toTangleB = V₀ ∧ V.IsBlackboard := by
  refine exists_isBlackboard fun q hq => ?_
  rw [h.orientedCarrier_eq_union] at hq
  rcases hq with hq | ⟨q', hq', rfl⟩
  · exact hS.fst_ne_zero_or_of_mem_orientedCarrier hq
  · exact hT.fst_ne_zero_or_of_mem_orientedCarrier (q := q') hq'

/-- A product of the tangles of two framed tangles with the blackboard framing carries the
blackboard framing. -/
theorem exists_isBlackboard_of_isProduct {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    {U₀ : TangleB a c} (hS : S.IsBlackboard) (hT : T.IsBlackboard)
    (h : S.toTangleB.IsProduct T.toTangleB U₀) :
    ∃ U : FramedTangleB a c, U.toTangleB = U₀ ∧ U.IsBlackboard := by
  refine exists_isBlackboard fun q hq => ?_
  rw [h.orientedCarrier_eq_union] at hq
  rcases hq with hq | ⟨q', hq', rfl⟩
  · exact hT.fst_ne_zero_or_of_mem_orientedCarrier hq
  · exact hS.fst_ne_zero_or_of_mem_orientedCarrier (q := q') hq'

/-- The framing of a framed tangle with the blackboard framing consists of the pairs of a point
of its image and the vector `(0, -1, 0)`. -/
theorem framing_eq_of_isBlackboard (T : FramedTangleB a c) (hT : T.IsBlackboard) :
    T.framing = (fun p : ℝ × ℝ × ℝ => (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))) '' T.carrier :=
  pairs_eq_of_isBlackboard T hT

/-- For framed tangles with the blackboard framing, a product of framed tangles is a product of
the underlying tangles and nothing more. -/
theorem isProduct_iff_of_isBlackboard {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h₁ : T₁.IsBlackboard) (h₂ : T₂.IsBlackboard) (h : T.IsBlackboard) :
    T₁.IsProduct T₂ T ↔ T₁.toTangleB.IsProduct T₂.toTangleB T.toTangleB := by
  refine ⟨fun hp => hp.1, fun hp => ⟨hp, ?_⟩⟩
  rw [framing_eq_of_isBlackboard T h, framing_eq_of_isBlackboard T₁ h₁,
    framing_eq_of_isBlackboard T₂ h₂, hp.carrier_eq, Set.image_union, Set.image_image,
    Set.image_image]

/-- For framed tangles with the blackboard framing, a tensor product of framed tangles is a
tensor product of the underlying tangles and nothing more. -/
theorem isTensor_iff_of_isBlackboard {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h₁ : T₁.IsBlackboard) (h₂ : T₂.IsBlackboard) (h : T.IsBlackboard) :
    T₁.IsTensor T₂ T ↔ T₁.toTangleB.IsTensor T₂.toTangleB T.toTangleB := by
  refine ⟨fun hp => hp.1, fun hp => ⟨hp, ?_⟩⟩
  rw [framing_eq_of_isBlackboard T h, framing_eq_of_isBlackboard T₁ h₁,
    framing_eq_of_isBlackboard T₂ h₂, hp.carrier_eq, Set.image_union, Set.image_image,
    Set.image_image]

end FramedTangleB

namespace TangleB

namespace FramedHom

variable {a c a₁ c₁ a₂ c₂ : ℕ} {u v w z : List Bool}

/-- `f.IsBlackboardOn T₀`: the class `f` is the class of a framed tangle with the blackboard
framing whose underlying tangle is `T₀`. -/
def IsBlackboardOn (f : FramedHom v w) (T₀ : TangleB a c) : Prop :=
  ∃ T : FramedTangleB a c, T.toTangleB = T₀ ∧ T.IsBlackboard ∧ f.IsClassOf T

/-- The class of the vertical strands is the class of the blackboard framing on them. -/
theorem isBlackboardOn_strands (v : List Bool) : (strands v).IsBlackboardOn (TangleB.strands v) :=
  ⟨FramedTangleB.strands v, rfl, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, isClassOf_mk _ _⟩

/-- The class of a crossing is the class of the blackboard framing on it. -/
theorem isBlackboardOn_crossing (p s t : Bool) :
    (crossing p s t).IsBlackboardOn (TangleB.crossing p (!s) (!t)) :=
  ⟨FramedTangleB.crossing p (!s) (!t), rfl, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, isClassOf_mk _ _⟩

/-- The class of a cup is the class of the blackboard framing on it. -/
theorem isBlackboardOn_cup (s : Bool) : (cup s).IsBlackboardOn (TangleB.cup s) :=
  ⟨FramedTangleB.cup s, rfl, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, isClassOf_mk _ _⟩

/-- The class of a cap is the class of the blackboard framing on it. -/
theorem isBlackboardOn_cap (s : Bool) : (cap s).IsBlackboardOn (TangleB.cap s) :=
  ⟨FramedTangleB.cap s, rfl, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, isClassOf_mk _ _⟩

/-- The class `cup' s` is the class of the blackboard framing on the cup of sign `!s`. -/
theorem isBlackboardOn_cup' (s : Bool) : (cup' s).IsBlackboardOn (TangleB.cup (!s)) := by
  cases s
  · exact isBlackboardOn_cup true
  · exact isBlackboardOn_cup false

/-- The class `cap' s` is the class of the blackboard framing on the cap of sign `!s`. -/
theorem isBlackboardOn_cap' (s : Bool) : (cap' s).IsBlackboardOn (TangleB.cap (!s)) := by
  cases s
  · exact isBlackboardOn_cap true
  · exact isBlackboardOn_cap false

/-- A class of a blackboard framing is the class of every framed tangle to which all blackboard
framings on the tangle are isotopic with free ends. -/
theorem IsBlackboardOn.isClassOf {f : FramedHom v w} {U₀ : TangleB a c}
    (hf : f.IsBlackboardOn U₀) {V : FramedTangleB a c}
    (h : ∀ U : FramedTangleB a c, U.toTangleB = U₀ → U.IsBlackboard → U.FreeEndIsotopic V) :
    f.IsClassOf V := by
  obtain ⟨U, hU, bU, hfU⟩ := hf
  exact hfU.of_freeEndIsotopic (h U hU bU)

/-- Two classes of blackboard framings are equal as soon as all blackboard framings on the two
tangles are isotopic with free ends. -/
theorem IsBlackboardOn.eq {f g : FramedHom v w} {U₀ V₀ : TangleB a c} (hf : f.IsBlackboardOn U₀)
    (hg : g.IsBlackboardOn V₀)
    (h : ∀ U V : FramedTangleB a c, U.toTangleB = U₀ → V.toTangleB = V₀ → U.IsBlackboard →
      V.IsBlackboard → U.FreeEndIsotopic V) : f = g := by
  obtain ⟨V, hV, bV, hgV⟩ := hg
  exact (hf.isClassOf fun U hU bU => h U V hU hV bU bV).eq hgV

section Operations

variable {comp : ∀ {u v w : List Bool}, FramedHom u v → FramedHom v w → FramedHom u w}
  {tensor : ∀ {u v w z : List Bool}, FramedHom u v → FramedHom w z → FramedHom (u ++ w) (v ++ z)}

/-- The tensor product of two classes of blackboard framings is the class of the blackboard
framing on every tensor product of the two tangles. -/
theorem IsBlackboardOn.of_isTensor
    (htensor : ∀ {u v w z : List Bool} (f : FramedHom u v) (g : FramedHom w z)
      (h : FramedHom (u ++ w) (v ++ z)), f.IsTensor g h → h = tensor f g)
    {f : FramedHom u v} {g : FramedHom w z} {S₀ : TangleB a₁ c₁} {T₀ : TangleB a₂ c₂}
    {V₀ : TangleB a c} (hf : f.IsBlackboardOn S₀) (hg : g.IsBlackboardOn T₀)
    (h : S₀.IsTensor T₀ V₀) : (tensor f g).IsBlackboardOn V₀ := by
  obtain ⟨S, rfl, bS, hfS⟩ := hf
  obtain ⟨T, rfl, bT, hgT⟩ := hg
  obtain ⟨V, rfl, bV⟩ := FramedTangleB.exists_isBlackboard_of_isTensor bS bT h
  have hV : V.HasEnds (u ++ w) (v ++ z) :=
    ⟨by show V.toTangleB.botWord = _; rw [h.botWord_eq]; exact congrArg₂ _ hfS.1.1 hgT.1.1,
      by show V.toTangleB.topWord = _; rw [h.topWord_eq]; exact congrArg₂ _ hfS.1.2 hgT.1.2⟩
  refine ⟨V, rfl, bV, hV, ?_⟩
  exact (htensor f g (mk V hV) ⟨_, _, _, _, _, _, S, T, V, hfS, hgT, isClassOf_mk _ _,
    (FramedTangleB.isTensor_iff_of_isBlackboard bS bT bV).2 h⟩).symm

/-- The composite of two classes of blackboard framings is the class of the blackboard framing
on every product of the two tangles, the second on top of the first. -/
theorem IsBlackboardOn.of_isProduct
    (hcomp : ∀ {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w) (h : FramedHom u w),
      f.IsComp g h → h = comp f g)
    {f : FramedHom u v} {g : FramedHom v w} {S₀ : TangleB a₁ c₁} {T₀ : TangleB a₂ c₂}
    {U₀ : TangleB a c} (hf : f.IsBlackboardOn S₀) (hg : g.IsBlackboardOn T₀)
    (h : T₀.IsProduct S₀ U₀) : (comp f g).IsBlackboardOn U₀ := by
  obtain ⟨S, rfl, bS, hfS⟩ := hf
  obtain ⟨T, rfl, bT, hgT⟩ := hg
  obtain ⟨U, rfl, bU⟩ := FramedTangleB.exists_isBlackboard_of_isProduct bT bS h
  have hU : U.HasEnds u w :=
    ⟨by show U.toTangleB.botWord = _; rw [h.botWord_eq]; exact hfS.1.1,
      by show U.toTangleB.topWord = _; rw [h.topWord_eq]; exact hgT.1.2⟩
  refine ⟨U, rfl, bU, hU, ?_⟩
  exact (hcomp f g (mk U hU) ⟨_, _, _, _, _, _, S, T, U, hfS, hgT, isClassOf_mk _ _,
    (FramedTangleB.isProduct_iff_of_isBlackboard bT bS bU).2 h⟩).symm

end Operations

end FramedHom

end TangleB
