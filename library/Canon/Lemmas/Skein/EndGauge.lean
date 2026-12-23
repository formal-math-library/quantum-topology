/-
The gauged end weight of a stated tangle whose end locus has several components: the weight of
the system of its arcs, with gauged heights and gauged labels of their ends.
-/
import Canon.Lemmas.Skein.EndMatching

/-!
# The gauged end weight of a stated tangle

When the end locus `X` is not connected, the ends of a boundary tangle over different components
of `X` have no preferred order.  A *gauge* of the ends chooses one: it is a function on `X × ℝ`,
the gauged height, which on each component of `X` increases with the height and which never takes
the same value over two different components, together with a sign for each component of `X`.
The *gauged end weight* of a stated tangle with labels `±1` is the weight
`Skein.EndWeight.weight` of the system of its components with ends, for the gauged heights of the
ends and for their labels multiplied by the signs of their components, times the product over all
ends of a factor that depends on the sign of the component.  It does not depend on the
parametrisation of the tangle and it is invariant under isotopy.

For a connected end locus, the gauge whose gauged height is the height and whose sign is `1`
gives back the end weight `Skein.StatedTangle.endWeight`.

## Main definitions and statements

* `Skein.EndGauge X`: a gauge of the ends over `X`.
* `Skein.IsTangleParam.gauge_ne`, `Skein.IsTangleParam.gauge_lt_iff`: two different ends have
  different gauged heights, in the order of the gauged heights of their middle points.
* `Skein.IsTangleParam.gaugedWeight_eq`: the comparison principle.
* `Skein.StatedTangle.gaugedEndWeight`, `Skein.StatedTangle.gaugedEndWeight_eq`: the gauged end
  weight and its value for any parametrisation.
* `Skein.StatedTangle.gaugedEndWeight_eq_one`, `Skein.StatedTangle.gaugedEndWeight_eq_of_subset`,
  `Skein.StatedTangle.IsotopicB.gaugedEndWeight_eq`: a tangle without ends has the gauged end
  weight `1`; the gauged end weight depends only on the ends and on the components with ends,
  and is invariant under isotopy.
* `Skein.StatedTangle.gaugedEndWeight_eq_zero`: a tangle with a component whose two ends have the
  same gauged label, over two different components of the end locus, has the gauged end weight
  `0`.
-/

open scoped Manifold
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {R : Type*} [CommRing R]

/-- A *gauge* of the ends over the end locus `X` of the thickened surface `S × ℝ`: a gauged
height on `X × ℝ` and a sign on `X`.  The gauged height is continuous on `X × ℝ`; over two points
of one connected component of `X` it is in the order of the heights; over two points of different
components it never takes the same value.  The sign is constant on each connected component of
`X`. -/
structure EndGauge (X : Set S) where
  /-- The gauged height of a point of the thickened surface. -/
  height : S × ℝ → ℝ
  /-- The sign of a point of the surface. -/
  sign : S → ℤˣ
  continuousOn_height : ContinuousOn height (X ×ˢ univ)
  height_lt_iff : ∀ x ∈ X, ∀ y ∈ X, connectedComponentIn X x = connectedComponentIn X y →
    ∀ t u : ℝ, (height (x, t) < height (y, u) ↔ t < u)
  height_ne : ∀ x ∈ X, ∀ y ∈ X, connectedComponentIn X x ≠ connectedComponentIn X y →
    ∀ t u : ℝ, height (x, t) ≠ height (y, u)
  sign_eq : ∀ x ∈ X, ∀ y ∈ X, connectedComponentIn X x = connectedComponentIn X y →
    sign x = sign y

namespace EndGauge

variable (G : EndGauge X) {m : ℕ}

/-- The gauged height of an end of a rectangle: that of its middle point. -/
def endHeight (a : Fin m → ℝ × ℝ → S × ℝ) (e : Fin m × Bool) : ℝ :=
  G.height (a e.1 (endParam e.2, 0))

/-- The gauged label of an end of a rectangle: its label times the sign of the point of the
surface under it. -/
def endLabel (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ) (e : Fin m × Bool) : ℤˣ :=
  G.sign (a e.1 (endParam e.2, 0)).1 * σ e.1 e.2

/-- The factor of the ends of a system of rectangles: the product over all ends of the value of
`ρ` at the sign of the point under the end. -/
def endFactor (ρ : ℤˣ → R) (a : Fin m → ℝ × ℝ → S × ℝ) : R :=
  ∏ e : Fin m × Bool, ρ (G.sign (a e.1 (endParam e.2, 0)).1)

/-- The gauged weight of a system of labelled rectangles. -/
def paramWeight (ρ : ℤˣ → R) (c₀ : R) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ) : R :=
  G.endFactor ρ a * EndWeight.weight c₀ m (G.endHeight a) (G.endLabel a σ)

end EndGauge

section Param

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- The points of an end of a boundary tangle lie over the end locus. -/
theorem IsTangleParam.fst_mem_of_mem_endSegment (h : IsTangleParam I X c a) {e : Fin m × Bool}
    {p : S × ℝ} (hp : p ∈ endSegment a e) : p.1 ∈ X := by
  rw [h.fst_eq_of_mem_endSegment hp]
  exact h.end_mem e

/-- Two points on two different ends of a boundary tangle have different gauged heights. -/
theorem IsTangleParam.gauge_ne (h : IsTangleParam I X c a) (G : EndGauge X)
    {e e' : Fin m × Bool} (hne : e ≠ e') {p p' : S × ℝ} (hp : p ∈ endSegment a e)
    (hp' : p' ∈ endSegment a e') : G.height p ≠ G.height p' := by
  intro heq
  have hb := h.endSegment_subset e hp
  have hb' := h.endSegment_subset e' hp'
  have hx : p.1 ∈ X := h.fst_mem_of_mem_endSegment hp
  have hx' : p'.1 ∈ X := h.fst_mem_of_mem_endSegment hp'
  by_cases hcc : connectedComponentIn X p.1 = connectedComponentIn X p'.1
  · have h1 : G.height p < G.height p' ↔ p.2 < p'.2 := G.height_lt_iff p.1 hx p'.1 hx' hcc p.2 p'.2
    have h2 : G.height p' < G.height p ↔ p'.2 < p.2 :=
      G.height_lt_iff p'.1 hx' p.1 hx hcc.symm p'.2 p.2
    have heq2 : p.2 = p'.2 := by
      rcases lt_trichotomy p.2 p'.2 with hlt | heq' | hgt
      · exact absurd (h1.2 hlt) (by rw [heq]; exact lt_irrefl _)
      · exact heq'
      · exact absurd (h2.2 hgt) (by rw [heq]; exact lt_irrefl _)
    have hpp : p = p' := h.2.2.2 p hb.1 p' hb'.1 hb.2 hb'.2 hcc heq2
    exact hne (h.eq_of_mem_endSegment hp (hpp ▸ hp'))
  · exact G.height_ne p.1 hx p'.1 hx' hcc p.2 p'.2 heq

/-- The gauged heights of the points of two different ends of a boundary tangle are in the order
of the gauged heights of the middle points of the two ends. -/
theorem IsTangleParam.gauge_lt_iff (h : IsTangleParam I X c a) (G : EndGauge X)
    {e e' : Fin m × Bool} (hne : e ≠ e') {p p' : S × ℝ} (hp : p ∈ endSegment a e)
    (hp' : p' ∈ endSegment a e') :
    G.height p < G.height p' ↔ G.endHeight a e < G.endHeight a e' := by
  have hQ : IsPreconnected (endSegment a e ×ˢ endSegment a e') :=
    (h.isPreconnected_endSegment e).prod (h.isPreconnected_endSegment e')
  have hmaps : ∀ e₀ : Fin m × Bool, MapsTo id (endSegment a e₀) (X ×ˢ (univ : Set ℝ)) :=
    fun e₀ q hq => ⟨h.fst_mem_of_mem_endSegment hq, mem_univ _⟩
  have hf : ContinuousOn (fun q : (S × ℝ) × (S × ℝ) => G.height q.2 - G.height q.1)
      (endSegment a e ×ˢ endSegment a e') := by
    refine ContinuousOn.sub ?_ ?_
    · exact G.continuousOn_height.comp continuous_snd.continuousOn
        fun q hq => hmaps e' hq.2
    · exact G.continuousOn_height.comp continuous_fst.continuousOn
        fun q hq => hmaps e hq.1
  have him := hQ.image _ hf
  have hord := him.ordConnected
  have key : ∀ q₁ ∈ endSegment a e ×ˢ endSegment a e',
      ∀ q₂ ∈ endSegment a e ×ˢ endSegment a e', 0 < G.height q₁.2 - G.height q₁.1 →
        0 < G.height q₂.2 - G.height q₂.1 := by
    intro q₁ hq₁ q₂ hq₂ h1
    by_contra h2
    rw [not_lt] at h2
    have h0 : (0 : ℝ) ∈ (fun q : (S × ℝ) × (S × ℝ) => G.height q.2 - G.height q.1) ''
        (endSegment a e ×ˢ endSegment a e') :=
      hord.out (mem_image_of_mem _ hq₂) (mem_image_of_mem _ hq₁) ⟨h2, h1.le⟩
    obtain ⟨q, hq, hq0⟩ := h0
    exact h.gauge_ne G hne hq.1 hq.2 (sub_eq_zero.1 hq0).symm
  have hm : ((a e.1 (endParam e.2, 0), a e'.1 (endParam e'.2, 0)) : (S × ℝ) × (S × ℝ)) ∈
      endSegment a e ×ˢ endSegment a e' := ⟨endMid_mem a e, endMid_mem a e'⟩
  have hq : ((p, p') : (S × ℝ) × (S × ℝ)) ∈ endSegment a e ×ˢ endSegment a e' := ⟨hp, hp'⟩
  constructor
  · intro hlt
    have := key _ hq _ hm (sub_pos.2 hlt)
    exact sub_pos.1 this
  · intro hlt
    have := key _ hm _ hq (sub_pos.2 hlt)
    exact sub_pos.1 this

/-- **Comparison principle.**  Let a system of `m` arcs with heights `h` and labels `ε` be given
together with a bijection `g` from its ends to the ends of a boundary tangle, such that the order
of the heights of two ends is the order of the gauged heights of the corresponding ends of the
tangle, the label of an end is the gauged label of the corresponding end, and the two ends of
every arc of the system, but at most one arc, go to the two ends of one rectangle of the tangle.
Then the system has the weight of the arcs of the tangle for the gauged heights and labels. -/
theorem IsTangleParam.gaugedWeight_eq (c₀ : R) (h' : IsTangleParam I X c' a') (G : EndGauge X)
    (σ' : Fin m' → Bool → ℤˣ) (h : Fin m × Bool → ℝ) (ε : Fin m × Bool → ℤˣ)
    (g : Fin m × Bool ≃ Fin m' × Bool)
    (hh : ∀ e e', e ≠ e' → ∃ p ∈ endSegment a' (g e), ∃ p' ∈ endSegment a' (g e'),
      (h e < h e' ↔ G.height p < G.height p'))
    (hε : ∀ e, ε e = G.endLabel a' σ' (g e))
    (hg : ∀ i j : Fin m, i ≠ j → (g (i, false)).1 = (g (i, true)).1 ∨
      (g (j, false)).1 = (g (j, true)).1) :
    EndWeight.weight c₀ m h ε =
      EndWeight.weight c₀ m' (G.endHeight a') (G.endLabel a' σ') := by
  rw [← EndWeight.weight_comp_equiv c₀ (G.endHeight a') (G.endLabel a' σ') g hg]
  have hεeq : ε = G.endLabel a' σ' ∘ g := funext hε
  rw [hεeq]
  refine EndWeight.weight_congr_order c₀ _ fun e e' => ?_
  by_cases hee : e = e'
  · subst hee
    simp
  · obtain ⟨p, hp, p', hp', hiff⟩ := hh e e' hee
    rw [hiff]
    exact h'.gauge_lt_iff G (fun hgg => hee (g.injective hgg)) hp hp'

/-- Two boundary tangles whose ends correspond to each other have the same factor of the
ends. -/
theorem IsTangleParam.endFactor_eq (h' : IsTangleParam I X c' a') (G : EndGauge X) (ρ : ℤˣ → R)
    (g : Fin m × Bool ≃ Fin m' × Bool)
    (hg : ∀ e, a e.1 (endParam e.2, 0) ∈ endSegment a' (g e)) :
    G.endFactor ρ a = G.endFactor ρ a' := by
  refine Fintype.prod_equiv g _ _ fun e => ?_
  rw [h'.fst_eq_of_mem_endSegment (hg e)]

/-- Two equal ends of two labelled boundary tangles with the same ends and the same labels have
the same gauged label. -/
theorem IsTangleParam.endLabel_eq (h' : IsTangleParam I X c' a') (G : EndGauge X)
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ} (hσ : bandEnds a σ = bandEnds a' σ')
    {e : Fin m × Bool} {e' : Fin m' × Bool} (hseg : endSegment a e = endSegment a' e') :
    G.endLabel a σ e = G.endLabel a' σ' e' := by
  rw [EndGauge.endLabel, EndGauge.endLabel,
    h'.fst_eq_of_mem_endSegment (hseg ▸ endMid_mem a e), h'.label_eq_of_endSegment_eq hσ hseg]

/-- Two labelled boundary tangles with the same ends have the same factor of the ends. -/
theorem IsTangleParam.endFactor_eq_of_bandEnds_eq [T2Space S] (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (G : EndGauge X) (ρ : ℤˣ → R) {L : Type*}
    {σ : Fin m → Bool → L} {σ' : Fin m' → Bool → L} (hσ : bandEnds a σ = bandEnds a' σ') :
    G.endFactor ρ a = G.endFactor ρ a' := by
  have hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
      bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    rw [← h.setOf_exists_mem_bandEnds σ, ← h'.setOf_exists_mem_bandEnds σ', hσ]
  obtain ⟨g, hg⟩ := h.exists_endEquiv h' hE
  exact h'.endFactor_eq G ρ g fun e => hg e ▸ endMid_mem a e

/-- **Tangles with the same ends and the same arcs have the same gauged weight.**  If two
labelled boundary tangles have the same ends with the same labels, and every rectangle of the
first, but at most one, is contained in the second, then the systems of their arcs have the same
gauged weight. -/
theorem IsTangleParam.paramWeight_eq_of_subset [T2Space S] (c₀ : R) (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (G : EndGauge X) (ρ : ℤˣ → R) {σ : Fin m → Bool → ℤˣ}
    {σ' : Fin m' → Bool → ℤˣ} (hσ : bandEnds a σ = bandEnds a' σ')
    (hsub : ∃ j₁ : Option (Fin m), ∀ j : Fin m, some j ≠ j₁ →
      a j '' bandRect ⊆ bandSystemSet c' a') :
    G.paramWeight ρ c₀ a σ = G.paramWeight ρ c₀ a' σ' := by
  have hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
      bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    rw [← h.setOf_exists_mem_bandEnds σ, ← h'.setOf_exists_mem_bandEnds σ', hσ]
  obtain ⟨g, hg⟩ := h.exists_endEquiv h' hE
  obtain ⟨j₁, hj₁⟩ := hsub
  have hmid : ∀ e, a e.1 (endParam e.2, 0) ∈ endSegment a' (g e) := fun e =>
    hg e ▸ endMid_mem a e
  rw [EndGauge.paramWeight, EndGauge.paramWeight, h'.endFactor_eq G ρ g hmid]
  congr 1
  refine h'.gaugedWeight_eq c₀ G σ' (G.endHeight a) (G.endLabel a σ) g
    (fun e e' _ => ⟨_, hmid e, _, hmid e', Iff.rfl⟩) (fun e => ?_) fun i j hij => ?_
  · exact h'.endLabel_eq G hσ (hg e)
  have key : ∀ k : Fin m, some k ≠ j₁ → (g (k, false)).1 = (g (k, true)).1 := by
    intro k hk
    have hJ : Joined (bandSystemSet c' a') (a k (endParam false, 0)) (a k (endParam true, 0)) :=
      Joined.of_isPreconnected (h.isPreconnected_strip k le_rfl le_rfl) (hj₁ k hk)
        ⟨_, endParam_mem_bandRect false ⟨by norm_num, by norm_num⟩, rfl⟩
        ⟨_, endParam_mem_bandRect true ⟨by norm_num, by norm_num⟩, rfl⟩
    exact (h'.joined_endSegment_iff (hmid (k, false)) (hmid (k, true))).1 hJ
  by_cases hi : some i = j₁
  · refine Or.inr (key j fun hj => hij ?_)
    exact Option.some_injective _ (hi.trans hj.symm)
  · exact Or.inl (key i hi)

end Param

/-! ### The gauged end weight of a stated tangle -/

/-- The *gauged end weight* of a stated tangle with labels `±1`, for a gauge `G` of the ends, a
function `ρ` on the signs and an element `c₀` of a commutative ring `R`: the weight of the
system of its components with ends, for the gauged heights of their ends and for their labels
multiplied by the signs of the components of the end locus under them, times the product over
all ends of the values of `ρ` at these signs.  It does not depend on the parametrisation chosen
here (`Skein.StatedTangle.gaugedEndWeight_eq`). -/
def StatedTangle.gaugedEndWeight (G : EndGauge X) (ρ : ℤˣ → R) (c₀ : R)
    (T : StatedTangle I X ℤˣ) : R :=
  G.paramWeight ρ c₀ T.2.choose_spec.choose_spec.choose_spec.choose
    T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The gauged end weight does not depend on the parametrisation**: for every parametrisation
of a stated tangle, it is the gauged weight of the system of the rectangles. -/
theorem StatedTangle.gaugedEndWeight_eq [T2Space S] (G : EndGauge X) (ρ : ℤˣ → R) (c₀ : R)
    (T : StatedTangle I X ℤˣ) (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a)
    {σ : Fin m → Bool → ℤˣ} (he : T.1.2 = bandEnds a σ) :
    T.gaugedEndWeight G ρ c₀ = G.paramWeight ρ c₀ a σ := by
  obtain ⟨h₀, hB₀, he₀⟩ := T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine h₀.paramWeight_eq_of_subset c₀ h G ρ (he₀.symm.trans he) ⟨none, fun j _ y hy => ?_⟩
  have h1 : y ∈ T.1.1 := (Set.ext_iff.1 hB₀ y).2 (Or.inr (mem_iUnion.2 ⟨j, hy⟩))
  exact (Set.ext_iff.1 hB y).1 h1

/-- **A stated tangle without ends has the gauged end weight `1`.** -/
theorem StatedTangle.gaugedEndWeight_eq_one [T2Space S] (G : EndGauge X) (ρ : ℤˣ → R) (c₀ : R)
    (T : StatedTangle I X ℤˣ) (h : ∀ l, T.1.2 l = ∅) : T.gaugedEndWeight G ρ c₀ = 1 := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  rw [T.gaugedEndWeight_eq G ρ c₀ hpar hB he]
  obtain rfl : m = 0 := by
    by_contra hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hmem : a 0 (endParam false, 0) ∈ bandEnds a σ (σ 0 false) :=
      mem_bandEnds_iff.2 ⟨(0, false), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [← he, h] at hmem
    exact hmem
  rw [EndGauge.paramWeight, EndWeight.weight_zero, mul_one, EndGauge.endFactor]
  exact Finset.prod_eq_one fun e _ => e.1.elim0

/-- **Tangles with the same ends and the same arcs have the same gauged end weight.**  If two
stated tangles have the same ends with the same labels, and every component with ends of the
first, but at most one, is contained in the second, then they have the same gauged end
weight. -/
theorem StatedTangle.gaugedEndWeight_eq_of_subset [T2Space S] (G : EndGauge X) (ρ : ℤˣ → R)
    (c₀ : R) {T T' : StatedTangle I X ℤˣ} (he : T.1.2 = T'.1.2) (h : IsTangleParam I X c a)
    (hB : T.1.1 = bandSystemSet c a)
    (hsub : ∃ j₁ : Option (Fin m), ∀ j : Fin m, some j ≠ j₁ → a j '' bandRect ⊆ T'.1.1) :
    T.gaugedEndWeight G ρ c₀ = T'.gaugedEndWeight G ρ c₀ := by
  obtain ⟨σ, hσ⟩ := T.exists_labels_of_bands_eq h hB
  obtain ⟨n', m', c', a', σ', h', hB', he'⟩ := T'.2
  rw [T.gaugedEndWeight_eq G ρ c₀ h hB hσ, T'.gaugedEndWeight_eq G ρ c₀ h' hB' he']
  refine h.paramWeight_eq_of_subset c₀ h' G ρ (hσ.symm.trans (he.trans he')) ?_
  rw [← hB']
  exact hsub

/-- **The gauged end weight is invariant under isotopy**: during an isotopy no two ends have the
same gauged height, so the order of the gauged heights does not change, and no end leaves its
component of the end locus. -/
theorem StatedTangle.IsotopicB.gaugedEndWeight_eq [T2Space S] (G : EndGauge X) (ρ : ℤˣ → R)
    (c₀ : R) {T T' : StatedTangle I X ℤˣ} (h : T.IsotopicB T') :
    T.gaugedEndWeight G ρ c₀ = T'.gaugedEndWeight G ρ c₀ := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [T.gaugedEndWeight_eq G ρ c₀ (hpar 0 h0) (congrArg Prod.fst hT) (congrArg Prod.snd hT),
    T'.gaugedEndWeight_eq G ρ c₀ (hpar 1 h1) (congrArg Prod.fst hT') (congrArg Prod.snd hT')]
  -- the middle point of an end moves continuously, over the end locus
  have hmid : ∀ e : Fin m × Bool,
      ContinuousOn (fun u : ℝ => a u e.1 (endParam e.2, 0)) (Icc 0 1) := by
    intro e
    exact (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
      (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩⟩
  have hmem : ∀ (e : Fin m × Bool), ∀ u ∈ Icc (0 : ℝ) 1,
      a u e.1 (endParam e.2, 0) ∈ X ×ˢ (univ : Set ℝ) := fun e u hu =>
    ⟨(hpar u hu).end_mem e, mem_univ _⟩
  -- so the sign of the point under an end does not change
  have hsign : ∀ e : Fin m × Bool,
      G.sign (a 0 e.1 (endParam e.2, 0)).1 = G.sign (a 1 e.1 (endParam e.2, 0)).1 := by
    intro e
    have hpre : IsPreconnected ((fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (continuous_fst.comp_continuousOn (hmid e))
    have hsub : (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1 ⊆ X := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hpar u hu).end_mem e
    have hin := hpre.subset_connectedComponentIn (mem_image_of_mem _ h0) hsub
      (mem_image_of_mem _ h1)
    exact G.sign_eq _ ((hpar 0 h0).end_mem e) _ ((hpar 1 h1).end_mem e)
      (connectedComponentIn_eq hin)
  have hfac : G.endFactor ρ (a 0) = G.endFactor ρ (a 1) :=
    Finset.prod_congr rfl fun e _ => by rw [hsign e]
  have hlab : G.endLabel (a 0) σ = G.endLabel (a 1) σ := funext fun e => by
    rw [EndGauge.endLabel, EndGauge.endLabel, hsign e]
  rw [EndGauge.paramWeight, EndGauge.paramWeight, hfac, hlab]
  congr 1
  refine EndWeight.weight_congr_order c₀ _ fun e e' => ?_
  by_cases hee : e = e'
  · subst hee
    simp
  have hcont : ∀ e : Fin m × Bool,
      ContinuousOn (fun u : ℝ => G.endHeight (a u) e) (Icc 0 1) := fun e =>
    G.continuousOn_height.comp (hmid e) (hmem e)
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, G.endHeight (a u) e' - G.endHeight (a u) e ≠ 0 :=
    fun u hu h0' => (hpar u hu).gauge_ne G hee (endMid_mem (a u) e) (endMid_mem (a u) e')
      (sub_eq_zero.1 h0').symm
  have hc := (hcont e').sub (hcont e)
  rw [← sub_pos, ← sub_pos (b := G.endHeight (a 1) e)]
  exact ⟨pos_of_continuousOn_of_ne_zero hc hne h0 h1, pos_of_continuousOn_of_ne_zero hc hne h1 h0⟩

/-- **A component with two equal gauged labels.**  If a stated tangle has two end points, over
different components of the end locus, which are joined inside the tangle and whose labels,
multiplied by the signs of the points under them, are equal, then its gauged end weight is
zero. -/
theorem StatedTangle.gaugedEndWeight_eq_zero [T2Space S] (G : EndGauge X) (ρ : ℤˣ → R) (c₀ : R)
    (T : StatedTangle I X ℤˣ) {p q : S × ℝ} {μ ν : ℤˣ} (hp : p ∈ T.1.2 μ) (hq : q ∈ T.1.2 ν)
    (hJ : Joined T.1.1 p q) (hpq : p.1 ≠ q.1) (hs : G.sign p.1 * μ = G.sign q.1 * ν) :
    T.gaugedEndWeight G ρ c₀ = 0 := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  rw [T.gaugedEndWeight_eq G ρ c₀ hpar hB he]
  rw [he] at hp hq
  obtain ⟨e, hμ, s, hs', rfl⟩ := mem_bandEnds_iff.1 hp
  obtain ⟨e', hν, s', hs'', rfl⟩ := mem_bandEnds_iff.1 hq
  have hpe : a e.1 (endParam e.2, s) ∈ endSegment a e := ⟨s, hs', rfl⟩
  have hqe : a e'.1 (endParam e'.2, s') ∈ endSegment a e' := ⟨s', hs'', rfl⟩
  have h1 : e.1 = e'.1 := (hpar.joined_endSegment_iff hpe hqe).1 (hB ▸ hJ)
  have h2 : e.2 ≠ e'.2 := by
    intro h2
    have hee : e = e' := Prod.ext h1 h2
    subst hee
    exact hpq ((hpar.fst_eq_of_mem_endSegment hpe).trans (hpar.fst_eq_of_mem_endSegment hqe).symm)
  have hlab : G.endLabel a σ e = G.endLabel a σ e' := by
    rw [EndGauge.endLabel, EndGauge.endLabel, ← hpar.fst_eq_of_mem_endSegment hpe,
      ← hpar.fst_eq_of_mem_endSegment hqe, hμ, hν]
    exact hs
  have hzero : ((G.endLabel a σ (e.1, false) : ℤ) : R) - ((G.endLabel a σ (e.1, true) : ℤ) : R) =
      0 := by
    obtain ⟨j, b⟩ := e
    obtain ⟨j', b'⟩ := e'
    obtain rfl : j = j' := h1
    cases b <;> cases b'
    · exact absurd rfl h2
    · rw [hlab, sub_self]
    · rw [hlab, sub_self]
    · exact absurd rfl h2
  rw [EndGauge.paramWeight, EndWeight.weight,
    Finset.prod_eq_zero (Finset.mem_univ e.1) hzero]
  simp

end Skein
