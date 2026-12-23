/-
The sums of triples along spheres with which the proofs compute and the official ones are of one
kind.
-/
import Canon.Lemmas.Links5.Proofs.SphereSum.Coupon
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Sums along spheres in the proofs

The proofs glue triples, each a three-manifold with a coloured ribbon graph and a class of its
complement, along spheres that the ribbons cross: `Canon.ColouredTriple.IsSphereSum` glues two
triples and `Canon.ColouredTriple.IsSelfSum` one triple with itself. When the ribbons are straight
in the two balls, these are sums along cones, `Links5.SphereSum.IsConeSum` and
`Links5.SphereSum.IsConeSelfSum`. They are straight if each ball holds one coupon with its legs, as
in the multiplicativity of the invariants. The official sums, `Published5.IsSphereSum` and
`Published5.IsSelfSum`, are sums along cones as well.

The sums of the proofs differ from the official ones as follows.

* The official balls hold nothing or one straight arc, those of the proofs one coupon with its legs.
* In the proofs the ribbons cross the spheres in a row, at places in one plane, and are framed in
  this plane. Officially the direction of the arc and its framing are free.
* In the proofs the ribbons are straight near the spheres, and inside the balls the graph is any
  star-shaped set. In a cone the ribbons are straight and untwisted inside the balls as well. This
  is the hypothesis `Links5.SphereSum.IsStraightInBall`.
* In the proofs the graph passes through the centres of the balls, so with an empty row there are
  coupons without legs in the balls. A ball with a cone over the empty row does not meet the graph.
  This is the hypothesis `t ≠ []`.
* In the proofs the spheres have the radius two in balls of radius four, and they are glued by an
  inversion followed by a mirror. Officially they are unit spheres glued by the inversion.
* In the proofs an end has the sign `+` if the ribbon runs upwards, which is into the first ball. In
  a cone it has the sign `+` if the ribbon runs out of the first ball.

## Main results

* `Links5.SphereSum.exists_isConeSum`, `Links5.SphereSum.exists_isConeSelfSum`: **sums of the proofs
  with straight ribbons in the balls are sums along cones**, as the official sums are by
  `Links5.SphereSum.isConeSum_of_isSphereSum` and `Links5.SphereSum.isConeSelfSum_of_isSelfSum`.
* `Links5.SphereSum.exists_isConeSum_of_coupons`,
  `Links5.SphereSum.exists_isConeSelfSum_of_coupons`: this holds for balls with one coupon each.
-/

open Set Metric EuclideanGeometry
open Canon (CouponColour ColouredTriple UnrolledWeightModule TangleEnd collarShell sphereTurn)
open Canon.Skein (RibbonPicture couponPicture)
open Published5.IsSphereSum
open scoped Manifold ContDiff

noncomputable section

namespace Links5.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The points of space at a distance at most `c`. -/
theorem setOf_norm_mem_Iic (c : ℝ) : {v : E3 | ‖v‖ ∈ Iic c} = closedBall 0 c := by
  ext v
  simp

/-- The points of space at a distance less than `c`. -/
theorem setOf_norm_mem_Iio (c : ℝ) : {v : E3 | ‖v‖ ∈ Iio c} = ball 0 c := by
  ext v
  simp

variable {r : ℕ} [r.AtLeastTwo] {t : List (TangleEnd (UnrolledWeightModule r))}
  {x : Fin t.length → ℝ}

/-- The chart of a capped ball preserves the orientation. -/
theorem preserves_chart {Y : ColouredTriple r} {φ : E3 → Y.manifold.carrier}
    (h : Y.IsBallChart φ) : (Manifold.Orientation.euclidean 3).Preserves (orientationOf Y) φ :=
  fun v => by
    have := h.positive v
    rw [← Manifold.Orientation.toOther_euclidean] at this
    exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 this

section SelfSum

variable {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}

/-- The points in the two balls of one piece. -/
theorem inBalls_unit (ψ : Bool → E3 → Y.manifold.carrier) (S : Set ℝ) (i : Unit) :
    inBalls (Y := fun _ : Unit => Y) (fun _ => ()) ψ S i =
      ψ false '' {v | ‖v‖ ∈ S} ∪ ψ true '' {v | ‖v‖ ∈ S} := by
  ext q
  constructor
  · rintro ⟨b, v, hv, hq⟩
    have hq : ψ b v = q := (eq_of_heq (Sigma.mk.inj hq).2).symm
    cases b
    exacts [Or.inl ⟨v, hv, hq⟩, Or.inr ⟨v, hv, hq⟩]
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    exacts [⟨false, v, hv, rfl⟩, ⟨true, v, hv, rfl⟩]

/-- A self-sum of the proofs with straight ribbons in the balls is a gluing along a row. -/
theorem isRowGluing_of_isSelfSum (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (h₁ : IsStraightInBall Y φ₁ t x (-1)) (h₂ : IsStraightInBall Y φ₂ t x 1) :
    IsRowGluing X (fun _ : Unit => Y) (fun _ => e) (fun _ => ()) (fun b => bif b then φ₂ else φ₁)
      t x := by
  have hB : ∀ i, inBalls (Y := fun _ : Unit => Y) (fun _ => ()) (fun b => bif b then φ₂ else φ₁)
      (Iic 1) i = φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := fun i => by
    rw [inBalls_unit, setOf_norm_mem_Iic]
    rfl
  refine ⟨fun _ => ⟨true, rfl⟩, ?_, ?_, ?_, ?_, h.turn, ?_, ?_, h.row, ?_⟩
  · rintro (_ | _)
    exacts [h.chart₁, h.chart₂]
  · have hd : ∀ {v v' : E3}, ‖v‖ ≤ 4 → ‖v'‖ ≤ 4 → φ₁ v ≠ φ₂ v' := fun {v v'} hv hv' hq =>
      disjoint_left.1 h.disjoint ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
        ⟨v', mem_closedBall_zero_iff.2 hv', hq.symm⟩
    rintro (_ | _) (_ | _) v v' hv hv' hq
    · exact ⟨rfl, h.chart₁.injective (eq_of_heq (Sigma.mk.inj hq).2)⟩
    · exact (hd hv hv' (eq_of_heq (Sigma.mk.inj hq).2)).elim
    · exact (hd hv' hv (eq_of_heq (Sigma.mk.inj hq).2).symm).elim
    · exact ⟨rfl, h.chart₂.injective (eq_of_heq (Sigma.mk.inj hq).2)⟩
  · intro i
    rw [hB]
    exact h.exterior
  · simp only [hB]
    rw [iUnion_const]
    exact h.surjective
  · rintro ⟨⟩ q hq ⟨⟩ q' hq' he
    rw [hB] at hq hq'
    refine (h.eq_iff q hq q' hq' he).imp (congrArg _) ?_
    rintro ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩, ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩]
  · rintro (_ | _) c
    exacts [h.row.disjoint_coupon c, h.disjoint_coupon₂ c]
  · rintro (_ | _)
    exacts [h₁, h₂]

/-- **A self-sum of the proofs with straight ribbons in the balls is one along cones.** -/
theorem exists_isConeSelfSum (h : X.IsSelfSum Y φ₁ φ₂ e t x) (ht : t ≠ [])
    (h₁ : IsStraightInBall Y φ₁ t x (-1)) (h₂ : IsStraightInBall Y φ₂ t x 1) :
    ∃ T₁ w₁ T w, IsTripleOf Y T₁ w₁ ∧ IsTripleOf X T w ∧
      IsConeSelfSum (fun j => ((t.get j).1, !(t.get j).2)) T₁ w₁ T w := by
  have hr := isRowGluing_of_isSelfSum h h₁ h₂
  have hgl : IsCollarGluing (orientationOf Y) (orientationOf X)
      (fun b => (bif b then φ₂ else φ₁) ∘ rescale b) e := by
    refine isCollarGluing_rescale (φ := fun b => bif b then φ₂ else φ₁) ?_ ?_ ?_ h.disjoint
      (fun q hq => ⟨h.exterior.isLocalDiffeomorphAt q hq,
        (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (h.exterior.positive q hq)⟩)
      h.surjective h.turn h.eq_iff
    all_goals rintro (_ | _)
    exacts [h.chart₁.isLocalDiffeomorph, h.chart₂.isLocalDiffeomorph, h.chart₁.injective,
      h.chart₂.injective, preserves_chart h.chart₁, preserves_chart h.chart₂]
  obtain ⟨σ, j, hij, hσ, hj⟩ := hgl.exists_isGluing
  obtain ⟨T, w, T', w', hw, hw', hc, hF, hA⟩ := hr.isStraightGluing.exists_sum (j := fun _ => j)
    (fun h0 => ht (List.length_eq_zero_iff.1 h0)) hσ fun i q hq => hj q fun hm => hq <| by
      obtain ⟨b, v, hv, rfl⟩ := mem_iUnion.1 hm
      exact ⟨b, v, mem_closedBall_zero_iff.1 hv, rfl⟩
  have hc₁ := hc false
  have hc₂ := hc true
  simp only [Bool.false_xor, Bool.true_xor] at hc₁ hc₂
  have hK : inBalls (Y := fun _ : Unit => Y) (fun _ => ())
      (fun b => (bif b then φ₂ else φ₁) ∘ rescale b) (Iio 1) () =
        ((φ₁ ∘ rescale false) ∘ σ) '' ball 0 1 ∪ ((φ₂ ∘ rescale true) ∘ σ) '' ball 0 1 := by
    rw [inBalls_unit, setOf_norm_mem_Iio]
    have hσ1 : ∀ v ∈ ball (0 : E3) 1, v = σ v := fun v hv =>
      (hσ v (by linarith [mem_ball_zero_iff.1 hv])).symm
    exact congrArg₂ (· ∪ ·) (image_congr fun v hv => congrArg (φ₁ ∘ rescale false) (hσ1 v hv))
      (image_congr fun v hv => congrArg (φ₂ ∘ rescale true) (hσ1 v hv))
  refine ⟨T (), w (), T', w', hw (), hw', _, _, j, hr.places, fun _ => viewVec, hij, hc₁, hc₂,
    hF.trans ((iSup_unique _).trans ?_), ?_⟩
  · exact congrArg (fun K => outside (𝓡 3) (T ()).figure K j) hK
  · exact (congrArg (fun K => AgreeOutside K j (w ()) w') hK).mp (hA ())

/-- **A self-sum of the proofs with a coupon in each ball is one along cones.** -/
theorem exists_isConeSelfSum_of_coupons (h : X.IsSelfSum Y φ₁ φ₂ e t x) (ht : t ≠ [])
    {f : CouponColour (UnrolledWeightModule r) t []}
    {g : CouponColour (UnrolledWeightModule r) [] t}
    (h₁ : (RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' closedBall 0 4) =
      (couponPicture ⟨t, [], f⟩).map φ₁)
    (h₂ : (RibbonPicture.ofGraph Y.graph).restrict (φ₂ '' closedBall 0 4) =
      (couponPicture ⟨[], t, g⟩).map φ₂) :
    ∃ T₁ w₁ T w, IsTripleOf Y T₁ w₁ ∧ IsTripleOf X T w ∧
      IsConeSelfSum (fun j => ((t.get j).1, !(t.get j).2)) T₁ w₁ T w :=
  exists_isConeSelfSum { h with row := showsRowInCollar_of_bottom h.chart₁.injective h₁ } ht
    (isStraightInBall_of_bottom h₁) (isStraightInBall_of_top h₂)

end SelfSum

section SphereSum

variable {X Y₁ Y₂ : ColouredTriple r} {φ₁ : E3 → Y₁.manifold.carrier}
  {φ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
  {e₂ : Y₂.manifold.carrier → X.manifold.carrier}

/-- The points of a piece in its ball, when each ball has its own piece. -/
theorem inBalls_id {Y : Bool → ColouredTriple r} (ψ : ∀ b, E3 → (Y b).manifold.carrier) (S : Set ℝ)
    (b : Bool) : inBalls (Y := Y) (fun b => b) ψ S b = ψ b '' {v | ‖v‖ ∈ S} := by
  ext q
  constructor
  · rintro ⟨b', v, hv, hq⟩
    cases hq
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨b, v, hv, rfl⟩

/-- The two pieces of a sum. -/
def pieces (Y₁ Y₂ : ColouredTriple r) : Bool → ColouredTriple r
  | false => Y₁
  | true => Y₂

/-- The maps of the two pieces into the sum. -/
def pieceMap (e₁ : Y₁.manifold.carrier → X.manifold.carrier)
    (e₂ : Y₂.manifold.carrier → X.manifold.carrier) :
    ∀ b, (pieces Y₁ Y₂ b).manifold.carrier → X.manifold.carrier
  | false => e₁
  | true => e₂

/-- The charts of the balls of the two pieces. -/
def pieceChart (φ₁ : E3 → Y₁.manifold.carrier) (φ₂ : E3 → Y₂.manifold.carrier) :
    ∀ b, E3 → (pieces Y₁ Y₂ b).manifold.carrier
  | false => φ₁
  | true => φ₂

/-- Two points of the two pieces have one image only in the collars. -/
theorem exists_of_apply_eq (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x) {q : Y₁.manifold.carrier}
    (hq : q ∉ φ₁ '' closedBall 0 1) {q' : Y₂.manifold.carrier} (hq' : q' ∉ φ₂ '' closedBall 0 1)
    (he : e₁ q = e₂ q') : ∃ v ∈ collarShell, q = φ₁ v ∧ q' = φ₂ (sphereTurn v) := by
  obtain ⟨_, ⟨v, hv, rfl⟩, hvq⟩ := h.overlap ⟨⟨q, hq, rfl⟩, ⟨q', hq', he.symm⟩⟩
  refine ⟨v, hv, (h.injOn₁ (h.collar₁ hv) hq hvq).symm, h.injOn₂ hq'
    (h.collar₂ (Canon.sphereTurn_mem_collarShell hv)) ?_⟩
  rw [← he, ← hvq, h.turn v hv]

/-- A sum of the proofs with straight ribbons in the balls is a gluing along a row. -/
theorem isRowGluing_of_isSphereSum (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    (h₁ : IsStraightInBall Y₁ φ₁ t x (-1)) (h₂ : IsStraightInBall Y₂ φ₂ t x 1) :
    IsRowGluing X (pieces Y₁ Y₂) (pieceMap e₁ e₂) (fun b => b) (pieceChart φ₁ φ₂) t x := by
  refine ⟨fun b => ⟨b, rfl⟩, ?_, ?_, ?_, ?_, h.turn, ?_, ?_, h.row, ?_⟩
  · rintro (_ | _)
    exacts [h.chart₁, h.chart₂]
  · rintro b b' v v' - - hq
    obtain rfl : b = b' := congrArg Sigma.fst hq
    refine ⟨rfl, ?_⟩
    cases b
    exacts [h.chart₁.injective (eq_of_heq (Sigma.mk.inj hq).2),
      h.chart₂.injective (eq_of_heq (Sigma.mk.inj hq).2)]
  · rintro (_ | _) <;> rw [inBalls_id, setOf_norm_mem_Iic]
    exacts [h.exterior₁, h.exterior₂]
  · simp only [inBalls_id, setOf_norm_mem_Iic]
    exact iSup_bool_eq.trans ((union_comm _ _).trans h.cover)
  · rintro (_ | _) q hq (_ | _) q' hq' he <;> rw [inBalls_id, setOf_norm_mem_Iic] at hq hq'
    · exact Or.inl (congrArg (Sigma.mk false) (h.injOn₁ hq hq' he))
    · obtain ⟨v, hv, rfl, rfl⟩ := exists_of_apply_eq h hq hq' he
      exact Or.inr ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨v, hv, rfl, rfl⟩ := exists_of_apply_eq h hq' hq he.symm
      exact Or.inr ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl (congrArg (Sigma.mk true) (h.injOn₂ hq hq' he))
  · rintro (_ | _) c
    exacts [h.row.disjoint_coupon c, h.disjoint_coupon₂ c]
  · rintro (_ | _)
    exacts [h₁, h₂]

/-- The gluing of two manifolds along two balls, from that of their disjoint union. -/
theorem isGluing_of_sum {M₁ M₂ M : Type} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
    [IsManifold (𝓡 3) ∞ M₁] [TopologicalSpace M₂] [ChartedSpace E3 M₂] [IsManifold (𝓡 3) ∞ M₂]
    [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    {o₁ : Manifold.Orientation (𝓡 3) M₁} {o₂ : Manifold.Orientation (𝓡 3) M₂}
    {o : Manifold.Orientation (𝓡 3) M} {i₁ : E3 → M₁} {i₂ : E3 → M₂} {j : M₁ ⊕ M₂ → M}
    (h : Published5.IsSelfSum.IsGluing (o₁.sum o₂) o (Sum.inl ∘ i₁) (Sum.inr ∘ i₂) j) :
    IsGluing o₁ o₂ o i₁ i₂ (j ∘ Sum.inl) (j ∘ Sum.inr) := by
  obtain ⟨⟨hd₁, hi₁, ho₁⟩, ⟨hd₂, hi₂, ho₂⟩, -, h1, h2, h3, h4⟩ := h
  rw [Manifold.Orientation.neg_sum, Manifold.Orientation.preserves_inl_comp_iff] at ho₁
  rw [Manifold.Orientation.preserves_inr_comp_iff] at ho₂
  rw [Sum.inl_injective.of_comp_iff] at hi₁
  rw [Sum.inr_injective.of_comp_iff] at hi₂
  have hl : ∀ x, x ≠ i₁ 0 → Sum.inl x ∈
      ({(Sum.inl ∘ i₁) 0, (Sum.inr ∘ i₂) 0}ᶜ : Set (M₁ ⊕ M₂)) := fun x hx => by simp [hx]
  have hr : ∀ x, x ≠ i₂ 0 → Sum.inr x ∈
      ({(Sum.inl ∘ i₁) 0, (Sum.inr ∘ i₂) 0}ᶜ : Set (M₁ ⊕ M₂)) := fun x hx => by simp [hx]
  have hinv : ∀ {a : E3}, a ≠ 0 → inversion 0 1 a ≠ 0 := fun ha h0 =>
    ha ((inversion_eq_center one_ne_zero).1 h0)
  have hj : ∀ a, a ≠ 0 → j (Sum.inl (i₁ a)) = j (Sum.inr (i₂ (inversion 0 1 a))) := fun a ha =>
    (h4 _ (hl _ (hi₁.ne ha)) _ (hr _ (hi₂.ne (hinv ha)))).2 (Or.inr ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩)
  refine ⟨⟨fun x => isLocalDiffeomorphAt_inl_comp_iff.1 (hd₁ x), hi₁, ho₁⟩,
    ⟨fun x => isLocalDiffeomorphAt_inr_comp_iff.1 (hd₂ x), hi₂, ho₂⟩,
    fun x => isLocalDiffeomorphAt_comp_inl_iff.2 (h1 ⟨_, hl x x.2⟩), fun x hx y hy h => ?_,
    fun x => isLocalDiffeomorphAt_comp_inr_iff.2 (h1 ⟨_, hr x x.2⟩), fun x hx y hy h => ?_,
    fun x hx => (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).2 (h2 _ (hl x hx)),
    fun x hx => (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).2 (h2 _ (hr x hx)),
    eq_univ_of_forall fun z => ?_, subset_antisymm ?_ ?_, hj⟩
  · rcases (h4 _ (hl x hx) _ (hl y hy)).1 h with h | ⟨a, -, ⟨-, h⟩ | ⟨-, h⟩⟩
    exacts [Sum.inl_injective h, (Sum.inl_ne_inr h).elim, (Sum.inl_ne_inr h).elim]
  · rcases (h4 _ (hr x hx) _ (hr y hy)).1 h with h | ⟨a, -, ⟨h, -⟩ | ⟨h, -⟩⟩
    exacts [Sum.inr_injective h, (Sum.inr_ne_inl h).elim, (Sum.inr_ne_inl h).elim]
  · obtain ⟨x | x, hx, rfl⟩ : z ∈ j '' {(Sum.inl ∘ i₁) 0, (Sum.inr ∘ i₂) 0}ᶜ := h3 ▸ mem_univ z
    · exact Or.inl ⟨x, fun h0 => hx (Or.inl (congrArg Sum.inl h0)), rfl⟩
    · exact Or.inr ⟨x, fun h0 => hx (Or.inr (congrArg Sum.inr h0)), rfl⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
    rcases (h4 _ (hl x hx) _ (hr y hy)).1 hxy.symm with h | ⟨a, ha, ⟨h, -⟩ | ⟨h, -⟩⟩
    exacts [(Sum.inl_ne_inr h).elim, ⟨_, ⟨a, ha, rfl⟩, congrArg j h.symm⟩, (Sum.inr_ne_inl h).elim]
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨⟨_, hi₁.ne ha, rfl⟩, _, hi₂.ne (hinv ha), (hj a ha).symm⟩

/-- **A sum of the proofs along a sphere, with straight ribbons in the balls, is one along cones.** -/
theorem exists_isConeSum (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x) (ht : t ≠ [])
    (h₁ : IsStraightInBall Y₁ φ₁ t x (-1)) (h₂ : IsStraightInBall Y₂ φ₂ t x 1) :
    ∃ T₁ w₁ T₂ w₂ T w, IsTripleOf Y₁ T₁ w₁ ∧ IsTripleOf Y₂ T₂ w₂ ∧ IsTripleOf X T w ∧
      IsConeSum (fun j => ((t.get j).1, !(t.get j).2)) T₁ w₁ T₂ w₂ T w := by
  have hr := isRowGluing_of_isSphereSum h h₁ h₂
  have hgl : IsCollarGluing ((orientationOf Y₁).sum (orientationOf Y₂)) (orientationOf X)
      (fun b => (bif b then Sum.inr ∘ φ₂ else Sum.inl ∘ φ₁) ∘ rescale b) (Sum.elim e₁ e₂) := by
    have hl : ∀ q, Sum.inl q ∉ (Sum.inl ∘ φ₁) '' closedBall 0 1 ∪
        (Sum.inr ∘ φ₂ : E3 → Y₁.manifold.carrier ⊕ Y₂.manifold.carrier) '' closedBall 0 1 →
          q ∉ φ₁ '' closedBall 0 1 := fun q hq ⟨v, hv, hvq⟩ =>
      hq (Or.inl ⟨v, hv, congrArg Sum.inl hvq⟩)
    have hr : ∀ q, Sum.inr q ∉ (Sum.inl ∘ φ₁) '' closedBall 0 1 ∪
        (Sum.inr ∘ φ₂ : E3 → Y₁.manifold.carrier ⊕ Y₂.manifold.carrier) '' closedBall 0 1 →
          q ∉ φ₂ '' closedBall 0 1 := fun q hq ⟨v, hv, hvq⟩ =>
      hq (Or.inr ⟨v, hv, congrArg Sum.inr hvq⟩)
    refine isCollarGluing_rescale (φ := fun b => bif b then Sum.inr ∘ φ₂ else Sum.inl ∘ φ₁)
      ?_ ?_ ?_ ?_ ?_ ?_ h.turn ?_
    · rintro (_ | _) v
      exacts [isLocalDiffeomorphAt_inl_comp_iff.2 (h.chart₁.isLocalDiffeomorph v),
        isLocalDiffeomorphAt_inr_comp_iff.2 (h.chart₂.isLocalDiffeomorph v)]
    · rintro (_ | _)
      exacts [Sum.inl_injective.comp h.chart₁.injective, Sum.inr_injective.comp h.chart₂.injective]
    · rintro (_ | _)
      exacts [(Manifold.Orientation.preserves_inl_comp_iff _ _ _ _).2 (preserves_chart h.chart₁),
        (Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2 (preserves_chart h.chart₂)]
    · rw [disjoint_left]
      rintro _ ⟨v, -, rfl⟩ ⟨w, -, hw⟩
      exact Sum.inr_ne_inl hw
    · rintro (q | q) hq
      · have hq' := hl q hq
        exact ⟨isLocalDiffeomorphAt_comp_inl_iff.1 (h.exterior₁.isLocalDiffeomorphAt q hq'),
          (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
            ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (h.exterior₁.positive q hq'))⟩
      · have hq' := hr q hq
        exact ⟨isLocalDiffeomorphAt_comp_inr_iff.1 (h.exterior₂.isLocalDiffeomorphAt q hq'),
          (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
            ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (h.exterior₂.positive q hq'))⟩
    · refine eq_univ_of_forall fun z => ?_
      rcases h.cover.symm ▸ mem_univ z with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · refine ⟨Sum.inl q, ?_, rfl⟩
        rintro (⟨v, hv, hvq⟩ | ⟨v, hv, hvq⟩)
        exacts [hq ⟨v, hv, Sum.inl_injective hvq⟩, Sum.inr_ne_inl hvq]
      · refine ⟨Sum.inr q, ?_, rfl⟩
        rintro (⟨v, hv, hvq⟩ | ⟨v, hv, hvq⟩)
        exacts [Sum.inl_ne_inr hvq, hq ⟨v, hv, Sum.inr_injective hvq⟩]
    · rintro (q | q) hq (q' | q') hq' he
      · exact Or.inl (congrArg Sum.inl (h.injOn₁ (hl q hq) (hl q' hq') he))
      · obtain ⟨v, hv, rfl, rfl⟩ := exists_of_apply_eq h (hl q hq) (hr q' hq') he
        exact Or.inr ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨v, hv, rfl, rfl⟩ := exists_of_apply_eq h (hl q' hq') (hr q hq) he.symm
        exact Or.inr ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl (congrArg Sum.inr (h.injOn₂ (hr q hq) (hr q' hq') he))
  obtain ⟨σ, j, hij, hσ, hj⟩ := hgl.exists_isGluing
  have hj' : ∀ b, ∀ q ∉ inBalls (Y := pieces Y₁ Y₂) (fun b => b)
      (fun b => pieceChart φ₁ φ₂ b ∘ rescale b) (Iic (5 / 6)) b,
      pieceMap (j ∘ Sum.inl) (j ∘ Sum.inr) b q = pieceMap e₁ e₂ b q := by
    rintro (_ | _) q hq <;> rw [inBalls_id, setOf_norm_mem_Iic] at hq <;>
      refine hj _ fun hm => hq ?_
    · obtain ⟨_ | _, v, hv, hvq⟩ := mem_iUnion.1 hm
      exacts [⟨v, hv, Sum.inl_injective hvq⟩, (Sum.inr_ne_inl hvq).elim]
    · obtain ⟨_ | _, v, hv, hvq⟩ := mem_iUnion.1 hm
      exacts [(Sum.inl_ne_inr hvq).elim, ⟨v, hv, Sum.inr_injective hvq⟩]
  obtain ⟨T, w, T', w', hw, hw', hc, hF, hA⟩ := hr.isStraightGluing.exists_sum
    (fun h0 => ht (List.length_eq_zero_iff.1 h0)) hσ hj'
  have hc₁ := hc false
  have hc₂ := hc true
  simp only [Bool.false_xor, Bool.true_xor] at hc₁ hc₂
  have hK : ∀ b, inBalls (Y := pieces Y₁ Y₂) (fun b => b)
      (fun b => pieceChart φ₁ φ₂ b ∘ rescale b) (Iio 1) b =
        ((pieceChart φ₁ φ₂ b ∘ rescale b) ∘ σ) '' ball 0 1 := fun b => by
    rw [inBalls_id, setOf_norm_mem_Iio]
    exact image_congr fun v hv => congrArg (pieceChart φ₁ φ₂ b ∘ rescale b)
      (hσ v (by linarith [mem_ball_zero_iff.1 hv])).symm
  refine ⟨T false, w false, T true, w true, T', w', hw false, hw true, hw', _, _, j ∘ Sum.inl,
    j ∘ Sum.inr, hr.places, fun _ => viewVec, isGluing_of_sum hij, hc₁, hc₂, ?_, ?_, ?_⟩
  · refine hF.trans (iSup_bool_eq.trans (sup_comm _ _ |>.trans ?_))
    exact congrArg₂ (· ⊔ ·)
      (congrArg (fun K => outside (𝓡 3) (T false).figure K (j ∘ Sum.inl)) (hK false))
      (congrArg (fun K => outside (𝓡 3) (T true).figure K (j ∘ Sum.inr)) (hK true))
  · exact (congrArg (fun K => AgreeOutside K (j ∘ Sum.inl) (w false) w') (hK false)).mp (hA false)
  · exact (congrArg (fun K => AgreeOutside K (j ∘ Sum.inr) (w true) w') (hK true)).mp (hA true)

/-- **A sum of the proofs with a coupon in each ball is one along cones.** -/
theorem exists_isConeSum_of_coupons (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x) (ht : t ≠ [])
    {f : CouponColour (UnrolledWeightModule r) t []}
    {g : CouponColour (UnrolledWeightModule r) [] t}
    (h₁ : (RibbonPicture.ofGraph Y₁.graph).restrict (φ₁ '' closedBall 0 4) =
      (couponPicture ⟨t, [], f⟩).map φ₁)
    (h₂ : (RibbonPicture.ofGraph Y₂.graph).restrict (φ₂ '' closedBall 0 4) =
      (couponPicture ⟨[], t, g⟩).map φ₂) :
    ∃ T₁ w₁ T₂ w₂ T w, IsTripleOf Y₁ T₁ w₁ ∧ IsTripleOf Y₂ T₂ w₂ ∧ IsTripleOf X T w ∧
      IsConeSum (fun j => ((t.get j).1, !(t.get j).2)) T₁ w₁ T₂ w₂ T w :=
  exists_isConeSum { h with row := showsRowInCollar_of_bottom h.chart₁.injective h₁ } ht
    (isStraightInBall_of_bottom h₁) (isStraightInBall_of_top h₂)

end SphereSum

end Links5.SphereSum
