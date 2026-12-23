/-
The order in which the half-edges at a vertex leave, and its constancy during an isotopy.
-/
import Canon.Lemmas.Manifold.Orientation.View
import Canon.Lemmas.Skein.SLnCut.FramingTurn
import Canon.Lemmas.Skein.SLnWeb.CounterclockwiseOrder
import Canon.Lemmas.Skein.SLnWeb.CyclicOrder
import Canon.Skein.Algebra

/-!
# The order in which half-edges leave

Over an oriented surface the half-edges at a vertex of a web of the library leave in a cyclic order:
counterclockwise, seen from the tip of the framing.  This order is unique, and an isotopy of webs
keeps it.

## Main definitions

* `Skein.AreViews o e V`: the maps `V p` show the tangent spaces at the vertices as they are seen
  from the tips of the framings.
* `Skein.IsCounterclockwise o e τ`: the half-edges leave counterclockwise in the cyclic order `τ`.
* `Skein.LeaveInOrder o e x y z`: three half-edges leave in this order.

## Main results

* `Skein.IsWebParam.exists_isCounterclockwise`, `Skein.IsWebParam.isCounterclockwise_unique`: the
  half-edges of a web of the library leave counterclockwise in exactly one cyclic order.
* `Skein.endFrame_proj_eq_iff`: half-edges stay together in a family of loose webs.
* `Skein.IsCounterclockwise.of_family`: half-edges keep their cyclic order in a family of webs of
  the library.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The maps `V p` show the tangent spaces at the vertices of the edges `e` as they are seen from
the tips of the framings. -/
def AreViews (o : Manifold.Orientation I S)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (V : S × ℝ → (E × ℝ) →L[ℝ] ℂ) :
    Prop :=
  ∀ x, (endFrame e x).proj.1 ∈ I.interior S →
    (thickenedOrientation o).IsView (endFrame e x) (V (endFrame e x).proj)

/-- The half-edges at the vertices of the edges `e` leave counterclockwise in the cyclic order `τ`,
seen from the tips of the framings. -/
def IsCounterclockwise (o : Manifold.Orientation I S)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (τ : Equiv.Perm (Fin nE × Bool)) :
    Prop :=
  IsCyclicOrder e τ ∧ ∃ V, AreViews o e V ∧ HasCyclicOrder e V τ

/-- The half-edge `y` leaves to the left of the half-edge `x` at the same vertex, seen from the tip
of the framing. -/
def IsLeftOf (o : Manifold.Orientation I S)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (y x : Fin nE × Bool) : Prop :=
  (thickenedOrientation o).IsPositiveBasis (x := (endFrame e x).proj)
    ![endVelocity e x, endVelocity e y, endFraming e x]

/-- The half-edges `x`, `y` and `z` at one vertex leave counterclockwise in this order: two of the
angles from `x` to `y`, from `y` to `z` and from `z` to `x` are less than a half turn. -/
def LeaveInOrder (o : Manifold.Orientation I S)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (x y z : Fin nE × Bool) : Prop :=
  IsLeftOf o e y x ∧ IsLeftOf o e z y ∨ IsLeftOf o e z y ∧ IsLeftOf o e x z ∨
    IsLeftOf o e x z ∧ IsLeftOf o e y x

variable {o : Manifold.Orientation I S} {V : S × ℝ → (E × ℝ) →L[ℝ] ℂ}

/-- The view of a tangent space is the whole plane, and the framing is seen as a point. -/
theorem AreViews.surjective (hV : AreViews o e V) (x : Fin nE × Bool)
    (hx : (endFrame e x).proj.1 ∈ I.interior S) :
    Function.Surjective (V (endFrame e x).proj) ∧ V (endFrame e x).proj (endFraming e x) = 0 :=
  ⟨(hV x hx).surjective, (hV x hx).choose_spec.choose_spec.2.2.2⟩

/-- The vertices of a loose web can be seen from the tips of the framings. -/
theorem IsLooseWebParam.exists_areViews (hE : Module.finrank ℝ E = 2) (h : IsLooseWebParam n c e)
    (o : Manifold.Orientation I S) : ∃ V, AreViews o e V := by
  have hV : ∀ p : S × ℝ, ∃ V : (E × ℝ) →L[ℝ] ℂ, p.1 ∈ I.interior S → ∀ x,
      (hx : (endFrame e x).proj = p) → (thickenedOrientation o).IsView (endFrame e x) V := by
    intro p
    by_cases hp : p.1 ∈ I.interior S ∧ ∃ x, (endFrame e x).proj = p
    · obtain ⟨hp, x, rfl⟩ := hp
      have hx : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
      obtain ⟨V, hV⟩ := (thickenedOrientation o).exists_isView (P := endFrame e x)
        (by rw [Module.finrank_prod, hE, Module.finrank_self])
        (((h.2.1 x.1).1.2.2 _ hx).ne_zero 1)
      refine ⟨V, fun _ y hy => ?_⟩
      rw [((h.2.2.2.2.2.2.2 x hp).2 y hy).2]
      exact hV
    · exact ⟨0, fun hp' x hx => absurd ⟨hp', x, hx⟩ hp⟩
  choose V hV using hV
  exact ⟨V, fun x hx => hV _ hx x rfl⟩

/-- Half-edges at a vertex are seen at different angles. -/
theorem IsWebParam.endAngle_ne_of_areViews (hE : Module.finrank ℝ E = 2) (h : IsWebParam n c e)
    (hV : AreViews o e V) {x y : Fin nE × Bool} (hxy : (endFrame e y).proj = (endFrame e x).proj)
    (hyx : y ≠ x) :
    V (endFrame e x).proj (endVelocity e x) ≠ 0 ∧ endAngle e V y ≠ endAngle e V x := by
  have hx := (isWebParam_iff_isLooseWebParam.1 h).1.mem_interior hxy hyx
  have h1 := h.endAngle_ne hE hx (hV.surjective x hx).1 (hV.surjective x hx).2
  exact ⟨h1.1, h1.2 y hxy hyx⟩

/-- **The order of half-edges through the sides on which they leave.** -/
theorem IsWebParam.sbtw_endAngle_iff (hE : Module.finrank ℝ E = 2) (h : IsWebParam n c e)
    (hV : AreViews o e V) {x y z : Fin nE × Bool} (hy : (endFrame e y).proj = (endFrame e x).proj)
    (hz : (endFrame e z).proj = (endFrame e x).proj) (hxy : y ≠ x) (hyz : z ≠ y) (hzx : x ≠ z) :
    sbtw (endAngle e V x) (endAngle e V y) (endAngle e V z) ↔ LeaveInOrder o e x y z := by
  have hleft : ∀ {a b}, (endFrame e b).proj = (endFrame e a).proj → b ≠ a → (IsLeftOf o e b a ↔
      0 < (conj (V (endFrame e a).proj (endVelocity e a)) *
        V (endFrame e b).proj (endVelocity e b)).im) := fun {a b} hab hba => by
    rw [hab]
    exact (hV a ((isWebParam_iff_isLooseWebParam.1 h).1.mem_interior hab hba)).isPositiveBasis_iff
      (endVelocity e a) (endVelocity e b)
  have hzy := hz.trans hy.symm
  obtain ⟨h1, h1'⟩ := h.endAngle_ne_of_areViews hE hV hy hxy
  obtain ⟨h2, h2'⟩ := h.endAngle_ne_of_areViews hE hV hzy hyz
  obtain ⟨h3, h3'⟩ := h.endAngle_ne_of_areViews hE hV hz.symm hzx
  rw [LeaveInOrder, hleft hy hxy, hleft hzy hyz, hleft hz.symm hzx]
  exact sbtw_arg_iff h1 h2 h3 h1' h2' h3'

/-- Three half-edges at a vertex leave in one order or in the reversed one. -/
theorem IsWebParam.not_leaveInOrder_iff (hE : Module.finrank ℝ E = 2) (h : IsWebParam n c e)
    {x y z : Fin nE × Bool} (hy : (endFrame e y).proj = (endFrame e x).proj)
    (hz : (endFrame e z).proj = (endFrame e x).proj) (hxy : y ≠ x) (hyz : z ≠ y) (hzx : x ≠ z) :
    ¬ LeaveInOrder o e x y z ↔ LeaveInOrder o e z y x := by
  obtain ⟨V, hV⟩ := (isWebParam_iff_isLooseWebParam.1 h).1.exists_areViews hE o
  have hzy := hz.trans hy.symm
  rw [← h.sbtw_endAngle_iff hE hV hy hz hxy hyz hzx,
    ← h.sbtw_endAngle_iff hE hV hzy.symm hz.symm hyz.symm hxy.symm hzx.symm]
  exact not_sbtw_iff (h.endAngle_ne_of_areViews hE hV hy hxy).2
    (h.endAngle_ne_of_areViews hE hV hzy hyz).2 (h.endAngle_ne_of_areViews hE hV hz.symm hzx).2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A half-edge that is not alone at its vertex is followed by another one. -/
theorem IsCyclicOrder.apply_ne {τ : Equiv.Perm (Fin nE × Bool)} (hτ : IsCyclicOrder e τ)
    {x y : Fin nE × Bool} (hxy : (endFrame e y).proj = (endFrame e x).proj) (hyx : y ≠ x) :
    τ x ≠ x := fun hx => hyx (by
  obtain ⟨i, hi⟩ := (hτ x y).2 hxy.symm
  rw [← hi]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx i)

/-- The cyclic order in which half-edges leave, through triples of half-edges. -/
theorem IsWebParam.isCounterclockwise_iff (hE : Module.finrank ℝ E = 2) (h : IsWebParam n c e)
    {τ : Equiv.Perm (Fin nE × Bool)} (hτ : IsCyclicOrder e τ) :
    IsCounterclockwise o e τ ↔ ∀ x y, (endFrame e y).proj = (endFrame e x).proj → y ≠ x →
      y ≠ τ x → LeaveInOrder o e x (τ x) y := by
  have hl := (isWebParam_iff_isLooseWebParam.1 h).1
  refine ⟨fun ⟨_, V, hV, h1⟩ x y hxy hyx hyτ => ?_, fun h1 => ?_⟩
  · exact (h.sbtw_endAngle_iff hE hV (hτ.endFrame_apply x) hxy (hτ.apply_ne hxy hyx) hyτ hyx.symm).1
      (h1 x y (hl.mem_interior hxy hyx) hxy hyx hyτ)
  · obtain ⟨V, hV⟩ := hl.exists_areViews hE o
    exact ⟨hτ, V, hV, fun x y _ hxy hyx hyτ => (h.sbtw_endAngle_iff hE hV (hτ.endFrame_apply x) hxy
      (hτ.apply_ne hxy hyx) hyτ hyx.symm).2 (h1 x y hxy hyx hyτ)⟩

/-- The half-edges of a web of the library leave counterclockwise in some cyclic order. -/
theorem IsWebParam.exists_isCounterclockwise (hE : Module.finrank ℝ E = 2) (h : IsWebParam n c e)
    (o : Manifold.Orientation I S) : ∃ τ, IsCounterclockwise o e τ := by
  obtain ⟨V, hV⟩ := (isWebParam_iff_isLooseWebParam.1 h).1.exists_areViews hE o
  obtain ⟨τ, hτ, h1⟩ := h.exists_cyclicOrder hE hV.surjective
  exact ⟨τ, hτ, V, hV, h1⟩

/-- The half-edges of a web of the library leave counterclockwise in only one cyclic order. -/
theorem IsWebParam.isCounterclockwise_unique (hE : Module.finrank ℝ E = 2) (h : IsWebParam n c e)
    {τ τ' : Equiv.Perm (Fin nE × Bool)} (hτ : IsCounterclockwise o e τ)
    (hτ' : IsCounterclockwise o e τ') : τ = τ' := by
  have h3 := (h.isCounterclockwise_iff hE hτ.1).1 hτ
  have h3' := (h.isCounterclockwise_iff hE hτ'.1).1 hτ'
  ext1 x
  by_contra hne
  have h1 := hτ.1.endFrame_apply x
  have h2 := hτ'.1.endFrame_apply x
  have hx : τ x ≠ x := fun hx => hτ.1.apply_ne h2 (fun h3 => hne (hx.trans h3.symm)) hx
  have hx' : τ' x ≠ x := hτ'.1.apply_ne h1 hx
  refine (h.not_leaveInOrder_iff hE h1 h2 hx (Ne.symm hne) hx'.symm).2 ?_
    (h3 x _ h2 hx' (Ne.symm hne))
  rcases h3' x _ h1 hx hne with h4 | h4 | h4
  exacts [.inr (.inr h4), .inl h4, .inr (.inl h4)]

section Family

variable {e : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [FiniteDimensional ℝ E] in
/-- The ends of a continuous family of edges move continuously, with their framings. -/
theorem continuous_endFrame (he : ∀ j, ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2)
      (univ ×ˢ Icc 0 1)) (x : Fin nE × Bool) : Continuous fun u => endFrame (e u) x := by
  have hx : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
  exact continuousOn_univ.1 ((he x.1).comp (f := fun u : ℝ => (u, endTime x.2))
    (continuous_id.prodMk continuous_const).continuousOn fun u _ => ⟨trivial, hx⟩)

omit [FiniteDimensional ℝ E] in
/-- The velocities at the ends of a smooth family of edges are continuous. -/
theorem continuous_endVelocity (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1)) (x : Fin nE × Bool) :
    Continuous fun u => (⟨(endFrame (e u) x).proj, endVelocity (e u) x⟩ :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) := by
  have hx : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
  exact continuousOn_univ.1 ((continuousOn_curveVelocity_family (F := fun u => e u x.1)
    (uniqueDiffOn_Icc zero_lt_one) (he x.1)).comp (f := fun u : ℝ => (u, endTime x.2))
      (continuous_id.prodMk continuous_const).continuousOn fun u _ => ⟨trivial, hx⟩)

/-- A half-edge that leaves to the left of another one does so at all times nearby. -/
theorem IsLeftOf.eventually
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧ ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    {s : Set ℝ} {x y : Fin nE × Bool}
    (hxy : ∀ u ∈ s, (endFrame (e u) y).proj = (endFrame (e u) x).proj) {u : ℝ} (hu : u ∈ s)
    (h : IsLeftOf o (e u) y x) : ∀ᶠ u in 𝓝[s] u, IsLeftOf o (e u) y x := by
  have hF := continuous_endFrame fun j => (he j).2
  have hv := continuous_endVelocity fun j => (he j).1
  refine Manifold.Orientation.IsPositiveBasis.eventually (p := fun u => (endFrame (e u) x).proj)
    (v := fun u => ![endVelocity (e u) x, endVelocity (e u) y, endFraming (e u) x])
    ((FiberBundle.continuous_proj (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)))).comp
      (hF x)).continuousWithinAt (fun i => ?_) h
  fin_cases i
  · exact (hv x).continuousWithinAt
  · have h1 : ∀ u ∈ s, (⟨(endFrame (e u) x).proj, endVelocity (e u) y⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) = ⟨(endFrame (e u) y).proj, endVelocity (e u) y⟩ :=
      fun u hu => congrArg (fun p => (⟨p, endVelocity (e u) y⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) (hxy u hu).symm
    exact (hv y).continuousWithinAt.congr h1 (h1 u hu)
  · exact (hF x).continuousWithinAt

/-- Half-edges that leave in an order do so at all times nearby. -/
theorem LeaveInOrder.eventually
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧ ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    {s : Set ℝ} {x y z : Fin nE × Bool}
    (hy : ∀ u ∈ s, (endFrame (e u) y).proj = (endFrame (e u) x).proj)
    (hz : ∀ u ∈ s, (endFrame (e u) z).proj = (endFrame (e u) x).proj) {u : ℝ} (hu : u ∈ s)
    (h : LeaveInOrder o (e u) x y z) : ∀ᶠ u in 𝓝[s] u, LeaveInOrder o (e u) x y z := by
  have hzy := fun u hu => (hz u hu).trans (hy u hu).symm
  have hxz := fun u hu => (hz u hu).symm
  rcases h with h | h | h
  · filter_upwards [h.1.eventually he hy hu, h.2.eventually he hzy hu] with u h1 h2
      using .inl ⟨h1, h2⟩
  · filter_upwards [h.1.eventually he hzy hu, h.2.eventually he hxz hu] with u h1 h2
      using .inr (.inl ⟨h1, h2⟩)
  · filter_upwards [h.1.eventually he hxz hu, h.2.eventually he hy hu] with u h1 h2
      using .inr (.inr ⟨h1, h2⟩)

/-- A property of the times from `0` to `1` that persists nearby, like its negation, holds always or
never. -/
theorem iff_of_isClopen {q : ℝ → Prop} (h : IsClopen {u : Icc (0 : ℝ) 1 | q u}) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : q u ↔ q 0 := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hmem : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), q t ↔ ⟨t, ht⟩ ∈ {u : Icc (0 : ℝ) 1 | q u} :=
    fun t ht => Iff.rfl
  rw [hmem u hu, hmem 0 (left_mem_Icc.2 zero_le_one)]
  rcases isClopen_iff.1 h with h | h <;> simp [h]

variable [T2Space S] {c : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [FiniteDimensional ℝ E] in
/-- **Half-edges stay together.** In a continuous family of loose webs the half-edges at a vertex
are always the same. -/
theorem endFrame_proj_eq_iff
    (he : ∀ j, ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsLooseWebParam n (c u) (e u)) {x y : Fin nE × Bool} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : (endFrame (e u) y).proj = (endFrame (e u) x).proj ↔
      (endFrame (e 0) y).proj = (endFrame (e 0) x).proj := by
  rcases eq_or_ne y x with rfl | hyx
  · simp
  have hp : ∀ x, Continuous fun u : Icc (0 : ℝ) 1 => (endFrame (e u) x).proj := fun x =>
    ((FiberBundle.continuous_proj (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)))).comp
      (continuous_endFrame he x)).comp continuous_subtype_val
  refine iff_of_isClopen (q := fun u => (endFrame (e u) y).proj = (endFrame (e u) x).proj)
    ⟨isClosed_eq (hp y) (hp x), isOpen_iff_mem_nhds.2 fun v hv => ?_⟩ hu
  have hint := (h v v.2).mem_interior hv hyx
  -- half-edges at other points stay away, and the number of half-edges at the vertex is the same
  have hev : ∀ᶠ u : Icc (0 : ℝ) 1 in 𝓝 v, (endFrame (e u) x).proj.1 ∈ I.interior S :=
    (continuous_fst.comp (hp x)).continuousAt.eventually
      ((I.isOpen_interior (M := S) (n := ∞) (by simp)).mem_nhds hint)
  have hne : ∀ᶠ u : Icc (0 : ℝ) 1 in 𝓝 v, ∀ z,
      (endFrame (e v) z).proj ≠ (endFrame (e v) x).proj →
        (endFrame (e u) z).proj ≠ (endFrame (e u) x).proj :=
    Filter.eventually_all.2 fun z => by
      by_cases hz : (endFrame (e v) z).proj = (endFrame (e v) x).proj
      · exact .of_forall fun u hu => absurd hz hu
      · exact ((isOpen_ne_fun (hp z) (hp x)).eventually_mem hz).mono fun u hu _ => hu
  filter_upwards [hev, hne] with u h1 h2
  exact (eq_of_subset_of_ncard_le
    (s := {z | (endFrame (e u) z).proj = (endFrame (e u) x).proj})
    (t := {z | (endFrame (e v) z).proj = (endFrame (e v) x).proj})
    (fun z hz => by_contra fun hn => h2 z hn hz)
    (((h v v.2).2.2.2.2.2.2.2 x hint).1.trans ((h u u.2).2.2.2.2.2.2.2 x h1).1.symm).le
    (toFinite _)).superset (show y ∈ _ from hv)

/-- **The order of the half-edges at a vertex is kept** in a family of webs of the library. -/
theorem leaveInOrder_iff_of_family (hE : Module.finrank ℝ E = 2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧ ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u)) {x y z : Fin nE × Bool}
    (hy : (endFrame (e 0) y).proj = (endFrame (e 0) x).proj)
    (hz : (endFrame (e 0) z).proj = (endFrame (e 0) x).proj)
    (hxy : y ≠ x) (hyz : z ≠ y) (hzx : x ≠ z) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    LeaveInOrder o (e u) x y z ↔ LeaveInOrder o (e 0) x y z := by
  have hend : ∀ {x y}, (endFrame (e 0) y).proj = (endFrame (e 0) x).proj →
      ∀ u ∈ Icc (0 : ℝ) 1, (endFrame (e u) y).proj = (endFrame (e u) x).proj := fun hxy u hu =>
    (endFrame_proj_eq_iff (fun j => (he j).2)
      (fun u hu => (isWebParam_iff_isLooseWebParam.1 (h u hu)).1) hu).2 hxy
  have hopen : ∀ {x y z}, (endFrame (e 0) y).proj = (endFrame (e 0) x).proj →
      (endFrame (e 0) z).proj = (endFrame (e 0) x).proj →
      IsOpen {u : Icc (0 : ℝ) 1 | LeaveInOrder o (e u) x y z} := fun hy hz =>
    isOpen_iff_mem_nhds.2 fun u hu => (tendsto_nhdsWithin_iff.2
      ⟨continuous_subtype_val.continuousAt, .of_forall Subtype.prop⟩).eventually
        (LeaveInOrder.eventually he (hend hy) (hend hz) u.2 hu)
  have hcompl : {u : Icc (0 : ℝ) 1 | LeaveInOrder o (e u) x y z}ᶜ =
      {u : Icc (0 : ℝ) 1 | LeaveInOrder o (e u) z y x} := by
    ext u
    exact (h u u.2).not_leaveInOrder_iff hE (hend hy u u.2) (hend hz u u.2) hxy hyz hzx
  exact iff_of_isClopen (q := fun u => LeaveInOrder o (e u) x y z)
    ⟨isOpen_compl_iff.1 (hcompl ▸ hopen (hy.trans hz.symm) hz.symm), hopen hy hz⟩ hu

/-- **The cyclic order of the half-edges is kept** in a family of webs of the library. -/
theorem IsCounterclockwise.of_family (hE : Module.finrank ℝ E = 2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧ ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u)) {τ : Equiv.Perm (Fin nE × Bool)}
    (hτ : IsCounterclockwise o (e 0) τ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsCounterclockwise o (e u) τ := by
  have hend := fun {x y} => endFrame_proj_eq_iff (x := x) (y := y) (fun j => (he j).2)
    (fun u hu => (isWebParam_iff_isLooseWebParam.1 (h u hu)).1) hu
  have hu' : IsCyclicOrder (e u) τ := fun x y => (hτ.1 x y).trans hend.symm
  have h0 := h 0 (left_mem_Icc.2 zero_le_one)
  refine ((h u hu).isCounterclockwise_iff hE hu').2 fun x y hxy hyx hyτ => ?_
  rw [hend] at hxy
  exact (leaveInOrder_iff_of_family hE he h (hτ.1.endFrame_apply x) hxy (hτ.1.apply_ne hxy hyx) hyτ
    hyx.symm hu).2 ((h0.isCounterclockwise_iff hE hτ.1).1 hτ x y hxy hyx hyτ)

end Family

end Skein

end
