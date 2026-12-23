/-
The open one-holed torus times the circle: a non-compact 3-manifold with an essential torus.
-/
import Canon.Lemmas.Manifold3.LevelTorus
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The open one-holed torus times the circle

Let `Σ°` be the torus `Circle × Circle` without the closed square of the points `(u, v)` with
`Re u ≤ 0` and `Re v ≤ 0`, an open one-holed torus.  The product `Σ° × S¹` is a non-compact
3-manifold without boundary, the interior of the compact manifold of `Manifold3.HoledTorus`; it
has one end, over the hole, where the compact manifold has its boundary torus.

The vertical torus `{u = 1}` over a meridian of `Σ°` has a product neighbourhood, is a retract,
and is not parallel to the end: the set `{v = 1}` is compact, so a closed product region
`T² × [0, ∞)` that starts at the torus leaves it, and then the circle `v ↦ (1, v)` of the torus
would have been deformed, inside `Σ° × S¹`, to a circle whose `v`-coordinate misses the value
`1`.

* `isTopologicalManifold`, `boundary_eq_empty`, `not_compactSpace`: `Σ° × S¹` is a 3-manifold
  without boundary, and it is not compact.
* `exists_collar`: the vertical torus is the middle level of a product neighbourhood.
* `isLoopIncompressible_torus`: it satisfies the loop condition of incompressibility.
* `not_isBoundaryParallel_torus`: it is not boundary parallel.
* `not_exists_isClosedEmbedding`: it is not the start of a closed embedding of
  `T² × [0, ∞)`.
-/

open Topology

namespace Manifold3

namespace OpenHoledTorus

/-- The open one-holed torus: the torus `Circle × Circle` without the closed square of the
points `(u, v)` with `Re u ≤ 0` and `Re v ≤ 0`. -/
abbrev Surface : Type := {q : Circle × Circle // 0 < (q.1 : ℂ).re ∨ 0 < (q.2 : ℂ).re}

/-- The inclusion of `Σ° × S¹` into the 3-torus is an open embedding. -/
theorem isOpenEmbedding_inclusion :
    IsOpenEmbedding
      (Prod.map Subtype.val id : Surface × Circle → (Circle × Circle) × Circle) := by
  have hopen : IsOpen {q : Circle × Circle | 0 < (q.1 : ℂ).re ∨ 0 < (q.2 : ℂ).re} := by
    have h1 : Continuous fun q : Circle × Circle => (q.1 : ℂ).re := by fun_prop
    have h2 : Continuous fun q : Circle × Circle => (q.2 : ℂ).re := by fun_prop
    exact (isOpen_lt continuous_const h1).union (isOpen_lt continuous_const h2)
  exact hopen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id

/-- `Σ° × S¹` is a 3-manifold: it is an open subset of the 3-torus. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 (Surface × Circle) :=
  TopManifold.isTopologicalManifold_threeTorus.of_isOpenEmbedding isOpenEmbedding_inclusion

/-- `Σ° × S¹` has empty boundary. -/
theorem boundary_eq_empty : TopManifold.boundary 3 (Surface × Circle) = ∅ := by
  ext p
  have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) isOpenEmbedding_inclusion p
  rw [TopManifold.boundary_torus_prod_circle] at h
  simpa using h.symm

/-- `Σ° × S¹` is not compact: it is an open subset of the connected 3-torus that misses the
point `((-1, -1), 1)`. -/
theorem not_compactSpace : ¬ CompactSpace (Surface × Circle) := by
  intro h
  have hcircle : ConnectedSpace Circle :=
    Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hclopen : IsClopen (Set.range
      (Prod.map Subtype.val id : Surface × Circle → (Circle × Circle) × Circle)) :=
    ⟨(isCompact_range isOpenEmbedding_inclusion.continuous).isClosed,
      isOpenEmbedding_inclusion.isOpen_range⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · have hmem : Prod.map Subtype.val id
        (((⟨(1, 1), Or.inl (by simp)⟩ : Surface), (1 : Circle))) ∈ (∅ : Set _) :=
      h0 ▸ Set.mem_range_self _
    exact hmem
  · have hmem : (((Circle.exp Real.pi, Circle.exp Real.pi), 1) : (Circle × Circle) × Circle) ∈
        Set.range (Prod.map Subtype.val id : Surface × Circle → (Circle × Circle) × Circle) :=
      h1 ▸ Set.mem_univ _
    obtain ⟨p, hp⟩ := hmem
    have hp1 : (p.1 : Circle × Circle) = (Circle.exp Real.pi, Circle.exp Real.pi) :=
      congrArg Prod.fst hp
    have hre : ((Circle.exp Real.pi : Circle) : ℂ).re = -1 := by
      rw [Circle.coe_exp, Complex.exp_pi_mul_I]
      simp
    have hp2 := p.1.2
    rw [hp1] at hp2
    simp only [hre] at hp2
    rcases hp2 with h2 | h2 <;> linarith

/-- The map `(v, t) ↦ (exp (i arctan t), v)` of `Circle × ℝ` into the open one-holed torus, a
product neighbourhood of the meridian circle `u = 1`. -/
noncomputable def arc (p : Circle × ℝ) : Surface :=
  ⟨(Circle.exp (Real.arctan p.2), p.1), Or.inl (TorusSlice.re_circle_exp_arctan_pos p.2)⟩

/-- The map `arc` is an open embedding of `Circle × ℝ` into the open one-holed torus. -/
theorem isOpenEmbedding_arc : IsOpenEmbedding arc := by
  have hφ : IsOpenEmbedding fun t : ℝ => Circle.exp (Real.arctan t) :=
    TorusSlice.isOpenEmbedding_circle_exp_arctan
  have hopen : IsOpenMap fun p : Circle × ℝ => (Circle.exp (Real.arctan p.2), p.1) := by
    have h := (hφ.isOpenMap.prodMap (IsOpenMap.id (X := Circle))).comp
      (Homeomorph.prodComm Circle ℝ).isOpenMap
    have he : (fun p : Circle × ℝ => (Circle.exp (Real.arctan p.2), p.1)) =
        Prod.map (fun t : ℝ => Circle.exp (Real.arctan t)) id ∘ ⇑(Homeomorph.prodComm Circle ℝ) :=
      funext fun p => rfl
    rw [he]
    exact h
  have hcont : Continuous fun p : Circle × ℝ => (Circle.exp (Real.arctan p.2), p.1) := by
    have := hφ.continuous
    fun_prop
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hcont.subtype_mk _) ?_
    (hopen.subtype_mk _)
  intro p q hpq
  have h := congrArg Subtype.val hpq
  have h1 : Circle.exp (Real.arctan p.2) = Circle.exp (Real.arctan q.2) := congrArg Prod.fst h
  have h2 : p.1 = q.1 := congrArg Prod.snd h
  exact Prod.ext h2 (hφ.injective h1)

/-- The vertical torus `{u = 1}` of `Σ° × Circle` is the middle level of a product
neighbourhood: the map `((v, w), t) ↦ ((exp (i arctan t), v), w)` is an open embedding. -/
theorem exists_collar :
    ∃ c : (Circle × Circle) × ℝ → Surface × Circle, IsOpenEmbedding c ∧
      c '' {p | p.2 = 0} = {p : Surface × Circle | p.1.1.1 = 1} := by
  let e : (Circle × Circle) × ℝ ≃ₜ (Circle × ℝ) × Circle :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨Prod.map arc id ∘ e, (isOpenEmbedding_arc.prodMap IsOpenEmbedding.id).comp
    e.isOpenEmbedding, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q.2 = 0 := hq
    change Circle.exp (Real.arctan q.2) = 1
    rw [hq', Real.arctan_zero, Circle.exp_zero]
  · intro hp
    have hp' : p.1.1.1 = 1 := hp
    refine ⟨((p.1.1.2, p.2), 0), rfl, Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl⟩
    change Circle.exp (Real.arctan 0) = p.1.1.1
    rw [hp', Real.arctan_zero, Circle.exp_zero]

/-- The vertical torus `{u = 1}` is a retract of `Σ° × Circle`, by the map
`((u, v), w) ↦ ((1, v), w)`. -/
theorem isLoopContractible_torus : IsLoopContractible {p : Surface × Circle | p.1.1.1 = 1} :=
  Slice.isLoopContractible_of_retract
    (fun p => ⟨(⟨(1, p.1.1.2), Or.inl (by simp)⟩, p.2), rfl⟩)
    (Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      (by fun_prop)) _)
    fun s => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext s.2.symm rfl)) rfl)

/-- The vertical torus `{u = 1}` of `Σ° × Circle` is a torus, with coordinates `(v, w)`. -/
noncomputable def torusHomeomorph : {p : Surface × Circle | p.1.1.1 = 1} ≃ₜ Circle × Circle where
  toFun p := (p.1.1.1.2, p.1.2)
  invFun q := ⟨(⟨(1, q.1), Or.inl (by simp)⟩, q.2), rfl⟩
  left_inv p := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext p.2.symm rfl)) rfl)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      (by fun_prop)) _

/-- The vertical torus `{u = 1}` satisfies the loop condition in `Σ° × Circle`. -/
theorem isLoopIncompressible_torus : IsLoopIncompressible {p : Surface × Circle | p.1.1.1 = 1} :=
  isLoopContractible_torus.isLoopIncompressible_of_torus ⟨torusHomeomorph⟩

/-- The vertical torus `{u = 1}` of `Σ° × Circle` is not boundary parallel: there is no
boundary. -/
theorem not_isBoundaryParallel_torus :
    ¬ IsBoundaryParallel {p : Surface × Circle | p.1.1.1 = 1} := by
  intro h
  have h' : IsBoundaryParallelRel (TopManifold.boundary 3 (Surface × Circle))
      {p : Surface × Circle | p.1.1.1 = 1} := h
  rw [boundary_eq_empty] at h'
  exact absurd h' (Slice.not_isBoundaryParallelRel_empty
    ⟨(⟨(1, 1), Or.inl (by simp)⟩, 1), rfl⟩)

/-- The set `{v = 1}` of `Σ° × Circle` is compact: it is the torus over the circle `v = 1`,
which stays away from the hole. -/
theorem isCompact_setOf_eq_one : IsCompact {p : Surface × Circle | p.1.1.2 = 1} := by
  have hc : Continuous fun q : Circle × Circle =>
      ((⟨(q.1, 1), Or.inr (by simp)⟩ : Surface), q.2) :=
    Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (by fun_prop)
  have hr : Set.range (fun q : Circle × Circle =>
      ((⟨(q.1, 1), Or.inr (by simp)⟩ : Surface), q.2)) = {p : Surface × Circle | p.1.1.2 = 1} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      rfl
    · intro hp
      have hp' : p.1.1.2 = 1 := hp
      exact ⟨(p.1.1.1, p.2), Prod.ext (Subtype.ext (Prod.ext rfl hp'.symm)) rfl⟩
  rw [← hr]
  exact isCompact_range hc

/-- The vertical torus `{u = 1}` of `Σ° × Circle` is not parallel to the end: it is not the
start of a closed embedding of `T² × [0, ∞)`.  Such a region leaves the compact set `{v = 1}`
after some time `τ`; following the circle `v ↦ (1, v)` of the torus along the region up to time
`τ` would deform the identity of the circle to a map that misses the value `1`. -/
theorem not_exists_isClosedEmbedding :
    ¬ ∃ e : (Circle × Circle) × NNReal → Surface × Circle, IsClosedEmbedding e ∧
      e '' {p | p.2 = 0} = {p : Surface × Circle | p.1.1.1 = 1} := by
  rintro ⟨e, he, hT⟩
  have hc : Continuous e := he.continuous
  -- the region leaves the compact set `{v = 1}` after some time `τ`
  obtain ⟨τ, hτ⟩ : ∃ τ : NNReal, ∀ x : Circle × Circle, (e (x, τ)).1.1.2 ≠ 1 := by
    have hK : IsCompact (e ⁻¹' {p : Surface × Circle | p.1.1.2 = 1}) :=
      he.isCompact_preimage isCompact_setOf_eq_one
    obtain ⟨b, hb⟩ := (hK.image continuous_snd).bddAbove
    refine ⟨b + 1, fun x hx => ?_⟩
    have h1 : b + 1 ≤ b := hb ⟨(x, b + 1), hx, rfl⟩
    exact absurd h1 (not_le.2 (lt_add_one b))
  -- the first level of the region is the torus
  have he0 : IsEmbedding fun x : Circle × Circle => e (x, 0) :=
    he.isEmbedding.comp (isEmbedding_prodMkLeft (0 : NNReal))
  have hrange : Set.range (fun x : Circle × Circle => e (x, 0)) =
      {p : Surface × Circle | p.1.1.1 = 1} := by
    rw [← hT]
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), rfl, rfl⟩
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      have ht' : t = 0 := ht
      subst ht'
      exact ⟨x, rfl⟩
  -- the circle `v ↦ ((1, v), 1)` of the torus, in the coordinates of the region
  let s : Circle → Set.range (fun x : Circle × Circle => e (x, 0)) := fun v =>
    ⟨((⟨(1, v), Or.inl (by simp)⟩ : Surface), 1), by rw [hrange]; rfl⟩
  have hs : Continuous s :=
    Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      (by fun_prop)) _
  let x : C(Circle, Circle × Circle) :=
    ⟨fun v => he0.toHomeomorph.symm (s v), he0.toHomeomorph.symm.continuous.comp hs⟩
  have hx : ∀ v, e (x v, 0) = ((⟨(1, v), Or.inl (by simp)⟩ : Surface), 1) := fun v =>
    congrArg Subtype.val (he0.toHomeomorph.apply_symm_apply (s v))
  -- the circle at time `τ`, seen in the second coordinate of the torus factor
  let γ : C(Circle, Circle) :=
    ⟨fun v => (e (x v, τ)).1.1.2, by fun_prop⟩
  have hγ : ∀ v, γ v ≠ 1 := fun v => hτ (x v)
  -- the region gives a homotopy from the identity of the circle to `γ`
  let F : ContinuousMap.Homotopy (ContinuousMap.id Circle) γ :=
    { toFun := fun p => (e (x p.2, τ * Real.toNNReal (p.1 : ℝ))).1.1.2
      continuous_toFun := by fun_prop
      map_zero_left := fun v => by
        show (e (x v, τ * Real.toNNReal ((0 : unitInterval) : ℝ))).1.1.2 = v
        rw [Set.Icc.coe_zero, Real.toNNReal_zero, mul_zero, hx v]
      map_one_left := fun v => by
        show (e (x v, τ * Real.toNNReal ((1 : unitInterval) : ℝ))).1.1.2 = (e (x v, τ)).1.1.2
        rw [Set.Icc.coe_one, Real.toNNReal_one, mul_one] }
  obtain ⟨y, hy⟩ := Circle.nullhomotopic_of_forall_ne γ 1 hγ
  exact Circle.not_nullhomotopic_id ⟨y, (ContinuousMap.Homotopic.trans ⟨F⟩ hy)⟩

end OpenHoledTorus

end Manifold3
