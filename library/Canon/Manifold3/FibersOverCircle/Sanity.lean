import Canon.Manifold3.FibersOverCircle
import Canon.Topology.FibersOverCircle.Sanity
import Canon.Surface.ChiMinus.Sanity
import Canon.Lemmas.CircleFibration.CompactTotalSpace
import Canon.Lemmas.CircleFibration.Components
import Canon.Lemmas.CircleFibration.FibreDimension
import Canon.Lemmas.CircleFibration.Unwrapping
import Canon.Lemmas.CircleFibration.FibreType
import Canon.Lemmas.CircleFibration.Smooth
import Canon.Lemmas.CircleFibration.SurfaceFibre
import Canon.Lemmas.CircleFibration.SmoothFibred
import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.CircleFibration.NormLowerBound
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.CircleFibration.HorizontalClass
import Canon.Lemmas.CircleFibration.SmoothTorus
import Canon.Lemmas.CircleFibration.ThreeTorus

/-!
# Tests for fibrations of 3-manifolds over the circle

Tests for `Manifold3.FibersOverCircle`, the fibrations over the circle whose fibres are compact
orientable surfaces.

* Link with `Topology.FibersOverCircle`, the notion without a condition on the fibres: a class
  that fibres with surface fibres fibres; the converse fails on the real line, on the open
  annulus `S¹ × ℝ`, on the circle and on the torus `S¹ × S¹`.
* Equivalent wordings: it is enough that one fibre is a surface; with an abstract surface `F` as
  the fibre; in terms of the homotopy class of maps to the circle that the class determines.
* Properties: the total space is compact and three-dimensional at every point with a Euclidean
  neighbourhood, all fibres have the same complexity `χ₋`, which
  bounds the Thurston norm of the class, and as many components as the class is divisible; the
  notion does not depend on the base point, is
  invariant under homeomorphisms and under `φ ↦ φ⁻¹`, and a fibred class on a compact connected
  manifold is not trivial.
* Examples: the products `S¹ × F` with `F` a compact orientable surface, with the class of the
  projection and its nonzero multiples (whose fibres are disconnected): `S¹ × S²`, the solid
  torus, the three-torus, `S¹ × Σ_g`; every mapping torus of a homeomorphism of a surface, for
  instance of a Dehn twist of the torus, and of a reflection of the torus, which reverses the
  orientation: the total space is not asked to be orientable.
* Non-examples: the trivial class on a compact space, every class on the three-sphere and on the
  closed three-ball, and the spaces named above, whose fibres are not surfaces.
* The class matters: on `S¹ × P`, with `P` a pair of pants, the class of the projection fibres,
  and the class that counts the turns around one hole of `P`, which is not trivial, does not.
* Classification on `S¹ × S²` and on the solid torus: a class fibres exactly when it is not
  trivial.
* Agreement with `Topology.FibersOverCircle` on `S¹ × S²` and on the solid torus, for every
  class.
* Classification on the three-torus: a class fibres exactly when it is not trivial, and the two
  notions agree there as well.
* Smooth fibrations: the class of a smooth fibre bundle over the circle of a compact oriented
  smooth 3-manifold, possibly with boundary, fibres; that the fibres are compact orientable
  surfaces is proved there, not assumed.
* On 3-manifolds: the complexity of the fibre is the Thurston norm of the class, and the kernel
  of a fibred class has a free abelian abelianisation of finite rank.
* The infinite cyclic covering that belongs to a fibred class has finitely generated first
  cohomology; this is what fails for the class on `S¹ × P` above.
* A smooth fibre bundle over the circle on the three-torus, charted over the half-space, to
  which the statement on smooth fibrations applies, with a class that is not trivial.
-/

namespace Manifold3

open Bundle Topology

universe u

variable {N : Type u} [TopologicalSpace N] {x₀ : N}

/-! ### The link with fibrations of spaces, and equivalent wordings -/

/-- Forgetting that the fibres are surfaces: a class that fibres over the circle with compact
surfaces as fibres fibres over the circle in the sense of `Topology.FibersOverCircle`. -/
theorem FibersOverCircle.fibersOverCircle {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : FibersOverCircle φ) : Topology.FibersOverCircle φ := by
  obtain ⟨f, hf, -, hφ⟩ := h
  exact ⟨f, hf, hφ⟩

/-- Link with `Surface.HasChiMinus`: the fibres are asked to be exactly the spaces that have some
complexity `χ₋`; which number it is plays no part. -/
theorem fibersOverCircle_iff_fibres_hasChiMinus (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    FibersOverCircle φ ↔ ∃ f : C(N, Circle),
      (∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) ∧
        (∀ b : Circle, ∃ c : ℕ, Surface.HasChiMinus ↥(f ⁻¹' {b}) c) ∧
          ∀ γ : FundamentalGroup N x₀,
            Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ :=
  fibersOverCircle_iff_forall_hasChiMinus

/-- It is enough that the fibre through the base point is a compact orientable surface: the
fibres of a locally trivial map to the circle are all homeomorphic. -/
theorem fibersOverCircle_iff_exists_base_fibre (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    FibersOverCircle φ ↔ ∃ f : C(N, Circle),
      (∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) ∧
        (∃ c : ℕ, Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c) ∧
          ∀ γ : FundamentalGroup N x₀,
            Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ := by
  rw [fibersOverCircle_iff_forall_hasChiMinus]
  constructor
  · rintro ⟨f, hf, hsurf, hφ⟩
    exact ⟨f, hf, hsurf (f x₀), hφ⟩
  · rintro ⟨f, hf, ⟨c, hc⟩, hφ⟩
    refine ⟨f, hf, fun b => ?_, hφ⟩
    obtain ⟨g⟩ := Trivialization.nonempty_homeomorph_fiber hf (f x₀) b
    exact ⟨c, hc.of_homeomorph g⟩

/-- The usual wording, with an abstract fibre: `(N, φ)` fibers over the circle exactly when some
map `f : N → S¹` inducing `φ` is locally trivial with fibre one compact orientable surface `F`
over the whole circle. -/
theorem fibersOverCircle_iff_exists_fiber (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    FibersOverCircle φ ↔ ∃ (F : Type u) (_ : TopologicalSpace F) (c : ℕ) (f : C(N, Circle)),
      Surface.HasChiMinus F c ∧ (∀ b : Circle, ∃ e : Trivialization F f, b ∈ e.baseSet) ∧
        ∀ γ : FundamentalGroup N x₀,
          Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ := by
  rw [fibersOverCircle_iff_forall_hasChiMinus]
  constructor
  · rintro ⟨f, hf, hsurf, hφ⟩
    obtain ⟨c, hc⟩ := hsurf 1
    refine ⟨f ⁻¹' {1}, inferInstance, c, f, hc, fun b => ?_, hφ⟩
    obtain ⟨e, he⟩ := hf b
    obtain ⟨g⟩ := Trivialization.nonempty_homeomorph_fiber hf b 1
    exact ⟨e.transFiberHomeomorph g, he⟩
  · rintro ⟨F, _, c, f, hF, hf, hφ⟩
    refine ⟨f, fun b => ?_, fun b => ?_, hφ⟩
    · obtain ⟨e, he⟩ := hf b
      obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
      exact ⟨e', he' ▸ he⟩
    · obtain ⟨e, he⟩ := hf b
      exact ⟨c, hF.of_homeomorph (e.preimageSingletonHomeomorph he).symm⟩

/-- A map realising a fibred class is a bundle projection in the usual sense, surjective and
open, and all its fibres are compact orientable surfaces of one and the same complexity. -/
theorem FibersOverCircle.exists_surjective_isOpenMap
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : FibersOverCircle φ) :
    ∃ (f : C(N, Circle)) (c : ℕ), Function.Surjective f ∧ IsOpenMap f ∧
      (∀ b : Circle, Surface.HasChiMinus ↥(f ⁻¹' {b}) c) ∧
        ∀ γ : FundamentalGroup N x₀,
          Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ := by
  obtain ⟨f, hf, hsurf, hφ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 h
  obtain ⟨c, hc⟩ := hsurf (f x₀)
  refine ⟨f, c, fun b => ?_, ?_, fun b => ?_, hφ⟩
  · obtain ⟨g⟩ := Trivialization.nonempty_homeomorph_fiber hf (f x₀) b
    exact ⟨(g ⟨x₀, rfl⟩ : N), (g ⟨x₀, rfl⟩).2⟩
  · refine IsOpenMap.of_nhds_le fun x => ?_
    obtain ⟨e, he⟩ := hf (f x)
    exact (e.map_proj_nhds (e.mem_source.2 he)).ge
  · obtain ⟨g⟩ := Trivialization.nonempty_homeomorph_fiber hf (f x₀) b
    exact hc.of_homeomorph g

/-- The second wording of the source: on a path-connected, locally path-connected space,
`(N, φ)` fibers over the circle exactly when the homotopy class of maps `N → S¹` determined by
`φ` contains a bundle projection with compact orientable surfaces as fibres.  Here the class `φ`
is given by a representative `g`. -/
theorem fibersOverCircle_iff_exists_homotopic [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    (g : C(N, Circle)) :
    FibersOverCircle ((Circle.windingNumber (g x₀)).comp (FundamentalGroup.map g x₀)) ↔
      ∃ f : C(N, Circle), f.Homotopic g ∧
        (∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) ∧
          ∀ b : Circle, ∃ c : ℕ, Surface.HasChiMinus ↥(f ⁻¹' {b}) c := by
  rw [fibersOverCircle_iff_forall_hasChiMinus]
  constructor
  · rintro ⟨f, hf, hsurf, hφ⟩
    refine ⟨f, Circle.homotopic_of_fundamentalGroupEquiv_map_eq f g x₀ fun γ => ?_, hf, hsurf⟩
    rw [← Circle.windingNumber_eq_fundamentalGroupEquiv,
      ← Circle.windingNumber_eq_fundamentalGroupEquiv]
    exact hφ γ
  · rintro ⟨f, hfg, hf, hsurf⟩
    exact ⟨f, hf, hsurf, fun γ => windingNumber_map_eq_of_homotopic hfg γ⟩

/-! ### Properties -/

/-- A space that fibres over the circle with compact surfaces as fibres is compact. -/
theorem FibersOverCircle.compactSpace {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : FibersOverCircle φ) : CompactSpace N := by
  obtain ⟨f, hf, hsurf, -⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 h
  exact Trivialization.compactSpace_of_forall_exists_mem_baseSet hf fun b =>
    (hsurf b).choose_spec.compactSpace

/-- On a path-connected and locally path-connected space, such as a connected manifold, a
class that fibres is not trivial. -/
theorem FibersOverCircle.ne_one [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : FibersOverCircle φ) : φ ≠ 1 :=
  have := h.compactSpace
  h.fibersOverCircle.ne_one

/-- **A space that fibres is three-dimensional.**  If a point of a space that fibres over the
circle with compact surfaces as fibres has a neighbourhood homeomorphic to an open subset of
`ℝ^d`, then `d = 3`: near the point the space is the product of an arc and a surface. -/
theorem FibersOverCircle.eq_three_of_chart {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : FibersOverCircle φ) {d : ℕ} (ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    {x : N} (hx : x ∈ ψ.source) : d = 3 := by
  obtain ⟨f, hf, hsurf, -⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 h
  obtain ⟨c, hc⟩ := hsurf (f x)
  exact Topology.CircleBundle.eq_three_of_hasChiMinus_fibre f hf hc ψ hx

/-- **The fibre bounds the Thurston norm.**  The fibre through the base point of a fibration is
a surface dual to the class, so the Thurston norm of a fibred class is at most the complexity
`χ₋` of the fibre; in particular it is finite. -/
theorem FibersOverCircle.exists_thurstonNormOfHom_le
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : FibersOverCircle φ) :
    ∃ (f : C(N, Circle)) (c : ℕ), Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c ∧
      thurstonNormOfHom φ ≤ c := by
  obtain ⟨f, hf, hsurf, hφ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 h
  obtain ⟨c, hc⟩ := hsurf (f x₀)
  exact ⟨f, c, hc, Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre f hf hφ hc⟩

/-- The Thurston norm of a fibred class is finite. -/
theorem FibersOverCircle.thurstonNormOfHom_ne_top
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : FibersOverCircle φ) :
    thurstonNormOfHom φ ≠ ⊤ := by
  obtain ⟨f, c, -, hc⟩ := h.exists_thurstonNormOfHom_le
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top c) hc

/-- **The components of the fibre.**  On a connected, locally path-connected space the fibre
of a fibration that induces `φ` has exactly as many connected components as `φ` is divisible:
one if `φ` is onto, and `d` if `φ` is `d` times a class that is onto. -/
theorem FibersOverCircle.exists_card_connectedComponents [ConnectedSpace N]
    [LocallyPathConnectedSpace N] {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : FibersOverCircle φ) :
    ∃ (f : C(N, Circle)) (c : ℕ), Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c ∧
      Nat.card (ConnectedComponents ↥(f ⁻¹' {f x₀})) = φ.divisibility := by
  have hpc : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hφ1 := h.ne_one
  obtain ⟨f, hf, hsurf, hφ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 h
  obtain ⟨c, hc⟩ := hsurf (f x₀)
  obtain ⟨Φ, m, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hf x₀
  exact ⟨f, c, hc, (Topology.CircleBundle.card_connectedComponents_fibre f hΦ hφ hφ1).1⟩

/-- Fibring does not depend on the base point: a class fibres exactly when the class that
corresponds to it at another base point, along any path, does. -/
theorem fibersOverCircle_comp_mulEquivOfPath_iff {x₁ : N} (p : Path x₁ x₀)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    FibersOverCircle (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) ↔
      FibersOverCircle φ := by
  have key : ∀ (f : C(N, Circle)) (γ : FundamentalGroup N x₁),
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ)) =
      Circle.windingNumber (f x₁) (FundamentalGroup.map f x₁ γ) := fun f γ => by
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    exact Circle.windingNumber_mulEquivOfPath _ _
  rw [fibersOverCircle_iff_forall_hasChiMinus, fibersOverCircle_iff_forall_hasChiMinus]
  constructor
  · rintro ⟨f, hf, hsurf, hφ⟩
    refine ⟨f, hf, hsurf, fun δ => ?_⟩
    have h := hφ ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm δ)
    rw [← key] at h
    simpa using h
  · rintro ⟨f, hf, hsurf, hφ⟩
    refine ⟨f, hf, hsurf, fun γ => ?_⟩
    rw [← key]
    exact hφ _

/-- Fibring is invariant under homeomorphisms: a fibred class pulls back to a fibred class. -/
theorem FibersOverCircle.comp_homeomorph {N' : Type*} [TopologicalSpace N'] (h : N' ≃ₜ N)
    {x₀' : N'} {φ : FundamentalGroup N ((h : C(N', N)) x₀') →* Multiplicative ℤ}
    (hφ : FibersOverCircle φ) :
    FibersOverCircle (φ.comp (FundamentalGroup.map (h : C(N', N)) x₀')) := by
  obtain ⟨f, hf, hsurf, hcl⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 hφ
  refine fibersOverCircle_iff_forall_hasChiMinus.2
    ⟨f.comp (h : C(N', N)), fun b => ?_, fun b => ?_, fun γ => ?_⟩
  · obtain ⟨e, he⟩ := hf b
    obtain ⟨e', he'⟩ := (e.compHomeomorph h).exists_preimage_singleton (b := b) he
    exact ⟨e', he' ▸ he⟩
  · obtain ⟨c, hc⟩ := hsurf b
    have g : ↥((f.comp (h : C(N', N))) ⁻¹' {b}) ≃ₜ ↥(f ⁻¹' {b}) :=
      h.subtype fun _ => Iff.rfl
    exact ⟨c, hc.of_homeomorph g.symm⟩
  · rw [FundamentalGroup.map_comp_apply]
    exact hcl _

/-- A class fibres if and only if its negative does: compose the bundle projection with the
complex conjugation of the circle, which permutes the fibres. -/
theorem FibersOverCircle.inv {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : FibersOverCircle φ) : FibersOverCircle φ⁻¹ := by
  obtain ⟨f, hf, hsurf, hφ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 h
  refine fibersOverCircle_iff_forall_hasChiMinus.2 ⟨f⁻¹, fun b => ?_, fun b => ?_, fun γ => ?_⟩
  · obtain ⟨e, he⟩ := hf b⁻¹
    have hb : b ∈ (e.homeomorphComp (Homeomorph.inv Circle)).baseSet := he
    obtain ⟨e', he'⟩ := (e.homeomorphComp (Homeomorph.inv Circle)).exists_preimage_singleton hb
    exact ⟨e', he' ▸ hb⟩
  · obtain ⟨c, hc⟩ := hsurf b⁻¹
    have hset : (f ⁻¹' {b⁻¹} : Set N) = (f⁻¹ : C(N, Circle)) ⁻¹' {b} := by
      ext x
      change f x = b⁻¹ ↔ (f x)⁻¹ = b
      exact inv_eq_iff_eq_inv.symm
    exact ⟨c, hc.of_homeomorph (Homeomorph.setCongr hset)⟩
  · rw [windingNumber_map_continuousMap_inv, hφ γ]
    rfl

/-- A class fibres if and only if its negative does. -/
theorem fibersOverCircle_inv_iff (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    FibersOverCircle φ⁻¹ ↔ FibersOverCircle φ :=
  ⟨fun h => inv_inv φ ▸ h.inv, fun h => h.inv⟩

/-! ### Examples -/

/-- The product bundle: for every compact orientable surface `F`, possibly disconnected, the
projection `S¹ × F → S¹` makes its class fibre. -/
theorem fibersOverCircle_fst {F : Type u} [TopologicalSpace F] {c : ℕ}
    (hF : Surface.HasChiMinus F c) (x₀ : Circle × F) :
    FibersOverCircle
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) := by
  refine (fibersOverCircle_iff_exists_fiber _).2
    ⟨F, inferInstance, c, ContinuousMap.fst, hF, fun b => ?_, fun γ => rfl⟩
  obtain ⟨e, he⟩ := Trivialization.exists_of_homeomorph
    (proj := (Prod.fst : Circle × F → Circle)) (Homeomorph.refl (Circle × F)) fun _ => rfl
  exact ⟨e, he ▸ Set.mem_univ b⟩

/-- An equation `z ^ n = b` with `n ≠ 0` has finitely many solutions on the circle. -/
theorem finite_zpow_eq {n : ℤ} (hn : n ≠ 0) (b : Circle) : {z : Circle | z ^ n = b}.Finite := by
  have key : ∀ (m : ℕ) (a : Circle), 0 < m → {z : Circle | z ^ m = a}.Finite := fun m a hm => by
    have hfin : {w : ℂ | w ^ m = (a : ℂ)}.Finite :=
      (Polynomial.nthRoots m (a : ℂ)).toFinset.finite_toSet.subset fun w hw => by
        simpa [Polynomial.mem_nthRoots hm] using hw
    refine (hfin.preimage (f := fun z : Circle => (z : ℂ))
      Circle.coe_injective.injOn).subset fun z hz => ?_
    change ((z : Circle) : ℂ) ^ m = (a : ℂ)
    rw [← Circle.coe_pow, show z ^ m = a from hz]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · refine (key m b (by omega)).subset fun z hz => ?_
    simpa using hz
  · refine (key m b⁻¹ (by omega)).subset fun z hz => ?_
    have h : (z ^ m)⁻¹ = b := by simpa using hz
    exact inv_eq_iff_eq_inv.1 h

/-- A nonzero multiple of the class of the projection `S¹ × F → S¹` fibres as well: compose the
projection with the power map `z ↦ z ^ n` of the circle.  The fibres are `|n|` parallel copies
of `F`, a disconnected surface. -/
theorem fibersOverCircle_fst_zpow {F : Type u} [TopologicalSpace F] {c : ℕ}
    (hF : Surface.HasChiMinus F c) (x₀ : Circle × F) {n : ℤ} (hn : n ≠ 0) :
    FibersOverCircle
      (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ n) := by
  refine fibersOverCircle_iff_forall_hasChiMinus.2
    ⟨(Circle.zpowMap n).comp ContinuousMap.fst, fun b => ?_, fun b => ?_, fun γ => ?_⟩
  · obtain ⟨e, he⟩ := Circle.exists_trivialization_zpow hn b
    obtain ⟨e', he'⟩ := e.exists_comp_fst (X := F)
    have hb : b ∈ e'.baseSet := he' ▸ he
    obtain ⟨e'', he''⟩ := e'.exists_preimage_singleton hb
    exact ⟨e'', he'' ▸ hb⟩
  · obtain ⟨e, he⟩ := Circle.exists_trivialization_zpow hn b
    obtain ⟨e', he'⟩ := e.exists_comp_fst (X := F)
    have hb : b ∈ e'.baseSet := he' ▸ he
    have : Finite ↥((fun z : Circle => z ^ n) ⁻¹' {b}) := (finite_zpow_eq hn b).to_subtype
    exact ⟨_, (Surface.ChiMinusSanity.hasChiMinus_prod_of_finite hF).of_homeomorph
      (e'.preimageSingletonHomeomorph hb).symm⟩
  · rw [FundamentalGroup.map_comp_apply]
    exact Circle.windingNumber_map_zpow n _ _

/-- `S¹ × S²` fibres over the circle, with fibre the sphere. -/
theorem fibersOverCircle_circle_prod_sphere
    (x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    FibersOverCircle
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) :=
  fibersOverCircle_fst (Surface.ChiMinusSanity.hasChiMinus_of_isOfType
    (Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))) x₀

/-- The solid torus `S¹ × D²` fibres over the circle, with fibre the disc. -/
theorem fibersOverCircle_solidTorus (x₀ : Circle × Metric.closedBall (0 : ℂ) 1) :
    FibersOverCircle
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) :=
  fibersOverCircle_fst
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType Surface.isOfType_closedBall_complex) x₀

/-- The three-torus `S¹ × (S¹ × S¹)` fibres over the circle, with fibre the torus. -/
theorem fibersOverCircle_torus (x₀ : Circle × (Circle × Circle)) :
    FibersOverCircle
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) :=
  fibersOverCircle_fst (Surface.ChiMinusSanity.hasChiMinus_of_isOfType Surface.isOfType_torus) x₀

/-- The product `S¹ × Σ_g` of the circle and the closed surface of genus `g` fibres over the
circle, with fibre `Σ_g`. -/
theorem fibersOverCircle_circle_prod_standard (g : ℕ) (x₀ : Circle × Surface.standard g) :
    FibersOverCircle
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) :=
  fibersOverCircle_fst (Surface.ChiMinusSanity.hasChiMinus_standard g) x₀

/-- Every mapping torus of a homeomorphism `ψ` of a compact orientable surface `X` fibres over
the circle, by its projection `MappingTorusB.proj ψ`, whose fibres are copies of `X`. -/
theorem fibersOverCircle_mappingTorus {X : Type u} [TopologicalSpace X] {c : ℕ}
    (hX : Surface.HasChiMinus X c) (ψ : X ≃ₜ X) (m : MappingTorusB ψ) :
    FibersOverCircle ((Circle.windingNumber (MappingTorusB.proj ψ m)).comp
      (FundamentalGroup.map (MappingTorusB.proj ψ) m)) := by
  have h : MappingTorusB.IsPresentation ψ (MappingTorusB.mk ψ) :=
    ⟨MappingTorusB.isQuotientMap_mk ψ, fun _ _ => MappingTorusB.mk_eq_mk_iff ψ⟩
  exact (fibersOverCircle_iff_exists_fiber _).2 ⟨X, inferInstance, c, MappingTorusB.proj ψ, hX,
    fun b => h.exists_trivialization (fun a => MappingTorusB.proj_mk ψ a.1 a.2) b, fun γ => rfl⟩

/-- A three-manifold that is not a product: the mapping torus of the Dehn twist
`(z, w) ↦ (z, w * z)` of the torus `S¹ × S¹` fibres over the circle, with torus fibres. -/
theorem fibersOverCircle_mappingTorus_dehnTwist
    (m : MappingTorusB (Homeomorph.shearMulRight Circle)) :
    FibersOverCircle
      ((Circle.windingNumber (MappingTorusB.proj (Homeomorph.shearMulRight Circle) m)).comp
        (FundamentalGroup.map (MappingTorusB.proj (Homeomorph.shearMulRight Circle)) m)) :=
  fibersOverCircle_mappingTorus
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType Surface.isOfType_torus) _ m

/-- The total space is not asked to be orientable.  The reflection `(z, w) ↦ (z⁻¹, w)` of the
torus `S¹ × S¹` reverses its orientation; its mapping torus fibres over the circle, with torus
fibres. -/
theorem fibersOverCircle_mappingTorus_reflection
    (m : MappingTorusB ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle))) :
    FibersOverCircle
      ((Circle.windingNumber (MappingTorusB.proj
          ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)) m)).comp
        (FundamentalGroup.map (MappingTorusB.proj
          ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle))) m)) :=
  fibersOverCircle_mappingTorus
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType Surface.isOfType_torus) _ m

/-! ### Non-examples -/

/-- The trivial class does not fibre on a path-connected and locally path-connected space. -/
theorem not_fibersOverCircle_one [PathConnectedSpace N] [LocallyPathConnectedSpace N] :
    ¬ FibersOverCircle (1 : FundamentalGroup N x₀ →* Multiplicative ℤ) := fun h =>
  h.ne_one rfl

/-- The three-sphere, the unit sphere of `ℝ⁴`, does not fibre over the circle, for any
class. -/
theorem not_fibersOverCircle_sphere (v : EuclideanSpace ℝ (Fin 4))
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (φ : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ⟨v, hv⟩ →*
      Multiplicative ℤ) : ¬ FibersOverCircle φ := fun h =>
  Topology.not_fibersOverCircle_sphere v hv φ h.fibersOverCircle

/-- The closed three-ball, the closed unit ball of `ℝ³`, does not fibre over the circle. -/
theorem not_fibersOverCircle_closedBall (v : EuclideanSpace ℝ (Fin 3))
    (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (φ : FundamentalGroup (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ⟨v, hv⟩ →*
      Multiplicative ℤ) : ¬ FibersOverCircle φ := fun h =>
  Topology.not_fibersOverCircle_closedBall v hv φ h.fibersOverCircle

/-- The fibres matter.  The real line is a bundle over the circle through the universal covering
`Circle.exp`, so its class fibres in the sense of `Topology.FibersOverCircle`; the fibres are
copies of the integers, not surfaces, and in the present sense the line does not fibre. -/
theorem fibersOverCircle_real_and_not (x₀ : ℝ) (φ : FundamentalGroup ℝ x₀ →* Multiplicative ℤ) :
    Topology.FibersOverCircle φ ∧ ¬ FibersOverCircle φ :=
  ⟨Topology.fibersOverCircle_real x₀ φ, fun h =>
    have := h.compactSpace
    (NoncompactSpace.noncompact_univ (X := ℝ)) isCompact_univ⟩

/-- The fibres matter.  On the open annulus `S¹ × ℝ` the class of the projection fibres in the
sense of `Topology.FibersOverCircle`, with fibre the line, and it does not fibre in the present
sense: no class does, the space is not compact. -/
theorem fibersOverCircle_circle_prod_real_and_not (x₀ : Circle × ℝ) :
    Topology.FibersOverCircle
        ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ∧
      ∀ φ : FundamentalGroup (Circle × ℝ) x₀ →* Multiplicative ℤ, ¬ FibersOverCircle φ :=
  ⟨Topology.fibersOverCircle_fst ℝ x₀, fun _ h =>
    have := h.compactSpace
    (NoncompactSpace.noncompact_univ (X := Circle × ℝ)) isCompact_univ⟩

/-- The fibres matter, on a compact space.  On the circle the generator of `H¹(S¹; ℤ)` fibres
in the sense of `Topology.FibersOverCircle`, through the identity map, whose fibres are points.
In the present sense no class of the circle fibres: the fibres of a bundle projection of the
circle are not surfaces. -/
theorem fibersOverCircle_circle_and_not (z : Circle) :
    Topology.FibersOverCircle (Circle.windingNumber z) ∧
      ∀ φ : FundamentalGroup Circle z →* Multiplicative ℤ, ¬ FibersOverCircle φ := by
  refine ⟨?_, ?_⟩
  · have h := (Topology.fibersOverCircle_windingNumber_zpow_iff z 1).2 one_ne_zero
    rwa [zpow_one] at h
  · intro φ hfib
    obtain ⟨f, hf, hsurf, -⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 hfib
    obtain ⟨c, hc⟩ := hsurf (f z)
    exact Topology.CircleBundle.not_hasChiMinus_fibre_circle f hf (f z) ⟨z, rfl⟩ c hc

/-- The fibres matter, on a closed surface.  On the torus `S¹ × S¹` the class of the first
projection fibres in the sense of `Topology.FibersOverCircle`, with fibre a circle.  In the
present sense no class of the torus fibres: a bundle over the circle with surface fibres is
three-dimensional. -/
theorem fibersOverCircle_circle_prod_circle_and_not (x₀ : Circle × Circle) :
    Topology.FibersOverCircle
        ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ∧
      ∀ φ : FundamentalGroup (Circle × Circle) x₀ →* Multiplicative ℤ, ¬ FibersOverCircle φ := by
  refine ⟨Topology.fibersOverCircle_fst Circle x₀, ?_⟩
  intro φ hfib
  obtain ⟨f, hf, hsurf, -⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 hfib
  obtain ⟨c, hc⟩ := hsurf (f x₀)
  exact Topology.CircleBundle.not_hasChiMinus_fibre_torus f hf (f x₀) ⟨x₀, rfl⟩ c hc

/-- **The class matters.**  On the product `S¹ × P` of the circle and the pair of pants `P`, the
closed unit disc of the plane minus the open discs of radius `1/4` about `(-1/2, 0)` and
`(1/2, 0)`, the class of the projection to the circle fibres, with fibre `P`.  The class of the
map `g` that sends `(z, x)` to the direction of `x` seen from the centre `(-1/2, 0)` of the
first hole, which counts the turns around that hole, is not trivial and does not fibre: its
infinite cyclic covering has first cohomology of infinite rank.  So a nontrivial class on a
surface bundle over the circle need not fibre. -/
theorem fibersOverCircle_circle_prod_pants_and_not
    (x₀ : Circle × ↥{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]}) :
    FibersOverCircle
        ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ∧
      ∃ g : C(Circle × ↥{x : EuclideanSpace ℝ (Fin 2) |
          ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]}, Circle),
        (∀ p, (g p : ℂ) =
          (((p.2 : EuclideanSpace ℝ (Fin 2)) 0 + 1 / 2 : ℝ) +
              ((p.2 : EuclideanSpace ℝ (Fin 2)) 1 : ℝ) * Complex.I) /
            ‖(((p.2 : EuclideanSpace ℝ (Fin 2)) 0 + 1 / 2 : ℝ) : ℂ) +
              ((p.2 : EuclideanSpace ℝ (Fin 2)) 1 : ℝ) * Complex.I‖) ∧
        (Circle.windingNumber (g x₀)).comp (FundamentalGroup.map g x₀) ≠ 1 ∧
        ¬ FibersOverCircle
          ((Circle.windingNumber (g x₀)).comp (FundamentalGroup.map g x₀)) := by
  refine ⟨fibersOverCircle_fst ((Surface.ChiMinusSanity.hasChiMinus_pants_iff 1).2 rfl) x₀, ?_⟩
  obtain ⟨g, hg, hne, hnot⟩ := Topology.CircleBundle.exists_direction_circle_prod_pants x₀
  refine ⟨g, hg, hne, ?_⟩
  intro hfib
  obtain ⟨f, hf, hsurf, hφ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 hfib
  obtain ⟨c, hc⟩ := hsurf (f x₀)
  exact hnot f hf (fun γ => (hφ γ).symm) c hc

/-- **A nontrivial class that does not fibre.**  On the product `S¹ × P` of the circle and the
pair of pants `P`, a surface bundle over the circle, some nontrivial class does not fibre: the
class that counts the turns around a hole of `P`. -/
theorem exists_ne_one_and_not_fibersOverCircle_circle_prod_pants
    (x₀ : Circle × ↥{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]}) :
    ∃ φ : FundamentalGroup (Circle × ↥{x : EuclideanSpace ℝ (Fin 2) |
        ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]}) x₀ →*
          Multiplicative ℤ, φ ≠ 1 ∧ ¬ FibersOverCircle φ := by
  obtain ⟨-, g, -, hne, hnot⟩ := fibersOverCircle_circle_prod_pants_and_not x₀
  exact ⟨_, hne, hnot⟩

/-! ### Classification on products with a simply connected surface -/

/-- On `S¹ × F` with `F` a simply connected, locally path-connected compact surface (a sphere
or a disc), a class fibres over the circle exactly when it is not trivial. -/
theorem fibersOverCircle_circle_prod_iff {F : Type u} [TopologicalSpace F]
    [SimplyConnectedSpace F] [LocallyPathConnectedSpace F] {c : ℕ} (hF : Surface.HasChiMinus F c)
    (z : Circle) (y : F) (φ : FundamentalGroup (Circle × F) (z, y) →* Multiplicative ℤ) :
    FibersOverCircle φ ↔ φ ≠ 1 := by
  have hlpc : LocallyPathConnectedSpace Circle := Circle.locallyPathConnectedSpace
  refine ⟨fun h => h.ne_one, fun h => ?_⟩
  obtain ⟨n, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective _
    (Topology.windingNumber_comp_map_fst_bijective F z y) φ
  refine fibersOverCircle_fst_zpow hF (z, y) ?_
  rintro rfl
  exact h (zpow_zero _)

/-- On `S¹ × F` with `F` a simply connected compact surface, so on `S¹ × S²` and on the solid
torus, the two notions agree for every class: the class fibres with surfaces as fibres exactly
when it fibres in the sense of `Topology.FibersOverCircle`. -/
theorem fibersOverCircle_circle_prod_iff_topology {F : Type u} [TopologicalSpace F]
    [SimplyConnectedSpace F] [LocallyPathConnectedSpace F] {c : ℕ} (hF : Surface.HasChiMinus F c)
    (z : Circle) (y : F) (φ : FundamentalGroup (Circle × F) (z, y) →* Multiplicative ℤ) :
    FibersOverCircle φ ↔ Topology.FibersOverCircle φ :=
  have := hF.compactSpace
  (fibersOverCircle_circle_prod_iff hF z y φ).trans
    (Topology.fibersOverCircle_circle_prod_iff F z y φ).symm

/-- `S¹ × S²`, with `S²` the unit sphere of `ℝ³`: a class fibres over the circle exactly when
it is not trivial. -/
theorem fibersOverCircle_circle_prod_sphere_iff (z : Circle) (v : EuclideanSpace ℝ (Fin 3))
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (z, ⟨v, hv⟩) →* Multiplicative ℤ) : FibersOverCircle φ ↔ φ ≠ 1 := by
  have h1 : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have h2 : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact fibersOverCircle_circle_prod_iff (Surface.ChiMinusSanity.hasChiMinus_of_isOfType
    (Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))) z ⟨v, hv⟩ φ

/-- The solid torus `S¹ × D²`, with `D²` the closed unit disc of the complex plane: a class
fibres over the circle exactly when it is not trivial. -/
theorem fibersOverCircle_solidTorus_iff (z : Circle) (w : ℂ)
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1)
    (φ : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) (z, ⟨w, hw⟩) →*
      Multiplicative ℤ) : FibersOverCircle φ ↔ φ ≠ 1 := by
  have h0 : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have h2 : LocallyPathConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  exact fibersOverCircle_circle_prod_iff
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType Surface.isOfType_closedBall_complex)
    z ⟨w, hw⟩ φ

/-! ### Classification on the three-torus -/

/-- On the three-torus `S¹ × S¹ × S¹` a class fibres over the circle, with compact orientable
surfaces as fibres, exactly when it is not trivial.  The class with coordinates `(a, b, c)` is
induced by the character `(z₁, z₂, z₃) ↦ z₁ ^ a * z₂ ^ b * z₃ ^ c`; after a change of coordinates
of the torus by an integer matrix of determinant one this character is the projection onto the
first factor followed by the power map `z ↦ z ^ d`, with `d` the greatest common divisor of
`a`, `b`, `c`, and its fibres are `d` parallel tori. -/
theorem fibersOverCircle_torus_iff (x₀ : Circle × Circle × Circle)
    (φ : FundamentalGroup (Circle × Circle × Circle) x₀ →* Multiplicative ℤ) :
    FibersOverCircle φ ↔ φ ≠ 1 := by
  have hlpc : LocallyPathConnectedSpace Circle := Circle.locallyPathConnectedSpace
  refine ⟨fun h => h.ne_one, fun hφ => ?_⟩
  obtain ⟨z₁, z₂, z₃⟩ := x₀
  obtain ⟨φ₁, φ', h1⟩ := FundamentalGroup.exists_eq_mul_of_prod z₁ (z₂, z₃) φ
  obtain ⟨φ₂, φ₃, h2⟩ := FundamentalGroup.exists_eq_mul_of_prod z₂ z₃ φ'
  obtain ⟨a, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective _ (Circle.windingNumber_bijective z₁) φ₁
  obtain ⟨b, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective _ (Circle.windingNumber_bijective z₂) φ₂
  obtain ⟨c, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective _ (Circle.windingNumber_bijective z₃) φ₃
  have key : ∀ γ : FundamentalGroup (Circle × Circle × Circle) (z₁, z₂, z₃), φ γ =
      (Circle.windingNumber z₁ ^ a) (FundamentalGroup.map ContinuousMap.fst (z₁, z₂, z₃) γ) *
        ((Circle.windingNumber z₂ ^ b) (FundamentalGroup.map ContinuousMap.fst (z₂, z₃)
            (FundamentalGroup.map ContinuousMap.snd (z₁, z₂, z₃) γ)) *
          (Circle.windingNumber z₃ ^ c) (FundamentalGroup.map ContinuousMap.snd (z₂, z₃)
            (FundamentalGroup.map ContinuousMap.snd (z₁, z₂, z₃) γ))) :=
    fun γ => (h1 γ).trans (congrArg (HMul.hMul _) (h2 _))
  have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra hcon
    have ha : a = 0 := by_contra fun h => hcon (Or.inl h)
    have hb : b = 0 := by_contra fun h => hcon (Or.inr (Or.inl h))
    have hc : c = 0 := by_contra fun h => hcon (Or.inr (Or.inr h))
    subst ha hb hc
    refine hφ (MonoidHom.ext fun γ => (key γ).trans ?_)
    rw [zpow_zero, zpow_zero, zpow_zero]
    rfl
  -- the character with coordinates `(a, b, c)` induces the class
  have hχ : ∀ γ : FundamentalGroup (Circle × Circle × Circle) (z₁, z₂, z₃),
      Circle.windingNumber
          ((((Circle.zpowMap a).comp ContinuousMap.fst) *
            (((Circle.zpowMap b).comp (ContinuousMap.fst.comp ContinuousMap.snd)) *
              ((Circle.zpowMap c).comp (ContinuousMap.snd.comp ContinuousMap.snd))) :
                C(Circle × Circle × Circle, Circle)) (z₁, z₂, z₃))
          (FundamentalGroup.map (((Circle.zpowMap a).comp ContinuousMap.fst) *
            (((Circle.zpowMap b).comp (ContinuousMap.fst.comp ContinuousMap.snd)) *
              ((Circle.zpowMap c).comp (ContinuousMap.snd.comp ContinuousMap.snd))))
            (z₁, z₂, z₃) γ) = φ γ := fun γ => by
    have hpow : ∀ (n : ℤ) (f : C(Circle × Circle × Circle, Circle)),
        Circle.windingNumber (((Circle.zpowMap n).comp f) (z₁, z₂, z₃))
            (FundamentalGroup.map ((Circle.zpowMap n).comp f) (z₁, z₂, z₃) γ) =
          Circle.windingNumber (f (z₁, z₂, z₃)) (FundamentalGroup.map f (z₁, z₂, z₃) γ) ^ n :=
      fun n f => Topology.windingNumber_map_continuousMap_zpow n f γ
    rw [Topology.windingNumber_map_mul, Topology.windingNumber_map_mul, hpow, hpow, hpow, key γ,
      FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
    rfl
  -- in suitable coordinates the character is a power of the first projection
  obtain ⟨d, A, hd, hA⟩ := Circle.exists_homeomorph_torusCharacter habc
  have hcomp : (Circle.zpowMap d).comp (ContinuousMap.fst.comp
      (A : C(Circle × Circle × Circle, Circle × Circle × Circle))) =
      ((Circle.zpowMap a).comp ContinuousMap.fst) *
        (((Circle.zpowMap b).comp (ContinuousMap.fst.comp ContinuousMap.snd)) *
          ((Circle.zpowMap c).comp (ContinuousMap.snd.comp ContinuousMap.snd))) :=
    ContinuousMap.ext fun z => hA z
  have hfib := (fibersOverCircle_fst_zpow
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType Surface.isOfType_torus)
    (A (z₁, z₂, z₃)) hd).comp_homeomorph A
  convert hfib using 1
  refine MonoidHom.ext fun γ => ?_
  rw [← hχ γ, ← hcomp]
  change _ = Circle.windingNumber _ (FundamentalGroup.map ContinuousMap.fst _
    (FundamentalGroup.map (A : C(Circle × Circle × Circle, Circle × Circle × Circle)) _ γ)) ^ d
  rw [← FundamentalGroup.map_comp_apply]
  exact Topology.windingNumber_map_continuousMap_zpow d _ γ

/-- On the three-torus the two notions agree for every class: a class fibres with compact
orientable surfaces as fibres exactly when it fibres in the sense of
`Topology.FibersOverCircle`. -/
theorem fibersOverCircle_torus_iff_topology (x₀ : Circle × Circle × Circle)
    (φ : FundamentalGroup (Circle × Circle × Circle) x₀ →* Multiplicative ℤ) :
    FibersOverCircle φ ↔ Topology.FibersOverCircle φ :=
  (fibersOverCircle_torus_iff x₀ φ).trans (Topology.fibersOverCircle_torus_iff x₀ φ).symm

/-! ### Smooth fibrations -/

open scoped Manifold ContDiff

/-- The smooth fibrations of 3-manifold topology are fibrations in the present sense.  Let `M` be
a compact oriented smooth 3-manifold, possibly with boundary, and let `f : M → S¹` be a smooth
fibre bundle: every point of the circle lies in the base set `U` of a local trivialisation
`f⁻¹(U) ≅ U × F`, smooth in both directions, onto the product with a smooth surface `F` with
boundary.  Then the class of `f` fibres over the circle.  Nothing more is asked of the fibres:
that each of them is a compact orientable surface with a complexity is proved. -/
theorem fibersOverCircle_of_smooth_bundle {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡∂ 3) ∞ M] (o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) (f : C(M, Circle))
    (h : ∀ b : Circle, ∃ (F : Type) (_ : TopologicalSpace F)
        (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
        (e : Trivialization F f), b ∈ e.baseSet ∧
        ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ e e.source ∧
        ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ e.toOpenPartialHomeomorph.symm e.target) :
    FibersOverCircle ((Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀)) :=
  fibersOverCircle_of_smooth o f h fun _ => rfl

/-! ### The Thurston norm and the kernel of a fibred class -/

/-- **The fibre computes the Thurston norm** (Thurston).  On a compact connected 3-manifold a
class that fibres over the circle is induced by a fibration whose fibre through the base point
is a surface dual to the class of least complexity: the Thurston norm of the class is the
complexity `χ₋` of that fibre. -/
theorem FibersOverCircle.exists_thurstonNormOfHom_eq {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M}
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} (h : FibersOverCircle φ) :
    ∃ (f : C(M, Circle)) (c : ℕ),
      (∀ γ : FundamentalGroup M x₀,
        Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) ∧
      Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c ∧ thurstonNormOfHom φ = c := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hφ1 := h.ne_one
  obtain ⟨f, hf, hsurf, hfφ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 h
  obtain ⟨Φ, m, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hf x₀
  obtain ⟨hcard, hopen, htrans⟩ :=
    Topology.CircleBundle.card_connectedComponents_fibre f hΦ hfφ hφ1
  have htrans' : ∀ y z : ↥(f ⁻¹' {f x₀}), ∃ e : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀}),
      e y ∈ connectedComponent z := fun y z =>
    let ⟨j, hj⟩ := htrans y z
    ⟨m ^ j, hj⟩
  obtain ⟨g, n, hC, hchi⟩ :=
    Topology.CircleBundle.exists_isOfType_component_and_hasChiMinus f hcard htrans'
      (hsurf (f x₀))
  refine ⟨f, _, hfφ, hchi, le_antisymm
    (Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre f hf hfφ hchi) ?_⟩
  refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
  exact_mod_cast Topology.CircleBundle.mul_chiMinusOfType_le_of_isDualSurface x₀ φ f hf hfφ
    hcard hopen htrans' hC hS hc

/-- **The kernel of a fibred class.**  On a connected, locally path-connected space the kernel
of a class that fibres is the fundamental group of a component of the fibre, a compact
orientable surface; so its abelianisation is free abelian of finite rank.  A fibre that is a
closed non-orientable surface would give torsion here. -/
theorem FibersOverCircle.exists_addEquiv_abelianization_ker [ConnectedSpace N]
    [LocallyPathConnectedSpace N] {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : FibersOverCircle φ) :
    ∃ r : ℕ, Nonempty (Additive (Abelianization ↥φ.ker) ≃+ (Fin r → ℤ)) := by
  have hpc : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hφ1 := h.ne_one
  obtain ⟨f, hf, hsurf, hfφ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 h
  obtain ⟨Φ, m, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hf x₀
  obtain ⟨hcard, hopen, htrans⟩ :=
    Topology.CircleBundle.card_connectedComponents_fibre f hΦ hfφ hφ1
  have htrans' : ∀ y z : ↥(f ⁻¹' {f x₀}), ∃ e : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀}),
      e y ∈ connectedComponent z := fun y z =>
    let ⟨j, hj⟩ := htrans y z
    ⟨m ^ j, hj⟩
  obtain ⟨g, n, hC, -⟩ :=
    Topology.CircleBundle.exists_isOfType_component_and_hasChiMinus f hcard htrans'
      (hsurf (f x₀))
  obtain ⟨hinj, hrange⟩ :=
    Topology.CircleBundle.injective_map_component_and_range_eq_ker f hΦ hfφ
  obtain ⟨r, ⟨a⟩, -, -⟩ := hC.exists_addEquiv_abelianization
    ⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩
  exact ⟨r, ⟨(MulEquiv.toAdditive (((MonoidHom.ofInjective hinj).trans
    (MulEquiv.subgroupCongr hrange)).abelianizationCongr)).symm.trans a⟩⟩

/-- **The infinite cyclic covering of a fibred class.**  Let `φ` fibre over the circle, on a
path connected and locally path connected space, and let `g : N → S¹` be any map that induces
`φ`.  The fibre product of `g` with the covering `Circle.exp : ℝ → S¹` is the infinite cyclic
covering of `N` that belongs to `φ`; it is the product of the line and a compact surface, so the
classes of its maps to the circle, its first cohomology, form a finitely generated group. -/
theorem FibersOverCircle.finite_H1_unwrapped [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : FibersOverCircle φ) (g : C(N, Circle))
    (hg : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) :
    Module.Finite ℤ (Bruschlinsky.H1 (Topology.CircleBundle.Unwrapped g)) := by
  obtain ⟨f, hf, hsurf, hφ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 h
  obtain ⟨c, hc⟩ := hsurf (f x₀)
  exact Topology.CircleBundle.finite_H1_unwrapped_of_windingNumber_eq f hf x₀ hc g fun γ =>
    (hg γ).trans (hφ γ).symm

/-- The statement on smooth fibrations applies to an example.  There are a compact oriented
smooth 3-manifold `M` with charts in the half-space, homeomorphic to the three-torus, and a
smooth fibre bundle `f : M → S¹` in the sense of `fibersOverCircle_of_smooth_bundle`, whose
class is not trivial and fibres over the circle. -/
theorem exists_smooth_bundle_fibersOverCircle :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : T2Space M) (_ : CompactSpace M) (_ : IsManifold (𝓡∂ 3) ∞ M)
      (_ : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) (f : C(M, Circle)),
      (∀ b : Circle, ∃ (F : Type) (_ : TopologicalSpace F)
        (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
        (e : Trivialization F f), b ∈ e.baseSet ∧
        ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ e e.source ∧
        ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ e.toOpenPartialHomeomorph.symm e.target) ∧
      FibersOverCircle ((Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀)) ∧
      (Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀) ≠ 1 ∧
      Nonempty (M ≃ₜ Circle × (Circle × Circle)) := by
  obtain ⟨M, _, _, _, _, _, o, x₀, f, h, hne, hM⟩ := exists_smooth_bundle_threeTorus
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, x₀,
    f, h, fibersOverCircle_of_smooth o f h fun _ => rfl, hne, hM⟩

end Manifold3
