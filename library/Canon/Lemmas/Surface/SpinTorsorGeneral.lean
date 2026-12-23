/-
Two spin structures on a surface differ by a twist.
-/
import Canon.Skein.TwistedCharacter
import Canon.Lemmas.FundamentalGroup.FibreLoop
import Canon.Lemmas.Manifold.PuncturedTangentReduced
import Canon.Lemmas.Surface.SpinStructureChart

/-!
# Spin structures on a surface form a torsor

Two spin structures on a surface `S`, read as homomorphisms from the fundamental group of the
bundle `T⁰S` of nonzero tangent vectors to `{1, -1}`, differ by the pull-back of a homomorphism
from the fundamental group of `S` to `{1, -1}`: the second is a twist of the first.  No global
chart is needed.

The projection `T⁰S → S` has local transports (keep the coordinates of the vector in a
trivialisation of the tangent bundle), hence the covering homotopy property.  So it is onto on
fundamental groups, its fibres being path connected, and a class in the kernel is the class of a
loop in the fibre through the base vector (`FundamentalGroup.exists_path_fiber_of_map_eq_one`).
The fibre is a punctured plane; a homomorphism from the fundamental group of the punctured plane
to `{1, -1}` is determined by its value on the unit circle, and the unit circle of the fibre is
a fibre circle, where every spin structure takes the value `-1`.

## Main definitions and results

* `Manifold.PuncturedTangentBundle.exists_isOpen_transport`: the local transports of the bundle
  of nonzero tangent vectors.
* `Manifold.PuncturedTangentBundle.exists_path_forall_proj_eq`: the fibres are path connected, in
  dimension at least two.
* `Manifold.PuncturedTangentBundle.surjective_fundamentalGroup_map_proj`: the projection is onto
  on fundamental groups.
* `Surface.fibreUnits v e h`: the punctured plane through `v`, as a map from `ℂˣ` to the fibre.
* `Surface.SpinStructureB.apply_eq_apply_of_map_proj_eq_one`: two spin structures agree on the
  kernel of the projection.
* `Surface.SpinStructureB.exists_twist_eq`: two spin structures differ by a twist.
* `Skein.TwistedCharacter.exists_eq_mk`: every twisted character is represented with a
  prescribed spin structure.
-/

open scoped Manifold Topology

open Set

noncomputable section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map `f` with `f x₀ = y₀` carries the representatives at `x₀` of a free loop to
representatives at `y₀` of its image. -/
theorem RepresentsLoop.mapOfEq {x₀ : X} {g : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) (f : C(X, Y)) {y₀ : Y} (hf : f x₀ = y₀) :
    RepresentsLoop (FundamentalGroup.mapOfEq f hf g) (f.comp γ) := by
  subst hf
  have h1 : FundamentalGroup.mapOfEq f rfl g = FundamentalGroup.map f x₀ g := by
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [h1]
  exact h.map f

end FundamentalGroup

namespace Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The projection of the bundle of nonzero tangent vectors has local transports: every point
`x₀` has an open neighbourhood `U` and a map `T` such that, for a nonzero tangent vector `q` at a
point of `U` and a point `y` of `U`, the vector `T q y` is a nonzero tangent vector at `y` and
depends continuously on `(q, y)`, and `T q y = q` when `y` is the foot point of `q`: keep the
coordinates of the vector in the trivialisation of the tangent bundle at `x₀`. -/
theorem exists_isOpen_transport (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ T : PuncturedTangentBundle I M → M → PuncturedTangentBundle I M,
        ContinuousOn (fun z : PuncturedTangentBundle I M × M => T z.1 z.2)
          {z | proj z.1 ∈ U ∧ z.2 ∈ U} ∧
        (∀ q y, proj q ∈ U → y ∈ U → proj (T q y) = y) ∧
          ∀ q, proj q ∈ U → T q (proj q) = q := by
  classical
  set e := trivializationAt E (TangentSpace I) x₀ with he
  have hne : ∀ (q : PuncturedTangentBundle I M) (y : M), proj q ∈ e.baseSet → y ∈ e.baseSet →
      e.symm y (e q.1).2 ≠ 0 := by
    intro q y hq hy h
    have h1 : (e q.1).2 = 0 := (e.continuousLinearEquivAt ℝ y hy).symm.map_eq_zero_iff.1 h
    exact q.2 ((e.continuousLinearEquivAt ℝ (proj q) hq).map_eq_zero_iff.1 h1)
  let T : PuncturedTangentBundle I M → M → PuncturedTangentBundle I M := fun q y =>
    if h : proj q ∈ e.baseSet ∧ y ∈ e.baseSet then
      ⟨⟨y, e.symm y (e q.1).2⟩, hne q y h.1 h.2⟩
    else q
  refine ⟨e.baseSet, e.open_baseSet, FiberBundle.mem_baseSet_trivializationAt' x₀, T, ?_,
    fun q y hq hy => ?_, fun q hq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun z : {z : PuncturedTangentBundle I M × M |
        proj z.1 ∈ e.baseSet ∧ z.2 ∈ e.baseSet} =>
        (⟨⟨z.1.2, e.symm z.1.2 (e z.1.1.1).2⟩, hne z.1.1 z.1.2 z.2.1 z.2.2⟩ :
          PuncturedTangentBundle I M) := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun z : {z : PuncturedTangentBundle I M × M |
          proj z.1 ∈ e.baseSet ∧ z.2 ∈ e.baseSet} => (e z.1.1.1).2 :=
        continuous_snd.comp (e.continuousOn.comp_continuous
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
          fun z => e.mem_source.2 z.2.1)
      exact e.continuousOn_symm.comp_continuous
        ((continuous_snd.comp continuous_subtype_val).prodMk h1) fun z => ⟨z.2.2, mem_univ _⟩
    refine hcont.congr fun z => ?_
    have h1 : T z.1.1 z.1.2 = ⟨⟨z.1.2, e.symm z.1.2 (e z.1.1.1).2⟩, hne z.1.1 z.1.2 z.2.1 z.2.2⟩ :=
      dif_pos z.2
    exact h1.symm
  · have h1 : T q y = ⟨⟨y, e.symm y (e q.1).2⟩, hne q y hq hy⟩ := dif_pos ⟨hq, hy⟩
    rw [h1]
    rfl
  · have h1 : T q (proj q) = ⟨⟨proj q, e.symm (proj q) (e q.1).2⟩, hne q (proj q) hq hq⟩ :=
      dif_pos ⟨hq, hq⟩
    rw [h1]
    apply Subtype.ext
    show Bundle.TotalSpace.mk (proj q) (e.symm (proj q) (e q.1).2) = q.1
    rw [e.mk_symm hq]
    have h4 : (proj q, (e q.1).2) = e q.1 := e.mk_proj_snd' hq
    rw [h4]
    exact e.symm_apply_apply (e.mem_source.2 hq)

/-- Two nonzero tangent vectors at the same point of a manifold of dimension at least two are
joined by a path of nonzero tangent vectors at that point: the complement of the origin in the
tangent space is path connected. -/
theorem exists_path_forall_proj_eq (hE : 1 < Module.rank ℝ E) (p q : PuncturedTangentBundle I M)
    (h : proj p = proj q) : ∃ γ : Path p q, ∀ t, proj (γ t) = proj p := by
  obtain ⟨⟨⟨x, w⟩, hw⟩, rfl⟩ : ∃ p' : PuncturedTangentBundle I M, p' = p := ⟨p, rfl⟩
  obtain ⟨⟨⟨y, w'⟩, hw'⟩, rfl⟩ : ∃ q' : PuncturedTangentBundle I M, q' = q := ⟨q, rfl⟩
  have hxy : x = y := h
  subst hxy
  have key : ∀ u u' : E, u ≠ 0 → u' ≠ 0 →
      ∃ f : unitInterval → E, Continuous f ∧ f 0 = u ∧ f 1 = u' ∧ ∀ t, f t ≠ 0 := by
    intro u u' hu hu'
    obtain ⟨c, hc⟩ :=
      (isPathConnected_compl_singleton_of_one_lt_rank hE (0 : E)).joinedIn u hu u' hu'
    exact ⟨c, c.continuous, c.source, c.target, hc⟩
  obtain ⟨f, hf, hf0, hf1, hfne⟩ := key w w' hw hw'
  refine ⟨⟨⟨fun t => ⟨⟨x, f t⟩, hfne t⟩, ?_⟩, ?_, ?_⟩, fun t => rfl⟩
  · exact ((FiberBundle.continuous_totalSpaceMk E (TangentSpace I : M → Type _) x).comp
      hf).subtype_mk _
  · apply Subtype.ext
    show (⟨x, f 0⟩ : TangentBundle I M) = ⟨x, w⟩
    rw [hf0]
  · apply Subtype.ext
    show (⟨x, f 1⟩ : TangentBundle I M) = ⟨x, w'⟩
    rw [hf1]

/-- Paths lift to the bundle of nonzero tangent vectors: for a path `γ` of the manifold and a
nonzero tangent vector `p` at its origin there is a path of nonzero tangent vectors that starts
at `p` and lies over `γ`. -/
theorem exists_lift (γ : C(unitInterval, M)) (p : PuncturedTangentBundle I M)
    (hp : proj p = γ 0) :
    ∃ ℓ : C(unitInterval, PuncturedTangentBundle I M), ℓ 0 = p ∧ ∀ s, proj (ℓ s) = γ s := by
  obtain ⟨K, hK0, hK⟩ := ContinuousMap.exists_lift_homotopy_of_forall_local
    (π := fun q : PuncturedTangentBundle I M => proj q) exists_isOpen_transport
    (γ.comp ContinuousMap.snd) (ContinuousMap.const _ p) (fun _ => hp)
  exact ⟨K.comp (ContinuousMap.prodMk (ContinuousMap.const _ 0) (ContinuousMap.id _)),
    hK0 0, fun s => hK (0, s)⟩

/-- The projection of the bundle of nonzero tangent vectors of a manifold of dimension at least
two is onto on fundamental groups: a loop of the manifold at the foot point of `v₀` lifts to a
path of nonzero tangent vectors from `v₀` to a vector at the same point, and a path of nonzero
vectors at that point closes it to a loop. -/
theorem surjective_fundamentalGroup_map_proj (hE : 1 < Module.rank ℝ E)
    (v₀ : PuncturedTangentBundle I M) :
    Function.Surjective (FundamentalGroup.map (proj : C(PuncturedTangentBundle I M, M)) v₀) := by
  intro β
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath β)
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_lift (γ : C(unitInterval, M)) v₀ γ.source.symm
  have h1 : proj (ℓ 1) = proj v₀ := (hℓ 1).trans γ.target
  obtain ⟨η, hη⟩ := exists_path_forall_proj_eq hE (ℓ 1) v₀ h1
  let γ₀ : Path v₀ (ℓ 1) := ⟨ℓ, hℓ0, rfl⟩
  refine ⟨Path.Homotopic.Quotient.mk (γ₀.trans η), ?_⟩
  have hpath : (γ₀.trans η).map proj.continuous = γ.trans (Path.refl (proj v₀)) := by
    refine Path.ext (funext fun u => ?_)
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with h
    · exact hℓ _
    · exact (hη _).trans h1
  change Path.Homotopic.Quotient.mk ((γ₀.trans η).map proj.continuous) =
    Path.Homotopic.Quotient.mk γ
  rw [hpath]
  exact Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.transRefl γ⟩

end Manifold.PuncturedTangentBundle

namespace Surface

open Manifold Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S]

omit [IsManifold I 1 S] in
/-- A combination `a • w + b • e` of two linearly independent tangent vectors, with `a + b i` a
nonzero complex number, is nonzero. -/
theorem combination_units_ne_zero {x : S} {w e : TangentSpace I x}
    (h : LinearIndependent ℝ ![w, e]) (u : ℂˣ) : (u : ℂ).re • w + (u : ℂ).im • e ≠ 0 := by
  intro h0
  have h1 := LinearIndependent.pair_iff.1 h _ _ h0
  exact u.ne_zero (Complex.ext h1.1 h1.2)

/-- The punctured plane in the fibre of the bundle of nonzero tangent vectors through the
nonzero tangent vector `v = (x, w)`, in the coordinates given by a tangent vector `e` at `x` that
is not proportional to `w`: the map `a + b i ↦ (x, a • w + b • e)` from the nonzero complex
numbers.  Its restriction to the unit circle is the fibre circle `fibreCircle v e h`. -/
def fibreUnits (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) : C(ℂˣ, PuncturedTangentBundle I S) where
  toFun u := ⟨⟨v.1.1, (u : ℂ).re • v.1.2 + (u : ℂ).im • e⟩, combination_units_ne_zero h u⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (FiberBundle.continuous_totalSpaceMk E (TangentSpace I : S → Type _) v.1.1).comp ?_
    have h1 : Continuous fun u : ℂˣ => (u : ℂ).re := Complex.continuous_re.comp Units.continuous_val
    have h2 : Continuous fun u : ℂˣ => (u : ℂ).im := Complex.continuous_im.comp Units.continuous_val
    exact (h1.smul continuous_const).add (h2.smul continuous_const)

/-- The punctured plane through `v` passes through `v` at the point `1`. -/
theorem fibreUnits_one (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) : fibreUnits v e h 1 = v := by
  apply Subtype.ext
  show (⟨v.1.1, ((1 : ℂˣ) : ℂ).re • v.1.2 + ((1 : ℂˣ) : ℂ).im • e⟩ : TangentBundle I S) = v.1
  rw [Units.val_one, Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero]

/-- The unit circle of the punctured plane through `v` is the fibre circle through `v`. -/
theorem fibreUnits_comp_unitsCircle (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) :
    (fibreUnits v e h).comp unitsCircle = fibreCircle v e h := by
  refine ContinuousMap.ext fun z => ?_
  rfl

/-- The points of the punctured plane through `v` lie over the foot point of `v`. -/
theorem proj_fibreUnits (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) (u : ℂˣ) : proj (fibreUnits v e h u) = proj v :=
  rfl

variable [Fact (Module.finrank ℝ E = 2)]

/-- On a surface, a loop of nonzero tangent vectors at `v` that stays over one point is the image
of a loop of the punctured plane at `1` under the map `fibreUnits v e h`: the two coordinates of
the vector in the basis formed by the vector of `v` and `e` are continuous. -/
theorem exists_path_fibreUnits_eq (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) (ℓ : Path v v) (hℓ : ∀ t, proj (ℓ t) = proj v) :
    ∃ μ : Path (1 : ℂˣ) 1, ∀ t, fibreUnits v e h (μ t) = ℓ t := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  let b : Module.Basis (Fin 2) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank (b := (![v.1.2, e] : Fin 2 → E)) h
      (by rw [hfin, Fintype.card_fin])
  have hb : ⇑b = ![v.1.2, e] := coe_basisOfLinearIndependentOfCardEqFinrank h _
  have hb0 : b 0 = v.1.2 := congrFun hb 0
  have hb1 : b 1 = e := congrFun hb 1
  -- the vector part is continuous along the loop
  have hsrc : ∀ t, (ℓ t).1 ∈ (trivializationAt E (TangentSpace I) (proj v)).source := fun t => by
    rw [Bundle.Trivialization.mem_source]
    have h1 : ((ℓ t).1).proj = proj v := hℓ t
    rw [h1]
    exact FiberBundle.mem_baseSet_trivializationAt' (proj v)
  have h1 : Continuous fun t => (trivializationAt E (TangentSpace I) (proj v) (ℓ t).1).2 :=
    continuous_snd.comp ((trivializationAt E (TangentSpace I) (proj v)).continuousOn.comp_continuous
      (continuous_subtype_val.comp ℓ.continuous) hsrc)
  have h2 : Continuous fun t => ((ℓ t).1.2 : E) :=
    h1.congr fun t => trivializationAt_snd_of_fst_eq (hℓ t)
  have hc : ∀ i, Continuous fun t => b.repr ((ℓ t).1.2 : E) i := fun i =>
    (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp h2
  have hsum : ∀ t, b.repr ((ℓ t).1.2 : E) 0 • (v.1.2 : E) + b.repr ((ℓ t).1.2 : E) 1 • (e : E) =
      ((ℓ t).1.2 : E) := by
    intro t
    have h3 := b.sum_repr ((ℓ t).1.2 : E)
    rw [Fin.sum_univ_two, hb0, hb1] at h3
    exact h3
  let c : unitInterval → ℂ := fun t =>
    (b.repr ((ℓ t).1.2 : E) 0 : ℂ) + (b.repr ((ℓ t).1.2 : E) 1 : ℂ) * Complex.I
  have hre : ∀ t, (c t).re = b.repr ((ℓ t).1.2 : E) 0 := fun t => by simp [c]
  have him : ∀ t, (c t).im = b.repr ((ℓ t).1.2 : E) 1 := fun t => by simp [c]
  have hc0 : ∀ t, c t ≠ 0 := by
    intro t h0
    apply (ℓ t).2
    have h3 := hsum t
    rw [← hre, ← him, h0, Complex.zero_re, Complex.zero_im, zero_smul, zero_smul, add_zero] at h3
    exact h3.symm
  have hcc : Continuous c :=
    (Complex.continuous_ofReal.comp (hc 0)).add
      ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)
  have hone : ∀ t, ℓ t = v → c t = 1 := by
    intro t ht
    have h3 : b.repr ((ℓ t).1.2 : E) = Finsupp.single 0 1 := by
      rw [ht, ← hb0, Module.Basis.repr_self]
    simp [c, h3]
  refine ⟨{ toFun := fun t => Units.mk0 (c t) (hc0 t)
            continuous_toFun := Units.isEmbedding_val₀.continuous_iff.2 hcc
            source' := Units.ext (hone 0 ℓ.source)
            target' := Units.ext (hone 1 ℓ.target) }, fun t => ?_⟩
  apply Subtype.ext
  refine Bundle.TotalSpace.ext (hℓ t).symm (heq_of_eq ?_)
  show (c t).re • (v.1.2 : E) + (c t).im • (e : E) = ((ℓ t).1.2 : E)
  rw [hre, him]
  exact hsum t

/-- **Two spin structures on a surface agree on the kernel of the projection.**  A class of
loops of nonzero tangent vectors whose foot points form a trivial class is the class of a loop in
the fibre through the base vector, a punctured plane; a homomorphism from the fundamental group
of the punctured plane to `{1, -1}` that is `-1` on the unit circle is the mod 2 winding number;
and the unit circle of the fibre is a fibre circle. -/
theorem SpinStructureB.apply_eq_apply_of_map_proj_eq_one [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (ξ ξ' : SpinStructureB I S v₀) {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.map proj v₀ g = 1) : ξ'.1 g = ξ.1 g := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  obtain ⟨ℓ, hℓ, rfl⟩ := FundamentalGroup.exists_path_fiber_of_map_eq_one
    (proj : C(PuncturedTangentBundle I S, S)) exists_isOpen_transport v₀ g hg
  obtain ⟨e, he⟩ : ∃ e : TangentSpace I v₀.1.1, LinearIndependent ℝ ![v₀.1.2, e] :=
    exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (M := E)
      (by rw [hfin]; norm_num) v₀.2
  obtain ⟨μ, hμ⟩ := exists_path_fibreUnits_eq v₀ e he ℓ hℓ
  have h1 := fibreUnits_one v₀ e he
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_representsLoop_of_eq unitsCircle
    (show unitsCircle 1 = 1 from map_one Circle.toUnits)
  have hrep : FundamentalGroup.RepresentsLoop
      (FundamentalGroup.mapOfEq (fibreUnits v₀ e he) h1 c) (fibreCircle v₀ e he) := by
    have h2 := hc.mapOfEq (fibreUnits v₀ e he) h1
    rwa [fibreUnits_comp_unitsCircle] at h2
  have key : ∀ ζ : SpinStructureB I S v₀,
      ζ.1.comp (FundamentalGroup.mapOfEq (fibreUnits v₀ e he) h1) =
        FundamentalGroup.windingSign unitsDirection 1 := by
    intro ζ
    rcases eq_one_or_eq_windingSign_unitsDirection
      (ζ.1.comp (FundamentalGroup.mapOfEq (fibreUnits v₀ e he) h1)) with h | h
    · exfalso
      have h2 := ζ.2 v₀ e he _ hrep
      have h3 := DFunLike.congr_fun h c
      rw [MonoidHom.comp_apply, h2, MonoidHom.one_apply] at h3
      exact absurd h3 (by decide)
    · exact h
  have h3 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) =
      FundamentalGroup.mapOfEq (fibreUnits v₀ e he) h1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk ℓ = (Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.mk μ) (fibreUnits v₀ e he)).cast _ _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    exact Path.ext (funext fun t => (hμ t).symm)
  rw [h3]
  exact (DFunLike.congr_fun (key ξ') _).trans (DFunLike.congr_fun (key ξ) _).symm

/-- **Spin structures on a surface form a torsor over `H¹(S; ℤ/2)`.**  Two spin structures on a
surface, at the same base vector, differ by a twist: the second is the product of the first with
the pull-back of a homomorphism from the fundamental group of the surface to `{1, -1}`.  They
agree on the kernel of the projection of the bundle of nonzero tangent vectors on fundamental
groups, and the projection is onto there. -/
theorem SpinStructureB.exists_twist_eq [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (ξ ξ' : SpinStructureB I S v₀) :
    ∃ α : FundamentalGroup S (proj v₀) →* ℤˣ, ξ' = ξ.twist α := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have hE : 1 < Module.rank ℝ E :=
    Module.lt_rank_of_lt_finrank (by rw [hfin]; norm_num)
  have hπ := surjective_fundamentalGroup_map_proj hE v₀
  have hk : (FundamentalGroup.map (proj : C(PuncturedTangentBundle I S, S)) v₀).ker ≤
      (ξ.1 * ξ'.1).ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.mul_apply, apply_eq_apply_of_map_proj_eq_one ξ ξ' hg, Int.units_mul_self]
  refine ⟨(FundamentalGroup.map proj v₀).liftOfSurjective hπ ⟨ξ.1 * ξ'.1, hk⟩,
    SpinStructureB.ext (MonoidHom.ext fun g => ?_)⟩
  change ξ'.1 g = ξ.1 g * _
  rw [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply, MonoidHom.mul_apply,
    ← mul_assoc, Int.units_mul_self, one_mul]

end Surface

namespace Skein

open Surface Manifold Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S]

/-- Every twisted character of a surface is represented by a pair whose spin structure is a
prescribed one: two spin structures differ by a twist, and the twist is undone on the
character. -/
theorem TwistedCharacter.exists_eq_mk [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (ξ : SpinStructureB I S v₀) (r : TwistedCharacter I S v₀) :
    ∃ χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)),
      r = TwistedCharacter.mk χ ξ := by
  induction r using Quotient.inductionOn with
  | _ a =>
    obtain ⟨α, hα⟩ := SpinStructureB.exists_twist_eq a.2 ξ
    refine ⟨⟨fun γ => (((α γ : ℤˣ) : ℤ) : ℂ) * a.1.1 γ,
      CharacterVariety.signTwist_mem_characterSet α a.1.2⟩, ?_⟩
    exact Quotient.sound ⟨α, hα, fun γ => rfl⟩

end Skein
