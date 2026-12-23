/-
With three boundary tori, a class which vanishes on one of them.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.Duality.Oriented.EndHalfDimension
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.BoundaryToriEnd
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.SingularCohomology.One
import Canon.Manifold.Orientation
import Canon.Surface.Torus

/-!
# A class which vanishes on one boundary torus

By half lives, the classes of a compact oriented 3-manifold bounded by `k` tori restrict to a
space of dimension at least `k` on the boundary.  The restriction to one torus has rank at most
two, so for `k ≥ 3` a non-zero integral class vanishes on the loops of any chosen torus.  Such a
class is no fibre class, which is how fibred manifolds are avoided in the proof of
hyperbolisation.  For `k ≥ 1` the fundamental group is infinite.

## Main results

* `AddMonoidHom.exists_int_of_rat`: a rational character of a finitely generated group has an
  integral multiple.
* `Group.finrank_addHom_le_rank`: a group with `d` generators has at most `d` independent rational
  characters.
* `Manifold3.BoundaryTori.finrank_le_two_mul_finrank_range_restrict`: half lives.
* `Manifold3.eq_zero_of_forall_map_finTorusIncl`: classes of disjoint tori are seen on each.
* `Manifold3.BoundaryTori.exists_class_eq_one_on_torus`: for three tori, a class which is zero
  on a chosen torus and not on all of them.
* `Manifold3.BoundaryTori.le_rank_fundamentalGroup`: with `k` boundary tori the fundamental group
  needs `k` generators.
* `Manifold3.BoundaryTori.infinite_fundamentalGroup`: one torus makes the group infinite.
-/

open Set Function Topology Module AlgebraicTopology
open scoped Manifold ContDiff

/-- A rational character of a finitely generated group is a rational multiple of an integral
one. -/
theorem AddMonoidHom.exists_int_of_rat {G : Type*} [AddGroup G] [AddGroup.FG G] (f : G →+ ℚ) :
    ∃ (N : ℕ) (g : G →+ ℤ), N ≠ 0 ∧ ∀ x, (g x : ℚ) = N * f x := by
  classical
  obtain ⟨S, hS⟩ := AddGroup.fg_def.1 ‹AddGroup.FG G›
  set N := ∏ s ∈ S, (f s).den with hN
  let F : G →+ ℚ := (AddMonoidHom.mulLeft (N : ℚ)).comp f
  have hle : (⊤ : AddSubgroup G) ≤ (Int.castAddHom ℚ).range.comap F := by
    rw [← hS, AddSubgroup.closure_le]
    intro s hs
    obtain ⟨m, hm⟩ : (f s).den ∣ N := Finset.dvd_prod_of_mem _ hs
    refine ⟨(f s).num * m, ?_⟩
    show (((f s).num * m : ℤ) : ℚ) = (N : ℚ) * f s
    rw [hm, Nat.cast_mul]
    push_cast
    rw [← Rat.mul_den_eq_num (f s)]
    ring
  choose g hg using fun x => hle (AddSubgroup.mem_top x)
  refine ⟨N, AddMonoidHom.mk' g fun x y => ?_, Finset.prod_ne_zero_iff.2 fun s _ => (f s).den_nz,
    hg⟩
  refine Int.cast_injective (α := ℚ) ?_
  show ((g (x + y) : ℤ) : ℚ) = ((g x + g y : ℤ) : ℚ)
  rw [Int.cast_add, show ((g (x + y) : ℤ) : ℚ) = F (x + y) from hg _,
    show ((g x : ℤ) : ℚ) = F x from hg _, show ((g y : ℤ) : ℚ) = F y from hg _, map_add]

/-- A group with `d` generators has at most `d` independent rational characters. -/
theorem Group.finrank_addHom_le_rank (G : Type*) [Group G] [Group.FG G] :
    FiniteDimensional ℚ (Additive G →+ ℚ) ∧ finrank ℚ (Additive G →+ ℚ) ≤ Group.rank G := by
  obtain ⟨S, hSr, hS⟩ := Group.rank_spec G
  rw [← hSr]
  let E : (Additive G →+ ℚ) →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun ψ s => ψ (.ofMul (s : G))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE : Injective E := (injective_iff_map_eq_zero E).2 fun ψ hψ => by
    have h : ψ.toMultiplicativeRight = 1 := MonoidHom.eq_of_eqOn_dense hS fun s hs =>
      congrArg Multiplicative.ofAdd (congrFun hψ ⟨s, hs⟩)
    exact AddMonoidHom.ext fun g => congrArg Multiplicative.toAdd (DFunLike.congr_fun h g.toMul)
  exact ⟨.of_injective E hE, (LinearMap.finrank_le_finrank_of_injective hE).trans_eq (by simp)⟩

namespace Manifold3

/-- The component `i` of the disjoint union of `k` tori. -/
def finTorusIncl {k : ℕ} (i : Fin k) : C(Circle × Circle, Fin k × (Circle × Circle)) :=
  ⟨fun a => (i, a), by fun_prop⟩

/-- The first cohomology of `k` tori maps onto the product of the cohomologies of the tori. -/
theorem range_restrict_finTori_eq_top (k : ℕ) :
    LinearMap.range (LinearMap.pi fun i : Fin k =>
      singularCohomologyB.map ℚ ℚ 1 (finTorusIncl i)) = ⊤ := by
  classical
  rw [eq_top_iff, ← LinearMap.iSup_range_single, iSup_le_iff]
  rintro i _ ⟨c, rfl⟩
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq c
  let p : C(Fin k × (Circle × Circle), Circle × Circle) := ⟨Prod.snd, continuous_snd⟩
  let μ : Fin k × (Circle × Circle) → ℚ := fun v => if v.1 = i then 1 else 0
  have hμ : IsLocallyConstant μ :=
    (IsLocallyConstant.of_discrete fun l : Fin k => if l = i then (1 : ℚ) else 0).comp_continuous
      continuous_fst
  have hp : singularCochainMap ℚ ℚ 1 p φ ∈
      singularCocyclesB ℚ (Fin k × (Circle × Circle)) ℚ 1 := by
    rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
      LinearMap.mem_ker.1 hφ, map_zero]
  refine ⟨cocycleClass (scaleCochain_mem_singularCocycles hμ hp), funext fun l => ?_⟩
  rw [LinearMap.pi_apply]
  have hres : singularCochainMap ℚ ℚ 1 (finTorusIncl l)
      (scaleCochain μ (singularCochainMap ℚ ℚ 1 p φ)) =
        (if l = i then (1 : ℚ) else 0) • φ := by
    rw [singularCochainMap_scaleCochain]
    funext σ
    show (if l = i then (1 : ℚ) else 0) * _ = _
    rfl
  obtain rfl | hl := eq_or_ne l i
  · rw [LinearMap.single_apply, Pi.single_eq_same]
    refine congrArg (Submodule.Quotient.mk) (Subtype.ext ?_)
    exact hres.trans (by rw [if_pos rfl, one_smul])
  · rw [LinearMap.single_apply, Pi.single_eq_of_ne hl]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    show singularCochainMap ℚ ℚ 1 (finTorusIncl l)
      (scaleCochain μ (singularCochainMap ℚ ℚ 1 p φ)) ∈ singularCoboundariesB ℚ _ ℚ 1
    rw [hres, if_neg hl, zero_smul]
    exact zero_mem _

/-- A class of several tori which vanishes on each of them vanishes. -/
theorem eq_zero_of_forall_map_finTorusIncl {k : ℕ}
    {x : singularCohomologyB ℚ (Fin k × (Circle × Circle)) ℚ 1}
    (h : ∀ i, singularCohomologyB.map ℚ ℚ 1 (finTorusIncl i) x = 0) : x = 0 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  have hη : ∀ i : Fin k, ∃ η : singularCochain (Circle × Circle) ℚ 0,
      singularCoboundary ℚ _ ℚ 0 η = singularCochainMap ℚ ℚ 1 (finTorusIncl i) φ.1 := fun i => by
    have h' := h i
    rw [singularCohomologyB.map_mk] at h'
    have hmem := (Submodule.Quotient.mk_eq_zero _).1 h'
    exact hmem
  choose η hη using hη
  let p : C(Fin k × (Circle × Circle), Circle × Circle) := ⟨Prod.snd, continuous_snd⟩
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  refine ⟨fun τ => η (SingularSimplex.toMap τ (stdSimplex.vertex 0)).1
    (singularSimplexMap 0 p τ), funext fun σ => ?_⟩
  set i := (SingularSimplex.toMap σ (stdSimplex.vertex 0)).1 with hi
  have hfst : ∀ t, (SingularSimplex.toMap σ t).1 = i := fun t => by
    have : PreconnectedSpace (stdSimplex ℝ (Fin (1 + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (1 + 1))).isPreconnected
    exact PreconnectedSpace.constant ‹_›
      (continuous_fst.comp (SingularSimplex.toMap σ).continuous)
  have hσ : σ = singularSimplexMap 1 (finTorusIncl i) (singularSimplexMap 1 p σ) :=
    SingularSimplex.ext_toMap fun t => Prod.ext (hfst t) rfl
  have hval := congrFun (hη i) (singularSimplexMap 1 p σ)
  rw [singularCochainMap_apply, singularCoboundary_zero_apply] at hval
  rw [singularCoboundary_zero_apply]
  refine Eq.trans ?_ (hval.trans (congrArg φ.1 hσ.symm))
  have hv : ∀ j, (SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of _)).δ j σ)
      (stdSimplex.vertex 0)).1 = i := fun j => by
    rw [SingularSimplex.toMap_δ_apply]
    exact hfst _
  show η _ _ - η _ _ = _
  rw [hv, hv]
  rfl

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The boundary tori as one map of their disjoint union. -/
def BoundaryTori.toriMap {k : ℕ} (τ : BoundaryTori M k) : C(Fin k × (Circle × Circle), M) :=
  ⟨fun v => τ.torus v.1 v.2,
    continuous_prod_of_discrete_left.2 fun i => (τ.isEmbedding i).continuous⟩

/-- **Half lives for boundary tori**: the classes of a compact oriented 3-manifold restrict to a
space of at least half the dimension of the classes of its boundary tori. -/
theorem BoundaryTori.finrank_le_two_mul_finrank_range_restrict (o : Manifold.Orientation (𝓡∂ 3) M)
    {k : ℕ} (τ : BoundaryTori M k) :
    finrank ℚ (singularCohomologyB ℚ (Fin k × (Circle × Circle)) ℚ 1) ≤
        2 * finrank ℚ (LinearMap.range (singularCohomologyB.map ℚ ℚ 1 τ.toriMap)) ∧
      FiniteDimensional ℚ (singularCohomologyB ℚ (Fin k × (Circle × Circle)) ℚ 1) := by
  let W : TopologicalSpace.Opens M :=
    ⟨((𝓡∂ 3).boundary M)ᶜ, (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩
  obtain ⟨β, s, hβ, hclosed, hcpt, hs, -⟩ := τ.exists_end_interior W rfl
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.pathConnectedSpace
  have hint : ∀ x : W, (𝓡∂ (2 + 1)).IsInteriorPoint x := fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)
  have : IsManifold (𝓡∂ (2 + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hO' : IsOrientation fun (z : singularChain W (2 + 1)) x =>
      Manifold.IsLocalCycleAt (o.restrictOpens W) z x :=
    Manifold.isOrientation_isLocalCycleAt _ finrank_euclideanSpace_fin (by norm_num) hint
  have hT := Manifold.isOrientation_isLocalCycleAt
    Surface.torusOrientation (n := 2) (by simp) two_ne_zero
    fun _ => BoundarylessManifold.isInteriorPoint
  let p : C(Fin k × (Circle × Circle), Circle × Circle) := ⟨Prod.snd, continuous_snd⟩
  have hp : IsLocalHomeomorph p := isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun v => by
    refine ⟨{v.1} ×ˢ univ, (isOpen_discrete _).prod isOpen_univ |>.mem_nhds ⟨rfl, trivial⟩, ?_⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_snd.comp continuous_subtype_val) (fun a b h => ?_)
      (isOpenMap_snd.domRestrict ((isOpen_discrete _).prod isOpen_univ))
    exact Subtype.ext (Prod.ext (a.2.1.trans b.2.1.symm) h)
  have hV := hT.pullback hp
  have hhalf := End.finrank_le_two_mul_finrank_restrictionClasses (k := 1) hβ hV hO' two_ne_zero
    rfl hclosed hcpt
  have := Oriented.finiteDimensional_middle hV two_ne_zero (rfl : (1 : ℕ) + 1 = 2)
  refine ⟨hhalf.trans (Nat.mul_le_mul_left 2 (Submodule.finrank_mono ?_)), inferInstance⟩
  rintro _ ⟨c, rfl⟩
  refine ⟨singularCohomologyB.map ℚ ℚ 1 s c, ?_⟩
  rw [show End.slice β (-1) = s.comp τ.toriMap from ContinuousMap.ext fun v => (hs v).symm,
    singularCohomologyB.map_comp]
  rfl

/-- The classes of a compact oriented 3-manifold bounded by `k` tori restrict to a space of
dimension at least `k` on the tori. -/
theorem BoundaryTori.le_finrank_range_restrict (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) :
    k ≤ finrank ℚ (LinearMap.range (singularCohomologyB.map ℚ ℚ 1 τ.toriMap)) := by
  obtain ⟨hhalf, hfd⟩ := τ.finrank_le_two_mul_finrank_range_restrict o
  let e := singularCohomologyOneTorusEquiv ℚ ℚ
  have : FiniteDimensional ℚ (singularCohomologyB ℚ (Circle × Circle) ℚ 1) :=
    Module.Finite.equiv e.symm
  have h := LinearMap.finrank_range_le (LinearMap.pi fun i : Fin k =>
    singularCohomologyB.map ℚ ℚ 1 (finTorusIncl i))
  rw [range_restrict_finTori_eq_top k, finrank_top, finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, e.finrank_eq, finrank_prod, finrank_self,
    smul_eq_mul] at h
  omega

/-- The group of a compact oriented 3-manifold bounded by `k` tori needs `k` generators. -/
theorem BoundaryTori.le_rank_fundamentalGroup (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) (x : M) [Group.FG (FundamentalGroup M x)] :
    k ≤ Group.rank (FundamentalGroup M x) := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.pathConnectedSpace
  obtain ⟨_, h⟩ := Group.finrank_addHom_le_rank (FundamentalGroup M x)
  let e := singularCohomologyOneEquivHom ℚ M ℚ x
  have : FiniteDimensional ℚ (singularCohomologyB ℚ M ℚ 1) := Module.Finite.equiv e.symm
  exact (τ.le_finrank_range_restrict o).trans ((LinearMap.finrank_range_le _).trans
    (e.finrank_eq.trans_le h))

/-- **A boundary torus makes the group infinite**: a compact connected oriented 3-manifold with a
boundary torus has an infinite fundamental group. -/
theorem BoundaryTori.infinite_fundamentalGroup (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) (i : Fin k) (x : M) : Infinite (FundamentalGroup M x) := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.pathConnectedSpace
  obtain ⟨hhalf, hfd⟩ := τ.finrank_le_two_mul_finrank_range_restrict o
  -- the tori have a class
  let p : C(Fin k × (Circle × Circle), Circle × Circle) := ⟨Prod.snd, continuous_snd⟩
  have hp : Function.Injective (singularCohomologyB.map ℚ ℚ 1 p) :=
    Function.LeftInverse.injective (g := singularCohomologyB.map ℚ ℚ 1 (finTorusIncl i)) fun c => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show p.comp (finTorusIncl i) = ContinuousMap.id _ from rfl, singularCohomologyB.map_id]
      rfl
  have htwo : finrank ℚ (singularCohomologyB ℚ (Circle × Circle) ℚ 1) = 2 := by
    rw [(singularCohomologyOneTorusEquiv ℚ ℚ).finrank_eq, finrank_prod, finrank_self]
  have h2 := LinearMap.finrank_le_finrank_of_injective hp
  obtain ⟨_, ⟨c, rfl⟩, hx⟩ : ∃ z ∈ LinearMap.range (singularCohomologyB.map ℚ ℚ 1 τ.toriMap),
      z ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => ?_
    rw [hbot, finrank_bot] at hhalf
    omega
  have hc : singularCohomologyOneEquivHom ℚ M ℚ x c ≠ 0 := fun h => hx (by
    rw [(singularCohomologyOneEquivHom ℚ M ℚ x).map_eq_zero_iff.1 h, map_zero])
  refine not_finite_iff_infinite.1 fun hfin => hc (AddMonoidHom.ext fun g => ?_)
  have hord : IsOfFinAddOrder (singularCohomologyOneEquivHom ℚ M ℚ x c g) :=
    ((singularCohomologyOneEquivHom ℚ M ℚ x c).isOfFinAddOrder (isOfFinAddOrder_of_finite g))
  obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hord
  exact (smul_eq_zero.1 hn0).resolve_left hn.ne'

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A class which is not zero on the tori gives an integral homomorphism which is not trivial on
the loops of some torus, and is trivial on those of a given one if the class is zero there. -/
private theorem exists_hom_of_restrict_ne_zero {k : ℕ} (τ : BoundaryTori M k) (i₀ : Fin k)
    (c : singularCohomologyB ℚ M ℚ 1)
    (hc : singularCohomologyB.map ℚ ℚ 1 τ.toriMap c ≠ 0) :
    ∃ ψ : FundamentalGroup M (τ.torus i₀ (1, 1)) →* Multiplicative ℤ,
      (∃ (i : Fin k) (p : Path (τ.torus i (1, 1)) (τ.torus i₀ (1, 1)))
        (δ : FundamentalGroup (Circle × Circle) (1, 1)),
        ψ (FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map ⟨τ.torus i, (τ.isEmbedding i).continuous⟩ (1, 1) δ)) ≠ 1) ∧
      (singularCohomologyB.map ℚ ℚ 1 (τ.toriMap.comp (finTorusIncl i₀)) c = 0 →
        ψ.comp (FundamentalGroup.map ⟨τ.torus i₀, (τ.isEmbedding i₀).continuous⟩ (1, 1)) = 1) := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.pathConnectedSpace
  have : Group.FG (FundamentalGroup M (τ.torus i₀ (1, 1))) := by
    have := hM.locallyPathConnectedSpace
    exact hM.semilocallySimplyConnected.fundamentalGroup_fg _
  let f := singularCohomologyOneEquivHom ℚ M ℚ (τ.torus i₀ (1, 1)) c
  obtain ⟨N, g, hN, hg⟩ := f.exists_int_of_rat
  have hzero : ∀ x, g x = 0 ↔ f x = 0 := fun x => by
    rw [← Int.cast_eq_zero (α := ℚ), hg, mul_eq_zero]
    exact or_iff_right (Nat.cast_ne_zero.2 hN)
  refine ⟨g.toMultiplicativeRight, ?_, fun h0 => MonoidHom.ext fun δ => ?_⟩
  · obtain ⟨i, hi⟩ :
        ∃ i, singularCohomologyB.map ℚ ℚ 1 (τ.toriMap.comp (finTorusIncl i)) c ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hc (eq_zero_of_forall_map_finTorusIncl fun i => ?_)
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      exact hall i
    let T : C(Circle × Circle, M) := ⟨τ.torus i, (τ.isEmbedding i).continuous⟩
    let p : Path (τ.torus i (1, 1)) (τ.torus i₀ (1, 1)) := PathConnectedSpace.somePath _ _
    refine ⟨i, p, ?_⟩
    by_contra hall
    push Not at hall
    refine hi ((singularCohomologyOneEquivHom ℚ (Circle × Circle) ℚ (1, 1)).map_eq_zero_iff.1
      (AddMonoidHom.ext fun z => ?_))
    rw [show τ.toriMap.comp (finTorusIncl i) = T from rfl, singularCohomologyOneEquivHom_map]
    have h1 : f (Additive.ofMul (FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map T (1, 1) z.toMul))) = 0 :=
      (hzero _).1 (congrArg Multiplicative.toAdd (hall z.toMul))
    show singularCohomologyOneEquivHom ℚ M ℚ (T (1, 1)) c
      (Additive.ofMul (FundamentalGroup.map T (1, 1) z.toMul)) = 0
    induction h : FundamentalGroup.map T (1, 1) z.toMul using
      Path.Homotopic.Quotient.ind with | mk l => ?_
    rw [h] at h1
    refine Eq.trans ?_ h1
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    exact (singularCohomologyOneEquivHom_mk _ φ l).trans
      (singularCohomologyB.evalLoop_eq_equivHom _ (Submodule.Quotient.mk φ) l p)
  · have h := singularCohomologyOneEquivHom_map ℚ ℚ
      (τ.toriMap.comp (finTorusIncl i₀)) (1, 1) c
    rw [h0, map_zero] at h
    exact congrArg Multiplicative.ofAdd
      ((hzero _).2 (DFunLike.congr_fun h (Additive.ofMul δ)).symm)

/-- **A class which vanishes on one of three tori.**  In a compact connected oriented 3-manifold
bounded by at least three tori, some homomorphism of the fundamental group to `ℤ` vanishes on the
loops of the chosen torus and not on those of some other. -/
theorem BoundaryTori.exists_class_eq_one_on_torus (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) (hk : 3 ≤ k) (i₀ : Fin k) :
    ∃ ψ : FundamentalGroup M (τ.torus i₀ (1, 1)) →* Multiplicative ℤ,
      (∃ (i : Fin k) (p : Path (τ.torus i (1, 1)) (τ.torus i₀ (1, 1)))
        (δ : FundamentalGroup (Circle × Circle) (1, 1)),
        ψ (FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map ⟨τ.torus i, (τ.isEmbedding i).continuous⟩ (1, 1) δ)) ≠ 1) ∧
      ψ.comp (FundamentalGroup.map ⟨τ.torus i₀, (τ.isEmbedding i₀).continuous⟩ (1, 1)) = 1 := by
  obtain ⟨-, hfd⟩ := τ.finrank_le_two_mul_finrank_range_restrict o
  let e := singularCohomologyOneTorusEquiv ℚ ℚ
  have : FiniteDimensional ℚ (singularCohomologyB ℚ (Circle × Circle) ℚ 1) :=
    Module.Finite.equiv e.symm
  have htwo : finrank ℚ (singularCohomologyB ℚ (Circle × Circle) ℚ 1) = 2 := by
    rw [e.finrank_eq, finrank_prod, finrank_self]
  -- a class of the boundary which extends and dies on the chosen torus
  let R := LinearMap.range (singularCohomologyB.map ℚ ℚ 1 τ.toriMap)
  let ρ : R →ₗ[ℚ] singularCohomologyB ℚ (Circle × Circle) ℚ 1 :=
    (singularCohomologyB.map ℚ ℚ 1 (finTorusIncl i₀)).comp R.subtype
  obtain ⟨⟨_, c, rfl⟩, hxρ, hx⟩ : ∃ x ∈ LinearMap.ker ρ, x ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    have h2 := Submodule.finrank_le (LinearMap.range ρ)
    have h3 : k ≤ finrank ℚ R := τ.le_finrank_range_restrict o
    rw [hbot, finrank_bot] at h1
    omega
  obtain ⟨ψ, h, h0⟩ := exists_hom_of_restrict_ne_zero τ i₀ c fun h => hx (Subtype.ext h)
  refine ⟨ψ, h, h0 ?_⟩
  rw [singularCohomologyB.map_comp]
  exact LinearMap.mem_ker.1 hxρ

end Manifold3
