/-
The forms of classes span the closed real forms up to exact forms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.LoopsExact
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The span of the forms of classes

The periods of a closed form along loops form a finitely generated subgroup of the complex
numbers, which is free, so the period cochain is, up to a coboundary, a combination of integral
cocycles with coefficients in a basis of this subgroup.  Hence every closed real form is a real
combination of forms of classes up to an exact form, and only the zero class has an exact form.

## Main results

* `FarTopology.ConformalBlocks.IsClosedField.exists_isPrimitiveOn_univ`: a closed form without
  periods along loops is exact.
* `FarTopology.ConformalBlocks.IsClassForm.eq_zero_of_isPrimitiveOn`: injectivity.
* `FarTopology.ConformalBlocks.exists_sum_isClassForm`: spanning.
-/

open AlgebraicTopology BordismB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

section Primitives

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [CompactSpace X] {θ : CovectorField X}

/-- A function whose increments are the periods of a closed form is a primitive of the form. -/
theorem IsClosedField.isPrimitiveOn_univ (h : IsClosedField θ) {F : X → ℂ}
    (hF : ∀ {a b : X} (p : Path a b), (h.periods.toFun p).toAdd = F b - F a) :
    IsPrimitiveOn θ univ F := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have hloc : ∀ x, ∃ W f, x ∈ W ∧ IsPrimitiveOn θ W f ∧
      F =ᶠ[𝓝 x] fun y => f y + (F x - f x) := fun x => by
    obtain ⟨U, f, hxU, hf⟩ := h x
    refine ⟨U, f, hxU, hf, ?_⟩
    filter_upwards [(hf.isOpen.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hxU)]
      with y hy
    have hj : JoinedIn U x y := hy
    have e := (hF hj.somePath).symm.trans (h.toAdd_periods_eq_sub hf _ hj.somePath_mem)
    linear_combination e
  refine ⟨isOpen_univ, fun x _ => ?_, fun x _ => ?_⟩
  · obtain ⟨W, f, hx, hf, he⟩ := hloc x
    exact (((hf.smooth.contMDiffAt (hf.isOpen.mem_nhds hx)).add
      contMDiffAt_const).congr_of_eventuallyEq he).contMDiffWithinAt
  · obtain ⟨W, f, hx, hf, he⟩ := hloc x
    rw [hf.eq_differential x hx]
    change _ = mfderiv (𝓡 2) 𝓘(ℝ, ℂ) F x
    rw [he.mfderiv_eq]
    exact (((hf.mdifferentiableAt hx).hasMFDerivAt.add
      (hasMFDerivAt_const (I := 𝓡 2) (F x - f x) x)).mfderiv.trans (add_zero _)).symm

/-- The value of the period cochain on the simplex of a path. -/
theorem IsClosedField.periodCocycle_ofPath (h : IsClosedField θ) {a b : X} (p : Path a b) :
    (h.periodCocycle : singularCochain X ℂ 1) (SingularSimplex.ofPath p) =
      (h.periods.toFun p).toAdd := by
  rw [← Hurewicz.pathSimplex_eq_ofPath, h.periodCocycle_pathSimplex]

/-- **A closed form without periods along loops is exact.** -/
theorem IsClosedField.exists_isPrimitiveOn_univ (h : IsClosedField θ)
    (h0 : ∀ (x : X) (γ : Path x x), (h.periods.toFun γ).toAdd = 0) :
    ∃ F, IsPrimitiveOn θ univ F := by
  obtain ⟨ψ, hψ⟩ := SingularCochain.mem_oneCoboundaries.1
    (SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero
      ⟨_, (singularCocycles_one_eq ℤ X ℂ).le h.periodCocycle.2⟩
      fun x γ => (h.periodCocycle_ofPath γ).trans (h0 x γ))
  refine ⟨fun x => ψ (SingularSimplex.ofMap (ContinuousMap.const _ x)),
    h.isPrimitiveOn_univ fun {a b} p => ?_⟩
  rw [← h.periodCocycle_ofPath, hψ]
  exact congrArg₂ (fun u v => ψ u - ψ v) (SingularSimplex.δ_zero_ofPath p)
    (SingularSimplex.δ_one_ofPath p)

end Primitives

variable {S : BordismB.ClosedOrientedManifold 2} {η θ : CovectorField S.carrier}

/-- A coboundary vanishes on loops. -/
theorem apply_ofPath_eq_zero_of_mem_coboundaries {X : Type} [TopologicalSpace X] {A : Type}
    [AddCommGroup A] {φ : singularCochain X A 1} (hφ : φ ∈ singularCoboundariesB ℤ X A 1) {x : X}
    (γ : Path x x) : φ (SingularSimplex.ofPath γ) = 0 := by
  obtain ⟨ψ, hψ⟩ := SingularCochain.mem_oneCoboundaries.1
    ((singularCoboundaries_one_eq ℤ X A).le hφ)
  rw [hψ, SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath, sub_self]

/-- The periods of the form of a class along loops are the values of every cocycle of the class. -/
theorem IsClassForm.toAdd_periods_loop {a : singularCohomologyB ℤ S.carrier ℤ 1}
    (h : IsClassForm a η) {α : singularCocyclesB ℤ S.carrier ℤ 1}
    (hα : Submodule.Quotient.mk α = a) {x : S.carrier} (γ : Path x x) :
    (h.closed.periods.toFun γ).toAdd =
      (((α : singularCochain S.carrier ℤ 1) (SingularSimplex.ofPath γ) : ℤ) : ℂ) := by
  obtain ⟨α', hα', hc⟩ := h.exists_cocycle
  have h1 := apply_ofPath_eq_zero_of_mem_coboundaries hc γ
  rw [Pi.sub_apply, sub_eq_zero, h.closed.periodCocycle_ofPath] at h1
  rw [h1]
  refine congrArg (Int.cast : ℤ → ℂ) (sub_eq_zero.1 ?_)
  exact apply_ofPath_eq_zero_of_mem_coboundaries
    (singularCohomologyB.mk_eq_mk_iff.1 (hα'.trans hα.symm)) γ

/-- **Only the zero class has an exact form.** -/
theorem IsClassForm.eq_zero_of_isPrimitiveOn {a : singularCohomologyB ℤ S.carrier ℤ 1}
    {F : S.carrier → ℂ} (h : IsClassForm a η) (hF : IsPrimitiveOn η univ F) : a = 0 := by
  obtain ⟨α, hα⟩ := singularCohomologyB.exists_mk_eq a
  have h0 : ∀ (x : S.carrier) (γ : Path x x),
      (α : singularCochain S.carrier ℤ 1) (SingularSimplex.ofPath γ) = 0 := fun x γ => by
    have e := (h.toAdd_periods_loop hα γ).symm.trans
      (h.closed.toAdd_periods_eq_sub hF γ fun _ => mem_univ _)
    rw [sub_self] at e
    exact_mod_cast e
  rw [← hα]
  exact (Submodule.Quotient.mk_eq_zero _).2 ((singularCoboundaries_one_eq ℤ S.carrier ℤ).ge
    ((SingularCochain.mem_oneCoboundariesSubmodule ℤ).2
      (SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero
        ⟨_, (singularCocycles_one_eq ℤ S.carrier ℤ).le α.2⟩ h0)))

/-- The periods on loops of a closed form are finitely generated: they are integral combinations
of the values of finitely many cocycles, with coefficients periods of the form. -/
theorem IsClosedField.exists_periods_eq_sum (h : IsClosedField θ) :
    ∃ (m : ℕ) (r : Fin m → ℂ) (α : Fin m → singularCocyclesB ℤ S.carrier ℤ 1),
      (∀ k, r k ∈ Submodule.span ℤ {z : ℂ | ∃ x, ∃ γ : Path x x,
        z = (h.periods.toFun γ).toAdd}) ∧
      ∀ (x : S.carrier) (γ : Path x x), (h.periods.toFun γ).toAdd =
        ∑ k, r k *
          (((α k : singularCochain S.carrier ℤ 1) (SingularSimplex.ofPath γ) : ℤ) : ℂ) := by
  classical
  set P : Set ℂ := {z : ℂ | ∃ x, ∃ γ : Path x x, z = (h.periods.toFun γ).toAdd}
  set G : Submodule ℤ ℂ := Submodule.span ℤ P
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 2) S.carrier
  have := hN.1 1
  set K := singularCohomologyB.kronecker ℤ S.carrier ℂ 1 (Submodule.Quotient.mk h.periodCocycle)
  have hG : G ≤ LinearMap.range K := Submodule.span_le.2 <| by
    rintro _ ⟨x, γ, rfl⟩
    obtain ⟨z, -, hz⟩ := singularCohomologyB.kronecker_mk_ofPath ℤ h.periodCocycle γ
    exact ⟨_, hz.trans (h.periodCocycle_ofPath γ)⟩
  have : Module.Finite ℤ (LinearMap.range K) := Module.Finite.range K
  have : Module.Finite ℤ G :=
    Module.Finite.of_injective (Submodule.inclusion hG) (Submodule.inclusion_injective hG)
  have : Module.Free ℤ G := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ G
  -- base paths and the cochain with values in `G`
  let base : S.carrier → S.carrier := fun y => Quotient.out (Quotient.mk (pathSetoid S.carrier) y)
  let p : ∀ y : S.carrier, Path (base y) y := fun y =>
    (Quotient.mk_out (s := pathSetoid S.carrier) y).somePath
  set ψ : singularCochain S.carrier ℂ 0 := fun v =>
    -(h.periods.toFun (p (SingularSimplex.toMap v default))).toAdd
  set c' : singularCochain S.carrier ℂ 1 := h.periodCocycle.1 + singularCoboundary ℤ S.carrier ℂ 0 ψ
  have hc' : ∀ {a d : S.carrier} (γ : Path a d), c' (SingularSimplex.ofPath γ) =
      (h.periods.toFun γ).toAdd +
        ((h.periods.toFun (p a)).toAdd - (h.periods.toFun (p d)).toAdd) := fun {a d} γ => by
    simp only [c', Pi.add_apply]
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two]
    rw [h.periodCocycle_ofPath]
    congr 1
    have hψ : ∀ x, ψ (SingularSimplex.vertexAt x) = -(h.periods.toFun (p x)).toAdd := fun x =>
      congrArg (fun y => -(h.periods.toFun (p y)).toAdd)
        (show SingularSimplex.toMap (SingularSimplex.vertexAt x) default = x by
          simp [SingularSimplex.vertexAt])
    rw [SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath, hψ, hψ]
    simp
    ring
  have hcG : ∀ e, c' e ∈ G := fun e => by
    obtain ⟨a, d, γ, rfl⟩ : ∃ (a d : S.carrier) (γ : Path a d), SingularSimplex.ofPath γ = e :=
      ⟨_, _, SingularSimplex.edgePath e, SingularSimplex.ofPath_edgePath e⟩
    have hbase : base a = base d :=
      congrArg Quotient.out (Quotient.sound (s := pathSetoid S.carrier) ⟨γ⟩)
    refine Submodule.subset_span ⟨base a, ((p a).trans γ).trans ((p d).symm.cast rfl hbase), ?_⟩
    have hsymm : h.periods.toFun (p d).symm = (h.periods.toFun (p d))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by
        rw [← h.periods.map_trans,
          h.periods.map_homotopic ⟨(Path.Homotopy.reflTransSymm (p d)).symm⟩,
          h.periods.map_refl])
    rw [hc', h.periods.map_trans, h.periods.map_trans, toAdd_mul, toAdd_mul,
      PathTransport.map_cast, hsymm, toAdd_inv]
    ring
  let α : Fin (Module.finrank ℤ G) → singularCochain S.carrier ℤ 1 :=
    fun k e => b.coord k ⟨c' e, hcG e⟩
  have hα : ∀ k, α k ∈ singularCocyclesB ℤ S.carrier ℤ 1 := fun k => by
    refine mem_singularCocycles_iff.2 (funext fun σ => ?_)
    have h1 : ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        (⟨c' ((TopCat.toSSet.obj (TopCat.of S.carrier)).δ i σ), hcG _⟩ : G) = 0 := by
      refine Subtype.ext ?_
      have hcyc : singularCoboundary ℤ S.carrier ℂ 1 c' = 0 := by
        rw [map_add, mem_singularCocycles.1 h.periodCocycle.2, zero_add]
        exact singularCoboundary_singularCoboundary (R := ℤ) 0 ψ
      have e := congrFun hcyc σ
      rw [singularCoboundary_apply_eq_sum] at e
      simpa using e
    rw [singularCoboundary_apply_eq_sum]
    have h2 := congrArg (b.coord k) h1
    rw [map_sum, map_zero] at h2
    simp only [map_zsmul] at h2
    exact h2
  refine ⟨_, fun k => (b k : ℂ), fun k => ⟨α k, hα k⟩, fun k => (b k).2, fun x γ => ?_⟩
  have e : (h.periods.toFun γ).toAdd = c' (SingularSimplex.ofPath γ) := by
    rw [hc', sub_self, add_zero]
  rw [e]
  conv_lhs => rw [show c' (SingularSimplex.ofPath γ) =
    ((⟨c' (SingularSimplex.ofPath γ), hcG _⟩ : G) : ℂ) from rfl, ← b.sum_repr ⟨_, hcG _⟩]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Submodule.coe_smul, zsmul_eq_mul, mul_comm]
  rfl

/-- A combination of closed forms is closed, with the combined periods. -/
theorem exists_closed_sum {ι : Type*} (s : Finset ι) (r : ι → ℂ) {ξ : ι → CovectorField S.carrier}
    (hξ : ∀ k, IsClosedField (ξ k)) :
    ∃ h : IsClosedField (∑ k ∈ s, r k • ξ k), ∀ {a b : S.carrier} (p : Path a b),
      (h.periods.toFun p).toAdd = ∑ k ∈ s, r k * ((hξ k).periods.toFun p).toAdd := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨IsClosedField.zero, fun p => ?_⟩
    refine (IsClosedField.toAdd_periods_eq_sub _ (U := univ) (f := fun _ => 0) ?_ p
      fun _ => mem_univ _).trans (sub_self _)
    exact ⟨isOpen_univ, contMDiffOn_const, fun _ _ => mfderiv_const.symm⟩
  | insert k s hk ih =>
    obtain ⟨h, hp⟩ := ih
    simp only [Finset.sum_insert hk]
    exact ⟨((hξ k).smul (r k)).add h, fun p => by
      rw [((hξ k).smul (r k)).toAdd_periods_add h, (hξ k).toAdd_periods_smul, hp]⟩

/-- **Spanning**: a closed real form is a real combination of forms of classes up to an exact
form. -/
theorem exists_sum_isClassForm (h : IsClosedField θ) (hr : ∀ x v, (θ x v).im = 0) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (a : Fin m → singularCohomologyB ℤ S.carrier ℤ 1)
      (η : Fin m → CovectorField S.carrier) (F : S.carrier → ℂ),
      (∀ k, IsClassForm (a k) (η k)) ∧
        IsPrimitiveOn (θ - ∑ k, (r k : ℂ) • η k) univ F := by
  obtain ⟨m, r, α, hrmem, hsum⟩ := h.exists_periods_eq_sum
  have him : ∀ (x y : S.carrier) (p : Path x y), (h.periods.toFun p).toAdd.im = 0 := by
    intro x y p
    have hc : h.periods = h.periods.map (AddMonoidHom.toMultiplicative
        (starRingEnd ℂ).toAddMonoidHom) := by
      refine h.periods_eq fun x => ?_
      obtain ⟨U, f, hxU, hf⟩ := h x
      have e : (fun x => Complex.conjCLE.toContinuousLinearMap.comp (θ x)) = θ :=
        funext fun x => ContinuousLinearMap.ext fun v => Complex.conj_eq_iff_im.2 (hr x v)
      refine ⟨U, _, hxU, e ▸ hf.conj, fun d d' q hq => ?_⟩
      change (AddMonoidHom.toMultiplicative (starRingEnd ℂ).toAddMonoidHom) (h.periods.toFun q) = _
      rw [h.isPotentialOn_periods hf q hq, map_mul, map_inv]
      rfl
    exact Complex.conj_eq_iff_im.1 (congrArg (fun τ : PathTransport S.carrier (Multiplicative ℂ) =>
      (τ.toFun p).toAdd) hc).symm
  have hre : ∀ k, ((r k).re : ℂ) = r k := fun k => by
    refine Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 ?_)
    refine Submodule.span_induction (p := fun z _ => z.im = 0) ?_ rfl
      (fun u v _ _ hu hv => by rw [Complex.add_im, hu, hv, add_zero])
      (fun n u _ hu => by rw [zsmul_eq_mul, Complex.mul_im]; simp [hu]) (hrmem k)
    rintro _ ⟨x, γ, rfl⟩
    exact him x x γ
  choose η hη using fun k => exists_isClassForm (Submodule.Quotient.mk (α k) :
    singularCohomologyB ℤ S.carrier ℤ 1)
  obtain ⟨hs, hsp⟩ := exists_closed_sum Finset.univ (fun k => -((r k).re : ℂ))
    fun k => (hη k).closed
  have e : θ - ∑ k, ((r k).re : ℂ) • η k = θ + ∑ k, (-((r k).re : ℂ)) • η k := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg (θ + ·) (Finset.sum_congr rfl fun k _ =>
      funext fun x => (neg_smul ((r k).re : ℂ) (η k x)).symm)
  refine ⟨m, fun k => (r k).re, fun k => Submodule.Quotient.mk (α k), η, ?_⟩
  rw [e]
  obtain ⟨F, hF⟩ := (h.add hs).exists_isPrimitiveOn_univ fun x γ => by
    rw [h.toAdd_periods_add hs, hsp, hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(hη k).toAdd_periods_loop rfl, hre]
    ring
  exact ⟨F, hη, hF⟩

end FarTopology.ConformalBlocks

end
