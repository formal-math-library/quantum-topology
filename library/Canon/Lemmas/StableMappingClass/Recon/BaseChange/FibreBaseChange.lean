/-
Base change along fibres spanned by classes of the total space.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.FibreSpanning
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Acyclic
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Graph
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Value
import Canon.Lemmas.StableMappingClass.Recon.Detection.StratumClass
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Basic

/-!
# Base change

For a commutative square `f g' = g f'` of `f : X → Y` and `g : P → Y`, the value
`∫_P g^*(f_* a) γ` and the value `∫ g'^* a · f'^* γ` on the corner both are functionals of the
classes near the fibre product.  When near the fibres over `P` the classes of degree above two
vanish and, off a set covered by hyperplanes, those of degree two are spanned by classes `e i`
of `X`, the two functionals agree as soon as base change holds for the `e i`.

## Main results

* `StableMappingClass.Recon.isPushforward_pullback_of_fibreSpan`.
-/

open AlgebraicTopology Set Topology DirectSum ModuliIntersectionData
open StableMappingClass.Moduli

universe u w

noncomputable section

namespace StableMappingClass.Recon

variable {X Y P W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace W]

/-- The class of a cross term on the product with its factors exchanged. -/
theorem of_mk_transport_crossMap {ι : Type w} (e : ι → singularCocyclesB ℂ X ℂ 2) (i : ι) {m : ℕ}
    (v : singularCocyclesB ℂ P ℂ m)
    (h : singularCochainTransport ℂ (ContinuousMap.prodSwap : C(X × P, P × X)) (2 + m)
      ((crossMap e i).toFun m v.1) ∈ singularCocyclesB ℂ (X × P) ℂ (2 + m)) :
    ComplexCohomology.of (2 + m) (Submodule.Quotient.mk ⟨_, h⟩) =
      pullFst (Y := P) (ComplexCohomology.of 2 (Submodule.Quotient.mk (e i))) *
        pullSnd (X := X) (ComplexCohomology.of m (Submodule.Quotient.mk v)) := by
  obtain ⟨c, hc, hmul⟩ := exists_of_mul_of_mk rfl
    (singularCocycleMap ℂ ℂ 2 (⟨Prod.fst, continuous_fst⟩ : C(X × P, X)) (e i))
    (singularCocycleMap ℂ ℂ m (⟨Prod.snd, continuous_snd⟩ : C(X × P, P)) v)
  rw [pullFst, pullSnd, pullback_of_mk, pullback_of_mk, hmul]
  refine congrArg (fun c => ComplexCohomology.of (2 + m) (Submodule.Quotient.mk c)) (Subtype.ext ?_)
  rw [hc]
  show singularCochainTransport ℂ _ (2 + m) (cochainCupAux (LinearMap.mul ℂ ℂ) 2 m (2 + m)
      (singularCochainTransport ℂ _ 2 (e i).1) (singularCochainTransport ℂ _ m v.1)) = _
  rw [singularCochainTransport_cochainCupAux, singularCochainTransport_comp,
    singularCochainTransport_comp, singularCochainTransport_eq_map,
    singularCochainTransport_eq_map]
  rfl

variable [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] [T2Space P] [CompactSpace P]
  {dX dY d : ℕ} {wX : X → ℕ} {cX : X → OrbifoldChart dX X} {wY : Y → ℕ}
  {cY : Y → OrbifoldChart dY Y} {wP : P → ℕ} {cP : P → OrbifoldChart (d + 1) P}
  {ι : Type w} [Fintype ι] {e : ι → singularCocyclesB ℂ X ℂ 2}

/-- **Base change.**  It holds for every class when it holds for the classes spanning the
fibres. -/
theorem isPushforward_pullback_of_fibreSpan [ConnectedSpace Y] [ConnectedSpace P]
    (hX : IsOrbifoldAtlas wX cX) (hY : IsOrbifoldAtlas wY cY) (hP : IsOrbifoldAtlas wP cP)
    (hdY : dY ≠ 0) (hdX : dX = dY + 1) (hP0 : hP.integral ≠ 0) {f : C(X, Y)} {g : C(P, Y)}
    {f' : C(W, P)} {g' : C(W, X)} (hcomm : ∀ z, f (g' z) = g (f' z))
    {J : ComplexCohomology W →ₗ[ℂ] ℂ}
    (hJ : ∀ n ≠ 2 + 2 * (d + 1), ∀ c : singularCohomologyB ℂ W ℂ n,
      J (ComplexCohomology.of n c) = 0)
    {Z : Set P} (hZ : IsClosed Z) (hcov : IsHyperplaneCovered cP Z)
    (hfib : FibreBound {z : P × X | g z.1 = f z.2} univ 3)
    (hspan : FibreSpan {z : P × X | g z.1 = f z.2} Zᶜ fun i => (e i).1)
    {b : ι → ComplexCohomology Y}
    (hb : ∀ i, IsPushforward f hX.integral hY.integral
      (ComplexCohomology.of 2 (Submodule.Quotient.mk (e i))) (b i))
    (hbase : ∀ i, IsPushforward f' J hP.integral
      (ComplexCohomology.pullback g' (ComplexCohomology.of 2 (Submodule.Quotient.mk (e i))))
      (ComplexCohomology.pullback g (b i)))
    {a : ComplexCohomology X} {β : ComplexCohomology Y}
    (hab : IsPushforward f hX.integral hY.integral a β) :
    IsPushforward f' J hP.integral (ComplexCohomology.pullback g' a)
      (ComplexCohomology.pullback g β) := by
  classical
  obtain ⟨D, hD, hloc, hdeg⟩ := exists_fibreProductFunctional hX hY hP hdY hP0 f g
  let h : C(W, X × P) := g'.prodMk f'
  let E : ComplexCohomology (X × P) →ₗ[ℂ] ℂ :=
    D - J.comp (ComplexCohomology.pullback h).toLinearMap
  have hcross : ∀ (x : ComplexCohomology X) (γ : ComplexCohomology P),
      ComplexCohomology.pullback h (pullFst (Y := P) x * pullSnd (X := X) γ) =
        ComplexCohomology.pullback g' x * ComplexCohomology.pullback f' γ := fun x γ => by
    rw [map_mul]
    exact congrArg₂ (· * ·) (singularCohomologyRingMap_map ℂ _ h x)
      (singularCohomologyRingMap_map ℂ _ h γ)
  suffices hE : ∀ c, E c = 0 by
    intro γ
    have := hE (pullFst (Y := P) a * pullSnd (X := X) γ)
    rw [show E (pullFst (Y := P) a * pullSnd (X := X) γ) =
      D (pullFst (Y := P) a * pullSnd (X := X) γ) -
        J (ComplexCohomology.pullback h (pullFst (Y := P) a * pullSnd (X := X) γ)) from rfl,
      hcross, hD a β hab, sub_eq_zero] at this
    exact this
  -- both functionals live near the fibre product
  have hElocal : ∀ N : Set (X × P), IsOpen N → {z | f z.1 = g z.2} ⊆ N → ∀ c,
      ComplexCohomology.pullback ((ContinuousMap.id (X × P)).restrict N) c = 0 → E c = 0 := by
    intro N hN hSN c hc
    have hpull : ComplexCohomology.pullback h c = 0 := by
      let h₀ : C(W, N) := ⟨fun z => ⟨h z, hSN (hcomm z)⟩, h.continuous.subtype_mk _⟩
      rw [show h = ((ContinuousMap.id (X × P)).restrict N).comp h₀ from
          ContinuousMap.ext fun _ => rfl,
        ← singularCohomologyRingMap_map]
      exact (congrArg _ hc).trans (map_zero _)
    show D c - J (ComplexCohomology.pullback h c) = 0
    rw [hloc N hN hSN c hc, hpull, map_zero, sub_zero]
  have hX' := fun x : X => isLocallyContractibleAt_of_isOrbifoldAtlas hX x
  intro c
  induction c using DirectSum.induction_on with
  | zero => exact map_zero E
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | of n x =>
    change E (ComplexCohomology.of n x) = 0
    by_cases hn : n = 2 + (2 * d + 1 + 1)
    swap
    · show D (ComplexCohomology.of n x) -
        J (ComplexCohomology.pullback h (ComplexCohomology.of n x)) = 0
      rw [hdeg n (by omega) x, show ComplexCohomology.pullback h (ComplexCohomology.of n x) =
        ComplexCohomology.of n (singularCohomologyB.map ℂ ℂ n h x) from
          singularCohomologyRingMap_of ℂ h n x, hJ n (by omega), sub_zero]
    subst hn
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
    let sw : C(P × X, X × P) := ContinuousMap.prodSwap
    let ws : C(X × P, P × X) := ContinuousMap.prodSwap
    have hu : IsClosedNear {z : P × X | g z.1 = f z.2}
        (singularCochainTransport ℂ sw (2 + (2 * d + 1 + 1)) φ.1) :=
      ⟨univ, isOpen_univ, subset_univ _, isRelCocycleOn_univ_iff.2 (by
        rw [← singularCochainTransport_singularCoboundary, LinearMap.mem_ker.1 φ.2, map_zero]
        exact isVanishingOn_zero _ _)⟩
    obtain ⟨v, hv, hnull⟩ := exists_crossSum_isNullNear (e := e) hP hX'
      (isClosed_eq (g.continuous.comp continuous_fst) (f.continuous.comp continuous_snd))
      hZ hcov hfib hspan hu
    have hterm : ∀ i, singularCochainTransport ℂ ws (2 + (2 * d + 1 + 1))
        ((crossMap e i).toFun (2 * d + 1 + 1) (v i)) ∈
          singularCocyclesB ℂ (X × P) ℂ (2 + (2 * d + 1 + 1)) := fun i => by
      have h1 := (crossMap e i).coboundary (2 * d + 1 + 1) (v i)
      rw [hv i, map_zero, zero_sub, preimage_univ] at h1
      have h2 := isVanishingOn_univ_iff.1 h1
      rw [neg_eq_zero] at h2
      refine LinearMap.mem_ker.2 ?_
      rw [← singularCochainTransport_singularCoboundary]
      exact (congrArg _ h2).trans (map_zero _)
    let T : ι → singularCocyclesB ℂ (X × P) ℂ (2 + (2 * d + 1 + 1)) := fun i => ⟨_, hterm i⟩
    let Λ : singularCocyclesB ℂ (X × P) ℂ (2 + (2 * d + 1 + 1)) →ₗ[ℂ] ℂ :=
      E.comp ((ComplexCohomology.of (X := X × P) (2 + (2 * d + 1 + 1))).comp (Submodule.mkQ _))
    have hT : ∀ i, Λ (T i) = 0 := fun i => by
      show E (ComplexCohomology.of _ (Submodule.Quotient.mk ⟨_, hterm i⟩)) = 0
      rw [of_mk_transport_crossMap e i ⟨v i, LinearMap.mem_ker.2 (hv i)⟩ (hterm i)]
      show D _ - J (ComplexCohomology.pullback h _) = 0
      rw [hcross, hD _ _ (hb i), hbase i, sub_self]
    have hdiff : Λ (φ - ∑ i, T i) = 0 := by
      obtain ⟨N, hN, hSN, hk⟩ := hnull.transport ws
      refine hElocal N hN (fun z hz => hSN (show g z.2 = f z.1 from hz.symm)) _ ?_
      refine (singularCohomologyRingMap_of ℂ _ _ _).trans
        ((congrArg (ComplexCohomology.of _) ((map_restrict_mk_eq_zero_iff _ N).2 ?_)).trans
          (map_zero _))
      convert hk using 1
      rw [map_sub, singularCochainTransport_comp,
        show sw.comp ws = ContinuousMap.id (X × P) from ContinuousMap.ext fun _ => rfl,
        singularCochainTransport_id, crossSum, map_sum]
      exact congrArg (φ.1 - ·) (map_sum (Submodule.subtype _) T Finset.univ)
    rw [map_sub, map_sum, Finset.sum_eq_zero fun i _ => hT i, sub_zero] at hdiff
    exact hdiff

end StableMappingClass.Recon
