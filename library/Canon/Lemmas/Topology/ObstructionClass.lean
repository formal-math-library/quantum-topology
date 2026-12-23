import Canon.Lemmas.Bordism.FundamentalClassMap
import Canon.Lemmas.Topology.ClassifyingMap
import Canon.Topology.ObstructionClass

/-!
# The obstruction class of a principal bundle over a closed oriented manifold

## Main results

* `IsUniversalPrincipalBundle.exists_isObstructionClass`,
  `IsPrincipalBundle.IsObstructionClass.eq`: a principal bundle over a closed oriented manifold
  has exactly one obstruction class.
* `IsPrincipalBundle.IsObstructionClass.eq_map_fundamentalClass`,
  `IsPrincipalBundle.IsObstructionClass.eq_cycleClass`: it is the image of the fundamental class
  under every classifying map, and the class of the image of every fundamental cycle.
* `IsPrincipalBundle.IsObstructionClass.eq_zero_iff`,
  `IsPrincipalBundle.IsObstructionClass.nsmul_eq_zero_iff`: it vanishes exactly when the image
  of a fundamental cycle under a classifying map is the boundary of a singular chain of the
  classifying space, and `n` times it vanishes exactly when `n` copies of the image bound.
* `IsPrincipalBundle.IsObstructionClass.eq_zero_of_smul`: the obstruction class of a trivial
  bundle over a manifold of positive dimension vanishes.
* `IsPrincipalBundle.IsObstructionClass.ne_zero_of_isUniversalPrincipalBundle`,
  `IsPrincipalBundle.IsObstructionClass.nsmul_ne_zero_of_isUniversalPrincipalBundle`: no positive
  multiple of the obstruction class of a universal bundle over a non-empty closed manifold of
  positive dimension vanishes.
* `IsPrincipalBundle.IsObstructionClass.map`: a classifying map between two universal bundles
  carries the obstruction class to the obstruction class.
-/

open CategoryTheory AlgebraicTopology

namespace IsPrincipalBundle.IsObstructionClass

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {m : ℕ} {M : BordismB.ClosedOrientedManifold m} {P : Type*} [TopologicalSpace P]
  [MulAction G P] {p : P → M.carrier}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of BG)}

/-- The image of the fundamental class under a classifying map is the obstruction class. -/
theorem of_isClassifyingMap {γ : C(M.carrier, BG)} (hγ : IsClassifyingMap G π p γ) :
    IsObstructionClass G π M p
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom γ)).hom M.fundamentalClass) :=
  ⟨γ, hγ, rfl⟩

/-- The obstruction class is the image of the fundamental class under every classifying map of
the bundle: two classifying maps are homotopic, and induce the same map of homology. -/
theorem eq_map_fundamentalClass (h : IsObstructionClass G π M p c) {γ : C(M.carrier, BG)}
    (hγ : IsClassifyingMap G π p γ) :
    c = (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom γ)).hom M.fundamentalClass := by
  obtain ⟨γ', hγ', rfl⟩ := h
  rw [singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) m
    (f := TopCat.ofHom γ') (g := TopCat.ofHom γ) (hγ'.homotopic hγ)]

/-- A principal bundle over a closed oriented manifold has at most one obstruction class. -/
protected theorem eq
    {c' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)}
    (h : IsObstructionClass G π M p c) (h' : IsObstructionClass G π M p c') : c = c' := by
  obtain ⟨γ, hγ, rfl⟩ := h'
  exact h.eq_map_fundamentalClass hγ

/-- The obstruction class is the homology class of the image under a classifying map of every
fundamental cycle of the manifold. -/
theorem eq_cycleClass (h : IsObstructionClass G π M p c) {γ : C(M.carrier, BG)}
    (hγ : IsClassifyingMap G π p γ) {z : singularChain M.carrier m}
    (hz : Manifold.IsFundamentalCycle M.orientation z) :
    c = cycleClass ℤ (singularChainComplexB ℤ BG) m
      ((singularChainLinearEquivFinsupp ℤ BG m).symm (singularChainPush m γ z)) := by
  rw [h.eq_map_fundamentalClass hγ, M.fundamentalClass_eq_cycleClass hz]
  exact homologyMap_cycleClass_symm γ z hz.boundary_eq_zero

/-- **The obstruction class vanishes exactly when the image of a fundamental cycle under a
classifying map is the boundary of a singular chain of the classifying space.** -/
theorem eq_zero_iff (h : IsObstructionClass G π M p c) {γ : C(M.carrier, BG)}
    (hγ : IsClassifyingMap G π p γ) {z : singularChain M.carrier m}
    (hz : Manifold.IsFundamentalCycle M.orientation z) :
    c = 0 ↔ ∃ b : singularChain BG (m + 1),
      singularChainBoundary BG (m + 1) b = singularChainPush m γ z := by
  have hcyc : singularChainBoundary BG m (singularChainPush m γ z) = 0 := by
    rw [singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero]
  have h0 : singularChainBoundary BG m (0 : singularChain BG m) = 0 := map_zero _
  rw [h.eq_cycleClass hγ hz]
  have key := cycleClass_symm_eq_iff (singularChainPush m γ z) 0 hcyc h0
  rw [map_zero, cycleClass_zero, sub_zero] at key
  exact key

/-- **`n` times the obstruction class vanishes exactly when `n` copies of the image of a
fundamental cycle under a classifying map bound a singular chain of the classifying space.** -/
theorem nsmul_eq_zero_iff (h : IsObstructionClass G π M p c) {γ : C(M.carrier, BG)}
    (hγ : IsClassifyingMap G π p γ) {z : singularChain M.carrier m}
    (hz : Manifold.IsFundamentalCycle M.orientation z) (n : ℕ) :
    n • c = 0 ↔ ∃ b : singularChain BG (m + 1),
      singularChainBoundary BG (m + 1) b = n • singularChainPush m γ z := by
  have hcyc : singularChainBoundary BG m (singularChainPush m γ z) = 0 := by
    rw [singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero]
  have hcyc' : singularChainBoundary BG m ((n : ℤ) • singularChainPush m γ z) = 0 :=
    ((singularChainBoundary BG m).map_smul (n : ℤ) _).trans (by rw [hcyc, smul_zero])
  have h1 : cycleClass ℤ (singularChainComplexB ℤ BG) m
      ((singularChainLinearEquivFinsupp ℤ BG m).symm ((n : ℤ) • singularChainPush m γ z)) =
      n • c :=
    (congrArg (cycleClass ℤ (singularChainComplexB ℤ BG) m)
      ((singularChainLinearEquivFinsupp ℤ BG m).symm.map_smul (n : ℤ) _)).trans
    ((cycleClass_smul ℤ m (n : ℤ) _
      (isCycle_singularChainLinearEquivFinsupp_symm _ hcyc)).trans
    ((Nat.cast_smul_eq_nsmul ℤ n _).trans (congrArg (n • ·) (h.eq_cycleClass hγ hz)).symm))
  have key := cycleClass_symm_eq_iff ((n : ℤ) • singularChainPush m γ z) 0 hcyc' (map_zero _)
  rw [map_zero, cycleClass_zero, sub_zero, Nat.cast_smul_eq_nsmul ℤ] at key
  exact ⟨fun h0 => key.1 (h1.trans h0), fun hb => h1.symm.trans (key.2 hb)⟩

/-- The obstruction class of a trivial bundle over a manifold of positive dimension vanishes: a
trivial bundle, one whose total space has a continuous map to the group that carries the action
of `g` to left multiplication by `g`, is classified by a constant map, which factors through a
point. -/
theorem eq_zero_of_smul (h : IsObstructionClass G π M p c) (τ : C(P, G))
    (hτ : ∀ (g : G) (e : P), τ (g • e) = g * τ e) (hm : m ≠ 0) : c = 0 := by
  have hU : IsUniversalPrincipalBundle G π := by
    obtain ⟨γ, hγ, -⟩ := h
    exact hγ.1
  have hp : IsPrincipalBundle G p := by
    obtain ⟨γ, hγ, -⟩ := h
    exact hγ.2.1
  have hE : ContractibleSpace EG := hU.2.2.2.2
  obtain ⟨y⟩ := (inferInstance : PathConnectedSpace EG).nonempty
  rw [h.eq_map_fundamentalClass (hU.isClassifyingMap_const hp τ hτ y)]
  exact singularHomologyFunctor_map_const_apply hm (π y) M.fundamentalClass

/-- A classifying map between two universal bundles carries the obstruction class of a bundle
with respect to the first to its obstruction class with respect to the second. -/
theorem map (h : IsObstructionClass G π M p c) {EG' : Type*} {BG' : Type} [TopologicalSpace EG']
    [TopologicalSpace BG'] [MulAction G EG'] {π' : EG' → BG'} {β : C(BG, BG')}
    (hβ : IsClassifyingMap G π' π β) :
    IsObstructionClass G π' M p
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom β)).hom c) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨-, hp, f, hf, hc⟩ := hγ
  refine ⟨β.comp γ, hβ.comp hp f hf γ hc, ?_⟩
  have hfac : TopCat.ofHom (β.comp γ) = TopCat.ofHom γ ≫ TopCat.ofHom β := rfl
  rw [hfac, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

end IsPrincipalBundle.IsObstructionClass

namespace IsUniversalPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {m : ℕ} {M : BordismB.ClosedOrientedManifold m} {P : Type*} [TopologicalSpace P]
  [MulAction G P] {p : P → M.carrier}

/-- A principal bundle over a closed oriented manifold has an obstruction class. -/
theorem exists_isObstructionClass (h : IsUniversalPrincipalBundle G π)
    (hp : IsPrincipalBundle G p) :
    ∃ c, IsPrincipalBundle.IsObstructionClass G π M p c := by
  obtain ⟨γ, hγ⟩ := h.exists_isClassifyingMap hp
  exact ⟨_, .of_isClassifyingMap hγ⟩

end IsUniversalPrincipalBundle

namespace IsPrincipalBundle.IsObstructionClass

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {d : ℕ} {M : BordismB.ClosedOrientedManifold (d + 1)} {P : Type*} [TopologicalSpace P]
  [MulAction G P] {p : P → M.carrier}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of BG)}

/-- No positive multiple of the obstruction class of a universal principal bundle over a
non-empty closed oriented manifold of positive dimension vanishes: its classifying map is a
homotopy equivalence, and no positive multiple of the fundamental class is zero. -/
theorem nsmul_ne_zero_of_isUniversalPrincipalBundle [Nonempty M.carrier]
    (h : IsObstructionClass G π M p c) (hp : IsUniversalPrincipalBundle G p) {n : ℕ}
    (hn : n ≠ 0) : n • c ≠ 0 := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨e, rfl⟩ := hγ.exists_homotopyEquiv hp
  intro h0
  have h1 : singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) (d + 1) e
      (n • M.fundamentalClass) = 0 := (map_nsmul _ _ _).trans h0
  exact M.nsmul_fundamentalClass_ne_zero hn ((LinearEquiv.map_eq_zero_iff _).1 h1)

/-- The obstruction class of a universal principal bundle over a non-empty closed oriented
manifold of positive dimension does not vanish. -/
theorem ne_zero_of_isUniversalPrincipalBundle [Nonempty M.carrier]
    (h : IsObstructionClass G π M p c) (hp : IsUniversalPrincipalBundle G p) : c ≠ 0 := fun h0 =>
  h.nsmul_ne_zero_of_isUniversalPrincipalBundle hp one_ne_zero ((one_nsmul c).trans h0)

end IsPrincipalBundle.IsObstructionClass

namespace IsPrincipalBundle.IsObstructionClass

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {P : Type*} [TopologicalSpace P] [MulAction G P]

/-- In dimension zero, the obstruction class of a principal bundle over the positive point pairs
to `1` with the constant cocycle `1` of the classifying space: it is the class of a point. -/
theorem kronecker_one_of_point {p : P → BordismB.point.carrier}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)}
    (h : IsObstructionClass G π BordismB.point p c)
    (h1 : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ BG ℤ 0) :
    singularCohomologyB.kronecker ℤ BG ℤ 0 (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩) c = 1 := by
  obtain ⟨γ, -, rfl⟩ := h
  exact BordismB.kronecker_one_map_fundamentalClass_point γ h1

/-- No positive multiple of the obstruction class of a principal bundle over the positive point
vanishes. -/
theorem nsmul_ne_zero_of_point {p : P → BordismB.point.carrier}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)}
    (h : IsObstructionClass G π BordismB.point p c) {n : ℕ} (hn : n ≠ 0) : n • c ≠ 0 := by
  intro h0
  have h1 : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ BG ℤ 0 :=
    (mem_singularCocycles_zero_iff (R := ℤ) (X := BG) (A := ℤ)).2 fun _ _ _ => rfl
  have h2 := congrArg
    (singularCohomologyB.kronecker ℤ BG ℤ 0 (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩)) h0
  rw [map_nsmul, h.kronecker_one_of_point h1, map_zero] at h2
  exact hn (by simpa using h2)

/-- Reversing the orientation of the manifold changes the sign of the obstruction class. -/
theorem reverse_iff {m : ℕ} {M : BordismB.ClosedOrientedManifold m} {p : P → M.carrier}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)} :
    IsObstructionClass G π M.reverse p c ↔ IsObstructionClass G π M p (-c) := by
  have key : ∀ γ : C(M.carrier, BG),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom γ)).hom M.reverse.fundamentalClass =
      -(((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom γ)).hom M.fundamentalClass := fun γ => by
    rw [← map_neg]
    exact congrArg _ M.fundamentalClass_reverse
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, neg_eq_iff_eq_neg.2 (key γ)⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨γ, hγ, (neg_eq_iff_eq_neg.1 h).trans (key γ).symm⟩

end IsPrincipalBundle.IsObstructionClass

namespace IsPrincipalBundle.IsObstructionClass

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {m : ℕ} {M : BordismB.ClosedOrientedManifold m} {P : Type*} [TopologicalSpace P]
  [MulAction G P] {p : P → M.carrier}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of BG)}

/-- Isomorphic principal bundles have the same obstruction class. -/
theorem of_homeomorph (h : IsObstructionClass G π M p c) {P' : Type*} [TopologicalSpace P']
    [MulAction G P'] {p' : P' → M.carrier} (hp' : IsPrincipalBundle G p') (Φ : P' ≃ₜ P)
    (hΦ : ∀ (g : G) (e : P'), Φ (g • e) = g • Φ e) (hpΦ : ∀ e : P', p (Φ e) = p' e) :
    IsObstructionClass G π M p' c := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨γ, hγ.comp hp' ⟨Φ, Φ.continuous⟩ hΦ (ContinuousMap.id M.carrier) hpΦ, rfl⟩

/-- A classifying map between two universal bundles induces an injective map of homology: the
vanishing of the obstruction class does not depend on the universal bundle. -/
theorem map_eq_zero_iff (hπ : IsUniversalPrincipalBundle G π) {EG' : Type*} {BG' : Type}
    [TopologicalSpace EG'] [TopologicalSpace BG'] [MulAction G EG'] {π' : EG' → BG'}
    {β : C(BG, BG')} (hβ : IsClassifyingMap G π' π β) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom β)).hom c = 0 ↔ c = 0 := by
  obtain ⟨e, rfl⟩ := hβ.exists_homotopyEquiv hπ
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) m
    e).map_eq_zero_iff

end IsPrincipalBundle.IsObstructionClass

namespace IsUniversalPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  [TopologicalSpace EG] [MulAction G EG] {m : ℕ} {M : BordismB.ClosedOrientedManifold m}
  {π : EG → M.carrier}

/-- The obstruction class of a universal principal bundle over a closed oriented manifold, with
respect to itself, is the fundamental class of the manifold. -/
theorem isObstructionClass_iff (h : IsUniversalPrincipalBundle G π)
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M.carrier)} :
    IsPrincipalBundle.IsObstructionClass G π M π c ↔ c = M.fundamentalClass := by
  have hid : (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ContinuousMap.id M.carrier))).hom
      M.fundamentalClass = M.fundamentalClass := by
    have h1 : TopCat.ofHom (ContinuousMap.id M.carrier) = 𝟙 (TopCat.of M.carrier) := rfl
    rw [h1, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply]
  constructor
  · intro hc
    exact (hc.eq_map_fundamentalClass h.isClassifyingMap_id).trans hid
  · rintro rfl
    exact ⟨ContinuousMap.id M.carrier, h.isClassifyingMap_id, hid.symm⟩

end IsUniversalPrincipalBundle
