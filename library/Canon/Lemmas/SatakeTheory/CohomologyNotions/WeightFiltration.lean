import Canon.Lemmas.LanglandsSatake.Fibre.FlagLocusCells
import Canon.Lemmas.LanglandsSatake.Fibre.WeightBijOn
import Canon.Lemmas.LanglandsSatake.Fibre.WeightOutside
import Canon.Lemmas.LanglandsSatake.Semisimple.LevelWeights
import Canon.Lemmas.LanglandsSatake.Semisimple.SupportPairing
import Canon.Lemmas.SatakeTheory.CohomologyNotions.OppositeOrbits

/-!
# The two filtrations of the cohomology of a Satake module

For a Satake module `A` of level `N` the semi-infinite orbits `S_m` and the opposite ones `S_m⁻`
give filtrations of cohomology: the classes that vanish on the boundary of `S_m`, and those that
come from cohomology with support in the closure of `S_m⁻`. The first is the sum of the subspaces
of weight `l` with `l` not smaller than `m`, the second of those with `m ≤ l`. In degree `⟨2ρ, m⟩`
the classes of weight `m` are those with support in the closure of `S_m⁻`, and a complement of those
that vanish on the closure of `S_m`.

## Main definitions

* `SatakeTheory.supportedClasses`: the classes with support in a closed subset.
* `SatakeTheory.totalRestriction`: restriction to a closed subset.

## Main results

* `SatakeTheory.ker_totalRestriction_boundary`: the filtration by restriction.
* `SatakeTheory.mem_supportedClasses_closure_iff`: the filtration by support.
* `SatakeTheory.mem_closureWeightsTotal_iff_mem_supportedClasses`,
  `SatakeTheory.isCompl_closureWeights_ker`: they define the decomposition by weights.
-/

noncomputable section

universe u

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSatake HopfAlgebra

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

section Support

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The component of degree `e` of a class of the total cohomology. -/
def cohomologyComponent (e : ℤ) :
    (totalPointPushforward X).obj M →ₗ[k] (pointPushforward X e).obj M :=
  DirectSum.component k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e

variable {X M} in
theorem cohomologyComponent_injective {x y : (totalPointPushforward X).obj M}
    (h : ∀ e, cohomologyComponent X M e x = cohomologyComponent X M e y) : x = y :=
  DFinsupp.ext h

theorem cohomologyComponent_lof_self (e : ℤ) (w : (pointPushforward X e).obj M) :
    cohomologyComponent X M e (DirectSum.lof k ℤ
      (fun e => ((pointPushforward X e).obj M : Type u)) e w) = w :=
  DirectSum.lof_apply (R := k) (M := fun e => ((pointPushforward X e).obj M : Type u)) e w

theorem cohomologyComponent_lof_of_ne {e e' : ℤ} (h : e' ≠ e) (w : (pointPushforward X e).obj M) :
    cohomologyComponent X M e' (DirectSum.lof k ℤ
      (fun e => ((pointPushforward X e).obj M : Type u)) e w) = 0 :=
  DirectSum.of_eq_of_ne (β := fun e => ((pointPushforward X e).obj M : Type u)) _ _ _ h

attribute [local instance] HasDerivedCategory.standard in
/-- The classes that come from cohomology with support in a closed subset: each component factors
through complexes that vanish on the complement. -/
def supportedClasses {T : Set X.left} (hT : IsClosed T) :
    AddSubgroup ((totalPointPushforward X).obj M) where
  carrier := {x | ∀ (e : ℤ) (n : ℕ) (m : {m : ℕ // (m : ℤ) = n + e}),
    cohomologyComponent X M e x n m ∈
      classesOutside ⟨Tᶜ, hT.isOpen_compl⟩ (structureModuleOfDim X n) M m.1}
  zero_mem' := fun _ _ _ => zero_mem _
  add_mem' := fun hx hy e n m => add_mem (hx e n m) (hy e n m)
  neg_mem' := fun hx e n m => neg_mem (hx e n m)

variable {X M}

theorem supportedClasses_mono {T T' : Set X.left} (hT : IsClosed T) (hT' : IsClosed T')
    (h : T ⊆ T') : supportedClasses X M hT ≤ supportedClasses X M hT' := fun _ hx e n m =>
  classesOutside_mono (Set.compl_subset_compl.2 h) _ _ _ (hx e n m)

variable (X M) [IsProper X.hom]

/-- Restriction of the total cohomology to a closed subset. -/
def totalRestriction {Z : Set X.left} (hZ : IsClosed Z) : (totalPointPushforward X).obj M →ₗ[k]
    DirectSum ℤ fun e => ((compactDeRham X hZ.isLocallyClosed e).obj M : Type u) :=
  DirectSum.lmap fun e => ((deRhamRestriction X hZ e).app M).hom

variable {X M}

/-- A class restricts to zero exactly if its components do. -/
theorem totalRestriction_eq_zero_iff {Z : Set X.left} (hZ : IsClosed Z)
    (x : (totalPointPushforward X).obj M) : totalRestriction X M hZ x = 0 ↔
      ∀ e, ((deRhamRestriction X hZ e).app M).hom (cohomologyComponent X M e x) = 0 :=
  ⟨fun h e => DFunLike.congr_fun h e, fun h => DFinsupp.ext h⟩

attribute [local instance] HasDerivedCategory.standard in
/-- Classes supported on a closed subset vanish on those that do not meet it. -/
theorem totalRestriction_eq_zero_of_disjoint {T Z : Set X.left} (hT : IsClosed T) (hZ : IsClosed Z)
    (h : Disjoint T Z) {x : (totalPointPushforward X).obj M} (hx : x ∈ supportedClasses X M hT) :
    totalRestriction X M hZ x = 0 := by
  refine (totalRestriction_eq_zero_iff hZ x).2 fun e => funext fun n => Subtype.ext
    (ofExt_eq_zero_of_forall hZ (cohomologyComponent X M e x n) fun m i hmi ψ => ?_)
  rw [← Ext.comp_assoc _ _ ψ (add_zero m.1) (zero_add i) (by omega),
    comp_restrictToClosed_eq_zero hZ (Set.subset_compl_iff_disjoint_left.2 h) _ (hx e n m),
    Ext.zero_comp]

/-- A class that vanishes on a closed subset vanishes on the smaller ones. -/
theorem totalRestriction_eq_zero_of_subset {Z Z' : Set X.left} (hZ : IsClosed Z) (hZ' : IsClosed Z')
    (h : Z' ⊆ Z) {x : (totalPointPushforward X).obj M} (hx : totalRestriction X M hZ x = 0) :
    totalRestriction X M hZ' x = 0 := by
  refine (totalRestriction_eq_zero_iff hZ' x).2 fun e => funext fun n => Subtype.ext
    (ofExt_eq_zero_of_forall hZ' (cohomologyComponent X M e x n) fun m i hmi ψ => ?_)
  have hf := isCanonical_extendByZeroTrans (R := differentialOperatorSheaf X) (M := M)
    (hZ := hZ.isLocallyClosed) (hZ' := hZ'.isLocallyClosed)
    (by rw [coborder_eq_univ_iff.2 hZ, coborder_eq_univ_iff.2 hZ']) (closure_mono h)
  rw [← hf.restrictToClosed_comp hZ hZ' h, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc _ _ ψ (zero_add 0) (zero_add i) (by omega)]
  exact comp_eq_zero_of_ofExt_eq_zero hZ (cohomologyComponent X M e x n)
    (congrArg Subtype.val (congrFun ((totalRestriction_eq_zero_iff hZ x).1 hx e) n)) m i hmi _

end Support

section Satake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) {P P' : BorelTorus k H X} {N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

variable (P N A) in
/-- Restriction of the component of degree `⟨2ρ, l⟩` to the closure of `S_l`. -/
def closureRestriction (l : X →+ ℤ) : (totalPointPushforward (ρ.latticeAmbient N k)).obj A →ₗ[k]
    (compactDeRham (ρ.latticeAmbient N k)
      (ρ.isClosed_semiInfiniteClosure P N l).isLocallyClosed (l P.twoRho)).obj A :=
  ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
    (l P.twoRho)).app A).hom ∘ₗ cohomologyComponent (ρ.latticeAmbient N k) A (l P.twoRho)

/-- A class of weight `l` has its only component in degree `⟨2ρ, l⟩`. -/
theorem mem_closureWeightsTotal_iff {l : X →+ ℤ}
    {x : (totalPointPushforward (ρ.latticeAmbient N k)).obj A} :
    x ∈ ρ.closureWeightsTotal P N l A ↔
      cohomologyComponent (ρ.latticeAmbient N k) A (l P.twoRho) x ∈ ρ.closureWeights P N l A ∧
        ∀ e, e ≠ l P.twoRho → cohomologyComponent (ρ.latticeAmbient N k) A e x = 0 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(congrArg (· ∈ ρ.closureWeights P N l A) (cohomologyComponent_lof_self _ _ _ w)).mpr hw,
      fun e he => cohomologyComponent_lof_of_ne _ _ he w⟩
  · rintro ⟨h, h0⟩
    refine ⟨_, h, cohomologyComponent_injective fun e => ?_⟩
    by_cases he : e = l P.twoRho
    · subst he
      exact cohomologyComponent_lof_self _ _ _ _
    · exact (cohomologyComponent_lof_of_ne _ _ he _).trans (h0 e he).symm

/-- Classes of weight `m` vanish in degree `⟨2ρ, l⟩` on the closure of `S_l` for `l ≠ m`. -/
theorem closureRestriction_eq_zero {l m : X →+ ℤ} (hlm : l ≠ m)
    {x : (totalPointPushforward (ρ.latticeAmbient N k)).obj A}
    (hx : x ∈ ρ.closureWeightsTotal P N m A) : closureRestriction ρ P N A l x = 0 := by
  obtain ⟨hw, h0⟩ := (mem_closureWeightsTotal_iff ρ).1 hx
  replace hw := hw.2
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker] at hw
  by_cases h : l P.twoRho = m P.twoRho
  · have key : ∀ e, e = m P.twoRho → ((deRhamRestriction (ρ.latticeAmbient N k)
        (ρ.isClosed_semiInfiniteClosure P N l) e).app A).hom (cohomologyComponent _ A e x) = 0 := by
      rintro _ rfl
      exact hw l hlm h
    exact key _ h
  · rw [closureRestriction, LinearMap.comp_apply, h0 _ h, map_zero]

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) (hA : ρ.IsSatakeModule P N A)
include hG hA

/-- A class that vanishes, in each degree, on the closures of the orbits of that degree is zero. -/
theorem eq_zero_of_closureRestriction {x : (totalPointPushforward (ρ.latticeAmbient N k)).obj A}
    (h : ∀ l, closureRestriction ρ P N A l x = 0) : x = 0 := by
  obtain ⟨-, hbij, f, hf⟩ := weightClauses hG ρ P N hA
  refine cohomologyComponent_injective fun e => (f e).injective (DFinsupp.ext ?_)
  rintro ⟨l, rfl⟩
  rw [map_zero, map_zero]
  exact (map_eq_zero_iff _ (hbij l).1).1 ((hf l _).trans (h l))

/-- **A class lies in the sum of the subspaces of some weights exactly if it vanishes, in their
degrees, on the closures of the orbits of the others.** -/
theorem mem_biSup_closureWeightsTotal_iff (I : (X →+ ℤ) → Prop)
    {x : (totalPointPushforward (ρ.latticeAmbient N k)).obj A} :
    x ∈ ⨆ (l) (_ : I l), ρ.closureWeightsTotal P N l A ↔
      ∀ l, ¬ I l → closureRestriction ρ P N A l x = 0 := by
  classical
  have hr : ∀ (J : (X →+ ℤ) → Prop) (l), ¬ J l →
      ⨆ (m) (_ : J m), ρ.closureWeightsTotal P N m A ≤
        LinearMap.ker (closureRestriction ρ P N A l) := fun J l hl =>
    iSup₂_le fun m hm y hy => closureRestriction_eq_zero ρ (fun h : l = m => hl (h ▸ hm)) hy
  refine ⟨fun hx l hl => hr I l hl hx, fun hx => ?_⟩
  have htop := (isInternal_closureWeightsTotal ρ P hG hA).submodule_iSup_eq_top
  rw [iSup_split _ I] at htop
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := x))
  suffices b = 0 by rwa [this, add_zero]
  refine eq_zero_of_closureRestriction ρ hG hA fun l => ?_
  by_cases hl : I l
  · exact hr (fun m => ¬ I m) l (not_not.2 hl) hb
  · have h := hx l hl
    rwa [map_add, show closureRestriction ρ P N A l a = 0 from hr I l hl ha, zero_add] at h

variable {ρ} (htorus : P'.torus = P.torus)
  (hneg : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots)
include htorus hneg

/-- Classes of weight `l` are supported on the closure of the opposite orbit of `l`. -/
theorem mem_supportedClasses_of_mem_closureWeightsTotal {l : X →+ ℤ}
    {x : (totalPointPushforward (ρ.latticeAmbient N k)).obj A}
    (hx : x ∈ ρ.closureWeightsTotal P N l A) : x ∈ supportedClasses (ρ.latticeAmbient N k) A
      (ρ.isClosed_semiInfiniteClosure P' N l) := by
  obtain ⟨hw, h0⟩ := (mem_closureWeightsTotal_iff ρ).1 hx
  intro e n m
  by_cases he : e = l P.twoRho
  · subst he
    refine mem_classesOutside_of_mem_closureWeights hG ρ htorus (twoRho_opposite hG P' hneg)
      (fun q p hpq hd => ρ.disjoint_opposite_closure hG N htorus hneg fun h => ?_) hA hw n m
    exact (P.twoRho_ne_of_dominanceLE hG h hpq.symm).1 hd.symm
  · rw [h0 e he]
    exact zero_mem _

/-- **The filtration by support**: the classes that come from cohomology with support in the
closure of `S_m⁻` are the sums of classes of weights `l` with `m ≤ l`. -/
theorem mem_supportedClasses_closure_iff {m : X →+ ℤ}
    {x : (totalPointPushforward (ρ.latticeAmbient N k)).obj A} :
    x ∈ supportedClasses (ρ.latticeAmbient N k) A (ρ.isClosed_semiInfiniteClosure P' N m) ↔
      x ∈ ⨆ (l) (_ : P.DominanceLE m l), ρ.closureWeightsTotal P N l A := by
  refine ⟨fun hx => (mem_biSup_closureWeightsTotal_iff ρ hG hA _).2 fun l hl =>
    (totalRestriction_eq_zero_iff _ x).1 (totalRestriction_eq_zero_of_disjoint _
      (ρ.isClosed_semiInfiniteClosure P N l)
      (ρ.disjoint_opposite_closure hG N htorus hneg hl) hx) _, fun hx => ?_⟩
  induction hx using Submodule.iSup_induction' with
  | mem l x hx =>
    by_cases hl : P.DominanceLE m l
    · rw [iSup_pos hl] at hx
      exact supportedClasses_mono _ _ (ρ.semiInfiniteClosure_mono hG N
        ((BorelTorus.dominanceLE_opposite_iff hG htorus hneg).2 hl))
        (mem_supportedClasses_of_mem_closureWeightsTotal hG hA htorus hneg hx)
    · rw [iSup_neg hl, Submodule.mem_bot] at hx
      rw [hx]
      exact zero_mem _
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy

/-- **The subspace of weight `l` consists of the classes of degree `⟨2ρ, l⟩` that come from
cohomology with support in the closure of `S_l⁻`.** -/
theorem mem_closureWeightsTotal_iff_mem_supportedClasses {l : X →+ ℤ}
    {x : (totalPointPushforward (ρ.latticeAmbient N k)).obj A} :
    x ∈ ρ.closureWeightsTotal P N l A ↔
      x ∈ supportedClasses (ρ.latticeAmbient N k) A (ρ.isClosed_semiInfiniteClosure P' N l) ∧
        ∀ e, e ≠ l P.twoRho → cohomologyComponent (ρ.latticeAmbient N k) A e x = 0 := by
  refine ⟨fun hx => ⟨mem_supportedClasses_of_mem_closureWeightsTotal hG hA htorus hneg hx,
    ((mem_closureWeightsTotal_iff ρ).1 hx).2⟩, fun ⟨hx, h0⟩ => ?_⟩
  have h := (mem_biSup_closureWeightsTotal_iff ρ hG hA (· = l) (x := x)).2 fun m hm => ?_
  · rwa [iSup_iSup_eq_left] at h
  by_cases hd : P.DominanceLE l m
  · rw [closureRestriction, LinearMap.comp_apply,
      h0 _ (P.twoRho_ne_of_dominanceLE hG hd (Ne.symm hm)).1.symm, map_zero]
  · exact (totalRestriction_eq_zero_iff _ x).1 (totalRestriction_eq_zero_of_disjoint _
      (ρ.isClosed_semiInfiniteClosure P N m)
      (ρ.disjoint_opposite_closure hG N htorus hneg hd) hx) _

omit htorus hneg in
/-- **The two filtrations are complementary**: in degree `⟨2ρ, l⟩` the classes of weight `l`, which
are those with support in the closure of `S_l⁻`, are a complement of the classes that vanish on the
closure of `S_l`. -/
theorem isCompl_closureWeights_ker (l : X →+ ℤ) :
    IsCompl (ρ.closureWeights P N l A) (LinearMap.ker ((deRhamRestriction (ρ.latticeAmbient N k)
      (ρ.isClosed_semiInfiniteClosure P N l) (l P.twoRho)).app A).hom) := by
  obtain ⟨-, -, hinj, hsurj⟩ := weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hA l
  refine ⟨Submodule.disjoint_def.2 fun x hx h0 => hinj hx (zero_mem _) ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · rw [map_zero]
    exact h0
  · obtain ⟨w, hw, hwx⟩ := hsurj (Set.mem_univ (((deRhamRestriction (ρ.latticeAmbient N k)
      (ρ.isClosed_semiInfiniteClosure P N l) (l P.twoRho)).app A).hom x))
    exact Submodule.mem_sup.2 ⟨w, hw, x - w, LinearMap.mem_ker.2 (by rw [map_sub, hwx, sub_self]),
      add_sub_cancel w x⟩

/-- The classes that vanish on a closed subset that contains the closures of some orbits and misses
those of the opposite orbits of the others are the sums of classes of the other weights. -/
theorem ker_totalRestriction_eq {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z)
    {I : (X →+ ℤ) → Prop} (h : ∀ l, I l → Disjoint (ρ.semiInfiniteClosure P' N l) Z)
    (h' : ∀ l, ¬ I l → ρ.semiInfiniteClosure P N l ⊆ Z) :
    LinearMap.ker (totalRestriction (ρ.latticeAmbient N k) A hZ) =
      ⨆ (l) (_ : I l), ρ.closureWeightsTotal P N l A :=
  le_antisymm (fun x hx => (mem_biSup_closureWeightsTotal_iff ρ hG hA _).2 fun l hl =>
      (totalRestriction_eq_zero_iff _ x).1 (totalRestriction_eq_zero_of_subset hZ
        (ρ.isClosed_semiInfiniteClosure P N l) (h' l hl) hx) _)
    (iSup₂_le fun l hl _ hx => totalRestriction_eq_zero_of_disjoint _ hZ (h l hl)
      (mem_supportedClasses_of_mem_closureWeightsTotal hG hA htorus hneg hx))

omit htorus hneg

/-- **The filtration by restriction**: the classes that vanish on the boundary of `S_m` are the
sums of classes of weights `l` that are not smaller than `m`. -/
theorem ker_totalRestriction_boundary (m : X →+ ℤ) :
    LinearMap.ker (totalRestriction (ρ.latticeAmbient N k) A
      (ρ.isClosed_semiInfiniteBoundary P N m)) =
      ⨆ (l) (_ : P.DominanceLE l m → l = m), ρ.closureWeightsTotal P N l A := by
  have := hG.1
  obtain ⟨P', htorus, hneg, -⟩ := exists_oppositeBorel hG P
  refine ker_totalRestriction_eq hG hA htorus hneg _
    (fun l hl => ρ.disjoint_opposite_boundary hG N htorus hneg hl) fun l hl => ?_
  push Not at hl
  exact ρ.semiInfiniteClosure_subset_boundary hG N hl.1 hl.2

/-- The classes that vanish on the closure of `S_m` are the sums of classes of weights `l` without
`l ≤ m`; so the subspace of weight `m` is the piece of the filtration by restriction at `m`. -/
theorem ker_totalRestriction_closure (m : X →+ ℤ) :
    LinearMap.ker (totalRestriction (ρ.latticeAmbient N k) A
      (ρ.isClosed_semiInfiniteClosure P N m)) =
      ⨆ (l) (_ : ¬ P.DominanceLE l m), ρ.closureWeightsTotal P N l A := by
  have := hG.1
  obtain ⟨P', htorus, hneg, -⟩ := exists_oppositeBorel hG P
  exact ker_totalRestriction_eq hG hA htorus hneg _
    (fun l hl => ρ.disjoint_opposite_closure hG N htorus hneg hl)
    fun l hl => ρ.semiInfiniteClosure_mono hG N (not_not.1 hl)

end Satake

end SatakeTheory
