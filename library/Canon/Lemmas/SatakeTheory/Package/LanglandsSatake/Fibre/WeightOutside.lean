import Canon.LanglandsStatement.Satake.Cohomology
import Canon.Lemmas.LanglandsStatement.Satake.ClosureWeights
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightSupported
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.OppositeBorel

/-!
# The weight subspaces are classes supported on the opposite closures

For a Satake module the classes of weight `l` are those that, on each part of pure dimension,
factor through complexes supported on the closure of the opposite semi-infinite orbit of `l`: such
classes restrict to zero on the closures of the other cocharacters of that degree, and they span
because restriction to the opposite closures is injective on the cohomology of the dual.

## Main results

* `LanglandsSatake.mem_classesOutside_of_mem_closureWeights`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  TopologicalSpace LanglandsStatement Opposite

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

/-- An element of a sum of subgroups, each with one coordinate, lies in the subgroup of its only
coordinate. -/
theorem mem_of_mem_iSup_of_coord {E : Type*} [AddCommGroup E] {L : Type*} [DecidableEq L]
    {V : L → Type*} [∀ l, AddCommGroup (V l)] {φ : E →+ ⨁ l, V l} (hφ : Function.Injective φ)
    {S : L → AddSubgroup E} (hS : ∀ m, ∀ x ∈ S m, ∀ p, p ≠ m → φ x p = 0) {l : L} {x : E}
    (hx : x ∈ ⨆ m, S m) (hl : ∀ p, p ≠ l → φ x p = 0) : x ∈ S l := by
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ S l, φ x l = φ y l := by
    refine AddSubgroup.iSup_induction S (C := fun x => ∃ y ∈ S l, φ x l = φ y l) hx ?_
      ⟨0, zero_mem _, rfl⟩ ?_
    · intro m z hz
      by_cases hm : m = l
      · subst hm
        exact ⟨z, hz, rfl⟩
      · exact ⟨0, zero_mem _, by rw [hS m z hz l (Ne.symm hm), map_zero, DirectSum.zero_apply]⟩
    · rintro z z' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
      exact ⟨y + y', add_mem hy hy', by
        rw [map_add, map_add, DirectSum.add_apply, DirectSum.add_apply, h, h']⟩
  suffices x = y by rwa [this]
  refine hφ (DFinsupp.ext fun p => ?_)
  by_cases hp : p = l
  · subst hp
    exact hxy
  · rw [hl p hp, hS l y hy p hp]

/-- A subgroup of a trivial group contains each element. -/
private theorem mem_of_subsingleton {E : Type*} [AddCommGroup E] (h : Subsingleton E)
    (S : AddSubgroup E) (x : E) : x ∈ S := by
  rw [h.elim x 0]
  exact zero_mem S

/-- Composition in integer degrees, on the natural numbers they name. -/
theorem intExtComp_eq {k : Type*} [CommRing k] {C : Type*} [Category C] [Abelian C] [Linear k C]
    [HasExt.{u} C] (O M : C) {p q : ℤ} {r j i : ℕ} (hj : (j : ℤ) = p) (hi : (i : ℤ) = q)
    (h : p + q = r) (h' : j + i = r) (a : IntExt O M p) (b : IntExt M O q) :
    IntExt.comp (k := k) O M p q r h a b = (a ⟨j, hj⟩).comp (b ⟨i, hi⟩) h' := by
  subst hj hi
  simp [IntExt.comp]

/-- Out of a splitting of a family of functors: coordinates that vanish where the restrictions to
the closed subsets do. -/
private theorem exists_coordinates {K : Type*} [CommRing K] {D : Type*} [Category* D]
    {A : D} {X : Type*} [AddCommGroup X] {t : X} {T : Type*} [TopologicalSpace T]
    {S : (X →+ ℤ) → Set T} {hS : ∀ l, IsClosed (S l)} {V : ℤ → D ⥤ ModuleCat.{u} K}
    {W : (X →+ ℤ) → D ⥤ ModuleCat.{u} K}
    {C : ∀ Z : Set T, IsLocallyClosed Z → ℤ → D ⥤ ModuleCat.{u} K}
    {j : ∀ l, W l ⟶ C _ (hS l).isLocallyClosed (l t)}
    {r : ∀ (Z : Set T) (hZ : IsClosed Z) (e : ℤ), V e ⟶ C Z hZ.isLocallyClosed e}
    {p : Prop} (h : p ∧ (∀ l, Function.Bijective ((j l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, ((V e).obj A) ≃ₗ[K] ⨁ l : {l : X →+ ℤ // l t = e}, (W l.1).obj A,
        ∀ (l : X →+ ℤ) (a : (V (l t)).obj A),
          ((j l).app A).hom (f (l t) a ⟨l, rfl⟩) = ((r _ (hS l) (l t)).app A).hom a) (e : ℤ) :
    ∃ (U : {q : X →+ ℤ // q t = e} → ModuleCat.{u} K) (f : (V e).obj A ≃ₗ[K] ⨁ q, U q),
      ∀ q a, ((r _ (hS q.1) e).app A).hom a = 0 → f a q = 0 := by
  obtain ⟨-, hb, f, hf⟩ := h
  refine ⟨fun q => (W q.1).obj A, f e, ?_⟩
  rintro ⟨q, rfl⟩ a ha
  exact (map_eq_zero_iff _ (hb q).1).1 ((hf q a).trans ha)

section Component

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] {O : ℕ → C} {M : C} {e : ℤ}

/-- The components of a family of classes vanish after composition with all classes through a given
map. -/
private def IsKilledBy (O : ℕ → C) {N : C} (g : M ⟶ N) (c : ∀ n, IntExt (O n) M ((n : ℤ) + e)) :
    Prop :=
  ∀ (n i j : ℕ) (hj : (j : ℤ) = n + e) (h : j + i = 2 * n) (b : Ext N (O n) i),
    (c n ⟨j, hj⟩).comp ((Ext.mk₀ g).comp b (zero_add i)) h = 0

/-- The family with one component. -/
private def singleClass (n j : ℕ) (hj : (j : ℤ) = n + e) :
    Ext (O n) M j →+ ∀ n, IntExt (O n) M ((n : ℤ) + e) where
  toFun x := Pi.single n fun m => (Int.ofNat_inj.1 (hj.trans m.2.symm)) ▸ x
  map_zero' := by
    refine (congrArg (Pi.single n) (funext fun m => ?_)).trans (Pi.single_zero n)
    obtain rfl : j = m.1 := Int.ofNat_inj.1 (hj.trans m.2.symm)
    rfl
  map_add' x y := by
    refine (congrArg (Pi.single n) (funext fun m => ?_)).trans (Pi.single_add n _ _)
    obtain rfl : j = m.1 := Int.ofNat_inj.1 (hj.trans m.2.symm)
    rfl

private theorem singleClass_apply_self (n j : ℕ) (hj : (j : ℤ) = n + e) (x : Ext (O n) M j) :
    singleClass n j hj x n ⟨j, hj⟩ = x :=
  congr_fun (Pi.single_eq_same (M := fun n => IntExt (O n) M ((n : ℤ) + e)) n _) _

private theorem singleClass_injective (n j : ℕ) (hj : (j : ℤ) = n + e) :
    Function.Injective (singleClass (O := O) n j hj (M := M)) := fun x y hxy => by
  rw [← singleClass_apply_self n j hj x, ← singleClass_apply_self n j hj y, hxy]

private theorem isKilledBy_singleClass {N : C} (g : M ⟶ N) {n j : ℕ} (hj : (j : ℤ) = n + e)
    {x : Ext (O n) M j} (hx : ∀ (i : ℕ) (h : j + i = 2 * n) (b : Ext N (O n) i),
      x.comp ((Ext.mk₀ g).comp b (zero_add i)) h = 0) :
    IsKilledBy O g (singleClass n j hj x) := by
  intro n' i j' hj' h b
  by_cases hn : n' = n
  · subst hn
    obtain rfl : j' = j := Int.ofNat_inj.1 (hj'.trans hj.symm)
    rw [singleClass_apply_self]
    exact hx i h b
  · rw [show singleClass n j hj x n' = 0 from Pi.single_eq_of_ne hn _]
    exact Ext.zero_comp ..

/-- Families of classes have coordinates such that the one of index `q` vanishes where `g q`
kills. -/
private def HasCoordinates (k : Type u) [Ring k] (O : ℕ → C) (e : ℤ) {L : Type*} {N : L → C}
    (g : ∀ q, M ⟶ N q) : Prop :=
  ∃ (V : L → ModuleCat.{u} k) (f : (∀ n, IntExt (O n) M ((n : ℤ) + e)) →+ ⨁ q, V q),
    Function.Injective f ∧ ∀ q c, IsKilledBy O (g q) c → f c q = 0

private theorem HasCoordinates.eq_zero {k : Type u} [Ring k] {L : Type*} {N : L → C}
    {g : ∀ q, M ⟶ N q} (hg : HasCoordinates k O e g) {n j : ℕ} (hj : (j : ℤ) = n + e)
    {x : Ext (O n) M j} (hx : ∀ q (i : ℕ) (h : j + i = 2 * n) (b : Ext (N q) (O n) i),
      x.comp ((Ext.mk₀ (g q)).comp b (zero_add i)) h = 0) : x = 0 := by
  obtain ⟨V, f, hinj, hf⟩ := hg
  exact (injective_iff_map_eq_zero _).1 (singleClass_injective n j hj) x
    ((injective_iff_map_eq_zero _).1 hinj _ (DFinsupp.ext fun q =>
      hf q _ (isKilledBy_singleClass (g q) hj (hx q))))

/-- If `g p` kills the classes in `S q` for `p ≠ q`, a sum of such classes that is a component of a
family killed by all `g p` but one lies in the `S` of that index. -/
private theorem HasCoordinates.mem {k : Type u} [Ring k] {L : Type*} {N : L → C}
    {g : ∀ q, M ⟶ N q} (hg : HasCoordinates k O e g) {n j : ℕ} (hj : (j : ℤ) = n + e)
    {S : L → AddSubgroup (Ext (O n) M j)}
    (hS : ∀ p q, p ≠ q → ∀ x ∈ S q, x.comp (Ext.mk₀ (g p)) (add_zero j) = 0) (l : L)
    {w : ∀ n, IntExt (O n) M ((n : ℤ) + e)} (hw : ∀ p, p ≠ l → IsKilledBy O (g p) w)
    (hmem : w n ⟨j, hj⟩ ∈ ⨆ q, S q) : w n ⟨j, hj⟩ ∈ S l := by
  classical
  obtain ⟨V, f, hinj, hf⟩ := hg
  refine mem_of_mem_iSup_of_coord (φ := f.comp (singleClass n j hj))
    (hinj.comp (singleClass_injective n j hj)) (fun q x hx p hp => ?_) hmem fun p hp => ?_
  · refine hf p _ (isKilledBy_singleClass (g p) hj fun i h b => ?_)
    rw [← Ext.comp_assoc x _ b (add_zero j) (zero_add i) (by omega), hS p q hp x hx,
      Ext.zero_comp]
  · exact hf p _ (isKilledBy_singleClass (g p) hj fun i h b => hw p hp n i j hj h b)

omit [Abelian C] [HasExt.{u} C] in
/-- A map of products of functors kills an element when it kills its components. -/
private theorem moduleProductMap_eq_zero_iff {S : Type u} [Ring S] {F G : ℕ → C ⥤ ModuleCat.{u} S}
    (τ : ∀ n, F n ⟶ G n) (c : ∀ n, (F n).obj M) :
    ((moduleProductMap τ).app M).hom c = 0 ↔ ∀ n, ((τ n).app M).hom (c n) = 0 :=
  ⟨fun h n => congr_fun h n, fun h => funext h⟩

end Component

section Restriction

variable {k : Type u} [CommRing k] {X : Scheme.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  {O : ℕ → SheafOfModules.{u} R} {M : SheafOfModules.{u} R} {e : ℤ}

/-- Restriction of a class to a closed subset vanishes when all its composites do. -/
private theorem equivariantOfExt_eq_zero_iff (O : SheafOfModules.{u} R) {Z : Set X}
    (hZ : IsClosed Z) (n : ℕ) (a : IntExt O M ((n : ℤ) + e)) :
    ((SupportDual.equivariantOfExt (k := k) O hZ n e).app M).hom a = 0 ↔
      ∀ (i j : ℕ) (hj : (j : ℤ) = n + e) (h : j + i = 2 * n)
        (b : Ext ((extendByZero hZ.isLocallyClosed).obj M) O i),
        (a ⟨j, hj⟩).comp ((Ext.mk₀ (restrictToClosed M hZ)).comp b (zero_add i)) h = 0 := by
  have key : ((SupportDual.equivariantOfExt (k := k) O hZ n e).app M).hom a = 0 ↔
      ∀ b, IntExt.comp (k := k) O M ((n : ℤ) + e) ((n : ℤ) - e) (2 * n) (by push_cast; ring) a
        (IntExt.precomp (k := k) (restrictToClosed M hZ) O _ b) = 0 :=
    ⟨fun h b => LinearMap.congr_fun (congrArg Subtype.val h) b,
      fun h => Subtype.ext (LinearMap.ext h)⟩
  refine key.trans ⟨fun h0 i j hj h b => ?_, fun h0 b => ?_⟩
  · have hi : (i : ℤ) = n - e := by omega
    have h1 := h0 fun m => (Int.ofNat_inj.1 (hi.trans m.2.symm)) ▸ b
    rw [intExtComp_eq (k := k) O M hj hi _ h] at h1
    exact h1
  · by_cases h : 0 ≤ (n : ℤ) + e ∧ 0 ≤ (n : ℤ) - e
    · rw [intExtComp_eq (k := k) O M (Int.toNat_of_nonneg h.1) (Int.toNat_of_nonneg h.2) _
        (by omega)]
      exact h0 ((n : ℤ) - e).toNat ((n : ℤ) + e).toNat (Int.toNat_of_nonneg h.1) (by omega)
        (b ⟨_, Int.toNat_of_nonneg h.2⟩)
    · simp only [IntExt.comp, LinearMap.mk₂_apply]
      exact dif_neg h

/-- What a natural map spelling restriction to closed subsets kills. -/
private theorem hom_eq_zero_iff {P : ℤ → SheafOfModules.{u} R ⥤ ModuleCat.{u} k}
    {C : ∀ Z : Set X, IsLocallyClosed Z → ℤ → SheafOfModules.{u} R ⥤ ModuleCat.{u} k}
    {r : ∀ (Z : Set X) (hZ : IsClosed Z) (e : ℤ), P e ⟶ C Z hZ.isLocallyClosed e}
    (hP : P = fun e => moduleProduct fun n => IntExt.functor k (O n) ((n : ℤ) + e))
    (hC : C = fun _ hZ e => moduleProduct fun n =>
      SupportDual.equivariantFunctor (R := R) k (O n) hZ n e)
    (hr : HEq r fun Z (hZ : IsClosed (Z : Set X)) (e : ℤ) => moduleProductMap fun n =>
      SupportDual.equivariantOfExt (R := R) (k := k) (O n) hZ n e)
    {Z : Set X} (hZ : IsClosed Z) {c : (P e).obj M} {c' : ∀ n, IntExt (O n) M ((n : ℤ) + e)}
    (hc : HEq c c') :
    ((r Z hZ e).app M).hom c = 0 ↔ IsKilledBy O (restrictToClosed M hZ) c' := by
  subst hP hC
  cases hr
  cases hc
  exact (moduleProductMap_eq_zero_iff _ _).trans
    (forall_congr' fun n => equivariantOfExt_eq_zero_iff (O n) hZ n _)

/-- Coordinates on the values of a functor that spells families of classes. -/
private theorem hasCoordinates_of_eq {P : SheafOfModules.{u} R ⥤ ModuleCat.{u} k}
    (hP : P = moduleProduct fun n => IntExt.functor k (O n) ((n : ℤ) + e)) {L : Type*}
    {N : L → SheafOfModules.{u} R} {g : ∀ q, M ⟶ N q}
    (h : ∃ (U : L → ModuleCat.{u} k) (f : P.obj M ≃ₗ[k] ⨁ q, U q),
      ∀ q a (a' : ∀ n, IntExt (O n) M ((n : ℤ) + e)), HEq a a' → IsKilledBy O (g q) a' →
        f a q = 0) : HasCoordinates k O e g := by
  subst hP
  obtain ⟨U, f, hf⟩ := h
  exact ⟨U, f.toLinearMap.toAddMonoidHom, f.injective, fun q a => hf q a a HEq.rfl⟩

end Restriction

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {P P' : HopfAlgebra.BorelTorus k H X} {N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (htorus : P'.torus = P.torus) (hneg : P'.twoRho = -P.twoRho)
  (hdisj : ∀ m p : X →+ ℤ, p ≠ m → p P.twoRho = m P.twoRho →
    Disjoint (ρ.semiInfiniteClosure P' N m) (ρ.semiInfiniteClosure P N p))

omit [IsAlgClosed k] in
/-- The classes that restrict to zero on a closed subset, on their components. -/
private theorem deRhamRestriction_eq_zero_iff (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom]
    [IsProper Y.hom] {B : SheafOfModules.{u} (differentialOperatorSheaf Y)} {e : ℤ}
    {Z : Set Y.left} (hZ : IsClosed Z) {c : (pointPushforward Y e).obj B}
    {c' : ∀ n, IntExt (structureModuleOfDim Y n) B ((n : ℤ) + e)} (hc : HEq c c') :
    ((deRhamRestriction Y hZ e).app B).hom c = 0 ↔
      IsKilledBy (structureModuleOfDim Y) (restrictToClosed B hZ) c' :=
  hom_eq_zero_iff (P := pointPushforward Y) (C := @compactDeRham k _ Y _ _ _)
    (r := @deRhamRestriction k _ Y _ _ _) rfl rfl HEq.rfl hZ hc

include hG in
/-- The cohomology of one degree of a Satake module has coordinates that vanish where the
restrictions to the closures of the semi-infinite orbits do. -/
private theorem hasCoordinates (hA : ρ.IsSatakeModule P N A) (e : ℤ) :
    HasCoordinates k (structureModuleOfDim (ρ.latticeAmbient N k)) e
      fun q : {q : X →+ ℤ // q P.twoRho = e} =>
        restrictToClosed A (ρ.isClosed_semiInfiniteClosure P N q.1) := by
  refine hasCoordinates_of_eq (P := pointPushforward (ρ.latticeAmbient N k) e) rfl ?_
  obtain ⟨U, f, hf⟩ := exists_coordinates (weightClauses hG ρ P N hA) e
  exact ⟨U, f, fun q a _ ha h =>
    hf q a ((deRhamRestriction_eq_zero_iff (ρ.latticeAmbient N k) _ ha).2 h)⟩

include hG htorus hneg in
/-- Restriction to the opposite closures of one degree is injective on each component. -/
theorem eq_zero_of_comp_opposite_eq_zero {A' : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient N k))} (hA' : ρ.IsSatakeModule P N A') (d : ℤ)
    {n i j : ℕ} (hi : (i : ℤ) = n - d) (h : i + j = 2 * n)
    (a : Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) A' i)
    (ha : ∀ (m : {m : X →+ ℤ // m P.twoRho = d}) b,
      a.comp (precompRestrict k (structureModuleOfDim (ρ.latticeAmbient N k) n) A'
        (fun m : {m : X →+ ℤ // m P.twoRho = d} => ρ.isClosed_semiInfiniteClosure P' N m.1) j m b)
          h = 0) : a = 0 := by
  have : Algebra.Smooth k H := hG.1
  have hA'' : ρ.IsSatakeModule P' N A' := by
    obtain ⟨h₁, ⟨S, hS⟩, h₃⟩ := hA'
    refine ⟨h₁, ⟨S, fun V hV => hS V ?_⟩, h₃⟩
    simpa only [schubertVariety_eq_of_torus_eq ρ htorus] using hV
  refine (hasCoordinates hG ρ hA'' (-d)).eq_zero (show (i : ℤ) = n + -d by omega)
    fun m i' h' b => ?_
  obtain rfl : i' = j := by omega
  exact ha ⟨m.1, neg_injective
    ((map_neg m.1 P.twoRho).symm.trans ((congrArg m.1 hneg.symm).trans m.2))⟩ b

set_option maxHeartbeats 400000 in
-- the index sets and closures of the general statement are matched with those of the level
attribute [local instance] HasDerivedCategory.standard in
include hG htorus hneg hdisj in
/-- **Classes of weight `l` are supported on the opposite closure of `l`.** -/
theorem mem_classesOutside_of_mem_closureWeights (hA : ρ.IsSatakeModule P N A) {l : X →+ ℤ}
    {w : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A}
    (hw : w ∈ ρ.closureWeights P N l A) (n : ℕ) (m : {m : ℕ // (m : ℤ) = n + l P.twoRho}) :
    w n m ∈ classesOutside ⟨(ρ.semiInfiniteClosure P' N l)ᶜ,
        (ρ.isClosed_semiInfiniteClosure P' N l).isOpen_compl⟩
      (structureModuleOfDim (ρ.latticeAmbient N k) n) A m.1 := by
  classical
  have : Algebra.Smooth k H := hG.1
  obtain ⟨A', hA', ⟨e⟩⟩ := exists_isSatakeModule_iso_duality ρ P N hA
  obtain ⟨j, hj⟩ := m
  by_cases hn : 2 * n < j
  · exact mem_of_subsingleton
      (subsingleton_ext_structureModuleOfDim (ρ.latticeAmbient N k) hA.1 hn) _ _
  replace hw := hw.2
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker] at hw
  have hij : (2 * n - j) + j = 2 * n := by omega
  exact (hasCoordinates hG ρ hA (l P.twoRho)).mem hj
    (fun p q hpq x hx => comp_restrictToClosed_eq_zero (ρ.isClosed_semiInfiniteClosure P N p.1)
      (Set.subset_compl_iff_disjoint_left.2
        (hdisj q.1 p.1 (fun h => hpq (Subtype.ext h)) (p.2.trans q.2.symm))) x hx)
    ⟨l, rfl⟩ (fun p hp => (deRhamRestriction_eq_zero_iff (ρ.latticeAmbient N k) _ HEq.rfl).1
      (hw p.1 (fun h => hp (Subtype.ext h)) p.2))
    (mem_iSup_classesOutside (ρ.latticeAmbient N k)
      (fun q : {q : X →+ ℤ // q P.twoRho = l P.twoRho} => ρ.isClosed_semiInfiniteClosure P' N q.1)
      hij hA.1 hA'.1 e (fun a ha => eq_zero_of_comp_opposite_eq_zero hG ρ htorus hneg hA'
        (l P.twoRho) (by omega) hij a ha) (w n ⟨j, hj⟩))

end SatakePackage.LanglandsSatake

end
