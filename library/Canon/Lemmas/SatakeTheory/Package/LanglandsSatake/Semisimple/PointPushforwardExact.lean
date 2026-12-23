import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.SchubertVariety
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightBijOn
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InvariantAlong.SatakeAbelian
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightFunctorExact

/-!
# The cohomology of Satake modules at a level

The splitting of `H^e` of a Satake module into the weight spaces with `⟨2ρ, l⟩ = e` is natural,
so `H^e` is exact on short exact sequences of Satake modules, as the weight functors are, and has
finite dimension, almost all of these being zero. The subspace of weight `l` is the summand `F_l`.

## Main results

* `LanglandsSatake.injective_totalPointPushforward`, `LanglandsSatake.exact_totalPointPushforward`,
  `LanglandsSatake.surjective_totalPointPushforward`: exactness.
* `LanglandsSatake.finite_totalPointPushforward`: finite dimension.
* `LanglandsSatake.eq_zero_of_totalPointPushforward_map`: faithfulness.
* `LanglandsSatake.finrank_closureWeights`: the subspace of weight `l` has the dimension of `F_l`.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement Semipurity TopologicalSpace Topology DerivedCategory DirectSum

namespace SatakePackage.LanglandsSatake

open SatakePackage

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

/-- A direct sum with almost all summands zero and the others finite is finite. -/
theorem finite_directSum_of_finset {k : Type*} [CommRing k] {ι : Type*} (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (s : Finset ι)
    (hs : ∀ i ∉ s, Subsingleton (M i)) [∀ i, Module.Finite k (M i)] :
    Module.Finite k (⨁ i, M i) := by
  classical
  refine Module.Finite.of_surjective
    (∑ i : s, (DirectSum.lof k ι M i.1).comp (LinearMap.proj (φ := fun i : s => M i.1) i))
    fun x => ⟨fun i => x i.1, ?_⟩
  refine DFinsupp.ext fun j => ?_
  by_cases hj : j ∈ s
  · rw [LinearMap.sum_apply, DFinsupp.finsetSum_apply, Finset.sum_eq_single ⟨j, hj⟩]
    · exact DFinsupp.single_eq_same
    · exact fun i _ hi => DFinsupp.single_eq_of_ne fun h => hi (Subtype.ext h.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  · exact (hs j hj).elim _ _

/-- Direct sums of exact pairs are exact. -/
theorem exact_lmap {k : Type*} [CommRing k] {ι : Type*} {M N Q : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module k (N i)] [∀ i, AddCommGroup (Q i)] [∀ i, Module k (Q i)]
    {f : ∀ i, M i →ₗ[k] N i} {g : ∀ i, N i →ₗ[k] Q i} (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  classical
  intro x
  constructor
  · intro hx
    have hc : ∀ i, ∃ y, f i y = x i := fun i => (h i (x i)).1
      ((DirectSum.lmap_apply g x i).symm.trans (congrArg (fun z => z i) hx))
    choose y hy using hc
    refine ⟨∑ i ∈ DFinsupp.support x, DirectSum.lof k ι M i (y i), DFinsupp.ext fun j => ?_⟩
    rw [map_sum, DFinsupp.finsetSum_apply]
    simp only [DirectSum.lmap_lof, hy]
    rw [Finset.sum_eq_single j]
    · exact DFinsupp.single_eq_same
    · exact fun i _ hi => DFinsupp.single_eq_of_ne hi.symm
    · exact fun hj => by rw [DFinsupp.notMem_support_iff.1 hj, map_zero]; rfl
  · rintro ⟨y, rfl⟩
    refine DFinsupp.ext fun i => ?_
    rw [DirectSum.lmap_apply, DirectSum.lmap_apply, (h i).apply_apply_eq_zero]
    rfl

section Faithful

variable {K : Type*} [Field K] {D : Type*} [Category* D] {F : D ⥤ ModuleCat.{u} K}

/-- A subspace read bijectively by the target of a bijection has the dimension of its source. -/
private theorem finrank_of_bijOn {V W C : D ⥤ ModuleCat.{u} K} {A : D} {j : W ⟶ C} {r : V ⟶ C}
    {Q : Submodule K (V.obj A)}
    (h : Function.Bijective (j.app A).hom ∧ Set.BijOn (r.app A).hom Q Set.univ) :
    Module.finrank K Q = Module.finrank K (W.obj A) :=
  (LinearEquiv.ofBijective ((r.app A).hom.domRestrict Q)
    ⟨fun a b e => Subtype.ext (h.2.injOn a.2 b.2 e), fun z => by
      obtain ⟨a, ha, rfl⟩ := h.2.surjOn (Set.mem_univ z)
      exact ⟨⟨a, ha⟩, rfl⟩⟩).finrank_eq.trans (LinearEquiv.ofBijective _ h.1).finrank_eq.symm

variable [Abelian D] {Q : ObjectProperty D} {P : Preadditive D} (hP : P = Abelian.toPreadditive)
  (hinj : ∀ {S : @ShortComplex D _ (@Preadditive.preadditiveHasZeroMorphisms D _ P)},
    ShortComplex.ShortExact S → Q S.X₁ → Q S.X₂ → Q S.X₃ → Function.Injective (F.map S.f).hom)

include hP hinj

private theorem injective_map_of_mono {A B : D} (t : A ⟶ B) [Mono t] (hA : Q A) (hB : Q B)
    (hC : Q (cokernel t)) : Function.Injective (F.map t).hom := by
  subst hP
  exact hinj (S := ShortComplex.mk t (cokernel.π t) (cokernel.condition t))
    { exact := ShortComplex.exact_cokernel _ } hA hB hC

/-- A functor that keeps injections and surjections and detects zero objects is faithful. -/
private theorem eq_zero_of_map_eq_zero
    (hsurj : ∀ {S : @ShortComplex D _ (@Preadditive.preadditiveHasZeroMorphisms D _ P)},
      ShortComplex.ShortExact S → Q S.X₁ → Q S.X₂ → Q S.X₃ → Function.Surjective (F.map S.g).hom)
    (hzero : ∀ {A : D}, Q A → Subsingleton (F.obj A) → IsZero A) {A B : D} (hA : Q A) (hB : Q B)
    {φ : A ⟶ B} (hK : Q (kernel φ)) (hI : Q (Abelian.coimage φ))
    (hC : Q (cokernel (Abelian.factorThruCoimage φ))) (h : F.map φ = 0) : φ = 0 := by
  subst hP
  have hp : Function.Surjective (F.map (Abelian.coimage.π φ)).hom :=
    hsurj (S := ShortComplex.mk (kernel.ι φ) (Abelian.coimage.π φ) (cokernel.condition _))
      { exact := ShortComplex.exact_cokernel _ } hK hA hI
  have hi := injective_map_of_mono rfl hinj (Abelian.factorThruCoimage φ) hI hB hC
  have hz : IsZero (Abelian.coimage φ) := hzero hI (subsingleton_of_forall_eq 0 fun z => by
    obtain ⟨a, rfl⟩ := hp z
    refine hi (Eq.trans ?_ (map_zero _).symm)
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, Abelian.coimage.fac, h]
    rfl)
  rw [← Abelian.coimage.fac φ, hz.eq_of_src (Abelian.factorThruCoimage φ) 0, comp_zero]

end Faithful

section Total

variable {K : Type u} [CommRing K] {D : Type*} [Category* D] {V : ℤ → D ⥤ ModuleCat.{u} K}
  {F : D ⥤ ModuleCat.{u} K} (hF : F = Functor.integerSum V) {A B C : D} {φ : A ⟶ B} {ψ : B ⟶ C}

include hF

private theorem injective_total (h : ∀ e, Function.Injective ((V e).map φ).hom) :
    Function.Injective (F.map φ).hom := by
  subst hF
  exact (DirectSum.lmap_injective _).2 h

private theorem surjective_total (h : ∀ e, Function.Surjective ((V e).map φ).hom) :
    Function.Surjective (F.map φ).hom := by
  subst hF
  exact (DirectSum.lmap_surjective _).2 h

private theorem exact_total (h : ∀ e, Function.Exact ((V e).map φ).hom ((V e).map ψ).hom) :
    Function.Exact (F.map φ).hom (F.map ψ).hom := by
  subst hF
  exact exact_lmap h

end Total

section Splitting

variable {K : Type u} [CommRing K] {D : Type*} [Category* D] {X : Type*} [AddCommGroup X] {t : X}
  {T : Type*} [TopologicalSpace T] {S : (X →+ ℤ) → Set T} {hS : ∀ l, IsClosed (S l)}
  {V : ℤ → D ⥤ ModuleCat.{u} K} {W : (X →+ ℤ) → D ⥤ ModuleCat.{u} K}
  {C : ∀ Z : Set T, IsLocallyClosed Z → ℤ → D ⥤ ModuleCat.{u} K}
  {j : ∀ l, W l ⟶ C _ (hS l).isLocallyClosed (l t)}
  {r : ∀ (Z : Set T) (hZ : IsClosed Z) (e : ℤ), V e ⟶ C Z hZ.isLocallyClosed e}
  {Q : ObjectProperty D} {p : D → Prop}
  (h : ∀ A, Q A → p A ∧ (∀ l, Function.Bijective ((j l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, ((V e).obj A) ≃ₗ[K] ⨁ l : {l : X →+ ℤ // l t = e}, (W l.1).obj A,
        ∀ (l : X →+ ℤ) (a : (V (l t)).obj A),
          ((j l).app A).hom (f (l t) a ⟨l, rfl⟩) = ((r _ (hS l) (l t)).app A).hom a)

include h

/-- Splittings whose components are read by injective natural maps are natural. -/
private theorem exists_natural_splitting :
    ∃ f : ∀ A, Q A → ∀ e : ℤ, ((V e).obj A) ≃ₗ[K]
        ⨁ l : {l : X →+ ℤ // l t = e}, (W l.1).obj A,
      (∀ A hA (l : X →+ ℤ) (a : (V (l t)).obj A),
        ((j l).app A).hom (f A hA (l t) a ⟨l, rfl⟩) = ((r _ (hS l) (l t)).app A).hom a) ∧
      ∀ A B hA hB (φ : A ⟶ B) e a, f B hB e (((V e).map φ).hom a) =
        DirectSum.lmap (fun l : {l : X →+ ℤ // l t = e} => ((W l.1).map φ).hom) (f A hA e a) := by
  choose f hf using fun A hA => (h A hA).2.2
  refine ⟨f, hf, fun A B hA hB φ e a => DFinsupp.ext fun ⟨l, hl⟩ => ?_⟩
  subst hl
  rw [DirectSum.lmap_apply]
  refine ((h B hB).2.1 l).1 ?_
  rw [hf B hB l]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((r _ (hS l) (l t)).naturality φ))
    a).trans ?_
  refine Eq.trans ?_ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((j l).naturality φ))
    (f A hA (l t) a ⟨l, rfl⟩)).symm
  exact congrArg (((C _ _ _).map φ).hom) (hf A hA l a).symm

variable {A B : D} (hA : Q A)

include hA

/-- Maps that are injective on the summands are injective on the whole. -/
private theorem injective_of_splitting (hB : Q B) {φ : A ⟶ B}
    (hφ : ∀ l, Function.Injective ((W l).map φ).hom) (e : ℤ) :
    Function.Injective ((V e).map φ).hom := fun a b hab => by
  obtain ⟨f, -, hf⟩ := exists_natural_splitting h
  refine (f A hA e).injective (((DirectSum.lmap_injective
    fun l : {l : X →+ ℤ // l t = e} => ((W l.1).map φ).hom).2 fun l => hφ l.1) ?_)
  rw [← hf _ _ hA hB, ← hf _ _ hA hB, hab]

/-- Maps that are surjective on the summands are surjective on the whole. -/
private theorem surjective_of_splitting (hB : Q B) {φ : A ⟶ B}
    (hφ : ∀ l, Function.Surjective ((W l).map φ).hom) (e : ℤ) :
    Function.Surjective ((V e).map φ).hom := fun b => by
  obtain ⟨f, -, hf⟩ := exists_natural_splitting h
  obtain ⟨y, hy⟩ := (DirectSum.lmap_surjective
    fun l : {l : X →+ ℤ // l t = e} => ((W l.1).map φ).hom).2 (fun l => hφ l.1) (f B hB e b)
  refine ⟨(f A hA e).symm y, (f B hB e).injective ?_⟩
  rw [hf _ _ hA hB, LinearEquiv.apply_symm_apply, hy]

/-- If the summands are finite and almost all vanish, the whole is finite. -/
private theorem finite_of_splitting {F : D ⥤ ModuleCat.{u} K} (hF : F = Functor.integerSum V)
    (hs : ∃ s : Finset (X →+ ℤ), ∀ l ∉ s, ∀ A,
    Subsingleton ((W l).obj A)) (hW : ∀ l, Module.Finite K ((W l).obj A)) :
    Module.Finite K (F.obj A) := by
  classical
  subst hF
  obtain ⟨f, -, -⟩ := exists_natural_splitting h
  obtain ⟨s, hs⟩ := hs
  have hfin : ∀ e, Module.Finite K ((V e).obj A) := fun e =>
    have := finite_directSum_of_finset (k := K)
      (fun l : {l : X →+ ℤ // l t = e} => ((W l.1).obj A : Type u)) (s.subtype _)
      fun l hl => hs l.1 (fun h => hl (Finset.mem_subtype.2 h)) A
    Module.Finite.equiv (f A hA e).symm
  refine finite_directSum_of_finset (k := K) (fun e => ((V e).obj A : Type u))
    (s.image fun l => l t) fun e he => ?_
  have : ∀ l : {l : X →+ ℤ // l t = e}, Subsingleton ((W l.1).obj A) :=
    fun l => hs l.1 (fun h => he (Finset.mem_image.2 ⟨l.1, h, l.2⟩)) A
  exact ⟨fun a b => (f A hA e).injective (DFinsupp.ext fun l => Subsingleton.elim _ _)⟩

/-- The summands vanish with the whole. -/
private theorem subsingleton_of_splitting {F : D ⥤ ModuleCat.{u} K}
    (hF : F = Functor.integerSum V) (h₀ : Subsingleton (F.obj A)) (l : X →+ ℤ) :
    Subsingleton ((W l).obj A) := by
  classical
  subst hF
  obtain ⟨f, -, -⟩ := exists_natural_splitting h
  have : Subsingleton (⨁ e, ((V e).obj A : Type u)) := h₀
  have := (DirectSum.of_injective (β := fun e => ((V e).obj A : Type u)) (l t)).subsingleton
  have := (f A hA (l t)).toEquiv.symm.subsingleton
  exact (DirectSum.of_injective (β := fun m : {m : X →+ ℤ // m t = l t} =>
    ((W m.1).obj A : Type u)) ⟨l, rfl⟩).subsingleton

end Splitting

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

section Middle

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}

/-- The pushforward to the point is exact in the middle. -/
theorem exact_pointPushforward (hS : S.ShortExact) (e : ℤ) :
    Function.Exact ((pointPushforward X e).map S.f).hom ((pointPushforward X e).map S.g).hom := by
  intro x
  constructor
  · intro hx
    have hc : ∀ (n : ℕ) (m : { m : ℕ // (m : ℤ) = (n : ℤ) + e }),
        ∃ y : Ext.{u} (structureModuleOfDim X n) S.X₁ m.1, y.comp (Ext.mk₀ S.f) (add_zero m.1) = x n
            m := fun n m =>
      Ext.covariant_sequence_exact₂ _ hS (x n m) (congrFun (congrFun hx n) m)
    choose y hy using hc
    exact ⟨fun n m => y n m, funext fun n => funext fun m => hy n m⟩
  · rintro ⟨y, rfl⟩
    funext n m
    exact (Ext.comp_assoc_of_third_deg_zero (y n m) _ _ (add_zero m.1)).trans
      (by rw [Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.comp_zero]; rfl)

end Middle

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) (N : ℕ)

include hG

/-- Only finitely many weight functors are non-zero at a level. -/
theorem exists_finset_subsingleton_weightFunctor :
    ∃ s : Finset (X →+ ℤ), ∀ l ∉ s,
      ∀ A, Subsingleton ((ρ.weightFunctor P N l).obj A) := by
  have hfin := ρ.finite_setOf_semiInfiniteCell_nonempty hG P (N := N)
  refine ⟨hfin.toFinset, fun l hl A => ?_⟩
  have hemp : ρ.semiInfiniteCell P N l = ∅ :=
    Set.not_nonempty_iff_eq_empty.1 fun h => hl (hfin.mem_toFinset.2 h)
  refine subsingleton_compactDeRham_of_ext (ρ.isLocallyClosed_semiInfiniteCell P N l) _
    fun n q _ => ?_
  have h : VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) (q + 1)
      ((dimensionLocus (ρ.latticeAmbient N k) n : Set (ρ.latticeAmbient N k).left) ∩
        ρ.semiInfiniteCell P N l) := by
    rw [hemp, Set.inter_empty]
    exact vanishBelow_empty (M := A)
  exact h _ q (lt_add_one q)

section Exact

variable {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))}
  (hS : S.ShortExact) (h₁ : ρ.IsSatakeModule P N S.X₁) (h₂ : ρ.IsSatakeModule P N S.X₂)
  (h₃ : ρ.IsSatakeModule P N S.X₃)

include hS h₁ h₂ h₃

/-- Cohomology keeps injections of Satake modules with Satake quotient. -/
theorem injective_pointPushforward (e : ℤ) :
    Function.Injective ((pointPushforward (ρ.latticeAmbient N k) e).map S.f).hom :=
  injective_of_splitting (fun _ hA => weightClauses hG ρ P N hA) h₁ h₂
    (fun l => injective_weightFunctor hG P ρ N l hS h₃) e

/-- Cohomology keeps surjections of Satake modules with Satake kernel. -/
theorem surjective_pointPushforward (e : ℤ) :
    Function.Surjective ((pointPushforward (ρ.latticeAmbient N k) e).map S.g).hom :=
  surjective_of_splitting (fun _ hA => weightClauses hG ρ P N hA) h₂ h₃
    (fun l => surjective_weightFunctor hG P ρ N l hS h₁) e

/-- Total cohomology keeps injections of Satake modules with Satake quotient. -/
theorem injective_totalPointPushforward :
    Function.Injective ((totalPointPushforward (ρ.latticeAmbient N k)).map S.f).hom :=
  injective_total rfl fun e => injective_pointPushforward hG P ρ N hS h₁ h₂ h₃ e

/-- Total cohomology keeps surjections of Satake modules with Satake kernel. -/
theorem surjective_totalPointPushforward :
    Function.Surjective ((totalPointPushforward (ρ.latticeAmbient N k)).map S.g).hom :=
  surjective_total rfl fun e => surjective_pointPushforward hG P ρ N hS h₁ h₂ h₃ e

omit hG h₁ h₂ h₃ [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Total cohomology is exact in the middle. -/
theorem exact_totalPointPushforward :
    Function.Exact ((totalPointPushforward (ρ.latticeAmbient N k)).map S.f).hom
      ((totalPointPushforward (ρ.latticeAmbient N k)).map S.g).hom :=
  exact_total rfl fun e => exact_pointPushforward hS e

end Exact

variable {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : ρ.IsSatakeModule P N A)

include hA

/-- **The cohomology of a Satake module is finite dimensional.** -/
theorem finite_totalPointPushforward :
    Module.Finite k ((totalPointPushforward (ρ.latticeAmbient N k)).obj A) :=
  finite_of_splitting (fun _ hA => weightClauses hG ρ P N hA) hA rfl
    (exists_finset_subsingleton_weightFunctor hG P ρ N) fun l => finite_weightFunctor hG P ρ N l hA

/-- The subspace of weight `l` has the dimension of the weight space. -/
theorem finrank_closureWeights (l : X →+ ℤ) :
    Module.finrank k (ρ.closureWeights P N l A) =
      Module.finrank k ((ρ.weightFunctor P N l).obj A) :=
  finrank_of_bijOn (weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hA l)

omit hA in
/-- Weight spaces vanish with cohomology. -/
theorem subsingleton_weightFunctor_of_totalPointPushforward (hA : ρ.IsSatakeModule P N A)
    (h : Subsingleton ((totalPointPushforward (ρ.latticeAmbient N k)).obj A)) (l : X →+ ℤ) :
    Subsingleton ((ρ.weightFunctor P N l).obj A) :=
  subsingleton_of_splitting (fun _ hA => weightClauses hG ρ P N hA) hA rfl h l

/-- **Total cohomology detects zero Satake modules.** -/
theorem isZero_of_totalPointPushforward
    (h : Subsingleton ((totalPointPushforward (ρ.latticeAmbient N k)).obj A)) : IsZero A := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  by_contra hne
  let K : DModule (ρ.latticeAmbient N k) := ⟨A, hA.1.isQuasicoherent⟩
  have hK : ¬ IsZero K := fun hz =>
    hne ((isQuasicoherentDModule (ρ.latticeAmbient N k)).ι.map_isZero hz)
  have : IsArtinianObject K := hA.1.hasFiniteLengthDModule.choose_spec.2
  let T := simpleSubobject hK
  let t : T.obj ⟶ A := (simpleSubobjectArrow hK).hom
  have : Mono t := inferInstanceAs
      (Mono ((isQuasicoherentDModule _).ι.map (simpleSubobjectArrow hK)))
  obtain ⟨ν, hν, hT⟩ := exists_isIntersectionCohomology_of_mono hG P ρ t hA
    ⟨T.property, inferInstanceAs (Simple T)⟩
  have hTs := IsIntersectionCohomology.isSatakeModule hG P ρ hν hT
  have hQ := isSatakeModule_of_epi hA (cokernel.π t)
    (isQuasicoherentDModule_cokernel t T.property hA.1.isQuasicoherent)
  have := (injective_map_of_mono (P := SheafOfModules.instPreadditive _) rfl
    (injective_totalPointPushforward hG P ρ N) t hTs hA
    hQ).subsingleton
  have := subsingleton_weightFunctor_of_totalPointPushforward hG P ρ N hTs this ν
  have h0 := (finrank_weightFunctor_intersectionCohomology hG P ρ N ν hν hT
    (P.grassmannianPoint_mem_arcOrbit ν)).2
  rw [Module.finrank_zero_of_subsingleton] at h0
  exact lt_irrefl 0 h0

/-- **Total cohomology is faithful on Satake modules.** -/
theorem eq_zero_of_totalPointPushforward_map
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hB : ρ.IsSatakeModule P N B) (φ : A ⟶ B)
    (h : (totalPointPushforward (ρ.latticeAmbient N k)).map φ = 0) : φ = 0 := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have hKq := isQuasicoherentDModule_kernel φ hA.1.isQuasicoherent hB.1.isQuasicoherent
  have hI := isSatakeModule_of_epi hA (Abelian.coimage.π φ)
    (isQuasicoherentDModule_cokernel (kernel.ι φ) hKq hA.1.isQuasicoherent)
  exact eq_zero_of_map_eq_zero (P := SheafOfModules.instPreadditive _) rfl
    (injective_totalPointPushforward hG P ρ N)
    (surjective_totalPointPushforward hG P ρ N) (isZero_of_totalPointPushforward hG P ρ N) hA hB
    (isSatakeModule_of_mono hA (kernel.ι φ) hKq) hI (isSatakeModule_of_epi hB
      (cokernel.π (Abelian.factorThruCoimage φ)) (isQuasicoherentDModule_cokernel _
        hI.1.isQuasicoherent hB.1.isQuasicoherent)) h

end SatakePackage.LanglandsSatake

end
