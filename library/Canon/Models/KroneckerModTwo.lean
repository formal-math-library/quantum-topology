import Canon.Models.SingularCupGraded
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace


open CategoryTheory Opposite Limits TopPair AlgebraicTopology Simplicial

noncomputable section

namespace KroneckerModTwo

abbrev R : Type := ULift.{0} (ZMod 2)

abbrev F : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

abbrev K (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  (TopCat.toSSet.obj X).chainComplex F

theorem negOnePow_smul (k : ℕ) (x : R) : ((-1 : ℤ) ^ k) • x = x := by
  rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h]
  · exact one_smul _ _
  · rw [neg_smul, one_smul]
    exact ULift.ext _ _ (ZMod.neg_eq_self_mod_two _)

theorem negOnePow_smul' (k : ℕ) (x : ZMod 2) : ((-1 : ℤ) ^ k) • x = x := by
  rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h]
  · exact one_smul _ _
  · rw [neg_smul, one_smul]
    exact ZMod.neg_eq_self_mod_two _

def evalChain (X : TopCat.{0}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    (K X).X n ⟶ F :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan F n)
    fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (c σ).down)

theorem ι_evalChain (X : TopCat.{0}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ evalChain X n c =
      ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (c σ).down) :=
  Cofan.IsColimit.fac _ _ σ

theorem evalChain_add (X : TopCat.{0}) (n : ℕ) (c c' : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    evalChain X n (c + c') = evalChain X n c + evalChain X n c' := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [Preadditive.comp_add, ι_evalChain, ι_evalChain, ι_evalChain]
  ext
  simp

theorem evalChain_zero (X : TopCat.{0}) (n : ℕ) : evalChain X n 0 = 0 := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [Limits.comp_zero, ι_evalChain]
  ext
  simp

theorem d_evalChain (X : TopCat.{0}) (m : ℕ) (b : (TopCat.toSSet.obj X) _⦋m⦌ → R) :
    (K X).d (m + 1) m ≫ evalChain X m b =
      evalChain X (m + 1) (singularCochainCoboundary R R X m b) := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [SSet.ιChainComplex_d_assoc, ι_evalChain, Preadditive.sum_comp]
  ext
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, Pi.smul_apply, LinearMap.funLeft_apply, negOnePow_smul,
    ModuleCat.hom_sum, ModuleCat.hom_zsmul, Preadditive.zsmul_comp, ι_evalChain,
    ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]
  refine Eq.trans ?_ (map_sum (AddEquiv.ulift (α := ZMod 2)) _ _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [negOnePow_smul']
  rfl

def cyclesEval (X : TopCat.{0}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    (K X).cycles n ⟶ F :=
  (K X).iCycles n ≫ evalChain X n c

theorem toCycles_cyclesEval (X : TopCat.{0}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (hc : singularCochainCoboundary R R X n c = 0) :
    (K X).toCycles (n + 1) n ≫ cyclesEval X n c = 0 := by
  rw [cyclesEval, HomologicalComplex.toCycles_i_assoc, d_evalChain, hc, evalChain_zero]

def homEval (X : TopCat.{0}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (hc : singularCochainCoboundary R R X n c = 0) : (K X).homology n ⟶ F :=
  ((K X).homologyIsCokernel (n + 1) n (by simp)).desc
    (CokernelCofork.ofπ _ (toCycles_cyclesEval X n c hc))

theorem π_homEval (X : TopCat.{0}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (hc : singularCochainCoboundary R R X n c = 0) :
    (K X).homologyπ n ≫ homEval X n c hc = cyclesEval X n c :=
  Cofork.IsColimit.π_desc ((K X).homologyIsCokernel (n + 1) n (by simp))

theorem homEval_eq (X : TopCat.{0}) (n : ℕ) (c c' : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (hc : singularCochainCoboundary R R X n c = 0)
    (hc' : singularCochainCoboundary R R X n c' = 0) (h : cyclesEval X n c = cyclesEval X n c') :
    homEval X n c hc = homEval X n c' hc' := by
  rw [← cancel_epi ((K X).homologyπ n), π_homEval, π_homEval, h]

abbrev Z (X : TopCat.{0}) (n : ℕ) : Submodule R ((TopCat.toSSet.obj X) _⦋n⦌ → R) :=
  relativeSingularCocycles R R X {SingularCup.absSet X} n

theorem coboundary_eq_zero {X : TopCat.{0}} {n : ℕ} (z : Z X n) :
    singularCochainCoboundary R R X n z.1 = 0 :=
  LinearMap.mem_ker.1 z.2.2

def cocyclePair (X : TopCat.{0}) (n : ℕ) : Z X n →+ ((K X).homology n →+ ZMod 2) where
  toFun z := (homEval X n z.1 (coboundary_eq_zero z)).hom.toAddMonoidHom
  map_zero' := by
    have : homEval X n (0 : Z X n).1 (coboundary_eq_zero 0) = 0 := by
      rw [← cancel_epi ((K X).homologyπ n), π_homEval, Limits.comp_zero, cyclesEval,
        ZeroMemClass.coe_zero, evalChain_zero, Limits.comp_zero]
    ext a
    rw [this]
    rfl
  map_add' z z' := by
    have : homEval X n (z + z').1 (coboundary_eq_zero (z + z')) =
        homEval X n z.1 (coboundary_eq_zero z) + homEval X n z'.1 (coboundary_eq_zero z') := by
      rw [← cancel_epi ((K X).homologyπ n), π_homEval, Preadditive.comp_add, π_homEval,
        π_homEval, cyclesEval, cyclesEval, cyclesEval, Submodule.coe_add, evalChain_add,
        Preadditive.comp_add]
    ext a
    rw [this]
    rfl

theorem cocyclePair_coboundary (X : TopCat.{0}) (n : ℕ) (z : Z X n)
    (hz : z ∈ (relativeSingularCoboundaries R R X {SingularCup.absSet X} n).comap
      (Z X n).subtype) : cocyclePair X n z = 0 := by
  have : homEval X n z.1 (coboundary_eq_zero z) = 0 := by
    rw [← cancel_epi ((K X).homologyπ n), π_homEval, Limits.comp_zero, cyclesEval]
    cases n with
    | zero =>
      have h0 : z.1 = 0 := (Submodule.mem_bot R).1 hz
      rw [h0, evalChain_zero, Limits.comp_zero]
    | succ m =>
      obtain ⟨b, -, hb⟩ := hz
      rw [show z.1 = _ from hb.symm, ← d_evalChain, HomologicalComplex.iCycles_d_assoc,
        Limits.zero_comp]
  ext a
  change (homEval X n z.1 (coboundary_eq_zero z)).hom a = 0
  rw [this]
  rfl

def classPair (X : TopCat.{0}) (n : ℕ) :
    relativeSingularCohomology R R X {SingularCup.absSet X} n →+ ((K X).homology n →+ ZMod 2) :=
  QuotientAddGroup.lift _ (cocyclePair X n) fun z hz => cocyclePair_coboundary X n z hz

def pair (X : TopCat.{0}) (n : ℕ) :
    (incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) n).obj (op X) →+
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj X →+ ZMod 2 :=
  (classPair X n).comp (SingularCup.absEquiv R X n).toAddMonoidHom

theorem classPair_mk (X : TopCat.{0}) (n : ℕ) (z : Z X n) (a : (K X).homology n) :
    classPair X n (Submodule.Quotient.mk z) a = (homEval X n z.1 (coboundary_eq_zero z)).hom a :=
  rfl

theorem evalChain_map {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : (TopCat.toSSet.obj Y) _⦋n⦌ → R) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) F).f n ≫ evalChain Y n c =
      evalChain X n (fun σ => c ((TopCat.toSSet.map f).app _ σ)) := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [SSet.ι_chainComplexMap_f_assoc, ι_evalChain, ι_evalChain]

theorem homologyMap_homEval {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : (TopCat.toSSet.obj Y) _⦋n⦌ → R) (hc : singularCochainCoboundary R R Y n c = 0)
    (hc' : singularCochainCoboundary R R X n (fun σ => c ((TopCat.toSSet.map f).app _ σ)) = 0) :
    HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) F) n ≫
      homEval Y n c hc = homEval X n _ hc' := by
  rw [← cancel_epi ((K X).homologyπ n), HomologicalComplex.homologyπ_naturality_assoc,
    π_homEval, π_homEval, cyclesEval, cyclesEval, HomologicalComplex.cyclesMap_i_assoc,
    evalChain_map]

theorem coboundary_funLeft {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : (TopCat.toSSet.obj Y) _⦋n⦌ → R) :
    singularCochainCoboundary R R X n
        (LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋n⦌)) c) =
      LinearMap.funLeft R R ((TopCat.toSSet.map f).app (op ⦋n + 1⦌))
        (singularCochainCoboundary R R Y n c) := by
  ext σ
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply, NatTrans.naturality_apply]

theorem map_pair {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (v : (incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) n).obj (op Y))
    (a : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj X) :
    pair X n (((incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) n).map f.op).hom v)
        a =
      pair Y n v ((((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map f).hom a) := by
  change classPair X n (SingularCup.pairEquiv R (incl.obj X) n
      (((SingularCohomology.cohomology R (ModuleCat.of R R) (Int.ofNat n)).map
        (incl.map f).op).hom v)) a =
    classPair Y n (SingularCup.pairEquiv R (incl.obj Y) n v)
      ((HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) F) n).hom a)
  rw [SingularCup.pairEquiv_natural]
  generalize SingularCup.pairEquiv R (incl.obj Y) n v = w
  induction w using Submodule.Quotient.induction_on with
  | H z =>
    have h := coboundary_funLeft f n z.1
    have hz : singularCochainCoboundary R R Y n z.1 = 0 := LinearMap.mem_ker.1 z.2.2
    exact (congrArg (fun g => ModuleCat.Hom.hom g a)
      (homologyMap_homEval f n z.1 hz (h.trans (by rw [hz, map_zero])))).symm


theorem evalChain_injective (X : TopCat.{0}) (n : ℕ) : Function.Injective (evalChain X n) := by
  intro c c' h
  funext σ
  have e := congrArg (fun g : (K X).X n ⟶ F =>
    ((TopCat.toSSet.obj X).ιChainComplex (R := F) σ ≫ g).hom (1 : ZMod 2)) h
  simp only [ι_evalChain, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at e
  exact ULift.ext _ _ e

def cochainOf (X : TopCat.{0}) (n : ℕ) (g : (K X).X n →ₗ[ZMod 2] ZMod 2) :
    (TopCat.toSSet.obj X) _⦋n⦌ → R :=
  fun σ => ⟨g (((TopCat.toSSet.obj X).ιChainComplex (R := F) σ).hom 1)⟩

theorem evalChain_cochainOf (X : TopCat.{0}) (n : ℕ) (g : (K X).X n →ₗ[ZMod 2] ZMod 2) :
    evalChain X n (cochainOf X n g) = ModuleCat.ofHom g := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [ι_evalChain]
  ext
  simp [cochainOf]

theorem mem_relativeSingularCochains (X : TopCat.{0}) (n : ℕ)
    (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    c ∈ relativeSingularCochains R R X {SingularCup.absSet X} n := by
  simp only [relativeSingularCochains, Submodule.mem_iInf]
  rintro σ ⟨A, hA, hσ⟩
  rw [Set.mem_singleton_iff] at hA
  subst hA
  obtain ⟨y, _⟩ := hσ (Set.range_nonempty _).some_mem
  exact y.elim

theorem exists_comp_eq {V W : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W]
    [Module (ZMod 2) W] (d : V →ₗ[ZMod 2] W) (g : V →ₗ[ZMod 2] ZMod 2)
    (h : LinearMap.ker d ≤ LinearMap.ker g) : ∃ k : W →ₗ[ZMod 2] ZMod 2, k ∘ₗ d = g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := LinearMap.exists_extend (K := ZMod 2) (V := W) (p := LinearMap.range d)
    (((LinearMap.ker d).liftQ g h).comp d.quotKerEquivRange.symm.toLinearMap)
  refine ⟨k, LinearMap.ext fun x => ?_⟩
  have e1 := LinearMap.congr_fun hk ⟨d x, d.mem_range_self x⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image] at e1
  exact e1

theorem classPair_injective (X : TopCat.{0}) (n : ℕ) : Function.Injective (classPair X n) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  induction w using Submodule.Quotient.induction_on with
  | H z =>
  have he : homEval X n z.1 (coboundary_eq_zero z) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact DFunLike.congr_fun hw a
  have hcyc : (K X).iCycles n ≫ evalChain X n z.1 = 0 := by
    rw [← cyclesEval, ← π_homEval X n z.1 (coboundary_eq_zero z), he, Limits.comp_zero]
  rw [Submodule.Quotient.mk_eq_zero]
  cases n with
  | zero =>
    have : IsIso ((K X).iCycles 0) := (K X).isIso_iCycles 0 0 (by simp) (by simp)
    have h0 : evalChain X 0 z.1 = evalChain X 0 0 := by
      rw [evalChain_zero, ← cancel_epi ((K X).iCycles 0), hcyc, Limits.comp_zero]
    show z.1 ∈ (⊥ : Submodule R _)
    rw [Submodule.mem_bot]
    exact evalChain_injective X 0 h0
  | succ m =>
    have hker : LinearMap.ker ((K X).d (m + 1) m).hom ≤
        LinearMap.ker (evalChain X (m + 1) z.1).hom := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← (K X).i_cyclesMk x m (by simp) hx]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcyc) _
    obtain ⟨k, hk⟩ := exists_comp_eq _ _ hker
    refine ⟨cochainOf X m k, mem_relativeSingularCochains X m _, evalChain_injective X (m + 1) ?_⟩
    rw [← d_evalChain, evalChain_cochainOf]
    ext x
    exact LinearMap.congr_fun hk x

theorem exists_leftInverse {V W : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W]
    [Module (ZMod 2) W] (i : V →ₗ[ZMod 2] W) (hi : Function.Injective i) :
    ∃ r : W →ₗ[ZMod 2] V, ∀ x, r (i x) = x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  exact ⟨r, fun x => LinearMap.congr_fun hr x⟩

theorem classPair_surjective (X : TopCat.{0}) (n : ℕ) : Function.Surjective (classPair X n) := by
  intro φ
  obtain ⟨r, hr⟩ := exists_leftInverse ((K X).iCycles n).hom
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
  let g : (K X).X n →ₗ[ZMod 2] ZMod 2 :=
    (φ.toZModLinearMap 2) ∘ₗ ((K X).homologyπ n).hom ∘ₗ r
  have h1 : ∀ x, (evalChain X n (cochainOf X n g)).hom (((K X).iCycles n).hom x) =
      φ (((K X).homologyπ n).hom x) := by
    intro x
    rw [evalChain_cochainOf]
    simp only [ModuleCat.hom_ofHom, g, LinearMap.comp_apply, hr]
    rfl
  have hc : singularCochainCoboundary R R X n (cochainOf X n g) = 0 := by
    refine evalChain_injective X (n + 1) ?_
    rw [← d_evalChain, evalChain_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    have e1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((K X).toCycles_i (n + 1) n)) y
    have e2 := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom ((K X).toCycles_comp_homologyπ (n + 1) n)) y
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at e1 e2 ⊢
    rw [← e1, h1, e2, map_zero]
  refine ⟨Submodule.Quotient.mk ⟨cochainOf X n g,
    mem_relativeSingularCochains X n _, LinearMap.mem_ker.2 hc⟩, ?_⟩
  ext a
  change (homEval X n _ hc).hom a = φ a
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective ((K X).homologyπ n)).1 inferInstance a
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (π_homEval X n _ hc)) x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, cyclesEval] at e
  rw [e, h1]

theorem bijective_pair (X : TopCat.{0}) (n : ℕ) : Function.Bijective (pair X n) :=
  (Function.Bijective.comp ⟨classPair_injective X n, classPair_surjective X n⟩
    (SingularCup.absEquiv R X n).bijective :)


theorem evalChain_single (X : TopCat.{0}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (evalChain X n c).hom (((TopCat.toSSet.obj X).ιChainComplex (R := F) σ).hom 1) =
      (c σ).down := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ι_evalChain X n c σ)) 1
  simpa using e

theorem pair_mk (X : TopCat.{0}) (n : ℕ) (z : Z X n) (y : (K X).cycles n) :
    pair X n ((SingularCup.absEquiv R X n).symm (Submodule.Quotient.mk z))
        (((K X).homologyπ n).hom y) = (evalChain X n z.1).hom (((K X).iCycles n).hom y) := by
  change classPair X n ((SingularCup.absEquiv R X n) ((SingularCup.absEquiv R X n).symm
    (Submodule.Quotient.mk z))) _ = _
  rw [AddEquiv.apply_symm_apply, classPair_mk]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (π_homEval X n z.1 _)) y

end KroneckerModTwo
