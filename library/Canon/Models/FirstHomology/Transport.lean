import Canon.Topology.ThreeManifold.Lagrangian.IntersectionLaw
import Canon.AlgebraicTopology.SingularHomology.Chains.Sanity
import Canon.Topology.ThreeManifold.HomologySphere.FiniteType
import Canon.Models.FirstHomology


noncomputable section
open CategoryTheory Set
open Topology AlgebraicTopology

namespace FirstHomology.Transport


section Real
variable {A B : Type}
  [TopologicalSpace A] [TopologicalSpace B]

theorem realH1_eq (T : Type) [TopologicalSpace T] :
    realH1 T = H1 ℝ T := rfl

theorem realH1Map_eq (g : C(A, B)) :
    realH1Map g = H1map ℝ g := rfl

theorem realH1MapHomeomorph_eq (φ : A ≃ₜ B) :
    realH1MapHomeomorph φ = H1map ℝ ⟨φ, φ.continuous⟩ := rfl

def realH1Equiv (φ : A ≃ₜ B) :
    realH1 A ≃ₗ[ℝ] realH1 B :=
  H1equiv ℝ φ

theorem realH1Equiv_eq (φ : A ≃ₜ B) :
    realH1Equiv φ = H1equiv ℝ φ := rfl

@[simp]
theorem realH1Equiv_apply (φ : A ≃ₜ B) (u : realH1 A) :
    realH1Equiv φ u = realH1MapHomeomorph φ u := rfl

theorem realH1Equiv_apply' (φ : A ≃ₜ B) (u : realH1 A) :
    realH1Equiv φ u = H1map ℝ ⟨φ, φ.continuous⟩ u := rfl

@[simp]
theorem realH1Equiv_symm (φ : A ≃ₜ B) :
    (realH1Equiv φ).symm = realH1Equiv φ.symm := rfl

theorem realH1Equiv_cls (φ : A ≃ₜ B) {a : A} (p : Path a a) :
    realH1Equiv φ (cls ℝ p) = cls ℝ (p.map φ.continuous) := by
  exact H1equiv_cls ℝ φ p

theorem realH1Map_cls (g : C(A, B)) {a : A} (p : Path a a) :
    realH1Map g (cls ℝ p) = cls ℝ (p.map g.continuous) := by
  exact H1map_cls ℝ g p

theorem realH1Map_clsMap (g : C(A, B)) (c : C(Circle, A)) :
    realH1Map g (clsMap ℝ c) = clsMap ℝ (g.comp c) := by
  exact H1map_clsMap ℝ g c

theorem exists_form_realH1_torus :
    ∃ β : LinearMap.BilinForm ℝ (realH1 Torus),
      β (cls ℝ muLoop) (cls ℝ lamLoop) = 1 ∧ β.IsAlt ∧ β.Nondegenerate := by
  have alt := torusForm_isAlt ℝ
  have nondeg := torusForm_nondegenerate ℝ
  exact ⟨torusForm ℝ, torusForm_mu_lam ℝ, alt, nondeg⟩

def realH1Form (k : Torus ≃ₜ A) :
    LinearMap.BilinForm ℝ (realH1 A) :=
  formOf ℝ k

theorem realH1Form_apply (k : Torus ≃ₜ A) (u v : realH1 Torus) :
    realH1Form k (realH1Equiv k u) (realH1Equiv k v) = torusForm ℝ u v := by
  exact formOf_apply ℝ k u v

theorem realH1Form_isAlt (k : Torus ≃ₜ A) : (realH1Form k).IsAlt :=
  formOf_isAlt ℝ k

theorem realH1Form_nondegenerate (k : Torus ≃ₜ A) : (realH1Form k).Nondegenerate :=
  formOf_nondegenerate ℝ k

def realH1Basis (k : Torus ≃ₜ A) :
    Module.Basis (Fin 2) ℝ (realH1 A) :=
  basisOf ℝ k

@[simp]
theorem realH1Basis_zero (k : Torus ≃ₜ A) :
    realH1Basis k 0 = cls ℝ (muLoop.map k.continuous) := by
  exact basisOf_zero ℝ k

@[simp]
theorem realH1Basis_one (k : Torus ≃ₜ A) :
    realH1Basis k 1 = cls ℝ (lamLoop.map k.continuous) := by
  exact basisOf_one ℝ k

theorem realH1_maximal_isotropic (k : Torus ≃ₜ A) (m n : ℤ) (cop : IsCoprime m n) :
    Maximal
      (fun V : Submodule ℝ (realH1 A) => ∀ u ∈ V, ∀ v ∈ V, realH1Form k u v = 0)
      (ℝ ∙ cls ℝ ((pqCurve m n).map k.continuous)) :=
  maximal_isotropic_of ℝ k m n cop

end Real


@[inherit_doc]
local notation "SS" => singularSet
@[inherit_doc]
local notation "KK" => singularComplex


section Chains
open Singular Simplicial

variable (A : Type)
  [TopologicalSpace A]

def bdry2 : (TopCat.of A).SingularChain 2 →ₗ[ℤ]
    LinearMap.ker ((TopCat.of A).singularBoundary 0) :=
  ((TopCat.of A).singularBoundary 1).codRestrict _ fun c => by
    have sq := LinearMap.congr_fun
      (TopCat.singularBoundary_comp_singularBoundary (TopCat.of A) 0) c
    exact sq

abbrev ChainH1 : Type :=
  LinearMap.ker ((TopCat.of A).singularBoundary 0) ⧸
    LinearMap.range (bdry2 A)

def toKK (k : ℕ) :
    (TopCat.of A).SingularChain k →ₗ[ℤ] (KK ℤ A).X k :=
  (TopCat.toSingularChainComplex (TopCat.of A) k).toLinearMap

lemma toKK_injective (k : ℕ) : Function.Injective (toKK A k) := by
  intro c₁ c₂ same
  exact (TopCat.toSingularChainComplex (TopCat.of A) k).injective same

lemma toKK_surjective (k : ℕ) : Function.Surjective (toKK A k) := by
  intro v
  exact (TopCat.toSingularChainComplex (TopCat.of A) k).surjective v

variable {A}

lemma toKK_single (k : ℕ) (s : (SS A) _⦋k⦌) :
    toKK A k (Finsupp.single s 1) = gen ℤ s := by
  exact TopCat.toSingularChainComplex_single (TopCat.of A) k s 1

lemma d_toKK (k : ℕ) (b : (TopCat.of A).SingularChain (k + 1)) :
    ((KK ℤ A).d (k + 1) k).hom (toKK A (k + 1) b) =
      toKK A k ((TopCat.of A).singularBoundary k b) := by
  exact TopCat.singularBoundary_toSingularChainComplex (TopCat.of A) k b

lemma d_toKK_cycle (w : LinearMap.ker ((TopCat.of A).singularBoundary 0)) :
    ((KK ℤ A).d 1 0).hom (toKK A 1 w.1) = 0 := by
  calc ((KK ℤ A).d 1 0).hom (toKK A 1 w.1)
      = toKK A 0 ((TopCat.of A).singularBoundary 0 w.1) := d_toKK 0 w.1
    _ = toKK A 0 0 := congrArg (toKK A 0) (LinearMap.mem_ker.1 w.2)
    _ = 0 := map_zero (toKK A 0)

variable (A)

def liftZ :
    ModuleCat.of ℤ (LinearMap.ker ((TopCat.of A).singularBoundary 0)) ⟶ (KK ℤ A).cycles 1 :=
  (KK ℤ A).liftCycles
    (ModuleCat.ofHom
      (toKK A 1 ∘ₗ (LinearMap.ker ((TopCat.of A).singularBoundary 0)).subtype))
    0 (ChainComplex.next_nat_succ 0) (ModuleCat.hom_ext <| LinearMap.ext fun z => d_toKK_cycle z)

lemma liftZ_apply (w : LinearMap.ker ((TopCat.of A).singularBoundary 0)) :
    (liftZ A).hom w = cyc (toKK A 1 w.1) (d_toKK_cycle w) := by
  symm
  apply cyc_eq
  change (liftZ A ≫ (KK ℤ A).iCycles 1).hom w = _
  exact congrArg
    (fun m : ModuleCat.of ℤ (LinearMap.ker ((TopCat.of A).singularBoundary 0)) ⟶
      (KK ℤ A).X 1 => m.hom w)
    ((KK ℤ A).liftCycles_i _ _ _ _)

def cycToH1 :
    LinearMap.ker ((TopCat.of A).singularBoundary 0) →ₗ[ℤ] H1 ℤ A :=
  (liftZ A ≫ (KK ℤ A).homologyπ 1).hom

lemma cycToH1_apply (w : LinearMap.ker ((TopCat.of A).singularBoundary 0)) :
    cycToH1 A w =
      ((KK ℤ A).homologyπ 1).hom (cyc (toKK A 1 w.1) (d_toKK_cycle w)) := by
  have onClasses := congrArg ((KK ℤ A).homologyπ 1).hom (liftZ_apply A w)
  exact onClasses

lemma cycToH1_bdry2 (b : (TopCat.of A).SingularChain 2) :
    cycToH1 A (bdry2 A b) = 0 := by
  have onCycles : cyc (toKK A 1 (bdry2 A b).1) (d_toKK_cycle _) =
      ((KK ℤ A).toCycles 2 1).hom (toKK A 2 b) := by
    apply cyc_eq
    change ((KK ℤ A).toCycles 2 1 ≫ (KK ℤ A).iCycles 1).hom _ = _
    rewrite [HomologicalComplex.toCycles_i]
    exact d_toKK 1 b
  have killed := congrArg (fun m => m.hom (toKK A 2 b))
    ((KK ℤ A).toCycles_comp_homologyπ 2 1)
  rw [cycToH1_apply, onCycles]
  exact killed

def chainToH1 :
    ChainH1 A →ₗ[ℤ] H1 ℤ A :=
  (LinearMap.range (bdry2 A)).liftQ (cycToH1 A) (by
    rintro _ ⟨bd, rfl⟩
    exact LinearMap.mem_ker.2 (cycToH1_bdry2 A bd))

lemma chainToH1_mk (w : LinearMap.ker ((TopCat.of A).singularBoundary 0)) :
    chainToH1 A (Submodule.Quotient.mk w) = cycToH1 A w := rfl

lemma homologyπ_eq_zero {c : (KK ℤ A).cycles 1}
    (hc : ((KK ℤ A).homologyπ 1).hom c = 0) :
    ∃ v, ((KK ℤ A).toCycles 2 1).hom v = c := by
  let T : ShortComplex (ModuleCat.{0} ℤ) :=
    ShortComplex.mk ((KK ℤ A).toCycles 2 1)
      ((KK ℤ A).homologyπ 1) ((KK ℤ A).toCycles_comp_homologyπ 2 1)
  have exT : T.Exact :=
    ShortComplex.exact_of_g_is_cokernel T ((KK ℤ A).homologyIsCokernel 2 1 (by simp))
  have lifts := (ShortComplex.moduleCat_exact_iff T).1 exT
  exact lifts c hc

lemma chainToH1_injective :
    Function.Injective (chainToH1 A) := by
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun t ht => ?_)
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  rw [chainToH1_mk, cycToH1_apply] at ht
  obtain ⟨v, hv⟩ := homologyπ_eq_zero A ht
  obtain ⟨c, rfl⟩ := toKK_surjective A 2 v
  have inChains := congrArg ((KK ℤ A).iCycles 1).hom hv
  change ((KK ℤ A).toCycles 2 1 ≫ (KK ℤ A).iCycles 1).hom _ = _ at inChains
  rw [HomologicalComplex.toCycles_i, iCycles_cyc] at inChains
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  refine ⟨c, Subtype.ext (toKK_injective A 1 ?_)⟩
  exact (d_toKK 1 c).symm.trans inChains

lemma chainToH1_surjective :
    Function.Surjective (chainToH1 A) := by
  intro t
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((KK ℤ A).homologyπ 1)).1 inferInstance t
  have closed : ((KK ℤ A).d 1 0).hom (((KK ℤ A).iCycles 1).hom c) = 0 := by
    change ((KK ℤ A).iCycles 1 ≫ (KK ℤ A).d 1 0).hom c = 0
    rw [HomologicalComplex.iCycles_d]
    rfl
  obtain ⟨w, hw⟩ := toKK_surjective A 1 (((KK ℤ A).iCycles 1).hom c)
  have inKer : w ∈ LinearMap.ker ((TopCat.of A).singularBoundary 0) := by
    refine LinearMap.mem_ker.2 (toKK_injective A 0 ?_)
    rw [map_zero, ← d_toKK 0 w]
    change ((KK ℤ A).d 1 0).hom (toKK A 1 w) = 0
    rw [hw]
    exact closed
  refine ⟨Submodule.Quotient.mk ⟨w, inKer⟩, ?_⟩
  rw [chainToH1_mk, cycToH1_apply]
  congr 1
  apply cyc_eq
  exact hw.symm

def chainH1Equiv :
    ChainH1 A ≃ₗ[ℤ] H1 ℤ A :=
  LinearEquiv.ofBijective (chainToH1 A)
    ⟨chainToH1_injective A, chainToH1_surjective A⟩

theorem chainH1Equiv_mk (w : LinearMap.ker ((TopCat.of A).singularBoundary 0)) :
    chainH1Equiv A (Submodule.Quotient.mk w) = cycToH1 A w := rfl

theorem cycToH1_eq_zero_iff (w : LinearMap.ker ((TopCat.of A).singularBoundary 0)) :
    cycToH1 A w = 0 ↔
      w.1 ∈ LinearMap.range ((TopCat.of A).singularBoundary 1) := by
  constructor
  · intro vanish
    have sameClass : chainToH1 A (Submodule.Quotient.mk w) = chainToH1 A 0 :=
      (chainToH1_mk A w).trans (vanish.trans (map_zero (chainToH1 A)).symm)
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 (chainToH1_injective A sameClass)
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨c, hc⟩
    obtain rfl : bdry2 A c = w := Subtype.ext hc
    exact cycToH1_bdry2 A c

theorem ker_le_range_iff :
    LinearMap.ker ((TopCat.of A).singularBoundary 0) ≤
      LinearMap.range ((TopCat.of A).singularBoundary 1) ↔
    Subsingleton (H1 ℤ A) := by
  refine ⟨fun incl => ?_, fun triv w hw => ?_⟩
  · refine subsingleton_of_forall_eq 0 fun t => ?_
    obtain ⟨r, rfl⟩ := chainToH1_surjective A t
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    exact (chainToH1_mk A w).trans ((cycToH1_eq_zero_iff A w).2 (incl w.2))
  · exact (cycToH1_eq_zero_iff A ⟨w, hw⟩).1 (Subsingleton.elim _ _)

variable {A}

lemma bd_single_loop {a : A} (p : Path a a) :
    Finsupp.single (sim1 (pth p)) (1 : ℤ) ∈
      LinearMap.ker ((TopCat.of A).singularBoundary 0) := by
  refine LinearMap.mem_ker.2 ?_
  apply toKK_injective A 0
  rw [map_zero, ← d_toKK 0]
  change ((KK ℤ A).d 1 0).hom (toKK A 1 (Finsupp.single (sim1 (pth p)) 1)) = 0
  rw [toKK_single, d_sim1]
  exact sub_self _

def chainCls {a : A} (p : Path a a) : ChainH1 A :=
  Submodule.Quotient.mk
    ⟨Finsupp.single (sim1 (pth p)) 1, bd_single_loop p⟩

theorem chainH1Equiv_chainCls {a : A} (p : Path a a) :
    chainH1Equiv A (chainCls p) = cls ℤ p := by
  rw [chainCls, chainH1Equiv_mk, cycToH1_apply, cls, kap_apply]
  congr 1
  apply cyc_eq
  rewrite [iCycles_cyc]
  rw [c1_ch, toKK_single]

variable {B : Type}
  [TopologicalSpace B]

def cycMap (g : C(A, B)) :
    LinearMap.ker ((TopCat.of A).singularBoundary 0) →ₗ[ℤ]
      LinearMap.ker ((TopCat.of B).singularBoundary 0) :=
  (TopCat.pushChain (TopCat.ofHom g) 1).restrict fun w hw => by
    refine LinearMap.mem_ker.2 ?_
    change (TopCat.of B).singularBoundary 0 (TopCat.pushChain (TopCat.ofHom g) (0 + 1) w) = 0
    rw [TopCat.singularBoundary_pushChain, LinearMap.mem_ker.1 hw, map_zero]

def chainH1Map (g : C(A, B)) :
    ChainH1 A →ₗ[ℤ] ChainH1 B :=
  (LinearMap.range (bdry2 A)).mapQ (LinearMap.range (bdry2 B)) (cycMap g) (by
    rintro _ ⟨bd, rfl⟩
    exact ⟨TopCat.pushChain (TopCat.ofHom g) 2 bd,
      Subtype.ext (TopCat.singularBoundary_pushChain (TopCat.ofHom g) 1 bd)⟩)

theorem chainH1Equiv_natural (g : C(A, B)) (t : ChainH1 A) :
    chainH1Equiv B (chainH1Map g t) = H1map ℤ g (chainH1Equiv A t) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  rewrite [chainH1Map, Submodule.mapQ_apply]
  rw [chainH1Equiv_mk, chainH1Equiv_mk, H1map_eq, cycToH1_apply, cycToH1_apply]
  change _ = ((KK ℤ A).homologyπ 1 ≫ HomologicalComplex.homologyMap (cmap (R := ℤ) g) 1).hom _
  rewrite [HomologicalComplex.homologyπ_naturality]
  change _ = ((KK ℤ B).homologyπ 1).hom ((HomologicalComplex.cyclesMap (cmap (R := ℤ) g) 1).hom _)
  congr 1
  apply cyc_eq
  change (HomologicalComplex.cyclesMap (cmap (R := ℤ) g) 1 ≫ (KK ℤ B).iCycles 1).hom _ = _
  rewrite [HomologicalComplex.cyclesMap_i]
  change ((cmap (R := ℤ) g).f 1).hom (((KK ℤ A).iCycles 1).hom _) = _
  rewrite [iCycles_cyc]
  exact TopCat.pushChain_toSingularChainComplex (TopCat.ofHom g) 1 w.1

theorem chainH1Equiv_comp (g : C(A, B)) :
    (chainH1Equiv B).toLinearMap ∘ₗ chainH1Map g =
      H1map ℤ g ∘ₗ (chainH1Equiv A).toLinearMap := by
  refine LinearMap.ext fun t => ?_
  exact chainH1Equiv_natural g t

theorem loopChain_eq (c : C(Circle, A)) :
    c.loopChain =
      Finsupp.single (sim1 (pth (circPath.map c.continuous))) 1 := by
  rw [ContinuousMap.loopChain]
  congr 1

theorem loopChain_mem (c : C(Circle, A)) :
    c.loopChain ∈ LinearMap.ker ((TopCat.of A).singularBoundary 0) := by
  rw [loopChain_eq]
  exact bd_single_loop (circPath.map c.continuous)

theorem chainH1Equiv_loopChain (c : C(Circle, A)) :
    chainH1Equiv A (Submodule.Quotient.mk ⟨c.loopChain, loopChain_mem c⟩) = clsMap ℤ c := by
  rewrite [clsMap_eq]
  rw [← chainH1Equiv_chainCls, chainCls]
  congr 2

end Chains


section Groups
open Singular Simplicial Limits

abbrev ZCoeff : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (ULift.{0} ℤ)

variable (X : Type)
  [TopologicalSpace X]

abbrev ZK : ChainComplex AddCommGrpCat.{0} ℕ :=
  (SS X).chainComplex ZCoeff

def toZ (k : ℕ) :
    (TopCat.of X).SingularChain k →+ (ZK X).X k :=
  Finsupp.liftAddHom fun τ =>
    ((SS X).ιChainComplex (R := ZCoeff) τ).hom.comp
      AddEquiv.ulift.symm.toAddMonoidHom

def fromZ (k : ℕ) :
    (ZK X).X k ⟶ AddCommGrpCat.of ((TopCat.of X).SingularChain k) :=
  Cofan.IsColimit.desc ((SS X).isColimitChainComplexXCofan ZCoeff k) fun τ =>
    AddCommGrpCat.ofHom
      ((Finsupp.singleAddHom τ).comp AddEquiv.ulift.toAddMonoidHom)

variable {X}

lemma toZ_single (k : ℕ) (τ : (SS X) _⦋k⦌) (j : ℤ) :
    toZ X k (Finsupp.single τ j) =
      ((SS X).ιChainComplex (R := ZCoeff) τ).hom (ULift.up j) := by
  rewrite [toZ]
  rw [Finsupp.liftAddHom_apply_single]
  rfl

lemma fromZ_ι (k : ℕ) (τ : (SS X) _⦋k⦌) (r : ULift.{0} ℤ) :
    (fromZ X k).hom (((SS X).ιChainComplex (R := ZCoeff) τ).hom r) =
      Finsupp.single τ r.down := by
  have onSummand := Cofan.IsColimit.fac ((SS X).isColimitChainComplexXCofan ZCoeff k)
    (fun ρ : (SS X) _⦋k⦌ => AddCommGrpCat.ofHom
      ((Finsupp.singleAddHom (M := ℤ) ρ).comp (AddEquiv.ulift (α := ℤ)).toAddMonoidHom)) τ
  exact congrArg (fun m => m.hom r) onSummand

-- `toZ` and `fromZ` undo each other, and `toZ` respects boundaries.

variable {U : Type}
  [TopologicalSpace U]

lemma fromZ_toZ (k : ℕ) (w : (TopCat.of U).SingularChain k) :
    (fromZ U k).hom (toZ U k w) = w := by
  suffices same : (fromZ U k).hom.comp (toZ U k) = AddMonoidHom.id _ by
    exact DFunLike.congr_fun same w
  refine Finsupp.addHom_ext fun τ j => ?_
  rewrite [AddMonoidHom.comp_apply, toZ_single]
  exact fromZ_ι k τ (ULift.up j)

lemma toZ_fromZ (k : ℕ) (v : (ZK U).X k) :
    toZ U k ((fromZ U k).hom v) = v := by
  suffices same : fromZ U k ≫ AddCommGrpCat.ofHom (toZ U k) = 𝟙 _ by
    exact congrArg (fun m => m.hom v) same
  refine SSet.chainComplex_hom_ext (fun τ => ?_)
  ext r
  change toZ U k ((fromZ U k).hom (((SS U).ιChainComplex (R := ZCoeff) τ).hom r)) = _
  rewrite [fromZ_ι]
  rewrite [toZ_single]
  rfl

lemma toZ_injective (k : ℕ) : Function.Injective (toZ U k) := by
  intro w₁ w₂ same
  calc
    w₁ = (fromZ U k).hom (toZ U k w₁) := (fromZ_toZ k w₁).symm
    _ = (fromZ U k).hom (toZ U k w₂) := by rw [same]
    _ = w₂ := fromZ_toZ k w₂

lemma toZ_surjective (k : ℕ) : Function.Surjective (toZ U k) :=
  fun v => ⟨(fromZ U k).hom v, toZ_fromZ k v⟩

lemma hom_sum_apply {P Q : AddCommGrpCat.{0}} {J : Type}
    (F : Finset J) (m : J → (P ⟶ Q)) (p : P) :
    (∑ j ∈ F, m j).hom p = ∑ j ∈ F, (m j).hom p := by
  exact map_sum (AddMonoidHom.mk' (fun q : P ⟶ Q => q.hom p) (fun _ _ => rfl)) m F

lemma d_toZ (k : ℕ) (b : (TopCat.of U).SingularChain (k + 1)) :
    ((ZK U).d (k + 1) k).hom (toZ U (k + 1) b) =
      toZ U k ((TopCat.of U).singularBoundary k b) := by
  suffices same : ((ZK U).d (k + 1) k).hom.comp (toZ U (k + 1)) =
      (toZ U k).comp ((TopCat.of U).singularBoundary k).toAddMonoidHom by
    exact DFunLike.congr_fun same b
  refine Finsupp.addHom_ext' fun τ => AddMonoidHom.ext_int ?_
  simp only [LinearMap.toAddMonoidHom_coe, Finsupp.singleAddHom_apply,
    AddMonoidHom.comp_apply]
  have onGen := congrArg (fun m => m.hom (ULift.up (1 : ℤ)))
    (SSet.ιChainComplex_d (SS U) ZCoeff τ)
  simp only [AddMonoidHom.comp_apply, AddCommGrpCat.hom_comp] at onGen
  rewrite [toZ_single, TopCat.singularBoundary_single, map_sum]
  rewrite [onGen, hom_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rewrite [map_zsmul, toZ_single]
  rewrite [AddCommGrpCat.hom_zsmul]
  rfl

lemma d_toZ_cycle (w : LinearMap.ker ((TopCat.of U).singularBoundary 0)) :
    ((ZK U).d 1 0).hom (toZ U 1 w.1) = 0 := by
  have closed := d_toZ 0 w.1
  rewrite [LinearMap.mem_ker.1 w.2, map_zero] at closed
  exact closed

variable (U)

def liftZ' :
    AddCommGrpCat.of (LinearMap.ker ((TopCat.of U).singularBoundary 0)) ⟶ (ZK U).cycles 1 :=
  (ZK U).liftCycles
    (AddCommGrpCat.ofHom
      ((toZ U 1).comp
        (LinearMap.ker ((TopCat.of U).singularBoundary 0)).subtype.toAddMonoidHom))
    0 (ChainComplex.next_nat_succ 0)
    (AddCommGrpCat.ext fun w => d_toZ_cycle w)

lemma iCycles_liftZ' (w : LinearMap.ker ((TopCat.of U).singularBoundary 0)) :
    ((ZK U).iCycles 1).hom ((liftZ' U).hom w) = toZ U 1 w.1 :=
  congrArg
    (fun m : AddCommGrpCat.of (LinearMap.ker ((TopCat.of U).singularBoundary 0)) ⟶
      (ZK U).X 1 => m.hom w)
    ((ZK U).liftCycles_i _ _ _ _)

lemma iCyclesZ_injective :
    Function.Injective ((ZK U).iCycles 1).hom :=
  (AddCommGrpCat.mono_iff_injective ((ZK U).iCycles 1)).1 inferInstance

def cycToZH1 :
    LinearMap.ker ((TopCat.of U).singularBoundary 0) →+ (ZK U).homology 1 :=
  (liftZ' U ≫ (ZK U).homologyπ 1).hom

lemma cycToZH1_bdry2 (b : (TopCat.of U).SingularChain 2) :
    cycToZH1 U (bdry2 U b) = 0 := by
  have onCycles :
      ((ZK U).toCycles 2 1).hom (toZ U 2 b) = (liftZ' U).hom (bdry2 U b) := by
    apply iCyclesZ_injective U
    rewrite [iCycles_liftZ' U]
    change ((ZK U).toCycles 2 1 ≫ (ZK U).iCycles 1).hom _ = _
    rewrite [HomologicalComplex.toCycles_i]
    exact d_toZ 1 b
  have killed := congrArg (fun m => m.hom (toZ U 2 b))
    ((ZK U).toCycles_comp_homologyπ 2 1)
  change ((ZK U).homologyπ 1).hom ((liftZ' U).hom (bdry2 U b)) = 0
  rewrite [← onCycles]
  exact killed

def chainToZH1 :
    ChainH1 U →ₗ[ℤ] (ZK U).homology 1 :=
  (LinearMap.range (bdry2 U)).liftQ (cycToZH1 U).toIntLinearMap (by
    rintro _ ⟨bd, rfl⟩
    exact cycToZH1_bdry2 U bd)

lemma chainToZH1_mk (w : LinearMap.ker ((TopCat.of U).singularBoundary 0)) :
    chainToZH1 U (Submodule.Quotient.mk w) =
      ((ZK U).homologyπ 1).hom ((liftZ' U).hom w) := rfl

lemma homologyπZ_eq_zero {c : (ZK U).cycles 1}
    (hc : ((ZK U).homologyπ 1).hom c = 0) :
    ∃ v, ((ZK U).toCycles 2 1).hom v = c := by
  let T : ShortComplex AddCommGrpCat.{0} :=
    ShortComplex.mk ((ZK U).toCycles 2 1)
      ((ZK U).homologyπ 1) ((ZK U).toCycles_comp_homologyπ 2 1)
  have exT : T.Exact :=
    ShortComplex.exact_of_g_is_cokernel T ((ZK U).homologyIsCokernel 2 1 (by simp))
  have lifts := (ShortComplex.ab_exact_iff T).1 exT
  exact lifts c hc

lemma chainToZH1_injective :
    Function.Injective (chainToZH1 U) := by
  refine (injective_iff_map_eq_zero (chainToZH1 U)).2 fun t ht => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  rewrite [chainToZH1_mk] at ht
  obtain ⟨v, hv⟩ := homologyπZ_eq_zero U ht
  obtain ⟨c, rfl⟩ := toZ_surjective 2 v
  have inChains := congrArg ((ZK U).iCycles 1).hom hv
  change ((ZK U).toCycles 2 1 ≫ (ZK U).iCycles 1).hom _ = _ at inChains
  rewrite [HomologicalComplex.toCycles_i, iCycles_liftZ'] at inChains
  have bounds := (d_toZ 1 c).symm.trans inChains
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c, Subtype.ext (toZ_injective 1 bounds)⟩

lemma chainToZH1_surjective :
    Function.Surjective (chainToZH1 U) := by
  intro t
  obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((ZK U).homologyπ 1)).1 inferInstance t
  have closed : ((ZK U).d 1 0).hom (((ZK U).iCycles 1).hom c) = 0 := by
    change ((ZK U).iCycles 1 ≫ (ZK U).d 1 0).hom c = 0
    rewrite [HomologicalComplex.iCycles_d]
    rfl
  obtain ⟨w, hw⟩ := toZ_surjective 1 (((ZK U).iCycles 1).hom c)
  have inKer : w ∈ LinearMap.ker ((TopCat.of U).singularBoundary 0) := by
    refine LinearMap.mem_ker.2 (toZ_injective 0 ?_)
    rewrite [map_zero, ← d_toZ 0 w]
    change ((ZK U).d 1 0).hom (toZ U 1 w) = 0
    rewrite [hw]
    exact closed
  refine ⟨Submodule.Quotient.mk ⟨w, inKer⟩, ?_⟩
  rewrite [chainToZH1_mk]
  congr 1
  apply iCyclesZ_injective U
  exact (iCycles_liftZ' U ⟨w, inKer⟩).trans hw

def chainZH1Equiv :
    ChainH1 U ≃ₗ[ℤ] integralSingularHomology 1 U :=
  LinearEquiv.ofBijective (chainToZH1 U)
    ⟨chainToZH1_injective U, chainToZH1_surjective U⟩

def h1ZEquiv :
    H1 ℤ U ≃ₗ[ℤ] integralSingularHomology 1 U :=
  (chainH1Equiv U).symm.trans (chainZH1Equiv U)

variable {U}

def loopClassZ (c : C(Circle, U)) :
    integralSingularHomology 1 U :=
  ((ZK U).homologyπ 1).hom
    ((liftZ' U).hom ⟨c.loopChain, loopChain_mem c⟩)

theorem h1ZEquiv_loop (c : C(Circle, U)) :
    h1ZEquiv U (clsMap ℤ c) = loopClassZ c := by
  rewrite [← chainH1Equiv_loopChain]
  change chainZH1Equiv U ((chainH1Equiv U).symm (chainH1Equiv U _)) = _
  rewrite [LinearEquiv.symm_apply_apply]
  rfl

variable {V : Type}
  [TopologicalSpace V]

abbrev cmapZ (g : C(U, V)) :
    ZK U ⟶ ZK V :=
  SSet.chainComplexMap
    (TopCat.toSSet.map (TopCat.ofHom g)) ZCoeff

lemma cmapZ_toZ (g : C(U, V)) (k : ℕ) (w : (TopCat.of U).SingularChain k) :
    ((cmapZ g).f k).hom (toZ U k w) =
      toZ V k (TopCat.pushChain (TopCat.ofHom g) k w) := by
  suffices same : ((cmapZ g).f k).hom.comp (toZ U k) =
      (toZ V k).comp (TopCat.pushChain (TopCat.ofHom g) k).toAddMonoidHom by
    exact DFunLike.congr_fun same w
  refine Finsupp.addHom_ext' fun τ => AddMonoidHom.ext_int ?_
  simp only [LinearMap.toAddMonoidHom_coe, Finsupp.singleAddHom_apply,
    AddMonoidHom.comp_apply]
  rewrite [toZ_single, TopCat.pushChain]
  rewrite [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rewrite [toZ_single]
  exact congrArg (fun m => m.hom (ULift.up (1 : ℤ)))
    (SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom g)) (R := ZCoeff) (x := τ))

theorem chainZH1Equiv_natural (g : C(U, V)) (t : ChainH1 U) :
    chainZH1Equiv V (chainH1Map g t) =
      (g.homologyMap 1).hom (chainZH1Equiv U t) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  change chainToZH1 V _ = (HomologicalComplex.homologyMap (cmapZ g) 1).hom (chainToZH1 U _)
  rewrite [chainH1Map, Submodule.mapQ_apply]
  rewrite [chainToZH1_mk, chainToZH1_mk]
  change _ = ((ZK U).homologyπ 1 ≫ HomologicalComplex.homologyMap (cmapZ g) 1).hom _
  rewrite [HomologicalComplex.homologyπ_naturality]
  change _ = ((ZK V).homologyπ 1).hom ((HomologicalComplex.cyclesMap (cmapZ g) 1).hom _)
  congr 1
  apply iCyclesZ_injective V
  rewrite [iCycles_liftZ' V]
  change _ = (HomologicalComplex.cyclesMap (cmapZ g) 1 ≫ (ZK V).iCycles 1).hom _
  rewrite [HomologicalComplex.cyclesMap_i]
  change _ = ((cmapZ g).f 1).hom (((ZK U).iCycles 1).hom _)
  rewrite [iCycles_liftZ' U, cmapZ_toZ]
  rfl

theorem h1ZEquiv_natural (g : C(U, V)) (u : H1 ℤ U) :
    h1ZEquiv V (H1map ℤ g u) =
      (g.homologyMap 1).hom (h1ZEquiv U u) := by
  obtain ⟨t, rfl⟩ := (chainH1Equiv U).surjective u
  rewrite [← chainH1Equiv_natural]
  change chainZH1Equiv V ((chainH1Equiv V).symm (chainH1Equiv V _)) =
    (g.homologyMap 1).hom (chainZH1Equiv U ((chainH1Equiv U).symm (chainH1Equiv U t)))
  rewrite [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact chainZH1Equiv_natural g t

end Groups

end FirstHomology.Transport
