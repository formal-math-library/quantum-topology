import Canon.Lemmas.Algebra.GluedModule
import Canon.Lemmas.Algebra.LocalizedTensor
import Canon.Lemmas.MatrixFactorization.EquivariantTensor
import Canon.Lemmas.OblomkovRozansky.QuotientFunctions

/-!
# The pullback of sheaves from the free flag Hilbert scheme
-/

noncomputable section

open CategoryTheory MatrixFactorization
open scoped TensorProduct

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

instance (J : Finset (ChartIndex n)) :
    SMulCommClass (quotientFunctions J) (functions n) (locusFunctions J) where
  smul_comm a f x := mul_left_comm (algebraMap _ (locusFunctions J) a)
    (algebraMap _ (locusFunctions J) f) x

/-- The restriction of functions to a smaller intersection of charts, semilinear over the functions
on the quotient. -/
def locusRestrictₛₗ {J K : Finset (ChartIndex n)} (h : J ⊆ K) :
    locusFunctions J →ₛₗ[(quotientRestrict h).toRingHom] locusFunctions K where
  toFun := locusRestrict h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem isLocalized_locusRestrictₛₗ {J K : Finset (ChartIndex n)} (h : J ⊆ K) (hJ : J.Nonempty) :
    LocalizedTensor.IsLocalized (overlap J K) (locusRestrictₛₗ h) where
  exists_apply_eq a := by
    obtain ⟨k, x, hx⟩ := exists_locusRestrict_eq h hJ a
    refine ⟨k, x, Subtype.ext (funext fun p => (hx p).trans ?_)⟩
    rw [← map_pow]
    rfl
  exists_smul_eq_zero x hx := ⟨1, Subtype.ext (funext fun p => by
    show (overlap J K ^ 1).1 p * x.1 p = 0
    rw [pow_one]
    by_cases hp : evalAt p.1 (coverFunction K) = 0
    · rw [overlap_apply_eq_zero hJ hp, zero_mul]
    · exact mul_eq_zero_of_right _ (congrFun (congrArg Subtype.val hx) ⟨p.1, hp⟩))⟩

/-- A map to a finite product is regular if each of its components is. -/
theorem pi_mem_regularMaps {Z ι : Type*} [Finite ι] {R : Subalgebra ℂ (Z → ℂ)} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] {f : Z → ∀ i, V i}
    (hf : ∀ i, (fun z => f z i) ∈ regularMaps R (V i)) : f ∈ regularMaps R (∀ i, V i) := by
  classical
  have := Fintype.ofFinite ι
  have e : f = ∑ i, fun z => LinearMap.single ℂ V i (f z i) := by
    funext z i
    simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => linearMap_comp_mem_regularMaps _ (hf i)

namespace QuotientSheaf

variable (N : QuotientSheaf n) {J K L : ChartSet n}

/-- The sections of the pullback over an intersection of charts. -/
def Pullback (J : ChartSet n) : Type :=
  locusFunctions J.1 ⊗[quotientFunctions J.1] N.sections J

namespace Pullback

instance : AddCommGroup (N.Pullback J) :=
  inferInstanceAs (AddCommGroup (locusFunctions J.1 ⊗[quotientFunctions J.1] N.sections J))

instance : Module (functions n) (N.Pullback J) :=
  inferInstanceAs (Module (functions n) (locusFunctions J.1 ⊗[quotientFunctions J.1] N.sections J))

instance : Module ℂ (N.Pullback J) :=
  inferInstanceAs (Module ℂ (locusFunctions J.1 ⊗[quotientFunctions J.1] N.sections J))

instance : Module (locusFunctions J.1) (N.Pullback J) :=
  inferInstanceAs
    (Module (locusFunctions J.1) (locusFunctions J.1 ⊗[quotientFunctions J.1] N.sections J))

instance : Module (quotientFunctions J.1) (N.Pullback J) :=
  inferInstanceAs
    (Module (quotientFunctions J.1) (locusFunctions J.1 ⊗[quotientFunctions J.1] N.sections J))

instance : IsScalarTower ℂ (functions n) (N.Pullback J) :=
  inferInstanceAs
    (IsScalarTower ℂ (functions n) (locusFunctions J.1 ⊗[quotientFunctions J.1] N.sections J))

instance : IsScalarTower (functions n) (locusFunctions J.1) (N.Pullback J) :=
  inferInstanceAs (IsScalarTower (functions n) (locusFunctions J.1)
    (locusFunctions J.1 ⊗[quotientFunctions J.1] N.sections J))

instance : IsScalarTower (quotientFunctions J.1) (locusFunctions J.1) (N.Pullback J) :=
  inferInstanceAs (IsScalarTower (quotientFunctions J.1) (locusFunctions J.1)
    (locusFunctions J.1 ⊗[quotientFunctions J.1] N.sections J))

variable {N}

/-- The pullback of a section, multiplied by a function. -/
def mk (a : locusFunctions J.1) (m : N.sections J) : N.Pullback J :=
  a ⊗ₜ m

theorem smul_mk (f : functions n) (a : locusFunctions J.1) (m : N.sections J) :
    f • mk a m = mk (f • a) m :=
  rfl

theorem mk_zero (a : locusFunctions J.1) : mk a (0 : N.sections J) = 0 :=
  TensorProduct.tmul_zero _ _

theorem mk_neg (a : locusFunctions J.1) (m : N.sections J) : mk a (-m) = -mk a m :=
  TensorProduct.tmul_neg _ _

theorem mk_smul (c : ℂ) (a : locusFunctions J.1) (m : N.sections J) : mk a (c • m) = c • mk a m :=
  TensorProduct.tmul_smul _ _ _

theorem induction {motive : N.Pullback J → Prop} (zero : motive 0) (mk : ∀ a m, motive (mk a m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (z : N.Pullback J) : motive z :=
  TensorProduct.induction_on z zero mk add

/-- An additive map that is linear on the generators. -/
def linear {M : Type*} [AddCommGroup M] [Module (functions n) M] (F : N.Pullback J →+ M)
    (hF : ∀ (f : functions n) a m, F (mk (f • a) m) = f • F (mk a m)) :
    N.Pullback J →ₗ[functions n] M :=
  { F with
    map_smul' := fun f z => by
      show F (f • z) = f • F z
      induction z using induction with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | mk a m => exact hF f a m
      | add z z' hz hz' => rw [smul_add, map_add, map_add, smul_add, hz, hz'] }

end Pullback

/-- The restriction of sections, semilinear over the functions on the quotient. -/
def restrictₛₗ (h : J ≤ K) : N.sections J →ₛₗ[(quotientRestrict h).toRingHom] N.sections K where
  toFun := N.restrict h
  map_add' := map_add _
  map_smul' := N.restrict_smul h

/-- The restriction of sections of the pullback. -/
def pullbackRestrict ⦃J K : ChartSet n⦄ (h : J ≤ K) : N.Pullback J →ₗ[functions n] N.Pullback K :=
  Pullback.linear (TensorProduct.map (locusRestrictₛₗ h) (N.restrictₛₗ h)).toAddMonoidHom
    fun _ _ _ => rfl

theorem pullbackRestrict_mk (h : J ≤ K) (a : locusFunctions J.1) (m : N.sections J) :
    N.pullbackRestrict h (.mk a m) = .mk (locusRestrict h a) (N.restrict h m) :=
  rfl

variable {N} in
theorem coverFunction_pow_smul (h : J ≤ L) (k : ℕ) (z : N.Pullback L) :
    coverFunction K.1 ^ (J.1.card * k) • z =
      coverFunction J.1 ^ (K.1.card * k) • quotientRestrict h (overlap J.1 K.1) ^ k • z := by
  rw [← algebraMap_smul (locusFunctions L.1), ← algebraMap_smul (locusFunctions L.1) (_ ^ (_ * k)),
    ← algebraMap_smul (locusFunctions L.1) (_ ^ k), smul_smul]
  refine congrArg (· • z) (Subtype.ext (funext fun p => ?_))
  rw [← map_pow]
  show evalAt p.1 (coverFunction K.1 ^ _) = evalAt p.1 (coverFunction J.1 ^ _) * (_ / _) ^ k
  rw [map_pow, map_pow, pow_mul, pow_mul, ← mul_pow]
  exact congrArg (· ^ k) (mul_div_cancel₀ _ (pow_ne_zero _ (p.restrict h).2)).symm

/-- The sections of the pullback over the intersections of charts are a system of localisations. -/
theorem isSystem_pullbackRestrict :
    GluedModule.IsSystem (N := N.Pullback) chartFunction N.pullbackRestrict where
  comp {J K L} h h' z := by
    induction z using Pullback.induction with
    | zero => simp only [map_zero]
    | mk a m =>
      rw [pullbackRestrict_mk, pullbackRestrict_mk, pullbackRestrict_mk, N.restrict_restrict]
      rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']
  isLocalizedModule {J K} h := by
    have := (isLocalized_locusRestrictₛₗ h J.2).map (isLocalization_quotientFunctions h J.2)
      (g := N.restrictₛₗ h) ⟨N.exists_restrict_eq h, N.exists_smul_eq_zero h⟩
    refine (LocalizedTensor.isLocalizedModule_powers_iff (locusFunctions K.1)).2
      ⟨fun y => ?_, fun z hz => ?_⟩
    · obtain ⟨k, z, hz⟩ := this.1 y
      exact ⟨J.1.card * k, coverFunction J.1 ^ (K.1.card * k) • (show N.Pullback J from z),
        (map_smul _ _ _).trans ((congrArg _ hz).trans (coverFunction_pow_smul h k y).symm)⟩
    · obtain ⟨k, hk : overlap J.1 K.1 ^ k • z = 0⟩ := this.2 z hz
      exact ⟨J.1.card * k, (coverFunction_pow_smul le_rfl k z).trans
        ((congrArg _ hk).trans (smul_zero _))⟩

/-- The map of the sections of the pullbacks over an intersection of charts. -/
def pullbackMap {N N' : QuotientSheaf n} (f : N ⟶ N') (J : ChartSet n) :
    N.Pullback J →ₗ[functions n] N'.Pullback J :=
  Pullback.linear (TensorProduct.map LinearMap.id (f.linear J)).toAddMonoidHom fun _ _ _ => rfl

theorem pullbackMap_mk {N N' : QuotientSheaf n} (f : N ⟶ N') (a : locusFunctions J.1)
    (m : N.sections J) : pullbackMap f J (.mk a m) = .mk a (f.linear J m) :=
  rfl

theorem pullbackMap_comp {N N' N'' : QuotientSheaf n} (f : N ⟶ N') (g : N' ⟶ N'')
    (z : N.Pullback J) : pullbackMap (f ≫ g) J z = pullbackMap g J (pullbackMap f J z) := by
  induction z using Pullback.induction with
  | zero => simp only [map_zero]
  | mk a m => rfl
  | add z z' hz hz' => simp only [map_add, hz, hz']

theorem pullbackMap_comm {N₁ N₂ N₃ N₄ : QuotientSheaf n} {f : N₁ ⟶ N₂} {g : N₂ ⟶ N₄} {f' : N₁ ⟶ N₃}
    {g' : N₃ ⟶ N₄} (h : ∀ J m, g.linear J (f.linear J m) = g'.linear J (f'.linear J m))
    (z : N₁.Pullback J) :
    pullbackMap g J (pullbackMap f J z) = pullbackMap g' J (pullbackMap f' J z) := by
  have h : f ≫ g = f' ≫ g' := Hom.ext (funext fun J => LinearMap.ext (h J))
  rw [← pullbackMap_comp, h, pullbackMap_comp]

theorem pullbackMap_id (z : N.Pullback J) : pullbackMap (𝟙 N) J z = z := by
  induction z using Pullback.induction with
  | zero => simp only [map_zero]
  | mk a m => rfl
  | add z z' hz hz' => rw [map_add, hz, hz']

theorem pullbackMap_pullbackRestrict {N N' : QuotientSheaf n} (f : N ⟶ N') ⦃J K : ChartSet n⦄
    (h : J ≤ K) (z : N.Pullback J) :
    pullbackMap f K (N.pullbackRestrict h z) = N'.pullbackRestrict h (pullbackMap f J z) := by
  induction z using Pullback.induction with
  | zero => simp only [map_zero]
  | mk a m => exact congrArg (Pullback.mk _) (f.map_restrict h m)
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The sections of the pullback over all stable triples. -/
abbrev PullbackSections : Type :=
  GluedModule.sections N.pullbackRestrict

end QuotientSheaf

namespace QuotientComplex

open QuotientSheaf

variable (M : QuotientComplex n) {J K : ChartSet n}

/-- The action of `B × T_sc` on the sections of the pullback over an intersection of charts. -/
def pullbackRep (J : ChartSet n) : Representation ℂ (EquivGroup Unit n 1) (M.Pullback J) :=
  EquivariantTensor.rep (ρ := locusRep J.1) (τ := (M.rep J).comp toScaling)
    (α := fun h => quotientTranslate J.1 (toScaling h))
    (fun h a _ => (map_mul (locusTranslate J.1 h) _ _).trans
      (congrArg (· * _) (locusTranslate_quotient h a)))
    fun h => M.rep_smul J (toScaling h)

theorem pullbackRep_mk (h : EquivGroup Unit n 1) (a : locusFunctions J.1) (m : M.sections J) :
    M.pullbackRep J h (.mk a m) = .mk (locusTranslate J.1 h a) (M.rep J (toScaling h) m) :=
  rfl

theorem pullbackRep_smul (h : EquivGroup Unit n 1) (f : functions n) (z : M.Pullback J) :
    M.pullbackRep J h (f • z) = functionRep n h f • M.pullbackRep J h z := by
  induction z using Pullback.induction with
  | zero => simp only [smul_zero, map_zero]
  | mk a m => rfl
  | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']

theorem isRationalRep_pullbackRep : IsRationalRep unitFunctions (M.pullbackRep J) := fun z =>
  EquivariantTensor.rep_mem_regularMaps _ _ isRationalRep_locusRep (fun m =>
    comp_mem_regularMaps toScaling
      (fun _ ha => mem_equivGroupRing_comp_restrictHom (Fin.succAboveOrderEmb 0) ha)
      (M.rational J m)) z

theorem pullbackRestrict_pullbackRep (h : J ≤ K) (g : EquivGroup Unit n 1) (z : M.Pullback J) :
    M.pullbackRestrict h (M.pullbackRep J g z) = M.pullbackRep K g (M.pullbackRestrict h z) := by
  induction z using Pullback.induction with
  | zero => simp only [map_zero]
  | mk a m => exact congrArg (Pullback.mk _) (M.restrict_rep h _ m)
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The action of `B × T_sc` on the sections of the pullback. -/
def pullbackSectionsRep : Representation ℂ (EquivGroup Unit n 1) M.PullbackSections where
  toFun h :=
    { toFun := fun x => ⟨fun i => M.pullbackRep _ h (x.1 i), fun i j K hi hj => by
        rw [pullbackRestrict_pullbackRep, pullbackRestrict_pullbackRep, x.2 i j K hi hj]⟩
      map_add' := fun x y => Subtype.ext (funext fun i => map_add _ _ _)
      map_smul' := fun c x => Subtype.ext (funext fun i => map_smul (M.pullbackRep _ h) c (x.1 i)) }
  map_one' := LinearMap.ext fun _ => Subtype.ext (funext fun i => by simp)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (funext fun i => by simp)

theorem pullbackMap_pullbackRep {M M' : QuotientComplex n}
    {f : M.toQuotientSheaf ⟶ M'.toQuotientSheaf} {h : EquivGroup Unit n 1} {c : ℂ}
    (hf : ∀ m, f.linear J (M.rep J (toScaling h) m) = c • M'.rep J (toScaling h) (f.linear J m))
    (z : M.Pullback J) :
    pullbackMap f J (M.pullbackRep J h z) = c • M'.pullbackRep J h (pullbackMap f J z) := by
  induction z using Pullback.induction with
  | zero => simp only [map_zero, smul_zero]
  | mk a m =>
    exact (congrArg (Pullback.mk _) (hf m)).trans (Pullback.mk_smul _ _ _)
  | add z z' hz hz' => simp only [map_add, hz, hz', smul_add]

/-- The pullback of a complex of sheaves from the free flag Hilbert scheme: the sections over the
stable triples. -/
def pullback : PeriodicComplex n where
  carrier := M.PullbackSections
  rep := M.pullbackSectionsRep
  rational x := codRestrict_mem_regularMaps
    (U := (GluedModule.sections M.pullbackRestrict).restrictScalars ℂ)
    (f := fun h i => M.pullbackRep _ h (x.1 i))
    (pi_mem_regularMaps fun i => M.isRationalRep_pullbackRep (x.1 i))
    fun h => (M.pullbackSectionsRep h x).2
  rep_smul h f x := Subtype.ext (funext fun i => M.pullbackRep_smul h f (x.1 i))
  sign := GluedModule.map (pullbackMap M.sign) (pullbackMap_pullbackRestrict M.sign)
  sign_sign x := Subtype.ext (funext fun i => by
    show pullbackMap M.sign _ (pullbackMap M.sign _ (x.1 i)) = x.1 i
    induction x.1 i using Pullback.induction with
    | zero => simp only [map_zero]
    | mk a m => exact congrArg (Pullback.mk a) (M.sign_sign _ m)
    | add z z' hz hz' => rw [map_add, map_add, hz, hz'])
  sign_rep h x := Subtype.ext (funext fun i =>
    (pullbackMap_pullbackRep (c := 1) (fun m => by rw [M.sign_rep, one_smul]) (x.1 i)).trans
      (one_smul _ _))
  differential :=
    GluedModule.map (pullbackMap M.differential) (pullbackMap_pullbackRestrict M.differential)
  differential_differential x := Subtype.ext (funext fun i => by
    show pullbackMap M.differential _ (pullbackMap M.differential _ (x.1 i)) = 0
    induction x.1 i using Pullback.induction with
    | zero => simp only [map_zero]
    | mk a m =>
      exact (congrArg (Pullback.mk a) (M.differential_differential _ m)).trans (Pullback.mk_zero a)
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', add_zero])
  sign_differential x := Subtype.ext (funext fun i => by
    show pullbackMap M.sign _ (pullbackMap M.differential _ (x.1 i)) =
      -pullbackMap M.differential _ (pullbackMap M.sign _ (x.1 i))
    induction x.1 i using Pullback.induction with
    | zero => simp only [map_zero, neg_zero]
    | mk a m =>
      exact (congrArg (Pullback.mk a) (M.sign_differential _ m)).trans (Pullback.mk_neg a _)
    | add z z' hz hz' => simp only [map_add, hz, hz', neg_add])
  differential_rep h x := Subtype.ext (funext fun i =>
    pullbackMap_pullbackRep (fun m => M.differential_rep _ (toScaling h) m) (x.1 i))

end QuotientComplex

open QuotientSheaf in
variable (n) in
/-- The pullback of complexes of sheaves from the free flag Hilbert scheme. -/
def pullbackFunctor : QuotientComplex n ⥤ PeriodicComplex n where
  obj M := M.pullback
  map {M N} f :=
    let g : M.toQuotientSheaf ⟶ N.toQuotientSheaf := f.toHom
    { linear := GluedModule.map (pullbackMap g) (pullbackMap_pullbackRestrict g)
      map_rep := fun _ x => Subtype.ext (funext fun i =>
        (QuotientComplex.pullbackMap_pullbackRep (f := g) (c := 1)
          (fun m => (f.map_rep _ _ m).trans (one_smul _ _).symm) (x.1 i)).trans (one_smul _ _))
      map_sign := fun x => Subtype.ext (funext fun i => pullbackMap_comm f.map_sign (x.1 i))
      map_differential := fun x => Subtype.ext (funext fun i =>
        pullbackMap_comm f.map_differential (x.1 i)) }
  map_id _ := PeriodicComplex.Hom.ext (LinearMap.ext fun x => Subtype.ext (funext fun i =>
    pullbackMap_id _ (x.1 i)))
  map_comp f g := PeriodicComplex.Hom.ext (LinearMap.ext fun x => Subtype.ext (funext fun i =>
    pullbackMap_comp f.toHom g.toHom (x.1 i)))

end OblomkovRozansky
