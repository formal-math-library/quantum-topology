import Canon.AlgebraicGeometry.EtaleCohomology.KTheory
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.MorphismProperty.CommaSites
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Identities

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.KTheory

section EtaleSite

variable (X : Scheme.{u})

/-- `Etale.forget X : X_ét → Sch/X` is continuous (étale coverings go to étale coverings). -/
instance etaleForget_isContinuous : (Etale.forget X).IsContinuous X.smallEtaleTopology
    (etaleTopology.over X) := by
  have : RepresentablyFlat (Etale.forget X) := flat_of_preservesFiniteLimits _
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : (Etale.forget X).LocallyCoverDense (etaleTopology.over X) :=
    Scheme.locallyCoverDense_of_le (P := @Etale) (Q := @Etale) X le_rfl
  rw [Functor.isContinuous_iff_coverPreserving]
  exact (Etale.forget X).coverPreserving_restrictedTopology (etaleTopology.over X)

/-- `X_ét → Sch` is continuous for the étale topology on `Sch`. -/
instance etaleForgetOver_isContinuous :
    (Etale.forget X ⋙ Over.forget X).IsContinuous X.smallEtaleTopology etaleTopology :=
  Functor.isContinuous_comp _ _ _ (etaleTopology.over X) _

/-- A representable `U ↦ Hom(U, T)` restricts to a sheaf on `X_ét` (étale ≤ fpqc, which is
subcanonical). -/
theorem isSheaf_yoneda_etale (T : Scheme.{u}) :
    Presheaf.IsSheaf X.smallEtaleTopology
      ((Etale.forget X ⋙ Over.forget X).op ⋙ yoneda.obj T) :=
  haveI : Scheme.etaleTopology.{u}.Subcanonical := .of_le
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
  (Etale.forget X ⋙ Over.forget X).op_comp_isSheaf X.smallEtaleTopology etaleTopology
    ⟨yoneda.obj T, (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)⟩

end EtaleSite

section Witt

variable (p : ℕ) [hp : Fact p.Prime]

open WittVector

variable {R S : Type u} [CommRing R] [CommRing S]

/-- `x.out` lifts `x`. -/
theorem truncate_out {k : ℕ} (x : TruncatedWittVector p k R) : WittVector.truncate k x.out = x :=
  x.truncateFun_out

/-- Descend an additive map on `W(R)` killing `ker (truncate k)` to `W_k(R)`. -/
def descendTW {M : Type*} [AddCommGroup M] (k : ℕ) (φ : WittVector p R →+ M)
    (h : ∀ x, WittVector.truncate k x = 0 → φ x = 0) : TruncatedWittVector p k R →+ M where
  toFun x := φ x.out
  map_zero' := h _ (truncate_out p 0)
  map_add' x y := by
    rw [← sub_eq_zero, ← map_add, ← map_sub]
    exact h _ (by rw [map_sub, map_add, truncate_out, truncate_out, truncate_out, sub_self])

theorem descendTW_truncate {M : Type*} [AddCommGroup M] (k : ℕ) (φ : WittVector p R →+ M) h
    (y : WittVector p R) :
    descendTW p k φ h (WittVector.truncate k y) = φ y := by
  change φ _ = φ y
  rw [← sub_eq_zero, ← map_sub]
  exact h _ (by rw [map_sub, truncate_out, sub_self])

/-- `W_n(f) : W_n R → W_n S` (additive; multiplicative by `tmap_mul`). -/
def tmap (n : ℕ) (f : R →+* S) : TruncatedWittVector p n R →+ TruncatedWittVector p n S :=
  descendTW p n ((WittVector.truncate n).comp (WittVector.map f)).toAddMonoidHom fun x hx => by
    have hx' := (mem_ker_truncate n x).1 (RingHom.mem_ker.2 hx)
    have : WittVector.map f x ∈ RingHom.ker (WittVector.truncate (p := p) (R := S) n) :=
      (mem_ker_truncate n (WittVector.map f x)).2 fun i hi => by rw [map_coeff, hx' i hi, map_zero]
    change WittVector.truncate n (WittVector.map f x) = 0
    exact RingHom.mem_ker.1 this

theorem tmap_truncate (n : ℕ) (f : R →+* S) (y : WittVector p R) :
    tmap p n f (WittVector.truncate n y) = WittVector.truncate n (WittVector.map f y) :=
  descendTW_truncate p n _ _ y

theorem coeff_tmap (n : ℕ) (f : R →+* S) (x : TruncatedWittVector p n R) (i : Fin n) :
    (tmap p n f x).coeff i = f (x.coeff i) := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n _ x
  rw [tmap_truncate, coeff_truncate, map_coeff, coeff_truncate]

theorem tmap_mul (n : ℕ) (f : R →+* S) (a b : TruncatedWittVector p n R) :
    tmap p n f (a * b) = tmap p n f a * tmap p n f b := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n _ a
  obtain ⟨z, rfl⟩ := WittVector.truncate_surjective p n _ b
  rw [← map_mul, tmap_truncate, tmap_truncate, tmap_truncate, map_mul, map_mul]

/-- The functor `A ↦ W_n(A)` to abelian groups. -/
def wittFunctor (n : ℕ) : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj A := .of (TruncatedWittVector p n A)
  map f := AddCommGrpCat.ofHom (tmap p n f.hom)
  map_id A := AddCommGrpCat.ext fun x => TruncatedWittVector.ext fun i => by
    change (tmap p n (RingHom.id A) x).coeff i = x.coeff i
    rw [coeff_tmap, RingHom.id_apply]
  map_comp f g := AddCommGrpCat.ext fun x => TruncatedWittVector.ext fun i => by
    change (tmap p n (g.hom.comp f.hom) x).coeff i = (tmap p n g.hom (tmap p n f.hom x)).coeff i
    rw [coeff_tmap, coeff_tmap, coeff_tmap, RingHom.comp_apply]

/-- `F : W_{n+1} R → W_n R`, `x ↦ R(F x)` (Witt vector Frobenius, then truncation). -/
def fmap (n : ℕ) : TruncatedWittVector p (n + 1) R →+ TruncatedWittVector p n R :=
  descendTW p (n + 1) ((WittVector.truncate n).comp WittVector.frobenius).toAddMonoidHom
    fun x hx => by
      have hx' := (mem_ker_truncate (n + 1) x).1 (RingHom.mem_ker.2 hx)
      change WittVector.truncate n (WittVector.frobenius x) = 0
      rw [eq_iterate_verschiebung hx', Function.iterate_succ_apply', frobenius_verschiebung,
        iterate_verschiebung_mul_left]
      exact RingHom.mem_ker.1 ((mem_ker_truncate n _).2 fun i hi =>
        iterate_verschiebung_coeff_eq_zero _ hi)

theorem fmap_truncate (n : ℕ) (y : WittVector p R) :
    fmap p n (WittVector.truncate (n + 1) y) = WittVector.truncate n (WittVector.frobenius y) :=
  descendTW_truncate p (n + 1) _ _ y

/-- `V : W_n R → W_{n+1} R` (Verschiebung). -/
def vmap (n : ℕ) : TruncatedWittVector p n R →+ TruncatedWittVector p (n + 1) R :=
  descendTW p n ((WittVector.truncate (n + 1)).toAddMonoidHom.comp WittVector.verschiebung)
    fun x hx => by
      have hx' := (mem_ker_truncate n x).1 (RingHom.mem_ker.2 hx)
      change WittVector.truncate (n + 1) (WittVector.verschiebung x) = 0
      refine RingHom.mem_ker.1 ((mem_ker_truncate (n + 1) _).2 fun i hi => ?_)
      cases i with
      | zero => exact verschiebung_coeff_zero _
      | succ j => rw [verschiebung_coeff_succ, hx' j (by omega)]

theorem vmap_truncate (n : ℕ) (y : WittVector p R) :
    vmap p n (WittVector.truncate n y) = WittVector.truncate (n + 1) (WittVector.verschiebung y) :=
  descendTW_truncate p n _ _ y

/-- `F V = p` on `W_n R`. -/
theorem fmap_vmap (n : ℕ) (x : TruncatedWittVector p n R) :
    fmap p n (vmap p n x) = (p : ℤ) • x := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n _ x
  rw [vmap_truncate, fmap_truncate, frobenius_verschiebung, map_mul, map_natCast, zsmul_eq_mul,
    Int.cast_natCast, mul_comm]

theorem tmap_fmap (n : ℕ) (f : R →+* S) (x : TruncatedWittVector p (n + 1) R) :
    tmap p n f (fmap p n x) = fmap p n (tmap p (n + 1) f x) := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p (n + 1) _ x
  rw [fmap_truncate, tmap_truncate, tmap_truncate, fmap_truncate, (frobenius_isPoly p).map]

theorem tmap_vmap (n : ℕ) (f : R →+* S) (x : TruncatedWittVector p n R) :
    tmap p (n + 1) f (vmap p n x) = vmap p n (tmap p n f x) := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n _ x
  rw [vmap_truncate, tmap_truncate, tmap_truncate, vmap_truncate, map_verschiebung]

theorem tmap_rmap (n : ℕ) (f : R →+* S) (x : TruncatedWittVector p (n + 1) R) :
    tmap p n f (TruncatedWittVector.truncate (Nat.le_succ n) x) =
      TruncatedWittVector.truncate (Nat.le_succ n) (tmap p (n + 1) f x) :=
  TruncatedWittVector.ext fun i => by
    rw [coeff_tmap, TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate,
      coeff_tmap]

end Witt

section DeRhamWitt

open ZeroObject

variable (p : ℕ) [Fact p.Prime] (X : Scheme.{u})

/-- The presheaf `U ↦ W_n(Γ(U, 𝒪))` on `X_ét`. -/
def wittPresheaf (n : ℕ) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ wittFunctor p n

/-- Its sets of sections are `U ↦ Hom(U, Spec ℤ[x_0, …, x_{n-1}])` (`W_n = 𝔸ⁿ` as a
set). -/
def wittPresheafIso (n : ℕ) : wittPresheaf p X n ⋙ forget AddCommGrpCat ≅
    (Etale.forget X ⋙ Over.forget X).op ⋙
      yoneda.obj (Spec (.of (MvPolynomial (ULift.{u} (Fin n)) (ULift.{u} ℤ)))) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun x := (AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} (Fin n))).symm
        (fun i => TruncatedWittVector.coeff (p := p) i.down x)
      invFun g := TruncatedWittVector.mk p
        (fun i => AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} (Fin n)) g ⟨i⟩)
      left_inv x := by
        simp only [Equiv.apply_symm_apply]
        rfl
      right_inv g := by
        apply (AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} (Fin n))).injective
        funext i
        simp only [Equiv.apply_symm_apply]
        rfl }) fun {U V} f => by
    ext x
    apply (AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} (Fin n))).injective
    funext i
    have key (W : Scheme.{u}) (c : ULift.{u} (Fin n) → Γ(W, ⊤)) :
        AffineSpace.toSpecMvPolyIntEquiv _ ((AffineSpace.toSpecMvPolyIntEquiv _).symm c) = c :=
      Equiv.apply_symm_apply _ _
    refine (congrFun (key _ _) i).trans ((coeff_tmap p n _ _ i.down).trans ?_)
    exact (congrArg (f.unop.left.appTop.hom)
      (congrFun (key _ fun j => TruncatedWittVector.coeff (p := p) j.down x) i)).symm

/-- `U ↦ W_n(Γ(U, 𝒪))` is a sheaf on `X_ét`. -/
theorem wittPresheaf_isSheaf (n : ℕ) :
    Presheaf.IsSheaf X.smallEtaleTopology (wittPresheaf p X n) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
    ((Presheaf.isSheaf_of_iso_iff (wittPresheafIso p X n)).2 (isSheaf_yoneda_etale X _))

/-- The étale sheaf `W_n𝒪` on `X_ét`. -/
def wittSheaf (n : ℕ) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨wittPresheaf p X n, wittPresheaf_isSheaf p X n⟩

/-- Restriction `R : W_{n+1}𝒪 → W_n𝒪`. -/
def wittR (n : ℕ) : wittSheaf p X (n + 1) ⟶ wittSheaf p X n :=
  ObjectProperty.homMk
    { app _ := AddCommGrpCat.ofHom (TruncatedWittVector.truncate (Nat.le_succ n)).toAddMonoidHom
      naturality _ _ _ := AddCommGrpCat.ext fun x => (tmap_rmap p n _ x).symm }

/-- Frobenius `F : W_{n+1}𝒪 → W_n𝒪`. -/
def wittF (n : ℕ) : wittSheaf p X (n + 1) ⟶ wittSheaf p X n :=
  ObjectProperty.homMk
    { app _ := AddCommGrpCat.ofHom (fmap p n)
      naturality _ _ _ := AddCommGrpCat.ext fun x => (tmap_fmap p n _ x).symm }

/-- Verschiebung `V : W_n𝒪 → W_{n+1}𝒪`. -/
def wittV (n : ℕ) : wittSheaf p X n ⟶ wittSheaf p X (n + 1) :=
  ObjectProperty.homMk
    { app _ := AddCommGrpCat.ofHom (vmap p n)
      naturality _ _ _ := AddCommGrpCat.ext fun x => (tmap_vmap p n _ x).symm }

/-- `F V = p` on `W_n𝒪`. -/
theorem wittV_comp_F (n : ℕ) :
    wittV p X n ≫ wittF p X n = (p : ℤ) • 𝟙 (wittSheaf p X n) := by
  ext U x
  exact fmap_vmap p n x

/-- `W_0𝒪 = 0`. -/
theorem wittSheaf_zero_isZero : IsZero (wittSheaf p X 0) := by
  refine IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf X.smallEtaleTopology _) _
    (Functor.isZero _ fun U => ?_)
  have (R : Type u) : Subsingleton (TruncatedWittVector p 0 R) :=
    ⟨fun a b => TruncatedWittVector.ext fun i => i.elim0⟩
  exact @AddCommGrpCat.isZero_of_subsingleton _ (this _)

/-- `W_nΩ^0 = W_n𝒪`, `W_nΩ^i = 0` for `i ≥ 1`. -/
def dwObj (n : ℕ) : ℕ → Sheaf X.smallEtaleTopology AddCommGrpCat.{u}
  | 0 => wittSheaf p X n
  | _ + 1 => 0

/-- `R` in each degree. -/
def dwR (n : ℕ) : (i : ℕ) → dwObj p X (n + 1) i ⟶ dwObj p X n i
  | 0 => wittR p X n
  | _ + 1 => 0

/-- `F` in each degree. -/
def dwF (n : ℕ) : (i : ℕ) → dwObj p X (n + 1) i ⟶ dwObj p X n i
  | 0 => wittF p X n
  | _ + 1 => 0

/-- `V` in each degree. -/
def dwV (n : ℕ) : (i : ℕ) → dwObj p X n i ⟶ dwObj p X (n + 1) i
  | 0 => wittV p X n
  | _ + 1 => 0

/-- The product: multiplication of Witt vectors in degree `(0, 0)`, zero otherwise. -/
def dwWedge (n : ℕ) : (i j : ℕ) → (U : X.Etale) → (dwObj p X n i).obj.obj (op U) →+
    (dwObj p X n j).obj.obj (op U) →+ (dwObj p X n (i + j)).obj.obj (op U)
  | 0, 0, U => (AddMonoidHom.mul : TruncatedWittVector p n Γ(U.left, ⊤) →+ _ →+ _)
  | _, _, _ => 0

/-- The product commutes with restriction. -/
theorem dwWedge_map (n i j : ℕ) {U U' : X.Etale} (f : U' ⟶ U)
    (a : (dwObj p X n i).obj.obj (op U)) (b : (dwObj p X n j).obj.obj (op U)) :
    (dwObj p X n (i + j)).obj.map f.op (dwWedge p X n i j U a b) =
      dwWedge p X n i j U' ((dwObj p X n i).obj.map f.op a) ((dwObj p X n j).obj.map f.op b) := by
  cases i <;> cases j
  · exact tmap_mul p n _ a b
  all_goals exact map_zero _

/-- `F V = p` in every degree. -/
theorem dwV_comp_F (n : ℕ) :
    (i : ℕ) → dwV p X n i ≫ dwF p X n i = (p : ℤ) • 𝟙 (dwObj p X n i)
  | 0 => wittV_comp_F p X n
  | _ + 1 => (isZero_zero _).eq_of_tgt _ _

/-- `W_0Ω^i = 0`. -/
theorem dwObj_zero_isZero : (i : ℕ) → IsZero (dwObj p X 0 i)
  | 0 => wittSheaf_zero_isZero p X
  | _ + 1 => isZero_zero _

/-- A zero sheaf has subsingleton sections. -/
theorem subsingleton_of_isZero {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (hF : IsZero F) (U : X.Etaleᵒᵖ) : Subsingleton (F.obj.obj U) := by
  have hX := ((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}).map_isZero hF).obj U
  refine ⟨fun a b => ?_⟩
  have h := hX.eq_of_src (𝟙 _) 0
  have ha := congrArg (fun f => f.hom a) h
  have hb := congrArg (fun f => f.hom b) h
  simp only [AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddCommGrpCat.hom_zero,
    AddMonoidHom.zero_apply] at ha hb
  exact ha.trans hb.symm

/-- `W_nΩ^i(U)` is trivial for `i ≠ 0`. -/
theorem dwObj_subsingleton (n : ℕ) :
    (i : ℕ) → i ≠ 0 → (U : X.Etaleᵒᵖ) → Subsingleton ((dwObj p X n i).obj.obj U)
  | 0, h, _ => absurd rfl h
  | _ + 1, _, U => subsingleton_of_isZero X (isZero_zero _) U

/-- `eqToHom` of a self-equality acts as the identity on sections. -/
theorem eqToHom_app_self {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (h : F = F)
    (U : X.Etaleᵒᵖ) (x : F.obj.obj U) : (eqToHom h).hom.app U x = x := by
  rw [eqToHom_refl]
  rfl

end DeRhamWitt

section PerfectBase

variable (p : ℕ) [hp : Fact p.Prime]

/-- `ℤ → Γ(Spec 𝔽_p, 𝒪)` is surjective. -/
theorem intCast_surjective_Γ_Fp :
    Function.Surjective (Int.castRingHom Γ(Spec (.of (ZMod p)), ⊤)) := by
  intro s
  refine ⟨((Scheme.ΓSpecIso (.of (ZMod p))).hom s).cast, ?_⟩
  have h := congrArg (Scheme.ΓSpecIso (.of (ZMod p))).inv.hom
    (ZMod.intCast_zmod_cast ((Scheme.ΓSpecIso (.of (ZMod p))).hom s))
  rw [map_intCast] at h
  rw [eq_intCast, h]
  exact (Scheme.ΓSpecIso (.of (ZMod p))).hom_inv_id_apply s

/-- `Ω_{Γ(U, 𝒪)/ℤ} = 0` for `U` affine étale over `Spec 𝔽_p`: `ℤ → 𝔽_p` is surjective and
`𝔽_p → Γ(U, 𝒪)` is étale, so `ℤ → Γ(U, 𝒪)` is formally unramified. -/
theorem subsingleton_kaehler (U : (Spec (.of (ZMod p))).Etale) [IsAffine U.left] :
    Subsingleton Ω[Γ(U.left, ⊤)⁄ℤ] := by
  have : IsAffine ((𝟭 Scheme).obj U.left) := inferInstanceAs (IsAffine U.left)
  have : IsAffine ((Functor.fromPUnit (Spec (.of (ZMod p)))).obj U.right) :=
    inferInstanceAs (IsAffine (Spec (.of (ZMod p))))
  have hU : U.hom.appTop.hom.FormallyUnramified :=
    (HasRingHomProperty.appTop @Etale U.hom U.prop).formallyUnramified
  have h : (algebraMap ℤ Γ(U.left, ⊤)).FormallyUnramified := by
    have e : algebraMap ℤ Γ(U.left, ⊤) =
        U.hom.appTop.hom.comp (Int.castRingHom Γ(Spec (.of (ZMod p)), ⊤)) := RingHom.ext_int _ _
    rw [e]
    exact (RingHom.FormallyUnramified.of_surjective (intCast_surjective_Γ_Fp p)).comp hU
  rw [RingHom.formallyUnramified_algebraMap] at h
  infer_instance

/-- `⋀^i M = 0` for `i ≠ 0` when `M = 0`. -/
theorem exteriorPower_eq_bot {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Subsingleton M] {i : ℕ} (hi : i ≠ 0) : ⋀[A]^i M = ⊥ := by
  have h : LinearMap.range (ExteriorAlgebra.ι A (M := M)) = ⊥ :=
    LinearMap.range_eq_bot.2 (Subsingleton.elim _ _)
  rw [ExteriorAlgebra.exteriorPower, h, ← Submodule.zero_eq_bot, zero_pow hi]

theorem coe_exteriorPower_eq_zero {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Subsingleton M] {i : ℕ} (hi : i ≠ 0) (x : ⋀[A]^i M) : (x : ExteriorAlgebra A M) = 0 :=
  (Submodule.mem_bot A).1 (exteriorPower_eq_bot (A := A) (M := M) hi ▸ x.2)

/-- In `⋀ M` with `M = 0`, a product of forms of degrees `i`, `j` not both `0` vanishes. -/
theorem coe_exteriorPower_mul {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Subsingleton M] {i j : ℕ} (h : ¬(i = 0 ∧ j = 0)) (x : ⋀[A]^(i + j) M) (y : ⋀[A]^i M)
    (z : ⋀[A]^j M) : (x : ExteriorAlgebra A M) = y * z := by
  rw [coe_exteriorPower_eq_zero (by omega) x]
  by_cases hi : i = 0
  · rw [coe_exteriorPower_eq_zero (i := j) (by omega) z, mul_zero]
  · rw [coe_exteriorPower_eq_zero hi y, zero_mul]

/-- Additive equivalence of two trivial groups. -/
def addEquivOfSubsingleton (A B : Type*) [AddZeroClass A] [AddZeroClass B] [Subsingleton A]
    [Subsingleton B] : A ≃+ B where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _

theorem coeff_zero_add {A : Type*} [CommRing A] (a b : TruncatedWittVector p 1 A) :
    (a + b).coeff 0 = a.coeff 0 + b.coeff 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 1 _ a
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 1 _ b
  rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact WittVector.add_coeff_zero x y

theorem coeff_zero_mul {A : Type*} [CommRing A] (a b : TruncatedWittVector p 1 A) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 1 _ a
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 1 _ b
  rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact WittVector.mul_coeff_zero x y

/-- `W_1(A) ≃+ ⋀^0 M = A`, `a ↦ a₀`. -/
def levelOneZero (A M : Type u) [CommRing A] [AddCommGroup M] [Module A M] :
    TruncatedWittVector p 1 A ≃+ ⋀[A]^0 M where
  toFun a := ⟨algebraMap A (ExteriorAlgebra A M) (a.coeff 0), by
    rw [ExteriorAlgebra.exteriorPower, pow_zero]; exact Submodule.algebraMap_mem _⟩
  invFun x :=
    TruncatedWittVector.mk p fun _ => ExteriorAlgebra.algebraMapInv (x : ExteriorAlgebra A M)
  left_inv a := TruncatedWittVector.ext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ExteriorAlgebra.algebraMap_leftInverse M _
  right_inv x := by
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 (show (x : ExteriorAlgebra A M) ∈ 1 by
      simpa [ExteriorAlgebra.exteriorPower] using x.2)
    refine Subtype.ext ?_
    change algebraMap A (ExteriorAlgebra A M)
      (ExteriorAlgebra.algebraMapInv (x : ExteriorAlgebra A M)) = x
    rw [← hr, ExteriorAlgebra.algebraMap_leftInverse M r]
  map_add' a b := Subtype.ext (by
    change algebraMap A _ ((a + b).coeff 0) =
      algebraMap A _ (a.coeff 0) + algebraMap A _ (b.coeff 0)
    rw [coeff_zero_add, map_add])

theorem levelOneZero_mul (A M : Type u) [CommRing A] [AddCommGroup M] [Module A M]
    (a b : TruncatedWittVector p 1 A) :
    (levelOneZero p A M (a * b) : ExteriorAlgebra A M) =
      levelOneZero p A M a * levelOneZero p A M b := by
  change algebraMap A _ ((a * b).coeff 0) = algebraMap A _ (a.coeff 0) * algebraMap A _ (b.coeff 0)
  rw [coeff_zero_mul, map_mul]

/-- `W₁Ω^i(U) ≃+ ⋀^i Ω_{Γ(U, 𝒪)/ℤ}` on `(Spec 𝔽_p)_ét`: `W_1 = 𝒪` in degree `0`, both sides
`0` in degree `≥ 1`. -/
def dwLevelOne : (i : ℕ) → (U : (Spec (.of (ZMod p))).Etale) → [IsAffine U.left] →
    (dwObj p (Spec (.of (ZMod p))) 1 i).obj.obj (op U) ≃+ ⋀[Γ(U.left, ⊤)]^i Ω[Γ(U.left, ⊤)⁄ℤ]
  | 0, U, _ => levelOneZero p Γ(U.left, ⊤) _
  | i + 1, U, _ =>
    haveI := subsingleton_kaehler p U
    haveI := dwObj_subsingleton p _ 1 (i + 1) (Nat.succ_ne_zero i) (op U)
    haveI : Subsingleton (⋀[Γ(U.left, ⊤)]^(i + 1) Ω[Γ(U.left, ⊤)⁄ℤ]) :=
      ⟨fun a b => Subtype.ext ((coe_exteriorPower_eq_zero (Nat.succ_ne_zero i) a).trans
        (coe_exteriorPower_eq_zero (Nat.succ_ne_zero i) b).symm)⟩
    addEquivOfSubsingleton _ _

theorem dwLevelOne_coe_eq_zero {i : ℕ} (hi : i ≠ 0) (U : (Spec (.of (ZMod p))).Etale)
    [IsAffine U.left] (x : ⋀[Γ(U.left, ⊤)]^i Ω[Γ(U.left, ⊤)⁄ℤ]) :
    (x : ExteriorAlgebra Γ(U.left, ⊤) Ω[Γ(U.left, ⊤)⁄ℤ]) = 0 :=
  have := subsingleton_kaehler p U
  coe_exteriorPower_eq_zero hi x

theorem dwLevelOne_wedge (i j : ℕ) (U : (Spec (.of (ZMod p))).Etale) [IsAffine U.left]
    (a : (dwObj p (Spec (.of (ZMod p))) 1 i).obj.obj (op U))
    (b : (dwObj p (Spec (.of (ZMod p))) 1 j).obj.obj (op U)) :
    (dwLevelOne p (i + j) U (dwWedge p _ 1 i j U a b) :
        ExteriorAlgebra Γ(U.left, ⊤) Ω[Γ(U.left, ⊤)⁄ℤ]) =
      dwLevelOne p i U a * dwLevelOne p j U b := by
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact levelOneZero_mul p Γ(U.left, ⊤) _ a b
  · have := subsingleton_kaehler p U
    exact coe_exteriorPower_mul (by omega) _ _ _

theorem dwLevelOne_d (U : (Spec (.of (ZMod p))).Etale) [IsAffine U.left]
    (a : (dwObj p (Spec (.of (ZMod p))) 1 0).obj.obj (op U)) :
    (dwLevelOne p 1 U ((0 : dwObj p _ 1 0 ⟶ dwObj p _ 1 1).hom.app (op U) a) :
        ExteriorAlgebra Γ(U.left, ⊤) Ω[Γ(U.left, ⊤)⁄ℤ]) =
      ExteriorAlgebra.ι _ (KaehlerDifferential.D ℤ _ (TruncatedWittVector.coeff 0
        (show TruncatedWittVector p 1 Γ(U.left, ⊤) from a))) := by
  have := subsingleton_kaehler p U
  rw [dwLevelOne_coe_eq_zero p one_ne_zero, Subsingleton.elim (KaehlerDifferential.D ℤ _ _) 0,
    map_zero]

end PerfectBase

section Ghost

variable (p : ℕ) [hp : Fact p.Prime]

open WittVector

variable {A B : Type u} [CommRing A] [CommRing B]

theorem ghostComponent_iterate_verschiebung_of_lt (z : WittVector p A) :
    ∀ (m k : ℕ), k < m → ghostComponent k (verschiebung^[m] z) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, 0, _ => by rw [Function.iterate_succ_apply', ghostComponent_zero_verschiebung]
  | m + 1, k + 1, h => by
    rw [Function.iterate_succ_apply', ghostComponent_verschiebung,
      ghostComponent_iterate_verschiebung_of_lt z m k (by omega), mul_zero]

theorem ghostComponent_iterate_verschiebung (z : WittVector p A) :
    ∀ (m k : ℕ), ghostComponent (k + m) (verschiebung^[m] z) = (p : A) ^ m * ghostComponent k z
  | 0, k => by simp
  | m + 1, k => by
    rw [Function.iterate_succ_apply', ← add_assoc, ghostComponent_verschiebung,
      ghostComponent_iterate_verschiebung z m k, pow_succ]
    ring

/-- The `k`-th ghost component of a truncated Witt vector (meaningful for `k < n`). -/
def tgh {n : ℕ} (k : ℕ) (x : TruncatedWittVector p n A) : A := ghostComponent k x.out

theorem ghostComponent_eq_of_truncate_eq {n k : ℕ} (hk : k < n) {x y : WittVector p A}
    (h : WittVector.truncate n x = WittVector.truncate n y) :
    ghostComponent k x = ghostComponent k y := by
  have h' : WittVector.truncate n (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hx := (mem_ker_truncate n (x - y)).1 (RingHom.mem_ker.2 h')
  rw [← sub_eq_zero, ← map_sub, eq_iterate_verschiebung hx]
  exact ghostComponent_iterate_verschiebung_of_lt p _ n k hk

theorem tgh_truncate {n k : ℕ} (hk : k < n) (y : WittVector p A) :
    tgh p k (WittVector.truncate n y) = ghostComponent k y :=
  ghostComponent_eq_of_truncate_eq p hk (truncate_out p _)

theorem tgh_add {n k : ℕ} (hk : k < n) (x y : TruncatedWittVector p n A) :
    tgh p k (x + y) = tgh p k x + tgh p k y := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n _ x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p n _ y
  rw [← map_add, tgh_truncate p hk, tgh_truncate p hk, tgh_truncate p hk, map_add]

theorem tgh_mul {n k : ℕ} (hk : k < n) (x y : TruncatedWittVector p n A) :
    tgh p k (x * y) = tgh p k x * tgh p k y := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n _ x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p n _ y
  rw [← map_mul, tgh_truncate p hk, tgh_truncate p hk, tgh_truncate p hk, map_mul]

theorem tgh_one {n k : ℕ} (hk : k < n) : tgh p k (1 : TruncatedWittVector p n A) = 1 := by
  rw [← map_one (WittVector.truncate (p := p) (R := A) n), tgh_truncate p hk, map_one]

theorem tgh_tmap {n k : ℕ} (hk : k < n) (f : A →+* B) (x : TruncatedWittVector p n A) :
    tgh p k (tmap p n f x) = f (tgh p k x) := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n _ x
  rw [tmap_truncate, tgh_truncate p hk, tgh_truncate p hk, ghostComponent_apply,
    ghostComponent_apply]
  have : (WittVector.map f a).coeff = f.toIntAlgHom ∘ a.coeff := funext fun i => map_coeff f a i
  rw [this]
  exact (congrArg (fun φ => φ (wittPolynomial p ℤ k))
    (MvPolynomial.comp_aeval a.coeff f.toIntAlgHom)).symm

theorem tgh_fmap {n k : ℕ} (hk : k < n) (x : TruncatedWittVector p (n + 1) A) :
    tgh p k (fmap p n x) = tgh p (k + 1) x := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p (n + 1) _ x
  rw [fmap_truncate, tgh_truncate p hk, tgh_truncate p (by omega), ghostComponent_frobenius]

theorem tgh_vmap_zero {n : ℕ} (x : TruncatedWittVector p n A) :
    tgh p 0 (vmap p n x) = 0 := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n _ x
  rw [vmap_truncate, tgh_truncate p (by omega), ghostComponent_zero_verschiebung]

theorem tgh_vmap_succ {n k : ℕ} (hk : k < n) (x : TruncatedWittVector p n A) :
    tgh p (k + 1) (vmap p n x) = p * tgh p k x := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n _ x
  rw [vmap_truncate, tgh_truncate p (by omega), tgh_truncate p hk, ghostComponent_verschiebung]

theorem tgh_rmap {n k : ℕ} (hk : k < n) (x : TruncatedWittVector p (n + 1) A) :
    tgh p k (TruncatedWittVector.truncate (Nat.le_succ n) x) = tgh p k x := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p (n + 1) _ x
  rw [TruncatedWittVector.truncate_wittVector_truncate, tgh_truncate p hk,
    tgh_truncate p (by omega)]

theorem tgh_teichmuller {n k : ℕ} (hk : k < n) (a : A) :
    tgh p k (WittVector.truncate n (teichmuller p a)) = a ^ p ^ k := by
  rw [tgh_truncate p hk, ghostComponent_teichmuller]

variable [Invertible (p : A)]

theorem tgh_ext {n : ℕ} {x y : TruncatedWittVector p n A} (h : ∀ k < n, tgh p k x = tgh p k y) :
    x = y := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p n _ x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p n _ y
  rw [← sub_eq_zero, ← map_sub]
  set w := a - b
  have hw : ∀ k < n, ghostComponent k w = 0 := fun k hk => by
    rw [map_sub, ← tgh_truncate p hk, ← tgh_truncate p hk, h k hk, sub_self]
  let z := (ghostEquiv p A).symm fun j => ⅟(p : A) ^ n * ghostComponent (j + n) w
  have hz : w = verschiebung^[n] z := by
    apply (ghostEquiv p A).injective
    funext k
    change ghostComponent k w = ghostComponent k _
    by_cases hk : k < n
    · rw [hw k hk, ghostComponent_iterate_verschiebung_of_lt p z n k hk]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
      rw [add_comm n j, ghostComponent_iterate_verschiebung]
      have : ghostComponent j z = ⅟(p : A) ^ n * ghostComponent (j + n) w := by
        rw [← ghostMap_apply, ← ghostEquiv_coe]
        exact congrFun ((ghostEquiv p A).apply_symm_apply _) j
      rw [this, ← mul_assoc, ← mul_pow, mul_invOf_self, one_pow, one_mul]
  rw [hz]
  exact RingHom.mem_ker.1 ((mem_ker_truncate n _).2 fun i hi =>
    iterate_verschiebung_coeff_eq_zero _ hi)

/-- The truncated Witt vector with prescribed ghost components `g 0, …, g (n - 1)`. -/
def tghInv (n : ℕ) (g : ℕ → A) : TruncatedWittVector p n A :=
  WittVector.truncate n ((ghostEquiv p A).symm g)

theorem tgh_tghInv {n k : ℕ} (hk : k < n) (g : ℕ → A) : tgh p k (tghInv p n g) = g k := by
  rw [tghInv, tgh_truncate p hk, ← ghostMap_apply, ← ghostEquiv_coe]
  exact congrFun ((ghostEquiv p A).apply_symm_apply _) k

end Ghost

section Kaehler

open Polynomial KaehlerDifferential

variable {A B : Type u} [CommRing A] [CommRing B]

/-- For `φ : ℤ[t] → A` formally étale, `Ω_{A/ℤ}` is free on `dt`: `Ω_{A/ℤ} ≃ A`, `dt ↦ 1`. -/
def kIso (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale) : Ω[A⁄ℤ] ≃ₗ[A] A :=
  letI := φ.toAlgebra
  haveI : Algebra.FormallyEtale ℤ[X] A := hφ
  (tensorKaehlerEquivOfFormallyEtale ℤ ℤ[X] A).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) (polynomialEquiv ℤ) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid ℤ[X] A A

theorem kIso_D_X (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale) :
    kIso φ hφ (D ℤ A (φ X)) = 1 := by
  let _ := φ.toAlgebra
  have : Algebra.FormallyEtale ℤ[X] A := hφ
  have h := tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℤ ℤ[X] A X
  change TensorProduct.AlgebraTensorModule.rid ℤ[X] A A
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) (polynomialEquiv ℤ)
      ((tensorKaehlerEquivOfFormallyEtale ℤ ℤ[X] A).symm (D ℤ A (algebraMap ℤ[X] A X)))) = 1
  rw [h, TensorProduct.AlgebraTensorModule.congr_tmul, polynomialEquiv_D, derivative_X]
  simp

/-- The derivation `∂ = d/dt` of `A`, `∂ a = kIso (da)`. -/
def kDer (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale) (a : A) : A := kIso φ hφ (D ℤ A a)

theorem D_eq_kDer_smul (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale) (a : A) :
    D ℤ A a = kDer φ hφ a • D ℤ A (φ X) := by
  apply (kIso φ hφ).injective
  rw [map_smul, kIso_D_X, smul_eq_mul, mul_one, kDer]

theorem kDer_add (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale) (a b : A) :
    kDer φ hφ (a + b) = kDer φ hφ a + kDer φ hφ b := by
  simp only [kDer, map_add]

theorem kDer_mul (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale) (a b : A) :
    kDer φ hφ (a * b) = a * kDer φ hφ b + b * kDer φ hφ a := by
  simp only [kDer, Derivation.leibniz, map_add, map_smul, smul_eq_mul]

theorem kDer_X (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale) : kDer φ hφ (φ X) = 1 :=
  kIso_D_X φ hφ

theorem kDer_map (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale) (ψ : ℤ[X] →+* B)
    (hψ : ψ.FormallyEtale) (g : A →+* B) (hg : g.comp φ = ψ) (a : A) :
    kDer ψ hψ (g a) = g (kDer φ hφ a) := by
  let _ := g.toAlgebra
  have h := congrArg (KaehlerDifferential.map ℤ ℤ A B) (D_eq_kDer_smul φ hφ a)
  rw [map_D, map_smul, map_D] at h
  change kIso ψ hψ (D ℤ B (algebraMap A B a)) = algebraMap A B _
  rw [h, algebra_compatible_smul B (kDer φ hφ a), map_smul]
  have hX : algebraMap A B (φ X) = ψ X := by rw [← hg]; rfl
  rw [hX, kIso_D_X, smul_eq_mul, mul_one]

end Kaehler

section Site

open Polynomial

variable {Y : Scheme.{u}} (θ : ℤ[X] →+* Γ(Y, ⊤))

theorem etale_formallyEtale {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Etale) : f.FormallyEtale := by
  let _ := f.toAlgebra
  have : Algebra.Etale R S := hf
  exact (inferInstance : Algebra.FormallyEtale R S)

/-- `ℤ[t] → Γ(Y, 𝒪) → Γ(U, 𝒪)`. -/
def coordU (U : Y.Etale) : ℤ[X] →+* Γ(U.left, ⊤) := U.hom.appTop.hom.comp θ

theorem coordU_formallyEtale [IsAffine Y] (hθ : θ.FormallyEtale) (U : Y.Etale)
    [IsAffine U.left] : (coordU θ U).FormallyEtale := by
  have : IsAffine ((𝟭 Scheme).obj U.left) := inferInstanceAs (IsAffine U.left)
  have : IsAffine ((Functor.fromPUnit Y).obj U.right) := inferInstanceAs (IsAffine Y)
  exact hθ.comp (etale_formallyEtale (HasRingHomProperty.appTop @Etale U.hom U.prop))

theorem appTop_comp_coordU {U U' : Y.Etale} (f : U' ⟶ U) :
    f.left.appTop.hom.comp (coordU θ U) = coordU θ U' := by
  rw [coordU, coordU, ← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop]
  congr 4
  exact Over.w ((Etale.forget Y).map f)

/-- The structure presheaf `U ↦ Γ(U, 𝒪)` on `Y_ét`, as abelian groups. -/
def oPre (Y : Scheme.{u}) : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ ⋙
    { obj A := AddCommGrpCat.of A
      map f := AddCommGrpCat.ofHom f.hom.toAddMonoidHom
      map_id _ := rfl
      map_comp _ _ := rfl }

/-- `Γ(U, 𝒪) ≃ W_1(Γ(U, 𝒪))`, naturally. -/
def oPreIso (p : ℕ) [Fact p.Prime] (Y : Scheme.{u}) :
    oPre Y ⋙ forget AddCommGrpCat ≅ wittPresheaf p Y 1 ⋙ forget AddCommGrpCat :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun a := TruncatedWittVector.mk p fun _ => a
      invFun x := TruncatedWittVector.coeff (p := p) 0 (show TruncatedWittVector p 1 _ from x)
      left_inv _ := rfl
      right_inv x := TruncatedWittVector.ext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl }) fun {U V} f => by
    ext a
    refine TruncatedWittVector.ext (p := p) fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (coeff_tmap p 1 f.unop.left.appTop.hom (TruncatedWittVector.mk p fun _ => a) 0).symm

theorem oPreForget_isSheaf (Y : Scheme.{u}) :
    Presheaf.IsSheaf Y.smallEtaleTopology (oPre Y ⋙ forget AddCommGrpCat.{u}) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (Presheaf.isSheaf_of_iso_iff (oPreIso 2 Y ≪≫ wittPresheafIso 2 Y 1)).2
    (isSheaf_yoneda_etale Y _)

theorem oPre_isSheaf (Y : Scheme.{u}) :
    Presheaf.IsSheaf Y.smallEtaleTopology (oPre Y) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u}) (oPreForget_isSheaf Y)

/-- The structure sheaf of sets. -/
def oSheafType (Y : Scheme.{u}) : Sheaf Y.smallEtaleTopology (Type u) :=
  ⟨oPre Y ⋙ forget AddCommGrpCat.{u}, oPreForget_isSheaf Y⟩

/-- The structure sheaf `𝒪` on `Y_ét`. -/
def oSheaf (Y : Scheme.{u}) : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨oPre Y, oPre_isSheaf Y⟩

variable [IsAffine Y] (hθ : θ.FormallyEtale)

/-- `∂ = d/dt` on `Γ(U, 𝒪)` for `U` affine étale over `Y`. -/
def kDerHom (U : Y.Etale) [IsAffine U.left] : Γ(U.left, ⊤) →+ Γ(U.left, ⊤) where
  toFun := kDer (coordU θ U) (coordU_formallyEtale θ hθ U)
  map_zero' := by simp [kDer]
  map_add' := kDer_add _ _

theorem kDerHom_map {U U' : Y.Etale} [IsAffine U.left] [IsAffine U'.left] (f : U' ⟶ U)
    (a : Γ(U.left, ⊤)) :
    kDerHom θ hθ U' (f.left.appTop.hom a) = f.left.appTop.hom (kDerHom θ hθ U a) :=
  kDer_map _ _ _ _ _ (appTop_comp_coordU θ f) a

instance (V : Y.AffineEtale) : IsAffine ((AffineEtale.Spec Y).obj V).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- `∂` on the affine étale site. -/
def derAff : (AffineEtale.Spec Y).op ⋙ oPre Y ⟶ (AffineEtale.Spec Y).op ⋙ (oSheaf Y).obj where
  app V := AddCommGrpCat.ofHom (kDerHom θ hθ ((AffineEtale.Spec Y).obj V.unop))
  naturality V W f := by
    ext a
    exact kDerHom_map θ hθ ((AffineEtale.Spec Y).map f.unop) a

/-- `∂ : 𝒪 → 𝒪` on `Y_ét`, extended from the affine étale site. -/
def derSh : oSheaf Y ⟶ oSheaf Y :=
  ObjectProperty.homMk (Functor.IsCoverDense.sheafHom (derAff θ hθ))

/-- `∂` on sections over `U`. -/
def der (U : Y.Etale) : Γ(U.left, ⊤) →+ Γ(U.left, ⊤) := ((derSh θ hθ).hom.app (op U)).hom

theorem der_map {U U' : Y.Etale} (f : U' ⟶ U) (a : Γ(U.left, ⊤)) :
    der θ hθ U' (f.left.appTop.hom a) = f.left.appTop.hom (der θ hθ U a) :=
  ConcreteCategory.congr_hom ((derSh θ hθ).hom.naturality f.op) a

theorem der_affine (U : Y.Etale) [IsAffine U.left] (a : Γ(U.left, ⊤)) :
    der θ hθ U a = kDerHom θ hθ U a := by
  refine Functor.IsCoverDense.ext (AffineEtale.Spec Y)
    (oSheafType Y) U fun W f => ?_
  change f.left.appTop.hom (der θ hθ U a) = f.left.appTop.hom (kDerHom θ hθ U a)
  rw [← der_map, ← kDerHom_map]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (Functor.IsCoverDense.sheafHom_restrict_eq (derAff θ hθ)) (op W)) _

omit [IsAffine Y] in
theorem oSheaf_ext (U : Y.Etale) {a b : Γ(U.left, ⊤)}
    (h : ∀ ⦃W : Y.AffineEtale⦄ (f : (AffineEtale.Spec Y).obj W ⟶ U),
      f.left.appTop.hom a = f.left.appTop.hom b) : a = b :=
  Functor.IsCoverDense.ext (AffineEtale.Spec Y) (oSheafType Y) U h

/-- The Leibniz rule for `∂` on every `U`. -/
theorem der_mul (U : Y.Etale) (a b : Γ(U.left, ⊤)) :
    der θ hθ U (a * b) = a * der θ hθ U b + b * der θ hθ U a := by
  refine oSheaf_ext U fun W f => ?_
  set g := f.left.appTop.hom
  have ha := der_map θ hθ f a
  have hb := der_map θ hθ f b
  calc g (der θ hθ U (a * b)) = der θ hθ _ (g (a * b)) := (der_map θ hθ f (a * b)).symm
    _ = kDerHom θ hθ _ (g a * g b) := by rw [map_mul]; exact der_affine θ hθ _ _
    _ = g a * kDerHom θ hθ _ (g b) + g b * kDerHom θ hθ _ (g a) := kDer_mul _ _ _ _
    _ = g a * der θ hθ _ (g b) + g b * der θ hθ _ (g a) := by
      rw [der_affine θ hθ _ (g b), der_affine θ hθ _ (g a)]
    _ = g (a * der θ hθ U b + b * der θ hθ U a) := by
      rw [map_add, map_mul, map_mul]
      exact congrArg₂ (· + ·) (congrArg _ hb) (congrArg _ ha)

/-- `∂ t = 1` on every `U`. -/
theorem der_coord (U : Y.Etale) : der θ hθ U (coordU θ U X) = 1 := by
  refine oSheaf_ext U fun W f => ?_
  refine (der_map θ hθ f _).symm.trans ?_
  rw [map_one, der_affine]
  have h : f.left.appTop.hom (coordU θ U X) = coordU θ _ X := by
    rw [← appTop_comp_coordU θ f]; rfl
  rw [h]
  exact kDer_X _ _

end Site

section Complex

open Polynomial WittVector ZeroObject

variable (p : ℕ) [Fact p.Prime] {Y : Scheme.{u}} [IsAffine Y] (θ : ℤ[X] →+* Γ(Y, ⊤))
  (hθ : θ.FormallyEtale) (pY : Γ(Y, ⊤)) (hpY : (p : Γ(Y, ⊤)) * pY = 1)

omit [IsAffine Y] in
theorem appTop_appTop {U U' : Y.Etale} (f : U' ⟶ U) (a : Γ(Y, ⊤)) :
    f.left.appTop.hom (U.hom.appTop.hom a) = U'.hom.appTop.hom a := by
  change (U.hom.appTop ≫ f.left.appTop).hom a = _
  rw [← Scheme.Hom.comp_appTop]
  congr 3
  exact Over.w ((Etale.forget Y).map f)

/-- `1/p` on `U`. -/
def pinvU (U : Y.Etale) : Γ(U.left, ⊤) := U.hom.appTop.hom pY

include hpY in
omit [IsAffine Y] [Fact p.Prime] in
theorem p_mul_pinvU (U : Y.Etale) : (p : Γ(U.left, ⊤)) * pinvU pY U = 1 := by
  rw [pinvU, ← map_natCast U.hom.appTop.hom p, ← map_mul, hpY, map_one]

/-- `p` is invertible on every `U`. -/
@[instance_reducible]
def invU (U : Y.Etale) : Invertible (p : Γ(U.left, ⊤)) :=
  ⟨pinvU pY U, by rw [mul_comm]; exact p_mul_pinvU p pY hpY U, p_mul_pinvU p pY hpY U⟩

theorem tgh_zero {A : Type u} [CommRing A] {n k : ℕ} (hk : k < n) :
    tgh p k (0 : TruncatedWittVector p n A) = 0 := by
  rw [← map_zero (WittVector.truncate (p := p) (R := A) n), tgh_truncate p hk, map_zero]

theorem coeff_zero_eq_tgh {A : Type u} [CommRing A] {n : ℕ} (hn : 0 < n)
    (x : TruncatedWittVector p n A) : x.coeff ⟨0, hn⟩ = tgh p 0 x := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n _ x
  rw [coeff_truncate, tgh_truncate p hn, ghostComponent_apply, wittPolynomial_zero,
    MvPolynomial.aeval_X]

include hpY in
omit [IsAffine Y] in
theorem wittExt (U : Y.Etale) {n : ℕ} {x y : TruncatedWittVector p n Γ(U.left, ⊤)}
    (h : ∀ k < n, tgh p k x = tgh p k y) : x = y :=
  letI := invU p pY hpY U
  tgh_ext p h

/-- `d : W_n(Γ(U, 𝒪)) → W_nΩ¹(U)`, ghost components `w_k(dx) = p⁻ᵏ ∂ w_k(x)`. -/
def dWHom (n : ℕ) (U : Y.Etale) :
    TruncatedWittVector p n Γ(U.left, ⊤) →+ TruncatedWittVector p n Γ(U.left, ⊤) :=
  letI := invU p pY hpY U
  { toFun x := tghInv p n fun k => pinvU pY U ^ k * der θ hθ U (tgh p k x)
    map_zero' := tgh_ext p fun k hk => by rw [tgh_tghInv p hk, tgh_zero p hk, map_zero,
      mul_zero]
    map_add' x y := tgh_ext p fun k hk => by
      rw [tgh_add p hk, tgh_tghInv p hk, tgh_tghInv p hk, tgh_tghInv p hk, tgh_add p hk, map_add,
        mul_add] }

theorem tgh_dWHom {n k : ℕ} (hk : k < n) (U : Y.Etale) (x : TruncatedWittVector p n Γ(U.left, ⊤)) :
    tgh p k (dWHom p θ hθ pY hpY n U x) = pinvU pY U ^ k * der θ hθ U (tgh p k x) :=
  letI := invU p pY hpY U
  tgh_tghInv p hk _

theorem dWHom_tmap (n : ℕ) {U U' : Y.Etale} (f : U' ⟶ U)
    (x : TruncatedWittVector p n Γ(U.left, ⊤)) :
    dWHom p θ hθ pY hpY n U' (tmap p n f.left.appTop.hom x) =
      tmap p n f.left.appTop.hom (dWHom p θ hθ pY hpY n U x) := by
  have hd := der_map θ hθ f
  have hq : f.left.appTop.hom (pinvU pY U) = pinvU pY U' := appTop_appTop f pY
  set g := f.left.appTop.hom
  refine wittExt p pY hpY U' fun k hk => ?_
  rw [tgh_dWHom p θ hθ pY hpY hk, tgh_tmap p hk, tgh_tmap p hk, tgh_dWHom p θ hθ pY hpY hk,
    map_mul, map_pow, hd, hq]

/-- `d : W_n𝒪 → W_nΩ¹` as a map of sheaves. -/
def dW (n : ℕ) : wittSheaf p Y n ⟶ wittSheaf p Y n :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom (dWHom p θ hθ pY hpY n U.unop)
      naturality _ _ f := AddCommGrpCat.ext fun x => dWHom_tmap p θ hθ pY hpY n f.unop x }

theorem dW_app (n : ℕ) (U : Y.Etale) (x : TruncatedWittVector p n Γ(U.left, ⊤)) :
    (dW p θ hθ pY hpY n).hom.app (op U) x = dWHom p θ hθ pY hpY n U x := rfl

include hpY in
omit [IsAffine Y] [Fact p.Prime] in
theorem pinvU_mul_p (U : Y.Etale) : pinvU pY U * (p : Γ(U.left, ⊤)) = 1 := by
  rw [mul_comm]; exact p_mul_pinvU p pY hpY U

theorem der_natCast_mul (U : Y.Etale) (m : ℕ) (a : Γ(U.left, ⊤)) :
    der θ hθ U ((m : Γ(U.left, ⊤)) * a) = m * der θ hθ U a := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem der_pow (U : Y.Etale) (a : Γ(U.left, ⊤)) (m : ℕ) :
    der θ hθ U (a ^ (m + 1)) = ((m + 1 : ℕ) : Γ(U.left, ⊤)) * a ^ m * der θ hθ U a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ a (m + 1), der_mul, ih]
    push_cast
    ring

theorem R_dWHom (n : ℕ) (U : Y.Etale) (x : TruncatedWittVector p (n + 1) Γ(U.left, ⊤)) :
    TruncatedWittVector.truncate (Nat.le_succ n) (dWHom p θ hθ pY hpY (n + 1) U x) =
      dWHom p θ hθ pY hpY n U (TruncatedWittVector.truncate (Nat.le_succ n) x) :=
  wittExt p pY hpY U fun k hk => by
    rw [tgh_rmap p hk, tgh_dWHom p θ hθ pY hpY (by omega), tgh_dWHom p θ hθ pY hpY hk,
      tgh_rmap p hk]

theorem F_dWHom_V (n : ℕ) (U : Y.Etale) (x : TruncatedWittVector p n Γ(U.left, ⊤)) :
    fmap p n (dWHom p θ hθ pY hpY (n + 1) U (vmap p n x)) = dWHom p θ hθ pY hpY n U x :=
  wittExt p pY hpY U fun k hk => by
    rw [tgh_fmap p hk, tgh_dWHom p θ hθ pY hpY (by omega), tgh_vmap_succ p hk,
      der_natCast_mul, tgh_dWHom p θ hθ pY hpY hk, pow_succ, mul_assoc, ← mul_assoc (pinvU pY U),
      pinvU_mul_p p pY hpY, one_mul]

theorem dWHom_mul (n : ℕ) (U : Y.Etale) (a b : TruncatedWittVector p n Γ(U.left, ⊤)) :
    dWHom p θ hθ pY hpY n U (a * b) =
      dWHom p θ hθ pY hpY n U a * b + a * dWHom p θ hθ pY hpY n U b :=
  wittExt p pY hpY U fun k hk => by
    rw [tgh_add p hk, tgh_mul p hk, tgh_mul p hk, tgh_dWHom p θ hθ pY hpY hk,
      tgh_dWHom p θ hθ pY hpY hk, tgh_dWHom p θ hθ pY hpY hk, tgh_mul p hk, der_mul]
    ring

theorem V_mul_dWHom (n : ℕ) (U : Y.Etale) (x y : TruncatedWittVector p n Γ(U.left, ⊤)) :
    vmap p n (x * dWHom p θ hθ pY hpY n U y) =
      vmap p n x * dWHom p θ hθ pY hpY (n + 1) U (vmap p n y) :=
  wittExt p pY hpY U fun k hk => by
    rw [tgh_mul p hk]
    rcases k with _ | k
    · rw [tgh_vmap_zero, tgh_vmap_zero, zero_mul]
    · rw [tgh_vmap_succ p (by omega), tgh_vmap_succ p (by omega), tgh_mul p (by omega),
        tgh_dWHom p θ hθ pY hpY (by omega), tgh_dWHom p θ hθ pY hpY hk, tgh_vmap_succ p (by omega),
        der_natCast_mul, pow_succ]
      linear_combination (-(p : Γ(U.left, ⊤)) * tgh p k x * pinvU pY U ^ k *
        der θ hθ U (tgh p k y)) * (p_mul_pinvU p pY hpY U)

theorem F_dWHom_teichmuller (n : ℕ) (U : Y.Etale) (a : Γ(U.left, ⊤)) :
    fmap p n (dWHom p θ hθ pY hpY (n + 1) U (WittVector.truncate (n + 1) (teichmuller p a))) =
      WittVector.truncate n (teichmuller p (a ^ (p - 1))) *
        dWHom p θ hθ pY hpY n U (WittVector.truncate n (teichmuller p a)) :=
  wittExt p pY hpY U fun k hk => by
    rw [tgh_fmap p hk, tgh_dWHom p θ hθ pY hpY (by omega), tgh_mul p hk, tgh_teichmuller p hk,
      tgh_dWHom p θ hθ pY hpY hk, tgh_teichmuller p (by omega), tgh_teichmuller p hk]
    have hp2 := (Fact.out : p.Prime).two_le
    obtain ⟨e, he⟩ : ∃ e, p ^ k = e + 1 :=
      ⟨p ^ k - 1, by have := Nat.one_le_pow k p (by omega); omega⟩
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have h1 : p ^ (k + 1) = (q * (e + 1) + e) + 1 := by rw [pow_succ, he, hq]; ring
    rw [h1, der_pow, he, der_pow, hq, Nat.add_sub_cancel, ← pow_mul, pow_succ (pinvU pY U)]
    have h2 : ((q * (e + 1) + e + 1 : ℕ) : Γ(U.left, ⊤)) = (p : Γ(U.left, ⊤)) * (e + 1 : ℕ) := by
      rw [hq]; push_cast; ring
    rw [h2, pow_add]
    linear_combination (a ^ (q * (e + 1)) * (e + 1 : ℕ) * pinvU pY U ^ k * a ^ e *
      der θ hθ U a) * (pinvU_mul_p p pY hpY U)

/-- The coordinate `y` with ghost components `pᵏ t`, so `dy = dt`. -/
def coordW (n : ℕ) (U : Y.Etale) : TruncatedWittVector p n Γ(U.left, ⊤) :=
  letI := invU p pY hpY U
  tghInv p n fun k => (p : Γ(U.left, ⊤)) ^ k * coordU θ U X

theorem dWHom_coordW (n : ℕ) (U : Y.Etale) :
    dWHom p θ hθ pY hpY n U (coordW p θ pY hpY n U) = 1 :=
  wittExt p pY hpY U fun k hk => by
    let _ := invU p pY hpY U
    rw [tgh_dWHom p θ hθ pY hpY hk, coordW, tgh_tghInv p hk, ← Nat.cast_pow, der_natCast_mul,
      der_coord, tgh_one p hk, mul_one, Nat.cast_pow, ← mul_pow, pinvU_mul_p p pY hpY, one_pow]

/-- `W_nΩ^0 = W_nΩ^1 = W_n𝒪` (`ω ↔ ω/dt` in degree `1`), `W_nΩ^i = 0` for `i ≥ 2`. -/
def dqObj (Y : Scheme.{u}) (n : ℕ) : ℕ → Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}
  | 0 => wittSheaf p Y n
  | 1 => wittSheaf p Y n
  | _ + 2 => 0

/-- `d` in each degree. -/
def dqD (n : ℕ) : (i : ℕ) → dqObj p Y n i ⟶ dqObj p Y n (i + 1)
  | 0 => dW p θ hθ pY hpY n
  | _ + 1 => 0

/-- `R` in each degree. -/
def dqR (Y : Scheme.{u}) (n : ℕ) : (i : ℕ) → dqObj p Y (n + 1) i ⟶ dqObj p Y n i
  | 0 => wittR p Y n
  | 1 => wittR p Y n
  | _ + 2 => 0

/-- `F` in each degree. -/
def dqF (Y : Scheme.{u}) (n : ℕ) : (i : ℕ) → dqObj p Y (n + 1) i ⟶ dqObj p Y n i
  | 0 => wittF p Y n
  | 1 => wittF p Y n
  | _ + 2 => 0

/-- `V` in each degree. -/
def dqV (Y : Scheme.{u}) (n : ℕ) : (i : ℕ) → dqObj p Y n i ⟶ dqObj p Y (n + 1) i
  | 0 => wittV p Y n
  | 1 => wittV p Y n
  | _ + 2 => 0

/-- The product: the Witt product in degrees `(0, 0)`, `(0, 1)`, `(1, 0)`, zero otherwise. -/
def dqWedge (Y : Scheme.{u}) (n : ℕ) : (i j : ℕ) → (U : Y.Etale) →
    (dqObj p Y n i).obj.obj (op U) →+ (dqObj p Y n j).obj.obj (op U) →+
      (dqObj p Y n (i + j)).obj.obj (op U)
  | 0, 0, U => (AddMonoidHom.mul : TruncatedWittVector p n Γ(U.left, ⊤) →+ _ →+ _)
  | 0, 1, U => (AddMonoidHom.mul : TruncatedWittVector p n Γ(U.left, ⊤) →+ _ →+ _)
  | 1, 0, U => (AddMonoidHom.mul : TruncatedWittVector p n Γ(U.left, ⊤) →+ _ →+ _)
  | _, _, _ => 0

omit [IsAffine Y] in
theorem dqObj_subsingleton (n : ℕ) :
    (i : ℕ) → 2 ≤ i → (U : Y.Etaleᵒᵖ) → Subsingleton ((dqObj p Y n i).obj.obj U)
  | _ + 2, _, U => subsingleton_of_isZero Y (isZero_zero _) U

omit [IsAffine Y] in
theorem dqWedge_map (n i j : ℕ) {U U' : Y.Etale} (f : U' ⟶ U)
    (a : (dqObj p Y n i).obj.obj (op U)) (b : (dqObj p Y n j).obj.obj (op U)) :
    (dqObj p Y n (i + j)).obj.map f.op (dqWedge p Y n i j U a b) =
      dqWedge p Y n i j U' ((dqObj p Y n i).obj.map f.op a)
        ((dqObj p Y n j).obj.map f.op b) := by
  rcases i with _ | _ | i <;> rcases j with _ | _ | j
  any_goals exact tmap_mul p n _ a b
  all_goals exact @Subsingleton.elim _ (dqObj_subsingleton p n _ (by omega) _) _ _

theorem kIso_symm_apply {A : Type u} [CommRing A] (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale)
    (c : A) : (kIso φ hφ).symm c = c • KaehlerDifferential.D ℤ A (φ X) := by
  rw [LinearEquiv.symm_apply_eq, map_smul, kIso_D_X, smul_eq_mul, mul_one]

theorem range_ι_sq {A : Type u} [CommRing A] (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale) :
    LinearMap.range (ExteriorAlgebra.ι A (M := Ω[A⁄ℤ])) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Submodule.mul_le]
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  rw [← (kIso φ hφ).symm_apply_apply u, ← (kIso φ hφ).symm_apply_apply v, kIso_symm_apply,
    kIso_symm_apply, map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
    smul_zero]
  exact Submodule.zero_mem _

theorem exteriorPower_eq_bot_of_two_le {A : Type u} [CommRing A] (φ : ℤ[X] →+* A)
    (hφ : φ.FormallyEtale) {m : ℕ} (hm : 2 ≤ m) : ⋀[A]^m Ω[A⁄ℤ] = ⊥ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [ExteriorAlgebra.exteriorPower, pow_add, range_ι_sq φ hφ, Submodule.bot_mul]

theorem coe_exteriorPower_eq_zero_of_two_le {A : Type u} [CommRing A] (φ : ℤ[X] →+* A)
    (hφ : φ.FormallyEtale) {m : ℕ} (hm : 2 ≤ m) (x : ⋀[A]^m Ω[A⁄ℤ]) :
    (x : ExteriorAlgebra A Ω[A⁄ℤ]) = 0 :=
  (Submodule.mem_bot A).1 (exteriorPower_eq_bot_of_two_le φ hφ hm ▸ x.2)

/-- `W₁(A) ≃+ ⋀¹Ω_{A/ℤ}`, `a ↦ a₀ dt`. -/
def oneForm {A : Type u} [CommRing A] (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale) :
    TruncatedWittVector p 1 A ≃+ ⋀[A]^1 Ω[A⁄ℤ] where
  toFun a := ⟨ExteriorAlgebra.ι A ((kIso φ hφ).symm (a.coeff 0)), by
    rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ _⟩
  invFun x := TruncatedWittVector.mk p fun _ =>
    kIso φ hφ (ExteriorAlgebra.ιInv (x : ExteriorAlgebra A Ω[A⁄ℤ]))
  left_inv a := TruncatedWittVector.ext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change kIso φ hφ (ExteriorAlgebra.ιInv (ExteriorAlgebra.ι A _)) = _
    rw [ExteriorAlgebra.ι_leftInverse, LinearEquiv.apply_symm_apply]
  right_inv x := by
    obtain ⟨m, hm⟩ : (x : ExteriorAlgebra A Ω[A⁄ℤ]) ∈ LinearMap.range (ExteriorAlgebra.ι A) := by
      simpa [ExteriorAlgebra.exteriorPower] using x.2
    refine Subtype.ext ?_
    change ExteriorAlgebra.ι A ((kIso φ hφ).symm (kIso φ hφ
      (ExteriorAlgebra.ιInv (x : ExteriorAlgebra A Ω[A⁄ℤ])))) = x
    rw [LinearEquiv.symm_apply_apply, ← hm, ExteriorAlgebra.ι_leftInverse]
  map_add' a b := Subtype.ext (by
    change ExteriorAlgebra.ι A ((kIso φ hφ).symm ((a + b).coeff 0)) =
      ExteriorAlgebra.ι A ((kIso φ hφ).symm (a.coeff 0)) +
        ExteriorAlgebra.ι A ((kIso φ hφ).symm (b.coeff 0))
    rw [coeff_zero_add, map_add, map_add])

theorem oneForm_coe {A : Type u} [CommRing A] (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale)
    (a : TruncatedWittVector p 1 A) :
    (oneForm p φ hφ a : ExteriorAlgebra A Ω[A⁄ℤ]) =
      ExteriorAlgebra.ι A ((kIso φ hφ).symm (a.coeff 0)) := rfl

theorem coeff_zero_eq_tgh_one {A : Type u} [CommRing A] (x : TruncatedWittVector p 1 A) :
    x.coeff 0 = tgh p 0 x :=
  coeff_zero_eq_tgh p one_pos x

/-- `W₁Ω^i(U) ≃+ ⋀^iΩ_{Γ(U, 𝒪)/ℤ}` for `U` affine: `W₁ = 𝒪` in degree `0`, `a ↦ a dt` in
degree `1`, both sides `0` in degree `≥ 2`. -/
def dqLevelOne : (i : ℕ) → (U : Y.Etale) → [IsAffine U.left] →
    (dqObj p Y 1 i).obj.obj (op U) ≃+ ⋀[Γ(U.left, ⊤)]^i Ω[Γ(U.left, ⊤)⁄ℤ]
  | 0, U, _ => levelOneZero p Γ(U.left, ⊤) _
  | 1, U, _ => oneForm p (coordU θ U) (coordU_formallyEtale θ hθ U)
  | i + 2, U, _ =>
    haveI := dqObj_subsingleton p 1 (i + 2) (by omega) (op U)
    haveI : Subsingleton (⋀[Γ(U.left, ⊤)]^(i + 2) Ω[Γ(U.left, ⊤)⁄ℤ]) :=
      ⟨fun a b => Subtype.ext
        ((coe_exteriorPower_eq_zero_of_two_le _ (coordU_formallyEtale θ hθ U) (by omega) a).trans
          (coe_exteriorPower_eq_zero_of_two_le _ (coordU_formallyEtale θ hθ U) (by omega) b).symm)⟩
    addEquivOfSubsingleton _ _

theorem exterior_mul_eq_of_two_le {A : Type u} [CommRing A] (φ : ℤ[X] →+* A)
    (hφ : φ.FormallyEtale) {i j : ℕ} (h : 2 ≤ i + j) (x : ⋀[A]^(i + j) Ω[A⁄ℤ])
    (y : ⋀[A]^i Ω[A⁄ℤ]) (z : ⋀[A]^j Ω[A⁄ℤ]) :
    (x : ExteriorAlgebra A Ω[A⁄ℤ]) = y * z := by
  rw [coe_exteriorPower_eq_zero_of_two_le φ hφ h x]
  have hm : (y : ExteriorAlgebra A Ω[A⁄ℤ]) * z ∈ ⋀[A]^(i + j) Ω[A⁄ℤ] := by
    rw [ExteriorAlgebra.exteriorPower, pow_add]
    exact Submodule.mul_mem_mul y.2 z.2
  rw [exteriorPower_eq_bot_of_two_le φ hφ h] at hm
  exact ((Submodule.mem_bot _).1 hm).symm

theorem oneForm_mul_left {A : Type u} [CommRing A] (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale)
    (a b : TruncatedWittVector p 1 A) :
    (oneForm p φ hφ (a * b) : ExteriorAlgebra A Ω[A⁄ℤ]) =
      levelOneZero p A Ω[A⁄ℤ] a * oneForm p φ hφ b := by
  change ExteriorAlgebra.ι A ((kIso φ hφ).symm ((a * b).coeff 0)) =
    algebraMap A _ (a.coeff 0) * ExteriorAlgebra.ι A ((kIso φ hφ).symm (b.coeff 0))
  rw [coeff_zero_mul, ← smul_eq_mul, map_smul, map_smul, Algebra.smul_def]

theorem oneForm_mul_right {A : Type u} [CommRing A] (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale)
    (a b : TruncatedWittVector p 1 A) :
    (oneForm p φ hφ (a * b) : ExteriorAlgebra A Ω[A⁄ℤ]) =
      oneForm p φ hφ a * levelOneZero p A Ω[A⁄ℤ] b := by
  change ExteriorAlgebra.ι A ((kIso φ hφ).symm ((a * b).coeff 0)) =
    ExteriorAlgebra.ι A ((kIso φ hφ).symm (a.coeff 0)) * algebraMap A _ (b.coeff 0)
  rw [coeff_zero_mul, mul_comm, ← smul_eq_mul, map_smul, map_smul, Algebra.smul_def,
    Algebra.commutes]

theorem oneForm_of_coeff {A : Type u} [CommRing A] (φ : ℤ[X] →+* A) (hφ : φ.FormallyEtale)
    (x y : TruncatedWittVector p 1 A) (h : x.coeff 0 = kDer φ hφ (y.coeff 0)) :
    (oneForm p φ hφ x : ExteriorAlgebra A Ω[A⁄ℤ]) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D ℤ A (y.coeff 0)) := by
  rw [oneForm_coe, h, kDer, LinearEquiv.symm_apply_apply]

theorem coeff_dWHom_one (U : Y.Etale) [IsAffine U.left]
    (a : TruncatedWittVector p 1 Γ(U.left, ⊤)) :
    (dWHom p θ hθ pY hpY 1 U a).coeff 0 =
      kDer (coordU θ U) (coordU_formallyEtale θ hθ U) (a.coeff 0) := by
  rw [coeff_zero_eq_tgh_one, tgh_dWHom p θ hθ pY hpY (by omega), pow_zero, one_mul, der_affine,
    coeff_zero_eq_tgh_one]
  rfl

theorem dqLevelOne_wedge (i j : ℕ) (U : Y.Etale) [IsAffine U.left]
    (a : (dqObj p Y 1 i).obj.obj (op U)) (b : (dqObj p Y 1 j).obj.obj (op U)) :
    (dqLevelOne p θ hθ (i + j) U (dqWedge p Y 1 i j U a b) :
        ExteriorAlgebra Γ(U.left, ⊤) Ω[Γ(U.left, ⊤)⁄ℤ]) =
      dqLevelOne p θ hθ i U a * dqLevelOne p θ hθ j U b := by
  by_cases h : 2 ≤ i + j
  · exact exterior_mul_eq_of_two_le (coordU θ U) (coordU_formallyEtale θ hθ U) h _ _ _
  · rcases i with _ | _ | i <;> rcases j with _ | _ | j
    all_goals first
      | omega
      | exact levelOneZero_mul p Γ(U.left, ⊤) _ a b
      | exact oneForm_mul_left p (coordU θ U) (coordU_formallyEtale θ hθ U) a b
      | exact oneForm_mul_right p (coordU θ U) (coordU_formallyEtale θ hθ U) a b

theorem dqLevelOne_d (U : Y.Etale) [IsAffine U.left] (a : (dqObj p Y 1 0).obj.obj (op U)) :
    (dqLevelOne p θ hθ 1 U ((dqD p θ hθ pY hpY 1 0).hom.app (op U) a) :
        ExteriorAlgebra Γ(U.left, ⊤) Ω[Γ(U.left, ⊤)⁄ℤ]) =
      ExteriorAlgebra.ι _ (KaehlerDifferential.D ℤ _ (TruncatedWittVector.coeff 0
        (show TruncatedWittVector p 1 Γ(U.left, ⊤) from a))) :=
  oneForm_of_coeff p (coordU θ U) (coordU_formallyEtale θ hθ U) (dWHom p θ hθ pY hpY 1 U a) a
    (coeff_dWHom_one p θ hθ pY hpY U a)

end Complex

section AffineLine

open Polynomial

/-- The coordinate `ℤ[t] → ℚ[t] = Γ(𝔸¹_ℚ, 𝒪)`. -/
def coordQ : ℤ[X] →+* Γ(Spec (.of ℚ[X]), ⊤) :=
  (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom.comp (mapRingHom (Int.castRingHom ℚ))

theorem coordQ_formallyEtale : coordQ.FormallyEtale := by
  refine RingHom.FormallyEtale.comp ?_ (etale_formallyEtale (RingHom.Etale.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℚ[X])).inv)))
  let _ := Polynomial.algebra ℤ ℚ
  have := Polynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  have h := Algebra.FormallyEtale.of_isLocalization (Rₘ := ℚ[X])
    (Submonoid.map Polynomial.C (nonZeroDivisors ℤ))
  rw [← RingHom.formallyEtale_algebraMap] at h
  convert h
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [Polynomial.algebraMap_def]
  · rw [coe_mapRingHom, map_X, Polynomial.algebraMap_def, coe_mapRingHom, map_X]

/-- `1/3 ∈ Γ(𝔸¹_ℚ, 𝒪)`. -/
def thirdQ : Γ(Spec (.of ℚ[X]), ⊤) := (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom (C (1 / 3))

theorem three_mul_thirdQ : ((3 : ℕ) : Γ(Spec (.of ℚ[X]), ⊤)) * thirdQ = 1 := by
  rw [thirdQ, ← map_natCast (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom, ← map_mul, ← map_one
    (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom]
  congr 1
  rw [← C_eq_natCast, ← C_mul, ← C_1]
  norm_num

end AffineLine

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.KTheory
