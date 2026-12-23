import Canon.RepresentationTheory.Smooth.AnalyticFamily
import Canon.RepresentationTheory.Smooth.AnalyticFamily.Sanity
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Fin

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace NT.Witnesses.RepresentationTheory.Smooth.AnalyticFamily

/-- The symmetric group `S₃`, with the discrete topology. -/
def S3 : Type := Equiv.Perm (Fin 3)

instance : Group S3 := inferInstanceAs (Group (Equiv.Perm (Fin 3)))

instance : Finite S3 := inferInstanceAs (Finite (Equiv.Perm (Fin 3)))

instance : TopologicalSpace S3 := ⊥

instance : DiscreteTopology S3 := ⟨rfl⟩

/-- `S₃` (discrete, finite) is in Casselman's regime: `{1}` is a compact open subgroup. -/
theorem compactOpenBasis_S3 : Subgroup.CompactOpenBasis S3 :=
  ⟨fun t => ⟨fun ht => ⟨⊥, ⟨isOpen_discrete _, (Set.toFinite _).isCompact⟩, by
      rw [Subgroup.coe_bot, Set.singleton_subset_iff]
      exact mem_of_mem_nhds ht⟩,
    fun ⟨K, ⟨hKo, _⟩, hKt⟩ => Filter.mem_of_superset (hKo.mem_nhds K.one_mem) hKt⟩⟩

/-- The affine line `𝔸¹_ℂ = Spec ℂ[t]`. -/
abbrev affineLine : AlgebraicGeometry.Scheme.{0} :=
  AlgebraicGeometry.Spec (CommRingCat.of (Polynomial ℂ))

/-- The structure sheaf `𝒪_X` of the affine line, as a sheaf of rings. -/
abbrev structureSheaf : Sheaf (Opens.grothendieckTopology affineLine) RingCat.{0} :=
  affineLine.ringCatSheaf

/-- The free sheaf of modules `𝒪_X^{⊕ 1}` on the affine line. -/
abbrev lineSheaf : SheafOfModules.{0} structureSheaf :=
  SheafOfModules.free (Fin 1)

/-- A free sheaf of modules of finite rank is of finite presentation (no relations). -/
theorem isFinitePresentation_free (I : Type) [Finite I] :
    (SheafOfModules.free (R := structureSheaf) I).IsFinitePresentation :=
  haveI : (SheafOfModules.free.generatingSections (R := structureSheaf) I).IsFiniteType :=
    ⟨inferInstanceAs (Finite I)⟩
  ⟨⟨(SheafOfModules.free.generatingSections I).localGeneratorsData.quasiCoherentData,
    ⟨fun _ => { isFiniteType_generators := ⟨inferInstanceAs (Finite I)⟩
                isFiniteType_relations := ⟨inferInstanceAs (Finite (ULift Empty))⟩ }⟩⟩⟩

/-- The free sheaf on no generators is zero. -/
theorem isZero_free_empty : IsZero (SheafOfModules.free (R := structureSheaf) (ULift Empty)) :=
  (IsZero.iff_id_eq_zero _).2 <| (SheafOfModules.freeHomEquiv _).injective <|
    funext fun j => j.down.elim

/-- A zero sheaf of modules on the affine line is of finite presentation. -/
theorem isFinitePresentation_of_isZero {M : SheafOfModules.{0} structureSheaf} (hM : IsZero M) :
    M.IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation structureSheaf).prop_of_iso
    (isZero_free_empty.iso hM) (isFinitePresentation_free _)

/-- `2` is a unit in every ring of sections of `𝒪_X` (a `ℂ`-algebra). -/
theorem isUnit_two_sections (U : (Opens affineLine)ᵒᵖ) : IsUnit (2 : structureSheaf.obj.obj U) := by
  let f : ℂ →+* affineLine.presheaf.obj U :=
    (affineLine.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom.comp
      ((AlgebraicGeometry.Scheme.ΓSpecIso _).inv.hom.comp Polynomial.C)
  have h := (IsUnit.mk0 (2 : ℂ) two_ne_zero).map f
  rw [map_ofNat] at h
  exact h

/-- Morphisms of `𝒪_X`-modules are `2`-torsion free: `φ + φ = 0` forces `φ = 0`. -/
theorem eq_zero_of_add_self {M N : SheafOfModules.{0} structureSheaf} (φ : M ⟶ N)
    (h : φ + φ = 0) : φ = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  have hx := congrArg (fun ψ : M ⟶ N => ψ.val.app U x) h
  simp only [SheafOfModules.add_val, PresheafOfModules.add_app] at hx
  obtain ⟨u, hu⟩ := isUnit_two_sections U
  have h0 : (0 : M ⟶ N).val.app U x = 0 := rfl
  rw [h0] at hx ⊢
  calc φ.val.app U x = ((↑u⁻¹ : structureSheaf.obj.obj U) * ↑u) • φ.val.app U x := by
        rw [Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : structureSheaf.obj.obj U) • (φ.val.app U x + φ.val.app U x) := by
        rw [mul_smul, hu, two_smul]
    _ = 0 := by rw [show φ.val.app U x + φ.val.app U x = 0 from hx, smul_zero]

/-- The sign character of `S₃` acting on `𝒪_X`: `π(g) = sgn(g) · 1`. -/
def signAction : S3 →* End lineSheaf :=
  (Units.coeHom (End lineSheaf)).comp
    ((Units.map (Int.castRingHom (End lineSheaf)).toMonoidHom).comp
      (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ))

/-- `π(g)` is the integer `sgn(g)` in `End 𝒪_X`. -/
theorem signAction_apply (g : S3) :
    signAction g = (((Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) g : ℤ) : End lineSheaf) :=
  rfl

/-- `V^K = V` when `K` lies in the kernel `A₃` of the sign. -/
theorem isIso_fixedSubsheaf_ι_signAction {K : Subgroup S3}
    (hK : ∀ k ∈ K, (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) k = 1) :
    IsIso (kernel.ι _ : SheafOfModules.fixedSubsheaf signAction K ⟶ lineSheaf) :=
  kernel.ι_of_zero (Pi.hom_ext _ _ fun k => by
    simp only [Pi.lift_π, zero_comp, End.asHom, signAction_apply, hK k k.2, Units.val_one,
      Int.cast_one, End.one_def, sub_self])

/-- `V^K = 0` when `K` contains an odd permutation (`2` is invertible on `𝒪_X`). -/
theorem isZero_fixedSubsheaf_signAction {K : Subgroup S3} {k : S3} (hk : k ∈ K)
    (hs : (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) k = -1) :
    IsZero (SheafOfModules.fixedSubsheaf signAction K) := by
  have hk1 : End.asHom (signAction k) = -𝟙 lineSheaf := by
    rw [signAction_apply, hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rfl
  have h := congrArg (· ≫ Pi.π _ (⟨k, hk⟩ : K)) (kernel.condition
    (Pi.lift fun k : K => End.asHom (signAction k) - 𝟙 lineSheaf))
  simp only [Category.assoc, Pi.lift_π, zero_comp, hk1, Preadditive.comp_sub,
    Preadditive.comp_neg, Category.comp_id] at h
  have key {A B : SheafOfModules.{0} structureSheaf} (f : A ⟶ B) (hf : -f - f = 0) :
      f + f = 0 := by
    rw [← neg_eq_zero, neg_add']
    exact hf
  have hz : IsZero (kernel (Pi.lift fun k : K => End.asHom (signAction k) - 𝟙 lineSheaf)) :=
    IsZero.of_mono_eq_zero _ (eq_zero_of_add_self _ (key _ h))
  exact hz

/-- The constant family `𝒪_X` over the affine line `X = Spec ℂ[t]` of the sign character of
`S₃` (discrete): `π(g) = sgn(g)`, `V^K = V` for `K ≤ A₃` and `V^K = 0` otherwise. -/
def signFamilyS3 : SheafOfModules.HolomorphicAdmissibleSheaf structureSheaf S3 where
  sheaf := lineSheaf
  act := signAction
  compactOpenBasis := compactOpenBasis_S3
  locallyFixed U _ _ hx := ⟨U, le_rfl, hx, ⊥, (Set.toFinite _).isCompact, isOpen_discrete _,
    fun k hk => by rw [Subgroup.mem_bot] at hk; subst hk; rw [map_one]; rfl⟩
  isFinitePresentation K _ _ := by
    by_cases hK : ∀ k ∈ K, (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) k = 1
    · have := isIso_fixedSubsheaf_ι_signAction hK
      exact (SheafOfModules.isFinitePresentation structureSheaf).prop_of_iso
        (asIso (kernel.ι _)).symm (isFinitePresentation_free _)
    · push Not at hK
      obtain ⟨k, hk, hs⟩ := hK
      exact isFinitePresentation_of_isZero (isZero_fixedSubsheaf_signAction hk
        ((Int.units_eq_one_or _).resolve_left hs))

end NT.Witnesses.RepresentationTheory.Smooth.AnalyticFamily
