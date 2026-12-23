import Canon.Lemmas.ClassicalLanglands.DModule.InjectiveSections
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionKInjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamStalk
import Canon.Lemmas.LanglandsSatake.Kunneth.KilledSections
import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveKernels
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.AdaptedResolution

/-!
# Extensions from opens of a chart are adapted to homomorphisms out of the bimodule

Let `T` be a bimodule along `f : X ⟶ Y`, `D` an open of `X` and `M` a module whose injective
resolutions have exact sections over the parts in `D` of small opens. Suppose that every point of
`Y` has small neighbourhoods `V` with the same property of `D ⊓ f⁻¹V`, which lies in an open on
which `T` is presented by commuting sections `a`, locally regular on the right, each surjective
on the common kernel of those before it in the sections of `M` over `D ⊓ f⁻¹V`. Then the
extension of `M` from `D` has an injective resolution that `Hom(T, -)` keeps exact in positive
degrees. For a quasi-coherent D-module the sections are exact over affine opens.

## Main results

* `LanglandsSatake.hasAdaptedResolution_extendFromOpen`
* `LanglandsSatake.isAcyclicOver_of_isAffineOpen`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section

variable {X : TopCat.{u}} (D : Opens X) {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The extension from an open keeps injective objects. -/
theorem injective_extendFromOpen (I : SheafOfModules.{u} S) [Injective I] :
    Injective ((extendFromOpen D S).obj I) := by
  have : Injective ((restrictModules D S).obj I) :=
    (extendByZeroModulesAdjunction D S).map_injective I inferInstance
  exact Injective.of_iso ((restrictDirectImageIso D S).app I)
    ((restrictModulesAdjunction D S).map_injective _ this)

/-- The extension of a monomorphism is a monomorphism. -/
theorem mono_map_extendFromOpen {M M' : SheafOfModules.{u} S} (ε : M ⟶ M') [Mono ε] :
    Mono ((extendFromOpen D S).map ε) := by
  have : PreservesLimitsOfSize.{0, 0} (directImageModules D S) :=
    (restrictModulesAdjunction D _).rightAdjoint_preservesLimits
  rw [← NatIso.naturality_1 (restrictDirectImageIso D _) ε]
  infer_instance

/-- The extension of a complex is exact if its sections are exact on the parts in `D` of small
opens. -/
theorem exact_map_extendFromOpen (K : ShortComplex (SheafOfModules.{u} S))
    (h : ∀ (W : Opens X), ∀ x ∈ W, ∃ V ≤ W, x ∈ V ∧ ∀ s : K.X₂.val.obj (op (D ⊓ V)),
      K.g.val.app (op _) s = 0 → ∃ t, K.f.val.app (op _) t = s) :
    (K.map (extendFromOpen D S)).Exact := by
  refine exact_of_locally_exact _ fun W s hs x hx => ?_
  obtain ⟨V, hVW, hxV, hV⟩ := h W x hx
  obtain ⟨t, ht⟩ := hV (resHom K.X₂ (inf_le_inf_left D hVW) s)
    ((PresheafOfModules.naturality_apply K.g.val (homOfLE (inf_le_inf_left D hVW)).op s).trans
      ((congrArg _ hs).trans (map_zero _)))
  exact ⟨V, hVW, hxV, t, ht⟩

/-- Sections over an open are exact at a kernel. -/
theorem exists_app_eq_of_mono {M M₀ M₁ : SheafOfModules.{u} S} {ε : M ⟶ M₀} [Mono ε] {g : M₀ ⟶ M₁}
    {w : ε ≫ g = 0} (h : (ShortComplex.mk ε g w).Exact) {W : Opens X} {s : M₀.val.obj (op W)}
    (hs : g.val.app (op W) s = 0) : ∃ t, ε.val.app (op W) t = s :=
  (ShortComplex.ab_exact_iff _).1
    (h.map_of_mono_of_preservesKernel (sectionsAt W) ‹Mono ε› inferInstance) s hs

/-- The augmentation of an injective resolution is a monomorphism onto the first kernel. -/
theorem exists_augmentation {M : SheafOfModules.{u} S} (R : InjectiveResolution M) :
    ∃ (ε : M ⟶ R.cocomplex.X 0) (_ : Mono ε) (w : ε ≫ R.cocomplex.d 0 1 = 0),
      (ShortComplex.mk ε _ w).Exact :=
  ⟨R.ι.f 0, inferInstanceAs (Mono (R.ι.f 0)), R.ι_f_zero_comp_complex_d, R.exact₀⟩

/-- The sections over `W` of the injective resolutions of the module are exact in positive
degrees. -/
def IsAcyclicOver (M : SheafOfModules.{u} S) (W : Opens X) : Prop :=
  ∀ (R : InjectiveResolution M) (n : ℕ) (s : (R.cocomplex.X (n + 1)).val.obj (op W)),
    (R.cocomplex.d (n + 1) (n + 1 + 1)).val.app (op W) s = 0 →
      ∃ t, (R.cocomplex.d n (n + 1)).val.app (op W) t = s

/-- A cycle of killed sections of an injective resolution is the boundary of one, if the sections
of the resolution are exact and the family is surjective on the common kernels in the module. -/
theorem IsAcyclicOver.exists_killed {M : SheafOfModules.{u} S} {W : Opens X}
    (hM : IsAcyclicOver M W) (R : InjectiveResolution M) {d : ℕ} {U : Opens X} (hW : W ≤ U)
    {a : Fin d → S.obj.obj (op U)} (hc : ∀ i i', Commute (a i) (a i'))
    (hreg : IsLocallyRightRegular S a) (hsur : SurjectiveBelow (resElts S a hW) (M.val.obj (op W)))
    (n : ℕ) {s : (R.cocomplex.X (n + 1)).val.obj (op W)} (hs : s ∈ killedSections _ a hW)
    (hds : (R.cocomplex.d (n + 1) (n + 1 + 1)).val.app (op W) s = 0) :
    ∃ t ∈ killedSections (R.cocomplex.X n) a hW,
      (R.cocomplex.d n (n + 1)).val.app (op W) t = s := by
  obtain ⟨ε, _, w, hε⟩ := exists_augmentation R
  let δ : ∀ m, ↥((R.cocomplex.X m).val.obj (op W)) →ₗ[S.obj.obj (op W)]
      ↥((R.cocomplex.X (m + 1)).val.obj (op W)) := fun m =>
    ((R.cocomplex.d m (m + 1)).val.app (op W)).hom
  have hε₀ : ∀ x, δ 0 x = 0 ↔ x ∈ Set.range (ε.val.app (op W)).hom := fun x =>
    ⟨fun hx => exists_app_eq_of_mono hε hx, fun ⟨m, hm⟩ => hm ▸ congr(($w).val.app (op W) m)⟩
  obtain ⟨t, htk, htd⟩ := exists_killed_preimage (commute_resElts _ a hc hW)
    (ε.val.app (op W)).hom δ
    ((AddCommGrpCat.mono_iff_injective _).1 ((sectionsAt W).map_mono ε)) hε₀
    (fun m x => congr(($(R.cocomplex.d_comp_d m (m + 1) (m + 1 + 1))).val.app (op W) x))
    (hM R) hsur
    (fun m i x hx => exists_smul_eq_of_injective _ hc hreg (R.cocomplex.X m) i hW x hx)
    d le_rfl n s (fun l _ => (mem_killedSections _ hW).1 hs l) hds
  exact ⟨t, (mem_killedSections _ hW).2 fun l => htk l l.2, htd⟩

end

section

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

/-- If a homomorphism dies under a map of modules, so does the value at `e` of its restriction. -/
theorem app_evalExtended_eq_zero {U D : Opens X} (e : T.carrier.obj (op U))
    {N N' : SheafOfModules.{u} S} (g : N ⟶ N') {V V' : Opens Y} (h : V' ≤ V)
    (hV' : D ⊓ (Opens.map f).obj V' ≤ U) (φ : T.homSections ((extendFromOpen D S).obj N).val V)
    (hφ : ((T.sheafHom.map ((extendFromOpen D S).map g)).val.app (op V)).hom φ = 0) :
    (g.val.app (op (D ⊓ (Opens.map f).obj V'))).hom
      (evalExtended T e N hV' (T.homRestrict _ (homOfLE h) φ)) = 0 := by
  refine (evalExtended_map T e N hV' g (T.homRestrict _ (homOfLE h) φ)).symm.trans ?_
  refine (congrArg (evalExtended T e N' hV') ?_).trans (AddMonoidHom.map_zero _)
  exact (congrArg (T.homRestrict _ (homOfLE h)) hφ).trans (AddMonoidHom.map_zero _)

variable (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf) {D : Opens X}

include hT

/-- `Hom(T, -)` is exact at the extension of a complex whose killed sections are exact near every
point. -/
theorem exact_sheafHom_extendFromOpen (K : ShortComplex (SheafOfModules.{u} S))
    (h : ∀ (V : Opens Y), ∀ y ∈ V, ∃ V' ≤ V, y ∈ V' ∧ ∃ (d : ℕ) (U : Opens X)
      (e : T.carrier.obj (op U)) (a : Fin d → S.obj.obj (op U))
      (hU : D ⊓ (Opens.map f).obj V' ≤ U), IsPresentedBy (T.overInverseImage hT) e a ∧
        ∀ s ∈ killedSections K.X₂ a hU, K.g.val.app (op _) s = 0 →
          ∃ t ∈ killedSections K.X₁ a hU, K.f.val.app (op _) t = s) :
    ((K.map (extendFromOpen D S)).map T.sheafHom).Exact := by
  refine exact_of_locally_exact _ fun V φ hφ y hy => ?_
  obtain ⟨V', hV', hyV', d, U, e, a, hU, hP, hex⟩ := h V y hy
  obtain ⟨t, htk, htd⟩ := hex _ (evalExtended_mem T _ hU hT hP (T.homRestrict _ (homOfLE hV') φ))
    (app_evalExtended_eq_zero T e K.g hV' hU φ hφ)
  obtain ⟨ψ, rfl⟩ := exists_evalExtended_eq T _ hU hT hP htk
  refine ⟨V', hV', hyV', ψ, injective_evalExtended T _ hU hT hP ?_⟩
  exact (evalExtended_map T e _ hU K.f ψ).trans htd

/-- **Adapted extensions.** The extension from `D` has an injective resolution that `Hom(T, -)`
keeps exact in positive degrees. -/
theorem hasAdaptedResolution_extendFromOpen {M : SheafOfModules.{u} S}
    (hM : ∀ (W : Opens X), ∀ x ∈ W, ∃ V ≤ W, x ∈ V ∧ IsAcyclicOver M (D ⊓ V))
    (h : ∀ (V : Opens Y), ∀ y ∈ V, ∃ V' ≤ V, y ∈ V' ∧ IsAcyclicOver M (D ⊓ (Opens.map f).obj V') ∧
      ∃ (d : ℕ) (U : Opens X) (e : T.carrier.obj (op U)) (a : Fin d → S.obj.obj (op U))
        (hU : D ⊓ (Opens.map f).obj V' ≤ U), IsPresentedBy (T.overInverseImage hT) e a ∧
          (∀ i i', Commute (a i) (a i')) ∧ IsLocallyRightRegular S a ∧
          SurjectiveBelow (resElts S a hU) (M.val.obj (op (D ⊓ (Opens.map f).obj V')))) :
    HasAdaptedResolution T.sheafHom ((extendFromOpen D S).obj M) := by
  obtain ⟨I⟩ : Nonempty (InjectiveResolution M) :=
    have := SheafOfModules.isGrothendieckAbelian S
    ⟨InjectiveResolution.of M⟩
  obtain ⟨ε, _, w, hε⟩ := exists_augmentation I
  refine hasAdaptedResolution_obj _ _ I (fun n => injective_extendFromOpen D (I.cocomplex.X n)) w
    (mono_map_extendFromOpen D ε)
    (exact_map_extendFromOpen D _ fun W x hx => ⟨W, le_rfl, hx, fun s => exists_app_eq_of_mono hε⟩)
    (fun n => exact_map_extendFromOpen D _ fun W x hx => ?_)
    fun n => exact_sheafHom_extendFromOpen T hT _ fun V y hy => ?_
  · obtain ⟨V, hVW, hxV, hV⟩ := hM W x hx
    exact ⟨V, hVW, hxV, hV I n⟩
  · obtain ⟨V', hV', hyV', hac, d, U, e, a, hU, hP, hc, hreg, hsur⟩ := h V y hy
    exact ⟨V', hV', hyV', d, U, e, a, hU, hP, fun s => hac.exists_killed I hU hc hreg hsur n⟩

end

/-- Over an affine open the sections of an injective resolution of a quasi-coherent D-module are
exact in positive degrees. -/
theorem isAcyclicOver_of_isAffineOpen {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    {U : X.left.Opens} (hU : IsAffineOpen U) : IsAcyclicOver M U := fun R m s hs => by
  obtain ⟨ε, _, w, hε⟩ := exists_augmentation R
  exact exists_app_d_eq_of_injective hM R.cocomplex (fun j => R.injective j) ε w hε
    (fun j => R.exact_succ j) hU m s hs

end SatakePackage.LanglandsSatake

end
