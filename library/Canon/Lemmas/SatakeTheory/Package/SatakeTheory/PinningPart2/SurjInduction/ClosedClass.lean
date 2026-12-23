import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.ImageInjective
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateExtension
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Classes
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.ClosedPart
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.ClosedReach

/-!
# Lines of least degree along a closed immersion

Let `g : X ⟶ Y` be a closed immersion taking the part of dimension `m` into that of dimension `n`
and `M` a holonomic module living on that part. A line of classes of least degree `s` of `M` goes to
a line of least degree `s + n - m` of `g_* M`, which reaches what the first one does, and the
extensions of `g_* M` by `O_n` are those of `M` by `O_m` moved by `n - m`.

## Main results

* `SatakeTheory.exists_class_image_part`
* `SatakeTheory.subsingleton_ext_image_part`
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
  Opposite DerivedCategory DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake SatakeTheory.CupTransfer
  SatakePackage.SatakeTheory.CupTransfer SatakePackage.SatakeTheory.ClosedReach

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

section Restriction

/-- **Extension by zero restricts to a closed subset.** -/
theorem ClosedReach.exists_isClosedRestriction_extendByZero {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] {Z : Set X} (hZ : IsClosed Z) :
    ∃ τ : 𝟭 (SheafOfModules.{u} R) ⟶ extendByZero hZ.isLocallyClosed,
      IsClosedRestriction τ (fun K => ∀ (i : ℤ) (x : X), x ∉ Z →
        IsZero ((SheafOfModules.stalkAb R x).obj ((homologyFunctor _ i).obj K))) ∧
      ∀ M, (∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb R x).obj M)) → IsIso (τ.app M) := by
  let U : Opens X := ⟨Zᶜ, hZ.isOpen_compl⟩
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing U R)) :=
    HasDerivedCategory.standard _
  exact ⟨{ app := fun M => restrictToClosed M hZ
           naturality := fun _ _ f => restrictToClosed_naturality f hZ },
    ⟨fun A i x hx => isZero_stalkAb_homology_of_mem (U := U)
      (supportOutside_single_of_isZero_stalkAb fun x hx =>
        isZero_stalkAb_extendByZero hZ.isLocallyClosed A hx) i hx, fun A K hK =>
      bijective_map_restrictToClosed_comp hZ (U := U) rfl A
        (supportOutside_of_isZero_stalkAb_homology hK)⟩, fun M hM => isIso_restrictToClosed hZ hM⟩

/-- Extension by zero restricts to a closed subset of a scheme. -/
theorem ClosedReach.exists_isClosedRestriction_zeroExtension {X : Scheme.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] {Z : Set X} (hZ : IsClosed Z) :
    ∃ τ : 𝟭 (SheafOfModules.{u} R) ⟶ zeroExtension hZ.isLocallyClosed,
      IsClosedRestriction τ (fun K => ∀ (i : ℤ) (x : X), x ∉ Z →
        IsZero ((SheafOfModules.stalkAb R x).obj ((homologyFunctor _ i).obj K))) ∧
      ∀ M, (∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb R x).obj M)) → IsIso (τ.app M) :=
  exists_isClosedRestriction_extendByZero hZ

end Restriction

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [IsProper X.hom] [IsProper Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  {m n : ℕ} {Z : Set X.left}

section Parts

variable [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

omit [IsAlgClosed k] [IsProper X.hom] [IsProper Y.hom] in
/-- The image of a complex is supported on the image exactly when the complex is on `Z`. -/
theorem ClosedReach.supportedOn_image_iff (hZ : IsClosed Z)
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :
    supportedOn (g.left '' Z) ((pushforwardDModule g).mapDerivedCategory.obj K) ↔
      supportedOn Z K := by
  rw [CupTransfer.supportedOn_image_iff (g.left.isClosedEmbedding.isClosedMap _ hZ),
    Set.preimage_image_eq _ g.left.isClosedEmbedding.injective]

omit [CharZero k] [IsAlgClosed k] [IsProper X.hom] in
/-- A complex supported in the part of dimension `m` lives on it. -/
theorem ClosedReach.inPart_of_supportedOn (hZm : Z ⊆ dimensionLocus X m)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : supportedOn Z K) : InPart m K := fun i _ hq =>
  LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx => hK i x fun hxZ =>
    hq (dimensionLocus_unique hx (hZm hxZ))

omit [CharZero k] [IsAlgClosed k] [Smooth X.hom] [IsProper X.hom] in
/-- A module supported on `Z` in degree zero. -/
theorem ClosedReach.supportedOn_single_zero {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb _ x).obj M)) :
    supportedOn Z ((singleFunctor _ 0).obj M) := fun i x hx => by
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · exact (SheafOfModules.stalkAb _ x).map_isZero (isZero_of_isGE _ 0 i hi)
  · exact (hM x hx).of_iso
      ((SheafOfModules.stalkAb _ x).mapIso ((singleFunctorCompHomologyFunctorIso _ 0).app M))
  · exact (SheafOfModules.stalkAb _ x).map_isZero (isZero_of_isLE _ 0 i hi)

variable {τ : (pushforwardDModule g).mapDerivedCategory.obj (partTarget X m) ⟶ partTarget Y n}
  (hτ : ∀ K, holonomicComplexes X K → InPart m K → Function.Bijective
    fun y : K ⟶ partTarget X m => (pushforwardDModule g).mapDerivedCategory.map y ≫ τ)

include hτ in
/-- **The part of `O_n` on an image is the image of that of `O_m`.** -/
theorem ClosedReach.exists_parts_image (hZ : IsClosed Z) (hZm : Z ⊆ dimensionLocus X m) (e : ℤ) :
    ∃ (G : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
      (ε : G ⟶ (partTarget X m)⟦e⟧)
      (ε' : (pushforwardDModule g).mapDerivedCategory.obj G ⟶ (partTarget Y n)⟦e⟧),
      (holonomicComplexes X G ∧ InPart m G) ∧ IsPartIn (supportedOn Z) ε ∧
        IsPartIn (supportedOn (g.left '' Z)) ε' := by
  have hW := g.left.isClosedEmbedding.isClosedMap _ hZ
  obtain ⟨G, ε, hG, hs, hε, -⟩ := exists_supportedPart hZ (N := (partTarget X m)⟦e⟧)
    ((holonomicComplexes X).le_shift _ _
      (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X m _))
  obtain ⟨G₁, ε₁, hG₁, hs₁, hε₁, -⟩ := exists_supportedPart hW (N := (partTarget Y n)⟦e⟧)
    ((holonomicComplexes Y).le_shift _ _
      (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim Y n _))
  have hpart : IsPartIn (holonomicComplexes X ⊓ supportedOn Z) ε :=
    ⟨⟨hG, hs⟩, fun K hK => hε K hK.2⟩
  refine ⟨G, ε, _, ⟨hG, inPart_of_supportedOn hZm hs⟩, ⟨hs, hε⟩, IsPartIn.of_le
    (hpart.map (S' := holonomicComplexes Y ⊓ supportedOn (g.left '' Z))
      (pushforwardDModule g).mapDerivedCategory
      ⟨holonomicComplexes_map g hG, (supportedOn_image_iff g hZ G).2 hs⟩
      (fun K _ => bijective_mapDerivedCategory_pushforward (g := g) K G hG.1)
      (fun K hK => ?_)
      (bijective_map_shift_comp _ (P := holonomicComplexes X ⊓ supportedOn Z)
        (fun K a hK => ⟨(holonomicComplexes X).le_shift _ _ hK.1, supportedOn_shift hZ hK.2 a⟩)
        (fun K hK => hτ K hK.1 (inPart_of_supportedOn hZm hK.2)) e))
    inf_le_right ⟨hs₁, hε₁⟩ ⟨hG₁, hs₁⟩⟩
  obtain ⟨N, hN, ⟨i⟩⟩ := exists_iso_image (g := g) hK.1 fun j y hy =>
    hK.2 j y fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
  exact ⟨N, ⟨hN, (supportedOn_image_iff g hZ N).1 fun j y hy => (hK.2 j y hy).of_iso
    ((homologyFunctor _ j ⋙ SheafOfModules.stalkAb _ y).mapIso i)⟩, ⟨i.symm⟩⟩

end Parts

variable (hmn : dimensionLocus X m ≤ g.left ⁻¹ᵁ dimensionLocus Y n)
  (hm : dimensionLocus X m ≠ ⊥) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hM : IsHolonomicDModule M) (hZm : Z ⊆ dimensionLocus X m)
  (hsupp : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M))

include hmn hm hM hZm hsupp in
/-- **A spanning class of least degree of `M` gives one of `g_* M`, which reaches as it does.** -/
theorem exists_class_image_part (hZ : IsClosed Z) {s i : ℕ} (hsi : i + m = s + n)
    {v : Ext (structureModuleOfDim X m) M s} (hv : ∀ a, ∃ c : k, c • v = a)
    (hbelow : ∀ q < s, Subsingleton (Ext (structureModuleOfDim X m) M q))
    (hreach : Reaches hZ.isLocallyClosed v (structureModuleOfDim X m))
    (hlow : ∀ r < s, Subsingleton (Ext ((zeroExtension hZ.isLocallyClosed).obj
      (structureModuleOfDim X m)) (structureModuleOfDim X m) r)) :
    ∃ v' : Ext (structureModuleOfDim Y n) ((pushforwardDModule g).obj M) i,
      (∀ a, ∃ c : k, c • v' = a) ∧
      (∀ q < i, Subsingleton
        (Ext (structureModuleOfDim Y n) ((pushforwardDModule g).obj M) q)) ∧
      Reaches (g.left.isClosedEmbedding.isClosedMap _ hZ).isLocallyClosed v'
        (structureModuleOfDim Y n) := by
  let _ := fun W : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf W))
  obtain ⟨σ, hσ⟩ := exists_partClass.{u + 1} g hmn hm
  obtain ⟨τ, hτ⟩ := exists_partTrace g σ hσ
  have hW := g.left.isClosedEmbedding.isClosedMap _ hZ
  have hY : ∀ y, y ∉ g.left '' Z →
      IsZero ((SheafOfModules.stalkAb _ y).obj ((pushforwardDModule g).obj M)) := fun y =>
    CupTransfer.isZero_stalkAb_pushforward g (Z' := g.left '' Z)
      (fun x hx => ⟨x, hx, rfl⟩) hsupp hW
  obtain ⟨ε, hε, hε'⟩ := exists_isClosedRestriction_zeroExtension.{u + 1}
    (R := differentialOperatorSheaf X) hZ
  obtain ⟨η, hη, hη'⟩ := exists_isClosedRestriction_zeroExtension.{u + 1}
    (R := differentialOperatorSheaf Y) hW
  have := hε' M hsupp
  have := hη' _ hY
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  exact exists_class_image_of_parts
    (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).app M)
    (P := fun K => holonomicComplexes X K ∧ InPart m K) (fun K hK => hσ K hK.1.1.2 hK.2)
    (fun a => ⟨(holonomicComplexes X).le_shift a _ (holonomicComplexes_single hM),
      inPart_of_supportedOn hZm (supportedOn_shift hZ (supportedOn_single_zero hsupp) a)⟩)
    hε (fun _ n h => supportedOn_shift hZ h n) hη (fun _ n h => supportedOn_shift hW h n)
    (supportedOn_single_zero hsupp) (supportedOn_single_zero hY) (exists_parts_image g hτ hZ hZm)
    hsi hv hbelow hreach hlow

include hmn hm hM hZm hsupp in
/-- **The extensions of `g_* M` by `O_n` vanish where those of `M` by `O_m` do.** -/
theorem subsingleton_ext_image_part {q : ℕ}
    (h : ∀ l : ℕ, l + n = q + m → Subsingleton (Ext M (structureModuleOfDim X m) l)) :
    Subsingleton (Ext ((pushforwardDModule g).obj M) (structureModuleOfDim Y n) q) := by
  let _ := fun W : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf W))
  obtain ⟨σ, hσ⟩ := exists_partClass.{u + 1} g hmn hm
  obtain ⟨τ, hτ⟩ := exists_partTrace g σ hσ
  exact subsingleton_ext_image_of_parts
    (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).app M)
    (P := fun K => holonomicComplexes X K ∧ InPart m K)
    (fun a => ⟨(holonomicComplexes X).le_shift a _ (holonomicComplexes_single hM),
      inPart_of_supportedOn le_rfl (supportedOn_shift (Semipurity.isClosed_dimensionLocus m)
        (supportedOn_single_zero fun x hx => hsupp x fun h => hx (hZm h)) a)⟩)
    (fun K hK => hτ K hK.1 hK.2) h

end SatakePackage.SatakeTheory

end
