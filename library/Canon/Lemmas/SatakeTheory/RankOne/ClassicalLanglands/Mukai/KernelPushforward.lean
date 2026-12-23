import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Supported
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.PushforwardSingle
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The derived direct image of a kernel with cohomology at one point

Let `p : Z ⟶ B` be a morphism to a separated scheme over `K` and `x` a rational point of `B`. A
quasi-coherent module on `Z` whose Čech complexes over the affine opens of `B` have cohomology in
degree `g` only, there the functions at `x`, has derived direct image the structure sheaf of the
point `x`, placed in degree `g`. For the Poincaré bundle this is the vanishing theorem of Mukai.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_derivedPushforward_iso_point`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w w' u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- A module with no sections over affine opens is zero. -/
theorem isZero_of_forall_subsingleton_affine {Y : Scheme.{u}} (M : Y.Modules)
    (h : ∀ W : Y.Opens, IsAffineOpen W → Subsingleton Γ(M, W)) : IsZero M := by
  have : IsIso (0 : M ⟶ M) := isIso_of_bijective_app_affine _ (fun W ↦ IsAffineOpen W)
    (fun y U hy ↦ by
      obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := U) hy
      exact ⟨V, hV, hyV, hVU⟩)
    fun W hW ↦
      have := h W hW
      ⟨fun a b _ ↦ Subsingleton.elim a b, fun z ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  exact IsZero.of_mono_zero M M

/-- Quasi-coherent modules whose sections over affine opens are zero except in one degree, where
they are the functions at a rational point, are zero and the structure sheaf of that point. -/
theorem isZero_and_nonempty_iso_point {B : Scheme.{u}} [B.IsSeparated]
    {H : ℕ → (qcProp B).FullSubcategory}
    {D : ℕ → ∀ {W : B.Opens}, IsAffineOpen W → ModuleCat.{u} Γ(B, W)}
    (i : ∀ (q : ℕ) {W : B.Opens} (hW : IsAffineOpen W),
      D q hW ≅ (openModuleSections W).obj (H q).obj) {K : CommRingCat.{u}} [Subsingleton (Spec K)]
    (s : B ⟶ Spec K) (e : Spec K ⟶ B) [IsClosedImmersion e] (he : e ≫ s = 𝟙 _) (z : Spec K) (g : ℕ)
    (hoff : ∀ (W : B.Opens) (hW : IsAffineOpen W) (q : ℕ), q ≠ g → IsZero (D q hW))
    (haway : ∀ (W : B.Opens) (hW : IsAffineOpen W), e.base z ∉ W → IsZero (D g hW))
    {W : B.Opens} (hW : IsAffineOpen W) (hWe : ⊤ ≤ e ⁻¹ᵁ W)
    (hat : Nonempty (D g hW ≅
      ModuleCat.of Γ(B, W) (Γ(B, W) ⧸ RingHom.ker (e.appLE W ⊤ hWe).hom))) :
    (∀ q, q ≠ g → IsZero (H q)) ∧ Nonempty (H g ≅ (qcPushforward e).obj
      ⟨SheafOfModules.unit (Spec K).ringCatSheaf, isQuasicoherent_unit (Spec K)⟩) := by
  have hsub (V : B.Opens) (hV : IsAffineOpen V) (q : ℕ) (h : IsZero (D q hV)) :
      Subsingleton Γ((H q).obj, V) :=
    ModuleCat.subsingleton_of_isZero (h.of_iso (i q hV).symm)
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [IsZero.iff_id_eq_zero]
    exact InducedCategory.hom_ext ((isZero_of_forall_subsingleton_affine _
      fun V hV ↦ hsub V hV q (hoff V hV q hq)).eq_of_src _ _)
  · obtain ⟨a⟩ := hat
    obtain ⟨j⟩ := nonempty_iso_pushforward_point (M := (H g).obj) (x := e.base z) hW
      (hWe (Set.mem_univ z)) s e he z rfl (fun V hV hxV ↦ hsub V hV g (haway V hV hxV)) hWe
      ((i g hW).symm ≪≫ a).toLinearEquiv
    exact ⟨(qcProp B).fullyFaithfulι.preimageIso j⟩

/-- The direct image of a module from a scheme and from one equal to it. -/
theorem nonempty_iso_qcPushforward_of_heq {B T T' : Scheme.{u}} (hT : T = T') {e : T ⟶ B}
    {e' : T' ⟶ B} (he : e ≍ e') [QuasiCompact e] [QuasiSeparated e] [QuasiCompact e']
    [QuasiSeparated e'] {M : (qcProp T).FullSubcategory} {M' : (qcProp T').FullSubcategory}
    (hM : M ≍ M') {D : Type*} [Category* D] (F : (qcProp B).FullSubcategory ⥤ D) {V : D}
    (h : Nonempty (V ≅ F.obj ((qcPushforward e).obj M))) :
    Nonempty (V ≅ F.obj ((qcPushforward e').obj M')) := by
  subst hT
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hM
  exact h

variable {Z B : Scheme.{u}} [B.IsSeparated] (p : Z ⟶ B) [QuasiCompact p] [QuasiSeparated p]
  {ι : Type} [LinearOrder ι] (U : ι → Z.Opens) [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  [Fintype ι] [HasDerivedCategory.{w} (qcProp Z).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp B).FullSubcategory]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : B.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ p ⁻¹ᵁ W))

/-- The Čech complex of `M` over the affine open `W` of the base. -/
abbrev cechOver (M : Z.Modules) {W : B.Opens} (hW : IsAffineOpen W) :
    CochainComplex (ModuleCat.{u} Γ(B, W)) ℕ :=
  FinsetComplex.complex (cechModuleSystem (overAffine p hW) (fun i ↦ (p ⁻¹ᵁ W).ι ⁻¹ᵁ U i)
    (M.restrict (p ⁻¹ᵁ W).ι))

/-- **The kernel is a skyscraper.** If over every affine open of the base the Čech complex has
homology only in degree `g`, zero off `x` and the functions at `x` near it, the derived direct
image is the structure sheaf of the point, in degree `g`. -/
theorem nonempty_derivedPushforward_iso_point (P : (qcProp Z).FullSubcategory) {K : CommRingCat.{u}}
    [Subsingleton (Spec K)] (s : B ⟶ Spec K) (e : Spec K ⟶ B) [IsClosedImmersion e]
    (he : e ≫ s = 𝟙 _) (z : Spec K) (g : ℕ)
    (hoff : ∀ (W : B.Opens) (hW : IsAffineOpen W) (q : ℕ), q ≠ g →
      IsZero ((cechOver p U P.obj hW).homology q))
    (haway : ∀ (W : B.Opens) (hW : IsAffineOpen W), e.base z ∉ W →
      IsZero ((cechOver p U P.obj hW).homology g))
    {W : B.Opens} (hW : IsAffineOpen W) (hWe : ⊤ ≤ e ⁻¹ᵁ W)
    (hat : Nonempty ((cechOver p U P.obj hW).homology g ≅
      ModuleCat.of Γ(B, W) (Γ(B, W) ⧸ RingHom.ker (e.appLE W ⊤ hWe).hom))) :
    Nonempty ((derivedPushforward p U hUf).obj ((DerivedCategory.singleFunctor _ 0).obj P) ≅
      (DerivedCategory.singleFunctor _ (g : ℤ)).obj ((qcPushforward e).obj
        ⟨SheafOfModules.unit (Spec K).ringCatSheaf, isQuasicoherent_unit (Spec K)⟩)) := by
  obtain ⟨h, ⟨i⟩⟩ := isZero_and_nonempty_iso_point
    (fun q _ hW => homologyDirectImageSectionsIso p U P hW q) s e he z g hoff haway hW hWe hat
  exact nonempty_derivedPushforward_single_iso p U hUf P g h i

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
