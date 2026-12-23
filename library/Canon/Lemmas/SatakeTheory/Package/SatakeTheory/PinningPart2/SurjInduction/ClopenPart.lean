import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepLifts
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.ClosedProduct
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateExcision
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.ClosedClass
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.OrbitLineRestrict

/-!
# Lines of least degree of a module on an open-closed part

A closed immersion `e : X ⟶ Y` need not send the part of dimension `m` of `X` into one part of `Y`.
For a module supported on a closed `Z` of that part with image in the part of dimension `n`, one
restricts to the open-closed piece of the points of dimension `m` with image of dimension `n`:
classes, reaching and the extensions by `O_m` are unchanged, so the line of least degree of the
module still goes to one of its image.

## Main results

* `SatakeTheory.exists_class_image_of_subset`
* `SatakeTheory.subsingleton_ext_image_of_subset`
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
  DerivedGeometry ClassicalLanglands SatakePackage.ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

section OpenPiece

variable {k : Type u} [Field k] [CharZero k] {V X : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth X.hom] (j : V ⟶ X) [IsOpenImmersion j.left]

omit [CharZero k] [Smooth V.hom] [Smooth X.hom] in
/-- Reaching does not depend on how the support is written. -/
theorem Reaches.congr_support {S T : Set X.left} (h : S = T) {hS : IsLocallyClosed S}
    {hT : IsLocallyClosed T} {B M W : SheafOfModules.{u} (differentialOperatorSheaf X)} {p : ℕ}
    {v : Ext.{u} B M p} (hv : Reaches hS v W) : Reaches hT v W := by
  subst h
  exact hv

/-- A module supported in an open and closed piece is the image of its restriction. -/
theorem nonempty_pushforward_restrict_iso [IsClosedImmersion j.left]
    {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (e : X ⟶ Y) [IsClosedImmersion e.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : ∀ x, x ∉ Set.range j.left → IsZero ((SheafOfModules.stalkAb _ x).obj M)) :
    Nonempty ((pushforwardDModule (j ≫ e)).obj ((restrictDModules j).obj M) ≅
      (pushforwardDModule e).obj M) := by
  obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso j e
  let D' : X.left.Opens :=
    ⟨(Set.range j.left)ᶜ, j.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have := isIso_openDirectImageUnit_app (isIso_extendFromOpenUnit_of_isZeroOn
    (D := j.left.opensRange) (D' := D') (Opens.ext (Set.union_compl_self _)) (M := M)
    (LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx => hM x hx))
  exact ⟨(c.app _).symm ≪≫ (pushforwardDModule e).mapIso
    ((pushforwardDModuleOpenIso j).app _ ≪≫ (openDirectImageRestrictIso j).symm.app M ≪≫
      (asIso ((openDirectImageUnit j.left.opensRange).app M)).symm)⟩

end OpenPiece

/-- Restriction to an open piece of a proper smooth scheme keeps holonomic modules holonomic. -/
theorem isHolonomicDModule_restrictDModules_of_isProper {k : Type u} [Field k] [CharZero k]
    {V X : Over (Spec (CommRingCat.of k))} [Smooth V.hom] [Smooth X.hom] [IsProper V.hom]
    [IsProper X.hom] (j : V ⟶ X) [IsOpenImmersion j.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) :
    IsHolonomicDModule ((restrictDModules j).obj M) := by
  let V' : SmoothVariety k := ⟨V, ‹_›, inferInstance, inferInstance⟩
  let X' : SmoothVariety k := ⟨X, ‹_›, inferInstance, inferInstance⟩
  let j' : V' ⟶ X' := ObjectProperty.homMk j
  have : IsOpenImmersion j'.hom.left := ‹IsOpenImmersion j.left›
  exact isHolonomicDModule_restrictDModules_hom j' hM

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [IsProper X.hom] [IsProper Y.hom] (e : X ⟶ Y) [IsClosedImmersion e.left]
  {m n : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
  {Z : Set X.left} (hne : Z.Nonempty) (hZm : Z ⊆ dimensionLocus X m)
  (hZn : e.left '' Z ⊆ dimensionLocus Y n)
  (hsupp : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M))

omit [CharZero k] [IsAlgClosed k] [IsProper Y.hom] [IsClosedImmersion e.left] in
/-- The points of dimension `m` with image of dimension `n`, as an open and closed subscheme. -/
theorem exists_clopenPiece (m n : ℕ) :
    ∃ (V : Over (Spec (CommRingCat.of k))) (j : V ⟶ X) (_ : Smooth V.hom) (_ : IsProper V.hom)
      (_ : IsOpenImmersion j.left) (_ : IsClosedImmersion j.left),
      Set.range j.left = (dimensionLocus X m : Set X.left) ∩
        e.left ⁻¹' (dimensionLocus Y n : Set Y.left) := by
  let W : X.left.Opens := dimensionLocus X m ⊓ e.left ⁻¹ᵁ dimensionLocus Y n
  have hW : IsClosed (W : Set X.left) := (Semipurity.isClosed_dimensionLocus m).inter
    ((Semipurity.isClosed_dimensionLocus n).preimage e.left.continuous)
  have : IsClosedImmersion W.ι := IsClosedImmersion.of_isPreimmersion _ (W.range_ι ▸ hW)
  exact ⟨Over.mk (W.ι ≫ X.hom), Over.homMk W.ι rfl, inferInstanceAs (Smooth (W.ι ≫ X.hom)),
    inferInstanceAs (IsProper (W.ι ≫ X.hom)), inferInstanceAs (IsOpenImmersion W.ι),
    inferInstanceAs (IsClosedImmersion W.ι), W.range_ι⟩

set_option maxHeartbeats 800000 in
-- each class of the restricted modules synthesises the structure of their categories
include hM hne hZm hZn hsupp in
/-- **A spanning class of least degree of `M` gives one of `e_* M`, which reaches as it does**,
when only the support of `M` is known to go to the part of dimension `n`. -/
theorem exists_class_image_of_subset (hZ : IsClosed Z) {s i : ℕ} (hsi : i + m = s + n)
    {v : Ext.{u} (structureModuleOfDim X m) M s} (hv : ∀ a, ∃ c : k, c • v = a)
    (hbelow : ∀ q < s, Subsingleton (Ext.{u} (structureModuleOfDim X m) M q))
    (hreach : Reaches hZ.isLocallyClosed v (structureModuleOfDim X m))
    (hlow : ∀ r < s, Subsingleton (Ext.{u} ((zeroExtension hZ.isLocallyClosed).obj
      (structureModuleOfDim X m)) (structureModuleOfDim X m) r)) :
    ∃ v' : Ext.{u} (structureModuleOfDim Y n) ((pushforwardDModule e).obj M) i,
      (∀ a, ∃ c : k, c • v' = a) ∧
      (∀ q < i, Subsingleton
        (Ext.{u} (structureModuleOfDim Y n) ((pushforwardDModule e).obj M) q)) ∧
      Reaches (e.left.isClosedEmbedding.isClosedMap _ hZ).isLocallyClosed v'
        (structureModuleOfDim Y n) := by
  obtain ⟨V, j, _, _, _, _, hrange⟩ := exists_clopenPiece e m n
  have hZj : Z ⊆ Set.range j.left := fun x hx => hrange ▸ ⟨hZm hx, hZn ⟨x, hx, rfl⟩⟩
  have hj : IsClosed (Set.range j.left) := j.left.isClosedEmbedding.isClosed_range
  have hVm : dimensionLocus V m = ⊤ := eq_top_iff.2 fun x _ =>
    preimage_dimensionLocus_le j m (hrange.subset ⟨x, rfl⟩).1
  have hmn : dimensionLocus V m ≤ (j ≫ e).left ⁻¹ᵁ dimensionLocus Y n := fun x _ =>
    (hrange.subset ⟨x, rfl⟩).2
  have hm0 : dimensionLocus V m ≠ ⊥ := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨z, rfl⟩ := hZj hx
    exact fun h => (h.le (preimage_dimensionLocus_le j m (hZm hx))).elim
  have : IsClosedImmersion (j ≫ e).left := inferInstanceAs (IsClosedImmersion (j.left ≫ e.left))
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (j ≫ e)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (j ≫ e)
  have := linear_restrictDModules j
  let Z' : Set V.left := j.left ⁻¹' Z
  have hZ' : IsClosed Z' := hZ.preimage j.left.continuous
  let R := restrictDModules j
  obtain ⟨eA⟩ := nonempty_restrict_structureModuleOfDim_iso_of_top j hVm
  have hsupp' : ∀ x, x ∉ Set.range j.left →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M) :=
    fun x hx => hsupp x fun h => hx (hZj h)
  -- the classes of the piece
  have hbij : ∀ q, Function.Bijective fun a : Ext.{u} (structureModuleOfDim X m) M q =>
      (Ext.mk₀ eA.inv).comp (a.mapExactFunctor R) (zero_add q) := fun q =>
    have h : Function.Bijective fun b : Ext.{u} (R.obj (structureModuleOfDim X m)) (R.obj M) q =>
        (Ext.mk₀ eA.inv).comp b (zero_add q) :=
      Function.bijective_iff_has_inverse.2 ⟨fun b => (Ext.mk₀ eA.hom).comp b (zero_add q),
        fun b => by simp, fun b => by simp⟩
    h.comp (bijective_mapExtAddHom_restrictDModules_of_isClosed_range j hj hsupp' _ q)
  obtain ⟨v', hv', hbelow', hreach'⟩ := exists_class_image_part (j ≫ e) hmn hm0
    (isHolonomicDModule_restrictDModules_of_isProper j hM)
    (Z := Z') (fun x hx => preimage_dimensionLocus_le j m (hZm hx))
    (fun x hx => isZero_stalkAb_restrictDModules j M (hsupp _ hx)) hZ' hsi
    (v := (Ext.mk₀ eA.inv).comp (v.mapExactFunctor R) (zero_add s))
    (fun a => by
      obtain ⟨a, rfl⟩ := (hbij s).2 a
      obtain ⟨c, rfl⟩ := hv a
      exact ⟨c, by simp [R, Functor.mapExactFunctor_smul]⟩)
    (fun q hq => (Equiv.ofBijective _ (hbij q)).subsingleton_congr.1 (hbelow q hq))
    (reaches_restrict j hZ.isLocallyClosed hZj eA eA hreach)
    (fun r hr => subsingleton_ext_restrict_of_iso j hZ.isLocallyClosed hZj eA eA (hlow r hr))
  -- back to the image of the module
  obtain ⟨φ⟩ := nonempty_pushforward_restrict_iso j e hsupp'
  have himage : (j ≫ e).left '' Z' = e.left '' Z := by
    rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.image_comp,
      Set.image_preimage_eq_of_subset hZj]
  refine ⟨v'.comp (Ext.mk₀ φ.hom) (add_zero i), fun a => ?_, fun q hq => ?_,
    Reaches.congr_support himage (Reaches.of_comp (f := φ.inv)
      (hZ := ((j ≫ e).left.isClosedEmbedding.isClosedMap _ hZ').isLocallyClosed) (by
        rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, φ.hom_inv_id, Ext.comp_mk₀_id]
        exact hreach'))⟩
  · obtain ⟨c, hc⟩ := hv' (a.comp (Ext.mk₀ φ.inv) (add_zero i))
    exact ⟨c, by rw [← Ext.smul_comp, hc]; simp⟩
  · have := hbelow' q hq
    exact subsingleton_of_forall_eq 0 fun a => by
      simpa using congrArg (fun z => Ext.comp z (Ext.mk₀ φ.hom) (add_zero q))
        (Subsingleton.elim (a.comp (Ext.mk₀ φ.inv) (add_zero q)) 0)

include hM hne hZm hZn hsupp in
/-- **The extensions of `e_* M` by `O_n` vanish where those of `M` by `O_m` do**, when only the
support of `M` is known to go to the part of dimension `n`. -/
theorem subsingleton_ext_image_of_subset {q : ℕ}
    (h : ∀ l : ℕ, l + n = q + m → Subsingleton (Ext.{u} M (structureModuleOfDim X m) l)) :
    Subsingleton (Ext.{u} ((pushforwardDModule e).obj M) (structureModuleOfDim Y n) q) := by
  obtain ⟨V, j, _, _, _, _, hrange⟩ := exists_clopenPiece e m n
  have hZj : Z ⊆ Set.range j.left := fun x hx => hrange ▸ ⟨hZm hx, hZn ⟨x, hx, rfl⟩⟩
  have hmn : dimensionLocus V m ≤ (j ≫ e).left ⁻¹ᵁ dimensionLocus Y n := fun x _ =>
    (hrange.subset ⟨x, rfl⟩).2
  have hm0 : dimensionLocus V m ≠ ⊥ := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨z, rfl⟩ := hZj hx
    exact fun h => (h.le (preimage_dimensionLocus_le j m (hZm hx))).elim
  have : IsClosedImmersion (j ≫ e).left := inferInstanceAs (IsClosedImmersion (j.left ≫ e.left))
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (j ≫ e)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (j ≫ e)
  obtain ⟨eA⟩ := nonempty_restrict_structureModuleOfDim_iso_of_top j
    (eq_top_iff.2 fun x _ => preimage_dimensionLocus_le j m (hrange.subset ⟨x, rfl⟩).1 :
      dimensionLocus V m = ⊤)
  have hsupp' : ∀ x, x ∉ Set.range j.left →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M) :=
    fun x hx => hsupp x fun h => hx (hZj h)
  have := subsingleton_ext_image_part (j ≫ e) hmn hm0
    (isHolonomicDModule_restrictDModules_of_isProper j hM)
    (Z := j.left ⁻¹' Z) (fun x hx => preimage_dimensionLocus_le j m (hZm hx))
    (fun x hx => isZero_stalkAb_restrictDModules j M (hsupp _ hx)) (q := q) fun l hl => by
      have := h l hl
      refine subsingleton_of_forall_eq 0 fun b => ?_
      obtain ⟨a, ha⟩ := (bijective_mapExtAddHom_restrictDModules j M hsupp'
        (structureModuleOfDim X m) l).2 (b.comp (Ext.mk₀ eA.inv) (add_zero l))
      rw [Subsingleton.elim a 0, map_zero] at ha
      simpa using congrArg (fun z => Ext.comp z (Ext.mk₀ eA.hom) (add_zero l)) ha.symm
  obtain ⟨φ⟩ := nonempty_pushforward_restrict_iso j e hsupp'
  exact subsingleton_of_forall_eq 0 fun a => by
    simpa using congrArg (fun z => (Ext.mk₀ φ.inv).comp z (zero_add q))
      (Subsingleton.elim ((Ext.mk₀ φ.hom).comp a (zero_add q)) 0)

end SatakePackage.SatakeTheory

end
