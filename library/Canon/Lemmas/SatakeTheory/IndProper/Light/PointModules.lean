import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplit
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# D-modules on the point

A sheaf of left D-modules on `Spec k` is the vector space of its global sections. The structure
module is projective with scalar endomorphisms and generates the bounded complexes with holonomic
cohomology.

## Main results

* `SatakeTheory.Point.exists_eq_smul_id_single`, `SatakeTheory.Point.subsingleton_hom_shift`: the maps
  from the structure module to its shifts.
* `SatakeTheory.Point.prop_of_bounded`: generation by the structure module.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakeTheory.Point

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k]

/-- The point, as a scheme over `k`. -/
abbrev point (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)

instance : Subsingleton (point k).left := inferInstanceAs (Subsingleton (PrimeSpectrum k))

instance : Nonempty (point k).left := inferInstanceAs (Nonempty (PrimeSpectrum k))

theorem eq_bot_or_eq_top (V : (point k).left.Opens) : V = ⊥ ∨ V = ⊤ := by
  by_cases h : ∃ x, x ∈ V
  · obtain ⟨x, hx⟩ := h
    exact .inr (eq_top_iff.2 fun y _ => Subsingleton.elim x y ▸ hx)
  · exact .inl (eq_bot_iff.2 fun x hx => (h ⟨x, hx⟩).elim)

theorem algebraMap_top_bijective : Function.Bijective (algebraMap k Γ((point k).left, ⊤)) := by
  have : IsIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (point k).hom.appLE ⊤ ⊤ (le_top.trans_eq (point k).hom.preimage_top.symm)) := by
    have h : (point k).hom.appLE ⊤ ⊤ (le_top.trans_eq (point k).hom.preimage_top.symm) = 𝟙 _ := by
      simp [Scheme.Hom.appLE]
      exact (Spec (CommRingCat.of k)).presheaf.map_id _
    rw [h, Category.comp_id]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (point k).hom.appLE ⊤ ⊤ (le_top.trans_eq (point k).hom.preimage_top.symm))

theorem algebraMap_surjective (V : (point k).left.Opens) :
    Function.Surjective (algebraMap k Γ((point k).left, V)) := by
  obtain rfl | rfl := eq_bot_or_eq_top V
  · exact fun s => ⟨0, Subsingleton.elim (α := Γ((point k).left, ⊥)) _ _⟩
  · exact algebraMap_top_bijective.2

/-- A differential operator on the point is a constant. -/
theorem exists_eq_algebraMap (V : (point k).left.Opens) (P : differentialOperatorsOn (point k) V) :
    ∃ c : k, P = algebraMap k _ c := by
  obtain ⟨c, hc⟩ := algebraMap_surjective V (P.1 ⟨V, le_rfl⟩ 1)
  refine ⟨c, Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)⟩
  obtain ⟨a, rfl⟩ := algebraMap_surjective W.1 s
  have h1 : P.1 W 1 = algebraMap k _ c := by
    rw [← map_one (restrictSections (point k) W.2), ← P.2.1 ⟨V, le_rfl⟩ W W.2 1, ← hc,
      AlgHom.commutes]
  change P.1 W (algebraMap k _ a) = c • algebraMap k _ a
  rw [Algebra.algebraMap_eq_smul_one a, map_smul, h1, Algebra.algebraMap_eq_smul_one c, smul_comm]

/-- A restriction map along an endomorphism of an open does nothing, whatever the scalar. -/
private theorem smul_map_self {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{u} R) {X : Cᵒᵖ} (f : X ⟶ X) (hf : f = 𝟙 X) (r : R.obj X)
    (m : M.obj X) : r • (show M.obj X from M.map f m) = r • m :=
  congrArg (r • ·)
    ((M.congr_map_apply hf m).trans (ConcreteCategory.congr_hom (M.presheaf.map_id X) m))

variable {M N : SheafOfModules.{u} (differentialOperatorSheaf (point k))}

theorem subsingleton_obj_bot (M : SheafOfModules.{u} (differentialOperatorSheaf (point k))) :
    Subsingleton (M.val.obj (op ⊥)) :=
  subsingleton_sections_of_le_bot M le_rfl

/-- A global section times a constant. -/
def scalarHom (M : SheafOfModules.{u} (differentialOperatorSheaf (point k))) (m : M.val.obj (op ⊤))
    (V : (point k).left.Opens) (c : k) : M.val.obj (op V) :=
  constantOperator (point k) (op V) c • M.val.map (homOfLE le_top).op m

theorem scalarHom_congr {m : M.val.obj (op ⊤)} {V : (point k).left.Opens} {c c' : k}
    (h : algebraMap k Γ((point k).left, V) c = algebraMap k _ c') :
    scalarHom M m V c = scalarHom M m V c' := by
  obtain rfl | rfl := eq_bot_or_eq_top V
  · exact (subsingleton_obj_bot M).elim _ _
  · rw [algebraMap_top_bijective.1 h]

/-- A function on an open of the point as a constant. -/
def coeff (V : (point k).left.Opens) : Γ((point k).left, V) → k :=
  Function.surjInv (algebraMap_surjective V)

theorem algebraMap_coeff (V : (point k).left.Opens) (s : Γ((point k).left, V)) :
    algebraMap k Γ((point k).left, V) (coeff V s) = s :=
  Function.surjInv_eq (algebraMap_surjective V) s

theorem scalarHom_add (m : M.val.obj (op ⊤)) (V : (point k).left.Opens) (c c' : k) :
    scalarHom M m V (c + c') = scalarHom M m V c + scalarHom M m V c' := by
  exact (congrArg (· • _) (map_add (constantOperator (point k) (op V)) c c')).trans
    (add_smul _ _ _)

theorem scalarHom_map (m : M.val.obj (op ⊤)) {V W : (point k).left.Opens} (h : V ≤ W) (c : k) :
    M.val.map (homOfLE h).op (scalarHom M m W c) = scalarHom M m V c := by
  refine (M.val.map_smul (homOfLE h).op _ _).trans ?_
  rw [map_constantOperator]
  exact congrArg _ ((M.val.map_comp_apply (homOfLE le_top).op (homOfLE h).op m).symm.trans
    (M.val.congr_map_apply (Subsingleton.elim _ _) m))

/-- The map out of the structure module given by a global section. -/
def homOfSection (m : M.val.obj (op ⊤)) : structureModule (point k) ⟶ M :=
  homOfApp (M := structureModule (point k)) (N := M)
    (fun V => AddMonoidHom.mk' (fun s : Γ((point k).left, V) => scalarHom M m V (coeff V s))
      fun s t => by
        refine (scalarHom_congr ?_).trans (scalarHom_add m V _ _)
        exact (algebraMap_coeff V _).trans ((congrArg₂ (· + ·) (algebraMap_coeff V s)
          (algebraMap_coeff V t)).symm.trans (map_add _ _ _).symm))
    (fun {W V} h (s : Γ((point k).left, W)) => by
      refine Eq.trans (scalarHom_congr ?_) (scalarHom_map m h (coeff W s)).symm
      exact (algebraMap_coeff V _).trans ((congrArg (restrictSections (point k) h)
        (algebraMap_coeff W s)).symm.trans (AlgHom.commutes _ _)))
    fun V P (s : Γ((point k).left, V)) => by
      obtain ⟨c, rfl⟩ := exists_eq_algebraMap V P
      change scalarHom M m V _ = constantOperator (point k) (op V) c • scalarHom M m V (coeff V s)
      refine (scalarHom_congr (c' := c * coeff V s) ?_).trans ?_
      · refine (algebraMap_coeff V _).trans ?_
        rw [map_mul, algebraMap_coeff, ← Algebra.smul_def]
        rfl
      · exact (congrArg (· • _) (map_mul (constantOperator (point k) (op V)) _ _)).trans
          (mul_smul _ _ _)

/-- The global section of a map out of the structure module. -/
def sectionOfHom (φ : structureModule (point k) ⟶ M) : M.val.obj (op ⊤) :=
  φ.val.app (op ⊤) (show Γ((point k).left, ⊤) from 1)

theorem sectionOfHom_homOfSection (m : M.val.obj (op ⊤)) : sectionOfHom (homOfSection m) = m := by
  change scalarHom M m ⊤ _ = m
  refine (scalarHom_congr (c' := 1) ?_).trans ?_
  · exact (algebraMap_coeff ⊤ _).trans (map_one _).symm
  · exact (smul_map_self M.val _ (Subsingleton.elim _ _) _ m).trans
      ((congrArg (· • m) (map_one (constantOperator (point k) (op ⊤)))).trans (one_smul _ m))

/-- Maps out of the structure module agree when their global sections do. -/
theorem hom_ext {φ ψ : structureModule (point k) ⟶ M} (h : sectionOfHom φ = sectionOfHom ψ) :
    φ = ψ := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun (s : Γ((point k).left, V.unop)) => ?_))
  obtain ⟨V, rfl⟩ : ∃ W, V = op W := ⟨V.unop, rfl⟩
  obtain ⟨c, rfl⟩ := algebraMap_surjective V s
  obtain rfl | rfl := eq_bot_or_eq_top V
  · exact (subsingleton_obj_bot M).elim _ _
  · have key : ∀ χ : structureModule (point k) ⟶ M,
        χ.val.app (op ⊤) (show Γ((point k).left, ⊤) from algebraMap k _ c) =
          constantOperator (point k) (op ⊤) c • sectionOfHom χ := fun χ =>
      (congrArg (χ.val.app (op ⊤)) (show (show Γ((point k).left, ⊤) from algebraMap k _ c) =
        (show Γ((point k).left, ⊤) from c • 1) from Algebra.algebraMap_eq_smul_one c)).trans
        (map_smul (χ.val.app (op ⊤)).hom (constantOperator (point k) (op ⊤) c) _)
    exact (key φ).trans ((congrArg _ h).trans (key ψ).symm)

/-- Maps out of the structure module are global sections. -/
def homEquiv (M : SheafOfModules.{u} (differentialOperatorSheaf (point k))) :
    (structureModule (point k) ⟶ M) ≃ M.val.obj (op ⊤) where
  toFun := sectionOfHom
  invFun := homOfSection
  left_inv _ := hom_ext (sectionOfHom_homOfSection _)
  right_inv := sectionOfHom_homOfSection

/-- An endomorphism of the structure module is a scalar. -/
theorem exists_eq_smul_id (φ : structureModule (point k) ⟶ structureModule (point k)) :
    ∃ c : k, φ = c • 𝟙 (structureModule (point k)) := by
  obtain ⟨c, hc⟩ := algebraMap_surjective ⊤ (sectionOfHom φ : Γ((point k).left, ⊤))
  exact ⟨c, hom_ext (hc.symm.trans (Algebra.algebraMap_eq_smul_one c))⟩

/-- An epimorphism is surjective on global sections. -/
theorem surjective_app_top (g : M ⟶ N) [Epi g] : Function.Surjective (g.val.app (op ⊤)) :=
  fun n => by
  have := AlgebraicGeometry.Scheme.Modules.epi_toSheaf_map (differentialOperatorSheaf (point k)) g
  have hs : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf _).map g) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  obtain ⟨V, ι, ⟨r, hr⟩, hV⟩ := Presheaf.imageSieve_mem
    (J := Opens.grothendieckTopology (point k).left) ((SheafOfModules.toSheaf _).map g).hom
    (U := op ⊤) n (Classical.arbitrary _) trivial
  obtain rfl : V = ⊤ := (eq_bot_or_eq_top V).resolve_left fun h =>
    (h ▸ hV : Classical.arbitrary _ ∈ (⊥ : (point k).left.Opens)).elim
  refine ⟨r, hr.trans ?_⟩
  rw [show ι.op = 𝟙 (op ⊤) from rfl]
  exact ConcreteCategory.congr_hom (((SheafOfModules.toSheaf _).obj N).obj.map_id (op ⊤)) n

/-- A module without global sections is zero. -/
theorem isZero_of_subsingleton (h : Subsingleton (M.val.obj (op ⊤))) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun s => ?_))
  obtain ⟨V, rfl⟩ : ∃ W, V = op W := ⟨V.unop, rfl⟩
  obtain rfl | rfl := eq_bot_or_eq_top V
  · exact (subsingleton_obj_bot M).elim _ _
  · exact h.elim _ _

/-- The map out of the structure module given by a non-zero section is a monomorphism. -/
theorem mono_homOfSection {m : M.val.obj (op ⊤)} (hm : m ≠ 0) : Mono (homOfSection m) := by
  refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  obtain ⟨V, rfl⟩ : ∃ W, V = op W := ⟨V.unop, rfl⟩
  obtain rfl | rfl := eq_bot_or_eq_top V
  · exact (subsingleton_obj_bot _).elim _ _
  · have h0 : scalarHom M m ⊤ (coeff ⊤ (g.val.app (op ⊤) z : Γ((point k).left, ⊤))) = 0 :=
      congrArg (fun f : Z ⟶ M => f.val.app (op ⊤) z) hg
    have h0' : constantOperator (point k) (op ⊤)
        (coeff ⊤ (g.val.app (op ⊤) z : Γ((point k).left, ⊤))) • m = 0 :=
      (smul_map_self M.val _ (Subsingleton.elim _ _) _ m).symm.trans h0
    have hc : coeff ⊤ (g.val.app (op ⊤) z : Γ((point k).left, ⊤)) = 0 := by
      by_contra hc
      refine hm ?_
      let c := constantOperator (point k) (op ⊤)
      have h1 := (congrArg (c (coeff ⊤ (g.val.app (op ⊤) z : Γ((point k).left, ⊤)))⁻¹ • ·) h0').trans
        (smul_zero _)
      refine (one_smul ((differentialOperatorSheaf (point k)).obj.obj (op ⊤)) m).symm.trans ?_
      rw [← map_one c, ← inv_mul_cancel₀ hc, map_mul]
      exact (mul_smul _ _ _).trans h1
    exact (algebraMap_coeff ⊤ _).symm.trans (by rw [hc, map_zero]; rfl)

instance : Projective (structureModule (point k)) where
  factors {E F} f e _ := by
    obtain ⟨m, hm⟩ := surjective_app_top e (sectionOfHom f)
    exact ⟨homOfSection m,
      hom_ext ((congrArg (e.val.app (op ⊤)) (sectionOfHom_homOfSection m)).trans hm)⟩

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (point k)))]

open DerivedCategory Pretriangulated

/-- The structure module in degree zero has no maps into its non-zero shifts. -/
theorem subsingleton_hom_shift {m : ℤ} (hm : m ≠ 0) :
    Subsingleton ((singleFunctor _ 0).obj (structureModule (point k)) ⟶
      ((singleFunctor _ 0).obj (structureModule (point k)))⟦m⟧) := by
  obtain hneg | hpos := lt_or_gt_of_ne hm
  · have :=
      (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf (point k)))).isGE_shift
      ((singleFunctor _ 0).obj (structureModule (point k))) 0 m (-m) (by omega)
    exact subsingleton_of_forall_eq 0 fun f =>
      TStructure.t.zero_of_isLE_of_isGE f 0 (-m) (by omega) inferInstance this
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = ((i + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
    let := HasExt.standard (SheafOfModules.{u} (differentialOperatorSheaf (point k)))
    have := Abelian.Ext.subsingleton_of_projective (structureModule (point k))
      (structureModule (point k)) i
    exact (Abelian.Ext.homEquiv (n := i + 1)).symm.injective.subsingleton

/-- The structure module in degree zero is not zero. -/
theorem id_single_ne_zero :
    𝟙 ((singleFunctor _ 0).obj (structureModule (point k))) ≠ 0 := fun h => by
  have h0 : 𝟙 (structureModule (point k)) = 0 :=
    (singleFunctor _ 0).map_injective
      (((singleFunctor _ 0).map_id _).trans (h.trans ((singleFunctor _ 0).map_zero _ _).symm))
  have h1 : (1 : Γ((point k).left, ⊤)) = 0 := congrArg sectionOfHom h0
  exact one_ne_zero (algebraMap_top_bijective.1 (by rw [map_one, map_zero, h1]) : (1 : k) = 0)

/-- An endomorphism of the structure module in degree zero is a scalar. -/
theorem exists_eq_smul_id_single
    (f : (singleFunctor _ 0).obj (structureModule (point k)) ⟶
      (singleFunctor _ 0).obj (structureModule (point k))) :
    ∃ c : k, f = c • 𝟙 ((singleFunctor _ 0).obj (structureModule (point k))) := by
  obtain ⟨g, rfl⟩ := (singleFunctor _ 0).map_surjective f
  obtain ⟨c, rfl⟩ := exists_eq_smul_id g
  exact ⟨c, ((singleFunctor _ 0).map_smul c (𝟙 (structureModule (point k)))).trans
    (congrArg (c • ·) ((singleFunctor _ 0).map_id _))⟩

variable (P : ObjectProperty
    (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (point k)))))
  [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  (hO : P ((singleFunctor _ 0).obj (structureModule (point k))))

include hO in
/-- A triangulated class containing the structure module contains every module with finitely
many generating global sections, in degree zero. -/
theorem prop_single_zero (n : ℕ) :
    ∀ M : SheafOfModules.{u} (differentialOperatorSheaf (point k)),
      (∃ f : Fin n → M.val.obj (op ⊤), Submodule.span
        ((differentialOperatorSheaf (point k)).obj.obj (op ⊤)) (Set.range f) = ⊤) →
      P ((singleFunctor _ 0).obj M) := by
  induction n with
  | zero =>
    rintro M ⟨f, hf⟩
    refine P.prop_of_isZero ((singleFunctor _ 0).map_isZero (isZero_of_subsingleton ?_))
    rw [Set.range_eq_empty, Submodule.span_empty] at hf
    exact (Submodule.subsingleton_iff _).1 (subsingleton_of_bot_eq_top hf)
  | succ n ih =>
    rintro M ⟨f, hf⟩
    let φ := homOfSection (f 0)
    let π := cokernel.π φ
    have hf0 : π.val.app (op ⊤) (f 0) = 0 := by
      rw [← sectionOfHom_homOfSection (f 0)]
      exact congrArg sectionOfHom (cokernel.condition φ)
    have hQ : P ((singleFunctor _ 0).obj (cokernel φ)) := by
      refine ih _ ⟨fun i => π.val.app (op ⊤) (f i.succ), eq_top_iff.2 ?_⟩
      rintro q -
      obtain ⟨x, rfl⟩ := surjective_app_top π q
      have hx : x ∈ Submodule.span ((differentialOperatorSheaf (point k)).obj.obj (op ⊤))
          (Set.range f) := hf.ge trivial
      have := Submodule.mem_map_of_mem (f := (π.val.app (op ⊤)).hom) hx
      rw [Submodule.map_span, ← Set.range_comp] at this
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨i, rfl⟩
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · change π.val.app (op ⊤) (f 0) ∈ _
        rw [hf0]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨j, rfl⟩
    by_cases h0 : f 0 = 0
    · have hφ : φ = 0 := hom_ext ((sectionOfHom_homOfSection _).trans h0)
      have : Mono π := Preadditive.mono_of_cancel_zero _ fun g hg => by
        obtain ⟨d, hd⟩ : ∃ d, π ≫ d = 𝟙 M :=
          ⟨cokernel.desc φ (𝟙 M) (by rw [hφ, zero_comp]), cokernel.π_desc _ _ _⟩
        rw [← Category.comp_id g, ← hd, ← Category.assoc, hg, zero_comp]
      have : IsIso π := isIso_of_mono_of_epi π
      exact P.prop_of_iso ((singleFunctor _ 0).mapIso (asIso π)).symm hQ
    · have := mono_homOfSection h0
      let S := ShortComplex.mk φ π (cokernel.condition φ)
      have hS : S.ShortExact := {
        exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel φ)
        mono_f := ‹_›
        epi_g := coequalizer.π_epi }
      exact P.ext_of_isTriangulatedClosed₂ _ hS.singleTriangle_distinguished hO hQ

/-- A holonomic D-module has finitely many generating global sections where only the whole space
is a neighbourhood of some point. -/
theorem exists_generators_top {X : Over (Spec (CommRingCat.of k))} (x : X.left)
    (hx : ∀ U : X.left.Opens, x ∈ U → U = ⊤)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCoherentDModule M) :
    ∃ (n : ℕ) (f : Fin n → M.val.obj (op ⊤)), Submodule.span
      ((differentialOperatorSheaf X).obj.obj (op ⊤)) (Set.range f) = ⊤ := by
  obtain ⟨U, hU, -, hfin⟩ := hM.2 x
  obtain rfl : U = ⊤ := hx U hU
  exact Submodule.fg_iff_exists_fin_generating_family.1 hfin.fg_top

include hO in
/-- A triangulated class containing the structure module contains every bounded complex with
holonomic cohomology. -/
theorem prop_of_bounded
    (X : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (point k)))) (a b : ℤ)
    [X.IsGE a] [X.IsLE b]
    (hX : ∀ i, IsHolonomicDModule ((homologyFunctor _ i).obj X)) : P X := by
  let S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (point k))) :=
    fun M => P ((singleFunctor _ 0).obj M)
  have : S.IsClosedUnderIsomorphisms :=
    ⟨fun e h => P.prop_of_iso ((singleFunctor _ 0).mapIso e) h⟩
  refine DerivedCategory.prop_of_homology_mem P S (fun n Y hY => ?_) X a b fun i _ _ => ?_
  · exact P.prop_of_iso (((singleFunctors _).shiftIso (-n) n 0 (by omega)).app Y)
      (P.le_shift (-n) _ hY)
  · obtain ⟨n, hf⟩ := exists_generators_top (Classical.arbitrary _)
      (fun U hU => (eq_bot_or_eq_top U).resolve_left fun h => (h ▸ hU :
        Classical.arbitrary _ ∈ (⊥ : (point k).left.Opens))) (hX i).1
    exact prop_single_zero P hO n _ hf

end SatakeTheory.Point
