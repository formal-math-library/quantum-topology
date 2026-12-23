import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleRestriction
import Canon.Lemmas.SatakeCategory.DisjointSupports

/-!
# Self-extensions of simple D-modules

Let `W` be an open subset meeting every affine open in a quasi-compact set and `A` a simple
quasi-coherent D-module that does not vanish on `W`. A self-extension of `A` that splits over `W`
splits: the largest subsheaf that agrees over `W` with the lift is quasi-coherent and maps
isomorphically onto `A`. So an intermediate extension of a trivial connection on an orbit has no
non-trivial self-extension by equivariant modules, their restrictions to the orbit being trivial
connections; no direct image functor enters.

## Main results

* `ClassicalLanglands.injective_res_of_isSimple`: a simple D-module has no section supported off `W`.
* `ClassicalLanglands.exists_retraction_of_section_over`: the splitting.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace

namespace SatakePackage.SheafOfModules

open _root_.SheafOfModules

open SatakePackage

/-- A section of the epimorphism of a short exact sequence gives a retraction of its
monomorphism. -/
theorem exists_retraction_of_section {C : Type*} [Category C] [Preadditive C] [Balanced C]
    {S : ShortComplex C} (hS : S.ShortExact) {s : S.X₃ ⟶ S.X₂} (hs : s ≫ S.g = 𝟙 S.X₃) :
    ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  have := hS.mono_f
  obtain ⟨r, hr⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (𝟙 S.X₂ - S.g ≫ s) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self])
  refine ⟨r, (cancel_mono S.f).1 ?_⟩
  change r ≫ S.f = _ at hr
  rw [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, S.zero,
    zero_comp, sub_zero, Category.id_comp]

/-- `σ` is a section of `q` over `W`. -/
structure IsSectionOver {D : Type u} [Category.{u} D] {K : GrothendieckTopology D}
    {R : Sheaf K RingCat.{u}} {W : D}
    {A E : SheafOfModules.{u} R} (σ : A.over W ⟶ E.over W) (q : E ⟶ A) : Prop where
  comp_map : σ ≫ (overFunctor R W).map q = 𝟙 (A.over W)

theorem IsSectionOver.of_eq {D : Type u} [Category.{u} D] {K : GrothendieckTopology D}
    {R : Sheaf K RingCat.{u}} {W : D} {A E : SheafOfModules.{u} R} {σ : A.over W ⟶ E.over W}
    {q : E ⟶ A} {Z : SheafOfModules.{u} (R.over W)} {g : E.over W ⟶ Z} {e : A.over W ⟶ Z}
    (h : σ ≫ g = e) (hZ : Z = A.over W) {F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} (R.over W)}
    (hg : HEq g (F.map q)) (hF : F = overFunctor R W) (he : HEq e (𝟙 (A.over W))) :
    IsSectionOver σ q := by
  subst hF hZ
  cases hg
  cases he
  exact ⟨h⟩

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {W : Opens X} {A E : SheafOfModules.{u} R} {σ : A.over W ⟶ E.over W} {q : E ⟶ A}

theorem IsSectionOver.app_overApp (hσ : IsSectionOver σ q)
    {U : Opens X} (hU : U ≤ W) (x : A.val.obj (op U)) :
    q.val.app (op U) (overApp σ hU x) = x :=
  congr(($hσ.comp_map).val.app (op (Over.mk (homOfLE hU))) x)

/-- The extended range of a section over an open on which the sheaf does not vanish maps
non-trivially. -/
theorem extendRangeι_comp_ne_zero [Mono σ]
    (hσ : IsSectionOver σ q) (hA : ¬ IsZero (A.over W)) :
    extendRangeι σ ≫ q ≠ 0 := by
  intro h
  refine hA ((isZero_over_iff _).2 fun U hU => subsingleton_of_forall_eq 0 fun x => ?_)
  rw [← hσ.app_overApp hU x]
  have hx : overApp σ hU x ∈ (extendRangeSubmodule σ).obj (op U) :=
    ⟨A.val.map (homOfLE inf_le_left).op x, (overApp_map σ hU inf_le_right inf_le_left x).symm⟩
  exact congr(($h).val.app (op U) (⟨_, hx⟩ : (extendRangeSubmodule σ).obj (op U)))

/-- If sections are determined on `W`, the extended range of a section over `W` of the epimorphism
of a short exact sequence embeds into the quotient. -/
theorem mono_extendRangeι_comp [Mono σ]
    (hσ : IsSectionOver σ q)
    (hinj : ∀ V : Opens X, Function.Injective
      (A.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) {i : A ⟶ E} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) : Mono (extendRangeι σ ≫ q) := by
  have : Mono i := hS.mono_f
  refine Preadditive.mono_of_cancel_zero _ fun {P} g hg => ?_
  obtain ⟨(a : P ⟶ A), ha⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (g ≫ extendRangeι σ) (by
    rw [Category.assoc]
    exact hg)
  change a ≫ i = g ≫ extendRangeι σ at ha
  suffices a = 0 by
    rw [← cancel_mono (extendRangeι σ), ← ha, this, zero_comp, zero_comp]
  refine eq_zero_of_over_eq_zero hinj a ?_
  have hmono : Mono ((overFunctor R W).map i) := (overFunctor R W).map_mono i
  refine (cancel_mono ((overFunctor R W).map i)).1 ?_
  rw [zero_comp]
  change (overFunctor R W).map a ≫ (overFunctor R W).map i = 0
  rw [← Functor.map_comp, ha]
  ext ⟨T⟩ z
  have hT : T.left ≤ W := leOfHom T.hom
  obtain ⟨x, hx⟩ := (g.val.app (op T.left) z).2
  have hz : q.val.app (op T.left) ((extendRangeι σ).val.app (op T.left)
      (g.val.app (op T.left) z)) = 0 :=
    congr(($hg).val.app (op T.left) z)
  change (extendRangeι σ).val.app (op T.left) (g.val.app (op T.left) z) = 0
  set n := (extendRangeι σ).val.app (op T.left) (g.val.app (op T.left) z)
  have hn : n = overApp σ hT (A.val.map (homOfLE (le_inf le_rfl hT)).op x) := by
    rw [← overApp_map σ inf_le_right hT (le_inf le_rfl hT) x, hx]
    simp [n, ← PresheafOfModules.map_comp_apply, ← op_comp]
    rfl
  have hy : A.val.map (homOfLE (le_inf le_rfl hT)).op x = 0 :=
    (hσ.app_overApp hT _).symm.trans ((congrArg _ hn.symm).trans hz)
  exact hn.trans ((congrArg _ hy).trans (map_zero _))

end SatakePackage.SheafOfModules

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
  (hW : ∀ U : X.left.Opens, IsAffineOpen U → IsCompact ((U ⊓ W : X.left.Opens) : Set X.left))

include hW

/-- A simple D-module that does not vanish on `W` has no non-zero section vanishing on `W`. -/
theorem injective_res_of_isSimple {A : DModule X} [Simple A] (hA : ¬ IsZero (A.obj.over W))
    (V : X.left.Opens) :
    Function.Injective (A.obj.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) := by
  obtain ⟨K, hK⟩ : ∃ K : SheafOfModules.{u} (differentialOperatorSheaf X), IsZero K :=
    HasZeroObject.zero
  have hKW : IsZero (K.over W) := by
    refine (SheafOfModules.isZero_over_iff K).2 fun U _ => subsingleton_of_forall_eq 0 fun s => ?_
    exact congr(($((IsZero.iff_id_eq_zero K).1 hK)).val.app (op U) s)
  let s : K.over W ⟶ A.obj.over W := 0
  have : Mono s := ⟨fun g g' _ => hKW.eq_of_tgt g g'⟩
  let N : DModule X := ⟨_, isQuasicoherentDModule_extendRange hW s
    ((isQuasicoherentDModule X).prop_of_isZero hK) A.property⟩
  let ι : N ⟶ A := ObjectProperty.homMk (SheafOfModules.extendRangeι s)
  have : Mono ι := (ObjectProperty.ι _).mono_of_mono_map
    (inferInstanceAs (Mono (SheafOfModules.extendRangeι s)))
  have hmem : ∀ {U : X.left.Opens} (a : A.obj.val.obj (op U)),
      A.obj.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op a = 0 →
        a ∈ (SheafOfModules.extendRangeSubmodule s).obj (op U) := fun a ha =>
    ⟨0, (SheafOfModules.overApp_zero s _).trans ha.symm⟩
  by_cases h0 : ι = 0
  · rw [injective_iff_map_eq_zero]
    intro a ha
    exact congr(($h0).hom.val.app (op V) (⟨a, hmem a ha⟩ :
      (SheafOfModules.extendRangeSubmodule s).obj (op V)))
  · have : IsIso ι := isIso_of_mono_of_nonzero h0
    refine absurd ?_ hA
    refine (SheafOfModules.isZero_over_iff _).2 fun U hU => subsingleton_of_forall_eq 0 fun a => ?_
    have hsurj : (SheafOfModules.extendRangeι s).val.app (op U)
        ((inv ι).hom.val.app (op U) a) = a :=
      congr(($(IsIso.inv_hom_id ι)).hom.val.app (op U) a)
    rw [← hsurj]
    obtain ⟨x, hx⟩ := ((inv ι).hom.val.app (op U) a).2
    have hx0 : x = 0 :=
      ((SheafOfModules.isZero_over_iff K).1 hKW _ inf_le_right).elim _ _
    rw [hx0, SheafOfModules.overApp_zero] at hx
    have hinv : Function.Injective (A.obj.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op) := by
      intro b b' hb
      have e : ∀ c, A.obj.val.map (homOfLE (le_inf le_rfl hU : U ≤ U ⊓ W)).op
          (A.obj.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op c) = c := fun c =>
        ((PresheafOfModules.map_comp_apply A.obj.val (homOfLE (inf_le_left : U ⊓ W ≤ U)).op
          (homOfLE (le_inf le_rfl hU : U ≤ U ⊓ W)).op c).symm.trans
          (congrArg (fun f => A.obj.val.map f c) (Subsingleton.elim _ (𝟙 _)))).trans
            (ConcreteCategory.congr_hom (A.obj.val.map_id _) c)
      exact (e b).symm.trans ((congrArg _ hb).trans (e b'))
    exact hinv (hx.symm.trans (map_zero _).symm)

/-- A self-extension of a simple D-module that has a section over `W`, where the module does not
vanish, has a retraction. -/
theorem exists_retraction_of_section_over {A E : DModule X} [Simple A]
    (hA : ¬ IsZero (A.obj.over W)) {i : A.obj ⟶ E.obj} {q : E.obj ⟶ A.obj} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) {σ : A.obj.over W ⟶ E.obj.over W}
    (hσ : σ ≫ (SheafOfModules.overFunctor _ W).map q = 𝟙 (A.obj.over W)) :
    ∃ r : E.obj ⟶ A.obj, i ≫ r = 𝟙 A.obj := by
  have : Mono σ := mono_of_mono_fac hσ
  have hσ : SheafOfModules.IsSectionOver σ q :=
    .of_eq hσ rfl HEq.rfl rfl HEq.rfl
  have : Mono (SheafOfModules.extendRangeι σ ≫ q) :=
    SheafOfModules.mono_extendRangeι_comp hσ (injective_res_of_isSimple hW hA) hS
  let N : DModule X := ⟨_, isQuasicoherentDModule_extendRange hW σ A.property E.property⟩
  let τ : N ⟶ A := ObjectProperty.homMk (SheafOfModules.extendRangeι σ ≫ q)
  have : Mono τ := (ObjectProperty.ι _).mono_of_mono_map
    (inferInstanceAs (Mono (SheafOfModules.extendRangeι σ ≫ q)))
  have : IsIso τ := isIso_of_mono_of_nonzero fun h =>
    SheafOfModules.extendRangeι_comp_ne_zero hσ hA congr(($h).hom)
  exact SheafOfModules.exists_retraction_of_section hS
    (s := (inv τ).hom ≫ SheafOfModules.extendRangeι σ)
    ((Category.assoc _ _ _).trans congr(($(IsIso.inv_hom_id τ)).hom))

end SatakePackage.ClassicalLanglands
