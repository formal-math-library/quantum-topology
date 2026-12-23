/-
Self-extensions of simple D-modules are seen on an open subset.
-/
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

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite TopologicalSpace

namespace ClassicalLanglands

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
  have : Mono i := hS.mono_f
  let ι := SheafOfModules.extendRangeι σ
  let t : SheafOfModules.extendRange σ ⟶ A.obj := ι ≫ q
  have hsec : ∀ {U : X.left.Opens} (hU : U ≤ W) (x : A.obj.val.obj (op U)),
      q.val.app (op U) (SheafOfModules.overApp σ hU x) = x := fun hU x =>
    congr(($hσ).val.app (op (Over.mk (homOfLE hU))) x)
  have ht0 : t ≠ 0 := by
    intro h
    refine hA ((SheafOfModules.isZero_over_iff _).2 fun U hU => subsingleton_of_forall_eq 0 fun x => ?_)
    rw [← hsec hU x]
    have hx : SheafOfModules.overApp σ hU x ∈
        (SheafOfModules.extendRangeSubmodule σ).obj (op U) :=
      ⟨A.obj.val.map (homOfLE inf_le_left).op x,
        (SheafOfModules.overApp_map σ hU inf_le_right inf_le_left x).symm⟩
    exact congr(($h).val.app (op U) (⟨_, hx⟩ :
      (SheafOfModules.extendRangeSubmodule σ).obj (op U)))
  have : Mono t := by
    refine Preadditive.mono_of_cancel_zero _ fun {P} g hg => ?_
    obtain ⟨(a : P ⟶ A.obj), ha⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (g ≫ ι) (by
      rw [Category.assoc]
      exact hg)
    change a ≫ i = g ≫ ι at ha
    suffices a = 0 by
      rw [← cancel_mono ι, ← ha, this, zero_comp, zero_comp]
    refine SheafOfModules.eq_zero_of_over_eq_zero (injective_res_of_isSimple hW hA) a ?_
    have hmono : Mono ((SheafOfModules.overFunctor _ W).map i) :=
      (SheafOfModules.overFunctor _ W).map_mono i
    refine (cancel_mono ((SheafOfModules.overFunctor _ W).map i)).1 ?_
    rw [zero_comp]
    change (SheafOfModules.overFunctor _ W).map a ≫ (SheafOfModules.overFunctor _ W).map i = 0
    rw [← Functor.map_comp, ha]
    ext ⟨T⟩ z
    have hT : T.left ≤ W := leOfHom T.hom
    obtain ⟨x, hx⟩ := (g.val.app (op T.left) z).2
    have hz : q.val.app (op T.left) (ι.val.app (op T.left) (g.val.app (op T.left) z)) = 0 :=
      congr(($hg).val.app (op T.left) z)
    change ι.val.app (op T.left) (g.val.app (op T.left) z) = 0
    set n := ι.val.app (op T.left) (g.val.app (op T.left) z)
    have hn : n = SheafOfModules.overApp σ hT
        (A.obj.val.map (homOfLE (le_inf le_rfl hT)).op x) := by
      rw [← SheafOfModules.overApp_map σ inf_le_right hT (le_inf le_rfl hT) x, hx]
      simp [n, ι, ← PresheafOfModules.map_comp_apply, ← op_comp]
      rfl
    have hy : A.obj.val.map (homOfLE (le_inf le_rfl hT)).op x = 0 :=
      (hsec hT _).symm.trans ((congrArg _ hn.symm).trans hz)
    exact hn.trans ((congrArg _ hy).trans (map_zero _))
  let N : DModule X := ⟨_, isQuasicoherentDModule_extendRange hW σ A.property E.property⟩
  let τ : N ⟶ A := ObjectProperty.homMk t
  have : Mono τ := (ObjectProperty.ι _).mono_of_mono_map (inferInstanceAs (Mono t))
  have : IsIso τ := isIso_of_mono_of_nonzero fun h => ht0 congr(($h).hom)
  have hs : ((inv τ).hom ≫ ι) ≫ q = 𝟙 A.obj := by
    rw [Category.assoc]
    exact congr(($(IsIso.inv_hom_id τ)).hom)
  obtain ⟨(r : E.obj ⟶ A.obj), hr⟩ :=
    KernelFork.IsLimit.lift' hS.fIsKernel (𝟙 E.obj - q ≫ (inv τ).hom ≫ ι) (by
      change (𝟙 E.obj - q ≫ (inv τ).hom ≫ ι) ≫ q = 0
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self])
  refine ⟨r, (cancel_mono i).1 ?_⟩
  change r ≫ i = _ at hr
  rw [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, w, zero_comp,
    sub_zero, Category.id_comp]

end ClassicalLanglands
