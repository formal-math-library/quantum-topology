import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.Fibre.CutClassAbstract
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutExt

/-!
# Cutting along an exact localisation

Let `G` be an exact endofunctor with a map `u : 𝟭 ⟶ G`, as inverting a function is. Objects killed
by `G` have no classes in the objects where `u` is invertible, so for the cut class with values in
the cokernel of `u` restriction to the cut is bijective as soon as the connecting class of the
source and its cut class are.

## Main results

* `LanglandsSatake.ext_eq_zero_of_isZero_obj`: no classes from killed to local objects.
* `LanglandsSatake.bijective_comp_cutClass`: restriction to the cut.
-/

universe w v u

open CategoryTheory Category Limits Abelian

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {M : Type u} [Category.{v} M] [Abelian M] [EnoughInjectives M] [HasExt.{w} M]
  {G : M ⥤ M} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (η : 𝟭 M ⟶ G)

/-- An object killed by `G` has no classes in one at which `η` is a monomorphism with a left
inverse. -/
theorem ext_eq_zero_of_isZero_obj {X Y : M} (hX : IsZero (G.obj X)) [IsSplitMono (η.app Y)]
    {n : ℕ} (x : Ext.{w} X Y n) : x = 0 := by
  have h := ExtExternal.mapExactFunctor_naturality η x
  rw [mapExactFunctor_id_of_enoughInjectives, hX.eq_zero_of_tgt (η.app X), Ext.mk₀_zero,
    Ext.zero_comp] at h
  rw [← Ext.comp_mk₀_id x, show 𝟙 Y = η.app Y ≫ retraction (η.app Y) from
      (IsSplitMono.id (η.app Y)).symm, ← Ext.mk₀_comp_mk₀]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm.trans
    ((congrArg (fun a => Ext.comp a _ (add_zero n)) h).trans (Ext.zero_comp _ _ _ _ (add_zero n)))

variable {P₁ P₂ C : M ⥤ M} [P₁.Additive] [P₂.Additive] [PreservesFiniteLimits P₁]
  [PreservesFiniteLimits P₂] [PreservesFiniteColimits P₁] [PreservesFiniteColimits P₂]
  {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 M} {z : ∀ K, i.app K ≫ p.app K = 0}
  (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π : P₁ ⟶ G) (q : G ⟶ C)
  {hz : ∀ K, η.app K ≫ q.app K = 0}

/-- **Restriction to a cut is bijective.** -/
theorem bijective_comp_cutClass {O K : M}
    (hO : (ShortComplex.mk (η.app O) (q.app O) (hz O)).ShortExact)
    (hK : (ShortComplex.mk (η.app K) (q.app K) (hz K)).ShortExact)
    (hC : IsZero (G.obj (C.obj O))) [IsSplitMono (η.app (G.obj K))]
    (hres : ∀ n, Function.Bijective fun x : Ext.{w} O K n =>
      hO.extClass.comp x (add_comm 1 n))
    (hcut : ∀ n, Function.Bijective fun f : Ext.{w} (C.obj O) (C.obj K) n =>
      ((cutClass hP π O).comp (Ext.mk₀ (q.app O)) (add_zero 1)).comp f (add_comm 1 n))
    (n : ℕ) : Function.Bijective fun x : Ext.{w} O K n =>
      x.comp ((cutClass hP π K).comp (Ext.mk₀ (q.app K)) (add_zero 1)) rfl := by
  have : (𝟭 M ⋙ G).Additive := inferInstanceAs G.Additive
  have : PreservesFiniteLimits (𝟭 M ⋙ G) := inferInstanceAs (PreservesFiniteLimits G)
  have : PreservesFiniteColimits (𝟭 M ⋙ G) := inferInstanceAs (PreservesFiniteColimits G)
  refine bijective_comp_cut_ext hO hK (cutClass hP π O) (cutClass hP π K) (fun n => (-1) ^ n)
    (fun n x => ⟨x.mapExactFunctor G, ?_, ?_⟩)
    (fun n => subsingleton_of_forall_eq 0 fun x => ext_eq_zero_of_isZero_obj η hC x) hres hcut n
  · have h := ExtExternal.mapExactFunctor_naturality η x
    rw [mapExactFunctor_id_of_enoughInjectives] at h
    exact h.symm
  · have h := cutClass_mapExactFunctor_comp hP π (𝟭 M) x
    rw [mapExactFunctor_id_of_enoughInjectives] at h
    change (cutClass hP π O).comp (x.mapExactFunctor G) _ =
      (-1 : ℤ) ^ n • x.comp (cutClass hP π K) rfl at h
    rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, h, smul_smul,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end SatakePackage.LanglandsSatake

end
