import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# When the product of two extensions of sheaves of modules vanishes

Let `0 → N → D → O → 0` and `0 → Z → E → N → 0` be extensions whose product in `Ext²(O, Z)` is zero.
Then `E` maps to an injective module containing `Z` by a map that, modulo `Z`, comes from `D`. For
sheaves of modules with `D` the structure ring this bounds the difference of two sections of `E`
with the same operator: it is a difference of sections of `Z` on the two opens plus a value of the
operator.

* `CategoryTheory.Abelian.exists_of_extClass_comp_eq_zero`: the map.
* `LanglandsStatement.exists_eq_sub_add_smul`: the difference of two sections.
* `LanglandsStatement.existsUnique_restrictSection_eq`: gluing of sections of a sheaf of modules.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CategoryTheory.Abelian

/-- If the product of two extension classes vanishes, then the second extension maps to an injective
resolution of its kernel by a map that, modulo the kernel, comes from the middle of the first. -/
theorem exists_of_extClass_comp_eq_zero {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [HasExt C] {N D O E Z : C} {f : N ⟶ D} {e : D ⟶ O} {w : f ≫ e = 0} {i : Z ⟶ E} {p : E ⟶ N}
    {w' : i ≫ p = 0} (hA : (ShortComplex.mk f e w).ShortExact)
    (hS : (ShortComplex.mk i p w').ShortExact) (h0 : hA.extClass.comp hS.extClass rfl = 0) :
    ∃ (I Q : C) (ι : Z ⟶ I) (π : I ⟶ Q) (v : ι ≫ π = 0) (_ : (ShortComplex.mk ι π v).ShortExact)
      (φ : E ⟶ I) (q : D ⟶ Q), i ≫ φ = ι ∧ φ ≫ π = p ≫ f ≫ q := by
  obtain ⟨y0, hy0⟩ := Ext.contravariant_sequence_exact₁ hA Z hS.extClass rfl h0
  let ι := Injective.ι Z
  let SI : ShortComplex C := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hSI : SI.ShortExact := { exact := SI.exact_of_g_is_cokernel (cokernelIsCokernel ι) }
  have : Injective SI.X₂ := inferInstanceAs (Injective (Injective.under Z))
  obtain ⟨q0, hq0⟩ := Ext.covariant_sequence_exact₁ _ hSI y0 (Ext.eq_zero_of_injective _)
    (zero_add 1)
  obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective _ _).2 q0
  have : Mono i := hS.mono_f
  have : Epi p := hS.epi_g
  let φ₀ : E ⟶ Injective.under Z := Injective.factorThru ι i
  have hφ₀ : i ≫ φ₀ = ι := Injective.comp_factorThru ι i
  obtain ⟨ψ, hψ⟩ : ∃ ψ, p ≫ ψ = φ₀ ≫ SI.g := ⟨_, hS.exact.g_desc (φ₀ ≫ SI.g)
    (by rw [← Category.assoc]; exact (congrArg (· ≫ _) hφ₀).trans (cokernel.condition ι))⟩
  let F : ShortComplex.mk i p w' ⟶ SI :=
    { τ₁ := 𝟙 _, τ₂ := φ₀, τ₃ := ψ
      comm₁₂ := (Category.id_comp _).trans hφ₀.symm
      comm₂₃ := hψ.symm }
  have hnat : hS.extClass = (Ext.mk₀ ψ).comp hSI.extClass (zero_add 1) :=
    (Ext.comp_mk₀_id _).symm.trans (ShortComplex.ShortExact.extClass_naturality hS hSI F)
  have hzero : (Ext.mk₀ (ψ - f ≫ q)).comp hSI.extClass (zero_add 1) = 0 := by
    rw [sub_eq_add_neg, Ext.mk₀_add, Ext.add_comp, Ext.mk₀_neg, Ext.neg_comp]
    refine add_neg_eq_zero.2 (hnat.symm.trans (hy0.symm.trans ?_))
    rw [← hq0, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  obtain ⟨η₀, hη₀⟩ := Ext.covariant_sequence_exact₃ _ hSI _ (zero_add 1) hzero
  obtain ⟨η, rfl⟩ := (Ext.mk₀_bijective _ _).2 η₀
  rw [Ext.mk₀_comp_mk₀] at hη₀
  have hη : η ≫ SI.g = ψ - f ≫ q := (Ext.mk₀_bijective _ _).1 hη₀
  refine ⟨_, _, ι, cokernel.π ι, cokernel.condition ι, hSI, φ₀ - p ≫ η, q, ?_, ?_⟩
  · rw [Preadditive.comp_sub, hφ₀, reassoc_of% w', zero_comp, sub_zero]
  · have hη' : η ≫ cokernel.π ι = ψ - f ≫ q := hη
    have hψ' : p ≫ ψ = φ₀ ≫ cokernel.π ι := hψ
    rw [Preadditive.sub_comp, Category.assoc, hη', Preadditive.comp_sub, hψ', sub_sub_cancel]

end CategoryTheory.Abelian

namespace LanglandsStatement

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {Z E I Q : SheafOfModules.{u} R}

/-- An epimorphism of sheaves of modules is surjective on the sections over an open that is the
smallest neighbourhood of a point. -/
theorem surjective_app_of_minimal (π : I ⟶ Q) [Epi π] {U : Opens T} {x : T} (hx : x ∈ U)
    (hmin : ∀ V : Opens T, x ∈ V → U ≤ V) : Function.Surjective (π.val.app (op U)) := by
  intro s
  have := AlgebraicGeometry.Scheme.Modules.epi_toSheaf_map R π
  have hs : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf R).map π) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  obtain ⟨V, j, hV, hxV⟩ := Presheaf.imageSieve_mem (J := Opens.grothendieckTopology T)
    ((SheafOfModules.toSheaf R).map π).hom (U := op U) s x hx
  obtain rfl : V = U := le_antisymm j.le (hmin V hxV)
  obtain ⟨r, hr⟩ := hV
  exact ⟨r, hr.trans (restrictSection_self Q s)⟩

variable {ι : Z ⟶ I} {π : I ⟶ Q} {v : ι ≫ π = 0} {i : Z ⟶ E} {φ : E ⟶ I}
  {ψ : E ⟶ SheafOfModules.unit R} {q : SheafOfModules.unit R ⟶ Q}

theorem exists_app_eq_of_shortExact (hI : (ShortComplex.mk ι π v).ShortExact) {U : Opens T}
    {s : I.val.obj (op U)} (h : π.val.app (op U) s = 0) : ∃ a, ι.val.app (op U) a = s := by
  have hl := hI.exact.map_of_mono_of_preservesKernel
    (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op U)) hI.mono_f inferInstance
  rw [ShortComplex.moduleCat_exact_iff] at hl
  exact hl s h

/-- Near a point with a smallest neighbourhood the map to the resolution is, up to the kernel, the
action on one section. -/
theorem exists_eq_add_smul (hI : (ShortComplex.mk ι π v).ShortExact) (hφ : φ ≫ π = ψ ≫ q)
    {U : Opens T} (hU : Function.Surjective (π.val.app (op U))) (z : E.val.obj (op U)) :
    ∃ (a : Z.val.obj (op U)) (m : I.val.obj (op U)),
      φ.val.app (op U) z = ι.val.app (op U) a +
        (show R.obj.obj (op U) from ψ.val.app (op U) z) • m ∧
      π.val.app (op U) m = q.val.app (op U) (1 : R.obj.obj (op U)) := by
  obtain ⟨m, hm⟩ := hU (q.val.app (op U) (1 : R.obj.obj (op U)))
  obtain ⟨a, ha⟩ := exists_app_eq_of_shortExact hI (s := φ.val.app (op U) z -
    (show R.obj.obj (op U) from ψ.val.app (op U) z) • m) (by
      rw [map_sub, sub_eq_zero]
      refine (congrArg (fun t => t.val.app (op U) z) hφ).trans ?_
      refine Eq.trans ?_ ((π.val.app (op U)).hom.map_smul _ m).symm
      refine Eq.trans ?_ (congrArg ((show R.obj.obj (op U) from ψ.val.app (op U) z) • ·) hm.symm)
      refine Eq.trans ?_ ((q.val.app (op U)).hom.map_smul _ _)
      exact congrArg (q.val.app (op U))
        (mul_one (show R.obj.obj (op U) from ψ.val.app (op U) z)).symm)
  exact ⟨a, m, eq_add_of_sub_eq ha.symm, hm⟩

/-- The formula restricted to a smaller open. -/
theorem app_restrictSection_eq_add_smul {U W : Opens T} (h : W ≤ U) {z : E.val.obj (op U)}
    {a : Z.val.obj (op U)} {m : I.val.obj (op U)} {r : R.obj.obj (op U)}
    (e : φ.val.app (op U) z = ι.val.app (op U) a + r • m) :
    φ.val.app (op W) (restrictSection E h z) = ι.val.app (op W) (restrictSection Z h a) +
      (R.obj.map (homOfLE h).op r) • (show I.val.obj (op W) from restrictSection I h m) := by
  refine (restrictSection_app φ h z).symm.trans ((congrArg (restrictSection I h) e).trans ?_)
  refine ((restrictSection I h).map_add _ _).trans
    (congrArg₂ (· + ·) (restrictSection_app ι h a) ?_)
  exact PresheafOfModules.map_smul I.val (homOfLE h).op r m

/-- Two sections of the extension with the same operator that differ on a common smaller open by a
section `t` of the kernel: then `t` is a difference of sections of the kernel on the two opens plus
the operator applied to one. -/
theorem exists_eq_sub_add_smul (hI : (ShortComplex.mk ι π v).ShortExact) (hφ : φ ≫ π = ψ ≫ q)
    (hi : i ≫ φ = ι) {U V W : Opens T} (hU : W ≤ U) (hV : W ≤ V)
    (hsU : Function.Surjective (π.val.app (op U))) (hsV : Function.Surjective (π.val.app (op V)))
    (z : E.val.obj (op U)) (z' : E.val.obj (op V)) (t : Z.val.obj (op W))
    (ht : restrictSection E hU z = restrictSection E hV z' + i.val.app (op W) t)
    (r : R.obj.obj (op W)) (hr : ψ.val.app (op W) (restrictSection E hU z) = r)
    (hr' : ψ.val.app (op W) (restrictSection E hV z') = r) :
    ∃ (a : Z.val.obj (op U)) (b : Z.val.obj (op V)) (h : Z.val.obj (op W)),
      t = restrictSection Z hU a - restrictSection Z hV b + r • h := by
  obtain ⟨a, m, e, hm⟩ := exists_eq_add_smul hI hφ hsU z
  obtain ⟨b, n, e', hn⟩ := exists_eq_add_smul hI hφ hsV z'
  have e₁ := app_restrictSection_eq_add_smul hU e
  have e₂ := app_restrictSection_eq_add_smul hV e'
  have hrU : R.obj.map (homOfLE hU).op (show R.obj.obj (op U) from ψ.val.app (op U) z) = r :=
    (restrictSection_app ψ hU z).trans hr
  have hrV : R.obj.map (homOfLE hV).op (show R.obj.obj (op V) from ψ.val.app (op V) z') = r :=
    (restrictSection_app ψ hV z').trans hr'
  rw [hrU] at e₁
  rw [hrV] at e₂
  have hone : ∀ {U' : Opens T} (h' : W ≤ U') (l : I.val.obj (op U')),
      π.val.app (op U') l = q.val.app (op U') (1 : R.obj.obj (op U')) →
      π.val.app (op W) (restrictSection I h' l) = q.val.app (op W) (1 : R.obj.obj (op W)) :=
    fun h' l hl => (restrictSection_app π h' l).symm.trans ((congrArg _ hl).trans
      ((restrictSection_app q h' _).trans (congrArg _ (map_one (R.obj.map (homOfLE h').op).hom))))
  obtain ⟨h, hh⟩ := exists_app_eq_of_shortExact hI (U := W)
    (s := restrictSection I hU m - restrictSection I hV n) (by
      rw [map_sub, hone hU m hm, hone hV n hn, sub_self])
  refine ⟨a, b, h, ?_⟩
  have : Mono ι := hI.mono_f
  have hinj : Function.Injective (ι.val.app (op W)) := (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (Mono
      ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op W)).map ι)))
  refine hinj ?_
  have h₁ : ι.val.app (op W) t = φ.val.app (op W) (i.val.app (op W) t) :=
    (congrArg (fun j : Z ⟶ I => j.val.app (op W) t) hi).symm
  have h₂ : φ.val.app (op W) (restrictSection E hU z) =
      φ.val.app (op W) (restrictSection E hV z') + φ.val.app (op W) (i.val.app (op W) t) :=
    (congrArg _ ht).trans (map_add _ _ _)
  have h₃ : ι.val.app (op W) (restrictSection Z hU a - restrictSection Z hV b + r • h) =
      ι.val.app (op W) (restrictSection Z hU a) - ι.val.app (op W) (restrictSection Z hV b) +
        r • (restrictSection I hU m - restrictSection I hV n) := by
    rw [map_add, map_sub, map_smul, hh]
  rw [h₁, h₃]
  refine (eq_sub_of_add_eq' h₂.symm).trans ?_
  rw [e₁, e₂, smul_sub]
  abel

variable (E) in
/-- Sections on a cover that agree near each point of the overlaps glue to one section. -/
theorem existsUnique_restrictSection_eq {ι : Type u} {U : Opens T} {V : ι → Opens T}
    (hV : ∀ j, V j ≤ U) (hU : ∀ x ∈ U, ∃ j, x ∈ V j) (t : ∀ j, E.val.obj (op (V j)))
    (ht : ∀ j l, ∀ x ∈ V j ⊓ V l, ∃ (W : Opens T) (h : W ≤ V j) (h' : W ≤ V l), x ∈ W ∧
      restrictSection E h (t j) = restrictSection E h' (t l)) :
    ∃! s : E.val.obj (op U), ∀ j, restrictSection E (hV j) s = t j := by
  let F : TopCat.Sheaf AddCommGrpCat T := ⟨_, E.isSheaf⟩
  refine F.existsUnique_gluing' V U (fun j => homOfLE (hV j))
    (fun x hx => Opens.mem_iSup.2 (hU x hx)) t fun j l => ?_
  refine TopCat.Presheaf.IsSheaf.section_ext E.isSheaf fun x hx => ?_
  obtain ⟨W, h, h', hxW, e⟩ := ht j l x hx
  exact ⟨W, le_inf h h', hxW, (restrictSection_restrictSection E (le_inf h h') inf_le_left
    (t j)).trans (e.trans (restrictSection_restrictSection E (le_inf h h') inf_le_right
      (t l)).symm)⟩

end LanglandsStatement

end
