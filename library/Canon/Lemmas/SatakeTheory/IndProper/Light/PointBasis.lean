import Canon.Lemmas.SatakeTheory.IndProper.Light.PointModules

/-!
# Bases of D-modules on the point

A map of D-modules on the point is a linear map of global sections.  So a D-module with a basis of
global sections is a sum of copies of the structure sheaf.

## Main results

* `SatakeTheory.Point.exists_hom_app_top`: linear maps of sections are maps of modules.
* `SatakeTheory.Point.nonempty_isColimit_cofan`: a basis gives a sum.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace SatakeTheory.Point

variable {k : Type u} [Field k] {M N : SheafOfModules.{u} (differentialOperatorSheaf (point k))}

/-- **Maps of modules on the point** are linear maps of global sections. -/
theorem exists_hom_app_top (L : M.val.obj (op ⊤) →+ N.val.obj (op ⊤))
    (hL : ∀ (c : k) m, L (constantOperator (point k) (op ⊤) c • m) =
      constantOperator (point k) (op ⊤) c • L m) :
    ∃ g : M ⟶ N, ∀ m, g.val.app (op ⊤) m = L m := by
  have hid {M : SheafOfModules.{u} (differentialOperatorSheaf (point k))}
      (h : (⊤ : (point k).left.Opens) ≤ ⊤) (x : M.val.obj (op ⊤)) : resHom M h x = x :=
    ConcreteCategory.congr_hom (M.val.presheaf.map_id (op ⊤)) x
  have hs (V : (point k).left.Opens) : Function.Surjective (resHom M (le_top : V ≤ ⊤)) := by
    obtain rfl | rfl := eq_bot_or_eq_top V
    · exact fun s => ⟨0, (subsingleton_obj_bot M).elim _ _⟩
    · exact fun s => ⟨s, hid _ s⟩
  have hk (V : (point k).left.Opens) (x y : M.val.obj (op ⊤))
      (h : resHom M (le_top : V ≤ ⊤) x = resHom M le_top y) :
      resHom N (le_top : V ≤ ⊤) (L x) = resHom N le_top (L y) := by
    obtain rfl | rfl := eq_bot_or_eq_top V
    · exact (subsingleton_obj_bot N).elim _ _
    · rw [hid, hid] at h
      rw [h]
  let r (V : (point k).left.Opens) : M.val.obj (op V) → M.val.obj (op ⊤) :=
    Function.surjInv (hs V)
  have hr (V : (point k).left.Opens) (s) : resHom M (le_top : V ≤ ⊤) (r V s) = s :=
    Function.surjInv_eq (hs V) s
  have hc {M : SheafOfModules.{u} (differentialOperatorSheaf (point k))}
      (V : (point k).left.Opens) (c : k) (x : M.val.obj (op ⊤)) :
      resHom M (le_top : V ≤ ⊤) (constantOperator (point k) (op ⊤) c • x) =
        constantOperator (point k) (op V) c • resHom M (le_top : V ≤ ⊤) x :=
    (resHom_smul M le_top _ x).trans (congrArg (· • resHom M (le_top : V ≤ ⊤) x)
      (map_constantOperator (X := point k) (homOfLE le_top).op c))
  have h₁ (V : (point k).left.Opens) (s t : M.val.obj (op V)) :
      resHom N (le_top : V ≤ ⊤) (L (r V (s + t))) =
        resHom N (le_top : V ≤ ⊤) (L (r V s)) + resHom N (le_top : V ≤ ⊤) (L (r V t)) := by
    refine (hk V _ (r V s + r V t) ((hr V _).trans ?_)).trans ?_
    · exact ((map_add _ _ _).trans (congrArg₂ _ (hr V s) (hr V t))).symm
    · exact (congrArg _ (map_add L _ _)).trans (map_add _ _ _)
  refine ⟨homOfApp (fun V => AddMonoidHom.mk' (fun s => resHom N le_top (L (r V s))) (h₁ V))
    (fun {W V} h s => ?_) fun V P s => ?_, fun m => ?_⟩
  · exact (hk V _ (r W s) ((hr V _).trans ((congrArg (resHom M h) (hr W s)).symm.trans
      (resHom_resHom M h le_top _)))).trans (resHom_resHom N h le_top _).symm
  · obtain ⟨c, rfl⟩ := exists_eq_algebraMap V P
    change resHom N le_top (L (r V (constantOperator (point k) (op V) c • s))) =
      constantOperator (point k) (op V) c • resHom N le_top (L (r V s))
    refine (hk V _ (constantOperator (point k) (op ⊤) c • r V s) ?_).trans ?_
    · exact (hr V _).trans ((congrArg _ (hr V s)).symm.trans (hc V c _).symm)
    · exact (congrArg _ (hL c _)).trans (hc V c _)
  · exact (hk ⊤ _ m ((hr ⊤ m).trans (hid _ m).symm)).trans (hid _ _)

/-- Maps of modules on the point agree when they agree on global sections. -/
theorem hom_ext_app_top {f g : M ⟶ N} (h : ∀ m, f.val.app (op ⊤) m = g.val.app (op ⊤) m) :
    f = g := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun s => ?_))
  obtain ⟨V, rfl⟩ : ∃ W, V = op W := ⟨V.unop, rfl⟩
  obtain rfl | rfl := eq_bot_or_eq_top V
  · exact (subsingleton_obj_bot N).elim _ _
  · exact h s

/-- The global sections with given coordinates. -/
def combination (M : SheafOfModules.{u} (differentialOperatorSheaf (point k))) {J : Type*}
    (m : J → M.val.obj (op ⊤)) : (J →₀ k) →+ M.val.obj (op ⊤) :=
  Finsupp.liftAddHom fun j => ((smulAddHom ((differentialOperatorSheaf (point k)).obj.obj (op ⊤))
    (M.val.obj (op ⊤))).flip (m j)).comp (constantOperator (point k) (op ⊤)).toAddMonoidHom

theorem combination_single {J : Type*} (m : J → M.val.obj (op ⊤)) (j : J) (a : k) :
    combination M m (.single j a) = constantOperator (point k) (op ⊤) a • m j :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem combination_smul {J : Type*} (m : J → M.val.obj (op ⊤)) (a : k) (c : J →₀ k) :
    combination M m (a • c) = constantOperator (point k) (op ⊤) a • combination M m c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add f g hf hg => rw [smul_add, map_add, map_add, smul_add, hf, hg]
  | single j b => rw [Finsupp.smul_single, combination_single, combination_single, smul_eq_mul,
      map_mul, mul_smul]

theorem app_combination {J : Type*} (f : M ⟶ N) (m : J → M.val.obj (op ⊤)) (c : J →₀ k) :
    f.val.app (op ⊤) (combination M m c) =
      combination N (fun j => f.val.app (op ⊤) (m j)) c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single j b => rw [combination_single, combination_single, map_smul]

/-- **Modules with a basis** on the point are sums of copies of the structure sheaf. -/
theorem nonempty_isColimit_cofan {N : DModule (point k)} {J : Type*}
    (b : J → N.obj.val.obj (op ⊤)) (hb : ∀ m, ∃! c : J →₀ k,
      c.sum (fun j a => constantOperator (point k) (op ⊤) a • b j) = m) :
    Nonempty (IsColimit (Cofan.mk N fun j => (ObjectProperty.homMk (homOfSection (b j)) :
      DModule.structureSheaf (point k) ⟶ N))) := by
  let e := AddEquiv.ofBijective (combination N.obj b) ((Function.bijective_iff_existsUnique _).2 hb)
  have H (s : Cofan fun _ : J => DModule.structureSheaf (point k)) : ∃ g : N.obj ⟶ s.pt.obj,
      ∀ m, g.val.app (op ⊤) m =
        combination s.pt.obj (fun j => sectionOfHom (s.inj j).hom) (e.symm m) :=
    exists_hom_app_top ((combination s.pt.obj fun j => sectionOfHom (s.inj j).hom).comp
      e.symm.toAddMonoidHom) fun c m => by
        obtain ⟨x, rfl⟩ := e.surjective m
        have h : constantOperator (point k) (op ⊤) c • e x = e (c • x) :=
          (combination_smul b c x).symm
        rw [h]
        change combination _ _ (e.symm (e _)) = _ • combination _ _ (e.symm (e _))
        rw [e.symm_apply_apply, e.symm_apply_apply, combination_smul]
  choose g hg using H
  refine ⟨Cofan.IsColimit.mk _ (fun s => ObjectProperty.homMk (g s)) (fun s j => ?_)
    fun s f hf => ?_⟩
  · refine ObjectProperty.hom_ext _ (hom_ext ?_)
    have h : b j = e (.single j 1) := by
      refine Eq.trans ?_ (combination_single b j 1).symm
      rw [map_one, one_smul]
    refine (congrArg ((g s).val.app (op ⊤)) (sectionOfHom_homOfSection (b j))).trans
      ((hg s _).trans ?_)
    rw [h, e.symm_apply_apply, combination_single, map_one, one_smul]
  · refine ObjectProperty.hom_ext _ (hom_ext_app_top fun m => ?_)
    obtain ⟨x, rfl⟩ := e.surjective m
    refine (app_combination f.hom b x).trans (Eq.trans ?_ (hg s _).symm)
    rw [e.symm_apply_apply]
    refine congrArg (fun m => combination s.pt.obj m x) (funext fun j => ?_)
    rw [← hf j]
    exact congrArg (f.hom.val.app (op ⊤)) (sectionOfHom_homOfSection (b j)).symm

end SatakeTheory.Point
