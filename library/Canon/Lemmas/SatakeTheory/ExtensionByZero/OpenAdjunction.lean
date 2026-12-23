import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage
import Canon.Lemmas.LanglandsStatement.SupportedExtUniv
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

/-!
# Extension by zero from an open subset is left adjoint to restriction

The sections of a sheaf of modules supported in an open `U` are, over an open `W`, the sections over
`W ⊓ U` that vanish near the other points of `W`. Maps out of this sheaf are maps of the
restrictions to `U`, so it is the value of the left adjoint of the restriction functor.

## Main results

* `LanglandsStatement.range_restrictSection_supportedIn`: the sections, by their restriction to `U`.
* `LanglandsStatement.existsUnique_over_eq`: the universal property.
* `LanglandsStatement.isRightAdjoint_overFunctor`,
  `LanglandsStatement.exists_comp_leftAdjoint_iso`: the left adjoint of restriction.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {M N : SheafOfModules.{u} R} {U W : Opens X}

/-- A section supported in an open that vanishes on it is zero. -/
theorem eq_zero_of_restrictSection_eq_zero {s : N.val.obj (op W)}
    (hs : s ∈ (supportedInSubmodule N U).obj (op W))
    (h : restrictSection N (inf_le_left : W ⊓ U ≤ W) s = 0) : s = 0 := by
  refine section_eq_zero_of_locally N W s fun x hx => ?_
  by_cases hxU : x ∈ U
  · exact ⟨W ⊓ U, inf_le_left, ⟨hx, hxU⟩, h⟩
  · exact hs x hx hxU

/-- Sections supported in an open that agree on it are equal. -/
theorem eq_of_restrictSection_eq {s t : N.val.obj (op W)}
    (hs : s ∈ (supportedInSubmodule N U).obj (op W))
    (ht : t ∈ (supportedInSubmodule N U).obj (op W))
    (h : restrictSection N (inf_le_left : W ⊓ U ≤ W) s = restrictSection N inf_le_left t) :
    s = t :=
  sub_eq_zero.1 (eq_zero_of_restrictSection_eq_zero (sub_mem hs ht)
    ((map_sub _ s t).trans (sub_eq_zero.2 h)))

/-- Compatible sections over a cover of an open glue. -/
theorem exists_restrictSection_eq_of_cover {ι : Type u} (O : ι → Opens X) (hcov : W ≤ iSup O)
    (hO : ∀ i, O i ≤ W) (sf : ∀ i, N.val.obj (op (O i)))
    (hsf : ∀ i j, restrictSection N inf_le_left (sf i) =
      restrictSection N (inf_le_right : O i ⊓ O j ≤ O j) (sf j)) :
    ∃ s : N.val.obj (op W), ∀ i, restrictSection N (hO i) s = sf i := by
  have hN := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing N.val.presheaf).1 N.isSheaf
  obtain ⟨s, hs, -⟩ := hN O sf hsf
  exact ⟨restrictSection N hcov s, fun i => (restrictSection_restrictSection N _ _ _).trans (hs i)⟩

/-- A section over `W ⊓ U` that vanishes near the other points of `W` extends by zero. -/
theorem exists_mem_supportedIn_restrictSection_eq (t : N.val.obj (op (W ⊓ U)))
    (ht : ∀ x ∈ W, x ∉ U → ∃ (V : Opens X) (h : V ≤ W), x ∈ V ∧
      restrictSection N (inf_le_inf_right U h) t = 0) :
    ∃ s ∈ (supportedInSubmodule N U).obj (op W),
      restrictSection N (inf_le_left : W ⊓ U ≤ W) s = t := by
  choose V hV hxV hVt using ht
  let O : Option {x : X // x ∈ W ∧ x ∉ U} → Opens X :=
    fun i => i.elim (W ⊓ U) fun x => V x.1 x.2.1 x.2.2
  have hO : ∀ i, O i ≤ W := fun i => i.rec inf_le_left fun x => hV _ _ _
  let sf : ∀ i, N.val.obj (op (O i)) := fun i => i.rec t fun _ => 0
  have hz : ∀ x hx hxU, ∀ {V' : Opens X} (h : V' ≤ W ⊓ U), V' ≤ V x hx hxU →
      restrictSection N h t = 0 := fun x hx hxU V' h h' => by
    rw [← restrictSection_restrictSection N (le_inf h' (h.trans inf_le_right))
      (inf_le_inf_right U (hV x hx hxU)), hVt, map_zero]
  obtain ⟨s, hs⟩ := exists_restrictSection_eq_of_cover (N := N) O (fun x hx => by
    by_cases hxU : x ∈ U
    · exact Opens.mem_iSup.2 ⟨none, hx, hxU⟩
    · exact Opens.mem_iSup.2 ⟨some ⟨x, hx, hxU⟩, hxV x hx hxU⟩) hO sf fun i j => by
    rcases i with _ | x <;> rcases j with _ | y
    · rfl
    · exact (hz _ _ _ _ inf_le_right).trans (map_zero _).symm
    · exact (map_zero _).trans (hz _ _ _ _ inf_le_left).symm
    · exact (map_zero _).trans (map_zero _).symm
  exact ⟨s, fun x hx hxU => ⟨V x hx hxU, hV x hx hxU, hxV x hx hxU, hs (some ⟨x, hx, hxU⟩)⟩,
    hs none⟩

/-- The sections over `W` supported in `U` restrict to the sections over `W ⊓ U` that vanish near
the other points of `W`. -/
theorem range_restrictSection_supportedIn (N : SheafOfModules.{u} R) (U W : Opens X) :
    Set.range (fun s : (sectionsSupportedIn N U).val.obj (op W) =>
        restrictSection N (inf_le_left : W ⊓ U ≤ W) ((sectionsSupportedInι N U).val.app (op W) s)) =
      {t | ∀ x ∈ W, x ∉ U → ∃ (V : Opens X) (h : V ≤ W), x ∈ V ∧
        restrictSection N (inf_le_inf_right U h) t = 0} := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩ x hx hxU
    obtain ⟨V, hV, hxV, hsV⟩ := s.2 x hx hxU
    refine ⟨V, hV, hxV, (restrictSection_restrictSection N _ _ _).trans ?_⟩
    rw [← restrictSection_restrictSection N (inf_le_left : V ⊓ U ≤ V) hV]
    exact (congrArg _ hsV).trans (map_zero _)
  · intro ht
    obtain ⟨s, hs, hst⟩ := exists_mem_supportedIn_restrictSection_eq t ht
    exact ⟨⟨s, hs⟩, hst⟩

/-- The effect of a map of restrictions on the sections over an open inside `U`. -/
def restrictedApp (g : M.over U ⟶ N.over U) {V : Opens X} (h : V ≤ U) :
    M.val.obj (op V) →+ N.val.obj (op V) :=
  (g.val.app (op (Over.mk (homOfLE h)))).hom.toAddMonoidHom

theorem restrictSection_restrictedApp (g : M.over U ⟶ N.over U) {V V' : Opens X} (h : V ≤ U)
    (h' : V' ≤ V) (s : M.val.obj (op V)) :
    restrictSection N h' (restrictedApp g h s) =
      restrictedApp g (h'.trans h) (restrictSection M h' s) :=
  (PresheafOfModules.naturality_apply g.val
    (Over.homMk (homOfLE h') : Over.mk (homOfLE (h'.trans h)) ⟶ Over.mk (homOfLE h)).op s).symm

theorem restrictedApp_smul (g : M.over U ⟶ N.over U) {V : Opens X} (h : V ≤ U)
    (r : R.obj.obj (op V)) (s : M.val.obj (op V)) :
    restrictedApp g h (r • s) = r • restrictedApp g h s :=
  (g.val.app (op (Over.mk (homOfLE h)))).hom.map_smul r s

/-- A supported section has a unique supported image under a map of restrictions. -/
theorem existsUnique_restrictedApp_extension (g : M.over U ⟶ N.over U)
    (s : (supportedInSubmodule M U).obj (op W)) :
    ∃! t : N.val.obj (op W), t ∈ (supportedInSubmodule N U).obj (op W) ∧
      restrictSection N (inf_le_left : W ⊓ U ≤ W) t =
        restrictedApp g inf_le_right (restrictSection M inf_le_left s.1) := by
  obtain ⟨t, ht, hts⟩ := exists_mem_supportedIn_restrictSection_eq
    (restrictedApp g inf_le_right (restrictSection M (inf_le_left : W ⊓ U ≤ W) s.1))
    fun x hx hxU => by
    obtain ⟨V, hV, hxV, hsV⟩ := s.2 x hx hxU
    refine ⟨V, hV, hxV, (restrictSection_restrictedApp g _ _ _).trans ?_⟩
    have h0 : restrictSection M (inf_le_inf_right U hV) (restrictSection M inf_le_left s.1) =
        0 := by
      rw [restrictSection_restrictSection,
        ← restrictSection_restrictSection M (inf_le_left : V ⊓ U ≤ V) hV, hsV, map_zero]
    exact (congrArg _ h0).trans (map_zero _)
  exact ⟨t, ⟨ht, hts⟩, fun t' ht' => eq_of_restrictSection_eq ht'.1 ht (ht'.2.trans hts.symm)⟩

/-- The extension by zero of a map of restrictions. -/
def extendRestrictedHom (g : M.over U ⟶ N.over U) : sectionsSupportedIn M U ⟶ N :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun s => (existsUnique_restrictedApp_extension (W := W.unop) g s).choose
          map_zero' := ((existsUnique_restrictedApp_extension (W := W.unop) g 0).choose_spec.2 0
            ⟨zero_mem _, (map_zero _).trans
              ((congrArg _ (map_zero _)).trans (map_zero _)).symm⟩).symm
          map_add' := fun s t => by
            have hs := (existsUnique_restrictedApp_extension (W := W.unop) g s).choose_spec.1
            have ht := (existsUnique_restrictedApp_extension (W := W.unop) g t).choose_spec.1
            refine ((existsUnique_restrictedApp_extension (W := W.unop) g (s + t)).choose_spec.2 _
              ⟨add_mem hs.1 ht.1, ?_⟩).symm
            refine (map_add _ _ _).trans ((congrArg₂ (· + ·) hs.2 ht.2).trans ?_)
            exact ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm }
      naturality := fun W W' f => by
        ext s
        have hs := (existsUnique_restrictedApp_extension (W := W.unop) g s).choose_spec.1
        refine ((existsUnique_restrictedApp_extension (W := W'.unop) g
          ((sectionsSupportedIn M U).val.presheaf.map f s)).choose_spec.2
            (restrictSection N (leOfHom f.unop) _) ⟨(supportedInSubmodule N U).map f hs.1, ?_⟩).symm
        have h := congrArg (restrictSection N (inf_le_inf_right U (leOfHom f.unop))) hs.2
        rw [restrictSection_restrictSection, restrictSection_restrictedApp,
          restrictSection_restrictSection] at h
        refine (restrictSection_restrictSection N _ _ _).trans (h.trans (congrArg _ ?_))
        exact (restrictSection_restrictSection M _ _ _).symm }
    (fun W r s => by
      have hs := (existsUnique_restrictedApp_extension (W := W.unop) g s).choose_spec.1
      refine ((existsUnique_restrictedApp_extension (W := W.unop) g (r • s)).choose_spec.2 _
        ⟨Submodule.smul_mem _ r hs.1, ?_⟩).symm
      have h := PresheafOfModules.map_smul N.val
        (homOfLE (inf_le_left : W.unop ⊓ U ≤ W.unop)).op r
        (existsUnique_restrictedApp_extension (W := W.unop) g s).choose
      have h' := PresheafOfModules.map_smul M.val
        (homOfLE (inf_le_left : W.unop ⊓ U ≤ W.unop)).op r s.1
      exact h.trans ((congrArg _ hs.2).trans
        ((restrictedApp_smul g _ _ _).symm.trans (congrArg _ h'.symm))))⟩

/-- Over an open inside `U` the extension is the given map. -/
theorem extendRestrictedHom_apply_of_le (g : M.over U ⟶ N.over U) (h : W ≤ U)
    (s : (sectionsSupportedIn M U).val.obj (op W)) :
    (extendRestrictedHom g).val.app (op W) s = restrictedApp g h s.1 := by
  have e : restrictSection N (inf_le_left : W ⊓ U ≤ W)
      ((extendRestrictedHom g).val.app (op W) s) =
        restrictedApp g inf_le_right (restrictSection M inf_le_left s.1) :=
    (existsUnique_restrictedApp_extension (W := W) g s).choose_spec.1.2
  have e' := congrArg (restrictSection N (le_inf le_rfl h)) e
  rw [restrictSection_restrictedApp, restrictSection_restrictSection, restrictSection_self] at e'
  exact e'.trans (congrArg _ ((restrictSection_restrictSection M _ _ _).trans
    (restrictSection_self _ _)))

/-- Maps out of the extension by zero are maps of the restrictions to the open. -/
theorem existsUnique_over_eq (g : M.over U ⟶ N.over U) :
    ∃! f : sectionsSupportedIn M U ⟶ N,
      (overFunctor R U).map f = (overFunctor R U).map (sectionsSupportedInι M U) ≫ g := by
  refine ⟨extendRestrictedHom g, ?_, fun f hf => ?_⟩
  · apply SheafOfModules.hom_ext
    ext V s
    obtain ⟨V⟩ := V
    exact extendRestrictedHom_apply_of_le g (leOfHom V.hom) s
  · apply SheafOfModules.hom_ext
    ext W s
    obtain ⟨W⟩ := W
    refine (existsUnique_restrictedApp_extension (W := W) g s).choose_spec.2 _
      ⟨fun x hx hxU => ?_, ?_⟩
    · obtain ⟨V, hV, hxV, hsV⟩ := s.2 x hx hxU
      refine ⟨V, hV, hxV, (restrictSection_app f hV s).trans ?_⟩
      exact (congrArg _ (Subtype.ext hsV)).trans (map_zero (f.val.app (op V)).hom)
    · refine (restrictSection_app f (inf_le_left : W ⊓ U ≤ W) s).trans ?_
      exact ConcreteCategory.congr_hom (congrArg (fun f => f.val.app
        (op (Over.mk (homOfLE (inf_le_right : W ⊓ U ≤ U))))) hf)
          (restrictSection (sectionsSupportedIn M U) (inf_le_left : W ⊓ U ≤ W) s)

/-- Over an open inside `U` every section is supported in `U`. -/
theorem bijective_sectionsSupportedInι_app (M : SheafOfModules.{u} R) (h : W ≤ U) :
    Function.Bijective ((sectionsSupportedInι M U).val.app (op W)) :=
  ⟨Subtype.val_injective, fun s => ⟨⟨s, fun _ hx hxU => absurd (h hx) hxU⟩, rfl⟩⟩

/-- The sections supported in an open restrict to the restriction of the sheaf. -/
theorem isIso_overFunctor_map_sectionsSupportedInι (M : SheafOfModules.{u} R) (U : Opens X) :
    IsIso ((overFunctor R U).map (sectionsSupportedInι M U)) := by
  have : IsIso ((overFunctor R U).map (sectionsSupportedInι M U)).val := by
    have : ∀ V, IsIso (((overFunctor R U).map (sectionsSupportedInι M U)).val.app V) := fun V => by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact bijective_sectionsSupportedInι_app M (leOfHom V.unop.hom)
    exact (PresheafOfModules.isoMk
      (fun V => asIso (((overFunctor R U).map (sectionsSupportedInι M U)).val.app V))
      (fun _ _ g => ((overFunctor R U).map (sectionsSupportedInι M U)).val.naturality g)).isIso_hom
  have : IsIso ((SheafOfModules.forget _).map
    ((overFunctor R U).map (sectionsSupportedInι M U))) := this
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

/-- Restriction of sheaves of modules to an open has a left adjoint. -/
theorem isRightAdjoint_overFunctor (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (U : Opens X) : (overFunctor.{u} R U).IsRightAdjoint := by
  have h {C D : Type u} [SmallCategory C] [SmallCategory D] {F : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{u}}
    {S : Cᵒᵖ ⥤ RingCat.{u}} (φ : S ⟶ F.op ⋙ R) :
    (PresheafOfModules.pushforward.{u} φ).IsRightAdjoint := inferInstance
  let φ : R.over U ⟶ ((Over.forget U).sheafPushforwardContinuous RingCat.{u} _ _).obj R := 𝟙 _
  have : (PresheafOfModules.pushforward.{u} φ.hom).IsRightAdjoint := h (F := Over.forget U) (𝟙 _)
  exact inferInstanceAs (SheafOfModules.pushforward φ).IsRightAdjoint

variable {L : SheafOfModules.{u} (R.over U) ⥤ SheafOfModules.{u} R} (adj : L ⊣ overFunctor R U)

/-- The sections supported in an open are the value of the left adjoint of restriction. -/
theorem exists_leftAdjoint_obj_iso (M : SheafOfModules.{u} R) :
    ∃ e : L.obj (M.over U) ≅ sectionsSupportedIn M U,
      e.hom ≫ sectionsSupportedInι M U = adj.counit.app M := by
  have := isIso_overFunctor_map_sectionsSupportedInι M U
  let i := (overFunctor R U).map (sectionsSupportedInι M U)
  let a : L.obj (M.over U) ⟶ sectionsSupportedIn M U := (adj.homEquiv _ _).symm (inv i)
  obtain ⟨b, hb, -⟩ := existsUnique_over_eq (adj.unit.app (M.over U))
  have ha : adj.unit.app (M.over U) ≫ (overFunctor R U).map a = inv i :=
    (adj.homEquiv_unit ..).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  have hι : a ≫ sectionsSupportedInι M U = adj.counit.app M := by
    refine (adj.homEquiv _ _).injective ?_
    rw [adj.homEquiv_unit, adj.homEquiv_unit, Functor.map_comp, reassoc_of% ha]
    simp [i]
  refine ⟨⟨a, b, ?_, ?_⟩, hι⟩
  · refine (adj.homEquiv _ _).injective ?_
    rw [adj.homEquiv_unit, adj.homEquiv_unit, Functor.map_comp, reassoc_of% ha, hb]
    simp [i]
  · refine (existsUnique_over_eq (inv i)).unique ?_ ?_
    · rw [Functor.map_comp, hb, Category.assoc, ha]
    · simp [i]

/-- Restriction to an open followed by its left adjoint gives the sections supported in the open,
and the counit is their inclusion. -/
theorem exists_comp_leftAdjoint_iso :
    ∃ e : overFunctor R U ⋙ L ≅ sectionsSupportedInFunctor U,
      ∀ M, e.hom.app M ≫ sectionsSupportedInι M U = adj.counit.app M := by
  choose e he using exists_leftAdjoint_obj_iso adj
  refine ⟨NatIso.ofComponents e fun {M N} f => (cancel_mono (sectionsSupportedInι N U)).1 ?_, he⟩
  have h1 := adj.counit.naturality f
  have h2 := sectionsSupportedInMap_ι f U
  calc ((overFunctor R U ⋙ L).map f ≫ (e N).hom) ≫ sectionsSupportedInι N U
      = (overFunctor R U ⋙ L).map f ≫ adj.counit.app N := by rw [Category.assoc, he]
    _ = adj.counit.app M ≫ f := h1
    _ = (e M).hom ≫ sectionsSupportedInι M U ≫ f := by rw [← he, Category.assoc]
    _ = ((e M).hom ≫ (sectionsSupportedInFunctor U).map f) ≫ sectionsSupportedInι N U :=
      (congrArg ((e M).hom ≫ ·) h2.symm).trans (Category.assoc _ _ _).symm

end LanglandsStatement
