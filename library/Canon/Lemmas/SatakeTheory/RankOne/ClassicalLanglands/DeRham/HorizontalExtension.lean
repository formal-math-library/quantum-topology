import Canon.Lemmas.LanglandsStatement.Semipurity.FreeOnOpen
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.HorizontalSection

/-!
# Horizontal sections of injective D-modules extend

A horizontal section on an open `U` of an injective sheaf of D-modules is a map from the image of
`D_U` in `O_X`, so it extends to a map out of `O_X`, that is to a horizontal section on `X`.

## Main results

* `ClassicalLanglands.exists_horizontalSection_extension`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.SheafOfModules

open _root_.SheafOfModules

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {U : Opens T}

/-- The map of presheaves underlying a map out of the free sheaf on an open. -/
abbrev freeOnPresheafHom {M : SheafOfModules.{u} R} (f : freeOn R U ⟶ M) :
    (PresheafOfModules.free R.obj).obj (yoneda.obj U) ⟶
      (PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M.val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M f

/-- It sends a multiple of a generator to the multiple of the restricted section. -/
theorem freeOnPresheafHom_single {M : SheafOfModules.{u} R} (f : freeOn R U ⟶ M)
    {W : Opens T} (i : W ⟶ U) (r : R.obj.obj (op W)) :
    ((freeOnPresheafHom f).app (op W)).hom (Finsupp.single i r) =
      r • (M.val.map i.op (freeOnEquiv U M f) : M.val.obj (op W)) := by
  have e : (Finsupp.single i r : (W ⟶ U) →₀ R.obj.obj (op W)) =
      r • Finsupp.single i (1 : R.obj.obj (op W)) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e]
  refine (((freeOnPresheafHom f).app (op W)).hom.map_smul r _).trans ?_
  refine congrArg (r • ·) ?_
  have hx : (((PresheafOfModules.free R.obj).obj (yoneda.obj U)).map i.op).hom
      (ModuleCat.freeMk (𝟙 U)) = Finsupp.single i (1 : R.obj.obj (op W)) := by
    refine (ModuleCat.freeDesc_apply _ _).trans ?_
    exact congrArg ModuleCat.freeMk (Category.comp_id i)
  exact (congrArg _ hx.symm).trans
    (PresheafOfModules.naturality_apply (freeOnPresheafHom f) i.op (ModuleCat.freeMk (𝟙 U)))

/-- A map out of the free sheaf on an open is killed by composition with `κ` as soon as it kills,
on every open inside `U`, the multiples of its section which the other map kills. -/
theorem comp_eq_zero_of_forall_smul {K M O : SheafOfModules.{u} R}
    (e : freeOn R U ⟶ O) (f : freeOn R U ⟶ M) (κ : K ⟶ freeOn R U) (hκ : κ ≫ e = 0)
    (h : ∀ (W : Opens T) (i : W ⟶ U) (r : R.obj.obj (op W)),
      r • (O.val.map i.op (freeOnEquiv U O e) : O.val.obj (op W)) = 0 →
        r • (M.val.map i.op (freeOnEquiv U M f) : M.val.obj (op W)) = 0) :
    κ ≫ f = 0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun z => ?_))
  change f.val.app V (κ.val.app V z) = 0
  let P := (PresheafOfModules.free R.obj).obj (yoneda.obj U)
  have he : e.val.app V (κ.val.app V z) = 0 :=
    congr(($hκ).val.app V z)
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf R).obj M)
    (fun W : {W : Opens T // ∃ hW : W ≤ V.unop, ∃ w : P.obj (op W),
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).app (op W) w =
        (freeOn R U).val.presheaf.map (homOfLE hW).op (κ.val.app V z)} => W.1)
    V.unop (fun W => homOfLE W.2.1) (fun x hx => ?_) _ _ fun W => ?_
  · have hl : TopCat.Presheaf.IsLocallySurjective
        (CategoryTheory.toSheafify (Opens.grothendieckTopology T) P.presheaf) :=
      Presheaf.isLocallySurjective_toSheafify' (Opens.grothendieckTopology T) P.presheaf
    obtain ⟨W, hW, ⟨w, hw⟩, hxW⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1 hl
      V.unop (κ.val.app V z) x hx
    exact Opens.mem_iSup.2 ⟨⟨W, hW, w, hw⟩, hxW⟩
  · obtain ⟨W, hW, w, hw⟩ := W
    change M.val.presheaf.map (homOfLE hW).op (f.val.app V (κ.val.app V z)) =
      M.val.presheaf.map (homOfLE hW).op 0
    rw [map_zero]
    refine (PresheafOfModules.naturality_apply f.val (homOfLE hW).op _).symm.trans ?_
    refine (congrArg (f.val.app (op W)) hw.symm).trans ?_
    have hew : e.val.app (op W)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).app (op W) w) = 0 := by
      refine (congrArg (e.val.app (op W)) hw).trans ?_
      refine (PresheafOfModules.naturality_apply e.val (homOfLE hW).op _).trans ?_
      exact (congrArg (O.val.map (homOfLE hW).op) he).trans (map_zero _)
    change ((freeOnPresheafHom f).app (op W)).hom w = 0
    replace hew : ((freeOnPresheafHom e).app (op W)).hom w = 0 := hew
    change (W ⟶ U) →₀ R.obj.obj (op W) at w
    by_cases hWU : W ≤ U
    · obtain ⟨r, rfl⟩ : ∃ r, w = Finsupp.single (homOfLE hWU) r :=
        ⟨w (homOfLE hWU), Finsupp.ext fun i => by
          rw [Subsingleton.elim i (homOfLE hWU), Finsupp.single_eq_same]⟩
      rw [freeOnPresheafHom_single] at hew ⊢
      exact h W _ r hew
    · obtain rfl : w = 0 := Finsupp.ext fun i => absurd i.le hWU
      exact map_zero _

end SatakeTheory.RankOne.SheafOfModules

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

attribute [local instance] sectionsAlgebra

omit [CharZero k] [Smooth X.hom] in
/-- The image of `1` under a map out of `O_X` is horizontal. -/
theorem isHorizontalSection_app_one {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : structureModule X ⟶ N) :
    IsHorizontalSection N (g.val.app (op ⊤) (1 : Γ(X.left, ⊤))) := fun V θ => by
  refine (congrArg (θ.1 • ·) (PresheafOfModules.naturality_apply g.val
    (homOfLE (le_top : V ≤ ⊤)).op (1 : Γ(X.left, ⊤))).symm).trans ?_
  refine ((g.val.app (op V)).hom.map_smul θ.1 _).symm.trans ?_
  refine (congrArg (g.val.app (op V)) ?_).trans (map_zero _)
  change θ.1.1 ⟨V, le_rfl⟩ (restrictSections X le_top 1) = 0
  rw [map_one]
  have h := θ.2 ⟨V, le_rfl⟩ 1 1
  simp only [one_mul, left_eq_add] at h
  exact h

/-- A section of an injective sheaf of D-modules horizontal on an open agrees there with a
horizontal section on `X`. -/
theorem exists_horizontalSection_extension (I : SheafOfModules.{u} (differentialOperatorSheaf X))
    [Injective I] {U : X.left.Opens} (n : sectionsModule X I ⊤)
    (hn : ∀ W ≤ U, ∀ θ : vectorFields X W, θ.1 • restrictModule X I (le_top : W ≤ ⊤) n = 0) :
    ∃ t : sectionsModule X I ⊤, IsHorizontalSection I t ∧
      restrictModule X I (le_top : U ≤ ⊤) t = restrictModule X I (le_top : U ≤ ⊤) n := by
  let e : SheafOfModules.freeOn (differentialOperatorSheaf X) U ⟶ structureModule X :=
    (SheafOfModules.freeOnEquiv U _).symm (1 : Γ(X.left, U))
  let f : SheafOfModules.freeOn (differentialOperatorSheaf X) U ⟶ I :=
    (SheafOfModules.freeOnEquiv U _).symm (restrictModule X I (le_top : U ≤ ⊤) n)
  have hker : kernel.ι e ≫ f = 0 := by
    refine SheafOfModules.comp_eq_zero_of_forall_smul e f _ (kernel.condition e) fun W i r hr => ?_
    simp only [f, AddEquiv.apply_symm_apply]
    have he₁ : SheafOfModules.freeOnEquiv U (structureModule X) e = (1 : Γ(X.left, U)) :=
      AddEquiv.apply_symm_apply _ _
    have hr' : (r : differentialOperatorsOn X W).1 ⟨W, le_rfl⟩
        (restrictSections X i.le (1 : Γ(X.left, U))) = 0 :=
      (congrArg (fun z : (structureModule X).val.obj (op U) =>
        (r • (structureModule X).val.map i.op z : (structureModule X).val.obj (op W)))
        he₁).symm.trans hr
    rw [map_one] at hr'
    change (r : differentialOperatorsOn X W) • restrictModule X I i.le
      (restrictModule X I (le_top : U ≤ ⊤) n) = 0
    rw [restrictModule_trans]
    have h := smul_smul_horizontalOn hn i.le (r : differentialOperatorsOn X W) (1 : Γ(X.left, W))
    rwa [map_one, one_smul, hr', map_zero, zero_smul] at h
  let q := Abelian.coimage.π e
  let φ : Abelian.coimage e ⟶ I := cokernel.desc _ f hker
  let g : structureModule X ⟶ I := Injective.factorThru φ (Abelian.factorThruCoimage e)
  have heg : e ≫ g = f := by
    rw [← Abelian.coimage.fac e, Category.assoc, Injective.comp_factorThru]
    exact cokernel.π_desc _ _ _
  refine ⟨g.val.app (op ⊤) (1 : Γ(X.left, ⊤)), isHorizontalSection_app_one g, ?_⟩
  refine (PresheafOfModules.naturality_apply g.val (homOfLE (le_top : U ≤ ⊤)).op
    (1 : Γ(X.left, ⊤))).symm.trans ?_
  have h := SheafOfModules.freeOnEquiv_comp e g
  rw [heg] at h
  simp only [f, AddEquiv.apply_symm_apply] at h
  refine Eq.trans (congrArg (g.val.app (op U)) ?_) h.symm
  exact (map_one (restrictSections X (le_top : U ≤ ⊤))).trans
    (AddEquiv.apply_symm_apply (SheafOfModules.freeOnEquiv U (structureModule X)) _).symm

end SatakeTheory.RankOne.ClassicalLanglands

end
