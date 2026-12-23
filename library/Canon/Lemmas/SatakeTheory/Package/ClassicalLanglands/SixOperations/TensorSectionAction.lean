import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorSectionMap
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.CommutingAction
import Mathlib.RingTheory.LocalRing.Defs

/-!
# Sections of sheafified tensor products

A map out of a presheaf of modules into a sheaf which is bijective over all opens small enough
gives an isomorphism from the associated sheaf. An action commuting with the first one on a module
`M` acts on a section `t ⊗ m` of the tensor product with a bimodule by `t ⊗ p m`, so a map out of
the tensor product commutes with the actions if it does on these sections.

## Main results

* `PresheafOfModules.isIso_sheafificationHomEquiv_symm`
* `ClassicalLanglands.CommutingAction.mapEnd_sheafTmul`
* `ClassicalLanglands.RelativeBimodule.sheafTensor_hom_ext_sections`
* `ClassicalLanglands.CommutingAction.isHom_map_sheafTensorDesc`: a map given by a balanced family
  commutes with two actions if its values on elementary sections do.
* `ClassicalLanglands.RelativeBimodule.isIso_sheafTensorDesc`: a map given by a balanced family is
  invertible if it is bijective at local generators.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace SatakePackage.PresheafOfModules

open _root_.PresheafOfModules

variable {X : TopCat.{u}} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {P : PresheafOfModules.{u} S.obj} {F : SheafOfModules.{u} S}

/-- A map into a sheaf which is bijective over all small enough opens is the sheafification. -/
theorem isIso_sheafificationHomEquiv_symm
    (g : P ⟶ (restrictScalars (𝟙 S.obj)).obj ((SheafOfModules.forget _).obj F))
    (hg : ∀ x : X, ∃ T : Opens X, x ∈ T ∧ ∀ U ≤ T, Function.Bijective (g.app (op U))) :
    IsIso ((sheafificationHomEquiv (𝟙 S.obj)).symm g) := by
  let f := (sheafificationHomEquiv (𝟙 S.obj)).symm g
  let g' : P.presheaf ⟶ F.val.presheaf := (toPresheaf S.obj).map g
  let f' : CategoryTheory.sheafify (Opens.grothendieckTopology X) P.presheaf ⟶ F.val.presheaf :=
    (toPresheaf S.obj).map f.val
  have fac : CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf ≫ f' = g' :=
    ((toPresheaf_map_sheafificationHomEquiv_def (𝟙 S.obj) f).symm.trans
      (congrArg (toPresheaf S.obj).map ((sheafificationHomEquiv (𝟙 S.obj)).apply_symm_apply g)))
  have : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) g' :=
      ⟨fun {U} a b hab x hx => by
    obtain ⟨T, hxT, hT⟩ := hg x
    refine ⟨U.unop ⊓ T, homOfLE inf_le_left, (hT _ inf_le_right).1 ?_, hx, hxT⟩
    refine (PresheafOfModules.naturality_apply g (homOfLE inf_le_left).op a).trans ?_
    exact (congrArg _ hab).trans
      (PresheafOfModules.naturality_apply g (homOfLE inf_le_left).op b).symm⟩
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) g' := ⟨fun {U} s x hx => by
    obtain ⟨T, hxT, hT⟩ := hg x
    obtain ⟨a, ha⟩ := (hT (U ⊓ T) inf_le_right).2 (F.val.map (homOfLE inf_le_left).op s)
    exact ⟨U ⊓ T, homOfLE inf_le_left, ⟨a, ha⟩, hx, hxT⟩⟩
  have hi : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) f' :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
      (Opens.grothendieckTopology X) g' fac
  have hs : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f' :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac (Opens.grothendieckTopology X) fac
  have : IsIso ((SheafOfModules.toSheaf S).map f) :=
    (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨hi, hs⟩
  exact isIso_of_reflects_iso f (SheafOfModules.toSheaf S)

end SatakePackage.PresheafOfModules

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

namespace RelativeBimodule

open _root_.ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)
  (M : SheafOfModules.{u} R)

variable {M}

/-- Two natural additive maps on the sections of the sheafified tensor product into a sheaf agree
if they do on elementary sections. -/
theorem sheafTensor_hom_ext_sections {N : SheafOfModules.{u} S} {U : Opens X}
    (φ ψ : ∀ U' : Opens X, U' ≤ U →
      ((T.sheafTensorOnSheaves.obj M).val.obj (op U') →+ N.val.obj (op U')))
    (hφ : ∀ (U' U'' : Opens X) (h : U' ≤ U) (i : U'' ≤ U') y,
      resHom N i (φ U' h y) = φ U'' (i.trans h) (resHom (T.sheafTensorOnSheaves.obj M) i y))
    (hψ : ∀ (U' U'' : Opens X) (h : U' ≤ U) (i : U'' ≤ U') y,
      resHom N i (ψ U' h y) = ψ U'' (i.trans h) (resHom (T.sheafTensorOnSheaves.obj M) i y))
    (he : ∀ (U' : Opens X) (h : U' ≤ U) (W : Nhds f U') (t : T.carrier.obj (op U'))
      (m : M.val.obj (op W.1)),
      φ U' h (T.tensorSection M U' (T.tmul W t m)) =
        ψ U' h (T.tensorSection M U' (T.tmul W t m)))
    (y : (T.sheafTensorOnSheaves.obj M).val.obj (op U)) :
    φ U le_rfl y = ψ U le_rfl y := by
  let J := Opens.grothendieckTopology X
  refine TopCat.Presheaf.IsSheaf.section_ext N.isSheaf fun x hx => ?_
  obtain ⟨U', i, ⟨z, hz⟩, hxU⟩ :=
    Presheaf.imageSieve_mem J (toSheafify J (T.tensorObj M.val).presheaf) (U := op U) y x hx
  refine ⟨U', i.le, hxU, ?_⟩
  refine (hφ U U' le_rfl i.le y).trans (Eq.trans ?_ (hψ U U' le_rfl i.le y).symm)
  have hy : resHom (T.sheafTensorOnSheaves.obj M) i.le y = T.tensorSection M U' z := hz.symm
  rw [hy]
  exact DFunLike.congr_fun (T.tensor_ext
    (φ := (φ U' i.le).comp (T.tensorSection M U').toAddMonoidHom)
    (ψ := (ψ U' i.le).comp (T.tensorSection M U').toAddMonoidHom) (he U' i.le)) z

section Desc

variable (M) {N : SheafOfModules.{u} S}
  (φ : ∀ (U : Opens X) (W : Nhds f U),
    T.carrier.obj (op U) →+ M.val.obj (op W.1) →+ N.val.obj (op U))
  (hS : ∀ U W (s : S.obj.obj (op U)) t m, φ U W (s • t) m = s • φ U W t m)
  (hR : ∀ U W r t m, φ U W (T.act W.2 (MulOpposite.op r) t) m = φ U W t (r • m))
  (hV : ∀ U (W W' : Nhds f U) (j : W'.1 ⟶ W.1) t m, φ U W t m = φ U W' t (M.val.map j.op m))
  (hres : ∀ (U U' : Opens X) (i : U' ⟶ U) W t m,
    N.val.map i.op (φ U W t m) = φ U' (nhdsMap i W) (T.res i t) m)

/-- The map of presheaves out of `T ⊗ M` given by a balanced family compatible with restriction. -/
def tensorDescHom : T.tensor.obj M.val ⟶
    (PresheafOfModules.restrictScalars (𝟙 S.obj)).obj ((SheafOfModules.forget _).obj N) :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (T.lift (RingHom.id (S.obj.obj (op U.unop))) (φ U.unop) (hS U.unop) (hR U.unop)
          (hV U.unop)).toAddMonoidHom
      naturality := fun U U' i => AddCommGrpCat.hom_ext (T.tensor_ext fun W t m => by
        change T.lift (RingHom.id (S.obj.obj (op U'.unop))) (φ U'.unop) (hS _) (hR _) (hV _)
            (T.restrict i.unop (T.tmul W t m)) =
          N.val.map i (T.lift (RingHom.id (S.obj.obj (op U.unop))) (φ U.unop) (hS _) (hR _) (hV _)
            (T.tmul W t m))
        rw [T.restrict_tmul, T.lift_tmul, T.lift_tmul]
        exact (hres _ _ i.unop W t m).symm) }
    fun U s z => (T.lift (RingHom.id (S.obj.obj (op U.unop))) (φ U.unop) (hS U.unop) (hR U.unop)
      (hV U.unop)).map_smulₛₗ s z

/-- The map out of the sheaf `T ⊗ M` given by a balanced family compatible with restriction. -/
def sheafTensorDesc : T.sheafTensorOnSheaves.obj M ⟶ N :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 S.obj)).symm (T.tensorDescHom M φ hS hR hV hres)

/-- Its value on an elementary section. -/
theorem sheafTensorDesc_tmul {U : Opens X} (W : Nhds f U) (t : T.carrier.obj (op U))
    (m : M.val.obj (op W.1)) :
    (T.sheafTensorDesc M φ hS hR hV hres).val.app (op U) (T.tensorSection M U (T.tmul W t m)) =
      φ U W t m := by
  have h := (PresheafOfModules.sheafificationHomEquiv (𝟙 S.obj)).apply_symm_apply
    (T.tensorDescHom M φ hS hR hV hres)
  exact (congrArg (fun g : T.tensor.obj M.val ⟶ (PresheafOfModules.restrictScalars (𝟙 S.obj)).obj
    ((SheafOfModules.forget _).obj N) => g.app (op U) (T.tmul W t m)) h).trans
      (T.lift_tmul (RingHom.id (S.obj.obj (op U))) (φ U) (hS U) (hR U) (hV U) W t m)

variable {M}

/-- Where `M` is generated by one section, every section of `T ⊗ M` is elementary. -/
theorem exists_tmul_eq {U : Opens X} (W₀ : Nhds f U) (m₀ : M.val.obj (op W₀.1))
    (hm : ∀ (V : Opens Y) (h : V ≤ W₀.1),
      Function.Surjective fun r : R.obj.obj (op V) => r • resHom M h m₀)
    (z : T.TensorObj M.val U) : ∃ t, T.tmul W₀ t m₀ = z := by
  let ψ : T.carrier.obj (op U) →+ T.TensorObj M.val U :=
    AddMonoidHom.mk' (fun t => T.tmul W₀ t m₀) fun t t' => T.add_tmul W₀ t t' m₀
  refine (QuotientAddGroup.eq_zero_iff (N := ψ.range) z).1 ?_
  refine DFunLike.congr_fun (T.tensor_ext (φ := QuotientAddGroup.mk' ψ.range) (ψ := 0)
    fun W t m => (QuotientAddGroup.eq_zero_iff _).2 ?_) z
  let W' : Nhds f U := ⟨W.1 ⊓ W₀.1, fun _ hx => ⟨W.2 hx, W₀.2 hx⟩⟩
  obtain ⟨r, hr⟩ := hm W'.1 inf_le_right (M.val.map (homOfLE inf_le_left).op m)
  refine ⟨T.act W'.2 (MulOpposite.op r) t, ?_⟩
  refine (T.tmul_map W₀ (V' := W') (homOfLE inf_le_right) _ m₀).symm.trans ?_
  refine (T.act_tmul W' r t _).trans ?_
  exact (congrArg (T.tmul W' t) hr).trans (T.tmul_map W (V' := W') (homOfLE inf_le_left) t m)

/-- The map is invertible if, over all small enough opens, `M` has a generator at which the family
is bijective. -/
theorem isIso_sheafTensorDesc (h : ∀ x : X, ∃ U₀ : Opens X, x ∈ U₀ ∧ ∀ U ≤ U₀,
      ∃ (W₀ : Nhds f U) (m₀ : M.val.obj (op W₀.1)),
        (∀ (V : Opens Y) (hV : V ≤ W₀.1),
          Function.Surjective fun r : R.obj.obj (op V) => r • resHom M hV m₀) ∧
        Function.Bijective fun t => φ U W₀ t m₀) :
    IsIso (T.sheafTensorDesc M φ hS hR hV hres) := by
  refine PresheafOfModules.isIso_sheafificationHomEquiv_symm _ fun x => ?_
  obtain ⟨U₀, hx, hU₀⟩ := h x
  refine ⟨U₀, hx, fun U hU => ?_⟩
  obtain ⟨W₀, m₀, hm, hb⟩ := hU₀ U hU
  have e : ∀ t, (T.tensorDescHom M φ hS hR hV hres).app (op U) (T.tmul W₀ t m₀) = φ U W₀ t m₀ :=
    fun t => T.lift_tmul (RingHom.id (S.obj.obj (op U))) (φ U) (hS U) (hR U) (hV U) W₀ t m₀
  refine ⟨fun z z' hz => ?_, fun y => ?_⟩
  · obtain ⟨t, rfl⟩ := T.exists_tmul_eq W₀ m₀ hm z
    obtain ⟨t', rfl⟩ := T.exists_tmul_eq W₀ m₀ hm z'
    exact congrArg (fun t => T.tmul W₀ t m₀) (hb.1 ((e t).symm.trans (hz.trans (e t'))))
  · obtain ⟨t, ht⟩ := hb.2 y
    exact ⟨T.tmul W₀ t m₀, (e t).trans ht⟩

end Desc

end RelativeBimodule

namespace CommutingAction

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)
  {N : SheafOfModules.{u} R} (a : CommutingAction P N)
  (hΘ : IsLocalAlong f T.sheafTensorOnSheaves)

/-- An action commuting with the first acts on `t ⊗ m` by `t ⊗ p m`. -/
theorem mapEnd_sheafTmul {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (p : P.obj.obj (op V)) (W : RelativeBimodule.Nhds f U) (t : T.carrier.obj (op U))
    (m : N.val.obj (op W.1)) :
    a.mapEnd hΘ h p (T.tensorSection N U (T.tmul W t m)) =
      T.tensorSection N U (T.tmul ⟨W.1 ⊓ V, fun _ hx => ⟨W.2 hx, h hx⟩⟩ t
        (a.act (W.1 ⊓ V) (P.obj.map (homOfLE inf_le_right).op p) (resHom N inf_le_left m))) := by
  let W' : RelativeBimodule.Nhds f U := ⟨W.1 ⊓ V, fun _ hx => ⟨W.2 hx, h hx⟩⟩
  refine (hΘ.unitEquiv h N).injective ?_
  refine (a.unitEquiv_mapEnd hΘ h p _).trans ?_
  change (T.sheafTensorOnSheaves.map (a.extendEnd p)).val.app (op U)
      ((T.sheafTensorOnSheaves.map ((extendFromOpenUnit V R).app N)).val.app (op U) _) =
    (T.sheafTensorOnSheaves.map ((extendFromOpenUnit V R).app N)).val.app (op U) _
  refine ((congrArg _ (T.sheafTensor_map_tensorSection _ _)).trans
    (T.sheafTensor_map_tensorSection _ _)).trans ?_
  refine Eq.trans ?_ (T.sheafTensor_map_tensorSection _ _).symm
  erw [T.tensorMapApp_tmul, T.tensorMapApp_tmul, T.tensorMapApp_tmul]
  refine congrArg (T.tensorSection _ U) ?_
  refine (T.tmul_map W (V' := W') (homOfLE inf_le_left) t _).symm.trans ?_
  refine congrArg (T.tmul W' t) ?_
  change resHom N (inf_le_inf_left V inf_le_left)
      (a.act (V ⊓ W.1) (P.obj.map (homOfLE inf_le_left).op p) (resHom N inf_le_right m)) =
    resHom N inf_le_right (a.act (W.1 ⊓ V) (P.obj.map (homOfLE inf_le_right).op p)
      (resHom N inf_le_left m))
  rw [a.map_act, a.map_act, map_map_apply, map_map_apply, resHom_resHom, resHom_resHom]

/-- A map out of a tensor product given by a balanced family commutes with two actions if the
family takes the one to the other. -/
theorem isHom_map_sheafTensorDesc {Z : TopCat.{u}}
    {A R Q : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    (T : RelativeBimodule (𝟙 Z) A.obj R.obj) {M' : SheafOfModules.{u} R}
    {N' : SheafOfModules.{u} A} (c : CommutingAction Q M') (d : CommutingAction Q N')
    {hΘ : IsLocalAlong (𝟙 Z) T.sheafTensorOnSheaves}
    (F : ∀ (U : Opens Z) (W : RelativeBimodule.Nhds (𝟙 Z) U),
      T.carrier.obj (op U) →+ M'.val.obj (op W.1) →+ N'.val.obj (op U))
    (hS : ∀ U W (s : A.obj.obj (op U)) t m, F U W (s • t) m = s • F U W t m)
    (hR : ∀ U W r t m, F U W (T.act W.2 (MulOpposite.op r) t) m = F U W t (r • m))
    (hV : ∀ U (W W' : RelativeBimodule.Nhds (𝟙 Z) U) (j : W'.1 ⟶ W.1) t m,
      F U W t m = F U W' t (M'.val.map j.op m))
    (hres : ∀ (U U' : Opens Z) (i : U' ⟶ U) W t m,
      N'.val.map i.op (F U W t m) = F U' (RelativeBimodule.nhdsMap i W) (T.res i t) m)
    (hF : ∀ (U V : Opens Z) (i : U ≤ V) (p : Q.obj.obj (op V))
      (W : RelativeBimodule.Nhds (𝟙 Z) U) (t : T.carrier.obj (op U)) (m : M'.val.obj (op W.1)),
      F U ⟨W.1 ⊓ V, fun _ hx => ⟨W.2 hx, i hx⟩⟩ t
          (c.act (W.1 ⊓ V) (Q.obj.map (homOfLE inf_le_right).op p) (resHom M' inf_le_left m)) =
        d.act U (Q.obj.map (homOfLE i).op p) (F U W t m)) :
    (c.map hΘ).IsHom d
      (T.sheafTensorDesc M' F hS hR hV hres) := by
  intro V p y
  let G := T.sheafTensorDesc M' F hS hR hV hres
  refine (T.sheafTensor_hom_ext_sections (U := V)
    (fun U' i => ((G.val.app (op U')).hom.toAddMonoidHom).comp
      (c.mapEnd hΘ (U := U') (V := V) i p).toAddMonoidHom)
    (fun U' i => (d.act U' (Q.obj.map (homOfLE i).op p)).toAddMonoidHom.comp
      (G.val.app (op U')).hom.toAddMonoidHom) ?_ ?_ ?_ y).trans ?_
  · intro U' U'' i j z
    exact (PresheafOfModules.naturality_apply G.val (homOfLE j).op _).symm.trans
      (congrArg (G.val.app (op U'')) (c.resHom_mapEnd hΘ (U := U') (V := V) i j p z))
  · intro U' U'' i j z
    refine (d.map_act j _ _).trans ?_
    rw [map_map_apply]
    exact congrArg (d.act U'' (Q.obj.map (homOfLE (j.trans i)).op p))
      (PresheafOfModules.naturality_apply G.val (homOfLE j).op z).symm
  · intro U' i W t m
    refine (congrArg (G.val.app (op U'))
      (c.mapEnd_sheafTmul T hΘ (U := U') (V := V) i p W t m)).trans ?_
    refine (T.sheafTensorDesc_tmul _ _ _ _ _ _ _ t _).trans ?_
    refine (hF U' V i p W t m).trans ?_
    exact congrArg (d.act U' (Q.obj.map (homOfLE i).op p))
      (T.sheafTensorDesc_tmul _ _ _ _ _ _ W t m).symm
  · exact congrArg (fun q => d.act V q (G.val.app (op V) y))
      (by rw [show (homOfLE (le_refl V)).op = 𝟙 (op V) from rfl, Q.obj.map_id]; rfl)

end CommutingAction

end SatakePackage.ClassicalLanglands

end
