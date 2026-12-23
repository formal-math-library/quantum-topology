import Canon.Topology.Sheaves.LocalSystem
import Canon.Lemmas.Topology.Sheaves.ConstantSheaf
import Mathlib.Geometry.RingedSpace.Stalks

/-!
# Frames of sheaves of modules

A frame of a sheaf `F` of modules over an open set `U` is a module of sections over `U`
whose germs identify it with every stalk over `U`. A sheaf is constant on `U` if and only if it
has such a frame. Frames are how products of locally constant sheaves are computed stalkwise.

We also prove that a family of stalk maps comes from sheaves as soon as this holds germ by germ.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace TopCat.Sheaf

variable {K : Type u} [Ring K] {X : TopCat.{u}}

/-- A space of sections over `U` which is carried isomorphically onto each stalk over `U`. -/
structure Frame (F : X.Sheaf (ModuleCat.{u} K)) (U : Opens X) where
  /-- The common value of the stalks. -/
  fiber : ModuleCat.{u} K
  /-- The sections of the frame. -/
  sec : fiber ⟶ F.presheaf.obj (op U)
  /-- The germs of the sections give every stalk exactly once. -/
  isIso_germ (x : X) (hx : x ∈ U) : IsIso (sec ≫ F.presheaf.germ U x hx)

namespace Frame

variable {F : X.Sheaf (ModuleCat.{u} K)} {U : Opens X}

/-- The stalk at a point of `U` is the fibre of the frame. -/
def equiv (φ : Frame F U) (x : X) (hx : x ∈ U) : φ.fiber ≃ₗ[K] F.presheaf.stalk x :=
  haveI := φ.isIso_germ x hx
  (asIso (φ.sec ≫ F.presheaf.germ U x hx)).toLinearEquiv

/-- The identification with the stalk is the germ of the section. -/
theorem equiv_apply (φ : Frame F U) (x : X) (hx : x ∈ U) (a : φ.fiber) :
    φ.equiv x hx a = (F.presheaf.germ U x hx).hom (φ.sec.hom a) :=
  rfl

/-- A frame restricts to every smaller open set. -/
def restrict (φ : Frame F U) {U' : Opens X} (h : U' ≤ U) : Frame F U' where
  fiber := φ.fiber
  sec := φ.sec ≫ F.presheaf.map (homOfLE h).op
  isIso_germ x hx := by
    rw [Category.assoc, Presheaf.germ_res]
    exact φ.isIso_germ x (h hx)

/-- Near each point of `U` every section is one of the sections of the frame. -/
theorem exists_germ_eq_sec (φ : Frame F U) {W : Opens X} (s : F.presheaf.obj (op W)) (x : X)
    (hxW : x ∈ W) (hxU : x ∈ U) :
    ∃ (N : Opens X) (hNW : N ≤ W) (hNU : N ≤ U), x ∈ N ∧ ∃ a : φ.fiber, ∀ y (hy : y ∈ N),
      (F.presheaf.germ W y (hNW hy)).hom s = φ.equiv y (hNU hy) a := by
  let a := (φ.equiv x hxU).symm ((F.presheaf.germ W x hxW).hom s)
  have h : (F.presheaf.germ W x hxW).hom s = (F.presheaf.germ U x hxU).hom (φ.sec.hom a) :=
    ((φ.equiv x hxU).apply_symm_apply _).symm
  obtain ⟨N, hxN, iW, iU, e⟩ := F.presheaf.germ_eq x hxW hxU _ _ h
  refine ⟨N, iW.le, iU.le, hxN, a, fun y hy => ?_⟩
  exact ((F.presheaf.germ_res_apply iW y hy s).symm.trans
    (congrArg _ e)).trans (F.presheaf.germ_res_apply iU y hy _)

end Frame

attribute [local instance] IsFiltered.isConnected in
/-- A constant sheaf has a frame over the whole space. -/
theorem nonempty_frame_constantSheaf (Y : TopCat.{u}) (V : ModuleCat.{u} K) :
    Nonempty (Frame ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} K)).obj V :
      Y.Sheaf (ModuleCat.{u} K)) ⊤) := by
  let P : Y.Presheaf (ModuleCat.{u} K) := (Functor.const _).obj V
  let ι := toSheafify (Opens.grothendieckTopology Y) P
  refine ⟨⟨V, ι.app (op ⊤), fun x hx => ?_⟩⟩
  have := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{u} K) P
  have hc : IsIso (P.germ ⊤ x hx) := by
    have e : P.germ ⊤ x hx = (colimit.isoColimitCocone (F := (Functor.const (OpenNhds x)ᵒᵖ).obj V)
        ⟨constCocone _ V, isColimitConstCocone _ V⟩).inv :=
      (Iso.comp_hom_eq_id _).mp (colimit.isoColimitCocone_ι_hom
        (F := (Functor.const (OpenNhds x)ᵒᵖ).obj V) ⟨constCocone _ V, isColimitConstCocone _ V⟩
        (op (⟨⊤, hx⟩ : OpenNhds x)))
    rw [e]
    exact Iso.isIso_inv _
  have e := Presheaf.stalkFunctor_map_germ ⊤ x hx ι
  exact e ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hc this

/-- A presheaf morphism that is an isomorphism carries germs identifying a space with the stalks
to germs identifying it with the stalks. -/
theorem isIso_comp_germ_of_iso {P Q : X.Presheaf (ModuleCat.{u} K)} (e : P ≅ Q) {U : Opens X}
    {V : ModuleCat.{u} K} (σ : V ⟶ P.obj (op U)) (x : X) (hx : x ∈ U)
    (h : IsIso (σ ≫ P.germ U x hx)) : IsIso ((σ ≫ e.hom.app (op U)) ≫ Q.germ U x hx) := by
  have h' := @IsIso.comp_isIso _ _ _ _ _ _ ((Presheaf.stalkFunctor (ModuleCat.{u} K) x).map e.hom)
    h inferInstance
  have e' : (σ ≫ P.germ U x hx) ≫ (Presheaf.stalkFunctor (ModuleCat.{u} K) x).map e.hom =
      (σ ≫ e.hom.app (op U)) ≫ Q.germ U x hx :=
    (Category.assoc _ _ _).trans
      ((congrArg (σ ≫ ·) (Presheaf.stalkFunctor_map_germ U x hx e.hom)).trans
        (Category.assoc _ _ _).symm)
  exact e' ▸ h' 

/-- A sheaf isomorphic to one with a frame has a frame. -/
def Frame.ofIso {F G : X.Sheaf (ModuleCat.{u} K)} {U : Opens X} (φ : Frame F U)
    (e : F.presheaf ≅ G.presheaf) : Frame G U where
  fiber := φ.fiber
  sec := φ.sec ≫ e.hom.app (op U)
  isIso_germ x hx := isIso_comp_germ_of_iso e φ.sec x hx (φ.isIso_germ x hx)

/-- A sheaf that is constant on `U` has a frame over `U`. -/
theorem nonempty_frame_of_isConstant (F : X.Sheaf (ModuleCat.{u} K)) (U : Opens X)
    (h : (U.sheafRestrict.obj F).IsConstant (Opens.grothendieckTopology U)) :
    Nonempty (Frame F U) := by
  obtain ⟨V, ⟨e⟩⟩ := h.mem_essImage
  obtain ⟨φ⟩ := nonempty_frame_constantSheaf (K := K) (TopCat.of U) V
  let ψ : Frame (X := TopCat.of U) (U.sheafRestrict.obj F) ⊤ :=
    φ.ofIso ((sheafToPresheaf _ _).mapIso e)
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have hU : U ≤ H.isOpenMap.functor.obj ⊤ := fun z hz => ⟨⟨z, hz⟩, _root_.trivial, rfl⟩
  refine ⟨⟨ψ.fiber, ψ.sec ≫ F.presheaf.map (homOfLE hU).op, fun x hx => ?_⟩⟩
  have h1 := ψ.isIso_germ (⟨x, hx⟩ : U) _root_.trivial
  have h2 := AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ
    (C := ModuleCat.{u} K) ⟨X, F.presheaf⟩ H ⊤ (⟨x, hx⟩ : U) _root_.trivial
  have h3 := @IsIso.comp_isIso _ _ _ _ _ _
    (AlgebraicGeometry.PresheafedSpace.restrictStalkIso (C := ModuleCat.{u} K) ⟨X, F.presheaf⟩ H
      (⟨x, hx⟩ : U)).hom h1 (Iso.isIso_hom _)
  have e' : F.presheaf.map (homOfLE hU).op ≫ F.presheaf.germ U x hx =
      F.presheaf.germ (H.isOpenMap.functor.obj ⊤) x (hU hx) := Presheaf.germ_res _ _ _ _
  exact ((Category.assoc _ _ _).trans (congrArg (ψ.sec ≫ ·) (h2.trans e'.symm))).trans
    (Category.assoc _ _ _).symm ▸ h3

attribute [local instance] IsFiltered.isConnected in
/-- A sheaf with a frame over the whole space is constant. -/
theorem isConstant_of_frame_top {Y : TopCat.{u}} {G : Y.Sheaf (ModuleCat.{u} K)}
    (φ : Frame G ⊤) : G.IsConstant (Opens.grothendieckTopology Y) := by
  let P : Y.Presheaf (ModuleCat.{u} K) := (Functor.const _).obj φ.fiber
  let η : P ⟶ G.presheaf :=
    { app := fun W => φ.sec ≫ G.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op
      naturality := fun W W' f => by
        simp only [P, Functor.const_obj_map, Category.assoc, ← Functor.map_comp]
        rfl }
  let ψ : (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} K)).obj φ.fiber ⟶ G :=
    ObjectProperty.homMk (sheafifyLift _ η G.property)
  have key : ∀ y : Y, IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} K) y).map ψ.hom) := by
    intro y
    have := Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} K) P
    have hy : y ∈ (⊤ : Opens Y) := _root_.trivial
    have hc : IsIso (P.germ ⊤ y hy) := by
      have e : P.germ ⊤ y hy =
          (colimit.isoColimitCocone (F := (Functor.const (OpenNhds y)ᵒᵖ).obj φ.fiber)
            ⟨constCocone _ φ.fiber, isColimitConstCocone _ φ.fiber⟩).inv :=
        (Iso.comp_hom_eq_id _).mp (colimit.isoColimitCocone_ι_hom
          (F := (Functor.const (OpenNhds y)ᵒᵖ).obj φ.fiber)
          ⟨constCocone _ φ.fiber, isColimitConstCocone _ φ.fiber⟩ (op (⟨⊤, hy⟩ : OpenNhds y)))
      rw [e]
      exact Iso.isIso_inv _
    have e : P.germ ⊤ y hy ≫ (Presheaf.stalkFunctor (ModuleCat.{u} K) y).map η =
        φ.sec ≫ G.presheaf.germ ⊤ y hy := by
      rw [Presheaf.stalkFunctor_map_germ]
      simp only [η, Category.assoc, homOfLE_refl, op_id, CategoryTheory.Functor.map_id]
      rfl
    have h2 : IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} K) y).map η) := by
      have : IsIso (P.germ ⊤ y hy ≫ (Presheaf.stalkFunctor (ModuleCat.{u} K) y).map η) :=
        e ▸ φ.isIso_germ y hy
      exact IsIso.of_isIso_comp_left (P.germ ⊤ y hy) _
    have e' : (Presheaf.stalkFunctor (ModuleCat.{u} K) y).map
        (toSheafify (Opens.grothendieckTopology Y) P) ≫
          (Presheaf.stalkFunctor (ModuleCat.{u} K) y).map ψ.hom =
        (Presheaf.stalkFunctor (ModuleCat.{u} K) y).map η :=
      ((Presheaf.stalkFunctor (ModuleCat.{u} K) y).map_comp _ _).symm.trans
        (congrArg _ (toSheafify_sheafifyLift _ η G.property))
    rw [← e'] at h2
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ this h2
  have : IsIso ψ := Presheaf.isIso_of_stalkFunctor_map_iso ψ
  exact Sheaf.isConstant_of_iso _ (asIso ψ).symm

/-- A sheaf with a frame over `U` is constant on `U`. -/
theorem isConstant_of_frame {F : X.Sheaf (ModuleCat.{u} K)} {U : Opens X} (φ : Frame F U) :
    (U.sheafRestrict.obj F).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have hU : H.isOpenMap.functor.obj ⊤ ≤ U := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  let ψ := φ.restrict hU
  refine isConstant_of_frame_top (Y := TopCat.of U) (G := U.sheafRestrict.obj F)
    ⟨ψ.fiber, ψ.sec, fun y hy => ?_⟩
  have e := AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ
    (C := ModuleCat.{u} K) ⟨X, F.presheaf⟩ H ⊤ y hy
  have h := ψ.isIso_germ y.1 ⟨y, _root_.trivial, rfl⟩
  have : IsIso ((ψ.sec ≫ (AlgebraicGeometry.PresheafedSpace.restrict (C := ModuleCat.{u} K)
      ⟨X, F.presheaf⟩ H).presheaf.germ ⊤ y hy) ≫
      (AlgebraicGeometry.PresheafedSpace.restrictStalkIso (C := ModuleCat.{u} K)
        ⟨X, F.presheaf⟩ H y).hom) :=
    (((Category.assoc _ _ _).trans (congrArg (ψ.sec ≫ ·) e)).symm ▸ h :)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Iso.isIso_hom _) this

end TopCat.Sheaf

namespace TopCat.Sheaf.HomOver

variable {K : Type u} [Field K] {X Y : TopCat.{u}} {E : X.Sheaf (ModuleCat.{u} K)} {E' : Y.Sheaf (ModuleCat.{u} K)}
  {f : X ⟶ Y}

open scoped Topology in
/-- The germs on which a family of stalk maps is induced by sections: those `a` at `x` that are
the germ of a section whose image agrees near `x` with a section over an open set of the target.
They form a subspace. -/
def inducedGerms (L : ∀ x : X, E.presheaf.stalk x →ₗ[K] E'.presheaf.stalk (f x)) (x : X) :
    Submodule K (E.presheaf.stalk x) where
  carrier := {a | ∃ (W : Opens X) (hx : x ∈ W) (s : E.presheaf.obj (op W)),
    (E.presheaf.germ W x hx).hom s = a ∧ ∃ (V : Opens Y) (t : E'.presheaf.obj (op V)),
      ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∃ (hy : y ∈ W) (hV : f y ∈ V),
        L y ((E.presheaf.germ W y hy).hom s) = (E'.presheaf.germ V (f y) hV).hom t}
  zero_mem' := ⟨⊤, _root_.trivial, 0, map_zero _, ⊤, 0, Set.univ, Filter.univ_mem,
    fun y _ => ⟨_root_.trivial, _root_.trivial, by simp⟩⟩
  add_mem' := by
    rintro a b ⟨W, hx, s, rfl, V, t, N, hN, h⟩ ⟨W', hx', s', rfl, V', t', N', hN', h'⟩
    refine ⟨W ⊓ W', ⟨hx, hx'⟩, E.presheaf.map (homOfLE inf_le_left).op s +
      E.presheaf.map (homOfLE inf_le_right).op s', ?_, V ⊓ V',
      E'.presheaf.map (homOfLE inf_le_left).op t + E'.presheaf.map (homOfLE inf_le_right).op t',
      N ∩ N', Filter.inter_mem hN hN', ?_⟩
    · rw [map_add]
      exact congrArg₂ (· + ·) (E.presheaf.germ_res_apply (homOfLE inf_le_left) x ⟨hx, hx'⟩ s)
        (E.presheaf.germ_res_apply (homOfLE inf_le_right) x ⟨hx, hx'⟩ s')
    · rintro y ⟨hy, hy'⟩
      obtain ⟨hW, hV, e⟩ := h y hy
      obtain ⟨hW', hV', e'⟩ := h' y hy'
      refine ⟨⟨hW, hW'⟩, ⟨hV, hV'⟩, ?_⟩
      rw [map_add, map_add, map_add]
      have h₁ := E.presheaf.germ_res_apply (homOfLE inf_le_left) y
        (show y ∈ W ⊓ W' from ⟨hW, hW'⟩) s
      have h₂ := E.presheaf.germ_res_apply (homOfLE inf_le_right) y
        (show y ∈ W ⊓ W' from ⟨hW, hW'⟩) s'
      have h₃ := E'.presheaf.germ_res_apply (homOfLE inf_le_left) (f y)
        (show f y ∈ V ⊓ V' from ⟨hV, hV'⟩) t
      have h₄ := E'.presheaf.germ_res_apply (homOfLE inf_le_right) (f y)
        (show f y ∈ V ⊓ V' from ⟨hV, hV'⟩) t'
      exact (congrArg₂ (· + ·) ((congrArg (L y) h₁).trans (e.trans h₃.symm))
        ((congrArg (L y) h₂).trans (e'.trans h₄.symm)))
  smul_mem' := by
    rintro c a ⟨W, hx, s, rfl, V, t, N, hN, h⟩
    refine ⟨W, hx, c • s, map_smul _ _ _, V, c • t, N, hN, fun y hy => ?_⟩
    obtain ⟨hW, hV, e⟩ := h y hy
    exact ⟨hW, hV, by rw [map_smul, map_smul, map_smul, e]⟩

open scoped Topology in
/-- A family of stalk maps is a map of sheaves over `f` as soon as it is induced by sections at
every germ. -/
def ofStalks (L : ∀ x : X, E.presheaf.stalk x →ₗ[K] E'.presheaf.stalk (f x))
    (h : ∀ x a, a ∈ inducedGerms L x) : E.HomOver E' f where
  stalkMap := L
  locallyInduced U s x hx := by
    obtain ⟨W, hxW, s', hs', V, t, N, hN, hst⟩ := h x ((E.presheaf.germ U x hx).hom s)
    obtain ⟨M, hxM, iW, iU, e⟩ := E.presheaf.germ_eq x hxW hx _ _ hs'
    refine ⟨V, t, N ∩ (M : Set X), Filter.inter_mem hN (M.isOpen.mem_nhds hxM), ?_⟩
    rintro y ⟨hyN, hyM⟩
    obtain ⟨hyW, hV, ey⟩ := hst y hyN
    refine ⟨iU.le hyM, hV, ?_⟩
    rw [← ey]
    exact congrArg (L y) ((E.presheaf.germ_res_apply iU y hyM s).symm.trans
      ((congrArg _ e.symm).trans (E.presheaf.germ_res_apply iW y hyM s')))

end TopCat.Sheaf.HomOver
