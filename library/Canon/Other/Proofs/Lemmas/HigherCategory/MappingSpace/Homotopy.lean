import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Codiscrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Homotopy invariance of mapping spaces of diagrams

A homotopy of maps of diagrams gives a homotopy of the maps they induce on mapping spaces, so
restriction along a homotopy equivalence of diagrams is a weak equivalence. Constant discrete
diagrams are injectively fibrant.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace Canon

namespace mapSpace

variable {J : Type} [SmallCategory J] {X X' : J ⥤ SSet.{u}}

@[simp]
theorem precomp_id (X Y : J ⥤ SSet.{u}) : mapSpace.precomp (𝟙 X) Y = 𝟙 _ := by
  ext l φ
  change Functor.whiskerRight (𝟙 X) _ ≫ φ = φ
  rw [Functor.whiskerRight_id']
  exact Category.id_comp φ

@[simp]
theorem precomp_comp {X'' : J ⥤ SSet.{u}} (f : X ⟶ X') (g : X' ⟶ X'') (Y : J ⥤ SSet.{u}) :
    mapSpace.precomp (f ≫ g) Y = mapSpace.precomp g Y ≫ mapSpace.precomp f Y := by
  ext l φ
  exact (congrArg (· ≫ φ) (Functor.whiskerRight_comp _ _ _)).trans (Category.assoc _ _ _)

/-- The homotopy of maps of mapping spaces given by a homotopy of maps of diagrams. -/
noncomputable def precompHomotopy (H : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ X')
    (Y : J ⥤ SSet.{u}) : mapSpace X' Y ⊗ Δ[1] ⟶ mapSpace X Y where
  app l := ↾fun p ↦
    { app := fun j ↦ lift (X.obj j ◁ SSet.yonedaEquiv.symm p.2 ≫ H.app j) (snd _ _) ≫ p.1.app j
      naturality := fun i j a ↦ by
        refine SSet.hom_ext fun m ↦ ?_
        ext ⟨x, u⟩
        refine (congrArg (fun y ↦ (p.1.app j).app m (y, u))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (H.naturality a) m)
            ((x, (SSet.yonedaEquiv.symm p.2).app m u) : (X.obj i).obj m × _))).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (p.1.naturality a) m)
          (((H.app i).app m (x, (SSet.yonedaEquiv.symm p.2).app m u), u) :
            (X'.obj i).obj m × _) }
  naturality l l' a := by
    ext ⟨φ, t⟩
    refine NatTrans.ext (funext fun j ↦ ?_)
    change lift (X.obj j ◁ SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map a t) ≫ H.app j) (snd _ _) ≫
        X'.obj j ◁ SSet.stdSimplex.map a.unop ≫ φ.app j =
      X.obj j ◁ SSet.stdSimplex.map a.unop ≫
        lift (X.obj j ◁ SSet.yonedaEquiv.symm t ≫ H.app j) (snd _ _) ≫ φ.app j
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ φ.app j) (hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
      rw [← whiskerLeft_comp_assoc]
      exact congrArg (X.obj j ◁ · ≫ H.app j) (SSet.yonedaEquiv_symm_naturality_left a.unop t).symm
    · simp

theorem ι₀_precompHomotopy {f : X ⟶ X'} {H : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ X'}
    (h : ∀ j, SSet.ι₀ ≫ H.app j = f.app j) (Y : J ⥤ SSet.{u}) :
    SSet.ι₀ ≫ precompHomotopy H Y = mapSpace.precomp f Y := by
  ext l φ
  refine NatTrans.ext (funext fun j ↦ ?_)
  refine SSet.hom_ext fun m ↦ ?_
  ext ⟨x, u⟩
  refine congrArg (fun y ↦ (φ.app j).app m (y, u)) ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (h j) m) x)
  rfl

theorem ι₁_precompHomotopy {f : X ⟶ X'} {H : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ X'}
    (h : ∀ j, SSet.ι₁ ≫ H.app j = f.app j) (Y : J ⥤ SSet.{u}) :
    SSet.ι₁ ≫ precompHomotopy H Y = mapSpace.precomp f Y := by
  ext l φ
  refine NatTrans.ext (funext fun j ↦ ?_)
  refine SSet.hom_ext fun m ↦ ?_
  ext ⟨x, u⟩
  refine congrArg (fun y ↦ (φ.app j).app m (y, u)) ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (h j) m) x)
  rfl

/-- Restriction along a homotopy equivalence of diagrams is a weak equivalence of mapping
spaces. -/
theorem isWeakEquivalence_precomp {f : X ⟶ X'} {g : X' ⟶ X}
    (H : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ X) (K : X' ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ X')
    (hH₀ : ∀ j, SSet.ι₀ ≫ H.app j = (f ≫ g).app j) (hH₁ : ∀ j, SSet.ι₁ ≫ H.app j = 𝟙 _)
    (hK₀ : ∀ j, SSet.ι₀ ≫ K.app j = (g ≫ f).app j) (hK₁ : ∀ j, SSet.ι₁ ≫ K.app j = 𝟙 _)
    (Y : J ⥤ SSet.{u}) : IsWeakEquivalence (mapSpace.precomp f Y) :=
  IsWeakEquivalence.of_homotopy_inverse _ (mapSpace.precomp g Y)
    { h := precompHomotopy K Y
      h₀ := (ι₀_precompHomotopy hK₀ Y).trans (precomp_comp g f Y)
      h₁ := (ι₁_precompHomotopy (f := 𝟙 X') hK₁ Y).trans (precomp_id X' Y)
      rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx }
    { h := precompHomotopy H Y
      h₀ := (ι₀_precompHomotopy hH₀ Y).trans (precomp_comp f g Y)
      h₁ := (ι₁_precompHomotopy (f := 𝟙 X) hH₁ Y).trans (precomp_id X Y)
      rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx }

end mapSpace

/-- A constant discrete diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_const (J : Type) [SmallCategory J] (T : Type u) :
    IsInjectivelyFibrant ((Functor.const J).obj (discreteSSet T)) := by
  intro A B i _ hi u
  let e : ∀ j, SSet.π₀ (A.obj j) ≃ SSet.π₀ (B.obj j) := fun j ↦
    Equiv.ofBijective _ (hi j).bijective_mapπ₀
  let φ : ∀ j, SSet.π₀ (B.obj j) → T := fun j c ↦
    SSet.π₀.lift (X := A.obj j) (fun x ↦ (u.app j).app _ x)
      (fun x y hxy ↦ eq_of_π₀_mk_eq (T := T) (by
        rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk (u.app j) y]
        exact congrArg _ (SSet.π₀.sound hxy))) ((e j).symm c)
  have hφ : ∀ j x, φ j (SSet.mapπ₀ (i.app j) (SSet.π₀.mk x)) = (u.app j).app _ x := fun j x ↦ by
    change SSet.π₀.lift _ _ ((e j).symm (e j (SSet.π₀.mk x))) = _
    rw [Equiv.symm_apply_apply]
    simp
  refine ⟨{ app := fun j ↦ toDiscrete (φ j), naturality := fun j k a ↦ ?_ }, ?_⟩
  · refine SSet.hom_ext fun l ↦ ?_
    ext x
    change φ k (SSet.π₀.mk (firstVertex ((B.map a).app l x))) = φ j (SSet.π₀.mk (firstVertex x))
    rw [show firstVertex ((B.map a).app l x) = (B.map a).app _ (firstVertex x) from
      (NatTrans.naturality_apply (B.map a) _ x).symm]
    obtain ⟨c, hc⟩ := (hi j).bijective_mapπ₀.2 (SSet.π₀.mk (firstVertex x))
    induction c with | mk y =>
    rw [← SSet.mapπ₀_mk (B.map a), ← hc, ← SSet.mapπ₀_comp_apply, ← i.naturality,
      SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk, hφ, hφ]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality a) (op ⦋0⦌)) y
  · refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ?_)
    ext x
    change φ j (SSet.π₀.mk (firstVertex ((i.app j).app l x))) = (u.app j).app l x
    rw [show firstVertex ((i.app j).app l x) = (i.app j).app _ (firstVertex x) from
      (NatTrans.naturality_apply (i.app j) _ x).symm, ← SSet.mapπ₀_mk, hφ]
    exact NatTrans.naturality_apply (u.app j) (SimplexCategory.const ⦋0⦌ l.unop 0).op x

/-- The value at a point of an element of a mapping space into a constant discrete diagram. -/
def evalConst {J : Type} [SmallCategory J] {X : J ⥤ SSet.{u}} {T : Type u} (j : J)
    (x : (X.obj j) _⦋0⦌) :
    mapSpace X ((Functor.const J).obj (discreteSSet T)) ⟶ discreteSSet T where
  app l := ↾fun φ ↦ (φ.app j).app l
    ((X.obj j).map (SimplexCategory.const l.unop ⦋0⦌ 0).op x,
      SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))
  naturality l l' a := by
    ext φ
    refine Eq.trans ?_ (NatTrans.naturality_apply (φ.app j) a _)
    refine congrArg ((φ.app j).app l') (Prod.ext ?_ (SSet.stdSimplex.objEquiv.injective ?_))
    · change (X.obj j).map _ x = (X.obj j).map a ((X.obj j).map _ x)
      rw [← Functor.map_comp_apply]
      rfl
    · exact (Category.id_comp a.unop).trans (Category.comp_id a.unop).symm

/-- The contraction of the nerve of the indiscrete category on two objects. -/
noncomputable def codiscreteContraction :
    nerve (Codiscrete Bool) ⊗ Δ[1] ⟶ nerve (Codiscrete Bool) :=
  codiscreteSpace.lift fun p ↦
    if SSet.stdSimplex.asOrderHom p.2 0 = 0 then false else Codiscrete.equivFun p.1 0

theorem ι₀_codiscreteContraction :
    SSet.ι₀ ≫ codiscreteContraction = SSet.const (Codiscrete.equivFun.symm fun _ ↦ false) :=
  codiscreteSpace.hom_ext (funext fun x ↦ by
    rw [codiscreteSpace.vertices_comp, codiscreteContraction, codiscreteSpace.vertices_lift]
    rfl)

theorem ι₁_codiscreteContraction : SSet.ι₁ ≫ codiscreteContraction = 𝟙 _ :=
  codiscreteSpace.hom_ext (funext fun x ↦ by
    rw [codiscreteSpace.vertices_comp, codiscreteContraction, codiscreteSpace.vertices_lift]
    rfl)

/-- The map to a discrete point. -/
abbrev toPoint (K : SSet.{u}) : K ⟶ discreteSSet PUnit.{u + 1} where
  app l := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

/-- Restriction along the projection of a contractible space, as constant diagrams, is a weak
equivalence of mapping spaces. -/
theorem isWeakEquivalence_precomp_toPoint (J : Type) [SmallCategory J] {K : SSet.{u}}
    (v : K _⦋0⦌) (H : K ⊗ Δ[1] ⟶ K) (h₀ : SSet.ι₀ ≫ H = SSet.const v) (h₁ : SSet.ι₁ ≫ H = 𝟙 K)
    (Y : J ⥤ SSet.{u}) :
    IsWeakEquivalence (mapSpace.precomp ((Functor.const J).map (toPoint K)) Y) :=
  mapSpace.isWeakEquivalence_precomp (g := (Functor.const J).map (SSet.const v))
    { app := fun _ ↦ H, naturality := fun i j a ↦ by simp }
    { app := fun _ ↦ fst _ _, naturality := fun i j a ↦ by simp }
    (fun _ ↦ h₀.trans (by ext; rfl)) (fun _ ↦ h₁)
    (fun _ ↦ by ext; rfl) (fun _ ↦ by simp) Y

end Canon
