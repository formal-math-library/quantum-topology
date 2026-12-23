import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ValueCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.StableMap
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended

/-!
# Composite algebras as left extended sections

A cocone in the value at a multi-simplex with tensor stable components in the cells stays a colimit
along all maps out of that multi-simplex. A section over the maps into `k` is left extended from
the cellular maps when, at each map, the cylinder of the cellular maps actively under it stays a
colimit along all arrows out of it, and conversely a left extended section is composite.

## Main results

* `Canon.isColimitCylinder_map_of_cells`
* `Canon.NerveSection.isLeftExtended_of_valueCylinder`
* `Canon.NerveSection.IsLeftExtended.isCompositeAlgebra`
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst lift)

universe u

namespace Canon

open MultiSimplex EnMonoidalQuasicategory

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n}

/-- A cocone in the value at `l` with tensor stable components in the cells is sent to a colimit
along every map into `l`. -/
theorem isColimitCylinder_map_of_cells {J : Type} [SmallCategory J]
    (hJ : IsWeakEquivalence (terminal.from (nerve J)))
    (hΔ : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (Functor.diag J)))))
    {l m : MultiSimplex n}
    {k : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1] ⟶ C.diagram.obj (op l)}
    {z : (C.diagram.obj (op l)) _⦋0⦌} (hk : SSet.ι₁ ≫ k = SSet.const z)
    (h : ∀ c : Cell l, C.IsTensorStable (k ≫ C.diagram.map (cellMap c).op)
      ((C.diagram.map (cellMap c).op).app _ z))
    (g : m ⟶ l) :
    SSet.IsColimitCylinder (k ≫ C.diagram.map g.op) ((C.diagram.map g.op).app _ z) := by
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  have hkm : SSet.ι₁ ≫ k ≫ C.diagram.map g.op =
      SSet.const ((C.diagram.map g.op).app _ z) := by
    rw [← Category.assoc, hk, SSet.const_comp]
  have := C.isQuasicategory (op m)
  refine SSet.IsColimitCylinder.of_pi (C.segal m) hkm fun c ↦ ?_
  let f := cellMap c ≫ g
  have hc : (Pi.lift fun c : Cell m ↦ C.diagram.map (cellMap c).op) ≫ Pi.π _ c =
      C.diagram.map (cellMap c).op := Pi.lift_π _ _
  have he : C.diagram.map g.op ≫ C.diagram.map (cellMap c).op = C.diagram.map f.op := by
    rw [← Functor.map_comp]
    rfl
  rw [hc, Category.assoc, he, show (C.diagram.map (cellMap c).op).app _
    ((C.diagram.map g.op).app _ z) = (C.diagram.map f.op).app _ z from
      congrArg (fun q ↦ q.app (op ⦋0⦌) z) he]
  exact (IsTensorStable.unitCellMap hJ hΔ hk h f).1

namespace NerveSection

variable {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}
  (s : NerveSection (nerveMap (Over.forget k).op) F)

/-- The functor of the cellular maps actively under `d` into all cellular maps under it, on the
cylinders. -/
theorem prod_ι_comp_commaProj (d : (Over k)ᵒᵖ) :
    (𝟭 (Fin 2)).prod (activeUnder d).ι ⋙ commaProj (cellularOver k).ι.op d =
      valueCylinder d ⋙ Over.forget d := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 =>
      refine heq_of_eq ?_
      show x.obj.hom ≫ 𝟙 d = ((valueTransform d).app x).left ≫ 𝟙 d
      exact congrArg (· ≫ 𝟙 d) ((Over.w ((valueTransform d).app x)).symm.trans
        (Category.comp_id _))
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => rfl

/-- The cylinder over all cellular maps under `d` restricts to the one over those actively under
it. -/
theorem whiskerRight_commaCylinder (d : (Over k)ᵒᵖ) (c : (MultiSimplex n)ᵒᵖ)
    (h : op d.unop.left ⟶ c)
    (β : commaProj (cellularOver k).ι.op d ⋙ (Over.forget k).op ⟶ (Functor.const _).obj c)
    (hβ : ∀ x : CostructuredArrow (cellularOver k).ι.op d, HEq (β.app (1, x)) h) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap (activeUnder d).ι) ▷ Δ[1] ≫ nerveCylinder _ ≫
        pushforwardNerve (G := commaProj (cellularOver k).ι.op d ⋙ (Over.forget k).op)
          (s.pullback (nerveMap (commaProj (cellularOver k).ι.op d))) β =
      s.valueCylinderMap d ≫ F.map h := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, e⟩ ↦ ?_
  let x : ComposableArrows (Fin 2 × (activeUnder d).FullSubcategory) m.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor σ.down
  have key : ∀ (y y' : ComposableArrows (Over k)ᵒᵖ m.unop.len), y = y' →
      ∀ (a : op y.right.unop.left ⟶ c) (a' : op y'.right.unop.left ⟶ c),
      HEq a a' → (F.map a).app m (s.app y) = (F.map a').app m (s.app y') := by
    rintro y _ rfl a a' h
    rw [eq_of_heq h]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp
    ((overTransform d).app ((valueCylinder d).obj x.right)) h) m)
      (s.app (show ComposableArrows (Over k)ᵒᵖ m.unop.len from
        x ⋙ valueCylinder d ⋙ Over.forget d)))
  refine key (x ⋙ (𝟭 (Fin 2)).prod (activeUnder d).ι ⋙ commaProj (cellularOver k).ι.op d)
    (x ⋙ valueCylinder d ⋙ Over.forget d) (congrArg (x ⋙ ·) (prod_ι_comp_commaProj d))
    (β.app (((𝟭 (Fin 2)).prod (activeUnder d).ι).obj x.right)) _ ?_
  suffices hp : ∀ p, HEq (β.app (((𝟭 (Fin 2)).prod (activeUnder d).ι).obj p))
      ((overTransform d).app ((valueCylinder d).obj p) ≫ h) from hp x.right
  rintro ⟨i, X⟩
  match i with
  | 0 =>
    have hn := β.naturality (X := ((0 : Fin 2), X.obj)) (Y := ((1 : Fin 2), X.obj))
      ((homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 _))
    refine heq_of_eq ((Category.comp_id _).symm.trans (hn.symm.trans ?_))
    refine congrArg₂ (· ≫ ·) (congrArg (Over.forget k).op.map ?_) (eq_of_heq (hβ X.obj))
    exact Category.comp_id _
  | 1 => exact (hβ X.obj).trans (heq_of_eq (Category.id_comp h).symm)

/-- The cylinder over all cellular maps under `d` ends constantly at the value at `d`. -/
theorem ι₁_commaCylinder (d : (Over k)ᵒᵖ) (c : (MultiSimplex n)ᵒᵖ)
    (h : op d.unop.left ⟶ c)
    (β : commaProj (cellularOver k).ι.op d ⋙ (Over.forget k).op ⟶ (Functor.const _).obj c)
    (hβ : ∀ x : CostructuredArrow (cellularOver k).ι.op d, HEq (β.app (1, x)) h) :
    SSet.ι₁ ≫ nerveCylinder _ ≫
        pushforwardNerve (G := commaProj (cellularOver k).ι.op d ⋙ (Over.forget k).op)
          (s.pullback (nerveMap (commaProj (cellularOver k).ι.op d))) β =
      SSet.const ((F.map h).app _ (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d))) := by
  let pt : Discrete PUnit.{1} ⥤ (Over k)ᵒᵖ := (Functor.const _).obj d
  let T := pushforwardNerve (G := pt ⋙ (Over.forget k).op) (s.pullback (nerveMap pt))
    ({ app := fun _ ↦ h
       naturality := fun _ _ _ ↦ by
        exact ((congrArg (· ≫ h) ((Over.forget k).op.map_id d)).trans (Category.id_comp h)).trans
          (Category.comp_id h).symm } : pt ⋙ (Over.forget k).op ⟶ (Functor.const _).obj c)
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  let x : ComposableArrows (Fin 2 × CostructuredArrow (cellularOver k).ι.op d) m.unop.len :=
    ((nerveCylinder _).app m ((SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]).app m σ)).down
  let y : ComposableArrows (Discrete PUnit.{1}) m.unop.len := (Functor.const _).obj ⟨⟨⟩⟩
  have key : ∀ (a b : ComposableArrows (Over k)ᵒᵖ m.unop.len), a = b →
      ∀ (f : op a.right.unop.left ⟶ c) (f' : op b.right.unop.left ⟶ c),
      HEq f f' → (F.map f).app m (s.app a) = (F.map f').app m (s.app b) := by
    rintro a _ rfl f f' hf
    rw [eq_of_heq hf]
  have e : x ⋙ commaProj (cellularOver k).ι.op d = y ⋙ pt :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i j f ↦ heq_of_eq (Category.id_comp _)
  refine Eq.trans (key (x ⋙ commaProj (cellularOver k).ι.op d) (y ⋙ pt) e _ h (hβ _)) ?_
  refine (app_eq_map_const T ⟨y⟩ ⟨⟨⟩⟩ (fun _ ↦ rfl) fun _ ↦ Subsingleton.elim _ _).trans ?_
  rfl

/-- A section is left extended from the cellular maps when the cylinders of the cellular maps
actively under each map stay colimits along all maps. -/
theorem isLeftExtended_of_valueCylinder (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (hv : ∀ (d : (Over k)ᵒᵖ) (c : (MultiSimplex n)ᵒᵖ) (h : op d.unop.left ⟶ c),
      SSet.IsColimitCylinder (s.valueCylinderMap d ≫ F.map h)
        ((F.map h).app _ (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)))) :
    s.IsLeftExtended (cellularOver k).ι.op := by
  intro d c h β hβ
  have := hF c
  have hh := hv d c h
  rw [← whiskerRight_commaCylinder s d c h β hβ] at hh
  exact ((SSet.IsColimitCylinder.precomp_iff
    (s.ι₁_commaCylinder d c h β hβ) _ fun H H' ↦
    SSet.coconeSpace_o.isColimitCocone_reindex_final _
      (isWeakEquivalence_nerve_activeUnder (d := d)) H H').1 hh).exists_homotopy

/-- A section left extended from the cellular maps is composite. -/
theorem IsLeftExtended.isCompositeAlgebra {s : NerveSection (nerveMap (Over.forget k).op) F}
    (hF : ∀ c, SSet.Quasicategory (F.obj c)) (hs : s.IsLeftExtended (cellularOver k).ι.op) :
    IsCompositeAlgebra s := fun φ ↦ by
  let d : (Over k)ᵒᵖ := op (Over.mk φ)
  have := hF (op (one n))
  let h : op d.unop.left ⟶ op (one n) := (endsMap (one n)).op
  let K := CostructuredArrow (cellularOver k).ι.op d
  let α : CostructuredArrow.proj (cellularOver k).ι.op d ⋙ (cellularOver k).ι.op ⟶
      (Functor.const K).obj d :=
    { app := fun x ↦ x.hom
      naturality := fun _ _ f ↦ (CostructuredArrow.w f).trans (Category.comp_id _).symm }
  let γ : commaProj (cellularOver k).ι.op d ⟶ (Functor.const (Fin 2 × K)).obj d := mk₁ToConst α
  let h₂ : (Functor.const (Fin 2 × K)).obj d ⋙ (Over.forget k).op ⟶
      (Functor.const (Fin 2 × K)).obj (op (one n)) :=
    { app := fun _ ↦ h
      naturality := fun _ _ _ ↦ (congrArg (· ≫ h) ((Over.forget k).op.map_id d)).trans
        ((Category.id_comp h).trans (Category.comp_id h).symm) }
  let β := Functor.whiskerRight γ (Over.forget k).op ≫ h₂
  have hβ : ∀ x : K, HEq (β.app (1, x)) h := fun x ↦
    heq_of_eq ((congrArg (· ≫ h) ((Over.forget k).op.map_id d)).trans (Category.id_comp h))
  obtain ⟨H, hH, hz⟩ := hs d (op (one n)) h β hβ
  have hc : SSet.IsColimitCylinder (nerveCylinder _ ≫ pushforwardNerve
      (G := commaProj (cellularOver k).ι.op d ⋙ (Over.forget k).op)
      (s.pullback (nerveMap (commaProj (cellularOver k).ι.op d))) β)
      ((F.map h).app _ (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d))) := ⟨_, H, hH, hz⟩
  have hv := hc.precomp (SSet.uliftFunctor.{u, 0}.map (nerveMap (activeUnder d).ι)) fun H H' ↦
    SSet.coconeSpace_o.isColimitCocone_reindex_final _
      (isWeakEquivalence_nerve_activeUnder (d := d)) H H'
  rw [s.whiskerRight_commaCylinder d _ h β hβ, show s.valueCylinderMap d ≫ F.map h =
    s.cylinderMap (activeCylinder d) from s.valueCylinderMap_endsMap d] at hv
  have hb := hv.precomp (SSet.uliftFunctor.{u, 0}.map (nerveMap (barUnder φ))) fun H H' ↦
    SSet.coconeSpace_o.isColimitCocone_reindex_final _
      (fun l ↦ isWeakEquivalence_nerve_structuredArrow_of_isEquivalence _ l) H H'
  rw [NerveSection.whiskerRight_cylinderMap, ← barCylinder_eq, cylinderMap_barCylinder] at hb
  obtain ⟨H', hH', hz'⟩ := hb.exists_homotopy
  exact ⟨_, H', hH', hz'⟩

end NerveSection

end Canon
