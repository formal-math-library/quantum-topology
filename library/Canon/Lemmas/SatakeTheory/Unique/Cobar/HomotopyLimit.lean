import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyLifting
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.Limits.LimitHomotopyCategory
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.SatakeTheory.Unique.Cobar.FinalCriterion

/-!
# Limits read in homotopy categories

A cone in a quasicategory is a limit as soon as the constant families of cones that it gives are
limits in the homotopy categories of families, that is, universal arrows from constant diagrams.  No
limit has to exist for this.

## Main definition and results

* `SatakeTheory.IsHomotopyLimit`: limits in the homotopy category.
* `SatakeTheory.isHomotopyLimit_iff`: they are universal arrows from constant diagrams.
* `SatakeTheory.isFinalCone_of_isHomotopyLimit`: limits from those of families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (cls component)

noncomputable section

namespace SatakeTheory

variable {K D : SSet.{u}}

/-- A cone is a **limit in homotopy categories** if every cone over the same diagram factors
through it, by a map of apexes that is unique up to homotopy. -/
structure IsHomotopyLimit (h : K ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌) : Prop where
  /-- Cones factor. -/
  exists_prism {a : D _⦋0⦌} (c : K ⊗ Δ[1] ⟶ D) (c₀ : ι₀ ≫ c = SSet.const a)
    (c₁ : ι₁ ≫ c = ι₁ ≫ h) : ∃ (e : Edge a x) (σ : K ⊗ Δ[2] ⟶ D),
      K ◁ SSet.stdSimplex.δ 2 ≫ σ = constEdge K e ∧ K ◁ SSet.stdSimplex.δ 0 ≫ σ = h ∧
        K ◁ SSet.stdSimplex.δ 1 ≫ σ = c
  /-- The factor is unique up to homotopy. -/
  homMk_eq {a : D _⦋0⦌} (e e' : Edge a x) (σ σ' : K ⊗ Δ[2] ⟶ D)
    (h₂ : K ◁ SSet.stdSimplex.δ 2 ≫ σ = constEdge K e)
    (h₂' : K ◁ SSet.stdSimplex.δ 2 ≫ σ' = constEdge K e')
    (h₀ : K ◁ SSet.stdSimplex.δ 0 ≫ σ = h) (h₀' : K ◁ SSet.stdSimplex.δ 0 ≫ σ' = h)
    (h₁ : K ◁ SSet.stdSimplex.δ 1 ≫ σ = K ◁ SSet.stdSimplex.δ 1 ≫ σ') :
      HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated

/-- The start of the edge of maps given by a cylinder. -/
theorem δ_one_yonedaEquiv_curry (c : K ⊗ Δ[1] ⟶ D) :
    ((ihom K).obj D).δ 1 (SSet.yonedaEquiv (MonoidalClosed.curry c)) = diagramVertex (ι₀ ≫ c) := by
  rw [← yonedaEquiv_δ_comp, ← MonoidalClosed.curry_natural_left, whiskerLeft_δ_one_eq,
    Category.assoc]
  rfl

/-- The end of the edge of maps given by a cylinder. -/
theorem δ_zero_yonedaEquiv_curry (c : K ⊗ Δ[1] ⟶ D) :
    ((ihom K).obj D).δ 0 (SSet.yonedaEquiv (MonoidalClosed.curry c)) = diagramVertex (ι₁ ≫ c) := by
  rw [← yonedaEquiv_δ_comp, ← MonoidalClosed.curry_natural_left, whiskerLeft_δ_zero_eq,
    Category.assoc]
  rfl

/-- The edge of constant maps at an edge. -/
theorem constFunctor_app_edge_eq {a x : D _⦋0⦌} (e : Edge a x) :
    (constFunctor K D).app _ e.edge = SSet.yonedaEquiv (MonoidalClosed.curry (constEdge K e)) := by
  rw [constEdge, ← whiskerLeft_snd, MonoidalClosed.curry_natural_left, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]

/-- The constant map at a vertex. -/
theorem constFunctor_app_eq_diagramVertex (a : D _⦋0⦌) :
    (constFunctor K D).app _ a = diagramVertex (SSet.const a) := by
  rw [← ι₀_constEdge (Edge.id a), ← δ_one_yonedaEquiv_curry, ← constFunctor_app_edge_eq]
  exact ((Edge.id a).map (constFunctor K D)).src_eq.symm

/-- The ends of the composite side of a prism. -/
theorem ι_comp_face_one {a x : D _⦋0⦌} {e : Edge a x} {h : K ⊗ Δ[1] ⟶ D} {σ : K ⊗ Δ[2] ⟶ D}
    (h₂ : K ◁ SSet.stdSimplex.δ 2 ≫ σ = constEdge K e) (h₀ : K ◁ SSet.stdSimplex.δ 0 ≫ σ = h) :
    ι₀ ≫ K ◁ SSet.stdSimplex.δ 1 ≫ σ = SSet.const a ∧
      ι₁ ≫ K ◁ SSet.stdSimplex.δ 1 ≫ σ = ι₁ ≫ h :=
  ⟨by rw [← ι₀_constEdge e, ← h₂, ← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc],
    by rw [← h₀, ← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc]⟩

variable [Quasicategory D]

/-- Factorisations through a cone are composites in the homotopy category of maps. -/
theorem homMk_map_constFunctor_comp_iff {a x : D _⦋0⦌} (e : Edge a x)
    {w : ((ihom K).obj D) _⦋0⦌} {h c : K ⊗ Δ[1] ⟶ D} (η : Edge ((constFunctor K D).app _ x) w)
    (hη : η.edge = SSet.yonedaEquiv (MonoidalClosed.curry h))
    (γ : Edge ((constFunctor K D).app _ a) w)
    (hγ : γ.edge = SSet.yonedaEquiv (MonoidalClosed.curry c)) :
    HomotopyCategory.homMk (e.map (constFunctor K D)).toTruncated ≫
        HomotopyCategory.homMk η.toTruncated = HomotopyCategory.homMk γ.toTruncated ↔
      ∃ σ : K ⊗ Δ[2] ⟶ D, K ◁ SSet.stdSimplex.δ 2 ≫ σ = constEdge K e ∧
        K ◁ SSet.stdSimplex.δ 0 ≫ σ = h ∧ K ◁ SSet.stdSimplex.δ 1 ≫ σ = c := by
  have he : (e.map (constFunctor K D)).edge = _ := constFunctor_app_edge_eq e
  have key : ∀ (i : Fin 3) (σ : K ⊗ Δ[2] ⟶ D) (b : K ⊗ Δ[1] ⟶ D),
      ((ihom K).obj D).δ i (SSet.yonedaEquiv (MonoidalClosed.curry σ)) =
        SSet.yonedaEquiv (MonoidalClosed.curry b) ↔ K ◁ SSet.stdSimplex.δ i ≫ σ = b :=
    fun i σ b => by
      rw [← yonedaEquiv_δ_comp, ← MonoidalClosed.curry_natural_left,
        SSet.yonedaEquiv.apply_eq_iff_eq, MonoidalClosed.curry_injective.eq_iff]
  rw [← TwoCells.nonempty_compStruct_iff]
  refine ⟨fun ⟨s⟩ => ?_, fun ⟨σ, h₂, h₀, h₁⟩ => ?_⟩
  · obtain ⟨σ, hσ⟩ : ∃ σ : K ⊗ Δ[2] ⟶ D,
        SSet.yonedaEquiv (MonoidalClosed.curry σ) = s.simplex :=
      ⟨MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s.simplex), by
        rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]⟩
    refine ⟨σ, (key _ _ _).1 ?_, (key _ _ _).1 ?_, (key _ _ _).1 ?_⟩
    · rw [hσ, s.d₂, he]
    · rw [hσ, s.d₀, hη]
    · rw [hσ, s.d₁, hγ]
  · exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (MonoidalClosed.curry σ))
      (((key _ _ _).2 h₂).trans he.symm) (((key _ _ _).2 h₀).trans hη.symm)
      (((key _ _ _).2 h₁).trans hγ.symm)⟩

/-- **Limits in homotopy categories are universal arrows** from constant diagrams. -/
theorem isHomotopyLimit_iff {x : D _⦋0⦌} {w : ((ihom K).obj D) _⦋0⦌} {h : K ⊗ Δ[1] ⟶ D}
    (η : Edge ((constFunctor K D).app _ x) w)
    (hη : η.edge = SSet.yonedaEquiv (MonoidalClosed.curry h)) :
    IsHomotopyLimit h x ↔ ∀ a : hoFunctor.obj D, Function.Bijective fun f : a ⟶
      HomotopyCategory.mk (V := (truncation 2).obj D) x =>
        (hoFunctor.map (constFunctor K D)).toFunctor.map f ≫
          HomotopyCategory.homMk η.toTruncated := by
  have hw : w = diagramVertex (ι₁ ≫ h) := by rw [← δ_zero_yonedaEquiv_curry, ← hη, η.tgt_eq]
  -- cones are arrows from constant diagrams
  have edge : ∀ {a : D _⦋0⦌} {c : K ⊗ Δ[1] ⟶ D}, ι₀ ≫ c = SSet.const a → ι₁ ≫ c = ι₁ ≫ h →
      ∃ γ : Edge ((constFunctor K D).app _ a) w,
        γ.edge = SSet.yonedaEquiv (MonoidalClosed.curry c) := fun {a c} c₀ c₁ =>
    ⟨Edge.mk _ (by rw [δ_one_yonedaEquiv_curry, c₀, constFunctor_app_eq_diagramVertex])
      (by rw [δ_zero_yonedaEquiv_curry, c₁, hw]), rfl⟩
  refine ⟨fun hh a => ?_, fun hh => ⟨fun {a} c c₀ c₁ => ?_,
    fun {a} e e' σ σ' h₂ h₂' h₀ h₀' h₁ => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective (V := (truncation 2).obj D) a
    have key : ∀ m : HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj D))
        ((constFunctor K D).app _ a) ⟶ HomotopyCategory.mk w,
        ∃ (c : K ⊗ Δ[1] ⟶ D) (γ : Edge ((constFunctor K D).app _ a) w),
          γ.edge = SSet.yonedaEquiv (MonoidalClosed.curry c) ∧ ι₀ ≫ c = SSet.const a ∧
            ι₁ ≫ c = ι₁ ≫ h ∧ HomotopyCategory.homMk γ.toTruncated = m := fun m => by
      obtain ⟨γ, rfl⟩ := TwoCells.exists_homMk_eq m
      have hγ : γ.edge = SSet.yonedaEquiv (MonoidalClosed.curry
          (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm γ.edge))) := by
        rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
      refine ⟨_, γ, hγ, diagramVertex_injective ?_, diagramVertex_injective ?_, rfl⟩
      · rw [← δ_one_yonedaEquiv_curry, ← hγ, γ.src_eq]
        exact constFunctor_app_eq_diagramVertex a
      · rw [← δ_zero_yonedaEquiv_curry, ← hγ, γ.tgt_eq, hw]
    refine ⟨fun f f' hf => ?_, fun m => ?_⟩
    · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
      obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq f'
      obtain ⟨c, γ, hγ, c₀, c₁, hm⟩ := key (HomotopyCategory.homMk
        (e.map (constFunctor K D)).toTruncated ≫ HomotopyCategory.homMk η.toTruncated)
      obtain ⟨σ, h₂, h₀, h₁⟩ := (homMk_map_constFunctor_comp_iff e η hη γ hγ).1 hm.symm
      obtain ⟨σ', h₂', h₀', h₁'⟩ := (homMk_map_constFunctor_comp_iff e' η hη γ hγ).1
        (hf.symm.trans hm.symm)
      exact hh.homMk_eq e e' σ σ' h₂ h₂' h₀ h₀' (h₁.trans h₁'.symm)
    · obtain ⟨c, γ, hγ, c₀, c₁, rfl⟩ := key m
      obtain ⟨e, σ, h₂, h₀, h₁⟩ := hh.exists_prism c c₀ c₁
      exact ⟨HomotopyCategory.homMk e.toTruncated,
        (homMk_map_constFunctor_comp_iff e η hη γ hγ).2 ⟨σ, h₂, h₀, h₁⟩⟩
  · obtain ⟨γ, hγ⟩ := edge c₀ c₁
    obtain ⟨f, hf⟩ := (hh (HomotopyCategory.mk (V := (truncation 2).obj D) a)).2
      (HomotopyCategory.homMk γ.toTruncated)
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    exact ⟨e, (homMk_map_constFunctor_comp_iff e η hη γ hγ).1 hf⟩
  · obtain ⟨γ, hγ⟩ := edge (ι_comp_face_one h₂ h₀).1 (ι_comp_face_one h₂ h₀).2
    exact (hh _).1 (((homMk_map_constFunctor_comp_iff e η hη γ hγ).2 ⟨σ, h₂, h₀, rfl⟩).trans
      ((homMk_map_constFunctor_comp_iff e' η hη γ hγ).2 ⟨σ', h₂', h₀', h₁.symm⟩).symm)

/-- Limit cones are limits in homotopy categories. -/
theorem isHomotopyLimit_of_isFinalCone {h : K ⊗ Δ[1] ⟶ D} {x : D _⦋0⦌} (hh : IsFinalCone h x)
    (h₀ : ι₀ ≫ h = SSet.const x) : IsHomotopyLimit h x where
  exists_prism c c₀ c₁ := by
    obtain ⟨e, he⟩ := hh.exists_constCls_comp_cls_eq h₀ rfl (cls c c₀ c₁)
    exact ⟨e, (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 he⟩
  homMk_eq e e' σ σ' h₂ h₂' hσ hσ' h₁ := by
    obtain ⟨c₀, c₁⟩ := ι_comp_face_one h₂ hσ
    exact hh.homMk_eq_of_constCls_comp_eq h₀ rfl e e'
      (((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ c₀ c₁).2 ⟨σ, h₂, hσ, rfl⟩).trans
        ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ c₀ c₁).2 ⟨σ', h₂', hσ', h₁.symm⟩).symm)

/-- **Limits in the homotopy categories of all families are limits.** -/
theorem isFinalCone_of_isHomotopyLimit {h : K ⊗ Δ[1] ⟶ D} {x : D _⦋0⦌}
    (h₀ : ι₀ ≫ h = SSet.const x) (hD : IsHomotopyLimit h x)
    (hZ : ∀ Z : SSet.{u}, IsHomotopyLimit (h ≫ constFunctor Z D) ((constFunctor Z D).app _ x)) :
    IsFinalCone h x := by
  let Z := coneSpace (ι₁ ≫ h)
  let a : Z ⟶ D := pullback.snd _ _
  let g : (K ⊗ Z) ⊗ Δ[1] ⟶ D := coneSpaceCylinder (𝟙 Z)
  have g₀ : ι₀ ≫ g = snd K Z ≫ a := by rw [ι₀_coneSpaceCylinder, Category.id_comp]
  have g₁ : ι₁ ≫ g = fst K Z ≫ ι₁ ≫ h := ι₁_coneSpaceCylinder _
  -- the universal family of cones factors
  let r (n : ℕ) : (K ⊗ Z) ⊗ (Δ[n] : SSet.{u}) ⟶ Z ⊗ (K ⊗ Δ[n]) :=
    lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _))
  let s : Z ⊗ (K ⊗ Δ[1]) ⟶ (K ⊗ Z) ⊗ Δ[1] :=
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)
  obtain ⟨e, σ, s₂, s₀, s₁⟩ := (hZ Z).exists_prism (a := diagramVertex a)
    (MonoidalClosed.curry (s ≫ g)) (MonoidalClosed.uncurry_injective (by
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      refine (congrArg (lift (snd Z K) (fst Z K) ≫ ·) g₀).trans ?_
      ext d ⟨z, k⟩
      rfl))
      (MonoidalClosed.uncurry_injective (by
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        exact congrArg (lift (snd Z K) (fst Z K) ≫ ·) g₁))
  let f : Z ⊗ Δ[1] ⟶ D := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)
  have hf : e.edge = SSet.yonedaEquiv (MonoidalClosed.curry f) := by
    rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
  have f₀ : ι₀ ≫ f = a := diagramVertex_injective (by
    rw [← δ_one_yonedaEquiv_curry, ← hf, e.src_eq])
  have f₁ : ι₁ ≫ f = SSet.const x := diagramVertex_injective (by
    rw [← δ_zero_yonedaEquiv_curry, ← hf, e.tgt_eq, constFunctor_app_eq_diagramVertex])
  have face : ∀ i : Fin 3, (K ⊗ Z) ◁ SSet.stdSimplex.δ i ≫ r 2 ≫ MonoidalClosed.uncurry σ =
      r 1 ≫ MonoidalClosed.uncurry (K ◁ SSet.stdSimplex.δ i ≫ σ) := fun i => by
    rw [MonoidalClosed.uncurry_natural_left]
    rfl
  have F₂ : (K ⊗ Z) ◁ SSet.stdSimplex.δ 2 ≫ r 2 ≫ MonoidalClosed.uncurry σ =
      snd K Z ▷ Δ[1] ≫ f := by
    rw [face, s₂, constEdge, MonoidalClosed.uncurry_natural_left]
    rfl
  have F₀ : (K ⊗ Z) ◁ SSet.stdSimplex.δ 0 ≫ r 2 ≫ MonoidalClosed.uncurry σ =
      fst K Z ▷ Δ[1] ≫ h := by
    rw [face, s₀, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    rfl
  have F₁ : (K ⊗ Z) ◁ SSet.stdSimplex.δ 1 ≫ r 2 ≫ MonoidalClosed.uncurry σ = g := by
    rw [face, s₁, MonoidalClosed.uncurry_curry]
    rfl
  refine isFinalCone_of_factor h h₀ rfl f f₀ f₁
    ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨_, F₂, F₀, F₁⟩) fun c hc hx => ?_
  -- the factor is the identity at the cone itself
  let e' : Edge x x := (component f f₀ f₁ c).ofEq hx (SSet.const_app_vertex x c)
  obtain ⟨σ₀, S₂, S₀, S₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ h₀ rfl h₀ rfl).1
    ((congrArg (· ≫ cls h h₀ rfl) (constCls_id K x)).trans (Category.id_comp _))
  have key : ∀ i : Fin 3, K ◁ SSet.stdSimplex.δ i ≫ lift (𝟙 K) (SSet.const c) ▷ Δ[2] ≫ r 2 ≫
      MonoidalClosed.uncurry σ = lift (𝟙 K) (SSet.const c) ▷ Δ[1] ≫
        (K ⊗ Z) ◁ SSet.stdSimplex.δ i ≫ r 2 ≫ MonoidalClosed.uncurry σ := fun i => by
    rw [← whisker_exchange_assoc]
  have hid := hD.homMk_eq e' (Edge.id x)
      (lift (𝟙 K) (SSet.const c) ▷ Δ[2] ≫ r 2 ≫ MonoidalClosed.uncurry σ) σ₀ (by
        rw [key, F₂]
        exact congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_apply
          (lift (SSet.const c) (𝟙 Δ[1]) ≫ f)).symm) S₂ (by
        rw [key, F₀, ← comp_whiskerRight_assoc, lift_fst, id_whiskerRight, Category.id_comp]) S₀ (by
        rw [key, F₁, S₁]
        exact (coneCylinder_app (𝟙 Z) c).symm.trans hc)
  have hiso : IsIso (HomotopyCategory.homMk e'.toTruncated) := by
    rw [hid]
    exact (HomotopyCategory.homMk_id (V := (truncation 2).obj D) x) ▸ inferInstance
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hiso
  exact isInvertibleEdge_of_edge_eq (f := e') rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end SatakeTheory

end
