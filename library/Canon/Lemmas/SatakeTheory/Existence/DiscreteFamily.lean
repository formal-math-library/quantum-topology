import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.OverObjectsFibre
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceSpheres

/-!
# Discrete mapping spaces in a family

Let `q : D ⟶ N(B)` be a coCartesian fibration.  The arrows from an object `x` to an object `y` over
an arrow `m` of `B` are the arrows of a fibre from the transport of `x` along `m` to `y`.  So
spheres of dimension at least one in the mapping space from `x` to `y` fill as soon as they do in
the fibre, for the transports of `x` along all arrows.

## Main results

* `SatakeTheory.nerve_sphere_eq_const`: such a sphere lies over one arrow.
* `SatakeTheory.exists_filler_mapSpace_of_fibre`: it fills.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory

namespace SatakeTheory

variable {B : Type u} [Category.{v} B]

/-- A sphere of dimension at least one in a mapping space of the nerve of a category is constant. -/
theorem nerve_sphere_eq_const {a b : (nerve B : SSet.{max u v}) _⦋0⦌} {n : ℕ}
    (g : (∂Δ[n + 2] : SSet.{max u v}) ⟶ (nerve B).mapSpace a b)
    (k₀ : (∂Δ[n + 2] : SSet.{max u v}) _⦋0⦌) : g = SSet.const (g.app _ k₀) := by
  have key : ∀ {m : ℕ} (w : (Δ[m] : SSet.{max u v}) ⟶ (∂Δ[n + 2] : SSet.{max u v})) (v : Δ[m] _⦋0⦌),
      w ≫ g = SSet.const (g.app _ (w.app _ v)) := fun w v => by
    refine (nerveMapSpace_eq_from_comp (w ≫ g) v).trans ?_
    rw [const_comp, comp_const]
    rfl
  have hle : ∀ (i j : Fin (n + 3)) (hi hj), i ≤ j →
      g.app _ (⟨stdSimplex.obj₀Equiv.symm i, hi⟩ : (∂Δ[n + 2] : SSet.{max u v}) _⦋0⦌) =
        g.app _ ⟨stdSimplex.obj₀Equiv.symm j, hj⟩ := fun i j hi hj h => by
    let w : (Δ[1] : SSet.{max u v}) ⟶ (∂Δ[n + 2] : SSet.{max u v}) :=
      yonedaEquiv.symm ⟨stdSimplex.edge (n + 2) i j h, boundary_edge_mem i j h⟩
    have h₀ : w.app _ (stdSimplex.obj₀Equiv.symm 0) = ⟨stdSimplex.obj₀Equiv.symm i, hi⟩ := by
      apply Subtype.ext; ext l; fin_cases l; rfl
    have h₁ : w.app _ (stdSimplex.obj₀Equiv.symm 1) = ⟨stdSimplex.obj₀Equiv.symm j, hj⟩ := by
      apply Subtype.ext; ext l; fin_cases l; rfl
    have e := congrArg (fun f : (Δ[1] : SSet.{max u v}) ⟶ _ =>
      f.app _ (stdSimplex.obj₀Equiv.symm 1)) (key w (stdSimplex.obj₀Equiv.symm 0))
    rw [← h₀, ← h₁]
    exact (SSet.const_app_vertex _ _).symm.trans e.symm
  have hv : ∀ k, g.app _ k = g.app _ k₀ := by
    rintro ⟨k, hk⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    obtain ⟨k₀, hk₀⟩ := k₀
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k₀
    exact (le_total i j).elim (hle i j _ _) fun h => (hle j i _ _ h).symm
  ext ⟨d⟩ k
  induction d using SimplexCategory.rec with | _ m
  have e := congrArg (fun f : (Δ[m] : SSet.{max u v}) ⟶ _ => f.app _ (SSet.yonedaEquiv (𝟙 _)))
    (key (SSet.yonedaEquiv.symm k) (stdSimplex.obj₀Equiv.symm 0))
  rw [hv] at e
  exact (congrArg (g.app _) (SSet.yonedaEquiv.apply_symm_apply k)).symm.trans e

/-- **Discreteness from the fibres.**  Spheres of dimension at least one in the mapping space from
`x` to an object `y` of a fibre fill as soon as they do within the fibre, for a transport of `x`
along each arrow to its base point. -/
theorem exists_filler_mapSpace_of_fibre {D : SSet.{max u v}} {q : D ⟶ nerve B}
    (hq : IsCoCartesianFibration q) {x : D _⦋0⦌} {s : (nerve B : SSet.{max u v}) _⦋0⦌}
    (y : (fibre q s : SSet.{max u v}) _⦋0⦌)
    (h : ∀ m : (nerve B).Edge (q.app _ x) s, ∃ (z : (fibre q s : SSet.{max u v}) _⦋0⦌)
      (e : Edge x z.1), q.app _ e.edge = m.edge ∧ IsCoCartesianEdge q e.edge ∧
      ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ (fibre q s : SSet.{max u v}).mapSpace z y),
        ∃ σ : Δ[n + 2] ⟶ (fibre q s : SSet.{max u v}).mapSpace z y, ∂Δ[n + 2].ι ≫ σ = β)
    (n : ℕ) (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ D.mapSpace x y.1) :
    ∃ σ : Δ[n + 2] ⟶ D.mapSpace x y.1, ∂Δ[n + 2].ι ≫ σ = β := by
  have := hq.1
  have : Quasicategory D := quasicategory_of_innerFibration q
  have : KanComplex (D.mapSpace x y.1) := SSet.kanComplex_homSpace_of_quasicategory _ _
  let W : SSet.{max u v} := (∂Δ[n + 2] : SSet.{max u v})
  have hys : q.app _ y.1 = s := (congrArg (fun f : (fibre q s : SSet.{max u v}) ⟶ nerve B =>
    f.app _ y) (fibre_ι_comp q s)).trans (SSet.const_app_vertex _ _)
  let k₀ : W _⦋0⦌ := ((∂Δ[n + 2] : SSet.{max u v}).δ 0
    ⟨stdSimplex.edge (n + 2) 0 0 le_rfl, boundary_edge_mem 0 0 le_rfl⟩)
  let c : W ⊗ Δ[1] ⟶ D := MappingClass.cylinder β
  -- the sphere lies over one arrow
  obtain ⟨m, hm⟩ : ∃ m : (nerve B).Edge (q.app _ x) s, c ≫ q =
      snd W Δ[1] ≫ SSet.yonedaEquiv.symm m.edge := by
    have h₁ := nerve_sphere_eq_const (β ≫ mapSpaceMap q x y.1) k₀
    let g := (SSet.const ((β ≫ mapSpaceMap q x y.1).app _ k₀) : Δ[0] ⟶ _)
    refine ⟨Edge.mk (mapSpace.edge g).edge (mapSpace.edge g).src_eq
      ((mapSpace.edge g).tgt_eq.trans hys), ?_⟩
    refine Eq.trans ?_ (cylinder_from_comp g)
    rw [comp_const]
    refine Eq.trans ?_ (congrArg MappingClass.cylinder h₁)
    rw [MappingClass.cylinder, arrows_comp_mapSpaceMap]
    rfl
  obtain ⟨z, e, hem, he, hz⟩ := h m
  have hsm : SSet.yonedaEquiv.symm e.edge ≫ q = SSet.yonedaEquiv.symm m.edge := by
    rw [← hem]
    exact SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  -- the sphere factors through the transport
  have hW := horn₂₀.isPushout.{max u v}.map (tensorLeft W)
  let σ₀ : W ⊗ (Λ[2, 0] : SSet.{max u v}) ⟶ D :=
    hW.desc (constEdge W e) c (by
      change (W ◁ _) ≫ _ = (W ◁ _) ≫ _
      rw [SSet.KanHomotopy.whiskerLeft_δ_one, Category.assoc, Category.assoc, ι₀_constEdge,
        MappingClass.ι₀_cylinder])
  have h₀₁ : (W ◁ horn₂₀.ι₀₁) ≫ σ₀ = constEdge W e := hW.inl_desc _ _ _
  have h₀₂ : (W ◁ horn₂₀.ι₀₂) ≫ σ₀ = c := hW.inr_desc _ _ _
  let τ : W ⊗ Δ[2] ⟶ nerve B := snd W Δ[2] ≫ stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm m.edge
  have hs : ∀ (i : Fin 3) (r : (Δ[1] : SSet.{max u v}) ⟶ Δ[1]),
      (∀ (d : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{max u v}).obj d) l,
        (1 : Fin 2).predAbove (i.succAbove (stdSimplex.asOrderHom t l)) =
          stdSimplex.asOrderHom (r.app d t) l) → stdSimplex.δ i ≫ stdSimplex.σ 1 = r :=
    fun i r h => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t =>
      SSet.stdSimplex.ext _ _ fun l => h d t l
  have hp : ∀ i : Fin 2, (1 : Fin 2).predAbove ((2 : Fin 3).succAbove i) = i ∧
      (1 : Fin 2).predAbove ((1 : Fin 3).succAbove i) = i ∧
      (1 : Fin 2).predAbove ((0 : Fin 3).succAbove i) = 1 := by decide
  have hτ₂ : W ◁ stdSimplex.δ 2 ≫ τ = snd W Δ[1] ≫ SSet.yonedaEquiv.symm m.edge := by
    rw [whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 2),
      hs 2 (𝟙 _) fun _ t l => (hp _).1, Category.id_comp]
  have hτ₁ : W ◁ stdSimplex.δ 1 ≫ τ = snd W Δ[1] ≫ SSet.yonedaEquiv.symm m.edge := by
    rw [whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 1),
      hs 1 (𝟙 _) fun _ t l => (hp _).2.1, Category.id_comp]
  have hτ₀ : W ◁ stdSimplex.δ 0 ≫ τ = SSet.const s := by
    rw [whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 0),
      hs 0 (SSet.const (stdSimplex.obj₀Equiv.symm 1)) fun _ t l => (hp _).2.2]
    exact (congrArg (snd W Δ[1] ≫ ·) ((Category.assoc ι₁ (snd Δ[1] Δ[1]) _).trans
      (ι₁_constEdge m))).trans (comp_const _ _)
  obtain ⟨σ, hσ, hσq⟩ := hq.exists_family_horn_filler (n := 0) σ₀ τ
    (by
      refine hW.hom_ext ?_ ?_
      · change (W ◁ horn₂₀.ι₀₁) ≫ σ₀ ≫ q = (W ◁ horn₂₀.ι₀₁) ≫ W ◁ Λ[2, 0].ι ≫ τ
        rw [reassoc_of% h₀₁, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι 0 2 (by simp), hτ₂,
          constEdge, Category.assoc, hsm]
      · change (W ◁ horn₂₀.ι₀₂) ≫ σ₀ ≫ q = (W ◁ horn₂₀.ι₀₂) ≫ W ◁ Λ[2, 0].ι ≫ τ
        rw [reassoc_of% h₀₂, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι 0 1 (by simp), hτ₁,
          hm])
    (fun k => by
      have h' := congrArg (fun f : W ⊗ Δ[1] ⟶ D => f.app _ (W.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1]))) h₀₁
      have h₂ : horn₂₀.ι₀₁.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = hornInitialEdge.{max u v} 0 := by
        apply Subtype.ext; ext l; fin_cases l <;> rfl
      rw [← h₂, show σ₀.app _ (W.σ 0 k, horn₂₀.ι₀₁.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) = e.edge from
        h'.trans (SSet.yonedaEquiv.apply_symm_apply e.edge)]
      exact he)
  have hσ₂ : W ◁ stdSimplex.δ 2 ≫ σ = constEdge W e := by
    rw [← horn.ι_ι 0 2 (by simp), MonoidalCategory.whiskerLeft_comp_assoc, hσ]
    exact h₀₁
  have hσ₁ : W ◁ stdSimplex.δ 1 ≫ σ = c := by
    rw [← horn.ι_ι 0 1 (by simp), MonoidalCategory.whiskerLeft_comp_assoc, hσ]
    exact h₀₂
  -- the remaining face lies in the fibre
  let G : W ⊗ Δ[1] ⟶ (fibre q s : SSet.{max u v}) :=
    Subcomplex.lift (W ◁ stdSimplex.δ 0 ≫ σ) (range_le_fibre q s _ (by
      rw [Category.assoc, hσq, hτ₀]))
  have hG₀ : ι₀ ≫ G = SSet.const z := by
    rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι, const_comp,
      ← Category.assoc, ι₀_whiskerLeft_δ_zero, Category.assoc, hσ₂, ι₁_constEdge]
    rfl
  have hG₁ : ι₁ ≫ G = SSet.const y := by
    rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι, const_comp,
      ← Category.assoc, ι₁_whiskerLeft_δ_zero, Category.assoc, hσ₁, MappingClass.ι₁_cylinder]
    rfl
  let γ : W ⟶ (fibre q s : SSet.{max u v}).mapSpace z y :=
    mapSpace.ofArrows ((β_ Δ[1] W).hom ≫ G) (by rw [← hG₀, ← Category.assoc]; rfl)
      (by rw [← hG₁, ← Category.assoc]; rfl)
  obtain ⟨g, hg⟩ := hz n γ
  let j : (fibre q s : SSet.{max u v}).mapSpace z y ⟶ D.mapSpace z.1 y.1 :=
    mapSpaceMap (fibre q s).ι z y
  have hγ : MappingClass.cylinder (γ ≫ j) = W ◁ stdSimplex.δ 0 ≫ σ := by
    refine (congrArg ((β_ W Δ[1]).hom ≫ ·) (arrows_comp_mapSpaceMap (fibre q s).ι γ)).trans ?_
    rw [mapSpace.arrows_ofArrows]
    simp only [Category.assoc, SymmetricCategory.symmetry_assoc]
    exact Subcomplex.lift_ι _ _
  have h₁ : constCls W e ≫ MappingClass.cls (γ ≫ j) = MappingClass.cls β :=
    (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, hσ₂, hγ.symm, hσ₁⟩
  -- it is homotopic to a constant one
  let v : (Δ[0] : SSet.{max u v}) ⟶ D.mapSpace z.1 y.1 :=
    SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ g ≫ j
  have h₂ : MappingClass.cls (γ ≫ j) = constCls W (mapSpace.edge v) := by
    obtain ⟨H⟩ := MappingClass.nonempty_homotopy_of_cls_eq
      ((cls_eq_constCls_simplex (g ≫ j)).trans (cls_from_comp _).symm)
    obtain ⟨H'⟩ := nonempty_homotopy_precomp ∂Δ[n + 2].ι H
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) hg))
      (k' := stdSimplex.isTerminalObj₀.from W ≫ v)
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    exact (MappingClass.cls_eq_cls_of_homotopy H').trans (cls_from_comp _)
  obtain ⟨o, ho⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e.toTruncated ≫
    HomotopyCategory.homMk (mapSpace.edge v).toTruncated)
  obtain ⟨f, rfl⟩ := mapSpace.edge_bijective.2 o
  obtain ⟨H⟩ : Nonempty (SSet.Homotopy
      (∂Δ[n + 2].ι ≫ stdSimplex.isTerminalObj₀.from Δ[n + 2] ≫ f) β) := by
    rw [show ∂Δ[n + 2].ι ≫ stdSimplex.isTerminalObj₀.from Δ[n + 2] ≫ f =
        stdSimplex.isTerminalObj₀.from W ≫ f from (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f) (stdSimplex.isTerminalObj₀.hom_ext _ _))]
    refine MappingClass.nonempty_homotopy_of_cls_eq ((cls_from_comp f).trans ?_)
    rw [← h₁, h₂, constCls_comp_of_homMk_comp W ho.symm]
  obtain ⟨σ', hσ', -⟩ := SSet.exists_homotopy_extension_of_mono ∂Δ[n + 2].ι
    (stdSimplex.isTerminalObj₀.from Δ[n + 2] ≫ f) H
  exact ⟨σ', hσ'⟩

end SatakeTheory
