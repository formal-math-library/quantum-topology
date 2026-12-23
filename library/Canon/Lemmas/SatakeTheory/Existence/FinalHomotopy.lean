import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreCriterion
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.SatakeTheory.Existence.FinalArrows
import Canon.Lemmas.SatakeTheory.Existence.FinalSources

/-!
# Maps of families from final arrows of homotopy categories

Let `F : M ⟶ N` and `T : R ⟶ N` be maps over the nerve of a category, with `M` and `R` coCartesian
fibrations, and let `F` keep coCartesian edges and the colimits of boundaries of simplices in the
fibres.  If for each object `r` of `R` some arrow `F a ⟶ T r` is final in homotopy categories, among
the arrows over its identity, then the objects `a` are the values of a map `R ⟶ M`: universality of
single arrows can be tested on homotopy classes (compare Nguyen, Raptis and Schrade, *Adjoint
functor theorems for ∞-categories*, Theorem 3.3.1).

## Main results

* `SatakeTheory.isStronglyFinal_of_isFinalFrom`: finality in a fibre.
* `SatakeTheory.isFinalOver_of_isFinalFrom`: finality among all vertical arrows.
* `SatakeTheory.exists_map_of_isFinalFrom`: the map, with natural final arrows, and its values on
  other families of final arrows.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.vertArrows
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {D : Type u} [Category.{v} D] {M N R : SSet.{max u v}} {q : N ⟶ nerve D} {F : M ⟶ N}
  {T : R ⟶ N} [InnerFibration q] [InnerFibration (F ≫ q)]

variable (q F) in
/-- The map of fibres. -/
abbrev onFibre (s : (nerve D) _⦋0⦌) : (fibre (F ≫ q) s : SSet.{max u v}) ⟶ fibre q s :=
  fibreMap F rfl s

/-- An arrow of a fibre that is final in homotopy categories is final there. -/
theorem isStronglyFinal_of_isFinalFrom (s : (nerve D) _⦋0⦌)
    (hC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{max u v})
      (fibre (F ≫ q) s : SSet.{max u v}))
    (hF : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{max u v}) (onFibre q F s))
    {a : (fibre (F ≫ q) s : SSet.{max u v}) _⦋0⦌} {y : (fibre q s : SSet.{max u v}) _⦋0⦌}
    (c : Edge ((onFibre q F s).app _ a) y)
    (hc : IsFinalFrom (indexFunctor (F ≫ q)) (indexFunctor q)
      (mapHomotopyCategory ((truncation 2).map F)) (nerveEquiv s) (a := HomotopyCategory.mk a.1)
      (y := HomotopyCategory.mk y.1)
      (HomotopyCategory.homMk (c.map (fibre q s).ι).toTruncated)) :
    IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge c)) := by
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration (F ≫ q)
  have := quasicategory_fibre q s
  have := quasicategory_fibre (F ≫ q) s
  have := isEquivalence_fibreToFiber q s
  have := isEquivalence_fibreToFiber (F ≫ q) s
  let I := mapHomotopyCategory ((truncation 2).map (fibre q s).ι)
  have hlift : ∀ {x : (fibre (F ≫ q) s : SSet.{max u v}) _⦋0⦌} (f : Edge x a),
      (indexFunctor (F ≫ q)).IsHomLift (𝟙 (nerveEquiv s))
        (HomotopyCategory.homMk (f.map (fibre (F ≫ q) s).ι).toTruncated) := fun f =>
    ((fibreToFiber (F ≫ q) s).map (HomotopyCategory.homMk f.toTruncated)).2
  -- factorisations in the fibre are factorisations over the identity
  have key : ∀ {x : (fibre (F ≫ q) s : SSet.{max u v}) _⦋0⦌} (f : Edge x a)
      (δ : Edge ((onFibre q F s).app _ x) y),
      HomotopyCategory.homMk (f.map (onFibre q F s)).toTruncated ≫
          HomotopyCategory.homMk c.toTruncated = HomotopyCategory.homMk δ.toTruncated ↔
        (mapHomotopyCategory ((truncation 2).map F)).map
            (HomotopyCategory.homMk (f.map (fibre (F ≫ q) s).ι).toTruncated) ≫
          HomotopyCategory.homMk (c.map (fibre q s).ι).toTruncated =
            HomotopyCategory.homMk (δ.map (fibre q s).ι).toTruncated := fun f δ =>
    ⟨fun h => (I.map_comp _ _).symm.trans (congrArg I.map h), fun h =>
      (fibreToFiber q s).map_injective (Functor.Fiber.hom_ext ((I.map_comp
        (HomotopyCategory.homMk (f.map (onFibre q F s)).toTruncated)
        (HomotopyCategory.homMk c.toTruncated)).trans h))⟩
  refine overObjects.isStronglyFinal_pointOfEdge (onFibre q F s) hC hF c (fun x δ => ?_)
    fun f hf => ?_
  · have hδ : (indexFunctor q).IsHomLift (𝟙 (nerveEquiv s))
        (HomotopyCategory.homMk (δ.map (fibre q s).ι).toTruncated) :=
      ((fibreToFiber q s).map (HomotopyCategory.homMk δ.toTruncated)).2
    obtain ⟨ψ, ⟨hψ, hψc⟩, -⟩ := hc.existsUnique (b := HomotopyCategory.mk x.1) _ hδ
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq ψ
    obtain ⟨f, rfl⟩ := exists_fibre_edge (F ≫ q) s e
    exact ⟨f, (key f δ).2 hψc⟩
  · have h : HomotopyCategory.homMk (f.map (fibre (F ≫ q) s).ι).toTruncated = 𝟙 _ :=
      (hc.existsUnique (b := HomotopyCategory.mk a.1) _ hc.isHomLift).unique
        ⟨hlift f, (key f c).1 hf⟩
        ⟨IsHomLift.id (congrArg nerveEquiv ((vertex_mem_fibre_iff (F ≫ q) s a.1).1 a.2)),
          (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)⟩
    have : HomotopyCategory.homMk f.toTruncated = 𝟙 _ :=
      (fibreToFiber (F ≫ q) s).map_injective (Functor.Fiber.hom_ext
        (h.trans ((mapHomotopyCategory ((truncation 2).map (fibre (F ≫ q) s).ι)).map_id
          (HomotopyCategory.mk a)).symm))
    rw [this]
    infer_instance

omit [InnerFibration q] [InnerFibration (F ≫ q)] in
/-- An arrow to a value of a map is final within its fibre when it is among the arrows to all
objects. -/
theorem isFibrewiseFinalOver_of_arrow {z : (vertArrows q F T) _⦋0⦌}
    {z' : (vertArrows q F (𝟙 N)) _⦋0⦌} (h₀ : (π₀ q F (𝟙 N)).app _ z' = (π₀ q F T).app _ z)
    (h₁ : (π₁ q F (𝟙 N)).app _ z' = T.app _ ((π₁ q F T).app _ z))
    (ha : arrow (SSet.const (X := Δ[0]) z') = arrow (SSet.const (X := Δ[0]) z))
    (hz' : IsFibrewiseFinalOver (π₁ q F (𝟙 N)) q z') :
    IsFibrewiseFinalOver (π₁ q F T) (T ≫ q) z := by
  obtain ⟨φ, hφ₀, hφ₁, hφa⟩ := vertArrows.exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N) (π₀ q F T)
    (π₁ q F T ≫ T) (arrow (𝟙 (vertArrows q F T))) (by rw [endIncl_zero_arrow, Category.id_comp])
    (by rw [endIncl_one_arrow, Category.id_comp, Category.comp_id])
    (by rw [arrow_comp_proj, Category.id_comp])
  have hφz : SSet.const (X := Δ[0]) (φ.app _ z) = SSet.const z' := by
    rw [← const_comp]
    refine vertArrows.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hφ₀, const_comp, const_comp, h₀]
    · rw [Category.assoc, hφ₁, const_comp, const_comp, h₁, NatTrans.comp_app_apply]
    · rw [arrow_comp, hφa, ← arrow_comp, Category.comp_id, ha]
  have hz : φ.app _ z = z' := by
    simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hφz
  intro n σ τ hστ hlast hτ
  obtain ⟨l, hl, hlτ⟩ := hz' n (σ ≫ φ) (τ ≫ T)
    (by rw [Category.assoc, hφ₁, reassoc_of% hστ]) ((congrArg (φ.app _) hlast).trans hz)
    (by rw [Category.assoc, hτ, h₁, NatTrans.comp_app_apply])
  obtain ⟨m, hm₀, hm₁, hma⟩ := vertArrows.exists_lift (q := q) (f₀ := F) (f₁ := T)
    (l ≫ π₀ q F (𝟙 N)) τ (arrow l) (by rw [endIncl_zero_arrow, Category.assoc])
    (by rw [endIncl_one_arrow, Category.comp_id, hlτ])
    (by rw [arrow_comp_proj, Category.assoc])
  refine ⟨m, vertArrows.hom_ext ?_ ?_ ?_, hm₁⟩
  · rw [Category.assoc, hm₀, reassoc_of% hl, hφ₀]
  · rw [Category.assoc, hm₁, hστ]
  · rw [arrow_comp, hma, ← arrow_comp, hl, arrow_comp, hφa, ← arrow_comp, Category.comp_id]

omit [InnerFibration q] in
/-- An edge whose class lies over an identity lies over a degenerate edge. -/
theorem app_edge_eq_of_isHomLift {s : (nerve D) _⦋0⦌} {x y : N _⦋0⦌} (e : Edge x y)
    (h : (indexFunctor q).IsHomLift (𝟙 (nerveEquiv s)) (HomotopyCategory.homMk e.toTruncated)) :
    q.app _ e.edge = (nerve D).σ 0 (q.app _ x) := by
  have hx : q.app _ x = s := nerveEquiv.injective (IsHomLift.domain_eq (indexFunctor q)
    (𝟙 (nerveEquiv s)) (HomotopyCategory.homMk e.toTruncated))
  have hy : q.app _ y = s := nerveEquiv.injective (IsHomLift.codomain_eq (indexFunctor q)
    (𝟙 (nerveEquiv s)) (HomotopyCategory.homMk e.toTruncated))
  obtain ⟨e', he'⟩ := @exists_fibre_edge _ _ _ q s ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩
    ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩ e h
  rw [hx, ← he']
  exact app_fibre_edge q s e'.edge

omit [InnerFibration q] [InnerFibration (F ≫ q)] in
/-- An arrow over an identity from a value of one map to a value of another, as a vertical arrow. -/
theorem exists_vertArrow {a : M _⦋0⦌} {r : R _⦋0⦌} (c : Edge (F.app _ a) (T.app _ r))
    (hc : q.app _ c.edge = (nerve D).σ 0 (q.app _ (F.app _ a))) :
    ∃ z : (vertArrows q F T) _⦋0⦌, (π₀ q F T).app _ z = a ∧ (π₁ q F T).app _ z = r ∧
      arrow (SSet.const (X := Δ[0]) z) = fst _ _ ≫ SSet.yonedaEquiv.symm c.edge := by
  let H : Δ[1] ⊗ (Δ[0] : SSet.{max u v}) ⟶ N := fst _ _ ≫ SSet.yonedaEquiv.symm c.edge
  have hend : ∀ ε : Fin 2, endIncl ε (Δ[0] : SSet.{max u v}) ≫ H =
      SSet.const (N.δ ε.rev c.edge) := fun ε => by
    rw [lift_fst_assoc, SSet.const_comp]
    congr 1
    fin_cases ε
    · exact (δ_one_yonedaEquiv (SSet.yonedaEquiv.symm c.edge)).symm.trans
        (by rw [Equiv.apply_symm_apply]; rfl)
    · exact (δ_zero_yonedaEquiv (SSet.yonedaEquiv.symm c.edge)).symm.trans
        (by rw [Equiv.apply_symm_apply]; rfl)
  obtain ⟨m, hm₀, hm₁, hma⟩ := vertArrows.exists_lift (q := q) (f₀ := F) (f₁ := T)
    (SSet.const a) (SSet.const r) H
    (by rw [hend, const_comp]; exact congrArg SSet.const c.src_eq)
    (by rw [hend, const_comp]; exact congrArg SSet.const c.tgt_eq)
    (by
      rw [Category.assoc, SSet.yonedaEquiv_symm_comp, hc,
        ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero]
      simp)
  have hm : m = SSet.const (SSet.yonedaEquiv m) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  refine ⟨SSet.yonedaEquiv m, ?_, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hm₀, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, hm₁, SSet.yonedaEquiv_const]
  · rw [← hm, hma]

/-- An arrow that is strongly final over its target, among all arrows from values. -/
theorem exists_arrowsFrom_isFinalOver {C B : SSet.{u}} {G : C ⟶ B} [Quasicategory B] {a : C _⦋0⦌}
    {d : B _⦋0⦌} (ε : Edge (G.app _ a) d)
    (h : IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε))) :
    ∃ m : (arrowsFrom G) _⦋0⦌, (arrowsFrom.base G).app _ m = a ∧
      arrowsFrom.homotopy (SSet.const (X := Δ[0]) m) = snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge ∧
      IsFinalOver (arrowsFrom.π G) m := by
  have hf := overObjects.ι₀_homotopy (overObjects.pointOfEdge ε)
  rw [overObjects.homotopy_pointOfEdge, overObjects.pointOfEdge_base] at hf
  have hf₁ := overObjects.ι₁_homotopy (overObjects.pointOfEdge ε)
  rw [overObjects.homotopy_pointOfEdge] at hf₁
  let g : Δ[0] ⟶ arrowsFrom G := arrowsFrom.mk (SSet.yonedaEquiv.symm a)
    (snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge) hf
  have hg : SSet.const (SSet.yonedaEquiv g) = g := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hgb : g ≫ arrowsFrom.base G = SSet.yonedaEquiv.symm a := arrowsFrom.mk_base _ _ _
  have hgh : arrowsFrom.homotopy g = snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge :=
    arrowsFrom.homotopy_mk _ _ _
  refine ⟨SSet.yonedaEquiv g, ?_, by rw [hg, hgh],
    arrowsFrom.isFinalOver_of_isStronglyFinal _ _ ?_ h ?_ ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hgb, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, ← arrowsFrom.ι₁_homotopy, hgh, hf₁, SSet.yonedaEquiv_const]
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hgb, overObjects.pointOfEdge_base]
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hgh, overObjects.homotopy_pointOfEdge]

/-- **A vertical arrow that is final in homotopy categories is final.** -/
theorem isFinalOver_of_isFinalFrom (hM : IsCoCartesianFibration (F ≫ q))
    (hR : IsCoCartesianFibration (T ≫ q))
    (hFc : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (hC : ∀ (s : (nerve D) _⦋0⦌) (n : ℕ), HasColimitsOfShape (∂Δ[n + 1] : SSet.{max u v})
      (fibre (F ≫ q) s : SSet.{max u v}))
    (hF : ∀ (s : (nerve D) _⦋0⦌) (n : ℕ),
      PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{max u v}) (onFibre q F s))
    {z : (vertArrows q F T) _⦋0⦌} {a : M _⦋0⦌} {r : R _⦋0⦌} (hz₀ : (π₀ q F T).app _ z = a)
    (hz₁ : (π₁ q F T).app _ z = r) (c : Edge (F.app _ a) (T.app _ r))
    (hz : arrow (SSet.const (X := Δ[0]) z) = fst _ _ ≫ SSet.yonedaEquiv.symm c.edge)
    (hc : IsFinalFrom (indexFunctor (F ≫ q)) (indexFunctor q)
      (mapHomotopyCategory ((truncation 2).map F)) (nerveEquiv (q.app _ (T.app _ r)))
      (a := HomotopyCategory.mk a) (y := HomotopyCategory.mk (T.app _ r))
      (HomotopyCategory.homMk c.toTruncated)) :
    IsFinalOver (π₁ q F T) z := by
  have := quasicategory_of_innerFibration q
  let s := q.app _ (T.app _ r)
  have := quasicategory_fibre q s
  have hlift : (indexFunctor q).IsHomLift (𝟙 (nerveEquiv s))
      (HomotopyCategory.homMk c.toTruncated) := hc.isHomLift
  have ha : a ∈ (fibre (F ≫ q) s).obj _ := (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective
    (IsHomLift.domain_eq (indexFunctor q) (𝟙 (nerveEquiv s))
      (HomotopyCategory.homMk c.toTruncated)))
  have hy : T.app _ r ∈ (fibre q s).obj _ := (vertex_mem_fibre_iff _ _ _).2 rfl
  obtain ⟨c', hc'⟩ := @exists_fibre_edge _ _ _ q s ((onFibre q F s).app _ ⟨a, ha⟩)
    ⟨T.app _ r, hy⟩ c hlift
  obtain ⟨m, hma, hmh, hm⟩ := exists_arrowsFrom_isFinalOver c'
    (isStronglyFinal_of_isFinalFrom s (hC s) (hF s) c' (by rw [hc']; exact hc))
  obtain ⟨z', hz₀', hz₁', hz'⟩ := exists_vertArrow (T := 𝟙 N) (r := T.app _ r) c
    (app_edge_eq_of_isHomLift c hlift)
  refine isFinalOver_of_sources hM hR hFc (isFibrewiseFinalOver_of_arrow (z' := z')
    (hz₀'.trans hz₀.symm) (hz₁'.trans (congrArg (T.app _) hz₁.symm)) (hz'.trans hz.symm) ?_)
  refine isFibrewiseFinalOver_of_fibre z' ?_ m ?_ ?_ hm
  · rw [hz₁']
  · rw [hma, hz₀']
  · rw [hmh, hz', Category.assoc, SSet.yonedaEquiv_symm_comp, lift_fst_assoc]
    exact congrArg (fun e => _ ≫ SSet.yonedaEquiv.symm (Edge.edge e)) hc'

omit [InnerFibration q] [InnerFibration (F ≫ q)] in
/-- The arrows of a family of vertical arrows are the components of its homotopy. -/
theorem arrow_const_app {B : SSet.{max u v}} (τ : B ⟶ vertArrows q F T) {w : B ⊗ Δ[1] ⟶ N}
    (hw : lift (snd _ _) (fst _ _) ≫ w = arrow τ) (b : B _⦋0⦌) :
    arrow (SSet.const (X := Δ[0]) (τ.app _ b)) = fst _ _ ≫ lift (SSet.const b) (𝟙 Δ[1]) ≫ w := by
  rw [← SSet.const_comp, arrow_comp, ← hw, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ w) (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp))

omit [InnerFibration (F ≫ q)] in
/-- **A map of families from final arrows of homotopy categories.**  Other families of final arrows
have the same sources. -/
theorem exists_map_of_isFinalFrom {p : M ⟶ nerve D} {t : R ⟶ nerve D} (hFp : F ≫ q = p)
    (hTt : T ≫ q = t) (hM : IsCoCartesianFibration p) (hR : IsCoCartesianFibration t)
    (hFc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e))
    (hC : ∀ (s : (nerve D) _⦋0⦌) (n : ℕ), HasColimitsOfShape (∂Δ[n + 1] : SSet.{max u v})
      (fibre p s : SSet.{max u v}))
    (hF : ∀ (s : (nerve D) _⦋0⦌) (n : ℕ),
      PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{max u v}) (fibreMap F hFp s))
    (h : ∀ r, ∃ (a : ((truncation 2).obj M).HomotopyCategory)
      (c : (mapHomotopyCategory ((truncation 2).map F)).obj a ⟶
        (mapHomotopyCategory ((truncation 2).map T)).obj r),
      IsFinalFrom (indexFunctor p) (indexFunctor q) (mapHomotopyCategory ((truncation 2).map F))
        ((indexFunctor t).obj r) c) :
    ∃ S : R ⟶ M, S ≫ p = t ∧
      (∃ σ : mapHomotopyCategory ((truncation 2).map S) ⋙
          mapHomotopyCategory ((truncation 2).map F) ⟶
        mapHomotopyCategory ((truncation 2).map T),
        ∀ r, IsFinalFrom (indexFunctor p) (indexFunctor q)
          (mapHomotopyCategory ((truncation 2).map F)) ((indexFunctor t).obj r) (σ.app r)) ∧
      ∀ {B : SSet.{max u v}} (i : B ⟶ R) (S' : B ⟶ M) (w : B ⊗ Δ[1] ⟶ N)
        (h₀ : ι₀ ≫ w = S' ≫ F) (h₁ : ι₁ ≫ w = i ≫ T), w ≫ q = fst _ _ ≫ i ≫ t →
        (∀ b : B _⦋0⦌, IsFinalFrom (indexFunctor p) (indexFunctor q)
          (mapHomotopyCategory ((truncation 2).map F)) (nerveEquiv (t.app _ (i.app _ b)))
          (a := HomotopyCategory.mk (S'.app _ b)) (y := HomotopyCategory.mk (T.app _ (i.app _ b)))
          (HomotopyCategory.homMk (MapEdge.component w h₀ h₁ b).toTruncated)) →
        AreNaturallyEquivalentOver p (i ≫ S) S' := by
  subst hFp hTt
  have := hM.1
  have := hR.1
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration (F ≫ q)
  have := quasicategory_of_innerFibration (T ≫ q)
  have key : ∀ r : R _⦋0⦌, ∃ (a : M _⦋0⦌) (c : Edge (F.app _ a) (T.app _ r))
      (z : (vertArrows q F T) _⦋0⦌), IsFinalFrom (indexFunctor (F ≫ q)) (indexFunctor q)
        (mapHomotopyCategory ((truncation 2).map F)) (nerveEquiv (q.app _ (T.app _ r)))
        (a := HomotopyCategory.mk a) (y := HomotopyCategory.mk (T.app _ r))
        (HomotopyCategory.homMk c.toTruncated) ∧ (π₀ q F T).app _ z = a ∧
      (π₁ q F T).app _ z = r ∧
      arrow (SSet.const (X := Δ[0]) z) = fst _ _ ≫ SSet.yonedaEquiv.symm c.edge ∧
      IsFinalOver (π₁ q F T) z := fun r => by
    obtain ⟨a, c, hc⟩ := h (HomotopyCategory.mk r)
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq c
    obtain ⟨z, hz₀, hz₁, hz⟩ := exists_vertArrow (q := q) c
      (app_edge_eq_of_isHomLift (s := q.app _ (T.app _ r)) c hc.isHomLift)
    exact ⟨a, c, z, hc, hz₀, hz₁, hz, isFinalOver_of_isFinalFrom hM hR hFc hC hF hz₀ hz₁ c hz hc⟩
  choose a c z hc hz₀ hz₁ hza hz using key
  obtain ⟨τ, hτ, hτπ⟩ := IsFinalOver.exists_extension_vertices z (𝟙 R) hz₁ fun _ _ _ => hz _
  let w : R ⊗ Δ[1] ⟶ N := lift (snd _ _) (fst _ _) ≫ arrow τ
  have hw : lift (snd _ _) (fst _ _) ≫ w = arrow τ := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))).trans
      (Category.id_comp _)
  have hend : ∀ ε : Fin 2, lift (𝟙 R) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫ w =
      endIncl ε R ≫ arrow τ := fun ε => by
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hw₀ : ι₀ ≫ w = (τ ≫ π₀ q F T) ≫ F :=
    (hend 0).trans ((endIncl_zero_arrow τ).trans (Category.assoc _ _ _).symm)
  have hw₁ : ι₁ ≫ w = T :=
    (hend 1).trans ((endIncl_one_arrow τ).trans (by rw [← Category.assoc, hτπ, Category.id_comp]))
  have hcw : ∀ r : R _⦋0⦌, (MapEdge.component w hw₀ hw₁ r).edge = (c r).edge := fun r => by
    have h := lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫=
      ((arrow_const_app τ hw r).symm.trans ((congrArg (fun x => arrow (SSet.const x)) (hτ r)).trans
        (hza r)))
    rw [lift_fst_assoc, lift_fst_assoc, Category.id_comp, Category.id_comp] at h
    exact SSet.yonedaEquiv.eq_symm_apply.1 h
  have hfin : ∀ (r : R _⦋0⦌) {a' : M _⦋0⦌} (_ : a' = a r) (c' : Edge (F.app _ a') (T.app _ r)),
      c'.edge = (c r).edge → IsFinalFrom (indexFunctor (F ≫ q)) (indexFunctor q)
        (mapHomotopyCategory ((truncation 2).map F)) (nerveEquiv (q.app _ (T.app _ r)))
        (a := HomotopyCategory.mk a') (y := HomotopyCategory.mk (T.app _ r))
        (HomotopyCategory.homMk c'.toTruncated) := by
    rintro r _ rfl c' hc'
    obtain rfl := Edge.ext hc'
    exact hc r
  refine ⟨τ ≫ π₀ q F T, ?_, ⟨HomotopyCategory.mkNatTrans
    (fun x => HomotopyCategory.homMk (MapEdge.component w hw₀ hw₁ x).toTruncated)
    (fun _ _ e => (homMk_component_square w hw₀ hw₁ (SSet.Edge.ofTruncated e)).symm), fun r => ?_⟩,
    fun {B} i S' w' h₀ h₁ hq hfin' => ?_⟩
  · rw [Category.assoc, ← π₁_comp_proj, ← Category.assoc, hτπ, Category.id_comp]
  · obtain ⟨r, rfl⟩ := HomotopyCategory.mk_surjective r
    exact hfin r ((congrArg ((π₀ q F T).app _) (hτ r)).trans (hz₀ r)) _ (hcw r)
  · have hend' : ∀ ε : Fin 2, endIncl ε B ≫ lift (snd _ _) (fst _ _) ≫ w' =
        lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫ w' := fun ε => by
      rw [← Category.assoc]
      exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    have hS : S' ≫ F ≫ q = i ≫ T ≫ q := by
      rw [← reassoc_of% h₀, hq, ← Category.assoc, ι₀_fst, Category.id_comp]
    obtain ⟨τ', hτ₀, hτ₁, hτa⟩ := vertArrows.exists_lift (q := q) (f₀ := F) (f₁ := T) S' i
      (lift (snd _ _) (fst _ _) ≫ w') ((hend' 0).trans h₀) ((hend' 1).trans h₁)
      (by rw [Category.assoc, hq, lift_fst_assoc, hS])
    have := innerFibration_π₁ (q := q) (f₀ := F) (f₁ := T)
    have h := (areNaturallyEquivalentOver_of_isFinalOver (π := π₁ q F T) (F := i ≫ τ) (G := τ')
      (by rw [Category.assoc, hτπ, Category.comp_id, hτ₁])
      (fun b => by rw [NatTrans.comp_app_apply, hτ]; exact hz _)
      (fun b => isFinalOver_of_isFinalFrom hM hR hFc hC hF (a := S'.app _ b) (r := i.app _ b)
        (by rw [← hτ₀]; rfl) (by rw [← hτ₁]; rfl) (MapEdge.component w' h₀ h₁ b)
        ((arrow_const_app τ' hτa.symm b).trans
          (congrArg (_ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _).symm))
        (hfin' b))).comp_of_comm (π₀ q F T) (T ≫ q) (q := F ≫ q) π₁_comp_eq.symm
    rwa [Category.assoc, hτ₀] at h

end SatakeTheory
