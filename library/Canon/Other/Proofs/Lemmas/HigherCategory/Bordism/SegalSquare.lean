import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.KanFields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalDeformation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.RestrictFields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SegalPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.DeformedSquare
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PrismSimplex
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance

/-!
# The bordism spaces satisfy the Segal condition

In each direction the Segal squares of bordisms with fields are strict pullbacks, and all levels
deform compatibly to families on shrunk normal grids. After this deformation a path in the level
`0` lifts from a prescribed start: it extends over a simplex containing the prism, and the family
at the start is moved along it near the marked interval. So the squares are homotopy pullbacks.

## Main results

* `Canon.isSegalSpace_direction_pBord`, `Canon.isSegalSpace_direction_pBordFr`,
  `Canon.isSegalSpace_direction_pBordStructured`: the Segal condition for bordisms, for framed and
  for structured bordisms.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Canon.Bordism

variable {n M : ℕ} {D : FieldType n} {i : Fin n} {K K' : MultiSimplex n}

/-- The deformation of a level to families on shrunk normal grids. -/
noncomputable def normalHomotopy (D : FieldType n) (M : ℕ) (i : Fin n) (K : MultiSimplex n)
    (t : Fin ((K i).len + 1)) :
    ((StructuredFamily.gammaSpace (fieldStructure D)).level M).obj (op K) ⊗ Δ[1] ⟶
      ((StructuredFamily.gammaSpace (fieldStructure D)).level M).obj (op K) where
  app L := ↾fun x ↦
    (StructuredFamily.normalPath (x.1 : StructuredFamily (fieldStructure D) M
      (fun j ↦ (K j).len) L.unop) i t (edgeParam x.2) :)
  naturality L L' f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    let y : StructuredFamily (fieldStructure D) M (fun j ↦ (K j).len) L.unop := x.1
    change (y.reindex some (fun _ ↦ OrderHom.id) f.unop).normalPath i t
        (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) =
      (y.normalPath i t (edgeParam x.2)).reindex some (fun _ ↦ OrderHom.id) f.unop
    rw [edgeParam_map]
    have h := StructuredFamily.normalPath_reindex i t y (edgeParam x.2) (fun _ ↦ OrderHom.id) f.unop
      t rfl fun j _ ↦ ⟨rfl, fun _ ↦ rfl⟩
    exact h

/-- The deformation starts at the identity. -/
theorem ι₀_normalHomotopy (t : Fin ((K i).len + 1)) :
    SSet.ι₀ ≫ normalHomotopy D M i K t = 𝟙 _ := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let y : StructuredFamily (fieldStructure D) M (fun j ↦ (K j).len) L.unop := x
  have h := StructuredFamily.normalPath_eq_self y i t
    (edgeParam ((SSet.ι₀ : ((StructuredFamily.gammaSpace (fieldStructure D)).level M).obj (op K) ⟶
      _).app L x).2) (edgeParam_ι₀ x)
  exact h

/-- At the end of the deformation a family is normalised and shrunk. -/
theorem ι₁_normalHomotopy_app (t : Fin ((K i).len + 1)) {L : SimplexCategoryᵒᵖ}
    (x : StructuredFamily (fieldStructure D) M (fun j ↦ (K j).len) L.unop) :
    (SSet.ι₁ ≫ normalHomotopy D M i K t).app L x =
      (x.normalPath i t (ContinuousMap.const _ 1) :) :=
  congrArg (x.normalPath i t) (ContinuousMap.ext fun s ↦ Subtype.ext (edgeParam_ι₁
    (X := ((StructuredFamily.gammaSpace (fieldStructure D)).level M).obj (op K)) x s))

/-- The deformations commute with reindexing in the direction alone along maps keeping the marked
interval. -/
theorem normalHomotopy_map (u : K' ⟶ K) {t : Fin ((K i).len + 1)} {t' : Fin ((K' i).len + 1)}
    (ht : (u i).toOrderHom t' = t)
    (hu : ∀ j, j ≠ i → (K' j).len = (K j).len ∧ ∀ y, ((u j).toOrderHom y : ℕ) = y) :
    ((StructuredFamily.gammaSpace (fieldStructure D)).level M).map u.op ▷ _ ≫
        normalHomotopy D M i K' t' =
      normalHomotopy D M i K t ≫
        ((StructuredFamily.gammaSpace (fieldStructure D)).level M).map u.op := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let y : StructuredFamily (fieldStructure D) M (fun j ↦ (K j).len) L.unop := x.1
  have h := StructuredFamily.normalPath_reindex i t y (edgeParam x.2) (fun j ↦ (u j).toOrderHom)
    (𝟙 _) t' ht hu
  rw [TopologicalSimplex.map_id, ContinuousMap.comp_id] at h
  exact h

namespace StructuredFamily

variable {k k₀ : Fin n → ℕ}

/-- The family over a simplex containing a prism which lifts a normalised path in the level with
one interval in the direction, with the normalised start. -/
theorem exists_lift_prism {g : ∀ j, Fin (k₀ j + 1) →o Fin (k j + 1)}
    (hg : ∀ j, j ≠ i → k₀ j = k j ∧ ∀ t, (g j t : ℕ) = t) (hi : k₀ i = 0)
    (hlast : ∀ t, g i t = Fin.last (k i)) {l : ℕ}
    (x : StructuredFamily (fieldStructure D) M k ⦋l⦌)
    (w : StructuredFamily (fieldStructure D) M k₀ ⦋2 * l + 1⦌)
    (hxw : x.reindex some g (𝟙 _) = w.reindex some (fun _ ↦ OrderHom.id)
      (prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0))) :
    ∃ M' : StructuredFamily (fieldStructure D) M k ⦋2 * l + 1⦌,
      M'.reindex some (fun _ ↦ OrderHom.id)
          (prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0)) =
        x.normalPath i (Fin.last _) (.const _ 1) ∧
      ∀ {a : SimplexCategory} (θ : a ⟶ ⦋l⦌) (e : a ⟶ ⦋1⦌),
        (M'.reindex some (fun _ ↦ OrderHom.id) (prismJoin θ e)).reindex some g (𝟙 _) =
          (w.reindex some (fun _ ↦ OrderHom.id) (prismJoin θ e)).normalPath i 0 (.const _ 1) := by
  let p₀ : ⦋l⦌ ⟶ ⦋2 * l + 1⦌ := prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0)
  let Q := w.normalize i 0 (.const _ 1)
  let Mx := x.normalize i (Fin.last _) (.const _ 1)
  have hQ : Q.family.intervals.IsNormal i 0 := w.isNormal_normalize i 0 _ fun _ ↦ rfl
  have hMx : Mx.family.intervals.IsNormal i (Fin.last _) :=
    x.isNormal_normalize i _ _ fun _ ↦ rfl
  have hMQ : Mx.reindex some g (𝟙 _) = Q.reindex some (fun _ ↦ OrderHom.id) p₀ := by
    have h₁ := normalize_reindex i (Fin.last _) x (.const _ 1) g (𝟙 _) 0 (hlast 0) hg
    have h₂ := normalize_reindex i 0 w (.const _ 1) (fun _ ↦ OrderHom.id) p₀ 0 rfl
      fun j _ ↦ ⟨rfl, fun _ ↦ rfl⟩
    exact h₁.symm.trans ((congrArg (fun z ↦ normalize z i 0 (.const _ 1)) hxw).trans h₂)
  -- pull the normalised start back to the simplex containing the prism
  let π := TopologicalSimplex.prismFst l
  let J := Mx.family.intervals.comap π
  let N := Mx.restrict (a := ⦋2 * l + 1⦌) π J (Mx.family.intervals.refines_comap π)
  let J₀ : IntervalGrid k₀ (2 * l + 1) := J.reindex (b := ⦋2 * l + 1⦌) g (𝟙 _)
  have hcut : J₀ = (Q.family.intervals.reindex (fun _ ↦ OrderHom.id) p₀).comap π := by
    have h : Mx.family.intervals.reindex g (𝟙 _) =
        Q.family.intervals.reindex (fun _ ↦ OrderHom.id) p₀ :=
      congrArg (fun z : StructuredFamily (fieldStructure D) M k₀ ⦋l⦌ ↦ z.family.intervals) hMQ
    rw [← h, IntervalGrid.comap_reindex_id]
  have hJ₀ : J₀ = Q.family.intervals := by
    rw [hcut]
    funext j
    ext t s
    · exact (hQ.lo_hi_eq hQ hi j t _ s).1
    · exact (hQ.lo_hi_eq hQ hi j t _ s).2
  let α : C(TopologicalSimplex (2 * l + 1), TopologicalSimplex (2 * l + 1)) :=
    (TopologicalSimplex.map p₀).comp π
  let β : C(TopologicalSimplex (2 * l + 1), TopologicalSimplex (2 * l + 1)) :=
    (TopologicalSimplex.prismMap l).comp (π.prodMk (TopologicalSimplex.prismSnd l))
  have hconst : ∀ c : C(TopologicalSimplex (2 * l + 1), TopologicalSimplex (2 * l + 1)),
      J₀.Refines Q.family.intervals c := fun c j t s ↦ by
    obtain ⟨h₁, h₂⟩ := hQ.lo_hi_eq hQ hi j t (c s) s
    exact ⟨t, by rw [hJ₀, h₁], by rw [hJ₀, h₂]⟩
  have hβ : (J₀.shrink (.const _ 1)).Refines Q.family.intervals β :=
    (J₀.refines_shrink _).trans (hconst β)
  have hagree : N.reindex some g (𝟙 _) = Q.restrict (a := ⦋2 * l + 1⦌) α J₀ (hconst α) := by
    rw [restrict_reindex]
    have hR : J₀.Refines (Mx.family.intervals.reindex g (𝟙 _)) π := by
      have h := (Mx.family.intervals.reindex g (𝟙 _)).refines_comap π
      rwa [IntervalGrid.comap_reindex_id] at h
    have e₁ := Mx.restrict_restrict (Mx.family.intervals.refines_reindex g (𝟙 _)) hR
    have e₂ := Q.restrict_restrict (Q.family.intervals.refines_reindex (fun _ ↦ OrderHom.id) p₀)
      (hcut ▸ (Q.family.intervals.reindex (fun _ ↦ OrderHom.id) p₀).refines_comap π :
        J₀.Refines _ π)
    refine Eq.trans ?_ e₂
    refine Eq.trans (Mx.restrict_congr (by simp) rfl _ _) (e₁.symm.trans ?_)
    have key : ∀ {y z : StructuredFamily (fieldStructure D) M k₀ ⦋l⦌}, y = z →
        ∀ (hy : J₀.Refines y.family.intervals π) (hz : J₀.Refines z.family.intervals π),
          y.restrict (a := ⦋2 * l + 1⦌) π J₀ hy = z.restrict π J₀ hz := by
      rintro y _ rfl hy hz; rfl
    exact key ((Mx.reindex_eq_restrict g (𝟙 _)).symm.trans (hMQ.trans
      (Q.reindex_eq_restrict _ p₀))) _ _
  obtain ⟨M', hM', hM'₀, -⟩ := exists_extension (a := ⦋2 * l + 1⦌) i g hg hi hlast
    Q N hQ (hMx.comap π) α β J₀ rfl (hconst α) hβ hagree
  have hp₀ : ∀ s, TopologicalSimplex.map p₀ s = TopologicalSimplex.prismMap l (s, 0) := fun s ↦
    (TopologicalSimplex.prismMap_end s 0 0 (by simp)).symm
  refine ⟨M', ?_, fun {a} θ e ↦ ?_⟩
  · rw [hM'₀ _ p₀ ?_, restrict_reindex]
    · refine (Mx.restrict_restrict (Mx.family.intervals.refines_comap π) _).trans ?_
      refine Mx.restrict_congr (ContinuousMap.ext fun s ↦ ?_) ?_ _ _
      · exact (congrArg π (hp₀ s)).trans (TopologicalSimplex.prismFst_prismMap _)
      · funext j
        ext t s
        all_goals
          simp only [IntervalGrid.reindex, IntervalFamily.reindex, IntervalGrid.shrink,
            IntervalFamily.shrink, IntervalGrid.comap, N, J, restrict, BordismFamily.restrict,
            Function.comp, OrderHom.id_coe, id, hp₀, π, TopologicalSimplex.prismFst_prismMap]
          rfl
    · intro s
      change TopologicalSimplex.map p₀ (π _) = TopologicalSimplex.prismMap l (π _, _)
      rw [hp₀ s, TopologicalSimplex.prismFst_prismMap, TopologicalSimplex.prismSnd_prismMap]
      exact hp₀ s
  · let q := prismJoin θ e
    have h₁ : (M'.reindex some (fun _ ↦ OrderHom.id) q).reindex some g (𝟙 _) =
        (M'.reindex some g (𝟙 _)).reindex some (fun _ ↦ OrderHom.id) q := by
      rw [reindex_reindex, reindex_reindex, Category.id_comp, Category.comp_id]
      rfl
    have h₂ := normalPath_reindex i 0 w (.const _ 1) (fun _ ↦ OrderHom.id) q 0 rfl
      fun j _ ↦ ⟨rfl, fun _ ↦ rfl⟩
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [hM', restrict_reindex]
    refine Eq.trans ?_ (restrict_reindex Q (ContinuousMap.id _)
      (Q.family.intervals.shrink (.const _ 1)) (Q.family.intervals.refines_shrink _) _ q).symm
    refine Q.restrict_congr (ContinuousMap.ext fun s ↦ ?_) (by rw [hJ₀]) _ _
    change TopologicalSimplex.prismMap l (π _, _) = TopologicalSimplex.map q s
    rw [← TopologicalSimplex.prismMap_map, TopologicalSimplex.prismFst_prismMap,
      TopologicalSimplex.prismSnd_prismMap]

end StructuredFamily

/-- After normalising, a path in the level with one interval in the direction lifts from a
prescribed start along the restriction to the last interval. -/
theorem exists_pathLift (u : K' ⟶ K) (hK' : (K' i).len = 0)
    (hlast : ∀ t, (u i).toOrderHom t = Fin.last _)
    (hu : ∀ j, j ≠ i → (K' j).len = (K j).len ∧ ∀ y, ((u j).toOrderHom y : ℕ) = y)
    [SSet.KanComplex (((StructuredFamily.gammaSpace (fieldStructure D)).level M).obj (op K'))]
    (l : ℕ) (x : Δ[l] ⟶ ((StructuredFamily.gammaSpace (fieldStructure D)).level M).obj (op K))
    (γ : Δ[l] ⊗ Δ[1] ⟶ ((StructuredFamily.gammaSpace (fieldStructure D)).level M).obj (op K'))
    (h₀ : SSet.ι₀ ≫ γ =
      x ≫ ((StructuredFamily.gammaSpace (fieldStructure D)).level M).map u.op) :
    ∃ P : Δ[l] ⊗ Δ[1] ⟶ ((StructuredFamily.gammaSpace (fieldStructure D)).level M).obj (op K),
      SSet.ι₀ ≫ P = x ≫ SSet.ι₁ ≫ normalHomotopy D M i K (Fin.last _) ∧
      P ≫ ((StructuredFamily.gammaSpace (fieldStructure D)).level M).map u.op =
        γ ≫ SSet.ι₁ ≫ normalHomotopy D M i K' 0 := by
  obtain ⟨w, hw⟩ := exists_prism_extension γ
  let x₀ : StructuredFamily (fieldStructure D) M (fun j ↦ (K j).len) ⦋l⦌ := SSet.yonedaEquiv x
  let w' : StructuredFamily (fieldStructure D) M (fun j ↦ (K' j).len) ⦋2 * l + 1⦌ := w
  have hxw : x₀.reindex some (fun j ↦ (u j).toOrderHom) (𝟙 _) =
      w'.reindex some (fun _ ↦ OrderHom.id)
        (prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋l⦌))).symm.trans (hw _ _)
  obtain ⟨M', h₁, h₂⟩ := StructuredFamily.exists_lift_prism hu hK' hlast x₀ w' hxw
  refine ⟨prismInclusion l ≫ SSet.yonedaEquiv.symm M', ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    have e := ι₁_normalHomotopy_app (D := D) (M := M) (i := i) (K := K) (L := op ⦋l⦌)
      (Fin.last _) x₀
    exact h₁.trans e.symm
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    obtain ⟨θ, e⟩ := z
    have hz := hw (SSet.stdSimplex.objEquiv θ) (SSet.stdSimplex.objEquiv e)
    simp only [Equiv.symm_apply_apply] at hz
    have e' := ι₁_normalHomotopy_app (D := D) (M := M) (i := i) (K := K') (L := L) 0
      (w'.reindex some (fun _ ↦ OrderHom.id)
        (prismJoin (SSet.stdSimplex.objEquiv θ) (SSet.stdSimplex.objEquiv e)))
    have e'' := h₂ (SSet.stdSimplex.objEquiv θ) (SSet.stdSimplex.objEquiv e)
    exact e''.trans (e'.symm.trans (congrArg _ hz.symm))

/-- The Gamma-space of bordisms with fields satisfies the Segal condition in each direction,
once its levels are Kan complexes. -/
theorem isSegalSpace_direction_fieldStructure
    (hKan : ∀ A, SSet.KanComplex ((StructuredFamily.gammaSpace (fieldStructure D)).obj A))
    (M : ℕ) (i : Fin n) (K : MultiSimplex n) :
    (((StructuredFamily.gammaSpace (fieldStructure D)).level M).direction i K).IsSegalSpace := by
  refine ⟨fun a ↦ hKan _, fun p q ↦ ?_⟩
  let F : Fin n → SimplexCategory ⥤ SimplexCategory := fun j ↦ if j = i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (K j)
  have hi : F i = 𝟭 _ := if_pos rfl
  have hF : ∀ j, j ≠ i → ∃ c, F j = (Functor.const _).obj c := fun j hj ↦ ⟨K j, if_neg hj⟩
  have hcat := isConcatenation_direction F hi hF p q
  have hu : ∀ {a b : SimplexCategory} (φ : a ⟶ b) (j : Fin n), j ≠ i →
      ((F j).obj a).len = ((F j).obj b).len ∧ ∀ y, (((F j).map φ).toOrderHom y : ℕ) = y :=
    fun φ j hj ↦ by
      obtain ⟨c, hc⟩ := hF j hj
      rw [hc]
      exact ⟨rfl, fun _ ↦ rfl⟩
  have hzero : ((F i).obj ⦋0⦌).len = 0 := by rw [hi]; rfl
  let X : MultiSimplicialSpace n := (StructuredFamily.gammaSpace (fieldStructure D)).level M
  let lev : SimplexCategory → MultiSimplex n := fun a ↦ (Functor.pi' F).obj a
  have : ∀ a, SSet.KanComplex (X.obj (op (lev a))) := fun a ↦ hKan _
  let HW := normalHomotopy D M i (lev ⦋p + q⦌)
    (((F i).map (SimplicialSpace.frontIncl p q)).toOrderHom (Fin.last _))
  exact isHomotopyPullback_of_deformed_pathLifting (W := X.obj (op (lev ⦋p + q⦌)))
    (X := X.obj (op (lev ⦋p⦌))) (Y := X.obj (op (lev ⦋q⦌))) (Z := X.obj (op (lev ⦋0⦌)))
    (isPullback_segalSquare D M i K p q) HW
    (normalHomotopy D M i (lev ⦋p⦌) (Fin.last _)) (normalHomotopy D M i (lev ⦋q⦌) 0)
    (normalHomotopy D M i (lev ⦋0⦌) 0) (ι₀_normalHomotopy _) (ι₀_normalHomotopy _)
    (ι₀_normalHomotopy _) (ι₀_normalHomotopy _)
    (normalHomotopy_map ((Functor.pi' F).map (SimplicialSpace.frontIncl p q)) rfl (hu _))
    (normalHomotopy_map ((Functor.pi' F).map (SimplicialSpace.backIncl p q))
      hcat.left_last_eq_right_zero.symm (hu _))
    (normalHomotopy_map ((Functor.pi' F).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)))
      (hcat.middle_left 0) (hu _))
    (normalHomotopy_map ((Functor.pi' F).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0))
      (hcat.middle_right 0) (hu _))
    (exists_pathLift ((Functor.pi' F).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))) hzero
      hcat.middle_left (hu _))

end Canon.Bordism

namespace Canon

open Bordism

/-- The bordism Gamma-space satisfies the Segal condition in each direction. -/
theorem isSegalSpace_direction_pBord {n : ℕ} (m : ℕ) (i : Fin n) (k : MultiSimplex n) :
    (((PBord n).level m).direction i k).IsSegalSpace := by
  have := isIso_forget_fieldStructure n
  let e := asIso (StructuredFamily.forget (fieldStructure (frameType n 0)))
  have hS := isSegalSpace_direction_fieldStructure (D := frameType n 0)
    (fun A ↦ have := kanComplex_pBord A; kanComplex_of_iso (e.app A).symm) m i k
  let φ : ((StructuredFamily.gammaSpace (fieldStructure (frameType n 0))).level m).direction i k ⟶
      ((PBord n).level m).direction i k :=
    { app := fun a ↦ e.hom.app _
      naturality := fun _ _ _ ↦ e.hom.naturality _ }
  have : ∀ a, IsIso (φ.app a) := fun a ↦ NatIso.hom_app_isIso e _
  exact hS.of_levelwise (F := φ) (fun a ↦ IsWeakEquivalence.of_isIso _)
    fun a ↦ kanComplex_pBord _

/-- The Gamma-space of framed bordisms satisfies the Segal condition in each direction. -/
theorem isSegalSpace_direction_pBordFr {n : ℕ} (m : ℕ) (i : Fin n) (k : MultiSimplex n) :
    (((PBordFr n).level m).direction i k).IsSegalSpace := by
  have := isIso_ofFraming n
  let e := asIso (ofFraming n)
  have hS := isSegalSpace_direction_fieldStructure (D := frameType n n)
    (fun A ↦ have := kanComplex_pBordFr A; kanComplex_of_iso (e.app A)) m i k
  let φ : ((StructuredFamily.gammaSpace (fieldStructure (frameType n n))).level m).direction i k ⟶
      ((PBordFr n).level m).direction i k :=
    { app := fun a ↦ e.inv.app _
      naturality := fun _ _ _ ↦ e.inv.naturality _ }
  have : ∀ a, IsIso (φ.app a) := fun a ↦ NatIso.inv_app_isIso e _
  exact hS.of_levelwise (F := φ) (fun a ↦ IsWeakEquivalence.of_isIso _)
    fun a ↦ kanComplex_pBordFr _

/-- The Gamma-space of structured bordisms satisfies the Segal condition in each direction. -/
theorem isSegalSpace_direction_pBordStructured {n : ℕ} (P : Type) [TopologicalSpace P]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
    [ContinuousConstSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] (m : ℕ) (i : Fin n)
    (k : MultiSimplex n) : (((PBordStructured n P).level m).direction i k).IsSegalSpace := by
  have := isIso_ofTangentialStructure (n := n) (P := P)
  let e := asIso (ofTangentialStructure n P)
  have hS := isSegalSpace_direction_fieldStructure (D := structureClassType n P)
    (kanComplex_fieldStructure _) m i k
  let φ :
      ((StructuredFamily.gammaSpace (fieldStructure (structureClassType n P))).level m).direction
        i k ⟶ ((PBordStructured n P).level m).direction i k :=
    { app := fun a ↦ e.inv.app _
      naturality := fun _ _ _ ↦ e.inv.naturality _ }
  have : ∀ a, IsIso (φ.app a) := fun a ↦ NatIso.inv_app_isIso e _
  exact hS.of_levelwise (F := φ) (fun a ↦ IsWeakEquivalence.of_isIso _)
    fun a ↦ kanComplex_pBordStructured P _

end Canon
