/-
The map of a merge under the functionals of a band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Relative
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipStep
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeContract
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeSum
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeVectors
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MergeWalks

/-!
# The map of a merge under the functionals of a band

The tetrahedron of a merge sums over the states of the merged triangle.  Under the functional of
a band the sum is the contraction of the vertices of the three triangles that it replaces, with
the roots of the dimensions at their common edges and the factor of their common vertex.

## Main results

* `exists_eq_nestContract_merge`: the sum is a contraction along two strands.
* `bandFunctional_comp_partialMap_merge`: the functional after the map of a merge.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StateSum StringNet
open PreAbstractSimplicialComplex
open _root_.TuraevViro (DiscClosure RelativeComplex discTransport)
open _root_.TuraevViro.Excision (rebaseState rebaseState_tprod discWordTurn discWord_of_eq_none
  discHollow eqToHom_congr_family insertAt IsReplacement)
open _root_.TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)
open IsBandIn (bandWeight)

section Edges

variable {n₁ n₂ mM : ℕ} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM}

/-- Corresponding sides lie on corresponding edges. -/
theorem edge_ends_eq (hq : StrictMono q) (hq' : StrictMono q') {y : K₁.Dart} {y' : K₂.Dart}
    (h₁ : q y.1.1 = q' y'.1.1) (h₂ : q y.1.2 = q' y'.1.2) :
    q (Dart.edge y).1.1 = q' (Dart.edge y').1.1 ∧ q (Dart.edge y).1.2 = q' (Dart.edge y').1.2 := by
  rcases lt_or_gt_of_ne y'.2.1 with hlt | hlt
  · have hlt' : y.1.1 < y.1.2 := hq.lt_iff_lt.1 (by rw [h₁, h₂]; exact hq' hlt)
    rw [show (Dart.edge y').1 = y'.1 from congrArg Subtype.val (dif_pos hlt),
      show (Dart.edge y).1 = y.1 from congrArg Subtype.val (dif_pos hlt')]
    exact ⟨h₁, h₂⟩
  · have hlt' : y.1.2 < y.1.1 := hq.lt_iff_lt.1 (by rw [h₁, h₂]; exact hq' hlt)
    rw [show (Dart.edge y').1 = (y'.1.2, y'.1.1) from congrArg Subtype.val (dif_neg hlt.not_gt),
      show (Dart.edge y).1 = (y.1.2, y.1.1) from congrArg Subtype.val (dif_neg hlt'.not_gt)]
    exact ⟨h₂, h₁⟩

end Edges

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']
  {n₁ n₂ nB mM : ℕ} {ι ι' : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  {KS : PreAbstractSimplicialComplex (Fin 4)} {PS : Set (Fin 3 → Fin 4)} {vS : ι' → Fin 4}
  {KS' : PreAbstractSimplicialComplex (Fin nB)} {PS' : Set (Fin 3 → Fin nB)}
  {vS' : ι' → Fin nB} {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin 4)} {QW : Set (Fin 4 → Fin 4)}
  {M : PreAbstractSimplicialComplex (Fin mM)} {W : RelativeComplex S S' LW QW}
  {e : Fin 4 → Fin n₁} {e' : Fin nB → Fin n₂} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM}
  {g : Fin 4 → Fin mM} {π : Equiv.Perm (Fin 4)}
  {D₀ V₀ E₀ F₀ D₁ V₁ E₁ F₁ : Type} [Finite D₀] [Finite D₁]
  {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {o₀ : StringNet.Orientation M₀} {ι₁ : D₀ → K₁.Dart} {dT : K₁.Dart}
  {b₁ : {b : K₁.OrdTriangle ⊕ ι → K₁.Dart // ∀ f, T.toMap.face (b f) = f}}
  {b₀ : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f}}
  {ιv : D₁ → D₀} {dv : D₀} {κ : K₂.Dart → D₁} {x : D₁}

omit [IsAlgClosed k] [Finite Rm] [Fintype ι''] [Preadditive C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] in
/-- The 2-cells at the merged vertex. -/
theorem exists_mergeWalks_of_replacement (h : IsReplacement W T T' M e e' q q' g)
    (hK : IsMergeSource π KS) (hdT : dT.1 = (e (π 1), e (π 3)))
    (hdTu : ((T.rot⁻¹ * Dart.flip K₁) dT).1 = (e (π 3), e (π 2)))
    (hdTw : ((T.rot⁻¹ * Dart.flip K₁) (T.toMap.flip dT)).1 = (e (π 1), e (π 0)))
    (hc : EraseCompatible T.toMap M₀ ι₁ dT T.orientation o₀ b₁.1 b₀.1)
    (he : M₀.IsVertexErasure M₁ ιv dv) (hE : M₁.IsEdgeErasure T'.toMap κ x)
    (hx : (ι₁ (ιv x)).1 = (e (π 2), e (π 1)))
    (hx' : (ι₁ (ιv (M₁.flip x))).1 = (e (π 0), e (π 1))) (Y : ι → Center C)
    {Y₀ : F₀ → Option (Center C)} (hY₁ : ∀ f, T.colours Y f = Y₀ (hc.1.faceMap f))
    (hnone₁ : Y₀ (hc.1.faceMap (T.toMap.face dT)) = none) :
    (∃ t₀, T.face (ι₁ (ιv (M₁.flip x))) = Sum.inl t₀) ∧
      M₀.face (ιv x) = hc.1.faceMap (T.toMap.face dT) ∧
      M₀.face (ιv (M₁.flip x)) ≠ M₀.face (ιv x) ∧
      (∃ a₀ a₂ a₃ : D₀,
        walk M₀ (b₀.1 (M₀.face (ιv x))) = [a₀, ιv x, a₂, a₃] ∧
        walk M₀ (ιv x) = [ιv x, a₂, a₃, a₀] ∧ (ι₁ a₀).1 = (e (π 3), e (π 2)) ∧
        (ι₁ a₂).1 = (e (π 1), e (π 0)) ∧ (ι₁ a₃).1 = (e (π 0), e (π 3))) ∧
      (∃ c₁ c₂ : D₀, walk M₀ (ιv (M₁.flip x)) = [ιv (M₁.flip x), c₁, c₂] ∧
        (ι₁ c₁).1 = (e (π 1), e (π 2)) ∧ (ι₁ c₂).1 = (e (π 2), e (π 0))) ∧
      ((T.rot⁻¹ * Dart.flip K₁) (ι₁ (ιv (M₁.flip x)))).1 = (e (π 1), e (π 2)) ∧
      ∀ y, κ y = (M₁.rot⁻¹ * M₁.flip) x → ∃ y' y'' : K₂.Dart,
        walk T'.toMap y = [y, y', y''] ∧ (ι₁ (ιv (κ y))).1 = (e (π 0), e (π 3)) ∧
        (ι₁ (ιv (κ y'))).1 = (e (π 3), e (π 2)) ∧ (ι₁ (ιv (κ y''))).1 = (e (π 2), e (π 0)) := by
  classical
  have hinl : ∀ {g : K₁.OrdTriangle ⊕ ι}, T.colours Y g = none → ∃ t, g = Sum.inl t := by
    rintro (t | j) hg
    exacts [⟨t, rfl⟩, absurd hg (Option.some_ne_none _)]
  obtain ⟨t, ht⟩ := hinl (g := T.face dT) ((hY₁ _).trans hnone₁)
  obtain ⟨u, hu'⟩ := hinl (g := T.face (T.toMap.flip dT))
    ((hY₁ _).trans ((congrArg Y₀ hc.faceMap_face_flip).trans hnone₁))
  obtain ⟨t₀, ht₀⟩ := exists_triangleVertices_eq (K := K₁)
    (s := ({π 0, π 1, π 2} : Finset (Fin 4)).image e)
    (h.source_pushout.image_left_mem _
      ((hK _).2 ⟨Finset.insert_nonempty _ _, Or.inl Finset.Subset.rfl⟩))
    (by
      rw [Finset.card_image_of_injective _ h.source_pushout.strictMono_left.injective]
      exact Finset.card_eq_three.2 ⟨_, _, _, π.injective.ne (by decide), π.injective.ne (by decide),
        π.injective.ne (by decide), rfl⟩)
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton] at ht₀
  obtain ⟨hft₀, hnew, hne, ⟨a₀, a₂, a₃, hw₀, hw₁, i₀, i₂, i₃⟩, hrest⟩ :=
    exists_mergeWalks (E := fun a => e (π a)) hc he hE (isMerged_mergeVertex T hc he hx hx') ht hu'
      ht₀.symm (h.source_pushout.strictMono_left.injective.comp π.injective) hdT hdTu hdTw hx hx'
  exact ⟨⟨t₀, hft₀⟩, hnew, hne, ⟨a₀, a₂, a₃, hw₀, hw₁, by rw [i₀, hdTu], i₂, i₃⟩, hrest⟩

section Linear

variable {D V E F : Type} [Finite D] {MM : CombinatorialMapB D V E F} {o : StringNet.Orientation MM}
  {base : {b : F → D // ∀ f, MM.face (b f) = f}} {A : Set F} {Γ : Set E} {jj : Rm → D}
  {ν : Equiv.Perm Rm}

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The scalar is linear in the vertex of one 2-cell inside. -/
theorem IsCutRim.exists_linear_cutScalar (h : IsCutRim MM A Γ jj ν)
    (hs : h.IsCutSphere k C o base) (X : E → C) {Z : C}
    (χ : (𝟙_ C ⟶ Z) → ∀ f, 𝟙_ C ⟶ boundaryWord MM o base.1 X f)
    (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q) {f : F} (hf : f ∈ A)
    (e : Z = boundaryWord MM o base.1 X f) (hat : ∀ v, χ v f = v ≫ eqToHom e)
    (hoff : ∀ v v' f', f' ≠ f → χ v f' = χ v' f') :
    ∃ L : (𝟙_ C ⟶ Z) →ₗ[k] k, ∀ v, L v = h.cutScalar o base hs X (χ v) g := by
  classical
  have hχ : ∀ v, χ v = Function.update (χ 0) f (v ≫ eqToHom e) := fun v => funext fun f' => by
    rcases eq_or_ne f' f with rfl | hne
    · rw [Function.update_self, hat]
    · rw [Function.update_of_ne hne]
      exact hoff v 0 f' hne
  refine ⟨
    { toFun := fun v => h.cutScalar o base hs X (χ v) g
      map_add' := fun v v' => ?_
      map_smul' := fun c v => ?_ }, fun v => rfl⟩
  · rw [hχ (v + v'), hχ v, hχ v', Preadditive.add_comp, h.cutScalar_update_add hs X _ g hf]
  · rw [hχ (c • v), hχ v, Linear.smul_comp, h.cutScalar_update_smul hs X _ g hf]
    rfl

end Linear

section Contraction

variable [L₀ : LinearOrder (Fin 4)] {f : Fin 4 → Fin n₁}
  (hf : @StrictMono (Fin 4) (Fin n₁) L₀.toPreorder _ f) (z : LabelledState k C K₁)
  (hc : EraseCompatible T.toMap M₀ ι₁ dT T.orientation o₀ b₁.1 b₀.1)
  {e01 e12 e23 e03 lx jm : SimpleClass C} {σ₀ σ₂ σt : StateIndex k C}
  (hχ : ∀ (ed : K₁.OrdEdge) (a b : Fin 4), ed.1 = (f a, f b) →
    z.1 ed = quadLabels e01 e12 e23 e03 lx jm a b)

omit [Finite Rm] [Fintype ι''] in
include hf hχ in
/-- **The sum over the merged triangle is a contraction along two strands** of the quadrilateral
and the triangle below. -/
theorem exists_eq_nestContract_merge [Fintype (SimpleClass C)]
    (hσ : ∀ a b c : Fin 4, L₀.lt a b → L₀.lt b c → ({a, b, c} : Set (Fin 4)) = {0, 1, 2} →
      σt.labels = (quadLabels e01 e12 e23 e03 lx jm b c, quadLabels e01 e12 e23 e03 lx jm a c,
        quadLabels e01 e12 e23 e03 lx jm a b))
    {a₁ a₂ a₃ a₀ z₀ c₁ c₂ : D₀} (i₁ : (ι₁ a₁).1 = (f 2, f 1)) (i₂ : (ι₁ a₂).1 = (f 1, f 0))
    (i₃ : (ι₁ a₃).1 = (f 0, f 3)) (i₀ : (ι₁ a₀).1 = (f 3, f 2)) (j₀ : (ι₁ z₀).1 = (f 0, f 1))
    (j₁ : (ι₁ c₁).1 = (f 1, f 2)) (j₂ : (ι₁ c₂).1 = (f 2, f 0))
    (φ : 𝟙_ C ⟶ listObj (leg M₀ o₀ fun e => (z.1 (hc.1.edgeMap e)).out) [a₁, a₂, a₃, a₀])
    (χ : 𝟙_ C ⟶ listObj (leg M₀ o₀ fun e => (z.1 (hc.1.edgeMap e)).out) [z₀, c₁, c₂])
    (hφ : ∃ p, φ = oldCut k e01 e12 e23 e03 lx σ₀ σ₂ jm σ₀ σt ≫ eqToHom p)
    (hχv : ∃ p, χ = cornerVertex (modelEdges k (quadLabels e01 e12 e23 e03 lx jm)) (by decide)
      (modelState k (quadLabels e01 e12 e23 e03 lx jm) (quadStates k σ₀ σ₂ σ₀ σt) 2 1 0
        (by decide) (by decide) (by decide)) ≫ eqToHom p)
    {Z : C} (v : 𝟙_ C ⟶ Z)
    (hv : ∃ p, v = (∑ p : StateIndex k C,
      (modelEdges k (quadLabels e01 e12 e23 e03 lx jm)).weightAt
          (modelState k (quadLabels e01 e12 e23 e03 lx jm) (quadStates k σ₀ σ₂ p σt))
          false (id : Fin 4 → Fin 4) Function.injective_id •
        cornerVertex (modelEdges k (quadLabels e01 e12 e23 e03 lx jm)) (by decide)
          (modelState k (quadLabels e01 e12 e23 e03 lx jm) (quadStates k σ₀ σ₂ p σt) 2 3 0
            (by decide) (by decide) (by decide))) ≫ eqToHom p) :
    ∃ e₂ e₁ e, v =
      (nestContract (eqToHom e₂ ≫ legPairing o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) a₂ :
            leg M₀ o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) z₀ ⊗
              leg M₀ o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) a₂ ⟶ 𝟙_ C)
          (eqToHom e₁ ≫ legPairing o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) a₁ :
            leg M₀ o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) c₁ ⊗
              leg M₀ o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) a₁ ⟶ 𝟙_ C) φ χ ≫
        (appIso (leg M₀ o₀ fun e => (z.1 (hc.1.edgeMap e)).out) [a₃, a₀] [c₂]).inv) ≫
        eqToHom e := by
  obtain ⟨p, rfl⟩ := hφ
  obtain ⟨p', rfl⟩ := hχv
  obtain ⟨p'', rfl⟩ := hv
  let O := modelEdges k (quadLabels e01 e12 e23 e03 lx jm)
  have hleg : ∀ {p r : Fin 4} {v : D₀}, (ι₁ v).1 = (f p, f r) →
      O.obj r p = leg M₀ o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) v :=
    fun {p r v} hv => (modelObj_eq_leg k T z.1 hf _ hχ hv).trans
      (hc.obj_eq (fun b e => signed b (z.1 e).out) v).symm
  have hflip : ∀ {v w : D₀} {p r : Fin 4}, (ι₁ v).1 = (f p, f r) → (ι₁ w).1 = (f r, f p) →
      M₀.flip v = w := fun {v w p r} hv hw =>
    hc.1.injective (Subtype.ext (by
      rw [hc.1.flip_apply, hw]
      exact Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv)))
  have hdual : ∀ {v : D₀} {p r : Fin 4} (hpr : p ≠ r), (ι₁ v).1 = (f p, f r) →
      ∀ (eu : O.obj p r ⊗ O.obj r p =
        leg M₀ o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) (M₀.flip v) ⊗
          leg M₀ o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) v),
      eqToHom eu ≫ legPairing o₀ (fun e => (z.1 (hc.1.edgeMap e)).out) v =
        (O.dual r p hpr.symm).ε := by
    intro v p r hpr hv eu
    have hfl : (T.toMap.flip (ι₁ v)).1 = (f r, f p) :=
      Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv)
    refine (eqToHom_comp_legPairing o₀ T.orientation _ (fun e => (z.1 e).out)
      (z' := ι₁ v) (hc.2.1 v) (congrArg (fun e => (z.1 e).out) (hc.1.edgeMap_edge v)) eu
      (by rw [modelObj_eq_leg k T z.1 hf _ hχ hfl,
        modelObj_eq_leg k T z.1 hf _ hχ hv])).trans ?_
    exact legPairing_eq_dual k T z hf _ hχ hpr hv _
  have f₂ : M₀.flip a₂ = z₀ := hflip i₂ j₀
  have f₁ : M₀.flip a₁ = c₁ := hflip i₁ j₁
  have eq : (O.obj 3 0 ⊗ (O.obj 2 3 ⊗ (O.obj 0 2 ⊗ 𝟙_ C)) : C) =
      listObj (leg M₀ o₀ fun e => (z.1 (hc.1.edgeMap e)).out) ([a₃, a₀] ++ [c₂]) := by
    rw [hleg i₃, hleg i₀, hleg j₂]
    rfl
  refine ⟨by rw [f₂], by rw [f₁], eq.symm.trans p'', ?_⟩
  rw [nestContract_four_three (leg M₀ o₀ fun e => (z.1 (hc.1.edgeMap e)).out) (L₁ := [a₃, a₀])
    (L₂ := [c₂]) rfl rfl (hleg i₁) (hleg i₂) (hleg j₀) (hleg j₁) (hleg i₃) (hleg i₀) (hleg j₂)
    (oldCut k e01 e12 e23 e03 lx σ₀ σ₂ jm σ₀ σt) _ (O.dual 0 1 (by decide)).ε
    (O.dual 1 2 (by decide)).ε _ _
    (by rw [eqToHom_trans_assoc]; exact hdual (by decide) i₂ _)
    (by rw [eqToHom_trans_assoc]; exact hdual (by decide) i₁ _) p p' eq,
    sum_weightAt_smul_cornerVertex k e01 e12 e23 e03 lx jm σ₀ σ₂ σt σ₀ hσ]
  simp only [Category.assoc, eqToHom_trans]
  rfl

end Contraction

open Classical in
/-- **The functional of a band after the map of a merge.**  Below, the two cells at the merged
edge are read from it, above, the other cells from the corresponding sides. -/
theorem bandFunctional_comp_partialMap_merge (h : IsReplacement W T T' M e e' q q' g)
    (hK : IsMergeSource π KS)
    (hK' : ∀ s : Finset (Fin nB),
      s ∈ KS'.faces ↔ s.Nonempty ∧ s.image W.target ⊆ {π 0, π 2, π 3})
    (hp : π 1 ∉ Set.range W.target) (hL : (Finset.univ : Finset (Fin 4)) ∈ LW.faces)
    (hQ : (id : Fin 4 → Fin 4) ∈ QW ↔ Equiv.Perm.sign π = 1)
    (hdT : dT.1 = (e (π 1), e (π 3)))
    (hdTu : ((T.rot⁻¹ * Dart.flip K₁) dT).1 = (e (π 3), e (π 2)))
    (hdTw : ((T.rot⁻¹ * Dart.flip K₁) (T.toMap.flip dT)).1 = (e (π 1), e (π 0)))
    (hc : EraseCompatible T.toMap M₀ ι₁ dT T.orientation o₀ b₁.1 b₀.1)
    (hb₁ : ∀ j : ι, T.base.1 (Sum.inr j) = b₁.1 (Sum.inr j))
    (he : M₀.IsVertexErasure M₁ ιv dv) (hE : M₁.IsEdgeErasure T'.toMap κ x)
    (hx : (ι₁ (ιv x)).1 = (e (π 2), e (π 1)))
    (hx' : (ι₁ (ιv (M₁.flip x))).1 = (e (π 0), e (π 1)))
    (hι : ∀ y, q (ι₁ (ιv (κ y))).1.1 = q' y.1.1 ∧ q (ι₁ (ιv (κ y))).1.2 = q' y.1.2)
    (Y : ι → Center C) {Y₀ : F₀ → Option (Center C)}
    (hY₁ : ∀ f, T.colours Y f = Y₀ (hc.1.faceMap f))
    (hnone₁ : Y₀ (hc.1.faceMap (T.toMap.face dT)) = none)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D})
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {b₀' : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f}}
    {b₂ : {b : K₂.OrdTriangle ⊕ ι → K₂.Dart // ∀ f, T'.toMap.face (b f) = f}}
    (hy : b₀'.1 (M₀.face (ιv x)) = ιv x)
    (hz : b₀'.1 (M₀.face (ιv (M₁.flip x))) = ιv (M₁.flip x))
    (hb₀ : ∀ f, f ≠ M₀.face (ιv x) → b₀.1 f = b₀'.1 f)
    (hb₂b : ∀ f, κ (b₂.1 f) ≠ (M₁.rot⁻¹ * M₁.flip) x →
      b₀'.1 (M₀.face (ιv (κ (b₂.1 f)))) = ιv (κ (b₂.1 f)))
    (hb₂ne : ∀ f, κ (b₂.1 f) ≠ (M₁.rot⁻¹ * M₁.flip) x →
      M₀.face (ιv (κ (b₂.1 f))) ≠ M₀.face (ιv x) ∧
        M₀.face (ιv (κ (b₂.1 f))) ≠ M₀.face (ιv (M₁.flip x)))
    (hb' : ∀ f, Y₀ f ≠ none → b₀.1 f = b₀'.1 f)
    (hbT : ∀ f, T'.colours Y f ≠ none → T'.base.1 f = b₂.1 f)
    {Γ₀ : Set E₀} {A₁ : Set F₁} {Γ₁ : Set E₁} {Γ₂ : Set K₂.OrdEdge} {j₀ : Rm → D₀}
    {j₁ : Rm → D₁} {j' : Rm → K₂.Dart} {σ : ι'' → ι}
    (h₀ : IsBandIn Sh M₀ o₀ b₀' Y₀ Γ₀ j₀ fun i => hc.1.faceMap (Sum.inr (σ i)))
    (h₁c : IsCutRim M₁ A₁ Γ₁ j₁ Sh.next)
    (h₂ : IsBandIn Sh T'.toMap T'.orientation b₂ (T'.colours Y) Γ₂ j' fun i => Sum.inr (σ i))
    (hk₁ : KeepsSpineVertex he {f | Y₀ f = none} Γ₀ A₁ Γ₁)
    (hk₂ : KeepsSpine hE A₁ Γ₁ {f | T'.colours Y f = none} Γ₂)
    (hj₁ : ∀ b, ιv (j₁ b) = j₀ b) (hj' : ∀ b, κ (j' b) = j₁ b)
    (hΓ : ∀ y, T'.toMap.edge y ∈ Γ₂ ↔ M₀.edge (ιv (κ y)) ∈ Γ₀)
    (hxΓ : M₀.edge (ιv x) ∉ Γ₀) (hxΓ' : M₀.edge (ιv (M₁.flip x)) ∉ Γ₀)
    (hs₀ : h₀.cutRim.IsCutSphere k C o₀ b₀') (hs₂ : h₂.cutRim.IsCutSphere k C T'.orientation b₂)
    (gr : ∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q)
    (θ : ∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) :
    ((h₂.bandFunctional hs₂ gr θ r.1 D.1⁻¹).comp
        (rebaseState k T'.orientation (T'.colours Y) hbT ⟨r.1, r.2.1⟩).toLinearMap).comp
        (h.partialMap k Y r D) =
      ((h₀.bandFunctional hs₀ gr θ r.1 D.1⁻¹).comp
        (rebaseState k o₀ Y₀ hb' ⟨r.1, r.2.1⟩).toLinearMap).comp
        (eraseCut k T Y hc hb₁ hY₁ hnone₁ ⟨r.1, r.2.1⟩).toLinearMap := by
  have hid : ∀ {w : Fin 4 → Fin 4}, StrictMono w → w = id := fun hw =>
    funext fun i => le_antisymm (hw.le_id i) (hw.id_le i)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have : Finite LW.OrdEdge := Subtype.finite
  have : Finite LW.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C LW) := Fintype.ofFinite _
  have hq := h.source_pushout.strictMono_inl
  have hq' := h.target_pushout.strictMono_inl
  have hcorner : ∀ a, q (e a) = g a := fun a => by
    rw [h.source_pushout.comp_eq, hid W.source_strictMono]
    rfl
  have hu : q (e (π 1)) ∉ Set.range q' := by
    rintro ⟨z, hz⟩
    obtain ⟨z', -, hz'⟩ := h.target_pushout.exists_eq_of_vertex (hz.trans (hcorner _))
    exact hp ⟨z', hz'⟩
  have hm := isMerged_mergeVertex T hc he hx hx'
  obtain ⟨hn, hn'⟩ := colours_merged_eq_none T T' h.disc_sides hc hx hx' hu hY₁
  obtain ⟨⟨t₀, hft₀⟩, hnew, hne, ⟨a₀, a₂, a₃, hw₀, hw₁, i₀, i₂, i₃⟩,
    ⟨c₁, c₂, hwz, j₁c, j₂c⟩, hnext₀, hmerged⟩ :=
    exists_mergeWalks_of_replacement h hK hdT hdTu hdTw hc he hE hx hx' Y hY₁ hnone₁
  have ho'' := orientation_mergeVertex T T' hq hq' hc hι
  have hne₀ : ∀ {v : D₀}, M₀.face v ≠ M₀.face (ιv x) →
      ι₁ (b₀.1 (M₀.face v)) ≠ (T.rot⁻¹ * Dart.flip K₁) dT := fun hv hh =>
    hv ((hc.eq_faceMap_of_new _ hh).trans hnew.symm)
  refine hom_ext_insertAt k T Y fun z => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  -- the labels and states in the places
  obtain ⟨e01, e12, e23, e03, lx, jm, σ₀, σ₂, σt, hzr, hσ⟩ := exists_reads_merge k hK
    (z.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k)
  choose glue hglue using fun (y : LabelledState k C LW)
      (hy : y.restrict W.source W.source_strictMono W.image_source_mem k =
        z.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k) =>
    h.source_pushout.exists_restrict_eq z y hy.symm
  let L₀ : LinearOrder (Fin 4) := LinearOrder.lift' π π.injective
  have hfe : @StrictMono (Fin 4) (Fin n₁) L₀.toPreorder _ fun a => e (π a) :=
    fun _ _ hab => h.source_pushout.strictMono_left hab
  obtain ⟨hχ, hst⟩ := Reads.lift k h.source_pushout hL (hzr σ₀)
  let O := modelEdges k (quadLabels e01 e12 e23 e03 lx jm)
  -- the vertices below
  let l₀ : E₀ → SimpleClass C := fun ed => z.1 (hc.1.edgeMap ed)
  let X₀ : E₀ → C := fun ed => (l₀ ed).out
  let Φ := cutVertex k T Y hc hb₁ hY₁ hnone₁ z a
  let Ψ : ∀ f, 𝟙_ C ⟶ discWord (Y₀ f) (boundaryWord M₀ o₀ b₀'.1 X₀ f) := fun f =>
    discWordTurn (leg M₀ o₀ X₀) ((b₀.2 f).trans (b₀'.2 f).symm) (Y₀ f) (hb' f) (Φ f)
  have hleg₀ : ∀ {p r : Fin 4} {v : D₀}, (ι₁ v).1 = (e (π p), e (π r)) →
      O.obj r p = leg M₀ o₀ X₀ v :=
    fun {p r v} hv => (modelObj_eq_leg k T z.1 hfe _ hχ hv).trans
      (hc.obj_eq (fun b ed => signed b (z.1 ed).out) v).symm
  have hΨnew : ∀ ew, Ψ (M₀.face (ιv x)) =
      oldCut k e01 e12 e23 e03 lx σ₀ σ₂ jm σ₀ σt ≫ eqToHom ew := by
    intro ew
    refine cutVertex_quad_turned k T Y hc hb₁ hY₁ hnone₁ z a hfe e01 e12 e23 e03 lx jm σ₀ σ₂ σ₀
      σt hχ hst ?_ hdT hdTu hdTw hn hw₀ hy hw₁ hx i₂ i₃ _ _ ew
    rw [hnew]
    exact hc.new_faceMap
  have hΨtri : ∀ ew, Ψ (M₀.face (ιv (M₁.flip x))) =
      cornerVertex O (by decide) (modelState k (quadLabels e01 e12 e23 e03 lx jm)
        (quadStates k σ₀ σ₂ σ₀ σt) 2 1 0 (by decide) (by decide) (by decide)) ≫ eqToHom ew := by
    intro ew
    have hb0 := hb₀ _ hne
    show discWordTurn _ _ _ _ (Φ _) = _
    rw [discWordTurn_of_base_eq _ hb0]
    have hd : ι₁ (b₀.1 (M₀.face (ιv (M₁.flip x)))) = ι₁ (ιv (M₁.flip x)) := by rw [hb0, hz]
    refine (congrArg (· ≫ _) (cutVertex_of_corners k T Y hc hb₁ hY₁ hnone₁ z a hfe
      (quadLabels e01 e12 e23 e03 lx jm) hχ (quadStates k σ₀ σ₂ σ₀ σt) hst
      (hne₀ hne) (t := t₀) (hd.symm ▸ hft₀) (x := 0) (y := 1) (w := 2) (by decide) (by decide)
      (by decide) (hd.symm ▸ hx') (hd.symm ▸ hnext₀)
      (ew.trans (congrArg (fun d => discWord _ (listObj (leg M₀ o₀ X₀) (walk M₀ d)))
        hb0.symm)))).trans ?_
    rw [Category.assoc, eqToHom_trans]
  -- the labels above
  let l₂ : K₂.OrdEdge → SimpleClass C := fun ed =>
    z.1 (T.toMap.edge (ι₁ (ιv (κ ⟨ed.1, ed.2.1.ne, ed.2.2⟩))))
  have hl : ∀ y, l₂ (T'.toMap.edge y) = l₀ (M₀.edge (ιv (κ y))) := fun y => by
    simp only [l₀, hc.1.edgeMap_edge]
    refine congrArg z.1 (Subtype.ext ?_)
    let y₀ : K₂.Dart := ⟨(Dart.edge y).1, (Dart.edge y).2.1.ne, (Dart.edge y).2.2⟩
    obtain ⟨u₁, u₂⟩ := edge_ends_eq hq hq' (hι y).1 (hι y).2
    obtain ⟨w₁, w₂⟩ := edge_ends_eq hq hq' (hι y₀).1 (hι y₀).2
    rw [show (Dart.edge y₀).1 = (Dart.edge y).1 from
      congrArg Subtype.val (dif_pos (Dart.edge y).2.1)] at w₁ w₂
    exact Prod.ext (hq.injective (w₁.trans u₁.symm)) (hq.injective (w₂.trans u₂.symm))
  let X₂ : K₂.OrdEdge → C := fun ed => (l₂ ed).out
  have hleg₂ : ∀ y, leg T'.toMap T'.orientation X₂ y = leg M₀ o₀ X₀ (ιv (κ y)) := fun y => by
    show signed (T'.orientation.1 y) (X₂ (T'.toMap.edge y)) = signed _ (X₀ _)
    rw [ho'' y]
    exact congrArg (fun i : SimpleClass C => signed _ i.out) (hl y)
  have hcol : ∀ y, T'.colours Y (T'.toMap.face y) = Y₀ (M₀.face (ιv (κ y))) := fun y => by
    rw [← hc.1.faceMap_face, ← hY₁]
    exact (colours_eq_of_sides T T' hq hq' h.disc_sides Y (hι y)).symm
  have hwalkk : ∀ f, κ (b₂.1 f) ≠ (M₁.rot⁻¹ * M₁.flip) x →
      walk M₀ (ιv (κ (b₂.1 f))) = (walk T'.toMap (b₂.1 f)).map fun y => ιv (κ y) := fun f hf =>
    map_walk_kept he hE hm (hb₂ne f hf).1 (hb₂ne f hf).2
  have hword : ∀ f, κ (b₂.1 f) ≠ (M₁.rot⁻¹ * M₁.flip) x →
      discWord (Y₀ (M₀.face (ιv (κ (b₂.1 f)))))
          (boundaryWord M₀ o₀ b₀'.1 X₀ (M₀.face (ιv (κ (b₂.1 f))))) =
        discWord (T'.colours Y f) (boundaryWord T'.toMap T'.orientation b₂.1 X₂ f) := fun f hf => by
    refine congrArg₂ discWord ((hcol _).symm.trans (by rw [b₂.2])) ?_
    show listObj _ (walk M₀ (b₀'.1 _)) = _
    rw [hb₂b f hf]
    exact (listObj_eq_of_map (P := leg M₀ o₀ X₀) hleg₂ (hwalkk f hf).symm).symm
  -- the merged triangle
  obtain ⟨y₂, hy₂⟩ := hE.exists_eq (y := (M₁.rot⁻¹ * M₁.flip) x)
    (fun hfix => hE.vert_ne (by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq] at hfix
      rw [hfix, M₁.vert_rot_eq]))
    (fun hfix => hE.face_ne (by rw [← hfix, face_next]))
  obtain ⟨y₃, y₄, hwy, k₀, k₁, k₂⟩ := hmerged y₂ hy₂
  let f₂ := T'.toMap.face y₂
  have hf₂n : T'.colours Y f₂ = none := by
    rw [hcol, hy₂, show M₀.face (ιv ((M₁.rot⁻¹ * M₁.flip) x)) = M₀.face (ιv x) from
      (he.face_eq_iff _ _).1 (face_next M₁ x), hn]
  have hf₂ : ∀ f, κ (b₂.1 f) = (M₁.rot⁻¹ * M₁.flip) x ↔ f = f₂ := by
    intro f
    refine ⟨fun hf => ?_, ?_⟩
    · rw [← b₂.2 f, hE.injective (hf.trans hy₂.symm)]
    rintro rfl
    by_contra hf
    obtain ⟨n₁, n₂⟩ := hb₂ne _ hf
    have hin : ∀ {v w : D₀}, (ι₁ v).1 = (ι₁ w).1 → v = w := fun hv =>
      hc.1.injective (Subtype.ext hv)
    have hmem : b₂.1 f₂ ∈ walk T'.toMap y₂ := (mem_walk_iff _ _ _).2 (b₂.2 f₂)
    rw [hwy] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hh | hh | hh
    · exact hf (hh ▸ hy₂)
    · refine n₁ ?_
      rw [hh, hin (k₁.trans i₀.symm)]
      exact (mem_walk_iff M₀ (ιv x) a₀).1 (by rw [hw₁]; simp)
    · refine n₂ ?_
      rw [hh, hin (k₂.trans j₂c.symm)]
      exact (mem_walk_iff M₀ _ c₂).1 (by rw [hwz]; simp)
  have hbf₂ : b₂.1 f₂ = y₂ := hE.injective (((hf₂ f₂).2 rfl).trans hy₂.symm)
  have hobj : ∀ {p r : Fin 4} {y : K₂.Dart}, (ι₁ (ιv (κ y))).1 = (e (π p), e (π r)) →
      O.obj r p = leg T'.toMap T'.orientation X₂ y :=
    fun hv => (hleg₀ hv).trans (hleg₂ _).symm
  have hvw : ∀ f, κ (b₂.1 f) = (M₁.rot⁻¹ * M₁.flip) x →
      (O.obj 3 0 ⊗ (O.obj 2 3 ⊗ (O.obj 0 2 ⊗ 𝟙_ C)) : C) =
        discWord (T'.colours Y f) (boundaryWord T'.toMap T'.orientation b₂.1 X₂ f) := by
    intro f hf
    obtain rfl := (hf₂ f).1 hf
    rw [discWord_of_eq_none hf₂n]
    show _ = listObj _ (walk T'.toMap (b₂.1 f₂))
    rw [hbf₂, hwy, hobj k₀, hobj k₁, hobj k₂]
  let ψ : (𝟙_ C ⟶ O.obj 3 0 ⊗ (O.obj 2 3 ⊗ (O.obj 0 2 ⊗ 𝟙_ C))) →
      ∀ f, 𝟙_ C ⟶ discWord (T'.colours Y f)
        (boundaryWord T'.toMap T'.orientation b₂.1 X₂ f) := fun v f =>
    if hf : κ (b₂.1 f) = (M₁.rot⁻¹ * M₁.flip) x then v ≫ eqToHom (hvw f hf)
    else Ψ (M₀.face (ιv (κ (b₂.1 f)))) ≫ eqToHom (hword f hf)
  have hlam : rimColour T'.toMap j' X₂ = rimColour M₀ j₀ X₀ := funext fun b => by
    simp only [rimColour, T'.toMap.edge_flip_eq, M₀.edge_flip_eq]
    show (l₂ (T'.toMap.edge (j' b))).out = (l₀ (M₀.edge (j₀ b))).out
    rw [hl, hj', hj₁]
  let root := fun Q => gr (rimColour T'.toMap j' X₂) Q ≫ eqToHom (h₂.rootObj_eq X₂ Q)
  obtain ⟨Lin, hLin⟩ := h₂.cutRim.exists_linear_cutScalar hs₂ X₂
    (fun v => discHollow (T'.colours Y) (ψ v)) root
    (show f₂ ∈ {f | T'.colours Y f = none} from hf₂n)
    ((hvw f₂ ((hf₂ f₂).2 rfl)).trans (discWord_of_eq_none hf₂n _))
    (fun v => by
      simp only [discHollow, dif_pos hf₂n, ψ, dif_pos ((hf₂ f₂).2 rfl), Category.assoc,
        eqToHom_trans])
    (fun v v' f hf => by
      simp only [discHollow, ψ, dif_neg fun h' => hf ((hf₂ f).1 h')])
  let Θ : k := ∏ i, θ (rimColour M₀ j₀ X₀) i
    (Ψ (hc.1.faceMap (Sum.inr (σ i))) ≫ eqToHom (h₀.discObj_eq X₀ i))
  have hΘ : ∀ v, ∏ i, θ (rimColour T'.toMap j' X₂) i
      (ψ v (Sum.inr (σ i)) ≫ eqToHom (h₂.discObj_eq X₂ i)) = Θ := by
    intro v
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : κ (b₂.1 (Sum.inr (σ i))) ≠ (M₁.rot⁻¹ * M₁.flip) x := fun hi => by
      have := hf₂n
      rw [← (hf₂ _).1 hi] at this
      exact Option.some_ne_none _ this
    have hg : M₀.face (ιv (κ (b₂.1 (Sum.inr (σ i))))) = hc.1.faceMap (Sum.inr (σ i)) := by
      rw [← hc.1.faceMap_face]
      exact congrArg hc.1.faceMap
        ((face_eq_inr_iff T T' hq hq' h.disc_sides (hι _) (σ i)).2 (b₂.2 _))
    simp only [ψ, dif_neg hi, Category.assoc, eqToHom_trans]
    have key : ∀ {lam lam' : Rm → C} (el : lam' = lam) {f f' : F₀} (hf : f' = f)
        (p : discWord (Y₀ f') (boundaryWord M₀ o₀ b₀'.1 X₀ f') = Sh.discObj lam' i)
        (p' : discWord (Y₀ f) (boundaryWord M₀ o₀ b₀'.1 X₀ f) = Sh.discObj lam i),
        θ lam' i (Ψ f' ≫ eqToHom p) = θ lam i (Ψ f ≫ eqToHom p') := by
      intro lam lam' el f f' hf p p'
      subst el hf
      rfl
    exact key hlam hg _ _
  -- the scalar below
  have hS : h₀.cutRim.cutScalar o₀ b₀' hs₀ X₀ (discHollow Y₀ Ψ)
      (fun Q => gr (rimColour M₀ j₀ X₀) Q ≫ eqToHom (h₀.rootObj_eq X₀ Q)) =
      ∑ p : StateIndex k C,
        O.weightAt (modelState k (quadLabels e01 e12 e23 e03 lx jm) (quadStates k σ₀ σ₂ p σt))
            false (id : Fin 4 → Fin 4) Function.injective_id *
          Lin (cornerVertex O (by decide) (modelState k (quadLabels e01 e12 e23 e03 lx jm)
            (quadStates k σ₀ σ₂ p σt) 2 3 0 (by decide) (by decide) (by decide))) := by
    simp only [← smul_eq_mul, ← map_smul, ← map_sum]
    rw [hLin]
    refine IsCutRim.cutScalar_mergeVertex h₀.cutRim h₁c h₂.cutRim hk₁ hk₂ hj₁ hj' hm ho'' hy hz
      hb₂b hdim hs₀ hs₂ X₀ (X'' := X₂)
      (fun y => congrArg (fun i : SimpleClass C => i.out) (hl y)) _ hw₁ hwz _ (fun f hf hfn => ?_)
      (fun f hfn => ?_) _ _ fun Q => ?_
    · have hg : Y₀ (M₀.face (ιv (κ (b₂.1 f)))) = none := by
        rw [← hcol, b₂.2]
        exact hf
      refine ⟨(discWord_of_eq_none hg _).symm.trans
        ((hword f hfn).trans (discWord_of_eq_none hf _)), ?_⟩
      simp only [discHollow, dif_pos hg, dif_pos (show T'.colours Y f = none from hf), ψ,
        dif_neg hfn, Category.assoc, eqToHom_trans]
    · obtain rfl := (hf₂ f).1 hfn
      have pnew : boundaryWord M₀ o₀ b₀'.1 X₀ (M₀.face (ιv x)) =
          listObj (leg M₀ o₀ X₀) [ιv x, a₂, a₃, a₀] := by
        show listObj _ (walk M₀ (b₀'.1 _)) = _
        rw [hy, hw₁]
      have ptri : boundaryWord M₀ o₀ b₀'.1 X₀ (M₀.face (ιv (M₁.flip x))) =
          listObj (leg M₀ o₀ X₀) [ιv (M₁.flip x), c₁, c₂] := by
        show listObj _ (walk M₀ (b₀'.1 _)) = _
        rw [hz, hwz]
      have qnew : (O.obj 1 2 ⊗ (O.obj 0 1 ⊗ (O.obj 3 0 ⊗ (O.obj 2 3 ⊗ 𝟙_ C))) : C) =
          discWord (Y₀ (M₀.face (ιv x))) (boundaryWord M₀ o₀ b₀'.1 X₀ (M₀.face (ιv x))) := by
        rw [discWord_of_eq_none hn, pnew, hleg₀ (v := ιv x) hx, hleg₀ i₂, hleg₀ i₃, hleg₀ i₀]
      have qtri : (O.obj 1 0 ⊗ (O.obj 2 1 ⊗ (O.obj 0 2 ⊗ 𝟙_ C)) : C) =
          discWord (Y₀ (M₀.face (ιv (M₁.flip x))))
            (boundaryWord M₀ o₀ b₀'.1 X₀ (M₀.face (ιv (M₁.flip x)))) := by
        rw [discWord_of_eq_none hn', ptri, hleg₀ (v := ιv (M₁.flip x)) hx', hleg₀ j₁c, hleg₀ j₂c]
      obtain ⟨e₂, e₁, ev, hev⟩ := exists_eq_nestContract_merge (f := fun a => e (π a)) hfe z hc
        (σ₀ := σ₀) (σ₂ := σ₂) hχ hσ
        hx i₂ i₃ i₀ hx' j₁c j₂c
        (discHollow Y₀ Ψ (M₀.face (ιv x)) ≫ eqToHom pnew)
        (discHollow Y₀ Ψ (M₀.face (ιv (M₁.flip x))) ≫ eqToHom ptri)
        ⟨qnew.trans ((discWord_of_eq_none hn _).trans pnew), by
          simp only [discHollow, dif_pos hn, hΨnew qnew, Category.assoc, eqToHom_trans]⟩
        ⟨qtri.trans ((discWord_of_eq_none hn' _).trans ptri), by
          simp only [discHollow, dif_pos hn', hΨtri qtri, Category.assoc, eqToHom_trans]
          rfl⟩
        (discHollow (T'.colours Y) (ψ _) f₂)
        ⟨(hvw f₂ hfn).trans (discWord_of_eq_none hf₂n _), by
          simp only [discHollow, dif_pos hf₂n, ψ, dif_pos hfn, Category.assoc, eqToHom_trans]
          rfl⟩
      exact ⟨e₂, e₁, pnew, ptri, ev, hev⟩
    · refine ⟨(h₀.rootObj_eq X₀ Q).symm.trans (Eq.trans (by rw [hlam]) (h₂.rootObj_eq X₂ Q)), ?_⟩
      rw [Category.assoc, eqToHom_trans]
      exact eqToHom_congr_family (fun lam => gr lam Q) hlam _ _
  -- the two sides
  have hlab₀ : ∀ {v : D₀} {p r : Fin 4}, (ι₁ v).1 = (e (π p), e (π r)) →
      l₀ (M₀.edge v) = quadLabels e01 e12 e23 e03 lx jm p r ∨
        l₀ (M₀.edge v) = quadLabels e01 e12 e23 e03 lx jm r p := fun {v p r} hv => by
    simp only [l₀, hc.1.edgeMap_edge]
    rcases lt_or_gt_of_ne (ι₁ v).2.1 with hlt | hlt
    · exact Or.inl (hχ _ p r ((congrArg Subtype.val (dif_pos hlt)).trans hv))
    · exact Or.inr (hχ _ r p ((congrArg Subtype.val (dif_neg hlt.not_gt)).trans
        (Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv))))
  have hl12 : l₀ (M₀.edge (ιv x)) = e12 := (hlab₀ (p := 2) (r := 1) hx).elim id id
  have hl01 : l₀ (M₀.edge (ιv (M₁.flip x))) = e01 := (hlab₀ (p := 0) (r := 1) hx').elim id id
  have hlx : z.1 (T.toMap.edge dT) = lx := by
    rcases lt_or_gt_of_ne dT.2.1 with hlt | hlt
    · exact hχ _ 1 3 ((congrArg Subtype.val (dif_pos hlt)).trans hdT)
    · exact hχ _ 3 1 ((congrArg Subtype.val (dif_neg hlt.not_gt)).trans
        (Prod.ext (congrArg Prod.snd hdT) (congrArg Prod.fst hdT)))
  let F : StateIndex k C → k := fun p => D.1⁻¹ * (r.1 e01 * r.1 e12 * r.1 lx) *
    O.weightAt (modelState k (quadLabels e01 e12 e23 e03 lx jm) (quadStates k σ₀ σ₂ p σt))
      false (id : Fin 4 → Fin 4) Function.injective_id *
    (bandWeight Γ₂ j' T'.toMap r.1 D.1⁻¹ l₂ *
      (Lin (cornerVertex O (by decide) (modelState k (quadLabels e01 e12 e23 e03 lx jm)
        (quadStates k σ₀ σ₂ p σt) 2 3 0 (by decide) (by decide) (by decide))) * Θ))
  have hrhs : h₀.bandFunctional hs₀ gr θ r.1 D.1⁻¹ (rebaseState k o₀ Y₀ hb' ⟨r.1, r.2.1⟩
      (eraseCut k T Y hc hb₁ hY₁ hnone₁ ⟨r.1, r.2.1⟩
        (insertAt k T Y z (PiTensorProduct.tprod k a)))) = ∑ p, F p := by
    rw [eraseCut_insertAt, map_smul, map_smul, rebaseState_tprod]
    show r.1 (z.1 (T.toMap.edge dT)) • h₀.bandFunctional hs₀ gr θ r.1 D.1⁻¹
      (discLabelIncl k M₀ o₀ b₀' Y₀ l₀ (PiTensorProduct.tprod k Ψ)) = _
    rw [h₀.bandFunctional_tprod, hlx, hS,
      bandWeight_mergeVertex he hE hm hxΓ hxΓ' hΓ
        (fun b => (congrArg ιv (hj' b)).trans (hj₁ b)) r.1 D.1⁻¹ l₀ l₂ hl, hl12, hl01]
    simp only [F, Finset.sum_mul, Finset.mul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hrhs]
  -- the corners of the merged triangle
  have hp' : ∀ a : Fin 4, a ≠ 1 → π a ∈ Set.range W.target := by
    have hmem : ∀ (y : K₂.Dart) (a : Fin 4), (ι₁ (ιv (κ y))).1.1 = e (π a) →
        π a ∈ Set.range W.target := fun y a hy => by
      obtain ⟨z', -, hz'⟩ := h.target_pushout.exists_eq_of_vertex
        ((hι y).1.symm.trans ((congrArg q hy).trans (hcorner _)))
      exact ⟨z', hz'⟩
    intro a ha
    have h3 : ∀ a : Fin 4, a ≠ 1 → a = 0 ∨ a = 3 ∨ a = 2 := by decide
    rcases h3 a ha with rfl | rfl | rfl
    exacts [hmem y₂ 0 (congrArg Prod.fst k₀), hmem y₃ 3 (congrArg Prod.fst k₁),
      hmem y₄ 2 (congrArg Prod.fst k₂)]
  choose pre hpre using fun a : {a : Fin 4 // a ≠ 1} => hp' a.1 a.2
  have hf' : @StrictMono {a : Fin 4 // a ≠ 1} (Fin n₂)
      (@Subtype.preorder _ L₀.toPreorder _) _ fun a => e' (pre a) := fun a b hab => by
    refine h.target_pushout.strictMono_left (W.target_strictMono.lt_iff_lt.1 ?_)
    rw [hpre, hpre]
    exact hab
  have hends : ∀ (y : K₂.Dart) (a b : {a : Fin 4 // a ≠ 1}),
      (ι₁ (ιv (κ y))).1 = (e (π a.1), e (π b.1)) → y.1 = (e' (pre a), e' (pre b)) := by
    intro y a b hy
    refine Prod.ext (hq'.injective ?_) (hq'.injective ?_)
    · rw [← (hι y).1, hy, hcorner, h.target_pushout.comp_eq, hpre]
    · rw [← (hι y).2, hy, hcorner, h.target_pushout.comp_eq, hpre]
  -- the sum over the states of the tetrahedron
  refine (congrArg _ (congrArg _ (LinearMap.congr_fun (partialMap_insertAt k h Y r D z glue hglue)
    (PiTensorProduct.tprod k a)))).trans ?_
  rw [LinearMap.sum_apply, map_sum, map_sum]
  let G : LabelledState k C LW → k := fun y =>
    h₂.bandFunctional hs₂ gr θ r.1 D.1⁻¹ (rebaseState k T'.orientation (T'.colours Y) hbT
      ⟨r.1, r.2.1⟩
      ((dite (y.restrict W.source W.source_strictMono W.image_source_mem k =
          z.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k)
        (fun hy => W.stateWeight k ⟨r.1, r.2.1⟩ D y • (insertAt k T' Y (h.second k (glue y hy)) ∘ₗ
          discTransport k (a := T.discSides Y z.1)
            (b := T'.discSides Y (h.second k (glue y hy)).1)
            fun j => (T.discSides_congr Y (congrArg Sigma.fst (hglue y hy).1.symm) j).trans
              (_root_.TuraevViro.Excision.discSides_mapEdge_eq T T'
                h.source_pushout.strictMono_inl h.target_pushout.strictMono_inl
                h.source_pushout.image_inl_mem h.target_pushout.image_inl_mem Y h.disc_sides
                (glue y hy).1 j)))
        fun _ => 0) (PiTensorProduct.tprod k a)))
  refine (Finset.sum_congr rfl fun y _ => ?_).trans (sum_merge_eq k hK hL W.source_strictMono
    W.image_source_mem _ hzr G F (fun y p hy hyz => ?_) fun p hbad => ?_)
  · by_cases hy : y.restrict W.source W.source_strictMono W.image_source_mem k =
        z.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k
    · rw [if_pos hy]
    · rw [if_neg hy, dif_neg hy, LinearMap.zero_apply, map_zero, map_zero]
  · -- a labelled state of the tetrahedron
    simp only [G, dif_pos hyz, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
      stateWeight_eq_weightAt_merge k W hK hK' hp hp' hL hQ _ D y hy]
    rw [discTransport, PiTensorProduct.map_tprod, insertAt_tprod, rebaseState_tprod]
    obtain ⟨hgx, hgy⟩ := hglue y hyz
    have hlab : ∀ ed, (h.second k (glue y hyz)).1 ed = l₂ ed := fun ed => by
      let y₀ : K₂.Dart := ⟨ed.1, ed.2.1.ne, ed.2.2⟩
      obtain ⟨w₁, w₂⟩ := edge_ends_eq hq hq' (hι y₀).1 (hι y₀).2
      have hed : Dart.edge y₀ = ed := dif_pos ed.2.1
      rw [hed] at w₁ w₂
      show _ = z.1 _
      rw [← hgx]
      exact congrArg (glue y hyz).1 (Subtype.ext (Prod.ext w₁ w₂).symm)
    obtain ⟨hχ', hst'⟩ := Reads.lift_target k h.target_pushout hK' pre hpre
      (z := h.second k (glue y hyz)) (y := y) (by
        rw [h.target_pushout.restrict_restrict_eq (glue y hyz)]
        exact congrArg (fun w : LabelledState k C LW =>
          w.restrict W.target h.target_pushout.strictMono_right h.target_pushout.image_right_mem k)
          hgy) hy
    let v := cornerVertex O (by decide) (modelState k (quadLabels e01 e12 e23 e03 lx jm)
      (quadStates k σ₀ σ₂ p σt) 2 3 0 (by decide) (by decide) (by decide))
    rw [discLabelIncl_tprod_congr k T'.toMap T'.orientation b₂ (T'.colours Y) (funext hlab) _ (ψ v)
      (fun f => ?_), h₂.bandFunctional_tprod, hΘ v, ← hLin v]
    · rfl
    by_cases hf : κ (b₂.1 f) = (M₁.rot⁻¹ * M₁.flip) x
    · have hff := (hf₂ f).1 hf
      simp only [ψ, dif_pos hf]
      have hy₂f : b₂.1 f = y₂ := by rw [hff, hbf₂]
      have hface : ∃ t', T'.face y₂ = Sum.inl t' := by
        rcases hcase : T'.face y₂ with t' | i
        · exact ⟨t', rfl⟩
        · have := hf₂n
          rw [show f₂ = Sum.inr i from hcase] at this
          exact absurd this (Option.some_ne_none _)
      obtain ⟨t', ht'⟩ := hface
      have hN : (T'.rot⁻¹ * Dart.flip K₂) y₂ = y₃ := by
        have := (triangle_cycle T' ht').1.symm.trans hwy
        simp only [List.cons.injEq] at this
        exact this.2.1
      refine (congrArg (· ≫ _) (discWordTurn_cellVector_of_corners k T' Y _ _ b₂ hbT
        (hff.symm ▸ hf₂n) hf' (fun a b => quadLabels e01 e12 e23 e03 lx jm a.1 b.1) hχ'
        (fun a b c => quadStates k σ₀ σ₂ p σt a.1 b.1 c.1) hst'
        (x := ⟨0, by decide⟩) (y := ⟨3, by decide⟩) (w := ⟨2, by decide⟩) (by simp) (by simp)
        (by simp) (by rw [hy₂f]; exact hends y₂ _ _ k₀)
        (by rw [hy₂f, hN]; exact hends y₃ _ _ k₁)
        ((hvw f hf).trans (by simp only [X₂, hlab])))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))
    · obtain ⟨hg₁, -⟩ := hb₂ne f hf
      simp only [ψ, dif_neg hf]
      show _ = discWordTurn _ _ _ _ (Φ _) ≫ _
      rw [discWordTurn_of_base_eq _ (hb₀ _ hg₁)]
      have hbase : b₀.1 (M₀.face (ιv (κ (b₂.1 f)))) = ιv (κ (b₂.1 f)) :=
        (hb₀ _ hg₁).trans (hb₂b f hf)
      have hdisc : ∀ i : ι, f = Sum.inr i ↔
          T.face (ι₁ (b₀.1 (M₀.face (ιv (κ (b₂.1 f)))))) = Sum.inr i := fun i => by
        rw [hbase, face_eq_inr_iff T T' hq hq' h.disc_sides (hι _) i]
        exact iff_of_eq (congrArg (· = Sum.inr i) (b₂.2 f).symm)
      have hw : walk T.toMap (ι₁ (b₀.1 (M₀.face (ιv (κ (b₂.1 f)))))) =
          (walk T'.toMap (b₂.1 f)).map fun y => ι₁ (ιv (κ y)) := by
        have := hc.map_walk_old _ (hne₀ hg₁)
        rw [hc.base_old _ (hne₀ hg₁), hbase, hwalkk f hf, List.map_map] at this
        rw [hbase]
        exact this.symm
      show _ = (cutVertex k T Y hc hb₁ hY₁ hnone₁ z a _ ≫ _) ≫ _
      rw [← discWordTurn_cellVector_eq_cutVertex k T Y hc hb₁ hY₁ hnone₁ z a hq hq'
        h.source_pushout.image_inl_mem h.target_pushout.image_inl_mem b₂ hbT (hne₀ hg₁)
        (fun y => ι₁ (ιv (κ y))) hw hι hdisc (glue y hyz) hgx rfl _ (fun i => ⟨_, rfl⟩)
        ((show discWord (T'.colours Y f) (boundaryWord T'.toMap T'.orientation b₂.1
            (fun ed => ((h.second k (glue y hyz)).1 ed).out) f) =
          discWord (T'.colours Y f) (boundaryWord T'.toMap T'.orientation b₂.1 X₂ f) by
            simp only [X₂, hlab]).trans ((hword f hf).symm.trans
              (congrArg (fun d => discWord _ (listObj (leg M₀ o₀ X₀) (walk M₀ d)))
                (hb₀ _ hg₁).symm)))]
      simp only [Category.assoc, eqToHom_trans]
      rfl
  · -- states that do not fit
    obtain ⟨p₀, p₁, p₂, h₀₁, h₁₂, hne'⟩ := hbad
    have hne₀ : p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ :=
      ⟨fun hh => h₀₁.ne (congrArg π hh), fun hh => (h₀₁.trans h₁₂).ne (congrArg π hh),
        fun hh => h₁₂.ne (congrArg π hh)⟩
    have hm₁ : 2 - (p₀ + p₁ + p₂) = 1 := by
      by_contra hm₁
      refine hne' ?_
      obtain ⟨hze, hzt⟩ := hzr p
      let tt : KS.OrdTriangle := ⟨(π p₀, π p₁, π p₂), h₀₁, h₁₂,
        (hK.triple_mem_iff hne₀.1 hne₀.2.1 hne₀.2.2).2 hm₁⟩
      rw [hzt tt p₀ p₁ p₂ rfl]
      exact Prod.ext (hze _ p₁ p₂ rfl) (Prod.ext (hze _ p₀ p₂ rfl) (hze _ p₀ p₁ rfl))
    have hzero : modelState k (quadLabels e01 e12 e23 e03 lx jm) (quadStates k σ₀ σ₂ p σt) 2 3 0
        (by decide) (by decide) (by decide) = 0 := by
      refine modelState_eq_zero k _ _ _ _ _ fun a b c hab hbc hset => ?_
      have e₀ : ({a, b, c} : Finset (Fin 4)) = {2, 3, 0} :=
        Finset.coe_injective (by simpa using hset)
      have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
          ({a, b, c} : Finset (Fin 4)) = {2, 3, 0} → 2 - (a + b + c) = 1 := by decide
      obtain ⟨rfl, rfl, rfl⟩ := sorted_unique (π := π) hab hbc h₀₁ h₁₂
        ((key a b c (fun hh => (show π a < π b from hab).ne (congrArg π hh))
          (fun hh => ((show π a < π b from hab).trans hbc).ne (congrArg π hh))
          (fun hh => (show π b < π c from hbc).ne (congrArg π hh)) e₀).trans hm₁.symm)
      exact hne'
    simp only [F, hzero, cornerVertex]
    simp

end ShortProofs.TuraevViroExtended
