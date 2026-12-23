import Canon.Lemmas.StringNet.EdgeMoveCylinder
import Canon.Lemmas.StringNet.LoopResolution
import Canon.Lemmas.StringNet.VertexMoveCylinder
import Canon.Lemmas.StringNet.VertexPassing

/-!
# The addition of a vertex gives ground vectors of the new plaquette

Let `M'` be the map `M` with a vertex of valency two erased. The state-sum operator of the
addition of the vertex, followed by the map to string nets, is a multiple of unbundling the
merged strand and applying the plaquette operator of the new vertex: the loop of that plaquette
beside the merged strand is resolved into pairs of simple strands across the two halves. Hence
the operator of the addition of the vertex intertwines the state sums of the cylinders on the
ground vectors.

## Main definitions

* `StringNet.mergeIso`: two isomorphisms of strands, on the strand that they may form.
* `StringNet.halvesLabel`: a labelling of the edges of the old map from a labelling of the new
  one and two labels of the halves of the merged edge.

## Main results

* `StringNet.weightedDualGraphMap_comp_weightedAddVertex`: the addition of a vertex, in string
  nets.
* `StringNet.weightedCylinderSum_comp_weightedAddVertex_comp_weightedCylinderSum`:
  `A ∘ H ∘ A' = H ∘ A'`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum
open scoped TensorProduct

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two isomorphisms of strands, on the strand that they may form. -/
def mergeIso : ∀ (a : Bool) {A A' Z Z' : C}, (A ≅ A') → (Z ≅ Z') →
    (mergeColour a A Z ≅ mergeColour a A' Z')
  | true, _, _, _, _, f, g => f ⊗ᵢ g
  | false, _, _, _, _, f, _ => f

/-- The morphism of `StringNet.mergeIso`. -/
theorem mergeIso_hom : ∀ (a : Bool) {A A' Z Z' : C} (f : A ≅ A') (g : Z ≅ Z'),
    (mergeIso a f g).hom = mergeHom a f.hom g.hom
  | true, _, _, _, _, _, _ => rfl
  | false, _, _, _, _, _, _ => rfl

/-- The label of the first half, of the second half, or a third label. -/
def pickLabel {I : Type*} : Bool → Bool → I → I → I → I
  | _, true, _, j, _ => j
  | true, false, i, _, _ => i
  | false, false, _, _, l => l

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- A loop between a strand and a unit strand is a loop to the right of their product. -/
theorem exists_splitLeg_eq_capRight {P Z U A : C} (hU : U = 𝟙_ C) :
    ∃ (γ₁ : (P ⊗ Z) ⊗ A ≅ ((P ⊗ (Z ⊗ U)) ⊗ 𝟙_ C) ⊗ A)
      (γ₂ : ((Aᘁ : C) ⊗ U) ⊗ 𝟙_ C ≅ (Aᘁ : C)),
      splitLeg (η_ A (Aᘁ : C)) P Z U (𝟙_ C) ≫ (γ₁.hom ⊗ₘ γ₂.hom) =
          capRight A ((P ⊗ (Z ⊗ U)) ⊗ 𝟙_ C) ∧
        (γ₁.inv ⊗ₘ γ₂.inv) ≫ joinLeg (pivotalEvaluation A) P Z U (𝟙_ C) =
          cupRight A ((P ⊗ (Z ⊗ U)) ⊗ 𝟙_ C) := by
  subst hU
  refine ⟨whiskerRightIso (whiskerLeftIso P (ρ_ Z).symm ≪≫ (ρ_ _).symm) A, ρ_ _ ≪≫ ρ_ _, ?_, ?_⟩
  · simp only [splitLeg, capRight, whiskerRightIso_hom, Iso.trans_hom, whiskerLeftIso_hom,
      Iso.symm_hom]
    monoidal
  · simp only [joinLeg, cupRight, whiskerRightIso_inv, Iso.trans_inv, whiskerLeftIso_inv,
      Iso.symm_inv]
    monoidal

end Algebra

section Pair

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

omit [IsAlgClosed k] [IsFusion k C] in
/-- A dual pair for the trace pairing, carried along two isomorphisms, is a dual pair. -/
theorem isDualPair_conj_iso {X X' Y Y' : C} (e : X' ≅ X) (f : Y ≅ Y') {ι : Type*} [Fintype ι]
    {b : ι → (X ⟶ Y)} {b' : ι → (Y ⟶ X)}
    (h : IsDualPair (tracePairing (scalarTraceForm k) X Y) b b') :
    IsDualPair (tracePairing (scalarTraceForm k) X' Y') (fun i => e.hom ≫ b i ≫ f.hom)
      (fun i => f.inv ≫ b' i ≫ e.inv) := by
  have key := h.map_flip (q := tracePairing (scalarTraceForm k) Y' X')
    (Linear.homCongr k e.symm f).toLinearMap (Linear.homCongr k f e.symm).toLinearMap
    (Linear.homCongr k e.symm f).surjective (Linear.homCongr k f e.symm).surjective fun x y => by
      simp only [LinearEquiv.coe_coe, Linear.homCongr_apply, Iso.symm_inv, Iso.symm_hom,
        tracePairing_apply]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [scalarTraceForm_comp_comm k f.inv, scalarTraceForm_comp_comm k x y]
      simp
  simpa only [LinearEquiv.coe_coe, Linear.homCongr_apply, Iso.symm_inv, Iso.symm_hom,
    Category.assoc] using isDualPair_tracePairing_symm k key

end Pair

section Move

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}

/-- The labelling of the edges of the old map with the labels `i`, `j` on the two halves of the
merged edge and a labelling of the new map elsewhere. -/
noncomputable def halvesLabel {I : Type*} (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    (l : E' → I) (i j : I) (e : E) : I :=
  pickLabel (isFirstHalf h o' e) (isSecondHalf h o' e) i j (l (h.edgeMap e))

/-- The halves of the merged edge are two edges, the edge made of them is the merged edge, and
every other edge is an edge of the new map. -/
theorem halves_spec (h : M.IsVertexErasure M' ι d) (o' : Orientation M') :
    isSecondHalf h o' (firstHalf h o') = false ∧
      h.edgeMap (firstHalf h o') = h.edgeMap (M.edge d) ∧
      h.edgeMap (secondHalf h o') = h.edgeMap (M.edge d) ∧
      ∀ e, isFirstHalf h o' e = false → isSecondHalf h o' e = false →
        h.edgeMap e ≠ h.edgeMap (M.edge d) ∧
          M.edge (ι (posDart M' o' (h.edgeMap e))) = e := by
  refine ⟨isSecondHalf_edge_posDart h o' _, edgeMap_edge_posDart h o' _,
    (edgeMap_edge_faceStep_of_isMerged h (isMerged_posDart_edgeMap h o')).trans
      (edge_posDart M' o' _), fun e h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := ne_edge_of_isFirstHalf_eq_false h o' h1 h2
  have hne : ∀ x, h.edgeMap x = h.edgeMap e → x = e := fun x hx => by
    rcases (h.edgeMap_eq_iff _ _).1 hx with h5 | ⟨-, h5 | h5⟩
    · exact h5
    · exact absurd h5.symm h3
    · exact absurd h5.symm h4
  exact ⟨fun hx => h3 (hne _ hx.symm).symm, hne _ (edgeMap_edge_posDart h o' _)⟩

variable [Preadditive C] {k : Type w} [Field k] [Linear k C]

omit [PivotalCategoryB C] in
/-- The isomorphism of the colours of `StringNet.halvesColour` on an unbundled graph with the
labels of `StringNet.halvesLabel`. -/
noncomputable def pickUnitIso : ∀ (b c : Bool) (i j l : SimpleClass C),
    pick b c i.out j.out ((unitDual C ⊗ unitOr c l.out) ⊗ 𝟙_ C) ≅ (pickLabel b c i j l).out
  | true, true, _, _, _ => Iso.refl _
  | false, true, _, _, _ => Iso.refl _
  | true, false, _, _, _ => Iso.refl _
  | false, false, _, _, l => (unitLegIso C l.out).symm

variable [MonoidalPreadditive C] [MonoidalLinear k C] {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)

variable (k) in
omit [PivotalCategoryB C] in
/-- Pairs of morphisms on the strands of the new graph may be absorbed in the pairs of
`StringNet.addVertexMk`. -/
theorem addVertexMk_comp [PivotalCategoryB C] (Y : E → C) {W W' : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' Y e)
    (γ : ∀ e, eraseVertexColour M ι d o' Y e ⟶ W e)
    (p : ∀ e, W' e ⟶ W e) (q : ∀ e, W e ⟶ W' e)
    (ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W' f) :
    addVertexMk k h ho hbase hbase' Y β γ
        (fun f => ψ f ≫ listMap (fun x => signedMap (o'.1 x) (p (M'.edge x)) (q (M'.edge x)))
          (walk M' (base' f))) =
      addVertexMk k h ho hbase hbase' Y (fun e => p e ≫ β e) (fun e => γ e ≫ q e) ψ := by
  unfold addVertexMk
  congr 1
  funext f
  obtain ⟨f, rfl⟩ := (firstSideFace h hbase').surjective f
  refine (addVertexWord_apply h ho hbase hbase' Y _ _ f).trans
    (Eq.trans ?_ (addVertexWord_apply h ho hbase hbase' Y _ ψ f).symm)
  rw [Category.assoc, ← Category.assoc (listMap _ _) (listMap _ _), ← listMap_comp]
  simp only [signedMap_comp]

variable (o') in
/-- The isomorphism of the colours of the two halves with the vertex erased. -/
noncomputable def eraseVertexHalvesIso (l : E' → SimpleClass C) (i j : SimpleClass C) (e : E') :
    eraseVertexColour M ι d o'
        (halvesColour h o' (unbundleColour h o' fun e => (l e).out) i.out j.out) e ≅
      eraseVertexColour M ι d o' (fun e => (halvesLabel h o' l i j e).out) e :=
  mergeIso _
    (pickUnitIso (isFirstHalf h o' (M.edge (ι (posDart M' o' e))))
      (isSecondHalf h o' (M.edge (ι (posDart M' o' e)))) i j
      (l (h.edgeMap (M.edge (ι (posDart M' o' e))))))
    (pickUnitIso (isFirstHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
      (isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))) i j
      (l (h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))))

variable (k) in
/-- A graph with simple strands on the two halves of the merged edge of an unbundled graph has
the simple colours of `StringNet.halvesLabel`. -/
theorem halvesMk_unbundle_eq_addVertexMk (l : E' → SimpleClass C)
    (ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f) (i j : SimpleClass C)
    (ex : (unitDual C ⊗ (unbundleColour h o' (fun e => (l e).out) (firstHalf h o') ⊗
      unbundleColour h o' (fun e => (l e).out) (secondHalf h o'))) ⊗ 𝟙_ C ⟶ i.out ⊗ j.out)
    (co : i.out ⊗ j.out ⟶ (unitDual C ⊗ (unbundleColour h o' (fun e => (l e).out) (firstHalf h o') ⊗
      unbundleColour h o' (fun e => (l e).out) (secondHalf h o'))) ⊗ 𝟙_ C) :
    halvesMk k h ho hbase hbase' (unbundleColour h o' fun e => (l e).out)
        (fun f => ψ f ≫ listMap (fun x => signedMap (o'.1 x)
          (unbundleIso h o' (fun e => (l e).out) (M'.edge x)).inv
          (unbundleIso h o' (fun e => (l e).out) (M'.edge x)).hom) (walk M' (base' f)))
        i.out j.out ex co =
      addVertexMk k h ho hbase hbase' (fun e => (halvesLabel h o' l i j e).out)
        (fun e => (unbundleIso h o' (fun e => (l e).out) e).inv ≫
          passIn h o' (unbundleColour h o' fun e => (l e).out) ex e ≫
          (eraseVertexHalvesIso o' h l i j e).hom)
        (fun e => ((eraseVertexHalvesIso o' h l i j e).inv ≫
          passOut h o' (unbundleColour h o' fun e => (l e).out) co e) ≫
          (unbundleIso h o' (fun e => (l e).out) e).hom) ψ := by
  rw [halvesMk_apply]
  refine (addVertexMk_comp k h ho hbase hbase' _ _ _ (fun e => (unbundleIso h o' (fun e => (l e).out) e).inv)
    (fun e => (unbundleIso h o' (fun e => (l e).out) e).hom) ψ).trans ?_
  let g : ∀ e : E, halvesColour h o' (unbundleColour h o' fun e => (l e).out) i.out j.out e ≅
      (halvesLabel h o' l i j e).out := fun e =>
    pickUnitIso (isFirstHalf h o' e) (isSecondHalf h o' e) i j (l (h.edgeMap e))
  have hG : ∀ e, eraseVertexHom M ι d o' (fun e => (g e).hom) e =
      (eraseVertexHalvesIso o' h l i j e).hom := fun e => (mergeIso_hom _ _ _).symm
  have key := addVertexMk_slide k h ho hbase hbase' (fun e => (g e).hom)
    (fun e => (unbundleIso h o' (fun e => (l e).out) e).inv ≫
      passIn h o' (unbundleColour h o' fun e => (l e).out) ex e)
    (fun e => ((eraseVertexHalvesIso o' h l i j e).inv ≫
      passOut h o' (unbundleColour h o' fun e => (l e).out) co e) ≫
      (unbundleIso h o' (fun e => (l e).out) e).hom) ψ
  simp only [hG, Category.assoc, Iso.hom_inv_id_assoc] at key
  simp only [Category.assoc]
  exact key

end Move

section Sum

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C] in
/-- The map to string nets on the vertices of a change of colours followed by making two legs
of the leg across the merged edge. -/
theorem weightedDualGraphMap_addVertexTensor (r : SimpleClass C → k) (l : E → SimpleClass C)
    {W : E' → C} (u : ∀ x : D', leg M' o' W x ⟶
      leg M' o' (eraseVertexColour M ι d o' fun e => (l e).out) x)
    (ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) :
    (weightedDualGraphMap k M o base r ∘ₗ labelIncl k C M o base l ∘ₗ
        addVertexTensor k h ho hbase hbase' fun e => (l e).out)
          (PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C) (listMap u (walk M' (base' f))))
            (PiTensorProduct.tprod k ψ)) =
      (∏ᶠ e, r (l e)) •
        mk k M o base (fun e => (l e).out) (addVertexWord h ho hbase hbase' _ u ψ) := by
  have h1 : addVertexTensor k h ho hbase hbase' (fun e => (l e).out)
      (PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C) (listMap u (walk M' (base' f))))
        (PiTensorProduct.tprod k ψ)) =
      PiTensorProduct.tprod k (addVertexWord h ho hbase hbase' _ u ψ) := by
    rw [addVertexTensor, LinearMap.comp_apply, PiTensorProduct.map_tprod,
      PiTensorProduct.map_tprod, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq,
      PiTensorProduct.reindex_tprod]
    congr 1
    funext f
    exact ((addVertexWord_apply h ho hbase hbase' _ u ψ f).trans (Category.assoc _ _ _).symm).symm
  refine (congrArg (fun z => weightedDualGraphMap k M o base r (labelIncl k C M o base l z))
    h1).trans ?_
  exact weightedDualGraphMap_labelIncl_labelTprod r l _

omit [CharZero k] in
/-- The loop of the new plaquette on the unbundled graph of a graph with simple colours,
resolved into simple strands on the two halves of the merged edge. -/
theorem sum_scalarDim_smul_loops_unbundleNet [Fintype (SimpleClass C)] (l : E' → SimpleClass C)
    (ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f)
    {ι₁ : SimpleClass C → SimpleClass C → Type*} [∀ i j, Fintype (ι₁ i j)]
    (b : ∀ i j, ι₁ i j →
      ((unitDual C ⊗ (unbundleColour h o' (fun e => (l e).out) (firstHalf h o') ⊗
        unbundleColour h o' (fun e => (l e).out) (secondHalf h o'))) ⊗ 𝟙_ C ⟶ i.out ⊗ j.out))
    (b' : ∀ i j, ι₁ i j →
      (i.out ⊗ j.out ⟶ (unitDual C ⊗ (unbundleColour h o' (fun e => (l e).out) (firstHalf h o') ⊗
        unbundleColour h o' (fun e => (l e).out) (secondHalf h o'))) ⊗ 𝟙_ C))
    (hb : ∀ i j, IsDualPair (tracePairing (scalarTraceForm k) _ _) (b i j) (b' i j)) :
    ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out •
        loops k M o base (loopAt (M.vert d) a.out)
          (unbundleNet k h ho hbase hbase' (mk k M' o' base' (fun e => (l e).out) ψ)) =
      ∑ i : SimpleClass C, ∑ j : SimpleClass C,
        (PivotalCategoryB.scalarDim k i.out * PivotalCategoryB.scalarDim k j.out) •
          ∑ t, addVertexMk k h ho hbase hbase' (fun e => (halvesLabel h o' l i j e).out)
            (fun e => (unbundleIso h o' (fun e => (l e).out) e).inv ≫
              passIn h o' (unbundleColour h o' fun e => (l e).out) (b i j t) e ≫
              (eraseVertexHalvesIso o' h l i j e).hom)
            (fun e => ((eraseVertexHalvesIso o' h l i j e).inv ≫
              passOut h o' (unbundleColour h o' fun e => (l e).out) (b' i j t) e) ≫
              (unbundleIso h o' (fun e => (l e).out) e).hom) ψ := by
  let U := unbundleColour h o' fun e => (l e).out
  have hU : U (secondHalf h o') = 𝟙_ C := by
    have h2 : isSecondHalf h o' (secondHalf h o') = true :=
      isSecondHalf_edge_faceStep h o' (isMerged_posDart_edgeMap h o')
    simp only [U, unbundleColour, h2, unitOr]
  let Ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base' (eraseVertexColour M ι d o' U) f := fun f =>
    ψ f ≫ listMap (fun x => signedMap (o'.1 x)
      (unbundleIso h o' (fun e => (l e).out) (M'.edge x)).inv
      (unbundleIso h o' (fun e => (l e).out) (M'.edge x)).hom) (walk M' (base' f))
  have hΨ : (fun f => unbundleVertex h ho hbase hbase' (fun e => (l e).out) ψ
      (M.face (ι (base' f))) ≫ (wordIso h ho hbase U f).hom) = Ψ := funext fun f => by
    rw [unbundleVertex_apply, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let Φ := halvesMk k h ho hbase hbase' U Ψ
  have hΦ : ∀ {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂) (ex : _ ⟶ Y₁' ⊗ Y₂')
      (co : Y₁ ⊗ Y₂ ⟶ _), Φ Y₁ Y₂ (ex ≫ (g₁ ⊗ₘ g₂)) co = Φ Y₁' Y₂' ex ((g₁ ⊗ₘ g₂) ≫ co) :=
    fun g₁ g₂ ex co => halvesMk_comp_tensorHom k h ho hbase hbase' U Ψ g₁ g₂ ex co
  have hloop : ∀ A : C, loops k M o base (loopAt (M.vert d) A)
      (unbundleNet k h ho hbase hbase' (mk k M' o' base' (fun e => (l e).out) ψ)) =
      Φ (((unitDual C ⊗ (U (firstHalf h o') ⊗ U (secondHalf h o'))) ⊗ 𝟙_ C) ⊗ A) (Aᘁ : C)
        (capRight A _) (cupRight A _) := fun A => by
    rw [unbundleNet_mk, loops_loopAt_mk_eq_halvesMk k h ho hbase hbase' A U, hΨ]
    obtain ⟨γ₁, γ₂, h1, h2⟩ := exists_splitLeg_eq_capRight (A := A) (P := unitDual C)
      (Z := U (firstHalf h o')) hU
    rw [← h1, ← h2]
    exact (apply_comp_tensorHom_iso Φ hΦ γ₁ γ₂ _ _).symm
  simp_rw [hloop]
  rw [sum_scalarDim_smul_capRight_eq_sum_dualPair k inferInstance _ Φ hΦ b b' hb]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _
    (Finset.sum_congr rfl fun t _ => halvesMk_unbundle_eq_addVertexMk k h ho hbase hbase' l ψ i j
      (b i j t) (b' i j t))

omit [CharZero k] [IsSpherical C] in
include hbase' in
/-- The change of colours to a labelling of the old map with `i`, `j` on the two halves, on the
vertices of a graph with simple colours: a dual pair on the merged strand and isomorphisms
divided by the dimensions on the others. -/
theorem project_halvesLabel_tprod [Fintype E'] (l : E' → SimpleClass C) (i j : SimpleClass C)
    {κ : Type*} [Fintype κ]
    (b : κ → ((unitDual C ⊗ (unbundleColour h o' (fun e => (l e).out) (firstHalf h o') ⊗
        unbundleColour h o' (fun e => (l e).out) (secondHalf h o'))) ⊗ 𝟙_ C ⟶ i.out ⊗ j.out))
    (b' : κ → (i.out ⊗ j.out ⟶
      (unitDual C ⊗ (unbundleColour h o' (fun e => (l e).out) (firstHalf h o') ⊗
        unbundleColour h o' (fun e => (l e).out) (secondHalf h o'))) ⊗ 𝟙_ C))
    (hb : IsDualPair (tracePairing (scalarTraceForm k) _ _) b b') :
    project k M' o' base' (fun e => (l e).out)
        (eraseVertexColour M ι d o' fun e => (halvesLabel h o' l i j e).out) =
      (∏ e, open Classical in if e = h.edgeMap (M.edge d) then (1 : k)
          else (PivotalCategoryB.scalarDim k (l e).out)⁻¹) •
        ∑ t, PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
          (listMap (fun x => signedMap (o'.1 x)
            ((unbundleIso h o' (fun e => (l e).out) (M'.edge x)).inv ≫
              passIn h o' (unbundleColour h o' fun e => (l e).out) (b t) (M'.edge x) ≫
              (eraseVertexHalvesIso o' h l i j (M'.edge x)).hom)
            (((eraseVertexHalvesIso o' h l i j (M'.edge x)).inv ≫
              passOut h o' (unbundleColour h o' fun e => (l e).out) (b' t) (M'.edge x)) ≫
              (unbundleIso h o' (fun e => (l e).out) (M'.edge x)).hom)) (walk M' (base' f))) := by
  classical
  let U := unbundleColour h o' fun e => (l e).out
  let e₀ := h.edgeMap (M.edge d)
  let X : E' → C := fun e => (l e).out
  let Y : E' → C := eraseVertexColour M ι d o' fun e => (halvesLabel h o' l i j e).out
  let β : ((unitDual C ⊗ (U (firstHalf h o') ⊗ U (secondHalf h o'))) ⊗ 𝟙_ C ⟶ i.out ⊗ j.out) →
      ∀ e, X e ⟶ Y e := fun ex e =>
    (unbundleIso h o' X e).inv ≫ passIn h o' U ex e ≫ (eraseVertexHalvesIso o' h l i j e).hom
  let γ : (i.out ⊗ j.out ⟶ (unitDual C ⊗ (U (firstHalf h o') ⊗ U (secondHalf h o'))) ⊗ 𝟙_ C) →
      ∀ e, Y e ⟶ X e := fun co e =>
    ((eraseVertexHalvesIso o' h l i j e).inv ≫ passOut h o' U co e) ≫ (unbundleIso h o' X e).hom
  let c : E' → k := fun e => if e = e₀ then 1 else (PivotalCategoryB.scalarDim k (l e).out)⁻¹
  let bb : ∀ e, Option κ → (X e ⟶ Y e) := fun e s => s.elim
    (if e = e₀ then 0 else β 0 e) fun t => if e = e₀ then β (b t) e else 0
  let gg : ∀ e, Option κ → (Y e ⟶ X e) := fun e s => s.elim
    (if e = e₀ then 0 else c e • γ 0 e) fun t => if e = e₀ then γ (b' t) e else 0
  have hpair : ∀ e, IsDualPair (tracePairing (scalarTraceForm k) (X e) (Y e)) (bb e) (gg e) := by
    intro e
    by_cases he : e = e₀
    · subst he
      have hm : isMerged M ι d (posDart M' o' e₀) = true := isMerged_posDart_edgeMap h o'
      let ν₁ : X e₀ ≅ (unitDual C ⊗ (U (firstHalf h o') ⊗ U (secondHalf h o'))) ⊗ 𝟙_ C :=
        (unbundleIso h o' X e₀).symm ≪≫ unitLoopIso o' (eraseVertexColour M ι d o' U) e₀ ≪≫
          eqToIso (loopColour_unit_eraseVertexColour_of_isMerged h o' U hm)
      let ν₂ : i.out ⊗ j.out ≅ Y e₀ :=
        eqToIso (eraseVertexColour_halvesColour_of_isMerged h o' U i.out j.out hm).symm ≪≫
          eraseVertexHalvesIso o' h l i j e₀
      have hβ : ∀ ex, β ex e₀ = ν₁.hom ≫ ex ≫ ν₂.hom := fun ex => by
        simp only [β, ν₁, ν₂, passIn_of_isMerged h o' U ex hm, Iso.trans_hom, Iso.symm_hom,
          eqToIso.hom, Category.assoc]
      have hγ : ∀ co, γ co e₀ = ν₂.inv ≫ co ≫ ν₁.inv := fun co => by
        simp only [γ, ν₁, ν₂, passOut_of_isMerged h o' U co hm, Iso.trans_inv, Iso.symm_inv,
          eqToIso.inv, Category.assoc]
      obtain ⟨h1, h2⟩ := isDualPair_conj_iso k ν₁ ν₂ hb
      refine ⟨fun x => ?_, fun y => ?_⟩
      · simp only [Fintype.sum_option, bb, gg, Option.elim, if_true, map_zero,
          smul_zero, zero_add, hβ, hγ]
        exact h1 x
      · simp only [Fintype.sum_option, bb, gg, Option.elim, if_true, map_zero,
          LinearMap.zero_apply, smul_zero, zero_add, hβ, hγ]
        exact h2 y
    · have hm := isMerged_posDart_eq_false_of_ne h o' he
      let φ : X e ≅ Y e := (unbundleIso h o' X e).symm ≪≫
        unitLoopIso o' (eraseVertexColour M ι d o' U) e ≪≫
        eqToIso (loopColour_unit_eraseVertexColour_of_isMerged_eq_false h o' U i.out j.out hm) ≪≫
        eraseVertexHalvesIso o' h l i j e
      have hβ : β 0 e = φ.hom := by
        simp only [β, φ, passIn_of_isMerged_eq_false h o' U 0 hm, Iso.trans_hom, Iso.symm_hom,
          eqToIso.hom, Category.assoc]
      have hγ : γ 0 e = φ.inv := by
        simp only [γ, φ, passOut_of_isMerged_eq_false h o' U 0 hm, Iso.trans_inv, Iso.symm_inv,
          eqToIso.inv, Category.assoc]
      obtain ⟨h1, h2⟩ := isDualPair_conj_iso k (Iso.refl (X e)) φ
        (isDualPair_id_smul_id k (X e))
      refine ⟨fun x => ?_, fun y => ?_⟩
      · have := h1 x
        simp only [Fintype.sum_option, bb, gg, Option.elim, if_neg he, map_zero,
          smul_zero, Finset.sum_const_zero, add_zero, hβ, hγ, c]
        simpa [X] using this
      · have := h2 y
        simp only [Fintype.sum_option, bb, gg, Option.elim, if_neg he, map_zero,
          LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, add_zero, hβ, hγ, c]
        simpa [X] using this
  rw [project_eq_sum_mixedSpaceMap k M' o' base' hbase' X Y bb gg hpair, Finset.smul_sum]
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
  let st : κ → E' → Option κ := fun t e => if e = e₀ then some t else none
  have hst : Function.Injective st := fun t t' ht => by
    have := congrFun ht e₀
    simpa only [st, if_true, Option.some.injEq] using this
  refine (Fintype.sum_of_injective st hst _ _ (fun s hs => ?_) fun t => ?_).symm
  · obtain ⟨e, he⟩ : ∃ e, bb e (s e) = 0 := by
      by_contra hne
      push Not at hne
      cases hse : s e₀ with
      | none => exact hne e₀ (by simp [bb, hse])
      | some t =>
        refine hs ⟨t, funext fun e => ?_⟩
        by_cases he : e = e₀
        · subst he; simp [st, hse]
        · cases hse' : s e with
          | none => simp [st, if_neg he]
          | some t' => exact absurd (by simp [bb, hse', if_neg he]) (hne e)
    have hz : mixedSpaceMap k M' o' base' (fun e => gg e (s e)) (fun e => bb e (s e)) = 0 := by
      rw [← mixedSpaceMapMultilinear_apply k M' o' base' hbase',
        (mixedSpaceMapMultilinear k M' o' base' hbase' X Y X Y).map_coord_zero
          (m := fun e => bb e (s e)) e he]
      rfl
    rw [hz, LinearMap.zero_apply, map_zero]
  · rw [map_rightComp_listMap_signedMap k M' o' base' (β (b t)) (γ (b' t))]
    have hbb : (fun e => bb e (st t e)) = β (b t) := funext fun e => by
      by_cases he : e = e₀
      · simp [bb, st, he]
      · simp only [bb, st, if_neg he, Option.elim, β]
        rw [passIn_eq_of_ne h o' U (b t) 0 he]
    have hgg : (fun e => gg e (st t e)) = fun e => c e • γ (b' t) e := funext fun e => by
      by_cases he : e = e₀
      · simp [gg, c, st, he]
      · simp only [gg, c, st, if_neg he, Option.elim, γ]
        rw [passOut_eq_of_ne h o' U (b' t) 0 he]
    rw [hbb, hgg, ← mixedSpaceMapMultilinear_apply k M' o' base' hbase' (β (b t))
      (fun e => c e • γ (b' t) e), MultilinearMap.map_smul_univ,
      mixedSpaceMapMultilinear_apply, LinearMap.smul_apply, map_smul]
    rfl

omit [CharZero k] in
include hbase' in
/-- **The operator of the addition of a vertex, in string nets**: `Dg` times unbundling followed
by the plaquette of the new vertex. -/
theorem weightedDualGraphMap_comp_weightedAddVertex (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    weightedDualGraphMap k M o base r ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg =
      Dg • (plaquette k M o base (M.vert d) ∘ₗ unbundleNet k h ho hbase hbase' ∘ₗ
        weightedDualGraphMap k M' o' base' r) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite E' := Finite.of_surjective _ M'.edge_surjective
  let _ := Fintype.ofFinite (SimpleClass C)
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite E'
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  refine stateSpace_hom_ext fun l ψ => ?_
  let x := labelIncl k C M' o' base' l (labelTprod k M' o' base' l ψ)
  let W : C := (unitDual C ⊗ (unbundleColour h o' (fun e => (l e).out) (firstHalf h o') ⊗
    unbundleColour h o' (fun e => (l e).out) (secondHalf h o'))) ⊗ 𝟙_ C
  obtain ⟨hfs, hfirst, hsecond, hother⟩ := halves_spec h o'
  -- only the labellings that agree with `l` away from the merged edge contribute
  let J : SimpleClass C × SimpleClass C → E → SimpleClass C := fun q => halvesLabel h o' l q.1 q.2
  have hJf : ∀ q, J q (firstHalf h o') = q.1 := fun q => by
    have hf : isFirstHalf h o' (firstHalf h o') = true :=
      (isFirstHalf_edge_posDart h o' _).trans (isMerged_posDart_edgeMap h o')
    simp only [J, halvesLabel, hf, hfs, pickLabel]
  have hJs : ∀ q, J q (secondHalf h o') = q.2 := fun q => by
    have hs : isSecondHalf h o' (secondHalf h o') = true :=
      isSecondHalf_edge_faceStep h o' (isMerged_posDart_edgeMap h o')
    simp only [J, halvesLabel, hs]
    cases isFirstHalf h o' (secondHalf h o') <;> rfl
  have hJ : Function.Injective J := fun q q' hq => Prod.ext
    (by rw [← hJf q, ← hJf q', hq]) (by rw [← hJs q, ← hJs q', hq])
  let F₁ : (E → SimpleClass C) → space k C M o base := fun m =>
    ((∏ e, r (m e)) * ∏ e, r (l e)) •
      (weightedDualGraphMap k M o base r ∘ₗ labelIncl k C M o base m ∘ₗ
        addVertexTensor k h ho hbase hbase' fun e => (m e).out)
      (project k M' o' base' (fun e => (l e).out)
        (eraseVertexColour M ι d o' fun e => (m e).out) (PiTensorProduct.tprod k ψ))
  have hzero : ∀ m, m ∉ Set.range J → F₁ m = 0 := by
    intro m hm
    obtain ⟨e, h1, h2, h3⟩ : ∃ e, isFirstHalf h o' e = false ∧ isSecondHalf h o' e = false ∧
        m e ≠ l (h.edgeMap e) := by
      by_contra hne
      push Not at hne
      refine hm ⟨(m (firstHalf h o'), m (secondHalf h o')), funext fun e => ?_⟩
      cases hs : isSecondHalf h o' e with
      | true =>
        rw [eq_secondHalf_of_isSecondHalf h o' hs, hJs]
      | false =>
        cases hf : isFirstHalf h o' e with
        | true => rw [eq_firstHalf_of_isFirstHalf h o' hf, hJf]
        | false =>
          simp only [J, halvesLabel, hf, hs, pickLabel]
          exact (hne e hf hs).symm
    obtain ⟨he0, hpe⟩ := hother e h1 h2
    have hY : eraseVertexColour M ι d o' (fun e => (m e).out) (h.edgeMap e) = (m e).out := by
      rw [eraseVertexColour_of_isMerged_posDart_eq_false o' _
        (isMerged_posDart_eq_false_of_ne h o' he0), hpe]
    have : IsEmpty (∀ e', Fin (Module.finrank k ((l e').out ⟶
        eraseVertexColour M ι d o' (fun e => (m e).out) e'))) := by
      refine isEmpty_pi.2 ⟨h.edgeMap e, ?_⟩
      rw [hY]
      have := SimpleClass.homOrthogonal_out (C := C) (Ne.symm h3)
      rw [Module.finrank_zero_of_subsingleton]
      exact Fin.isEmpty'
    have hp : project k M' o' base' (fun e => (l e).out)
        (eraseVertexColour M ι d o' fun e => (m e).out) = 0 := by
      unfold project
      exact finsum_of_isEmpty _
    simp only [F₁, hp, LinearMap.zero_apply, map_zero, smul_zero]
  have hL : weightedDualGraphMap k M o base r (weightedAddVertex k h ho hbase hbase' r Dg x) =
      Dg⁻¹ • ∑ q : SimpleClass C × SimpleClass C, F₁ (J q) := by
    rw [Fintype.sum_of_injective J hJ (fun q => F₁ (J q)) F₁ hzero fun _ => rfl]
    let T : ∀ m : E → SimpleClass C, labelSpace k C M o base m := fun m =>
      addVertexTensor k h ho hbase hbase' (fun e => (m e).out)
        (project k M' o' base' (fun e => (l e).out)
          (eraseVertexColour M ι d o' fun e => (m e).out) (PiTensorProduct.tprod k ψ))
    have hH : weightedAddVertex k h ho hbase hbase' r Dg x = ∑ m : E → SimpleClass C,
        (Dg⁻¹ * ((∏ e, r (m e)) * ∏ e, r (l e))) • labelIncl k C M o base m (T m) := by
      refine stateSpace_ext fun m' => ?_
      rw [map_sum, Finset.sum_eq_single m' (fun m _ hm => by
          rw [map_smul, labelProj_labelIncl_of_ne hm, smul_zero]) (by simp),
        map_smul, labelProj_labelIncl_self, labelProj_weightedAddVertex_labelIncl,
        finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
      rfl
    rw [hH, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, mul_smul]
    rfl
  -- the dual pairs
  let b : ∀ i j : SimpleClass C, _ → (W ⟶ i.out ⊗ j.out) := fun i j =>
    traceBasis k W (i.out ⊗ j.out)
  let b' : ∀ i j : SimpleClass C, _ → (i.out ⊗ j.out ⟶ W) := fun i j =>
    traceDualBasis k W (i.out ⊗ j.out)
  have hb : ∀ i j : SimpleClass C, IsDualPair (tracePairing (scalarTraceForm k) W (i.out ⊗ j.out))
      (b i j) (b' i j) := fun i j => isDualPair_traceBasis k _ _
  have hd : ∀ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ≠ 0 := fun i =>
    scalarDim_ne_zero_of_simple k ‹_› i.out
  have hterm : ∀ q, F₁ (J q) = ((∏ e, r (l e)) *
      (PivotalCategoryB.scalarDim k q.1.out * PivotalCategoryB.scalarDim k q.2.out)) •
        ∑ t, addVertexMk k h ho hbase hbase' (fun e => (J q e).out)
          (fun e => (unbundleIso h o' (fun e => (l e).out) e).inv ≫
            passIn h o' (unbundleColour h o' fun e => (l e).out) (b q.1 q.2 t) e ≫
            (eraseVertexHalvesIso o' h l q.1 q.2 e).hom)
          (fun e => ((eraseVertexHalvesIso o' h l q.1 q.2 e).inv ≫
            passOut h o' (unbundleColour h o' fun e => (l e).out) (b' q.1 q.2 t) e) ≫
            (unbundleIso h o' (fun e => (l e).out) e).hom) ψ := by
    intro q
    simp only [F₁]
    rw [project_halvesLabel_tprod k h hbase' l q.1 q.2 (b q.1 q.2) (b' q.1 q.2) (hb _ _)]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, Finset.smul_sum,
      smul_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine (congrArg (fun z : space k C M o base => _ • z)
      (weightedDualGraphMap_addVertexTensor k h ho hbase hbase' r (J q) _ ψ)).trans ?_
    rw [finprod_eq_prod_of_fintype, smul_smul]
    refine congrArg (· • _) ?_
    -- the dimensions of the labels away from the merged edge cancel
    have hsq : (∏ e, r (J q e)) * ∏ e, r (J q e) =
        ∏ e, PivotalCategoryB.scalarDim k (J q e).out := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun e _ => by rw [← sq, hr]
    have hne : firstHalf h o' ≠ secondHalf h o' := fun hc => by
      have hs : isSecondHalf h o' (secondHalf h o') = true :=
        isSecondHalf_edge_faceStep h o' (isMerged_posDart_edgeMap h o')
      rw [← hc, hfs] at hs
      exact Bool.false_ne_true hs
    have hm : secondHalf h o' ∈ (Finset.univ : Finset E).erase (firstHalf h o') :=
      Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
    have hhalf : ∀ e ∈ ((Finset.univ : Finset E).erase (firstHalf h o')).erase (secondHalf h o'),
        isFirstHalf h o' e = false ∧ isSecondHalf h o' e = false := fun e he => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he
      exact ⟨Bool.eq_false_iff.2 fun hc => he.2 (eq_firstHalf_of_isFirstHalf h o' hc),
        Bool.eq_false_iff.2 fun hc => he.1 (eq_secondHalf_of_isSecondHalf h o' hc)⟩
    have hrest : ∏ e ∈ ((Finset.univ : Finset E).erase (firstHalf h o')).erase (secondHalf h o'),
          PivotalCategoryB.scalarDim k (J q e).out =
        ∏ e' ∈ (Finset.univ : Finset E').erase (h.edgeMap (M.edge d)),
          PivotalCategoryB.scalarDim k (l e').out := by
      refine Finset.prod_bij' (fun e _ => h.edgeMap e)
        (fun e' _ => M.edge (ι (posDart M' o' e'))) (fun e he => ?_) (fun e' he' => ?_)
        (fun e he => (hother e (hhalf e he).1 (hhalf e he).2).2)
        (fun e' _ => edgeMap_edge_posDart h o' e') (fun e he => ?_)
      · exact Finset.mem_erase.2 ⟨(hother e (hhalf e he).1 (hhalf e he).2).1, Finset.mem_univ _⟩
      · have he0 := Finset.ne_of_mem_erase he'
        refine Finset.mem_erase.2 ⟨fun hc => he0 ?_, Finset.mem_erase.2 ⟨fun hc => he0 ?_,
          Finset.mem_univ _⟩⟩
        · rw [← edgeMap_edge_posDart h o' e', hc, hsecond]
        · rw [← edgeMap_edge_posDart h o' e', hc, hfirst]
      · simp only [J, halvesLabel, (hhalf e he).1, (hhalf e he).2, pickLabel]
    have hc : ∏ e, (if e = h.edgeMap (M.edge d) then (1 : k)
          else (PivotalCategoryB.scalarDim k (l e).out)⁻¹) =
        (∏ e' ∈ (Finset.univ : Finset E').erase (h.edgeMap (M.edge d)),
          PivotalCategoryB.scalarDim k (l e').out)⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (h.edgeMap (M.edge d))),
        if_pos rfl, one_mul, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun e he => if_neg (Finset.ne_of_mem_erase he)
    have hsplit : ∏ e, PivotalCategoryB.scalarDim k (J q e).out =
        (PivotalCategoryB.scalarDim k q.1.out * PivotalCategoryB.scalarDim k q.2.out) *
          ∏ e' ∈ (Finset.univ : Finset E').erase (h.edgeMap (M.edge d)),
            PivotalCategoryB.scalarDim k (l e').out := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (firstHalf h o')),
        ← Finset.mul_prod_erase _ _ hm, hrest, hJf, hJs, mul_assoc]
    have hPne : ∏ e' ∈ (Finset.univ : Finset E').erase (h.edgeMap (M.edge d)),
        PivotalCategoryB.scalarDim k (l e').out ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ => hd _
    rw [hc]
    field_simp
    linear_combination (∏ e, r (l e)) * (hsq.trans hsplit)
  have hR : weightedDualGraphMap k M' o' base' r x =
      (∏ e, r (l e)) • mk k M' o' base' (fun e => (l e).out) ψ := by
    rw [weightedDualGraphMap_labelIncl_labelTprod, finprod_eq_prod_of_fintype]
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, hL,
    hR, map_smul, map_smul, plaquette, LinearMap.smul_apply, ← hD]
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [sum_scalarDim_smul_loops_unbundleNet k h ho hbase hbase' l ψ b b' hb, Fintype.sum_prod_type]
  simp only [hterm, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun t _ => congrArg (· • _) ?_
  by_cases hDg : Dg = 0
  · simp [hDg]
  · field_simp

include hbase' in
/-- **The addition of a vertex keeps ground vectors**: `A ∘ H ∘ A' = H ∘ A'`. -/
theorem weightedCylinderSum_comp_weightedAddVertex_comp_weightedCylinderSum
    (hbaseM : ∀ f, M.face (base f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    weightedCylinderSum k M o base r ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg ∘ₗ
        weightedCylinderSum k M' o' base' r =
      weightedAddVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M' o' base' r := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hr0 : ∀ i : SimpleClass C, r i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M o base hbaseM r hr0).1 ?_
  let y := weightedAddVertex k h ho hbase hbase' r Dg (weightedCylinderSum k M' o' base' r x)
  have hA := LinearMap.congr_fun
    (weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base hbaseM r
      hr _ (Finset.nodup_toList Finset.univ) fun p => Finset.mem_toList.2 (Finset.mem_univ p)) y
  have hB := LinearMap.congr_fun
    (weightedDualGraphMap_comp_weightedAddVertex k h ho hbase hbase' r hr Dg hD)
    (weightedCylinderSum k M' o' base' r x)
  have hGA := LinearMap.congr_fun
    (weightedEraseVertex_comp_weightedCylinderSum k h ho hbaseM hbase hbase' r hr Dg) y
  have hGH := LinearMap.congr_fun
    (weightedEraseVertex_comp_weightedAddVertex k h ho hbase hbase' r hr Dg hD)
    (weightedCylinderSum k M' o' base' r x)
  have hAA := LinearMap.congr_fun
    (weightedCylinderSum_comp_weightedCylinderSum k M' o' base' hbase' r hr) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hA hB hGA hGH hAA
  simp only [LinearMap.comp_apply]
  -- both vectors have the same image under the plaquette of the new vertex
  have hDg : Dg ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hD
    exact PivotalCategoryB.categoryDim_out_ne_zero k (C := C) hD.symm
  have hE : ∀ z, weightedDualGraphMap k M' o' base' r
      (weightedEraseVertex k h ho hbase hbase' r Dg z) =
      Dg⁻¹ • eraseVertexNetOfCompatible k h ho hbase hbase' (weightedDualGraphMap k M o base r z) :=
    fun z => LinearMap.congr_fun
      (weightedDualGraphMap_comp_weightedEraseVertex k h ho hbase hbase' r hr Dg) z
  have hG : weightedEraseVertex k h ho hbase hbase' r Dg (weightedCylinderSum k M o base r y) =
      weightedEraseVertex k h ho hbase hbase' r Dg y := by
    rw [hGA, hGH, hAA]
  have hsame : eraseVertexNetOfCompatible k h ho hbase hbase'
      (weightedDualGraphMap k M o base r (weightedCylinderSum k M o base r y)) =
      eraseVertexNetOfCompatible k h ho hbase hbase' (weightedDualGraphMap k M o base r y) := by
    have h1 := hE (weightedCylinderSum k M o base r y)
    rw [hG, hE y] at h1
    exact ((smul_right_injective _ (inv_ne_zero hDg)) h1).symm
  have hker := ker_eraseVertexNetOfCompatible_le_ker_plaquette (C := C) k h ho hbase hbase'
    (LinearMap.mem_ker.2 (show eraseVertexNetOfCompatible k h ho hbase hbase'
      (weightedDualGraphMap k M o base r (weightedCylinderSum k M o base r y) -
        weightedDualGraphMap k M o base r y) = 0 by rw [map_sub, hsame, sub_self]))
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
  have hidem : ∀ u : space k C M o base, plaquette k M o base (M.vert d) (plaquette k M o base (M.vert d) u) =
      plaquette k M o base (M.vert d) u := fun u => LinearMap.congr_fun
    (isIdempotentElem_plaquette k M o base hbaseM (M.vert d)) u
  have hy : plaquette k M o base (M.vert d) (weightedDualGraphMap k M o base r y) =
      weightedDualGraphMap k M o base r y := by
    rw [hB, map_smul, hidem]
  rw [hy, hA] at hker
  have hcomm := LinearMap.congr_fun (Commute.list_prod_right
    ((Finset.univ : Finset V).toList.map (plaquette k M o base)) (plaquette k M o base (M.vert d))
    fun B hmem => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hmem
      exact commute_plaquette k M o base (M.vert d) p).eq (weightedDualGraphMap k M o base r y)
  rw [Module.End.mul_apply, Module.End.mul_apply, hy, hker] at hcomm
  rw [hA]
  exact hcomm.symm

end Sum

end StringNet
