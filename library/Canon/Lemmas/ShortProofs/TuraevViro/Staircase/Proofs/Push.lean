/-
The state sum of a layer is the operator of its vertex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.DiscUnit
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.LayerFactors
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Proofs.LayerEntry
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.StateSum

/-!
# Pushing one vertex

The layer of `p` has one vertical edge.  With its colour read as that of a loop around `p`, the
labelled states of the layer with given ends are the terms of the operator of `p` at these two
states, so the state sum of the layer is the operator of `p`.

## Main results

* `ShortProofs.TuraevViroExtended.layerEnds_stateSum`: the state sum of a layer.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum StringNet
  PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.RelativeComplex _root_.TuraevViro.Excision
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {S : DiscClosure K P v} {p : Fin n}

/-- The edge of a dart has the same two ends. -/
theorem edge_dart_off {d : K.Dart} (h₁ : d.1.1 ≠ p) (h₂ : d.1.2 ≠ p) :
    ¬((Dart.edge d).1.1 = p ∨ (Dart.edge d).1.2 = p) := by
  have he : (Dart.edge d).1 = d.1 ∨ (Dart.edge d).1 = d.1.swap := by
    unfold Dart.edge
    by_cases h : d.1.1 < d.1.2
    · exact Or.inl (congrArg Subtype.val (dif_pos h))
    · exact Or.inr (congrArg Subtype.val (dif_neg h))
  rcases he with he | he <;> rw [he] <;> simp [h₁, h₂]

/-- Maps before and after a combination of maps. -/
theorem comp_sum_smul_comp {R M₁ M₂ M₃ M₄ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₄]
    [Module R M₄] {J : Type*} (s : Finset J) (c : J → R) (g : J → M₂ →ₗ[R] M₃)
    (f : M₃ →ₗ[R] M₄) (h : M₁ →ₗ[R] M₂) :
    f ∘ₗ (∑ i ∈ s, c i • g i) ∘ₗ h = ∑ i ∈ s, c i • (f ∘ₗ g i ∘ₗ h) :=
  LinearMap.ext fun a => by simp

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (Y : ι → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- Discs off `p` have the same sides in labellings that agree off `p`. -/
theorem discSides_eq_of_eq_off (he : DiscsIn S (Finset.univ.erase p))
    {l l' : K.OrdEdge → SimpleClass C}
    (hl : ∀ e : K.OrdEdge, ¬(e.1.1 = p ∨ e.1.2 = p) → l e = l' e) (j : ι) :
    S.discSides Y l j = S.discSides Y l' j :=
  congrArg (discWord _) (listObj_congr fun d hd => congrArg (fun c : SimpleClass C => signed _ c.out)
    (hl _ (edge_dart_off (Finset.ne_of_mem_erase (he j d hd).1)
      (Finset.ne_of_mem_erase (he j d hd).2))))

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- **A disc off `p`** under a loop around `p`, with nothing acting on its sides. -/
theorem dressedFace_disc_off (he : DiscsIn S (Finset.univ.erase p)) (κ : C)
    {l l' : K.OrdEdge → SimpleClass C}
    (hl : ∀ e : K.OrdEdge, ¬(e.1.1 = p ∨ e.1.2 = p) → l e = l' e)
    (β : ∀ e, loopColour S.orientation (loopAt p κ) (fun e => (l e).out) e ⟶ (l' e).out)
    (γ : ∀ e, (l' e).out ⟶ loopColour S.orientation (loopAt p κ) (fun e => (l e).out) e)
    (hoff : ∀ e : K.OrdEdge, ¬(e.1.1 = p ∨ e.1.2 = p) →
      β e = offLoopHom S.orientation (loopAt p κ) (fun e => (l e).out) (fun e => (l' e).out) e ∧
        γ e = offLoopInv S.orientation (loopAt p κ) (fun e => (l e).out) (fun e => (l' e).out) e)
    (j : ι) :
    dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) (loopAt p κ) β γ (Sum.inr j) =
      Linear.rightComp k (𝟙_ C) (eqToHom (discSides_eq_of_eq_off Y he hl j)) := by
  have hside : ∀ d ∈ walk S.toMap (S.base.1 (Sum.inr j)),
      ¬((Dart.edge d).1.1 = p ∨ (Dart.edge d).1.2 = p) := fun d hd =>
    edge_dart_off (Finset.ne_of_mem_erase (he j d hd).1) (Finset.ne_of_mem_erase (he j d hd).2)
  have ha : ∀ i, loopAt p κ (S.toMap.vert (faceSide S.toMap (S.base.1 (Sum.inr j)) i)) = 𝟙_ C :=
    fun i => loopAt_of_ne (Finset.ne_of_mem_erase (he j _ (List.mem_iterate.2
      ⟨_, Nat.mod_lt i (Function.minimalPeriod_pos_of_mem_periodicPts
        ((S.toMap.rot⁻¹ * S.toMap.flip).injective.mem_periodicPts _)),
        Function.iterate_mod_minimalPeriod_eq.symm⟩)).1) κ
  have hX : ∀ d ∈ walk S.toMap (S.base.1 (Sum.inr j)),
      (l (S.toMap.edge d)).out = (l' (S.toMap.edge d)).out := fun d hd =>
    congrArg _ (hl _ (hside d hd))
  have hw : boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inr j) =
      boundaryWord S.toMap S.orientation S.base.1 (fun e => (l' e).out) (Sum.inr j) :=
    listObj_congr fun d hd => congrArg (signed _) (hX d hd)
  refine LinearMap.ext fun ψ => ?_
  refine Eq.trans ?_ (discCornerVertex_offLoop S.orientation S.base.1 (loopAt p κ)
    (fun e => (l e).out) (fun e => (l' e).out) (Sum.inr j) ha hX _ ψ hw)
  exact congrArg (fun g => _ ≫ discMap _ g) (listMap_congr fun d hd => by
    rw [(hoff (S.toMap.edge d) (hside d hd)).1, (hoff (S.toMap.edge d) (hside d hd)).2])

open Classical in
/-- The entry of the map of a labelled state of a layer. -/
theorem extractAt_term_insertAt (he : DiscsIn S (Finset.univ.erase p))
    (z : LabelledState k C (layerPre K p)) (x y : LabelledState k C K)
    (hd : ∀ j, S.discSides Y x.1 j = S.discSides Y y.1 j) :
    extractAt k S Y y ∘ₗ (stairEnds S he).term k Y z ∘ₗ insertAt k S Y x =
      if lowState k z = x ∧ highState k z = y then discTransport k hd else 0 := by
  rw [SurfaceEnds.term]
  split_ifs with h
  · refine (congrArg (extractAt k S Y y ∘ₗ ·) (transfer_comp_insertAt k S S
      (stairEnds S he).first_strictMono (stairEnds S he).second_strictMono
      (stairEnds S he).image_first_mem (stairEnds S he).image_second_mem Y _ z h.1.symm)).trans
      ((LinearMap.comp_assoc _ _ _).symm.trans ((congrArg (· ∘ₗ _)
        (extractAt_comp_insertAt k S Y h.2)).trans (discTransport_comp k _ _)))
  · by_cases hx : x = lowState k z
    · have hy : highState k z ≠ y := fun hy => h ⟨hx.symm, hy⟩
      exact (congrArg (extractAt k S Y y ∘ₗ ·) (transfer_comp_insertAt k S S
        (stairEnds S he).first_strictMono (stairEnds S he).second_strictMono
        (stairEnds S he).image_first_mem (stairEnds S he).image_second_mem Y _ z hx)).trans
        ((LinearMap.comp_assoc _ _ _).symm.trans ((congrArg (· ∘ₗ _)
          (extractAt_comp_insertAt_of_ne k S Y hy)).trans (LinearMap.zero_comp _)))
    · exact (congrArg (extractAt k S Y y ∘ₗ ·) (transfer_comp_insertAt_of_ne k S S
        (stairEnds S he).first_strictMono (stairEnds S he).second_strictMono
        (stairEnds S he).image_first_mem (stairEnds S he).image_second_mem Y _ z hx)).trans
        (LinearMap.comp_zero _)

open Classical in
/-- The states of a layer have ends that agree off `p`. -/
theorem eq_off_of_states (z : LabelledState k C (layerPre K p)) :
    (∀ e : K.OrdEdge, ¬(e.1.1 = p ∨ e.1.2 = p) → (lowState k z).1 e = (highState k z).1 e) ∧
      ∀ t : K.OrdTriangle, ¬(t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p) →
        ((lowState k z).2 t : ℕ) = (highState k z).2 t := by
  constructor
  · intro e he
    exact congrArg z.1 (Subtype.ext (Prod.ext (highCopy_of_ne fun h => he (Or.inl h)).symm
      (highCopy_of_ne fun h => he (Or.inr h)).symm))
  · intro t ht
    exact congrArg (fun t => (z.2 t).val) (Subtype.ext
      (Prod.ext (highCopy_of_ne fun h => ht (Or.inl h)).symm
        (Prod.ext (highCopy_of_ne fun h => ht (Or.inr (Or.inl h))).symm
          (highCopy_of_ne fun h => ht (Or.inr (Or.inr h))).symm)))

open Classical in
/-- **The entries of a layer and of the loop around its vertex, for one colour.** -/
theorem extractAt_loopOperator_insertAt [Fintype (SimpleClass C)] [Fintype K.OrdEdge]
    [Fintype K.OrdTriangle] (he : DiscsIn S (Finset.univ.erase p))
    (x y : LabelledState k C K)
    (hl : ∀ e : K.OrdEdge, ¬(e.1.1 = p ∨ e.1.2 = p) → x.1 e = y.1 e)
    (hσ : ∀ t : K.OrdTriangle, ¬(t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p) →
      (x.2 t : ℕ) = y.2 t)
    (i : SimpleClass C) {κ : C} (φ : κ ≅ (i.outᘁ : C)) :
    ∃ F : (∀ e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}, verticalSet k p (edgeEnd p e.1) i
        (pairLabels k x p (edgeEnd p e.1)) (pairLabels k y p (edgeEnd p e.1))) → k,
      extractAt k S Y y ∘ₗ loopOperator k S.toMap S.orientation S.base (S.colours Y) r
          (loopAt p κ) ∘ₗ insertAt k S Y x =
        ((∏ e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}, r.1 (x.1 e.1) * r.1 (y.1 e.1)) *
          ∑ s, F s) • discTransport k (discSides_eq_of_eq_off Y he hl) ∧
      ∀ (z : LabelledState k C (layerPre K p)) s, lowState k z = x → highState k z = y →
        pairLabels k z (highCopy p p) (lowCopy p p) = i →
        (∀ e, stateIndex k z.1 (verticalTriangle e) (z.2 _) = (s e).1) →
        ∏ t : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p},
          (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c)
            (stairSigns (Finset.univ.erase p) K P)ᶜ (fun e => label k (z.1 e)) z.2
            (layerTetrahedron t) = F s := by
  have hdart : ∀ e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}, ∃ d : K.Dart,
      d.1 = (edgeEnd p e.1, p) ∧ Dart.edge d = e.1 := by
    intro e
    refine ⟨⟨(edgeEnd p e.1, p), edgeEnd_ne e, by
      rw [Finset.pair_comm]; exact edgeEnd_face e⟩, rfl, Subtype.ext ?_⟩
    unfold Dart.edge
    have hlt := e.1.2.1
    rcases edge_eq_edgeEnd e with h | h <;> rw [h] at hlt
    · exact (congrArg Subtype.val (dif_neg (not_lt.2 hlt.le))).trans h.symm
    · exact (congrArg Subtype.val (dif_pos hlt)).trans h.symm
  choose d hd hde using hdart
  have hconj := fun e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p} => by
    have h := isDualPair_vertical k (edgeEnd_ne e) i (pairLabels k x p (edgeEnd p e.1))
      (pairLabels k y p (edgeEnd p e.1))
    have h' := StringNet.isDualPair_conj_iso k (whiskerLeftIso _ φ) (Iso.refl _) h
    simp only [Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp,
      whiskerLeftIso_hom, whiskerLeftIso_inv] at h'
    exact h'
  have hpairs := fun e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p} =>
    exists_loopPair_edge k S p κ x.1 y.1 (edgeEnd_ne e) (hd e) (hde e)
      (pairLabels_edgeEnd k x e).symm (pairLabels_edgeEnd k y e).symm
      (fun s : verticalSet k p (edgeEnd p e.1) i (pairLabels k x p (edgeEnd p e.1))
          (pairLabels k y p (edgeEnd p e.1)) =>
        starObj p (edgeEnd p e.1) (pairLabels k x p (edgeEnd p e.1)) ◁ φ.hom ≫
          verticalInj k (edgeEnd_ne e) i (pairLabels k x p (edgeEnd p e.1))
            (pairLabels k y p (edgeEnd p e.1)) s)
      (fun s => verticalProj k (edgeEnd_ne e) i (pairLabels k x p (edgeEnd p e.1))
          (pairLabels k y p (edgeEnd p e.1)) s ≫
        starObj p (edgeEnd p e.1) (pairLabels k x p (edgeEnd p e.1)) ◁ φ.inv)
      (hconj e)
  choose b b' hb hbp using hpairs
  refine ⟨fun s => ∏ t : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p},
    triangleEntry k S Y (loopAt p κ) x.1 y.1 (extendHom S (loopAt p κ) x.1 y.1 p b s)
      (extendInv S (loopAt p κ) x.1 y.1 p b' s) t.1 (x.2 t.1) (y.2 t.1), ?_, ?_⟩
  · rw [stateExtract_loopOperator_stateInsert_off k S Y (loopAt p κ) x.1 y.1 r p
      (fun q hq => loopAt_of_ne hq κ) x.2 y.2 b b' hb, if_pos ⟨hl, hσ⟩, Finset.mul_sum,
      Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_smul]
    congr 2
    refine congrArg PiTensorProduct.map (funext fun j => ?_)
    exact dressedFace_disc_off k Y he κ hl _ _ (fun e h => ⟨dif_neg h, dif_neg h⟩) j
  · intro z s hx hy hi hs
    subst hx hy hi
    refine Finset.prod_congr rfl fun t _ => Eq.symm ?_
    refine triangleEntry_eq_tetrahedronWeight k S Y z φ _ _ (fun e d hd => ?_)
      (fun e h => ⟨dif_neg h, dif_neg h⟩) t
    rw [hs e]
    exact hbp e (s e) _ _ (dif_pos e.2) (dif_pos e.2) d hd

open Classical in
/-- **The state sum of a layer is the operator of its vertex.** -/
theorem layerEnds_stateSum (he : DiscsIn S (Finset.univ.erase p)) :
    (stairEnds S he).stateSum k (stairSigns _ K P) Y r D = surfaceVertexOperator k S Y r p := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (layerPre K p).OrdEdge := Subtype.finite
  have : Finite (layerPre K p).OrdTriangle := Subtype.finite
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype K.OrdEdge := Fintype.ofFinite _
  let _ : Fintype K.OrdTriangle := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C (layerPre K p)) := Fintype.ofFinite _
  have hp : {p} ∈ K.faces := by
    obtain ⟨d, rfl⟩ := S.vert_surjective p
    exact (K.isRelLowerSet_faces d.2.2).2 (Finset.singleton_subset_iff.2
      (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _)
  refine ext_insertAt k S Y fun x => ext_extractAt k S Y fun y => ?_
  -- the operator of the vertex, over the duals of the colours
  have hV : extractAt k S Y y ∘ₗ surfaceVertexOperator k S Y r p ∘ₗ insertAt k S Y x =
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ •
        ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
          (extractAt k S Y y ∘ₗ loopOperator k S.toMap S.orientation S.base (S.colours Y) r
            (loopAt p (SimpleClass.dual k i).out) ∘ₗ insertAt k S Y x) := by
    have hd : ∀ i : SimpleClass C, PivotalCategoryB.scalarDim k (SimpleClass.dual k i).out =
        PivotalCategoryB.scalarDim k i.out := fun i => by
      obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual k i
      exact PivotalCategoryB.scalarDim_eq_of_exactPairing k
        (IsFusion.unit_end (k := k) (C := C)) i.out _
    simp only [surfaceVertexOperator, vertexOperator, LinearMap.smul_comp, LinearMap.comp_smul,
      finsum_eq_sum_of_fintype, comp_sum_smul_comp]
    rw [show (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) =
      PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out from
        (finsum_eq_sum_of_fintype _).symm]
    refine congrArg _ ((Equiv.sum_comp (SimpleClass.dual_involutive k).toPerm _).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    exact congrArg (· • _) (hd i)
  rw [hV, SurfaceEnds.stateSum, finsum_eq_sum_of_fintype, comp_sum_smul_comp]
  by_cases hc : (∀ e : K.OrdEdge, ¬(e.1.1 = p ∨ e.1.2 = p) → x.1 e = y.1 e) ∧
      ∀ t : K.OrdTriangle, ¬(t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p) → (x.2 t : ℕ) = y.2 t
  swap
  · -- neither side has such an entry
    refine (Finset.sum_eq_zero fun z _ => smul_eq_zero_of_right _ ?_).trans
      (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ ?_)).symm
    · rw [SurfaceEnds.term]
      by_cases hx : x = lowState k z
      · have hy : highState k z ≠ y := fun hy => hc (hx ▸ hy ▸ eq_off_of_states k z)
        exact (congrArg (extractAt k S Y y ∘ₗ ·) (transfer_comp_insertAt k S S
          (stairEnds S he).first_strictMono (stairEnds S he).second_strictMono
          (stairEnds S he).image_first_mem (stairEnds S he).image_second_mem Y _ z hx)).trans
          ((LinearMap.comp_assoc _ _ _).symm.trans ((congrArg (· ∘ₗ _)
            (extractAt_comp_insertAt_of_ne k S Y hy)).trans (LinearMap.zero_comp _)))
      · exact (congrArg (extractAt k S Y y ∘ₗ ·) (transfer_comp_insertAt_of_ne k S S
          (stairEnds S he).first_strictMono (stairEnds S he).second_strictMono
          (stairEnds S he).image_first_mem (stairEnds S he).image_second_mem Y _ z hx)).trans
          (LinearMap.comp_zero _)
    · rw [stateExtract_loopOperator_stateInsert_off k S Y _ x.1 y.1 r p
        (fun q hq => loopAt_of_ne hq _) x.2 y.2
        (fun e => traceBasis k (loopColour S.orientation _ (fun e => (x.1 e).out) e.1) (y.1 e.1).out)
        (fun e => traceDualBasis k (loopColour S.orientation _ (fun e => (x.1 e).out) e.1)
          (y.1 e.1).out)
        fun e => isDualPair_traceBasis k _ _, if_neg hc]
  obtain ⟨hl, hσ⟩ := hc
  have hφ : ∀ i : SimpleClass C, Nonempty ((SimpleClass.dual k i).out ≅ (i.outᘁ : C)) := fun i => by
    obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual k i
    exact ⟨rightDualIso q inferInstance⟩
  choose F hF hFz using fun i =>
    extractAt_loopOperator_insertAt k Y r he x y hl hσ i (hφ i).some
  simp only [hF, extractAt_term_insertAt k Y he _ x y (discSides_eq_of_eq_off Y he hl),
    smul_ite, smul_zero, smul_smul]
  rw [← Finset.sum_filter, ← Finset.sum_smul, ← Finset.sum_smul, smul_smul]
  refine congrArg (· • _) ?_
  refine ((Finset.sum_congr (by ext z; simp) fun _ _ => rfl).trans (sum_layerStates k hp x y hl hσ _
    (fun i s => (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ *
      PivotalCategoryB.scalarDim k i.out *
        (∏ e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}, r.1 (x.1 e.1) * r.1 (y.1 e.1)) * F i s)
    fun z i s hx hy hi hs => ?_)).trans ?_
  swap
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring
  · rw [layerEnds_weight k r D hp he z, hFz i z s hx hy hi hs, hi, hx, hy]

end ShortProofs.TuraevViroExtended
