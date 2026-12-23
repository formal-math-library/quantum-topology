import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.RightAction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InvariantAlong.AmbientSubobjects

/-!
# The loci of loop graphs under jets on the left

Composing a graph with the graph of a jet on the left keeps the locus of loop graphs, and since
the jet of the inverse arc undoes it, a translated graph lies in the locus only if the graph does.

## Main results

* `LanglandsSatake.arcJetPoint_one_graphComp`: the trivial arc changes no graph.
* `LanglandsSatake.leftTranslation_preimage_graphLocus`: the preimage of the locus.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {a b : ℕ}

/-- The graph of the trivial arc is that of the identity matrices. -/
theorem arcJetPoint_one_jetGraph :
    arcJetPoint (1 : ArcGroup k H k) (2 * b) ≫ jetGraph ρ b =
      translationGraph ρ (fun _ => (1 : Matrix (ρ.Slots _ b) (ρ.Slots _ b) k))
        fun _ => ⟨1, one_mul 1⟩ := by
  refine graphAmbient_hom_ext ρ fun j => Over.OverMorphism.ext ?_
  have : IsOpenImmersion (graphFactorι k (ρ.Slots j b) (ρ.Slots j b)).left :=
    isOpenImmersion_graphFactorι k _ _
  refine (cancel_mono (graphFactorι k (ρ.Slots j b) (ρ.Slots j b)).left).1 ?_
  have h₁ := isPointOf_jetGraph (ρ := ρ) (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * b)) j
  rw [show (ρ.jetMatrix j b).map (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * b)) = 1 from
    jetValue_unitArc ρ b j] at h₁
  have hid : 𝟙 (Spec (CommRingCat.of k)) ≫ (𝟙 (baseOver k k) : baseOver k k ⟶ baseOver k k).left =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 _ from rfl, Spec.map_id]
    exact Category.id_comp _
  have h₂ := isPointOf_comp_matrixGraphHom (k := k) _ hid (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) k)
    ⟨1, one_mul 1⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at h₂
  rw [Category.assoc, translationGraph_proj]
  refine IsPointOf.unique ?_ h₂ |>.trans ?_
  · exact h₁
  · exact Category.id_comp _

/-- The trivial arc changes no graph. -/
theorem arcJetPoint_one_graphComp {X : Over (Spec (CommRingCat.of k))} (p : X ⟶ baseOver k k)
    (g : X ⟶ graphAmbient ρ a b) :
    prod.lift ((p ≫ arcJetPoint (1 : ArcGroup k H k) (2 * b)) ≫ jetGraph ρ b) g ≫
      graphComp ρ a b b = g := by
  rw [Category.assoc, arcJetPoint_one_jetGraph]
  exact lift_translationGraph_one ρ _ p g

/-- The graphs of two arcs compose to that of the product. -/
theorem lift_jetGraph_graphComp (η η' : ArcGroup k H k) :
    prod.lift (arcJetPoint η (2 * b) ≫ jetGraph ρ b) (arcJetPoint η' (2 * b) ≫ jetGraph ρ b) ≫
      graphComp ρ b b b = arcJetPoint (η * η') (2 * b) ≫ jetGraph ρ b := by
  rw [jetPoint_jetGraph, jetPoint_jetGraph, jetPoint_jetGraph]
  have hb : ρ.IsBounded 0 (ArcGroup.toLoopGroup k H k η * ArcGroup.toLoopGroup k H k η') :=
    map_mul (ArcGroup.toLoopGroup k H k) η η' ▸ isBounded_toLoopGroup (η * η')
  have h := eq_graphPoint_of_factor ρ (M := b) (L := b) (P := 0) rfl hb
    (prod.lift (graphPoint ρ b 0 (ArcGroup.toLoopGroup k H k η) (isBounded_toLoopGroup η))
      (graphPoint ρ b 0 (ArcGroup.toLoopGroup k H k η') (isBounded_toLoopGroup η')) ≫
        graphComp ρ b b b)
    fun j => (Category.assoc _ _ _).trans
      (graphPoint_graphComp_factor ρ (M := b) (N := 0) (N' := 0) (isBounded_toLoopGroup η)
        (isBounded_toLoopGroup η') j)
  rw [eqToHom_refl, Category.comp_id] at h
  refine h.trans ?_
  simp only [map_mul]

variable [IsAlgClosed k] [Algebra.Smooth k H]

/-- **The preimage of the locus under translation by jets on the left** is the cylinder over the
locus. -/
theorem leftTranslation_preimage_graphLocus (hab : a ≤ b)
    (p : (graphAmbient ρ a b ⨯ affineJetScheme k H (2 * b)).left) :
    (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b).left.base p ∈
        graphLocus ρ a b ↔
      (prod.fst : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * b) ⟶ _).left.base p ∈
        graphLocus ρ a b := by
  let X := graphAmbient ρ a b ⨯ affineJetScheme k H (2 * b)
  let l : X ⟶ graphAmbient ρ a b :=
    prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b
  have hmem : ∀ {Y : Over (Spec (CommRingCat.of k))} (c : Y ⟶ affineJetScheme k H (2 * b))
      (g : Y ⟶ graphAmbient ρ a b) (y : Y.left), g.left.base y ∈ graphLocus ρ a b →
      (prod.lift (c ≫ jetGraph ρ b) g ≫ graphComp ρ a b b).left.base y ∈ graphLocus ρ a b := by
    intro Y c g y hy
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    refine graphComp_mem_graphLocus ρ hab le_rfl ?_ ?_
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.lift_fst, Over.comp_left,
        Scheme.Hom.comp_apply]
      exact jetGraph_mem_graphLocus _
    · rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.lift_snd]
  refine ⟨fun hp => ?_, fun hp => hmem _ _ p hp⟩
  have := JetAlgebra.smooth k H (2 * b)
  have : Smooth (affineJetScheme k H (2 * b)).hom :=
    (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2
      ((RingHom.smooth_algebraMap).2 inferInstance)
  have := locallyOfFiniteType_prod (graphAmbient ρ a b) (affineJetScheme k H (2 * b))
  refine subset_of_forall_point (X := X) (S := l.left.base ⁻¹' (graphLocus ρ a b : Set _))
    (T := (prod.fst : X ⟶ _).left.base ⁻¹' (graphLocus ρ a b : Set _))
    ((graphLocus ρ a b).isClosed.preimage l.left.continuous)
    ((graphLocus ρ a b).isClosed.preimage (prod.fst : X ⟶ _).left.continuous) (fun z hz => ?_) hp
  obtain ⟨φ, hφ⟩ : ∃ φ : JetAlgebra k H (2 * b) →ₐ[k] k,
      (z ≫ prod.snd).left = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    set w := z ≫ (prod.snd : X ⟶ _) with hwdef
    have hw := (congrArg (· ≫ (affineJetScheme k H (2 * b)).hom)
      (Spec.map_preimage w.left)).trans (Over.w w)
    refine ⟨⟨(Spec.preimage w.left).hom, fun c => ?_⟩, (Spec.map_preimage w.left).symm⟩
    exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom c)
      (Spec.map_injective (a₁ := CommRingCat.ofHom (algebraMap k _) ≫ Spec.preimage w.left)
        (a₂ := CommRingCat.ofHom (algebraMap k k)) ((Spec.map_comp _ _).trans hw))
  obtain ⟨η, rfl⟩ := ArcGroup.exists_jetPoint_eq φ
  have hη : z ≫ prod.snd = arcJetPoint η (2 * b) := Over.OverMorphism.ext hφ
  have hz' : (z ≫ l).left.base (IsLocalRing.closedPoint k) ∈ graphLocus ρ a b := hz
  have hv : z ≫ prod.fst =
      prod.lift (arcJetPoint η⁻¹ (2 * b) ≫ jetGraph ρ b) (z ≫ l) ≫ graphComp ρ a b b := by
    have e := congrArg (prod.lift (prod.lift (arcJetPoint η⁻¹ (2 * b) ≫ jetGraph ρ b)
      (arcJetPoint η (2 * b) ≫ jetGraph ρ b)) (z ≫ prod.fst) ≫ ·) (graphComp_assoc ρ a b b b)
    simp only [prod.lift_map_assoc, Category.comp_id, lift_jetGraph_graphComp, inv_mul_cancel]
      at e
    rw [← Category.assoc _ (Limits.prod.associator _ _ _).hom, lift_associator_hom,
      prod.lift_map_assoc, Category.comp_id] at e
    rw [show z ≫ l = prod.lift (arcJetPoint η (2 * b) ≫ jetGraph ρ b) (z ≫ prod.fst) ≫
      graphComp ρ a b b by rw [prod.comp_lift_assoc, ← Category.assoc z, hη]]
    refine Eq.trans ?_ e
    conv_rhs => rw [← Category.id_comp (arcJetPoint (1 : ArcGroup k H k) (2 * b))]
    exact (arcJetPoint_one_graphComp ρ (𝟙 _) _).symm
  show (z ≫ prod.fst).left.base (IsLocalRing.closedPoint k) ∈ graphLocus ρ a b
  rw [hv]
  exact hmem _ _ _ hz'

end SatakePackage.LanglandsSatake

end
