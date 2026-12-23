/-
The values of the points of the Morita category of algebras satisfy the Segal condition.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LevelLifts
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.PointValues
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.EquivalentAlgebras
import Canon.Lemmas.InfinityCat.AlgebraCellValues
import Canon.Lemmas.PrTensor.Proofs.AlgebraSegal.InertCells
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Algebra

/-!
# The Segal condition of an algebra

A point of the Morita category of algebras in the 2-category of finite families of locally
presentable linear categories has a diagram of families as its value at every vertex of the simplex
of its chain and at every place of the chains of 2-cells.  The value is an algebra: the family at a
grid has a member for every unit box of the grid, and a restriction to a part of a grid is an
equivalence from member to member.

## Main results

* `ComparisonTheorems.TCPresentation.exists_isDeltaAlg_pointValue`: the values of the points of a Morita
  category are algebras.
* `PrTensor.PrOp2.isSegalDiagram_pointValue`: those in the 2-category of families satisfy the Segal
  condition.
-/

universe u w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {K : Fin (n + 1 + m) → SimplexCategory} {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}

/-- The value of a point at a vertex of the simplex of its chain is an algebra of the row. -/
theorem exists_isDeltaAlg_pointValue (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hι : IsAlgRowsEmbedding π ι) (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (b : (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))) _⦋0⦌) :
    ∃ (E : SSet.{u}) (t : E ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) (p : E ⟶ NDelta.{u} n)
      (_ : IsPullback t p (π.app (op ((dropFunctor (n + 1) m).obj K))) (NDelta.cut n))
      (M : NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⟶ E),
      IsDeltaAlg (NDelta.overProj _) p M ∧
        M ≫ t = inclAt _ b ≫ pointValue (((ι.app (1 : ℕ)).app (op K)).app _ y) := by
  obtain ⟨F, hF, hFp, hv⟩ := exists_power_family hι (SSet.const y : Δ[0] ⟶ _)
  obtain ⟨E, t, p, sq, a, hap, hat, ha⟩ :=
    exists_rlp_powerEval (hπ (op ((dropFunctor (n + 1) m).obj K))).1 n (1 : ℕ)
  let c : Δ[0] _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hA : IsDeltaAlg (NDelta.overProj.{u} _) (a ≫ p)
      ((homVertexEquiv _ _).symm ((MonoidalClosed.uncurry F).app (op ⦋0⦌) (b, c))) :=
    hap.symm ▸ (vertex_mem_fullSubcomplex_iff _).1 (hv b c).1.2
  refine ⟨E, t, p, lift_const_comp_gammaBase.{u} n ▸ sq, _,
    (isDeltaAlg_comp_iff_of_rlp ha _ _ _).1 hA, ?_⟩
  have h : levelValue (SSet.const (((ι.app (1 : ℕ)).app (op K)).app _ y) : Δ[0] ⟶ _) =
      totalMap F ≫ powerEval _ n (1 : ℕ) :=
    (congrArg levelValue (hF.trans (SSet.const_comp _ _))).symm.trans
      ((congrArg (· ≫ rowEval 𝒱 (1 : ℕ) _) (totalMap_map F (levelPower π n K).ι)).trans
        (Category.assoc _ _ _))
  have hM : (homVertexEquiv _ _).symm ((MonoidalClosed.uncurry F).app (op ⦋0⦌) (b, c)) =
      (inclAt _ b ≫ inclAt _ c) ≫ totalMap F := by
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (MonoidalClosed.uncurry F) (b, c)).trans ?_
    rw [totalMap, ← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry F)) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  rw [Category.assoc, hat, hM, pointValue, h]
  simp only [Category.assoc]
  rfl

end ComparisonTheorems.TCPresentation

namespace PrTensor.PrOp2

open ComparisonTheorems.TCPresentation Published2.DuskinNerve

variable {k : Type w} [Field k] {n : ℕ} {I : Fin n → SimplexCategory}

/-- A diagram of families that lies over the cut functor satisfies the Segal condition if the edges
of the 1-cells of inert restrictions are coCartesian. -/
theorem isSegalDiagram_of_isCoCartesianEdge
    {X : Diagram (NDelta.over.{w + 2} I) (PrOp2.{w} k)}
    (hX : X.toHom ≫ nerveProj k = NDelta.overProj I ≫ NDelta.cut n)
    (hX' : ∀ {z y : Over (DeltaN.of.{w + 2} I)} (f : y ⟶ z), DeltaN.IsInert f.left →
      IsCoCartesianEdge (nerveProj k) (X.toHom.app _ (ComposableArrows.mk₁ f.op))) :
    IsSegalDiagram X := by
  have hg {z y : Over (DeltaN.of.{w + 2} I)} (f : y ⟶ z) :
      gridHom (nerve.edgeMk f.op) = f.left :=
    congrArg (fun g : op z ⟶ op y => g.unop.left) (nerve.homEquiv_edgeMk f.op)
  have hm {z y : Over (DeltaN.of.{w + 2} I)} (f : y ⟶ z) :
      ComposableArrows.mk₁ (X.map (nerve.edgeMk f.op)).index =
        ComposableArrows.mk₁ ((DeltaN.cut.{w + 2} n).map f.left.op) := by
    refine (nerveProj_app_cellEdge _).symm.trans ((congrArg ((nerveProj k).app _)
      (toHom_app_edge X (nerve.edgeMk f.op))).symm.trans
        ((congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f.op)) hX).trans ?_))
    refine (congrArg ((NDelta.cut.{w + 2} n).app _)
      (nerveMap_app_mk₁ (Over.forget (DeltaN.of.{w + 2} I)).op f.op)).trans ?_
    exact nerveMap_app_mk₁ (DeltaN.cut.{w + 2} n) f.left.op
  have hs (s : (NDelta.over.{w + 2} I) _⦋0⦌) :
      (X.obj s).size = DeltaN.numCells (gridShape s) := by
    obtain ⟨⟨z⟩, rfl⟩ := nerveEquiv.symm.surjective s
    exact congrArg (fun F => FinPtd.card (ComposableArrows.obj' F 0)) (hm (𝟙 z))
  have hi {s s' : (NDelta.over.{w + 2} I) _⦋0⦌} (e : SSet.Edge s s') (i : Fin (X.obj s).size) :
      ((X.map e).index i).map (unitBox (hs s')) =
        DeltaN.cutCell (gridHom e) (unitBox (hs s) i) := by
    obtain ⟨⟨z⟩, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨⟨y⟩, rfl⟩ := nerveEquiv.symm.surjective s'
    obtain ⟨⟨f⟩, rfl⟩ := nerve.edgeMk_surjective e
    refine Option.map_injective (Fin.val_injective.comp (DeltaN.cellEquiv _).injective) ?_
    have h : (Fin.val ∘ DeltaN.cellEquiv _) ∘ unitBox (hs (nerveEquiv.symm (op y))) = Fin.val :=
      funext fun j => congrArg Fin.val ((DeltaN.cellEquiv _).apply_symm_apply _)
    rw [Option.map_map, h]
    exact (map_val_eq_of_mk₁_eq (hm f) (j := finCongr (hs _) i) rfl).trans
      ((Option.map_map _ _ _).trans (congrArg (fun g => Option.map _ (DeltaN.cutCell g _))
        (hg f).symm))
  refine ⟨hs, hi, fun {s s'} e he i j h => ?_⟩
  have hu {i' : Fin (X.obj s).size} (h' : (X.map e).index i' = some j) :
      (DeltaN.cut.{w + 2} n).map (gridHom e).op (finCongr (hs s) i') =
        some (DeltaN.cellEquiv _ (unitBox (hs s') j)) :=
    congrArg (Option.map (DeltaN.cellEquiv _)) ((hi e i').symm.trans (congrArg (Option.map _) h'))
  have hc : IsCoCartesianEdge (nerveProj.{w} k) (cellEdge (X.map e)) := by
    obtain ⟨⟨z⟩, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨⟨y⟩, rfl⟩ := nerveEquiv.symm.surjective s'
    obtain ⟨⟨f⟩, rfl⟩ := nerve.edgeMk_surjective e
    exact toHom_app_edge X (nerve.edgeMk f.op) ▸ hX' f (hg f ▸ he)
  obtain ⟨E, hE, hE', hE''⟩ := exists_isEquivalence_of_isCoCartesianEdge hc fun i' =>
    ⟨fun h' => (finCongr (hs s)).injective
      ((DeltaN.existsUnique_cut_map_eq_some_of_isInert he _).unique (hu h') (hu h)),
        fun h' => h' ▸ h⟩
  exact ⟨E, hE, hE', ⟨eqToIso hE''⟩⟩

/-- The 1-cells at one place of the chains of an algebra in a row satisfy the Segal condition. -/
theorem isSegalDiagram_eval {l : (Fin 1 → SimplexCategory)ᵒᵖ} {E : SSet.{w + 2}}
    {t : E ⟶ duskinNerve (Chains (PrOp2.{w} k) (l.unop 0))} {p : E ⟶ NDelta.{w + 2} n}
    (sq : IsPullback t p ((rowsProj (proj.{w} k)).app l) (NDelta.cut.{w + 2} n))
    {M : NDelta.over.{w + 2} I ⟶ E} (hM : IsDeltaAlg (NDelta.overProj I) p M)
    {D : Diagram (NDelta.over.{w + 2} I) (Chains (PrOp2.{w} k) (l.unop 0))} (hD : D.toHom = M ≫ t)
    (a : Fin ((l.unop 0).len + 1)) : IsSegalDiagram (Chains.eval a D) := by
  let f : l ⟶ op fun _ => ⦋0⦌ :=
    Quiver.Hom.op fun i => match i with | 0 => SimplexCategory.const _ _ a
  have hX : (Chains.eval a D).toHom ≫ firstRow _ = (M ≫ t) ≫ (rows (PrOp2.{w} k)).map f := by
    rw [← hD]
    exact congrArg Diagram.toHom (Chains.eval_bijective.1 (a₁ := Chains.constDiagram ⦋0⦌ _)
      (a₂ := Chains.reindex (SimplexCategory.const _ _ a) D) rfl)
  refine isSegalDiagram_of_isCoCartesianEdge ?_ fun g hg => ?_
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hX).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((M ≫ t) ≫ ·) ((rowsProj (proj k)).naturality f)).trans ?_)))
    exact (congrArg ((M ≫ t) ≫ ·) (Category.comp_id _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (M ≫ ·) sq.w).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ NDelta.cut n) hM.1))))
  · refine (isCoCartesianEdge_comp_iff_of_rlp (MorphismProperty.rlp_of_isIso _ _) _ _).2 ?_
    have h := isCoCartesianEdge_rows_map f _ (isCoCartesianEdge_algEdge
      (isSymmetricMonoidal_rowsProj k l).isCoCartesianFibration sq hM g hg)
    have he : (firstRow _).app (op ⦋1⦌)
          ((Chains.eval a D).toHom.app (op ⦋1⦌) (ComposableArrows.mk₁ g.op)) =
        ((rows (PrOp2.{w} k)).map f).app (op ⦋1⦌) (algEdge t M g).edge :=
      congrArg (fun φ : NDelta.over.{w + 2} I ⟶ duskinNerve (Chains (PrOp2.{w} k) ⦋0⦌) =>
        φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g.op)) hX
    exact (congrArg (IsCoCartesianEdge ((rowsProj (proj.{w} k)).app (op fun _ => ⦋0⦌))) he).mpr h

/-- **The Segal condition of an algebra.**  The 1-cells of a point of the Morita category of
algebras, at a vertex of the simplex of its chain and at one place of its chains of 2-cells, satisfy
the Segal condition. -/
theorem isSegalDiagram_pointValue {K : Fin (n + 1 + 1) → SimplexCategory}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (n + 1 + 1)}
    {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) n} (hι : IsAlgRowsEmbedding (rowsProj (proj k)) ι)
    {y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {D : Diagram (chainDomain.{w + 2} n 1 K)
      (Chains (PrOp2.{w} k) ((dropFunctor (n + 1) 1).obj K 0))}
    (hD : D.toHom = pointValue (((ι.app (1 : ℕ)).app (op K)).app _ y))
    (b : (SSet.stdSimplex.{w + 2}.obj ((takeFunctor (n + 1) 1).obj K (Fin.last n))) _⦋0⦌)
    (a : Fin (((dropFunctor (n + 1) 1).obj K 0).len + 1)) :
    IsSegalDiagram ((Chains.eval a D).comap (inclAt _ b)) := by
  obtain ⟨E, t, p, sq, M, hM, h⟩ :=
    exists_isDeltaAlg_pointValue (isSymmetricMonoidal_rowsProj k) hι y b
  exact isSegalDiagram_eval (l := op ((dropFunctor (n + 1) 1).obj K)) sq hM
    ((toHom_comap _ _).trans ((congrArg (inclAt _ b ≫ ·) hD).trans h.symm)) a

end PrTensor.PrOp2
