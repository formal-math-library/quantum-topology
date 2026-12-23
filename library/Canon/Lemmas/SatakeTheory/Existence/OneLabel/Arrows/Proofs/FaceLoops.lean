import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestFaces
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ChainChanges
import Canon.Lemmas.LanglandsTheory.Tori.PositionFrames

/-!
# Loops of faces of test chains

The loops of a face of a test chain are the loops at its places.

## Main results

* `SatakeTheory.testFace_testLoops`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory LanglandsTheory.ChainMoves LanglandsTheory.Hecke LanglandsTheory.LoopFamilies
open LanglandsSpectral hiding IsMove
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel
open SatakeTheory.PlacedSteps (joinReading)
open scoped PowerSeries LaurentSeries

namespace SatakeTheory

/-- The node at a place of a face is that at its place. -/
theorem joinReading_placeNode {n m : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2)) (i : Fin (m + 2)) :
    (joinReading.{w} c).node (placeNode i) = placeNode (c i) := by
  refine ChainNode.ext rfl rfl (Set.ext fun (b : Fin (n + 1)) => ?_)
  change (b.castSucc < c 0 ∨ ∃ a : Fin (m + 1), a.castSucc < i ∧ b.castSucc < c a.succ) ↔
    b.castSucc < c i
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · exact h.trans_le (c.monotone (Fin.zero_le i))
    · exact h.trans_le (c.monotone (Fin.castSucc_lt_iff_succ_le.1 ha))
  · intro h
    obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · exact Or.inl h
    · exact Or.inr ⟨a, Fin.castSucc_lt_succ, h⟩

section Moves

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : ChainPoint.{u, w} X G}
  {n m m' N N' : ChainNode C.operation} {hn : n ≤ N} {hm : m ≤ N}
  {s : Disc C n ⟶ (C.torsor n).tot} {hs : s ≫ (C.torsor n).proj = 𝟙 _}
  {t : Disc C m ⟶ (C.torsor m).tot} {ht : t ≫ (C.torsor m).proj = 𝟙 _} {b : Disc C N ⟶ G}

/-- A section read on the same disc is the section. -/
theorem sectionAt_self (s : Disc C n ⟶ (C.torsor n).tot) (hs : s ≫ (C.torsor n).proj = 𝟙 _) :
    sectionAt (le_refl n) s hs = s :=
  (eq_sectionAt _ _ _ hs ((ChainPoint.comp_restrict_self s _).trans
    ((congrArg (· ≫ s) (ChainPoint.Sanity.functionsTestHom_eq_id _ rfl)).trans
      (Category.id_comp s)).symm)).symm

/-- Moves read on a smaller disc. -/
theorem isMove_read (h : IsMove hn hm hs ht b) (hN : N ≤ N') {hm' : m' ≤ N'}
    {t' : Disc C m' ⟶ (C.torsor m').tot} {ht' : t' ≫ (C.torsor m').proj = 𝟙 _}
    (e : sectionAt (hm.trans hN) t ht = sectionAt hm' t' ht') {b' : Disc C N' ⟶ G}
    (eb : discMap hN ≫ b = b') :
    IsMove (le_refl N') hm' (sectionAt_proj (hn.trans hN) s hs) ht' b' := by
  have h' := h.restrict hN
  rw [eb] at h'
  rw [IsMove] at h' ⊢
  rw [← sectionAt_trans, ← e]
  exact h'

end Moves

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Disc

variable (D : PuncturedDiscData X) (hD : D.punctured = ∅) (hone : D.points.card = 1)
  {a : (functionsFunctor.obj D : Type u)} (ha : graphsFunctionsIdeal D = Ideal.span {a})
  (p : D ⟶ punctureAll D) (hp : p.map = 𝟙 D.algebra)

/-- The image of a function under a map of discs as power series. -/
def discSeries (D' : PuncturedDiscData X) (f : D' ⟶ D) (r : (functionsFunctor.obj D' : Type u)) :
    (D.algebra : Type u)⟦X⟧ :=
  (exists_discSeries hD hone ha p hp).choose ((functionsFunctor.map f).hom r)

/-- Points over the punctured disc of a point as loops. -/
def discLoop (b : testScheme (functionsFunctor.obj (punctureAll D)) ⟶ hopfGroup k H) :
    LoopGroup k H D.algebra :=
  pointMap (exists_discSeries hD hone ha p hp).choose_spec.choose.toAlgHom b

variable {I : Type} (P : ChartedChain.{u, 0, w} X H I)

/-- The image of the variable under the change of the coordinate. -/
theorem change_X {P Q : ChartedChain.{u, 0, w} X H I} (f : P ⟶ Q) :
    (ChartedChain.change f).disc PowerSeries.X = discSeries (wholeDisc Q.chain)
      (wholeDisc_punctured _) Q.card_points Q.span_coordinate (wholePuncture Q.chain) rfl
      (wholeDisc P.chain) (wholeDiscHom f.chain) P.coordinate := by
  change Q.series ((functionsFunctor.map (wholeDiscHom f.chain)).hom
    (P.series.symm PowerSeries.X)) = _
  rw [← P.series_coordinate, AlgEquiv.symm_apply_apply]
  exact @rfl _ (Q.series _)

/-- Points over the punctured disc of a chain with a chart as loops. -/
theorem pointMap_laurent (b : Disc P.chain (topNode P.isHecke) ⟶ hopfGroup k H) :
    pointMap P.laurent.toAlgHom b = discLoop (wholeDisc P.chain) (wholeDisc_punctured _)
      P.card_points P.span_coordinate (wholePuncture P.chain) rfl b :=
  @rfl _ (pointMap P.laurent.toAlgHom b)

end Disc

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {𝒜 : HalfFormAtlas X} {F : AdjointForm k H} {n m : ℕ}
  (c : Fin (m + 2) ↪o Fin (n + 2))

namespace TestChain

variable (A : TestChain 𝒜 F n)

/-- Points over the punctured disc as loops. -/
def toLoop (b : Disc A.toChain (topNode rfl) ⟶ hopfGroup k H) : LoopGroup k H A.algebra :=
  discLoop (wholeDisc A.toChain) (wholeDisc_punctured _) (card_points A.toPoint)
    A.coordinate.span_function (wholePuncture A.toChain) rfl b

variable {A}

/-- The loop of a test chain. -/
theorem loop_eq {i : Fin (n + 2)} {b : Disc A.toChain (topNode rfl) ⟶ hopfGroup k H}
    (hb : IsMove (C := A.toChain) (le_refl (topNode rfl)) (le_topNode rfl (placeNode i) ∅)
      A.outer.toTot_proj (A.frame (placeNode i)).toTot_proj b) :
    ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj A) i = A.toLoop b :=
  (pointMap_laurent ((chartedTestChains hH 𝒜 F n).obj A) _).trans
    (congrArg A.toLoop ((ChartedChain.exists_loop ((chartedTestChains hH 𝒜 F n).obj A)
      i).choose_spec.unique hb))

/-- All points are punctured at the node of the join of steps of a face. -/
theorem top_le : (topNode rfl : ChainNode (joinedSteps.{u + 1} n)) ≤
    (joinReading c).node (topNode rfl) :=
  ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The punctured disc is that of the join of steps of a face. -/
theorem discMap_top_le (b : Disc A.toChain (topNode rfl) ⟶ hopfGroup k H) :
    discMap (C := A.toChain) (top_le c) ≫ b =
      (b : Disc A.toChain ((joinReading c).node (topNode rfl)) ⟶ hopfGroup k H) :=
  (congrArg (· ≫ b) (ChainPoint.Sanity.functionsTestHom_eq_id
    (D := (topNode rfl).disc A.toChain.points) _ rfl)).trans (Category.id_comp b)

variable (A) in
/-- **The loop of a face** is the loop at the place. -/
theorem loop_face (i : Fin (m + 2)) :
    (ChartedChain.loop ((chartedTestChains hH 𝒜 F m).obj (A.face c)) i : LoopGroup k H A.algebra) =
      ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj A) (c i) := by
  obtain ⟨b, hb, -⟩ := existsUnique_isMove (C := A.toChain) (le_refl (topNode rfl))
    (le_topNode rfl (placeNode (c i)) ∅) A.outer.toTot_proj (A.frame (placeNode (c i))).toTot_proj
  refine Eq.trans ?_ (loop_eq hH hb).symm
  rw [← joinReading_placeNode] at hb
  exact loop_eq hH (A := A.face c) (isMove_read hb (top_le c) rfl (discMap_top_le c b))

variable {B : TestChain 𝒜 F n}

/-- The change of the frame off the point of a map of test chains. -/
theorem shift_eq {g : @Quiver.Hom (testChains hH 𝒜 F n).obj _ A B}
    {t : Disc B.toChain (topNode rfl) ⟶ (B.toChain.torsor (topNode rfl)).tot}
    {ht : t ≫ (B.toChain.torsor (topNode rfl)).proj = 𝟙 _}
    (e : t = imageSection g.hom.1 (le_lift g.hom _) A.outer.toTot A.outer.toTot_proj)
    {b : Disc B.toChain (topNode rfl) ⟶ hopfGroup k H}
    (hb : IsMove (C := B.toChain) (le_refl (topNode rfl)) (le_refl (topNode rfl))
      B.outer.toTot_proj ht b) :
    ChartedChain.shift ((chartedTestChains hH 𝒜 F n).map g) = B.toLoop b :=
  (ChartedChain.shift_eq ((chartedTestChains hH 𝒜 F n).map g) e hb).trans
    (pointMap_laurent ((chartedTestChains hH 𝒜 F n).obj B) _)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The image of the frame off the point of a face. -/
theorem imageSection_face (g : A.toPoint ⟶ B.toPoint) :
    sectionAt (C := B.toChain) (top_le c)
      (imageSection g.1 (le_lift g _) A.outer.toTot A.outer.toTot_proj)
      (imageSection_proj g.1) =
    imageSection (faceMap c g).1 (le_lift (faceMap c g) (topNode rfl)) (A.face c).outer.toTot
      (A.face c).outer.toTot_proj := by
  have h := sectionAt_imageSection (f := g.1) (h := le_lift g _) (hs := A.outer.toTot_proj)
    (N := (joinReading c).node (topNode rfl)) (M := (joinReading c).node (topNode rfl))
    (le_lift g _) (top_le c) (top_le c)
  refine h.trans (eq_imageSection (faceMap c g).1 (n := topNode rfl) (m := topNode rfl)
    (h := le_lift (faceMap c g) (topNode rfl)) (s := (A.face c).outer.toTot)
    (hs := (A.face c).outer.toTot_proj) (imageSection_proj g.1) ?_)
  have h' := imageSection_hom (f := g.1) (h := le_lift g ((joinReading c).node (topNode rfl)))
    (hs := sectionAt_proj (C := A.toChain) (top_le c) _ A.outer.toTot_proj)
  refine Eq.trans ?_ (h'.trans (congrArg (· ≫ (A.face c).outer.toTot) ?_))
  · exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg ((ChainPoint.Hom.torsor g.1 ((joinReading c).node (topNode rfl))).hom ≫ ·)
        (A.restrict_trans _ _)))
  · exact ChainPoint.functionsTestHom_congr ((imageHom_map g.1 (le_lift g _)).trans
      (imageHom_map (faceMap c g).1 (le_lift (faceMap c g) (topNode rfl))).symm)

/-- Faces do not change the change of the frame off the point. -/
theorem shift_face (g : @Quiver.Hom (testChains hH 𝒜 F n).obj _ A B) :
    (ChartedChain.shift ((chartedTestChains hH 𝒜 F m).map ((testFace hH 𝒜 F c).map g)) :
        LoopGroup k H B.algebra) =
      ChartedChain.shift ((chartedTestChains hH 𝒜 F n).map g) := by
  obtain ⟨b, hb, -⟩ := existsUnique_isMove (C := B.toChain) (le_refl (topNode rfl))
    (le_refl (topNode rfl)) B.outer.toTot_proj
    (imageSection_proj g.hom.1 (h := le_lift g.hom _) (hs := A.outer.toTot_proj))
  refine Eq.trans ?_ (shift_eq hH rfl hb).symm
  have ht := sectionAt_proj (C := B.toChain) (top_le c) _ (imageSection_proj g.hom.1
    (h := le_lift g.hom _) (hs := A.outer.toTot_proj))
  exact shift_eq hH (A := A.face c) (B := B.face c) (g := (testFace hH 𝒜 F c).map g) (ht := ht)
    (imageSection_face c g.hom) (isMove_read hb (top_le c) (hm' := le_refl _) (ht' := ht)
      (sectionAt_self _ _).symm (discMap_top_le c b))

/-- The image of the coordinate under a map of test chains as a power series. -/
def imageX (g : A.toPoint ⟶ B.toPoint) : (B.algebra : Type u)⟦X⟧ :=
  discSeries (wholeDisc B.toChain) (wholeDisc_punctured _) (card_points B.toPoint)
    B.coordinate.span_function (wholePuncture B.toChain) rfl (wholeDisc A.toChain)
      (wholeDiscHom g.1) A.coordinate.function

/-- The image of the variable under the change of the coordinate of a map of test chains. -/
theorem disc_X_eq (g : @Quiver.Hom (testChains hH 𝒜 F n).obj _ A B) :
    (ChartedChain.change ((chartedTestChains hH 𝒜 F n).map g)).disc PowerSeries.X =
      imageX g.hom :=
  change_X ((chartedTestChains hH 𝒜 F n).map g)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The image of the coordinate is the same for faces. -/
theorem imageX_face (g : A.toPoint ⟶ B.toPoint) : imageX (faceMap c g) = imageX g := (rfl)

/-- Faces do not change the change of the coordinate. -/
theorem change_face (g : @Quiver.Hom (testChains hH 𝒜 F n).obj _ A B) :
    (ChartedChain.change ((chartedTestChains hH 𝒜 F m).map ((testFace hH 𝒜 F c).map g)) :
        DiscChange A.algebra B.algebra) =
      ChartedChain.change ((chartedTestChains hH 𝒜 F n).map g) :=
  DiscChange.ext_factor rfl (DiscChange.factor_eq _
    ((disc_X_eq hH (A := A.face c) (B := B.face c) ((testFace hH 𝒜 F c).map g)).trans
      ((imageX_face c g.hom).trans ((disc_X_eq hH g).symm.trans (DiscChange.disc_X _)))))

end TestChain

/-- **The loops of a face** are some of the loops. -/
theorem testFace_testLoops : (testFace hH 𝒜 F c).comp (testLoops hH 𝒜 F m) =
    (testLoops hH 𝒜 F n).comp (LoopChain.restrict c) := by
  have key : ∀ {G G' : (testChains hH 𝒜 F n).toBasedCategory ⥤ᵇ
      LoopChain.overAlgebras k H (Fin (m + 2))}, G.toFunctor = G'.toFunctor → G = G' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  refine key (Functor.hext (fun (A : TestChain 𝒜 F n) => ?_)
    fun (A B : TestChain 𝒜 F n) g => ?_)
  · exact congrArg (LoopChain.mk A.algebra) (funext (A.loop_face hH c))
  · exact LoopChain.hom_heq (funext (A.loop_face hH c)) (funext (B.loop_face hH c))
      (TestChain.change_face hH c g) (TestChain.shift_face hH c g)

end SatakeTheory

end
