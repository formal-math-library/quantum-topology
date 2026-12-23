import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.SatakeTheory.PointFibre.Charts

/-!
# From the fibre at a rational point to the affine Grassmannian

A point of the Beilinson–Drinfeld Grassmannian of one point over `R` whose point is a constant
rational point has its second bundle trivialised on the punctured disc: by the first trivialisation
moved there.  In the charts of a uniformiser this is an `R`-point of the affine Grassmannian, and it
is natural in maps of points.

## Main definitions

* `SatakeTheory.PointFibre.modification`: the second bundle with its trivialisation off the point.
* `SatakeTheory.PointFibre.pointClass`: the point of the affine Grassmannian.

## Main results

* `SatakeTheory.PointFibre.pointClass_hom`: naturality.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.FactorisationOperation InfinityCat

namespace SatakeTheory.PointFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The test scheme of the ground field is the base. -/
theorem testScheme_hom_self :
    (testScheme (CommAlgCat.of k k)).hom = 𝟙 (Spec (CommRingCat.of k)) := by
  have h : CommRingCat.ofHom (algebraMap k (Opposite.op (CommAlgCat.of k k)).unop) =
      𝟙 (CommRingCat.of k) := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  rw [algSpec_obj_hom, h, Spec.map_id]

/-- A rational point as a map out of the spectrum of the field. -/
def pointMap (x : testScheme (CommAlgCat.of k k) ⟶ X) : Spec (CommRingCat.of k) ⟶ X.left :=
  x.left

/-- A rational point lies over the base. -/
theorem pointMap_hom (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    pointMap x ≫ X.hom = 𝟙 (Spec (CommRingCat.of k)) :=
  (Over.w x).trans testScheme_hom_self

/-- A rational point as a section of the structure map. -/
def ratPoint (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X :=
  Over.homMk (pointMap x) (pointMap_hom x)

/-- The map of algebras of the ground field to an algebra. -/
theorem functorMap_ofId (R : CommAlgCat.{u} k) :
    ((commAlgCatEquivUnder (CommRingCat.of k)).functor.map
      (CommAlgCat.ofHom (Algebra.ofId k R) : CommAlgCat.of k k ⟶ R)).right =
      CommRingCat.ofHom (algebraMap k R) :=
  rfl

/-- A rational point moved to an algebra is the constant point. -/
theorem testHom_ofId_comp (R : CommAlgCat.{u} k) (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    testHom (CommAlgCat.ofHom (Algebra.ofId k R)) ≫ x = constantPoint (ratPoint x) R := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, algSpec_map_left]
  exact congrArg (fun f => Spec.map f ≫ pointMap x) (functorMap_ofId R)

variable [Algebra.FiniteType k H]

section Proper

variable [IsProper X.hom]

/-- A family of nodes, one over each operation with a Hecke output, lies below its lift along
an equality of operations. -/
theorem le_lift_of_eqToHom (N : ∀ (σ : FactorisationOperation.{u + 1}),
      (colour σ).isHecke = true → ChainNode σ)
    {ρ ρ' : FactorisationOperation.{u + 1}} (e : ρ = ρ') (f : ρ ⟶ ρ') (hf : f = eqToHom e)
    (h : (colour ρ).isHecke = true) (h' : (colour ρ').isHecke = true) :
    N ρ h ≤ (N ρ' h').lift f := by
  subst e
  obtain rfl : f = 𝟙 ρ := hf.trans (eqToHom_refl _ _)
  exact (ChainNode.lift_id _).ge

variable (A B : RootedGrassmannianPoint k H X 0)

/-- The node around the point before the modification. -/
abbrev firstNode : ChainNode A.point.chain.operation :=
  (ChainPoint.startNode A.isHecke).around Set.univ

/-- The node around the point after the modification. -/
abbrev lastNode : ChainNode A.point.chain.operation :=
  (ChainPoint.endNode A.isHecke).around Set.univ

/-- The node off the point after the modification. -/
abbrev offNode : ChainNode A.point.chain.operation :=
  (ChainPoint.endNode A.isHecke).offPoints Set.univ

/-- Off the point both bundles restrict. -/
theorem firstNode_le_offNode : firstNode A ≤ offNode A :=
  ⟨subset_rfl, fun _ hj => hj.elim, fun _ _ _ _ _ => trivial⟩

/-- The first trivialisation moved off the point. -/
def offFrame : testScheme (PuncturedDiscData.functionsFunctor.obj
      ((offNode A).disc A.point.chain.points)) ⟶ (A.point.chain.torsor (offNode A)).tot :=
  (A.point.chain.restrict (firstNode_le_offNode A)).isPullback.lift
    (functionsTestHom X (ChainNode.discHom A.point.chain.disjoint (firstNode_le_offNode A)) ≫
      A.frame) (𝟙 _)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) A.frame_proj).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The second bundle on the disc, trivialised off the point. -/
def modification : TrivialisedTorsor (hopfGroup k H)
    (functionsTestHom X (ChainNode.discHom A.point.chain.disjoint
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ))) where
  torsor := A.point.chain.torsor (lastNode A)
  triv := offFrame A ≫ (A.point.chain.restrict
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)).hom
  triv_proj := by
    rw [Category.assoc, (A.point.chain.restrict _).isPullback.w, ← Category.assoc,
      offFrame, IsPullback.lift_snd, Category.id_comp]

variable {A B}

/-- A map of points maps the disc off the point. -/
def pushOff (φ : A ⟶ B) :
    (offNode A).disc A.point.chain.points ⟶ (offNode B).disc B.point.chain.points :=
  ChainNode.discHom A.point.chain.disjoint
      (le_lift_of_eqToHom (fun _ h => (ChainPoint.endNode h).offPoints Set.univ) _ _ φ.operation_eq
        A.isHecke B.isHecke) ≫
    ChainPoint.liftDiscHom φ.hom.chain.operation φ.hom.chain.map φ.hom.chain.points_eq (offNode B)

/-- The map of algebras of the map of discs off the point. -/
theorem pushOff_map (φ : A ⟶ B) : (pushOff φ).map = φ.hom.chain.map :=
  Category.id_comp _

/-- The map of the discs around the point. -/
abbrev pushOn (φ : A ⟶ B) : A.point.chain.discOn Set.univ ⟶ B.point.chain.discOn Set.univ :=
  ChainPoint.pushDiscHom φ.hom.chain (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)

/-- The square of discs and punctured discs of a map of points. -/
theorem pushOff_comp (φ : A ⟶ B) :
    functionsTestHom X (pushOff φ) ≫ functionsTestHom X (ChainNode.discHom A.point.chain.disjoint
        ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)) =
      functionsTestHom X (ChainNode.discHom B.point.chain.disjoint
        ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ)) ≫
        functionsTestHom X (pushOn φ) :=
  (ChainPoint.functionsTestHom_comp _ _ (ChainNode.discHom A.point.chain.disjoint
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) ≫ pushOff φ) rfl).trans
    (ChainPoint.functionsTestHom_comp _ _ _ (((congrArg (· ≫ _) rfl).trans
      (Category.comp_id _)).trans ((Category.id_comp _).trans (pushOff_map φ)).symm)).symm

/-- **The modification of a point is natural.** -/
theorem modification_hom (φ : A ⟶ B) :
    (modification B).toClass = (modification A).toClass.pullback
      (functionsTestHom X (pushOn φ)) (functionsTestHom X (pushOff φ)) (pushOff_comp φ) := by
  have hlast : lastNode A ≤ (lastNode B).lift φ.hom.chain.operation :=
    le_lift_of_eqToHom (fun _ h => (ChainPoint.endNode h).around Set.univ) _ _ φ.operation_eq
      A.isHecke B.isHecke
  have hoff : offNode A ≤ (offNode B).lift φ.hom.chain.operation :=
    le_lift_of_eqToHom (fun _ h => (ChainPoint.endNode h).offPoints Set.univ) _ _ φ.operation_eq
      A.isHecke B.isHecke
  have key : ∀ {nA nA' : ChainNode A.point.chain.operation}
      {nB nB' : ChainNode B.point.chain.operation} (h : nA ≤ nA') (h' : nB ≤ nB')
      (hn : nA ≤ nB.lift φ.hom.chain.operation) (hn' : nA' ≤ nB'.lift φ.hom.chain.operation),
      (B.point.chain.restrict h').hom ≫ (φ.hom.chain.torsor nB).hom ≫
          (A.point.chain.restrict hn).hom =
        ((φ.hom.chain.torsor nB').hom ≫ (A.point.chain.restrict hn').hom) ≫
          (A.point.chain.restrict h).hom := fun h h' hn hn' => by
    rw [← Category.assoc, φ.hom.chain.naturality h', Category.assoc, Category.assoc,
      A.point.chain.restrict_trans, A.point.chain.restrict_trans]
  let Q := ChainPoint.pushTorsor φ.hom.chain (L := Set.univ) (L' := Set.univ)
    (n := ChainPoint.endNode A.isHecke) (n' := ChainPoint.endNode B.isHecke) hlast
  let Qoff : SchemeTorsor.MapOver (functionsTestHom X (pushOff φ))
      (B.point.chain.torsor (offNode B)) (A.point.chain.torsor (offNode A)) :=
    (φ.hom.chain.torsor (offNode B)).compOver (A.point.chain.restrict hoff)
      (ChainPoint.functionsTestHom_comp _ _ (pushOff φ) rfl)
  refine TrivialisedTorsor.toClass_eq_pullback (a := modification A) (b := modification B)
    (pushOff_comp φ) Q.hom Q.isPullback Q.act_hom ?_
  show (offFrame B ≫ _) ≫ (φ.hom.chain.torsor (lastNode B)).hom ≫
    (A.point.chain.restrict hlast).hom = _ ≫ offFrame A ≫ _
  rw [Category.assoc, key ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) _ hlast
    hoff, ← Category.assoc, ← Category.assoc (functionsTestHom X (pushOff φ))]
  refine congrArg (· ≫ _) (?_ : offFrame B ≫ Qoff.hom = _)
  apply (A.point.chain.restrict (firstNode_le_offNode A)).isPullback.hom_ext
  · rw [Category.assoc, Category.assoc, offFrame, offFrame, IsPullback.lift_fst]
    refine (congrArg (_ ≫ ·) (key (firstNode_le_offNode A) (firstNode_le_offNode B)
      (start_le_lift A.isHecke B.isHecke A.not_precedes _) hoff).symm).trans ?_
    rw [IsPullback.lift_fst_assoc, Category.assoc]
    refine (congrArg (_ ≫ ·) φ.frame_eq).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ A.frame) ?_)
      (Category.assoc _ _ _))
    exact (ChainPoint.functionsTestHom_comp _ _ (pushOn φ ≫ ChainNode.discHom
        B.point.chain.disjoint (firstNode_le_offNode B)) rfl).trans
      (ChainPoint.functionsTestHom_comp _ _ _ (((congrArg (𝟙 A.point.chain.algebra ≫ ·)
        (pushOff_map φ)).trans (Category.id_comp _)).trans
          (Category.comp_id _).symm)).symm
  · rw [Category.assoc, Category.assoc, Qoff.isPullback.w, offFrame, offFrame,
      IsPullback.lift_snd, IsPullback.lift_snd_assoc, Category.comp_id, Category.id_comp]

/-- The point is the constant one. -/
theorem points_eq_constantPoint {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x)
    {q : testScheme A.point.chain.algebra ⟶ X}
    (hq : q ∈ (A.point.chain.discOn Set.univ).points) :
    q = constantPoint (ratPoint x) A.point.chain.algebra := by
  obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  rw [hA i]
  exact testHom_ofId_comp _ x

variable (A) in
/-- The only point of the disc. -/
@[reducible] def uniquePoint {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x) :
    Unique {q // q ∈ (A.point.chain.discOn Set.univ).points} :=
  have hmem : constantPoint (ratPoint x) A.point.chain.algebra ∈
      (A.point.chain.discOn Set.univ).points := by
    have : Nonempty (Label A.point.chain.operation) := by
      rw [A.operation_eq]
      exact ⟨(0 : Fin 1)⟩
    let i : Label A.point.chain.operation := Classical.arbitrary _
    have h : A.point.chain.points i ∈ (A.point.chain.discOn Set.univ).points :=
      (ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩
    exact points_eq_constantPoint hA h ▸ h
  { default := ⟨_, hmem⟩
    uniq q := Subtype.ext (points_eq_constantPoint hA q.2) }

/-- Nothing is punctured in the disc of a chain. -/
theorem discOn_punctured (L : Set (Label A.point.chain.operation)) :
    (A.point.chain.discOn L).punctured = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hq =>
    let ⟨_, hi, _⟩ := (ChainNode.mem_pointsAt _).1 hq
    hi.elim

end Proper

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {A B : RootedGrassmannianPoint k H X 0}
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}
  (ht : IsUniformizerAt (ratPoint x) t)
  (hA : ∀ i, A.point.chain.points i =
    testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x)
  (hB : ∀ i, B.point.chain.points i =
    testHom (CommAlgCat.ofHom (Algebra.ofId k B.point.chain.algebra)) ≫ x)

variable (A) in
/-- The chart of the disc of a point at `x`. -/
abbrev chartOn : discOver k A.point.chain.algebra ⟶
    testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) :=
  letI := uniquePoint A hA
  discChart (D := A.point.chain.discOn Set.univ) ht rfl (discOn_punctured _)

variable (A) in
/-- The chart of the disc off the point of a point at `x`. -/
abbrev chartOff : puncturedDiscOver k A.point.chain.algebra ⟶
    testScheme (PuncturedDiscData.functionsFunctor.obj ((offNode A).disc A.point.chain.points)) :=
  letI := uniquePoint A hA
  puncturedChart (D := A.point.chain.discOn Set.univ) ht rfl (discOn_punctured _)

variable (A) in
/-- The charts commute with the inclusions. -/
theorem chartOff_comp :
    chartOff A ht hA ≫ functionsTestHom X (ChainNode.discHom A.point.chain.disjoint
        ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)) =
      puncturedDiscInclusion k A.point.chain.algebra ≫ chartOn A ht hA :=
  (congrArg (chartOff A ht hA ≫ ·) (ChainPoint.functionsTestHom_congr
    (g := puncture (A.point.chain.discOn Set.univ)) rfl)).trans
    (letI := uniquePoint A hA
    puncturedChart_puncture (D := A.point.chain.discOn Set.univ) ht rfl (discOn_punctured _))

variable (A) in
/-- The point of the affine Grassmannian of a point of the Grassmannian at `x`. -/
def pointClass : (torsorGrassmannian (hopfGroup k H)).obj A.point.chain.algebra :=
  (modification A).toClass.pullback (chartOn A ht hA) (chartOff A ht hA) (chartOff_comp A ht hA)

/-- The charts of the discs are natural in maps of points. -/
theorem chartOn_naturality (φ : A ⟶ B) :
    chartOn B ht hB ≫ functionsTestHom X (pushOn φ) =
      discOverMap φ.hom.chain.map ≫ chartOn A ht hA :=
  let := uniquePoint A hA
  let := uniquePoint B hB
  discChart_naturality (D := A.point.chain.discOn Set.univ)
    (E := B.point.chain.discOn Set.univ) ht rfl (discOn_punctured _) rfl (discOn_punctured _)
    (pushOn φ)

/-- The charts of the discs off the point are natural in maps of points. -/
theorem chartOff_naturality (φ : A ⟶ B) :
    chartOff B ht hB ≫ functionsTestHom X (pushOff φ) =
      puncturedDiscOverMap φ.hom.chain.map ≫ chartOff A ht hA :=
  let := uniquePoint A hA
  let := uniquePoint B hB
  puncturedChart_naturality (D := A.point.chain.discOn Set.univ)
    (E := B.point.chain.discOn Set.univ) ht rfl (discOn_punctured _) rfl (discOn_punctured _)
    (pushOn φ) (pushOff φ) (pushOff_map φ)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H] in
/-- The maps of the affine Grassmannian are inverse images along the maps of discs. -/
theorem torsorGrassmannian_map_apply {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {R S : CommAlgCat.{u} k} (g : R ⟶ S) (c : (torsorGrassmannian G).obj R) :
    (torsorGrassmannian G).map g c =
      TrivialisedTorsor.Class.pullback c (discOverMap g) (puncturedDiscOverMap g)
        (puncturedDiscOverMap_comp g) :=
  rfl

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H] in
/-- Inverse images along two commuting squares of squares agree. -/
theorem pullback_pullback_eq {G U Y U' Y' V Z V' Z' : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {j : U ⟶ Y} {j' : U' ⟶ Y'} {i : V ⟶ Z} {i' : V' ⟶ Z'} (c : TrivialisedTorsor.Class G j)
    (c' : TrivialisedTorsor.Class G j') {f : Y' ⟶ Y} {g : U' ⟶ U} {w : g ≫ j = j' ≫ f}
    (hc : c' = c.pullback f g w) {a : Z ⟶ Y} {b : V ⟶ U} (wa : b ≫ j = i ≫ a) {a' : Z' ⟶ Y'}
    {b' : V' ⟶ U'} (wa' : b' ≫ j' = i' ≫ a') {m : Z' ⟶ Z} {n : V' ⟶ V}
    (wm : n ≫ i = i' ≫ m) (ha : a' ≫ f = m ≫ a) (hb : b' ≫ g = n ≫ b) :
    c'.pullback a' b' wa' = (c.pullback a b wa).pullback m n wm := by
  rw [hc, TrivialisedTorsor.Class.pullback_pullback, TrivialisedTorsor.Class.pullback_pullback]
  exact TrivialisedTorsor.Class.pullback_congr _ ha hb _

/-- **The fibre at a rational point maps naturally to the affine Grassmannian.** -/
theorem pointClass_hom (φ : A ⟶ B) :
    pointClass B ht hB =
      (torsorGrassmannian (hopfGroup k H)).map φ.hom.chain.map (pointClass A ht hA) :=
  (pullback_pullback_eq (modification A).toClass (modification B).toClass (modification_hom φ)
    (chartOff_comp A ht hA) (chartOff_comp B ht hB)
    (puncturedDiscOverMap_comp φ.hom.chain.map) (chartOn_naturality ht hA hB φ)
    (chartOff_naturality ht hA hB φ)).trans
      (torsorGrassmannian_map_apply φ.hom.chain.map (pointClass A ht hA)).symm

end SatakeTheory.PointFibre

end
