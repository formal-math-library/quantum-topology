import Canon.Lemmas.SatakeTheory.Existence.OneLabel.AddedBundle
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.JoinedMaps

/-!
# Maps of faces of test chains

A map of faces of test chains is the face of at most one map, and of one if it takes the frames at
all places to one another up to arcs.

## Main definitions and results

* `SatakeTheory.OneLabel.LoopChain.Hom.Takes`: frames that go to one another up to arcs.
* `SatakeTheory.TestChain.faceMap_injective`, `SatakeTheory.TestChain.exists_map_testFace`.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory LanglandsTheory.ChainMoves LanglandsTheory.Hecke LanglandsTheory.LoopFamilies
open LanglandsSpectral hiding IsMove
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel
open SatakeTheory.PlacedSteps (joinReading)
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section General

omit [IsAlgClosed k] in
/-- Sections read on the same disc are equal if the sections are. -/
theorem eq_of_sectionAt_eq {C : ChainPoint.{u, w} X (hopfGroup k H)}
    {N N' : ChainNode C.operation} (h : N ≤ N') (h' : N' ≤ N)
    {s t : Disc C N ⟶ (C.torsor N).tot} (hs : s ≫ (C.torsor N).proj = 𝟙 _)
    (ht : t ≫ (C.torsor N).proj = 𝟙 _) (e : sectionAt h s hs = sectionAt h t ht) : s = t := by
  have key : ∀ (r : Disc C N ⟶ (C.torsor N).tot) (hr : r ≫ (C.torsor N).proj = 𝟙 _),
      sectionAt h' (sectionAt h r hr) (sectionAt_proj h r hr) = r := fun r hr =>
    (sectionAt_trans h h' r hr).symm.trans (sectionAt_self r hr)
  refine (key s hs).symm.trans (Eq.trans ?_ (key t ht))
  congr 1

variable {A B : ChainPoint.{u, w} X (hopfGroup k H)}

/-- **A morphism is fixed by the image of one section** where all labels are punctured, with its
operation and algebra map. -/
theorem chainHom_eq_of_imageSection_top {f g : ChainPoint.Hom A B} (ho : f.operation = g.operation)
    (hm : f.map = g.map) {h' : (FactorisationOperation.colour B.operation).isHecke = true}
    {n : ChainNode A.operation} (hn : (topNode h').lift g.operation = n)
    (hn' : n ≤ (topNode h').lift f.operation)
    {s : Disc A n ⟶ (A.torsor n).tot} {hs : s ≫ (A.torsor n).proj = 𝟙 _}
    (e : imageSection f hn' s hs = imageSection g hn.ge s hs) : f = g := by
  obtain ⟨o, φ, hp, θ, hθ⟩ := f
  obtain ⟨o', φ', hp', θ', hθ'⟩ := g
  dsimp only at ho hm
  subst ho hm hn
  refine chainHom_ext_top h' rfl rfl ((ChainPoint.comp_restrict_self _ _).trans ?_)
  refine congrArg SchemeTorsor.MapOver.hom
    (mapOver_ext_of_section _ (imageSection_proj _ (h := hn') (hs := hs)) ?_)
  have h₁ := imageSection_hom (⟨o, φ, hp, θ, hθ⟩ : ChainPoint.Hom A B) (h := hn') (hs := hs)
  have h₂ := imageSection_hom (⟨o, φ, hp, θ', hθ'⟩ : ChainPoint.Hom A B) (h := hn') (hs := hs)
  rw [show (A.restrict hn').hom = 𝟙 _ from A.restrict_refl _, Category.comp_id] at h₁ h₂
  exact h₁.trans (h₂.symm.trans (congrArg (· ≫ _) e.symm))

end General

/-- Maps of chains over the join of steps with equal maps of algebras and equal images of one
section where all labels are punctured. -/
theorem JoinedChain.hom_eq_of_imageSection {n : ℕ}
    {A B : JoinedChain.{u, u + 1} X (hopfGroup k H) n} {f g : A.toPoint ⟶ B.toPoint}
    (hm : ChainPoint.Hom.map f.1 = ChainPoint.Hom.map g.1)
    {s : Disc A.toChain (joinedTop n) ⟶ (A.toChain.torsor (joinedTop n)).tot}
    {hs : s ≫ (A.toChain.torsor (joinedTop n)).proj = 𝟙 _}
    (e : imageSection f.1 (JoinedChain.le_lift f _) s hs =
      imageSection g.1 (JoinedChain.le_lift g _) s hs) : f = g :=
  Functor.Fiber.hom_ext (chainHom_eq_of_imageSection_top (A := A.toChain) (B := B.toChain)
    (h' := rfl) ((chainFibre_hom_operation f).trans (chainFibre_hom_operation g).symm) hm
    ((congrArg (ChainNode.lift · (joinedTop n)) (chainFibre_hom_operation g)).trans
      (ChainNode.lift_id _)) (JoinedChain.le_lift f _) e)

/-- A morphism of chains of loops takes a frame to another up to an arc. -/
def OneLabel.LoopChain.Hom.Takes {I : Type} {P Q : LoopChain k H I} (f : LoopChain.Hom P Q)
    (r : LoopGroup k H P.base) (l : LoopGroup k H Q.base) : Prop :=
  l⁻¹ * f.shift * f.change.loops H r ∈ (ArcGroup.toLoopGroup k H Q.base).range

omit [IsAlgClosed k] in
theorem OneLabel.LoopChain.Hom.Takes.congr {I : Type} {P Q : LoopChain k H I}
    {f : LoopChain.Hom P Q} {r r' : LoopGroup k H P.base} {l l' : LoopGroup k H Q.base}
    (h : f.Takes r l) (hr : r = r') (hl : l = l') : f.Takes r' l' :=
  hl ▸ hr ▸ h

/-- Maps of frames as points over the punctured disc. -/
theorem OneLabel.ChartedChain.takes_iff {I : Type} {P Q : ChartedChain.{u, 0, w} X H I} (f : P ⟶ Q)
    {b : Disc P.chain (topNode P.isHecke) ⟶ hopfGroup k H}
    {b' s : Disc Q.chain (topNode Q.isHecke) ⟶ hopfGroup k H}
    (hs : ChartedChain.shift f = pointMap Q.laurent.toAlgHom s) :
    LoopChain.Hom.Takes (ChartedChain.toLoops.map f) (pointMap P.laurent.toAlgHom b)
        (pointMap Q.laurent.toAlgHom b') ↔
      pointMap Q.laurent.toAlgHom (b'⁻¹ * s * (imageMap f.chain f.top_le ≫ b)) ∈
        (ArcGroup.toLoopGroup k H Q.chain.algebra).range := by
  rw [map_mul, map_mul, map_inv, ← ChartedChain.change_loops_pointMap, ← hs]
  exact Iff.rfl

section Faces

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {𝒜 : HalfFormAtlas X} {F : AdjointForm k H} {n m : ℕ}
  (c : Fin (m + 2) ↪o Fin (n + 2)) {A B : TestChain 𝒜 F n}

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The node of the join of steps of a face where all points are punctured restricts to that of the
chain. -/
theorem node_le_joinedTop : (joinReading.{u + 1} c).node (joinedTop m) ≤ joinedTop n :=
  le_topNode rfl ((joinReading c).node (joinedTop m)) Set.univ

namespace TestChain

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Faces of maps of test chains determine them. -/
theorem faceMap_injective {f g : A.toPoint ⟶ B.toPoint} (h : faceMap c f = faceMap c g) :
    f = g := by
  refine JoinedChain.hom_eq_of_imageSection
    (congrArg (fun f => ChainPoint.Hom.map (Subtype.val f)) h :) (hs := A.outer.toTot_proj) ?_
  refine eq_of_sectionAt_eq (C := B.toChain) (top_le c) (node_le_joinedTop c)
    (imageSection_proj f.1) (imageSection_proj g.1) ?_
  have key : ∀ {f' g' : (A.face c).toPoint ⟶ (B.face c).toPoint}, f' = g' →
      imageSection f'.1 (le_lift f' (topNode rfl)) (A.face c).outer.toTot
          (A.face c).outer.toTot_proj =
        imageSection g'.1 (le_lift g' (topNode rfl)) (A.face c).outer.toTot
          (A.face c).outer.toTot_proj := by
    rintro _ _ rfl
    rfl
  exact (imageSection_face c f).trans ((key h).trans (imageSection_face c g).symm)

/-- The map of punctured discs of a map of faces. -/
def faceDisc (g₀ : (A.face c).toPoint ⟶ (B.face c).toPoint) :
    (joinedTop n).disc A.points ⟶ (joinedTop n).disc B.points :=
  imageHom g₀.1 (le_lift g₀ (joinedTop m))

/-- Points over the punctured disc change with a map of faces. -/
def faceImage (g₀ : (A.face c).toPoint ⟶ (B.face c).toPoint)
    (b : Disc A.toChain (topNode rfl) ⟶ hopfGroup k H) :
    Disc B.toChain (topNode rfl) ⟶ hopfGroup k H :=
  functionsTestHom X (faceDisc c g₀) ≫ b

/-- A map of faces with the maps of frames at all places, as points over the punctured disc. -/
theorem exists_discMap_of_takes (g₀ : @Quiver.Hom (testChains hH 𝒜 F m).obj _ (A.face c) (B.face c))
    {i : Fin (n + 2)} (h : (chainHom (testLoops hH 𝒜 F m) g₀).Takes
      (ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj A) i)
      (ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj B) i))
    {b : Disc A.toChain (topNode rfl) ⟶ hopfGroup k H}
    {b' s : Disc B.toChain (topNode rfl) ⟶ hopfGroup k H}
    (hb : ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj A) i = A.toLoop b)
    (hb' : ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj B) i = B.toLoop b')
    (hs : ChartedChain.shift ((chartedTestChains hH 𝒜 F m).map g₀) = B.toLoop s) :
    ∃ a : Disc B.toChain (placeNode i) ⟶ hopfGroup k H,
      discMap (C := B.toChain) (le_topNode rfl (placeNode i) ∅) ≫ a =
        b'⁻¹ * s * faceImage c g₀.hom b := by
  refine exists_discMap_eq ((chartedTestChains hH 𝒜 F n).obj B) (placeNode i) ?_
  have h' := (ChartedChain.takes_iff ((chartedTestChains hH 𝒜 F m).map g₀) (b := b) (b' := b')
    (s := s) (hs.trans (pointMap_laurent ((chartedTestChains hH 𝒜 F m).obj (B.face c)) s).symm)).1
    (h.congr
      (hb.trans (pointMap_laurent ((chartedTestChains hH 𝒜 F m).obj (A.face c)) b).symm)
      (hb'.trans (pointMap_laurent ((chartedTestChains hH 𝒜 F m).obj (B.face c)) b').symm))
  have e := (pointMap_laurent ((chartedTestChains hH 𝒜 F m).obj (B.face c))
    (b'⁻¹ * s * faceImage c g₀.hom b)).trans (pointMap_laurent ((chartedTestChains hH 𝒜 F n).obj B)
      (b'⁻¹ * s * faceImage c g₀.hom b)).symm
  exact (congrArg (· ∈ (ArcGroup.toLoopGroup k H B.algebra).range) e).mp h'

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The image of the frame off the point under a map of faces. -/
def outerImage (g₀ : (A.face c).toPoint ⟶ (B.face c).toPoint) :
    Disc B.toChain ((joinReading c).node (topNode rfl)) ⟶
      (B.toChain.torsor ((joinReading c).node (topNode rfl))).tot :=
  imageSection (A := (A.face c).toChain) (B := (B.face c).toChain) (m := topNode rfl) g₀.1
    (le_lift g₀ (topNode rfl)) (A.face c).outer.toTot (A.face c).outer.toTot_proj

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem outerImage_proj (g₀ : (A.face c).toPoint ⟶ (B.face c).toPoint) :
    outerImage c g₀ ≫ (B.toChain.torsor ((joinReading c).node (topNode rfl))).proj = 𝟙 _ :=
  imageSection_proj g₀.1

/-- **Maps of faces are faces of maps** when they take the frames at all places to one another. -/
theorem exists_map_testFace (g₀ : @Quiver.Hom (testChains hH 𝒜 F m).obj _ (A.face c) (B.face c))
    (h : ∀ i, (chainHom (testLoops hH 𝒜 F m) g₀).Takes
      (ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj A) i)
      (ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj B) i)) :
    ∃ g : @Quiver.Hom (testChains hH 𝒜 F n).obj _ A B, (testFace hH 𝒜 F c).map g = g₀ := by
  have key : ∀ {G : Type u} [Group G] (s b x : G), s⁻¹ * (b * (b⁻¹ * s * x)) = x := by
    intros
    group
  let t₀ := outerImage c g₀.hom
  have ht₀ := outerImage_proj c g₀.hom
  have htB := sectionAt_proj (C := B.toChain) (node_le_joinedTop c) t₀ ht₀
  have e₀ : sectionAt (C := B.toChain) (top_le c) _ htB = t₀ :=
    (sectionAt_trans (C := B.toChain) (node_le_joinedTop c) (top_le c) t₀ ht₀).symm.trans
      (sectionAt_self (C := B.toChain) t₀ ht₀)
  obtain ⟨s, hs, -⟩ := existsUnique_isMove (C := B.toChain) (le_refl (joinedTop n))
    (le_refl (joinedTop n)) B.outer.toTot_proj htB
  have hs' : ChartedChain.shift ((chartedTestChains hH 𝒜 F m).map g₀) = B.toLoop s :=
    shift_eq hH (A := A.face c) (B := B.face c) (g := g₀) (t := outerImage c g₀.hom) (ht := ht₀) rfl
      (isMove_read hs (top_le c) (hm' := le_refl _) (t' := t₀) (ht' := ht₀)
        (e₀.trans (sectionAt_self (C := B.toChain) t₀ ht₀).symm) (discMap_top_le c s))
  have hp : ∀ i, B.points i = testHom (faceDisc c g₀.hom).map ≫ A.points i := fun i =>
    (ChainPoint.Hom.points_eq g₀.hom.1 i).trans
      (congrArg₂ (fun a j => testHom a ≫ A.points j) (imageHom_map g₀.hom.1 _).symm
        (Subsingleton.elim (α := Fin 1) _ _))
  obtain ⟨f, hf, hf'⟩ := JoinedChain.exists_hom_of_moves (A := A.toJoinedChain)
    (B := B.toJoinedChain) hp (htA := A.outer.toTot_proj) (htB := htB) fun i => by
      obtain ⟨b, hb, -⟩ := existsUnique_isMove (C := A.toChain) (le_refl (joinedTop n))
        (le_topNode rfl (placeNode i) ∅) A.outer.toTot_proj (A.frame (placeNode i)).toTot_proj
      obtain ⟨b', hb', -⟩ := existsUnique_isMove (C := B.toChain) (le_refl (joinedTop n))
        (le_topNode rfl (placeNode i) ∅) B.outer.toTot_proj (B.frame (placeNode i)).toTot_proj
      obtain ⟨a, ha⟩ := exists_discMap_of_takes hH c g₀ (h i) (loop_eq hH hb) (loop_eq hH hb') hs'
      refine ⟨_, (A.frame (placeNode i)).toTot_proj, _, act_proj_eq_id (C := B.toChain)
        (placeNode i) (B.frame (placeNode i)).toTot_proj a, b, hb, ?_⟩
      have h₁ := hs.symm.trans (hb'.act_right a)
      have e₁ : s⁻¹ * (b' * (discMap (C := B.toChain) (le_topNode rfl (placeNode i) ∅) ≫ a)) =
          faceImage c g₀.hom b :=
        (congrArg (fun x => s⁻¹ * (b' * x)) ha).trans (key s b' _)
      exact (congrArg (IsMove (C := B.toChain) (le_refl _) (le_topNode rfl (placeNode i) ∅) htB
        (act_proj_eq_id (C := B.toChain) (placeNode i) (B.frame (placeNode i)).toTot_proj a))
          e₁).mp h₁
  refine ⟨InducedCategory.homMk f, InducedCategory.hom_ext (JoinedChain.hom_eq_of_imageSection
    (A := (A.face c).toJoinedChain) (B := (B.face c).toJoinedChain)
    (hf.trans (imageHom_map g₀.hom.1 _)) (hs := (A.face c).outer.toTot_proj) ?_)⟩
  refine (imageSection_face c f).symm.trans (Eq.trans ?_ e₀)
  congr 1

/-- Faces of maps of test chains take the frames at all places to one another. -/
theorem takes_testFace (g : @Quiver.Hom (testChains hH 𝒜 F n).obj _ A B) (i : Fin (n + 2)) :
    (chainHom (testLoops hH 𝒜 F m) ((testFace hH 𝒜 F c).map g)).Takes
      (ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj A) i)
      (ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj B) i) := by
  have key : ∀ {R S : CommAlgCat.{u} k} {r : LoopGroup k H R} {l s s' : LoopGroup k H S}
      {d d' : DiscChange R S}, s = s' → d = d' →
      l⁻¹ * s' * d'.loops H r ∈ (ArcGroup.toLoopGroup k H S).range →
        l⁻¹ * s * d.loops H r ∈ (ArcGroup.toLoopGroup k H S).range := by
    rintro _ _ _ _ _ _ _ _ rfl rfl h
    exact h
  exact key (shift_face hH c g) (change_face hH c g)
    (ChartedChain.shift_mul_loops_mem_range ((chartedTestChains hH 𝒜 F n).map g) i)

/-- Maps of faces take the frames at the places to one another. -/
theorem takes_place (g₀ : @Quiver.Hom (testChains hH 𝒜 F m).obj _ (A.face c) (B.face c))
    (j : Fin (m + 2)) : (chainHom (testLoops hH 𝒜 F m) g₀).Takes
      (ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj A) (c j))
      (ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj B) (c j)) :=
  LoopChain.Hom.Takes.congr (f := chainHom (testLoops hH 𝒜 F m) g₀)
    (ChartedChain.shift_mul_loops_mem_range ((chartedTestChains hH 𝒜 F m).map g₀) j)
    (A.loop_face hH c j) (B.loop_face hH c j)

end TestChain

end Faces

end SatakeTheory
