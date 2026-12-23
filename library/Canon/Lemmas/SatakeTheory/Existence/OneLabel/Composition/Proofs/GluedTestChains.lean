import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.FaceMaps

/-!
# Test chains with given loops

Trivial bundles glued by loops form a chain over the join of steps, which is a test chain smooth
locally.  So a test chain with further bundles is a face of a test chain smooth locally.

## Main results

* `SatakeTheory.TestChain.exists_of_moves`: the test chain with given loops.
* `SatakeTheory.TestChain.exists_face`: a test chain with further bundles as a face.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsTheory LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies
  SatakeTheory.OneLabel
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode chainFibre_hom_operation)
open SatakeTheory.PlacedSteps (joinReading)
open scoped MonObj

namespace LanglandsTheory.Translations

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {ρ : FactorisationOperation.{w}}
  (hρ : (colour ρ).isHecke = true) [Subsingleton (Label ρ)] {R : CommAlgCat.{u} k}
  {x : testScheme R ⟶ X} (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x)

/-- The frame off the point that the loops move to the unit sections. -/
def outerSection : Disc (loopsChain hρ x g) (offNode hρ) ⟶
    ((loopsChain hρ x g).torsor (offNode hρ)).tot :=
  (lift (𝟙 _) (g ∅)⁻¹ : testScheme (PuncturedDiscData.functionsFunctor.obj
    ((offNode hρ).disc fun _ => x)) ⟶ (SchemeTorsor.trivial G _).tot)

theorem outerSection_proj :
    outerSection hρ g ≫ ((loopsChain hρ x g).torsor (offNode hρ)).proj = 𝟙 _ :=
  lift_fst (𝟙 _) (g ∅)⁻¹

/-- The loops are its moves to the unit sections. -/
theorem isMove_outerSection {n : ChainNode ρ} (hn : n ≤ offNode hρ)
    (hs : (unitSectionAt (G := G) (x := x) n) ≫ ((loopsChain hρ x g).torsor n).proj = 𝟙 _) :
    IsMove (C := loopsChain hρ x g) (le_refl (offNode hρ)) hn (outerSection_proj hρ g) hs
      (g n.inputs) := by
  have hg (U) : frameAt g U (offNode hρ) = g U :=
    (dif_pos subset_rfl).trans ((congrArg (· ≫ g U)
      (ChainPoint.Sanity.functionsTestHom_eq_id (D := (offNode hρ).disc fun _ => x) _ rfl)).trans
        (Category.id_comp _))
  have hb : (g ∅)⁻¹ * g n.inputs = (transition g n (offNode hρ))⁻¹ := by
    rw [transition, hg, hg, mul_inv_rev, inv_inv]
    rfl
  have h₁ := SatakeTheory.sectionAt_self (C := loopsChain hρ x g) (n := offNode hρ) _
    (outerSection_proj hρ g)
  have h₂ := (lift_lift_act (g ∅)⁻¹ (g n.inputs)).trans (congrArg (lift (𝟙 _)) hb)
  have h₃ := eq_sectionAt_loopsChain g hn hs
  exact (congrArg (fun z => lift z (g n.inputs) ≫ ((loopsChain hρ x g).torsor (offNode hρ)).act)
    h₁).trans (h₂.trans h₃)

/-- **The loops as moves** in an image of the chain that they glue. -/
theorem exists_isMove_of_hom {A : ChainPoint.{u, w} X G} (F : ChainPoint.Hom (loopsChain hρ x g) A)
    {M : ChainNode A.operation} (hM : offNode hρ ≤ M.lift F.operation) :
    ∃ (o : Disc A M ⟶ (A.torsor M).tot) (ho : o ≫ (A.torsor M).proj = 𝟙 _),
      ∀ (m : ChainNode A.operation) (hm : m ≤ M) (n : ChainNode ρ), n ≤ m.lift F.operation →
        n ≤ offNode hρ → ∃ (s : Disc A m ⟶ (A.torsor m).tot) (hs : s ≫ (A.torsor m).proj = 𝟙 _),
          IsMove (le_refl M) hm ho hs (imageMap F hM ≫ g n.inputs) := by
  have hu (n : ChainNode ρ) : (unitSectionAt (G := G) (x := x) n) ≫
      ((loopsChain hρ x g).torsor n).proj = 𝟙 _ := lift_fst _ _
  exact ⟨_, imageSection_proj F (h := hM) (hs := outerSection_proj hρ g),
    fun m hm n hn hn' => ⟨_, imageSection_proj F (h := hn) (hs := hu n),
      isMove_image F hM hn hM (isMove_outerSection hρ g hn' (hu n))⟩⟩

end LanglandsTheory.Translations

namespace SatakeTheory

variable {n m : ℕ}

instance : Subsingleton (Label (joinedSteps.{w} n)) :=
  inferInstanceAs (Subsingleton (Fin 1))

theorem injective_inputs_placeNode :
    Function.Injective fun i : Fin (n + 2) => (placeNode.{w} i).inputs := by
  intro i j (h : (placeNode i).inputs = (placeNode j).inputs)
  by_contra hij
  wlog hlt : i < j generalizing i j
  · exact this h.symm (Ne.symm hij) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hij))
  have h' : (⟨i, by omega⟩ : Fin (n + 1)) ∈ (placeNode.{w} i).inputs := h ▸ hlt
  exact lt_irrefl i h'

/-- The map of the punctured discs of one point. -/
def offDisc {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {R S : CommAlgCat.{u} k}
    {x : Label (joinedSteps.{w} m) → (testScheme R ⟶ X)}
    {y : Label (joinedSteps.{w} n) → (testScheme S ⟶ X)} (φ : R ⟶ S)
    (h : ∀ i j, testHom φ ≫ x i = y j) : (joinedTop m).disc x ⟶ (joinedTop n).disc y where
  map := φ
  exists_eq q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, rfl⟩, h _ _⟩
  mem_punctured q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, (h _ _).symm⟩)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F : AdjointForm k H}

namespace TestChain

include hH in
/-- **Test chains with given loops** exist smooth locally. -/
theorem exists_of_moves {R : CommAlgCat.{u} k}
    {x : Label (joinedSteps.{u + 1} m) → (testScheme R ⟶ X)}
    (b : Fin (n + 2) → (testScheme (PuncturedDiscData.functionsFunctor.obj
      ((joinedTop.{u + 1} m).disc x)) ⟶ hopfGroup k H)) (p : PrimeSpectrum R) :
    ∃ (A : TestChain 𝒜 F n) (φ : R ⟶ A.algebra) (h : ∀ i j, testHom φ ≫ x i = A.points j)
      (o : Disc A.toChain (joinedTop n) ⟶ (A.toChain.torsor (joinedTop n)).tot)
      (ho : o ≫ (A.toChain.torsor (joinedTop n)).proj = 𝟙 _),
      (φ.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap φ.hom.toRingHom)) ∧
      ∀ (i : Fin (n + 2)) (M : ChainNode (joinedSteps.{u + 1} n)) (hM : M ≤ joinedTop n),
        M = placeNode i → ∃ (s : Disc A.toChain M ⟶ (A.toChain.torsor M).tot)
          (hs : s ≫ (A.toChain.torsor M).proj = 𝟙 _),
          IsMove (C := A.toChain) (le_refl (joinedTop n)) hM ho hs
            (functionsTestHom X (offDisc φ h) ≫ b i) := by
  have : Flat (hopfGroup k H).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
  have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  let x₀ := x (0 : Fin 1)
  have hx (i : Label (joinedSteps.{u + 1} m)) (_ : Label (joinedSteps.{u + 1} n)) :
      testHom (𝟙 R) ≫ x i = x₀ :=
    (congrArg (· ≫ x i) (PuncturedDiscData.testHom_id R)).trans
      ((Category.id_comp _).trans (congrArg x (Subsingleton.elim _ _)))
  let g : Set (Fin (n + 1)) → Translations.Loop (G := hopfGroup k H) (ρ := joinedSteps.{u + 1} n)
      rfl x₀ :=
    Function.extend (fun i => (placeNode.{u + 1} i).inputs)
      (fun i => functionsTestHom X (offDisc (𝟙 R) hx) ≫ b i) 1
  let y : (chainsOver k H X (joinedSteps.{u + 1} n)).obj := ⟨Translations.loopsChain rfl x₀ g, rfl⟩
  obtain ⟨_, f, ⟨A, rfl⟩, hf⟩ := holdsSmoothLocally_range_toPoint hH 𝒜 F n y p
  have hl (m : ChainNode (joinedSteps.{u + 1} n)) : m ≤ m.lift (ChainPoint.Hom.operation f.1) := by
    rw [show ChainPoint.Hom.operation f.1 = 𝟙 _ from chainFibre_hom_operation f]
    exact (ChainNode.lift_id _).ge
  let f' : ChainPoint.Hom (Translations.loopsChain (ρ := joinedSteps.{u + 1} n) rfl x₀ g)
    A.toChain := f.1
  have h₁ : Translations.offNode (ρ := joinedSteps.{u + 1} n) rfl ≤
    (joinedTop n).lift f'.operation := hl (joinedTop n)
  have h₂ := Translations.exists_isMove_of_hom (ρ := joinedSteps.{u + 1} n) (A := A.toChain) rfl g
    f' (M := joinedTop n)
  obtain ⟨o, ho, hm⟩ := h₂ h₁
  have hp (i j) : testHom f'.map ≫ x i = A.points j :=
    (congrArg (testHom f'.map ≫ ·) (congrArg x (Subsingleton.elim _ _))).trans
      (f'.points_eq j).symm
  refine ⟨A, f'.map, hp, o, ho, hf, ?_⟩
  rintro i _ - rfl
  obtain ⟨s, hs, hb⟩ := hm (placeNode i) (le_topNode rfl (placeNode i) ∅) (placeNode i) (hl _)
    (le_topNode rfl (placeNode i) ∅)
  have e : imageMap f' h₁ ≫ g (placeNode i).inputs =
      functionsTestHom X (offDisc f'.map hp) ≫ b i := by
    have e₁ := injective_inputs_placeNode.{u + 1}.extend_apply
      (fun i => functionsTestHom X (offDisc (𝟙 R) hx) ≫ b i) 1 i
    refine (congrArg (imageMap f' h₁ ≫ ·) e₁).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b i) ?_))
    exact ChainPoint.functionsTestHom_comp _ _ _ ((Category.id_comp _).trans
      (imageHom_map f' h₁))
  refine ⟨s, hs, ?_⟩
  rw [e] at hb
  exact hb

/-- A map to a face takes frames to one another when their moves correspond. -/
theorem takes_of_isMove {c : Fin (m + 2) ↪o Fin (n + 2)} {B : TestChain 𝒜 F m}
    {A : TestChain 𝒜 F n} (g : @Quiver.Hom (testChains hH 𝒜 F m).obj _ B (A.face c))
    {o : Disc A.toChain (joinedTop n) ⟶ (A.toChain.torsor (joinedTop n)).tot}
    {ho : o ≫ (A.toChain.torsor (joinedTop n)).proj = 𝟙 _}
    (hg : sectionAt (C := A.toChain) (top_le c) o ho = imageSection g.hom.1
      (le_lift g.hom (joinedTop m)) B.outer.toTot B.outer.toTot_proj) {i : Fin (n + 2)}
    {s : Disc A.toChain (placeNode i) ⟶ (A.toChain.torsor (placeNode i)).tot}
    {hs : s ≫ (A.toChain.torsor (placeNode i)).proj = 𝟙 _}
    {b : Disc B.toChain (joinedTop m) ⟶ hopfGroup k H}
    {b' : Disc A.toChain (joinedTop n) ⟶ hopfGroup k H}
    (hb : IsMove (C := A.toChain) (le_refl (joinedTop n)) (le_topNode rfl (placeNode i) ∅) ho hs b')
    (e : b' = imageMap g.hom.1 (le_lift g.hom (joinedTop m)) ≫ b) :
    (chainHom (testLoops hH 𝒜 F m) g).Takes
      (pointMap ((chartedTestChains hH 𝒜 F m).obj B).laurent.toAlgHom b)
      (ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj A) i) := by
  let Q := (chartedTestChains hH 𝒜 F m).obj (A.face c)
  obtain ⟨s₀, h₀, -⟩ := existsUnique_isMove (C := A.toChain) (le_refl (joinedTop n))
    (le_refl (joinedTop n)) A.outer.toTot_proj ho
  obtain ⟨a, ha, -⟩ := existsUnique_isMove (C := A.toChain) (le_refl (joinedTop n))
    (le_topNode rfl (placeNode i) ∅) A.outer.toTot_proj (A.frame (placeNode i)).toTot_proj
  have ho' := sectionAt_proj (C := A.toChain) (top_le c) o ho
  have hs₀ : ChartedChain.shift ((chartedTestChains hH 𝒜 F m).map g) = A.toLoop s₀ :=
    shift_eq hH (A := B) (B := A.face c) (g := g) (ht := ho') hg
      (isMove_read h₀ (top_le c) (hm' := le_refl _) (ht' := ho') (sectionAt_self _ _).symm
        (discMap_top_le c s₀))
  have hr := ChartedChain.pointMap_mem_range (P := (chartedTestChains hH 𝒜 F n).obj A)
    (ha.symm.trans (h₀.trans hb))
  have hr' := (congrArg (· ∈ (ArcGroup.toLoopGroup k H A.algebra).range)
    (pointMap_laurent ((chartedTestChains hH 𝒜 F n).obj A) (a⁻¹ * (s₀ * b')))).mp hr
  rw [← mul_assoc, e] at hr'
  refine ((ChartedChain.takes_iff ((chartedTestChains hH 𝒜 F m).map g) (b := b) (b' := a)
    (s := s₀) (hs₀.trans (pointMap_laurent Q s₀).symm)).2 ?_).congr rfl
      ((pointMap_laurent Q a).trans (loop_eq hH ha).symm)
  exact (congrArg (· ∈ (ArcGroup.toLoopGroup k H A.algebra).range)
    (pointMap_laurent Q _)).mpr hr'

/-- **A test chain with further bundles is a face** of a test chain smooth locally. -/
theorem exists_face (c : Fin (m + 2) ↪o Fin (n + 2)) (B : TestChain 𝒜 F m)
    (l : Fin (n + 2) → LoopGroup k H B.algebra)
    (hl : ∀ i, ChartedChain.loop ((chartedTestChains hH 𝒜 F m).obj B) i = l (c i))
    (p : PrimeSpectrum B.algebra) :
    ∃ (A : TestChain 𝒜 F n) (g : @Quiver.Hom (testChains hH 𝒜 F m).obj _ B (A.face c)),
      ((ChainPoint.Hom.map g.hom.1).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (ChainPoint.Hom.map g.hom.1).hom.toRingHom)) ∧
      ∀ i, (chainHom (testLoops hH 𝒜 F m) g).Takes (l i)
        (ChartedChain.loop ((chartedTestChains hH 𝒜 F n).obj A) i) := by
  let P := (chartedTestChains hH 𝒜 F m).obj B
  have hP : ∀ i, ∃ b : Disc B.toChain (joinedTop m) ⟶ hopfGroup k H,
      pointMap P.laurent.toAlgHom b = l i := fun i =>
    ⟨(testPointsEquiv P.laurent).symm (l i), (pointMap_toAlgHom _ _).trans
      ((testPointsEquiv P.laurent).apply_symm_apply _)⟩
  choose b hb using hP
  have hB (i : Fin (m + 2)) : IsMove (C := B.toChain) (le_refl (joinedTop m))
      (le_topNode rfl (placeNode i) ∅) B.outer.toTot_proj (B.frame (placeNode i)).toTot_proj
        (b (c i)) := by
    obtain ⟨b', hb', -⟩ := existsUnique_isMove (C := B.toChain) (le_refl (joinedTop m))
      (le_topNode rfl (placeNode i) ∅) B.outer.toTot_proj (B.frame (placeNode i)).toTot_proj
    have e : b' = b (c i) := injective_pointMap_laurent P (((congrArg _
      (hb'.unique (ChartedChain.exists_loop P i).choose_spec)).trans (hl i)).trans (hb _).symm)
    exact e ▸ hb'
  obtain ⟨A, φ, h, o, ho, hφ, hs⟩ := exists_of_moves hH (𝒜 := 𝒜) (F := F) (x := B.points) b p
  obtain ⟨f, hf, hfo⟩ := JoinedChain.exists_hom_of_moves (A := B.toJoinedChain)
    (B := (A.face c).toJoinedChain) (d := offDisc φ h) (fun i => (h i i).symm)
    (htA := B.outer.toTot_proj) (htB := sectionAt_proj (C := A.toChain) (top_le c) o ho)
    fun i => by
      obtain ⟨s, hs', hm⟩ := hs (c i) ((joinReading c).node (placeNode i))
        (le_topNode rfl ((joinReading c).node (placeNode i)) ∅) (joinReading_placeNode c i)
      exact ⟨_, (B.frame (placeNode i)).toTot_proj, s, hs', b (c i), hB i,
        isMove_read hm (top_le c)
          (hm' := (joinReading c).node_mono (le_topNode rfl (placeNode i) ∅)) (t' := s)
          (ht' := hs') rfl (discMap_top_le c _)⟩
  refine ⟨A, InducedCategory.homMk f, hf ▸ hφ, fun i => ?_⟩
  obtain ⟨s, hs', hm⟩ := hs i (placeNode i) (le_topNode rfl (placeNode i) ∅) rfl
  rw [← hb]
  exact takes_of_isMove hH (InducedCategory.homMk f) hfo.symm hm (congrArg (· ≫ b i)
    (ChainPoint.functionsTestHom_congr ((imageHom_map f.1 _).trans hf).symm))

end TestChain

end SatakeTheory

end
