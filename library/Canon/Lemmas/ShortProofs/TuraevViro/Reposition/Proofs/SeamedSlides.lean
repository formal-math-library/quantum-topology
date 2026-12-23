/-
Slides of a path on the two seamed trees.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.BandSlide
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.TreeSpine

/-!
# Slides on the seamed trees

With the paths of a seamed tree and the value of a band along the spine of the paths and the
circles, the first path of the left tree slides below, the second of the right tree between, to
chords with any labels off the surface, with the value kept.

## Main results

* `IsLowerArc.onCircles_iff`: a lower arc of a path has only its ends on the circles.
* `rimPoints_seamedLeft_eq`, `rimPoints_seamedRight_eq`: the circles as the bent end.
* `exists_slidBand_seamedLeft`, `exists_slidBand_seamedRight`: the slides.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open BordismB Oriented Oriented.CobBicat BordismPresentation.Model PlanarDomain
open ShortProofs.TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff ComplexConjugate unitInterval

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

/-- **The vertices of a lower arc.**  Of a path whose curve is a lower arc between points of the
circles only the ends are on the circles. -/
theorem IsLowerArc.onCircles_iff {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type}
    {p : ι → N.carrier} {S : BordismB (ClosedOrientedManifold.empty 1) N}
    {T : SurfaceTriangulation reversed S p} {k : ℕ} {κ : S.carrier → ℂ} {cen rad : Fin k → ℝ}
    (hκr : rimPoints κ cen rad = range fun y => S.outCollar (⟨0, le_rfl⟩, y)) {o x : S.carrier}
    {α : ℝ → S.carrier} (hα : IsLowerArc κ cen rad o x α) (ho : o ∈ rimPoints κ cen rad)
    (hx : x ∈ rimPoints κ cen rad) {m : ℕ} {v : Fin (m + 1) → Fin T.triangulation.numVertices}
    (hαv : IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph v α)
    (c : Fin (m + 1)) : T.OnCircles {v c} ↔ c = 0 ∨ c = Fin.last m := by
  classical
  have hoff : ∀ w, w ∉ ({v c} : Finset _) →
      (Pi.single (v c) (1 : ℝ) : Fin T.triangulation.numVertices → ℝ) w = 0 := fun w hw => by
    rw [Pi.single_eq_of_ne]
    simpa using hw
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    have hc : (c : ℕ) < m := Fin.val_lt_last hne.2
    have hm : (0 : ℝ) < m := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hc
    have ht : ((c : ℕ) : ℝ) / m ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by exact_mod_cast Fin.pos_iff_ne_zero.2 hne.1) hm,
        (div_lt_one hm).2 (by exact_mod_cast hc)⟩
    obtain ⟨hy, e⟩ := hαv _ (Ioo_subset_Icc_self ht)
    have hpt : pathPoint v (((c : ℕ) : ℝ) / m) = Pi.single (v c) 1 := by
      rw [pathPoint_eq v ⟨c, hc⟩ (left_mem_Icc.2 zero_le_one)
        (by rw [add_zero, mul_div_cancel₀ _ hm.ne']), sub_zero, Pi.single_zero, add_zero]
      rfl
    obtain ⟨y, hy', e'⟩ := exists_isCirclePoint_of_onCircles h
      ⟨_, single_mem_stdSimplex ℝ (v c)⟩ hoff
    refine (hα.inner _ ht).1 ?_
    rw [hκr]
    exact ⟨y, e'.symm.trans ((congrArg T.triangulation.toHomeomorph
      (Subtype.ext hpt.symm)).trans e.symm)⟩
  · have key : ∀ z ∈ rimPoints κ cen rad, ∀ hy : Pi.single (v c) (1 : ℝ) ∈
        T.triangulation.complex.stdRealization, T.triangulation.toHomeomorph ⟨_, hy⟩ = z →
        T.OnCircles {v c} := fun z hz hy e => by
      rw [hκr] at hz
      obtain ⟨y, rfl⟩ := hz
      exact SurfaceTriangulation.IsCirclePoint.onCircles_singleton
        (x := ⟨_, single_mem_stdSimplex ℝ (v c)⟩) ⟨hy, e⟩ (by simp)
    rintro (rfl | rfl)
    · obtain ⟨hy, e⟩ := hαv.apply_zero
      exact key o ho hy (e.symm.trans hα.left)
    · obtain ⟨hy, e⟩ := hαv.apply_one
      exact key x hx hy (e.symm.trans hα.right)

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ιm : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}

/-- The circles of the seamed left tree are the end of the bent tree. -/
theorem rimPoints_seamedLeft_eq (hM : IsTreeModels m ιm ιC ιL ιR) :
    rimPoints (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) =
      range fun y => (seamedLeft m).bendIn.outCollar (⟨0, le_rfl⟩, y) :=
  eq_range_bendIn (mem_rimPoints_seamedLeft_iff hM)

/-- The circles of the seamed right tree are the end of the bent tree. -/
theorem rimPoints_seamedRight_eq (hM : IsTreeModels m ιm ιC ιL ιR) :
    rimPoints (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144) =
      range fun y => (seamedRight m).bendIn.outCollar (⟨0, le_rfl⟩, y) :=
  eq_range_bendIn (mem_rimPoints_seamedRight_iff hM)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  {Y : ι → Center C}
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι''] {idx : ι'' → ι}
  {V : Type*} [LinearOrder V] [Infinite V] {ΓV : Set (V × V)} {jV : Rm → V × V}
  {reversed : Bool} {p : ι → (circle.sum ((circle.sum circle).sum circle).reverse).carrier}
  {S₀ : BordismB (ClosedOrientedManifold.empty 1)
    (circle.sum ((circle.sum circle).sum circle).reverse)}
  {T₀ : SurfaceTriangulation reversed S₀ p}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {L n : ℕ} {z : Fin n → V}

open Classical in
/-- **The first path of the left tree slid below.** -/
theorem exists_slidBand_seamedLeft [Nonempty ι] [PreconnectedSpace (seamedLeft m).carrier]
    (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree) (hM : IsTreeModels m ιm ιC ιL ιR)
    {W : TwoBordism S₀ (seamedLeft m).bendIn}
    {T : SurfaceTriangulation reversed (seamedLeft m).bendIn p}
    {ρ : Fin T.triangulation.numVertices → V} (hρ : StrictMono ρ)
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} ∧
      e.2 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x})
    {v : Fin 3 → Fin (L + 1 + 1) → Fin T.triangulation.numVertices}
    (hv : ∀ l, Function.Injective (v l))
    (hve : ∀ l (a : Fin (L + 1)),
      ∃ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ∧
        d.1 = (v l a.castSucc, v l a.succ))
    (hcov : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV →
      (∃ l, ∃ a : Fin (L + 1),
        ({d.1.1, d.1.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      T.OnCircles {d.1.1, d.1.2})
    {α : Fin 3 → ℝ → (seamedLeft m).carrier}
    (hαv : ∀ l,
      IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    (hα : ∀ l, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
      ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m l) (α l))
    (hmark : ∀ l, (ιL ∘ seamedLeftMap m) (leftMark m l) = ((leftCentres l + 1 / 144 : ℝ) : ℂ) ∧
      leftMark m l ∈ rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144)
    (hbranch : ∀ l, l ≠ 0 → leftCentres l + 1 / 144 ∈ Ioo (leftCentres 0 + 1 / 144) 1 ∧
      ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (α l) (Icc 0 t) (α 0 '' Icc 0 1) ∧
        ∀ s ∈ Ioo t 1, α l s ∉ α 0 '' Icc 0 1)
    (hn : 0 < n) (hz : Function.Injective z) (hzw : ∀ l, z l ∉ range ρ)
    (h : HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T ρ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (π : U → Fin T.triangulation.numVertices)
      (w : List U),
      rimImage π w = {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} ∧
      (∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) ∧
      (pairEdges _ (sides (w.map π)) =
        labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ∧
      ∃ E : Finset (Finset U), Disc w E ∧ IsImmersed π w E ∧
        ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ E, s ⊆ t.image π) ∧
      HasSlidChord (S := (seamedLeft m).bendIn) (HasBandValue W T₀ Y r D Sh idx ΓV jV F₀) T ρ π w
        (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
        ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m) v α 0 z := by
  have : PreconnectedSpace (seamedLeft m).bendIn.carrier :=
    inferInstanceAs (PreconnectedSpace (seamedLeft m).carrier)
  have hι := (isAxialModel_seamedLeft hM).isPlanarEmbedding
  refine exists_slidBand_below Y r D hD hT₀ (F := ιL ∘ seamedLeftMap m) (hι.2.1.of_le (by simp))
    hι.1 (fun y => (hι.preserves y).bijective_mfderiv) (isHoledDisc_seamedLeft hM)
    (rimPoints_seamedLeft_eq hM) hρ hfull hs hΓV (fun _ => L.succ_pos) hv hve hcov hαv hα
    (outCollar_zero_of_isAxialModel (isAxialModel_seamedLeft hM) 1)
    (fun l => (hmark l).2) (fun l => (hmark l).1) (by norm_num [leftCentres]) hbranch hn hz
    (fun l hl => hzw l (image_subset_range _ _ hl)) h

open Classical in
/-- **The second path of the right tree slid between.** -/
theorem exists_slidBand_seamedRight [Nonempty ι] [PreconnectedSpace (seamedRight m).carrier]
    (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree) (hM : IsTreeModels m ιm ιC ιL ιR)
    {W : TwoBordism S₀ (seamedRight m).bendIn}
    {T : SurfaceTriangulation reversed (seamedRight m).bendIn p}
    {ρ : Fin T.triangulation.numVertices → V} (hρ : StrictMono ρ)
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} ∧
      e.2 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x})
    {v : Fin 3 → Fin (L + 1 + 1) → Fin T.triangulation.numVertices}
    (hv : ∀ l, Function.Injective (v l))
    (hve : ∀ l (a : Fin (L + 1)),
      ∃ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ∧
        d.1 = (v l a.castSucc, v l a.succ))
    (hcov : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV →
      (∃ l, ∃ a : Fin (L + 1),
        ({d.1.1, d.1.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      T.OnCircles {d.1.1, d.1.2})
    {α : Fin 3 → ℝ → (seamedRight m).carrier}
    (hαv : ∀ l,
      IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    (hα : ∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (α l))
    (hmark : ∀ l, (ιR ∘ seamedRightMap m) (rightMark m l) =
        ((rightCentres l + 1 / 144 : ℝ) : ℂ) ∧
      rightMark m l ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144)
    (hbranch : ∀ l, l ≠ 1 → l ≠ 0 → rightCentres l + 1 / 144 ∈ Ioo (rightCentres 1 + 1 / 144) 1 ∧
      ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (α l) (Icc 0 t) (α 1 '' Icc 0 1) ∧
        ∀ s ∈ Ioo t 1, α l s ∉ α 1 '' Icc 0 1)
    (happ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α 0 s ≠ α 1 t)
    (hn : 0 < n) (hz : Function.Injective z) (hzw : ∀ l, z l ∉ range ρ)
    (h : HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T ρ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (π : U → Fin T.triangulation.numVertices)
      (w : List U),
      rimImage π w = {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} ∧
      (∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) ∧
      (pairEdges _ (sides (w.map π)) =
        labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ∧
      ∃ E : Finset (Finset U), Disc w E ∧ IsImmersed π w E ∧
        ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ E, s ⊆ t.image π) ∧
      HasSlidChord (S := (seamedRight m).bendIn) (HasBandValue W T₀ Y r D Sh idx ΓV jV F₀) T ρ π w
        (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
        ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m) v α 1 z := by
  have : PreconnectedSpace (seamedRight m).bendIn.carrier :=
    inferInstanceAs (PreconnectedSpace (seamedRight m).carrier)
  have hι := (isAxialModel_seamedRight hM).isPlanarEmbedding
  refine exists_slidBand_between Y r D hD hT₀ (F := ιR ∘ seamedRightMap m) (hι.2.1.of_le (by simp))
    hι.1 (fun y => (hι.preserves y).bijective_mfderiv) (isHoledDisc_seamedRight hM)
    (rimPoints_seamedRight_eq hM) hρ hfull hs hΓV (fun _ => L.succ_pos) hv hve hcov hαv hα
    (outCollar_zero_of_isAxialModel (isAxialModel_seamedRight hM) 1)
    (fun l => (hmark l).2) (fun l => (hmark l).1) (by norm_num [rightCentres])
    (l₁ := 0) (by norm_num [rightCentres]) happ hbranch hn hz
    (fun l hl => hzw l (image_subset_range _ _ hl)) h

end ShortProofs.TuraevViroExtended

end
