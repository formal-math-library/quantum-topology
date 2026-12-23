/-
Two cuts of one tetrahedral graph with different values.
-/
import Canon.RelativeModular.Spherical.ModifiedSixJ
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalBasicData
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical
import Canon.Lemmas.RelativeModular.Pointed
import Canon.Lemmas.TensorCat.PointedFiber
import Canon.Lemmas.TensorCat.PointedSymmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Cut independence needs more than binary ambidexterity

The lines graded by `ℤ/4` with the pivotal character `n ↦ iⁿ` are relative spherical for the group
`ℤ/4 × ℤ`, the set `X` of all `(a, 0)` with `a ≠ 2`, and the modified dimension `1`, which consists
of the values of an ambidextrous trace at the identities. In this category the tetrahedral graph
with colour `2` on the two opposite edges between `0, 2` and between `1, 3`, and odd colours on the
other four, is a connected trivalent graph with two generic edges that lie on no common face. Cut at
these two edges it has the values `-i` and `i`.

So a function on the generic simple objects that is ambidextrous on products of two of them does
not by itself give an invariant of connected trivalent graphs with some generic edge.

## Main results

* `RelativeModular.StatementNotions.exists_cutValue_ne`: the category is relative spherical with an
  ambidextrous trace, every object is simple, the generic simples are not abundant, and the two cuts
  have the values `i` and `-i`.
-/

namespace RelativeModular.StatementNotions.CutGraph

open CategoryTheory CategoryTheory.Limits MonoidalCategory PivotalCategoryB StringDiagram
  TensorCat TetrahedralLabelling
open scoped Pointwise

noncomputable section

/-- The lines graded by `ℤ/4` over the complex numbers. -/
abbrev Line : Type := Pointed (trivialBicharacter (ZMod 4) ℂ)

/-- The imaginary unit as a unit. -/
def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The fourth power of the imaginary unit is one. -/
theorem iUnit_pow_four : iUnit ^ 4 = 1 := by
  ext; simp [iUnit, pow_succ]

/-- The character `n ↦ iⁿ`. -/
def char (n : ZMod 4) : ℂˣ := iUnit ^ n.val

/-- It is multiplicative. -/
theorem char_add (u v : ZMod 4) : char (u + v) = char u * char v := by
  rw [char, char, char, ← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ iUnit_pow_four]

/-- The pivotal structure of the character. -/
abbrev pivotal : PivotalCategoryB Line := Pointed.pivotalOfCharacter char char_add

attribute [local instance] pivotal

/-- The inclusion of the degrees of the lines in `ℤ/4 × ℤ`. -/
abbrev incl : ZMod 4 →+ ZMod 4 × ℤ := AddMonoidHom.inl _ _

/-- The classes of lines of one degree. -/
abbrev degree (g : ZMod 4 × ℤ) : ObjectProperty Line := fun x => incl x.deg = g

/-- The degrees that are not generic. -/
abbrev special : Set (ZMod 4 × ℤ) := {g | g.2 = 0 ∧ g.1 ≠ 2}

/-- The modified dimension. -/
abbrev dim : Line → ℂ := fun _ => 1

/-- The generic simple lines are those of degree `2`. -/
theorem isGenericSimple_iff (x : Line) : IsGenericSimple ℂ degree special x ↔ x.deg = 2 := by
  constructor
  · rintro ⟨-, g, hg, rfl⟩
    by_contra h
    exact hg ⟨rfl, h⟩
  · intro h
    exact ⟨Pointed.isSimple _, _, fun hg => hg.2 h, rfl⟩

/-- The set of special degrees is small and symmetric. -/
theorem isSmallSymmetric_special : IsSmallSymmetric special := by
  refine ⟨Set.ext fun g => ?_, fun s h => ?_⟩
  · simp only [Set.mem_neg, special, Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, neg_eq_zero]
    refine and_congr_right fun _ => not_congr ?_
    generalize g.1 = a
    revert a
    decide
  · obtain ⟨N, hN⟩ := (s.image Prod.snd).exists_notMem
    have hm : ((0, N) : ZMod 4 × ℤ) ∈ ⋃ g ∈ s, g +ᵥ special := h ▸ Set.mem_univ _
    simp only [Set.mem_iUnion, Set.mem_vadd_set] at hm
    obtain ⟨g, hg, y, hy, hgy⟩ := hm
    refine hN (Finset.mem_image.2 ⟨g, hg, ?_⟩)
    have := congrArg Prod.snd hgy
    simpa [hy.1] using this

/-- The two partial traces on scalars. -/
theorem scalar_partialTrace (x y : Line) (f : x ⊗ y ⟶ x ⊗ y) :
    Pointed.scalar (partialTracePlus pivotalNatIso f) = Pointed.scalar f * (char y.deg : ℂ) ∧
      Pointed.scalar (partialTraceMinus pivotalNatIso f) =
        Pointed.scalar f * (((char x.deg)⁻¹ : ℂˣ) : ℂ) := by
  rw [PivotalCategoryB.partialTracePlus_eq_ptrRight, PivotalCategoryB.partialTraceMinus_eq_ptrLeft]
  simp [PivotalCategoryB.ptrRight,
    PivotalCategoryB.ptrLeft, Pivotal.rightPartialTrace, Pivotal.leftPartialTrace,
    PivotalCategoryB.leftDualPairing_evaluation, PivotalCategoryB.leftDualPairing_coevaluation,
    mul_comm]

/-- The example is relative spherical. -/
theorem isRelativeSpherical : IsAmbidextrousSpherical ℂ degree special dim := by
  refine .of_ambidextrous (Pointed.isSimple _) isSmallSymmetric_special
    (Pointed.isGrading_degree (trivialBicharacter (ZMod 4) ℂ) incl) rfl
    (fun g _ => (Pointed.generic_semisimple_model (trivialBicharacter (ZMod 4) ℂ) incl g).1)
    (fun g _ => (Pointed.generic_semisimple_model (trivialBicharacter (ZMod 4) ℂ) incl g).2)
    (fun g hg => ?_) (fun _ _ => one_ne_zero) (fun _ _ => rfl) fun V W hV hW f a b ha hb => ?_
  · by_cases h2 : g.2 = 0
    · exact ⟨1, fun _ => ⟨g.1⟩, fun V hV _ => ⟨0, ⟨Pointed.isoOfUnit 1 (congrArg Prod.fst hV)⟩⟩⟩
    · exact ⟨0, Fin.elim0, fun V hV _ => absurd (congrArg Prod.snd hV).symm h2⟩
  · obtain ⟨h1, h2⟩ := scalar_partialTrace V W f
    rw [ha] at h1
    rw [hb] at h2
    rw [(isGenericSimple_iff W).1 hW] at h1
    rw [(isGenericSimple_iff V).1 hV] at h2
    have hc : (((char 2)⁻¹ : ℂˣ) : ℂ) = (char 2 : ℂ) := by
      rw [show char 2 = iUnit ^ 2 from rfl]
      simp [iUnit]
    rw [hc] at h2
    simpa using h1.trans h2.symm

/-- Every line is a sum of homogeneous lines. -/
theorem exists_decomposition (V : Line) :
    ∃ (n : ℕ) (g : Fin n → ZMod 4 × ℤ) (W : Fin n → Line) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, degree (g i) (W i) :=
  Pointed.exists_decomposition_model (trivialBicharacter (ZMod 4) ℂ) incl V

/-- A flow on the edges of the tetrahedron with values in `ℤ/4`. -/
def flow : Fin 4 → Fin 4 → ZMod 4 :=
  ![![0, 1, 2, 1], ![3, 0, 3, 2], ![2, 1, 0, 1], ![3, 2, 3, 0]]

/-- The tetrahedron of lines of the flow. -/
def labelling : TetrahedralLabelling Line where
  edgeEnd a b _ := (⟨if a < b then flow a b else flow b a⟩, decide (a < b))
  edgeEnd_symm a b h := by
    rcases lt_or_gt_of_ne h with h1 | h1 <;> simp [h1, not_lt.2 h1.le]

/-- The degrees at a vertex add up to zero. -/
theorem deg_ends (τ : alternatingGroup (Fin 4)) :
    (rowObj (endRow id (labelling.ends τ))).deg = 0 := by
  revert τ
  decide +kernel

/-- The vectors: scalar `i` at the vertex `3` and one at the others. -/
def vec (τ : alternatingGroup (Fin 4)) : labelling.multiplicitySpace τ :=
  Pointed.ofScalar (if τ.1 0 = 3 then Complex.I else 1) (by rw [deg_ends]; rfl)

/-- The graph cut at the edge between `2` and `0`. -/
def cutA : MarkedDrawing Line := labelling.tetrahedralGraph vec

/-- The same drawing cut at the edge between `1` and `3`. -/
def cutB : MarkedDrawing Line where
  before := [labelling.edgeEnd 2 0 (by decide), labelling.edgeEnd 2 3 (by decide)]
  edge := labelling.edgeEnd 1 3 (by decide)
  after := [labelling.edgeEnd 3 1 (by decide), labelling.edgeEnd 3 2 (by decide),
    labelling.edgeEnd 0 2 (by decide)]
  lower :=
    labelling.vertexAmong vec [] (frame 2) [] ≫
    labelling.vertexAmong vec (labelling.ends (frame 2)) (frame 1) [] ≫
    labelling.vertexAmong vec (labelling.ends (frame 2) ++ labelling.ends (frame 1)) (frame 0) [] ≫
    labelling.capAmong [labelling.edgeEnd 2 0 (by decide), labelling.edgeEnd 2 3 (by decide)]
      2 1 (by decide)
      [labelling.edgeEnd 1 3 (by decide), labelling.edgeEnd 1 0 (by decide),
        labelling.edgeEnd 0 1 (by decide), labelling.edgeEnd 0 3 (by decide),
        labelling.edgeEnd 0 2 (by decide)] ≫
    labelling.capAmong [labelling.edgeEnd 2 0 (by decide), labelling.edgeEnd 2 3 (by decide),
      labelling.edgeEnd 1 3 (by decide)] 1 0 (by decide)
      [labelling.edgeEnd 0 3 (by decide), labelling.edgeEnd 0 2 (by decide)] ≫
    labelling.vertexAmong vec [labelling.edgeEnd 2 0 (by decide), labelling.edgeEnd 2 3 (by decide),
      labelling.edgeEnd 1 3 (by decide), labelling.edgeEnd 0 3 (by decide)] (frame 3)
      [labelling.edgeEnd 0 2 (by decide)] ≫
    labelling.capAmong [labelling.edgeEnd 2 0 (by decide), labelling.edgeEnd 2 3 (by decide),
      labelling.edgeEnd 1 3 (by decide)] 0 3 (by decide)
      [labelling.edgeEnd 3 1 (by decide), labelling.edgeEnd 3 2 (by decide),
        labelling.edgeEnd 0 2 (by decide)]
  upper :=
    labelling.capAmong [labelling.edgeEnd 2 0 (by decide), labelling.edgeEnd 2 3 (by decide)]
      1 3 (by decide) [labelling.edgeEnd 3 2 (by decide), labelling.edgeEnd 0 2 (by decide)] ≫
    labelling.capAmong [labelling.edgeEnd 2 0 (by decide)] 2 3 (by decide)
      [labelling.edgeEnd 0 2 (by decide)] ≫
    labelling.capAmong [] 2 0 (by decide) []

/-- The scalar of a drawing of lines. -/
def value {a b : Drawings (graphCoupons Line)} (D : a ⟶ b) : ℂ :=
  Pointed.scalar ((denote (graphCoupons Line)).map D)

/-- The scalar is multiplicative. -/
theorem value_comp {a b c : Drawings (graphCoupons Line)} (D : a ⟶ b) (E : b ⟶ c) :
    value (D ≫ E) = value D * value E := by
  simp only [value, Functor.map_comp, Pointed.scalar_comp]

/-- The scalar of a composite from those of its parts. -/
theorem value_comp_eq {a b c : Drawings (graphCoupons Line)} {D : a ⟶ b} {E : b ⟶ c} {r s : ℂ}
    (hD : value D = r) (hE : value E = s) : value (D ≫ E) = r * s := by
  rw [value_comp, hD, hE]

/-- Two rows side by side are one row with the scalar one. -/
theorem scalar_rowAppend : ∀ a b : List Line,
    Pointed.scalar (rowAppend a b).hom = 1 ∧ Pointed.scalar (rowAppend a b).inv = 1
  | [], _ => by simp [rowAppend]
  | [_], [] => by simp [rowAppend]
  | [_], _ :: _ => ⟨rfl, rfl⟩
  | x :: y :: a, b => by simp [rowAppend, scalar_rowAppend (y :: a) b]

/-- The scalar of a layer is that of its piece. -/
theorem value_drawingLayer (p : List (Line × Bool))
    (x : DrawingPiece (L := Line) id _) (q a b : List (Line × Bool))
    (ha : p ++ (pieceDom (graphCoupons Line) x ++ q) = a)
    (hb : p ++ (pieceCod (graphCoupons Line) x ++ q) = b) :
    value (drawingLayer (graphCoupons Line) p x q a b ha hb) =
      Pointed.scalar (toPlanarPiece (graphCoupons Line) x).value := by
  rw [value]
  erw [value_map_toPath]
  simp only [layerValue]
  erw [Pointed.scalar_comp, Pointed.scalar_comp, Pointed.scalar_eqToHom, Pointed.scalar_eqToHom]
  simp [scalar_rowAppend]

/-- The scalar of a vertex. -/
theorem value_vertexAmong (p : List (Line × Bool)) (τ : alternatingGroup (Fin 4))
    (q : List (Line × Bool)) :
    value (labelling.vertexAmong vec p τ q) = if τ.1 0 = 3 then Complex.I else 1 := by
  refine (value_drawingLayer _ _ _ _ _ _ _).trans ?_
  change Pointed.scalar (vec τ) = _
  simp [vec]

/-- The scalar of a highest point: the character of the colour where the strand at the left end
runs up. -/
theorem value_capAmong (p : List (Line × Bool)) (a b : Fin 4) (h : a ≠ b)
    (q : List (Line × Bool)) :
    value (labelling.capAmong p a b h q) =
      if a < b then (char (flow a b) : ℂ) else 1 := by
  refine (value_drawingLayer _ _ _ _ _ _ _).trans ?_
  by_cases hab : a < b
  · rw [show labelling.edgeEnd a b h = ((⟨flow a b⟩ : Line), true) by simp [labelling, hab],
      if_pos hab]
    change Pointed.scalar ((pivotalIso (⟨flow a b⟩ : Line)).hom ▷ ((⟨flow a b⟩ : Line)ᘁ : Line) ≫
      ε_ ((⟨flow a b⟩ : Line)ᘁ : Line) (((⟨flow a b⟩ : Line)ᘁ : Line)ᘁ : Line)) = _
    simp
  · rw [show labelling.edgeEnd a b h = ((⟨flow b a⟩ : Line), false) by simp [labelling, hab],
      if_neg hab]
    change Pointed.scalar (ε_ (⟨flow b a⟩ : Line) ((⟨flow b a⟩ : Line)ᘁ : Line)) = _
    simp

/-- The scalar of the closed drawing. -/
theorem value_drawing : value (cutB.lower ≫ cutB.upper) = Complex.I := by
  have hv : ((frame 0).1 0 ≠ 3 ∧ (frame 1).1 0 ≠ 3 ∧ (frame 2).1 0 ≠ 3) ∧ (frame 3).1 0 = 3 := by
    decide
  have e1 : (char (flow 0 3) : ℂ) = Complex.I ∧ (char (flow 2 3) : ℂ) = Complex.I :=
    ⟨pow_one _, pow_one _⟩
  have e2 : (char (flow 1 3) : ℂ) = -1 := by
    rw [show char (flow 1 3) = iUnit ^ 2 from rfl]
    simp [iUnit]
  refine ((value_comp_eq (D := cutB.lower) (E := cutB.upper)
    (value_comp_eq (value_vertexAmong _ _ _) <| value_comp_eq (value_vertexAmong _ _ _) <|
      value_comp_eq (value_vertexAmong _ _ _) <| value_comp_eq (value_capAmong _ _ _ _ _) <|
      value_comp_eq (value_capAmong _ _ _ _ _) <| value_comp_eq (value_vertexAmong _ _ _) <|
      value_capAmong _ _ _ _ _)
    (value_comp_eq (value_capAmong _ _ _ _ _) <| value_comp_eq (value_capAmong _ _ _ _ _) <|
      value_capAmong _ _ _ _ _))).trans ?_
  simp [hv.1.1, hv.1.2.1, hv.1.2.2, hv.2, e1.1, e1.2, e2]

/-- A cut drawing of lines: the value of the closed drawing times the factors of the strands
closed on the two sides. -/
theorem cutValue_eq (P : MarkedDrawing Line) :
    P.cutValue ℂ dim = Pointed.scalar ((denote (graphCoupons Line)).map (P.lower ≫ P.upper)) *
      (((char (rowObj (endRow id P.before)).deg)⁻¹ : ℂˣ) : ℂ) *
        (char (rowObj (endRow id P.after)).deg : ℂ) := by
  rw [MarkedDrawing.cutValue, one_mul,
    (Pointed.isSimple _).endScalar_eq (Pointed.eq_scalar_smul_id P.cutEnd), MarkedDrawing.cutEnd,
    (scalar_partialTrace _ _ _).1, (scalar_partialTrace _ _ _).2]
  have h := congrArg Pointed.scalar P.rowIso.inv_hom_id
  simp only [Pointed.scalar_comp, Pointed.scalar_id, Functor.map_comp] at h ⊢
  linear_combination (Pointed.scalar ((denote (graphCoupons Line)).map P.lower) *
      Pointed.scalar ((denote (graphCoupons Line)).map P.upper) *
      (((char (rowObj (endRow id P.before)).deg)⁻¹ : ℂˣ) : ℂ) *
        (char (rowObj (endRow id P.after)).deg : ℂ)) * h

/-- The value of the cut at the edge between `1` and `3`. -/
theorem cutValue_cutB : cutB.cutValue ℂ dim = Complex.I := by
  rw [cutValue_eq, show (rowObj (endRow id cutB.before)).deg = 3 from rfl,
    show (rowObj (endRow id cutB.after)).deg = 3 from rfl, mul_assoc, Units.inv_mul, mul_one]
  exact value_drawing

/-- The value of the cut at the edge between `2` and `0`. -/
theorem cutValue_cutA : cutA.cutValue ℂ dim = -Complex.I := by
  have e2 : (char 2 : ℂ) = -1 := by
    rw [show char 2 = iUnit ^ 2 from rfl]
    simp [iUnit]
  rw [cutValue_eq, show (rowObj (endRow id cutA.before)).deg = 0 from rfl,
    show (rowObj (endRow id cutA.after)).deg = 2 from rfl,
    show cutA.lower ≫ cutA.upper = cutB.lower ≫ cutB.upper from rfl, e2,
    show char 0 = 1 from rfl]
  change value (cutB.lower ≫ cutB.upper) * _ * _ = _
  rw [value_drawing]
  simp

end

end RelativeModular.StatementNotions.CutGraph

namespace RelativeModular.StatementNotions

open CategoryTheory CategoryTheory.Limits MonoidalCategory PivotalCategoryB TensorCat CutGraph

attribute [local instance] CutGraph.pivotal

/-- A relative spherical category with an ambidextrous trace in which every object is simple and a
sum of homogeneous ones, the generic simples are not abundant, and the tetrahedral graph with some
generic edges has the values `i` and `-i` when it is cut at two of them. -/
theorem exists_cutValue_ne :
    IsRelativeSpherical ℂ degree special dim ∧
    (∃ t : ∀ V : Line, (V ⟶ V) →ₗ[ℂ] ℂ,
      FurtherTheory.IsAmbidextrousTrace ℂ (IsGenericSimple ℂ degree special) t ∧
        ∀ V, IsGenericSimple ℂ degree special V → t V (𝟙 V) = 1) ∧
    (∀ V : Line, ∃ (n : ℕ) (g : Fin n → ZMod 4 × ℤ) (W : Fin n → Line) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, degree (g i) (W i)) ∧
    (∀ V : Line, ModifiedTrace.IsSimple ℂ V) ∧
    (¬ ∀ (g : ZMod 4 × ℤ) (V : Line), IsGenericSimple ℂ degree special V →
      ∃ (e : ZMod 4 × ℤ) (U : Line), g + e ∉ special ∧ degree e U ∧
        IsGenericSimple ℂ degree special U ∧ ¬IsZero ((Uᘁ : Line) ⊗ V)) ∧
    ∃ (L : TetrahedralLabelling Line) (x : ∀ τ, L.multiplicitySpace τ) (P : MarkedDrawing Line),
      IsGenericSimple ℂ degree special P.edge.1 ∧
      IsGenericSimple ℂ degree special (L.tetrahedralGraph x).edge.1 ∧
      P.SameGraph (L.tetrahedralGraph x) ∧ P.cutValue ℂ dim = Complex.I ∧
        (L.tetrahedralGraph x).cutValue ℂ dim = -Complex.I := by
  refine ⟨isRelativeSpherical.1,
    isRelativeSpherical.isPairwiseAmbidextrous.exists_isAmbidextrousTrace, exists_decomposition,
    fun V => Pointed.isSimple V, fun h => ?_,
    labelling, vec, cutB, (isGenericSimple_iff _).2 rfl, (isGenericSimple_iff _).2 rfl,
    rfl, cutValue_cutB, cutValue_cutA⟩
  obtain ⟨e, U, he, hU, hUg, -⟩ := h (1, 0) ⟨2⟩ ((isGenericSimple_iff _).2 rfl)
  refine he ⟨?_, ?_⟩ <;> obtain rfl : incl U.deg = e := hU
  · rfl
  · rw [(isGenericSimple_iff _).1 hUg]
    decide

end RelativeModular.StatementNotions
