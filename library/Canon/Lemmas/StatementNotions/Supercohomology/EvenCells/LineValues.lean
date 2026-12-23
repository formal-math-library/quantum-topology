import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Value
import Canon.Lemmas.StatementNotions.Supercohomology.OddArrows

/-!
# The phases of even cells, from the values of the central functor

The phases of even cells of a linear Gray category over super vector spaces are read in the words
with letters the small super vector spaces.  They are computed here in the Gray category itself,
with the values of the central functor on the two lines as names.

## Main definitions

* `StatementNotions.lineValues`: the values of the central functor on the lines, as names.

## Main statements

* `StatementNotions.cell_atVertex_lineValues`: the associators at a vertex are the phases, up to the
  products of the lines.
-/

open CategoryTheory Bicategory HigherFusion TensorCat

noncomputable section

namespace StatementNotions

open FurtherProofs Cells LineWords
open ComplementaryLemmas.SuperFusion (smallSuper)
open ShortProofs.HigherFusion.WittVertices

/-- The comparison of a product of three lines with the line of the sum. -/
theorem LineWords.sumCell_triple {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion ℂ C] [BraidedCategory C]
    (G : FurtherProofs.EmergentFermions.FermionLines (PositiveWord C)) {a b c q r : ZMod 2}
    (h : b + c = q) (h' : a + q = r) :
    sumCell G [a, b, c] = left (line G a) (mul G h) * mul G h' := by
  have h₁ : [b, c].sum = q := by simp [h]
  rw [sumCell_cons, sumCell_pair G h]
  exact congrArg (_ * ·) (mul_congr G rfl h₁ _ _)

/-- Sections extend along injective functions. -/
theorem exists_section {A B : Type*} {P : A → Type*} {f : B → A} (hf : Function.Injective f)
    (s : ∀ b, P (f b)) (d : ∀ a, P a) : ∃ s' : ∀ a, P a, ∀ b, s' (f b) = s b := by
  have h (a : A) : ∃ p : P a, ∀ b (h : f b = a), p = h ▸ s b := by
    by_cases ha : ∃ b, f b = a
    · obtain ⟨b, rfl⟩ := ha
      refine ⟨s b, fun b' h => ?_⟩
      obtain rfl := hf h
      rfl
    · exact ⟨d a, fun b h => (ha ⟨b, h⟩).elim⟩
  choose s' hs using h
  exact ⟨s', fun b => hs _ b rfl⟩

/-- The two lines are different small super vector spaces. -/
theorem small_line_injective :
    Function.Injective fun b => (smallSuper ℂ).embedding.obj (superLines.line b) := by
  intro a b h
  have := SuperVec.isFusion ℂ
  have := simple_unit_of_isSemisimple ℂ (C := (SuperVec ℂ).1)
  have := superLines.simple_line a
  by_contra hab
  let e := (smallSuper ℂ).embedding.preimageIso (eqToIso h)
  refine id_nonzero (superLines.line a) ?_
  rw [← e.hom_inv_id, superLines.eq_zero_of_ne hab e.hom, Limits.zero_comp]

/-- Multiples of an identity, for two names of the end of its 1-morphism. -/
theorem cell_smul_castEnd {B : LinearTwoCat.{0, 0} ℂ} {x y : B} (h : x = y) (r : ℂ) (z : x ⟶ x) :
    Cells.cell (r • 𝟙 ((LinearTwoCat.castEnd h).obj z)) = Cells.cell (r • 𝟙 z) := by
  subst h
  rfl

variable {ι : Type} {X : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1} {t : ι}

variable (X t) in
/-- The values of the central functor on the lines, as names. -/
def lineValues : VertexNames X t superLines.line :=
  ⟨fun s => (X.central.fn t).obj (superLines.line s), fun _ => Iso.refl _⟩

variable (X t) in
/-- The values on the lines are part of names for the values on all small super vector spaces. -/
theorem exists_lines_eq :
    ∃ N : VertexNames X t (smallObj ℂ), N.lines superLines.line = lineValues X t := by
  obtain ⟨s, hs⟩ := exists_section small_line_injective
    (P := fun a => Σ z : X.toGrayCat.EndUnit t, (X.central.fn t).obj (smallObj ℂ a) ≅ z)
    (fun b => ⟨(X.central.fn t).obj (superLines.line b), (X.central.fn t).mapIso
      ((smallSuper ℂ).embedding.asEquivalence.unitIso.app (superLines.line b)).symm⟩)
    fun a => ⟨(X.central.fn t).obj (smallObj ℂ a), Iso.refl _⟩
  refine ⟨⟨fun a => (s a).1, fun a => (s a).2⟩,
    VertexNames.ext_cell (fun b => congrArg Sigma.fst (hs b)) fun b => ?_⟩
  have h := hs b
  dsimp only [VertexNames.lines, VertexNames.along]
  rw [h]
  exact congrArg Cells.cell ((X.central.fn t).mapIso _).hom_inv_id

section Frame

variable (N : VertexNames X t (smallObj ℂ))

/-- The function of a frame on 2-morphisms. -/
def frameCells : Cells (positiveTwoCat (smallSuper ℂ).carrier ℂ) →* Cells (X.toGrayCat.hom t t) :=
  mapFun (N.frame.functor.fn 0 0)

variable {N} (hN : N.lines superLines.line = lineValues X t)
include hN

/-- The comparison of a frame with the central functors is the identity at lines. -/
theorem cell_compatIso_frame (s : ZMod 2) :
    Cells.cell (compatIso N.frame 0 (superLines.line s)).hom = 1 := by
  have h := ((letters ℂ).lines superLines.line).cell_map_iso N.frame s
  rw [N.lines_map_frame, hN] at h
  have h' : Cells.cell (((letters ℂ).lines superLines.line).iso s).hom = 1 :=
    WordCells.cell_iso_lineNames (ι := Fin 1) 0 s
  rw [h', map_one] at h
  refine Eq.trans ?_ h
  exact (mul_one _).symm.trans (congrArg (_ * ·) (cell_id _).symm)

/-- A frame sends a line to its value. -/
theorem endMap_line (s : ZMod 2) : (N.frame.functor.endMap 0).obj
    (((letters ℂ).lines superLines.line).name s) = (X.central.fn t).obj (superLines.line s) :=
  (congrArg (fun M => VertexNames.name M s) (N.lines_map_frame (ℓ := superLines.line))).trans
    (congrArg (fun M => VertexNames.name M s) hN)

/-- A frame sends products of lines to products of their values. -/
theorem frameCells_mul {a b c : ZMod 2} (h : a + b = c) :
    frameCells N (mul lineWords h) = Cells.cell (imageMul superLines (X.central.fn t) h) := by
  have e₁ : mul lineWords h = Cells.cell (mulIso (superWords ℂ).central 0 (superLines.line a)
      (superLines.line b)).hom * Cells.cell (((superWords ℂ).central.fn 0).map
        (superLines.mul h).hom) := by
    refine Eq.trans ?_ (cell_comp _ _)
    refine congrArg Cells.cell ?_
    exact (congrArg (· ≫ ((superWords ℂ).central.fn 0).map (superLines.mul h).hom)
      (Category.id_comp (Functor.LaxMonoidal.μ (positiveEmbedding (smallSuper ℂ)) _ _))).symm
  have e₂ := compatIso_natural N.frame 0 (superLines.mul h).hom
  have e₃ := compatIso_mul N.frame 0 (superLines.line a) (superLines.line b)
  rw [cell_compatIso_frame hN, mul_one] at e₂
  rw [cell_compatIso_frame hN, cell_compatIso_frame hN, map_one, map_one, one_mul, one_mul] at e₃
  refine (congrArg (mapFun (N.frame.functor.fn 0 0)) e₁).trans ((map_mul _ _ _).trans ?_)
  rw [e₂, ← mul_assoc, e₃]
  exact (cell_comp _ _).symm

/-- A frame preserves whiskering by lines. -/
theorem frameCells_left (s : ZMod 2) {f g : pt (smallSuper ℂ).carrier ⟶ pt _} (η : f ⟶ g) :
    frameCells N (left (line lineWords s) (Cells.cell η)) =
      left ((X.central.fn t).obj (superLines.line s)) (frameCells N (Cells.cell η)) := by
  have h := mapFun_left (N.frame.functor.fn 0 0) (((letters ℂ).lines superLines.line).name s) η
  refine h.trans ?_
  rw [← endMap_line hN]
  exact DFunLike.congr_fun (left_castEnd (N.frame.functor.obj_unit 0) _).symm _

/-- A frame preserves multiples of the identities of lines. -/
theorem frameCells_scalar (s : ZMod 2) (r : ℂ) : frameCells N (scalar lineWords s r) =
    Cells.cell (r • 𝟙 ((X.central.fn t).obj (superLines.line s))) := by
  let L := ((letters ℂ).lines superLines.line).name s
  have := ((N.frame.functor.fn 0 0).linear ((superWords ℂ).toGrayCat.unit 0)
    ((superWords ℂ).toGrayCat.unit 0)).2
  have h : ((N.frame.functor.fn 0 0).map _ _).map (r • 𝟙 L) =
      r • 𝟙 (((N.frame.functor.fn 0 0).map _ _).obj L) := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rw [← endMap_line hN]
  exact (congrArg Cells.cell h).trans (cell_smul_castEnd (N.frame.functor.obj_unit 0) r _).symm

end Frame

/-- **The associators at a vertex**, as multiples of the comparisons of products of lines. -/
theorem cell_atVertex_lineValues (c : EvenCells X superLines.line)
    (hX : ∀ t, (X.central.fn t).IsEquivalence) {a b d e : ι} {A : Cells (X.toGrayCat.hom t t)}
    (hA : A = Cells.cell ((c.atVertex (lineValues X t)).assoc a b d e).hom) {q r : ZMod 2}
    (h : c.parity a b e t + c.parity a b d e = q) (h' : c.parity b d e t + q = r)
    (h'' : c.parity a b d t + c.parity a d e t = r) :
    A * (left ((X.central.fn t).obj (superLines.line (c.parity b d e t)))
          (Cells.cell (imageMul superLines (X.central.fn t) h)) *
            Cells.cell (imageMul superLines (X.central.fn t) h')) =
      Cells.cell (imageMul superLines (X.central.fn t) h'') *
        Cells.cell (((c.cocycle hX).phase a b d e t : ℂ) •
          𝟙 ((X.central.fn t).obj (superLines.line r))) := by
  obtain ⟨N, hN⟩ := exists_lines_eq X t
  have hs := c.words_map_frame N (hX t)
  have hl : WordCells.IsLine (c.words N (hX t)) fun a b d => c.parity a b d t :=
    c.word_mul_words N (hX t)
  have hp : hl.phase = c.phaseAt hX t :=
    hl.phase_congr (c.isLine_words hX t) (c.words_eq _ _ _) rfl
  have h₁ := (hl.hasPhases.assoc a b d e).mul_sumCell
  rw [hN] at hs
  have h₂ := (c.words N (hX t)).cell_map_assoc (CentralCat.reindexHom (fun _ => 0) N.frame) a b d e
  rw [hs] at h₂
  have h₃ : A = frameCells N (Cells.cell ((c.words N (hX t)).assoc a b d e).hom) := by
    refine hA.trans (h₂.trans (Eq.trans (congrArg (_ * ·) ?_) (mul_one _)))
    exact (congrArg ((c.atVertex (lineValues X t)).lineCell a b d e)
      (cell_compatIso_frame hN ((c.words N (hX t)).parity a b d e))).trans (map_one _)
  have e₁ : sumCell lineWords [c.parity b d e t, c.parity a b e t,
      (c.words N (hX t)).parity a b d e] =
        left (line lineWords (c.parity b d e t)) (mul lineWords h) * mul lineWords h' := by
    rw [c.parity_words]
    exact sumCell_triple lineWords h h'
  have e₂ : sumCell lineWords [c.parity a b d t, c.parity a d e t] = mul lineWords h'' :=
    sumCell_pair lineWords h''
  have e₃ : [c.parity b d e t, c.parity a b e t, (c.words N (hX t)).parity a b d e].sum = r := by
    rw [c.parity_words]
    simp [h, h']
  have e₄ : hl.phase a b d e = (c.cocycle hX).phase a b d e t :=
    congrFun₂ (congrFun₂ hp a b) d e
  rw [e₁, e₂, e₃, e₄] at h₁
  rw [h₃, ← frameCells_mul hN, ← frameCells_mul hN, ← frameCells_mul hN, ← frameCells_scalar hN,
    ← map_mul, ← congrArg (frameCells N) h₁, map_mul, map_mul]
  exact congrArg (fun z => _ * (z * _)) (frameCells_left hN _ _).symm

end StatementNotions
