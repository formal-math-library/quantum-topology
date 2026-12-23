/-
The data of the ribbon diagram of a resolved drawing.
-/
import Canon.Lemmas.SLnSkein.VertexMorphism
import Canon.Lemmas.RibbonGraph.Centred
import Canon.Lemmas.Skein.SLnCounit.Choice
import Canon.RibbonGraph.Family

/-!
# The data of a resolved drawing

A drawing with a choice and a size gives the data of a ribbon diagram over the square from the
empty boundary to the end points on the top: loops become annular ribbons, edges become ribbons
continued through the collars, and vertices become coupons coloured by the vertex morphisms of
the category of strands coloured by the vector representation.

## Main definitions

* `Skein.SLnCounit.topBoundary`: the end points on the top.
* `Skein.SLnCounit.vertexColour`: the colour of a coupon.
* `Skein.SLnCounit.resolvedShape`: the data.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N : Net n}

/-- The colour of all strands: the vector representation in the direction of the edge, so that an
end point at a tail carries the letter `true`. -/
def colour : VectorCat R n v :=
  ⟨.gen false⟩

/-- The end points on the top: in their slots on the centre line, directed upwards for heads. -/
def topBoundary (N : Net n) : Boundary (VectorCat R n v) where
  pts := range fun i => ((1 / 2, slot N.ends i), (1, 0), colour v, (N.freeEnd i).2)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, slot_mem _ i⟩
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [(strictMono_slot _).injective (congrArg Prod.snd h)]

omit [NeZero n] in
/-- The end points are centred. -/
theorem isCentred_topBoundary (N : Net n) :
    (topBoundary (R := R) v N).IsCentred := by
  rintro _ ⟨i, rfl⟩
  exact ⟨rfl, rfl⟩

variable (n) in
/-- A product of equal strands, bracketed as a list, compared with the word of equal colours. -/
def listPowIso (x : Bool) : ∀ k : ℕ,
    tensorList (List.replicate k (⟨.gen x⟩ : VectorCat R n v)) ≅
      (⟨genPow x k⟩ : VectorCat R n v)
  | 0 => Iso.refl _
  | 1 => (ρ_ (⟨.gen x⟩ : VectorCat R n v)).symm
  | k + 2 => whiskerLeftIso (⟨.gen x⟩ : VectorCat R n v) (listPowIso x (k + 1))

/-- The colour of a coupon with `n` legs on its bottom base: the sink divided by the product of
all the wall constants, so that its entries are the weights of a vertex at the right wall. -/
def vertexColour (x : Bool) : (⟨genPow x n⟩ : VectorCat R n v) ⟶ ⟨.unit⟩ :=
  (((∏ i : Fin n, wallConst v i)⁻¹ : Rˣ) : R) • VectorCat.vertexInHom v x

/-- A morphism after the comparison of equal objects is the same arrow. -/
theorem arrow_mk_eqToHom_comp {V : Type*} [Category V] {X Y Z : V} (e : X = Y) (g : Y ⟶ Z) :
    Arrow.mk (eqToHom e ≫ g) = Arrow.mk g := by
  subst e
  simp

/-- The ribbon graph of a resolved drawing. -/
def resolvedGraph (C : Choice N) : RibbonGraphB where
  ribbons := N.loops + N.edges
  coupons := N.vertices
  dir _ := true
  annular r := Fin.addCases (fun _ => true) (fun _ => false) r
  legs c top := if top then [] else
    List.ofFn fun k => (Fin.natAdd N.loops (C.legOrder c k).1.1, (C.legOrder c k).1.2)
  legs_nodup c top := by
    cases top
    · refine List.nodup_ofFn.2 fun k l h => (C.legOrder c).injective (Subtype.ext ?_)
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (Fin.natAdd_injective _ _ h1) h2
    · exact List.nodup_nil
  legs_disjoint c top c' top' hne := by
    cases top <;> cases top' <;> simp only [Bool.false_eq_true, if_false, if_true,
      List.disjoint_nil_left, List.disjoint_nil_right]
    intro b hb hb'
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hb
    obtain ⟨l, hl⟩ := (List.mem_ofFn' _ _).1 hb'
    have e : (C.legOrder c' l).1 = (C.legOrder c k).1 :=
      Prod.ext (Fin.natAdd_injective _ _ (Prod.mk.inj hl).1) (Prod.mk.inj hl).2
    have h1 : N.attach (C.legOrder c k).1 = .inr c := (C.legOrder c k).2
    have h2 : N.attach (C.legOrder c' l).1 = .inr c' := (C.legOrder c' l).2
    rw [e, h1] at h2
    exact hne (Prod.ext (Sum.inr.inj h2) rfl)
  annular_not_leg r e c top h := by
    cases top
    · intro hb
      obtain ⟨k, hk⟩ := (List.mem_ofFn' _ _).1 hb
      have hk' : Fin.natAdd N.loops (C.legOrder c k).1.1 = r := congrArg Prod.fst hk
      rw [← hk'] at h
      simp at h
    · simp

omit [NeZero n] in
/-- The colours at the bottom base of a coupon. -/
theorem baseColour_resolvedGraph (C : Choice N) (c : Fin N.vertices) :
    (resolvedGraph C).baseColour (fun _ => colour (R := R) v) c false =
      tensorList (List.replicate n (⟨.gen (!N.kind c)⟩ : VectorCat R n v)) := by
  refine congrArg tensorList (List.eq_replicate_iff.2 ⟨by simp [resolvedGraph], ?_⟩)
  intro X hX
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hX
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hb
  have hk : (C.legOrder c k).1.2 = N.kind c := N.side_eq _ _ (C.legOrder c k).2
  simp only [legColour, upward, resolvedGraph, hk]
  cases N.kind c <;> rfl

/-- The colouring: every strand by the vector representation, every coupon by the vertex. -/
def resolvedColouring (C : Choice N) : (resolvedGraph C).Colouring (VectorCat R n v) where
  ribbon _ := colour v
  coupon c := eqToHom (baseColour_resolvedGraph v C c) ≫ (listPowIso n v (!N.kind c) n).hom ≫
    vertexColour v (!N.kind c)

variable (D : Drawing N) (C : Choice N)

/-- The time at which the part of an edge at an end starts, measured into the edge. -/
def startTime (x : Fin N.edges × Bool) : ℝ :=
  match N.attach x with
  | .inl _ => collarTime (D.away x)
  | .inr _ => 0

/-- An edge with its ends replaced by the end pieces. -/
def resolvedEdge (η : ℝ) (j : Fin N.edges) (s : ℝ) : ℝ × ℝ × ℝ :=
  if s < 2 * η then endPiece D C η (j, false) s
  else if 1 - 2 * η < s then endPiece D C η (j, true) (1 - s) else D.edge j s

/-- The framing of an edge with its ends replaced. -/
def resolvedFraming (η : ℝ) (j : Fin N.edges) (s : ℝ) : ℝ × ℝ × ℝ :=
  if s < 2 * η then endPieceFraming D (j, false) s
  else if 1 - 2 * η < s then endPieceFraming D (j, true) (1 - s) else D.edgeFraming j s

/-- The parameter of the edge at the parameter `σ` of its ribbon. -/
def edgeTime (j : Fin N.edges) (σ : ℝ) : ℝ :=
  startTime D (j, false) + σ * (1 - startTime D (j, true) - startTime D (j, false))

/-- The point of a vertex. -/
def vertexPos (c : Fin N.vertices) : ℝ × ℝ × ℝ :=
  D.reading.pos (N.legEquiv c 0).1

/-- The framing at a vertex. -/
def vertexFrame (c : Fin N.vertices) : ℝ × ℝ × ℝ :=
  D.reading.frame (N.legEquiv c 0).1

/-- The square of a coupon. -/
def resolvedPlaque (η : ℝ) (c : Fin N.vertices) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  chartPoint (vertexPos D c) (C.up c) (vertexFrame D c)
    (η ^ 2 * (q.1 - 1 / 2), η ^ 2 * (q.2 - 2), 0)

/-- **The data of the resolved drawing.** -/
def resolvedShape (η : ℝ) : Shape (VectorCat R n v) :=
  Shape.mk (resolvedGraph C) (resolvedColouring v C)
    (Fin.addCases (fun i => D.loop i) (fun j σ => resolvedEdge D C η j (edgeTime D j σ)))
    (Fin.addCases (fun i => D.loopFraming i)
      (fun j σ => resolvedFraming D η j (edgeTime D j σ)))
    (resolvedPlaque D C η)

end Skein.SLnCounit

end
