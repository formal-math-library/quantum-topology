import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.StripCode
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Generator
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Moves

/-!
# Pairs of tangles with a generating map

Two codes have a generator of Euler characteristic `χ` when the homogeneous maps of their brackets
of degree `χ` plus the change of the sum of the signs form, up to homotopy, a copy of the
integers. The property passes along moves of either code and along attaching one cancellable strip
to both, such as a crossing of two neighbouring strands (Bar-Natan, Lemmas 8.7 to 8.9).

## Main definitions

* `Canon.VirtualTangleDiagram.HasGenerator`: two codes have a generator of a characteristic.
* `Canon.VirtualTangleDiagram.IsCancellableStrip`: a strip cancelled on either side.

## Main results

* `Canon.VirtualTangleDiagram.HasGenerator.moveEquiv`
* `Canon.VirtualTangleDiagram.HasGenerator.stripStep`
* `Canon.VirtualTangleDiagram.isCancellableStrip_blockCrossing`
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory ArcCode

variable {n m : ℕ}

/-- The sum of the signs of a filled diagram is that of the pieces. -/
theorem signSum_orientedFill {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool}
    {t : Fin l → Bool} (D : ArcCode k l) (hD : D.IsDirected s t)
    (T : ∀ i, VirtualTangleDiagram (k i)) (hs : ∀ i, (T i).isInward = s i) :
    (D.orientedFill hD T hs).signSum = ∑ i, (T i).signSum := by
  have key : ∀ {b : ℕ} (E : VirtualTangleDiagram b),
      E.signSum = (E.numCrossings : ℤ) - 2 * E.numNegative := fun E => by
    have h : E.numPositive + E.numNegative = E.numCrossings := by
      simpa [numPositive, numNegative, Bool.not_eq_true] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin E.numCrossings)))
          fun c => E.isPositive c = true
    rw [signSum]
    omega
  rw [key, numNegative_fill (T := T) D hD hs]
  show ((∑ i, (T i).numCrossings : ℕ) : ℤ) - _ = _
  simp only [key, Nat.cast_sum, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The maps between the brackets whose degree is `χ` plus the change of the sum of the signs
form, up to homotopy, a copy of the integers. -/
def HasGenerator (D D' : VirtualTangleDiagram n) (χ : ℤ) : Prop :=
  ∃ (hD : D.IsPlanar) (hD' : D'.IsPlanar) (f : D.bracket ℤ hD ⟶ D'.bracket ℤ hD'),
    IsDegreeGenerator (χ + (D.signSum - D'.signSum)) f

/-- Moves of either code keep a generator of a characteristic. -/
theorem HasGenerator.moveEquiv {D D' E E' : VirtualTangleDiagram n} {χ : ℤ}
    (h : D.HasGenerator D' χ) (e : D.MoveEquiv E) (e' : D'.MoveEquiv E') :
    E.HasGenerator E' χ := by
  obtain ⟨hD, hD', f, hf⟩ := h
  have b := e.bracketEquivalentBySigns (k := ℤ)
  have b' := e'.bracketEquivalentBySigns (k := ℤ)
  obtain ⟨u, hu, hu'⟩ := b.2 hD (b.1.1 hD)
  obtain ⟨v, hv, hv'⟩ := b'.2 hD' (b'.1.1 hD')
  refine ⟨b.1.1 hD, b'.1.1 hD', u.inv ≫ f ≫ v.hom, ?_⟩
  have key := hf.of_homotopyEquiv u hu (by rwa [neg_sub]) v hv (by rwa [neg_sub])
  convert key using 1
  ring

/-- Renumbering either code keeps a generator of a characteristic. -/
theorem HasGenerator.of_isIso {D D' E E' : VirtualTangleDiagram n} {χ : ℤ}
    (h : D.HasGenerator D' χ) (e : E.IsIso D) (e' : E'.IsIso D') : E.HasGenerator E' χ :=
  h.moveEquiv (.rel _ _ (.inl e.symm)) (.rel _ _ (.inl e'.symm))

/-- A planar strip cancelled on either side by the complex of another. -/
def IsCancellableStrip (B : VirtualTangleDiagram (m + m)) : Prop :=
  ∃ (hB : B.IsPlanar) (C : CochainComplex (Mat_ (UndottedCob ℤ (m + m))) ℤ)
    (_ : Finite (Σ s, (C.X s).ι)),
    AreEquivalentInDegreeZero (straightComplex ℤ m) (stackComplex (B.bracket ℤ hB) C) ∧
      AreEquivalentInDegreeZero (straightComplex ℤ m) (stackComplex C (B.bracket ℤ hB))

/-- A crossing of two neighbouring strands is a cancellable strip. -/
theorem isCancellableStrip_blockCrossing {a : ℕ} (h : a + 2 ≤ m) (r : Fin 4) (p : Bool)
    {u : Fin (m + m) → Bool}
    (hb : (block h).IsDirected (fun _ => (stripCrossing r p).isInward) u) :
    ((block h).orientedFill hb (fun _ => stripCrossing r p) fun _ => rfl).IsCancellableStrip := by
  let A := (stripCrossing r p).bracket ℤ (isPlanar_stripCrossing r p)
  let A' := (stripCrossing r.rev (!p)).bracket ℤ (isPlanar_stripCrossing r.rev (!p))
  have e : AreEquivalentInDegreeZero (blockComplex h A)
      (((block h).orientedFill hb (fun _ => stripCrossing r p) fun _ => rfl).bracket ℤ
        ((block h).isPlanar_orientedFill hb _ _ fun _ => isPlanar_stripCrossing r p)) :=
    areEquivalentInDegreeZero_fill (R := ℤ) _ (fun _ => isPlanar_stripCrossing r p) (block h) hb
      fun _ => rfl
  refine ⟨(block h).isPlanar_orientedFill hb _ _ fun _ => isPlanar_stripCrossing r p,
    blockComplex h A', inferInstance, ?_, ?_⟩
  · exact (areEquivalentInDegreeZero_stack_blockCrossing h r p).trans
      (AreEquivalentInDegreeZero.tensorComplex (stack m) fun
        | 0 => e
        | 1 => .refl _)
  · have h' := areEquivalentInDegreeZero_stack_blockCrossing h r.rev (!p)
    simp only [Fin.rev_rev, Bool.not_not] at h'
    exact h'.trans (AreEquivalentInDegreeZero.tensorComplex (stack m) fun
      | 0 => .refl _
      | 1 => e)

/-- Attaching one cancellable strip to both codes keeps a generator of a characteristic. -/
theorem HasGenerator.stripStep {D D' E E' : VirtualTangleDiagram m}
    {B : VirtualTangleDiagram (m + m)} {χ : ℤ} (h : D.HasGenerator D' χ)
    (hB : B.IsCancellableStrip) (hE : E.IsStripStep D B) (hE' : E'.IsStripStep D' B) :
    E.HasGenerator E' χ := by
  obtain ⟨hD, hD', f, hf⟩ := h
  obtain ⟨hB, C, _, ⟨ε, hε, hε'⟩, ⟨η, -, -⟩⟩ := hB
  obtain ⟨hd, hiso⟩ := hE
  obtain ⟨hd', hiso'⟩ := hE'
  let F := (attach m).orientedFill hd (stripFamily D B) fun _ => rfl
  let F' := (attach m).orientedFill hd' (stripFamily D' B) fun _ => rfl
  have hT : ∀ i, (stripFamily D B i).IsPlanar := fun
    | 0 => hD
    | 1 => hB
  have hT' : ∀ i, (stripFamily D' B i).IsPlanar := fun
    | 0 => hD'
    | 1 => hB
  have a : AreEquivalentInDegreeZero (attachComplex (D.bracket ℤ hD) (B.bracket ℤ hB))
      (F.bracket ℤ ((attach m).isPlanar_orientedFill hd _ _ hT)) := by
    have key := areEquivalentInDegreeZero_fill (R := ℤ) (stripFamily D B) hT (attach m) hd
      fun _ => rfl
    rw [tensorComplex_attach_bracket] at key
    exact key
  have a' : AreEquivalentInDegreeZero (attachComplex (D'.bracket ℤ hD') (B.bracket ℤ hB))
      (F'.bracket ℤ ((attach m).isPlanar_orientedFill hd' _ _ hT')) := by
    have key := areEquivalentInDegreeZero_fill (R := ℤ) (stripFamily D' B) hT' (attach m) hd'
      fun _ => rfl
    rw [tensorComplex_attach_bracket] at key
    exact key
  obtain ⟨u, hu, hu'⟩ := a
  obtain ⟨v, hv, hv'⟩ := a'
  have key := (hf.attachMap ε hε hε' η).of_homotopyEquiv u hu (a := 0)
    (by rw [neg_zero]; exact hu') v hv (b := 0) (by rw [neg_zero]; exact hv')
  refine HasGenerator.of_isIso (D := F) (D' := F')
    ⟨(attach m).isPlanar_orientedFill hd _ _ hT, (attach m).isPlanar_orientedFill hd' _ _ hT',
      u.inv ≫ attachMap f (𝟙 (B.bracket ℤ hB)) ≫ v.hom, ?_⟩ hiso hiso'
  have hF : F.signSum = D.signSum + B.signSum :=
    (signSum_orientedFill (attach m) hd (stripFamily D B) _).trans (Fin.sum_univ_two _)
  have hF' : F'.signSum = D'.signSum + B.signSum :=
    (signSum_orientedFill (attach m) hd' (stripFamily D' B) _).trans (Fin.sum_univ_two _)
  convert key using 1
  omega

end Canon.VirtualTangleDiagram

end
