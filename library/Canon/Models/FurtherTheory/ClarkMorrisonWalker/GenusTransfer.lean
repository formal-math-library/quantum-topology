/-
Genus carried across the seams of a surface by fringe moves.
-/
import Canon.Lemmas.ClarkMorrisonWalker.Components
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.SeamMerge

/-!
# Genus across seams

A seam and a parallel copy of it can be merged on either side of the annulus between them, and this
adds a handle on the other side.  So fringe moves carry handles across seams, and of the genera of
the regions of a connected surface only the sum matters.

## Main definitions and results

* `FurtherTheory.Fringe.ofGenus`: a surface without dots given by the genera of its regions.
* `FurtherTheory.Fringe.related_across`: a handle carried across a seam.
* `FurtherTheory.Fringe.related_of_equiv`: surfaces with the same regions and seams.
-/

noncomputable section

open scoped Classical

open CategoryTheory Sum Function Relation ClarkMorrisonWalker LocalPicture DisorientedSurface

namespace FurtherTheory.Fringe

variable {S T : DisorientedSmoothing} [IsEmpty (EndMark S T)] {Z K : Type} [Finite Z] [Finite K]

/-- The surface without dots whose regions have the given genera. -/
def ofGenus (piece : BoundaryPiece S T Z → K) (g : K → ℕ) : DisorientedSurface S T :=
  ofClosedSeams piece (fun r => 2 - 2 * (g r : ℤ) - Nat.card {p // piece p = r}) (fun _ => 0)
    fun r => ⟨g r, rfl⟩

/-- Every surface without dots is given by the genera of its regions. -/
theorem exists_isHomeomorphic_ofGenus (Y : DisorientedSurface S T) (hd : ∀ r, Y.dots r = 0) :
    ∃ g, Y.IsHomeomorphic (ofGenus Y.regionOf g) := by
  choose g hg using Y.exists_genus_closedSeams
  exact ⟨g, Equiv.refl _, Equiv.refl _, fun m => isEmptyElim m,
    fun p => by rcases p with c | c | z <;> rfl, fun r => (hg r).symm, fun r => (hd r).symm⟩

/-- A number of points as a sum. -/
theorem natCard_eq_sum {P K : Type} [Fintype P] (f : P → K) (q : K) :
    (Nat.card {p // f p = q} : ℤ) = ∑ p, if f p = q then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

omit [IsEmpty (EndMark S T)] [Finite K] in
/-- The pieces of boundary, if a seam is doubled. -/
theorem natCard_double (piece : BoundaryPiece S T Z → K) (w : Z) (q : K) :
    (Nat.card {p : BoundaryPiece S T (Option Z) //
      piece (Sum.map id (Sum.map id (Prod.map (·.getD w) id)) p) = q} : ℤ) =
      Nat.card {p // piece p = q} + ((if piece (inr (inr (w, true))) = q then 1 else 0) +
        if piece (inr (inr (w, false))) = q then 1 else 0) := by
  let _ : Fintype Z := Fintype.ofFinite _
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype T.Circle := Fintype.ofFinite _
  have h : ∀ F : BoundaryPiece S T Z → ℤ, ∑ p : BoundaryPiece S T (Option Z),
      F (Sum.map id (Sum.map id (Prod.map (·.getD w) id)) p) =
        ∑ p, F p + (F (inr (inr (w, true))) + F (inr (inr (w, false)))) := fun F => by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
      Sum.map_inl, Sum.map_inr, Prod.map_apply, id_eq, Option.getD_none, Option.getD_some]
    ring
  rw [natCard_eq_sum, natCard_eq_sum]
  exact h fun p => if piece p = q then 1 else 0

/-- **A doubled seam made one**: this adds a handle on the side where the two do not meet. -/
theorem related_double (piece : BoundaryPiece S T Z → K) (g : K → ℕ) (w : Z) (b : Bool) :
    Related (DisorientedCobordism.mk (ofGenus
      (fun p : BoundaryPiece S T (Option Z) =>
        piece (Sum.map id (Sum.map id (Prod.map (·.getD w) id)) p)) g))
      (DisorientedCobordism.mk (ofGenus piece (g + Pi.single (piece (inr (inr (w, !b)))) 1))) := by
  let Y : DisorientedSurface S T := ofGenus (fun p : BoundaryPiece S T (Option Z) =>
    piece (Sum.map id (Sum.map id (Prod.map (·.getD w) id)) p)) g
  let M : DisorientedSurface S T := ofGenus piece (g + Pi.single (piece (inr (inr (w, !b)))) 1)
  let _ : Fintype Y.Region := Fintype.ofFinite _
  have he : ∀ q : K, 2 - 2 * (((g + Pi.single (piece (inr (inr (w, !b)))) 1 : K → ℕ) q : ℕ) : ℤ) -
      Nat.card {p // piece p = q} =
        2 - 2 * (g q : ℤ) - Nat.card {p : BoundaryPiece S T (Option Z) //
          piece (Sum.map id (Sum.map id (Prod.map (·.getD w) id)) p) = q} +
          (if piece (inr (inr (w, b))) = q then 1 else 0) -
            if piece (inr (inr (w, !b))) = q then 1 else 0 := fun q => by
    rw [natCard_double piece w q, Pi.add_apply, Pi.single_apply]
    cases b <;> simp only [Bool.not_true, Bool.not_false, eq_comm (a := q)] <;> split_ifs <;>
      push_cast <;> ring
  refine related_of_merge (Y := Y) (M := M) b (fun s => bif s then some w else none)
    (Option.some_ne_none w) rfl (·.getD w) some id id (fun _ => rfl) (fun _ => rfl) rfl rfl ?_
    (fun _ => .inl rfl) (fun p => by rcases p with c | c | z <;> rfl)
    (fun q => (he q).trans (congrArg (· + _ - _) (sum_ite_id Y.euler q)).symm)
    fun q => (sum_ite_id Y.dots q).symm
  rintro (_ | w')
  exacts [.inr ⟨rfl, rfl⟩, .inl rfl]

/-- **Genus across a seam**: a handle on one side of a seam is carried to the other. -/
theorem related_across (piece : BoundaryPiece S T Z → K) (g : K → ℕ) (w : Z) :
    Related
      (DisorientedCobordism.mk (ofGenus piece (g + Pi.single (piece (inr (inr (w, true)))) 1)))
      (DisorientedCobordism.mk (ofGenus piece (g + Pi.single (piece (inr (inr (w, false)))) 1))) :=
  .trans _ _ _ (.symm _ _ (related_double piece g w false)) (related_double piece g w true)

variable (Y : DisorientedSurface S T)

/-- A handle is carried through all of a connected surface. -/
theorem related_single [Subsingleton Y.Component] (g : Y.Region → ℕ) (r r' : Y.Region) :
    Related (DisorientedCobordism.mk (ofGenus Y.regionOf (g + Pi.single r 1)))
      (DisorientedCobordism.mk (ofGenus Y.regionOf (g + Pi.single r' 1))) := by
  have h : EqvGen Y.Adjacent r r' :=
    Quot.eqvGen_exact (Subsingleton.elim (Y.compOf r) (Y.compOf r'))
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel r r' h =>
    obtain ⟨z, rfl, rfl⟩ := h
    exact related_across Y.regionOf g z

/-- Handles are carried to one region of a connected surface. -/
theorem related_single_sum [Subsingleton Y.Component] [Fintype Y.Region] (r₀ : Y.Region)
    (f g : Y.Region → ℕ) :
    Related (DisorientedCobordism.mk (ofGenus Y.regionOf (f + g)))
      (DisorientedCobordism.mk (ofGenus Y.regionOf (f + Pi.single r₀ (∑ r, g r)))) := by
  induction hn : ∑ r, g r generalizing f g with
  | zero =>
    have : g = 0 := funext fun r => Finset.sum_eq_zero_iff.1 hn r (Finset.mem_univ r)
    rw [this, Pi.single_zero]
    exact .refl _
  | succ n ih =>
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn.trans_ne n.succ_ne_zero)
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + Pi.single r 1 :=
      ⟨fun x => g x - (Pi.single r 1 : Y.Region → ℕ) x, funext fun x => by
        by_cases hx : x = r
        · subst hx
          simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hr)]
        · simp [hx]⟩
    have hg : ∑ r, g r = n := by
      simpa [Finset.sum_add_distrib, Pi.single_apply] using hn
    have h₁ := related_single Y (f + g) r r₀
    have h₂ := ih (f + Pi.single r₀ 1) g hg
    rw [add_assoc] at h₁
    rw [add_right_comm, add_assoc, add_assoc f, ← Pi.single_add, add_comm 1 n] at h₂
    rw [add_assoc] at h₁
    exact .trans _ _ _ h₁ h₂

/-- Surfaces with the same regions and seams differ by the genera of their regions. -/
theorem exists_isHomeomorphic_of_equiv {Y Y' : DisorientedSurface S T} (hd : ∀ r, Y'.dots r = 0)
    (eZ : Y.Seam ≃ Y'.Seam) (eR : Y.Region ≃ Y'.Region)
    (hp : ∀ p, eR (Y.regionOf p) = Y'.regionOf (Sum.map id (Sum.map id (Prod.map eZ id)) p)) :
    ∃ g, (ofGenus Y.regionOf g).IsHomeomorphic Y' := by
  choose g hg using Y'.exists_genus_closedSeams
  let e : BoundaryPiece S T Y.Seam ≃ BoundaryPiece S T Y'.Seam :=
    (Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (eZ.prodCongr (Equiv.refl _)))
  refine ⟨fun r => g (eR r), eZ, eR, fun m => isEmptyElim m, hp, fun r => (hg _).trans ?_,
    fun r => hd _⟩
  refine congrArg (fun n : ℕ => 2 - 2 * (g (eR r) : ℤ) - n) (Nat.card_congr
    (e.subtypeEquiv fun p => ?_)).symm
  exact eR.injective.eq_iff.symm.trans (iff_of_eq (congrArg (· = eR r) (hp p)))

/-- **Surfaces with the same regions and seams**: connected ones are related by fringe moves if they
have the same Euler characteristic. -/
theorem related_of_equiv {Y Y' : DisorientedSurface S T} [Subsingleton Y.Component]
    (hd : ∀ r, Y.dots r = 0) (hd' : ∀ r, Y'.dots r = 0) (eZ : Y.Seam ≃ Y'.Seam)
    (eR : Y.Region ≃ Y'.Region)
    (hp : ∀ p, eR (Y.regionOf p) = Y'.regionOf (Sum.map id (Sum.map id (Prod.map eZ id)) p))
    (hχ : Y.eulerChar = Y'.eulerChar) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y') := by
  obtain ⟨g, hg⟩ := exists_isHomeomorphic_ofGenus Y hd
  obtain ⟨g', hg'⟩ := exists_isHomeomorphic_of_equiv hd' eZ eR hp
  rw [show DisorientedCobordism.mk Y = _ from Quotient.sound hg,
    show DisorientedCobordism.mk Y' = _ from Quotient.sound hg'.symm]
  have h := hg.eulerChar_eq.symm.trans (hχ.trans hg'.eulerChar_eq.symm)
  let _ : Fintype Y.Region := Fintype.ofFinite _
  have hs : ∑ r, g r = ∑ r, g' r := by
    have h' : ∑ r, (2 - 2 * (g r : ℤ) - Nat.card {p // Y.regionOf p = r}) =
        ∑ r, (2 - 2 * (g' r : ℤ) - Nat.card {p // Y.regionOf p = r}) := by
      rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype]
      exact sub_left_inj.1 h
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h'
    zify
    linarith
  rcases isEmpty_or_nonempty Y.Region with hK | ⟨⟨r₀⟩⟩
  · rw [Subsingleton.elim g g']
    exact .refl _
  have h₁ := related_single_sum Y r₀ 0 g
  have h₂ := related_single_sum Y r₀ 0 g'
  rw [zero_add] at h₁ h₂
  rw [hs] at h₁
  exact .trans _ _ _ h₁ (.symm _ _ h₂)

end FurtherTheory.Fringe
