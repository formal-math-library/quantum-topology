/-
Questions about coloured pieces with a bijection of the colours, from questions without one.
-/
import Canon.Lemmas.LowDimensionalTopology.PieceMatchings.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceProblem

/-!
# Recolouring

A question about two pieces lists the colours of the second for those of the first.  Recolouring
the first piece along the list turns it into the piece problem, so refuters of the piece problem
give refuters of questions.

## Main definitions

* `LowDimensionalTopology.PieceInput.recolour`, `LowDimensionalTopology.RecolouredHomeo`.

## Main results

* `LowDimensionalTopology.exists_refuter_of_signed`: refuters of questions from refuters of pairs.
-/

open LowDimensionalTopology.ListedGroup

namespace LowDimensionalTopology

namespace PieceInput

/-- The piece with the colour `i` replaced by the `i`th entry of the list. -/
def recolour (x : PieceInput) (τ : List ℕ) : PieceInput :=
  (x.1, x.2.1, (List.range (x.1.1 + 1)).map fun a => τ.getD (x.2.2.getD a 0) 0)

/-- The colour of a label up to the bound after recolouring. -/
theorem getD_recolour (x : PieceInput) (τ : List ℕ) {a : ℕ} (ha : a ≤ x.1.1) :
    (x.recolour τ).2.2.getD a 0 = τ.getD (x.2.2.getD a 0) 0 := by
  simp [recolour, Nat.lt_succ_of_le ha]

/-- Recolouring is primitive recursive. -/
theorem primrec_recolour : Primrec₂ recolour :=
  (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_map
        (Primrec.list_range.comp
          (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
          ((Primrec.list_getD 0).comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            Primrec.snd)).to₂))).to₂

end PieceInput

/-- The question: the first piece recoloured has a signed homeomorphism onto the second. -/
def RecolouredHomeo (q : PieceQuestion PieceInput) : Prop :=
  SignedHomeo (q.1.1.recolour q.2.1) q.1.2 q.2.2

/-- The labels of a side are up to the bound. -/
theorem le_of_mem_side {x : PieceInput} {u : List ℕ} (hu : u ∈ sideList x.1)
    {a : ℕ} (ha : a ∈ u) : a ≤ x.1.1 := by
  obtain ⟨p, q, r, ⟨hp, hq, hr⟩, -, rfl⟩ := mem_sideList.1 hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

/-- **Recolouring keeps pieces.** -/
theorem IsPiece.recolour {x : PieceInput} (hx : IsPiece x) (τ : List ℕ) :
    IsPiece (x.recolour τ) where
  isTetrahedronList := hx.isTetrahedronList
  isHaken := hx.isHaken
  pi1Injective := hx.pi1Injective
  noSphere := hx.noSphere
  bounds := hx.bounds
  side_coeff := hx.side_coeff
  colour_side u hu a ha := by
    have h0 : u.getD 0 0 ∈ u := by
      rw [List.getD_eq_getElem _ _ (List.length_pos_of_mem ha)]
      exact List.getElem_mem _
    simp only [PieceInput.colourOf]
    rw [x.getD_recolour τ (le_of_mem_side hu ha), x.getD_recolour τ (le_of_mem_side hu h0),
      hx.colour_side u hu a ha]
    rfl

/-- **Refuters of recoloured questions from refuters of the piece problem.** -/
theorem exists_refuter_of_signed {κ : Type} [Primcodable κ]
    {refute : (PieceInput × PieceInput) × Bool → κ → Bool} (href : Primrec₂ refute)
    (hsound : ∀ x y e a, IsPiece x → IsPiece y → refute ((x, y), e) a = true →
      ¬ SignedHomeo x y e)
    (hcomplete : ∀ x y e, IsPiece x → IsPiece y → ¬ SignedHomeo x y e →
      ∃ a, refute ((x, y), e) a = true) :
    ∃ refute' : PieceQuestion PieceInput → κ → Bool, Primrec₂ refute' ∧
      (∀ x y τ e a, IsPiece x → IsPiece y → refute' ((x, y), τ, e) a = true →
        ¬ RecolouredHomeo ((x, y), τ, e)) ∧
      ∀ x y τ e, IsPiece x → IsPiece y → ¬ RecolouredHomeo ((x, y), τ, e) →
        ∃ a, refute' ((x, y), τ, e) a = true := by
  refine ⟨fun q a => refute ((q.1.1.recolour q.2.1, q.1.2), q.2.2) a, ?_,
    fun x y τ e a hx hy => hsound _ _ _ a (hx.recolour τ) hy,
    fun x y τ e hx hy => hcomplete _ _ _ (hx.recolour τ) hy⟩
  exact (href.comp
    (Primrec.pair
      (Primrec.pair
        (PieceInput.primrec_recolour.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    Primrec.snd).to₂

end LowDimensionalTopology
