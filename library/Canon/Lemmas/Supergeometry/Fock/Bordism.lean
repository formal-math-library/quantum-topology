import Canon.Lemmas.Supergeometry.Fock.Cut

/-!
# The Fock spaces of bordisms of finite sets

## Main definitions

* `Fock.Points`: finite sets of points with signs and an involution.
* `Fock.Bordism P Q`: finite sets of pieces with ends, from the points `P` to the points `Q`.
* `Fock.Bordism.IsGluing`, with the product `Fock.Bordism.IsGluing.glue` of Fock spaces.
-/

open Module Function

noncomputable section

universe u

namespace Fock

open Pieces

attribute [local instance] sumNeg emptyNeg

theorem bijective_ends (P Q R : Type*) : Bijective (Sum.elim
    (Sum.elim (fun p : P => .inr (.inl p)) fun p : R => .inl (.inr p))
    (Sum.elim (fun p : Q => .inl (.inl p)) fun p : Q => (.inr (.inr p) : (Q ⊕ R) ⊕ (P ⊕ Q)))) := by
  constructor
  · rintro ((p | p) | p | p) ((q | q) | q | q) e <;> simp_all
  · rintro ((p | p) | p | p)
    exacts [⟨.inr (.inl p), rfl⟩, ⟨.inl (.inr p), rfl⟩, ⟨.inl (.inl p), rfl⟩, ⟨.inr (.inr p), rfl⟩]

/-- A finite set of points with signs and an involution. -/
structure Points where
  /-- The points. -/
  Point : Type u
  [negPoint : InvolutiveNeg Point]
  [finitePoint : Finite Point]
  /-- The signs of the points. -/
  sign : Point → ℝ

instance (P : Points.{u}) : InvolutiveNeg P.Point := P.negPoint
instance (P : Points.{u}) : Finite P.Point := P.finitePoint

/-- A finite set of pieces with ends, some of which are the source and the others the target. -/
structure Bordism (P Q : Points.{u}) where
  /-- The pieces. -/
  Piece : Type u
  [negPiece : InvolutiveNeg Piece]
  [finitePiece : Finite Piece]
  /-- The piece at a point of the source. -/
  source : P.Point → Piece
  /-- The piece at a point of the target. -/
  target : Q.Point → Piece
  isEnds : IsEnds (Sum.elim source target) (Sum.elim (fun p => -P.sign p) Q.sign)

namespace Bordism

variable {P P' P'' Q Q' Q'' R R' R'' S : Points.{u}}

instance (B : Bordism P Q) : InvolutiveNeg B.Piece := B.negPiece
instance (B : Bordism P Q) : Finite B.Piece := B.finitePiece

/-- The pieces of a bordism. -/
def pieces (B : Bordism P Q) : Pieces.{u} where
  Piece := B.Piece
  End := P.Point ⊕ Q.Point
  piece := Sum.elim B.source B.target
  sign := Sum.elim (fun p => -P.sign p) Q.sign
  isEnds := B.isEnds

/-- The Fock space of a bordism. -/
abbrev Space (B : Bordism P Q) : Type u := B.pieces.Space

/-- The action of a point of the source on the Fock space. -/
def actSource (B : Bordism P Q) (p : P.Point) : B.Space →ₗ[ℝ] B.Space :=
  B.pieces.isEnds.act (.of (Sum.inl p : P.Point ⊕ Q.Point))

/-- The action of a point of the target on the Fock space. -/
def actTarget (B : Bordism P Q) (p : Q.Point) : B.Space →ₗ[ℝ] B.Space :=
  B.pieces.isEnds.act (.of (Sum.inr p : P.Point ⊕ Q.Point))

/-- The maps `l` and `r` of the pieces glue the bordism `B` from `B₂` and `B₁`. -/
structure IsGluing (B₂ : Bordism Q R) (B₁ : Bordism P Q) (B : Bordism P R) (l : B₂.Piece → B.Piece)
    (r : B₁.Piece → B.Piece) : Prop where
  left_neg : ∀ x, l (-x) = -l x
  right_neg : ∀ x, r (-x) = -r x
  left_target : ∀ p, l (B₂.target p) = B.target p
  right_source : ∀ p, r (B₁.source p) = B.source p
  left_source : ∀ p, l (B₂.source p) = r (B₁.target p)
  surjective : Surjective (Sum.elim l r)
  exists_eq : ∀ (g : B₂.Piece → ℝ) (g' : B₁.Piece → ℝ),
    (∀ p, g (B₂.source p) = g' (B₁.target p)) →
      ∃ u : B.Piece → ℝ, (∀ x, g x = u (l x)) ∧ ∀ x, g' x = u (r x)

namespace IsGluing

variable {B₂ : Bordism Q R} {B₁ : Bordism P Q} {B : Bordism P R} {l : B₂.Piece → B.Piece}
  {r : B₁.Piece → B.Piece}

/-- The pieces of a bordism that is glued from two others. -/
def cut (h : IsGluing B₂ B₁ B l r) : Cut (B₂.pieces.sum B₁.pieces) B.pieces where
  Joint := Q.Point
  fst q := .inl (.inl q)
  snd q := .inr (.inr q)
  outer := Sum.elim (fun p => .inr (.inl p)) fun p => .inl (.inr p)
  proj := Sum.elim l r
  isCut := by
    refine ⟨(B₂.pieces.sum B₁.pieces).isEnds, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, fun p => ?_,
      h.surjective, ?_, h.left_source, fun g hg => ?_⟩
    · rintro (p | p) <;> rfl
    · rintro (x | x)
      exacts [h.left_neg x, h.right_neg x]
    · exact bijective_ends _ _ _
    · exact (neg_neg _).symm
    · rintro (p | p)
      exacts [h.right_source p, h.left_target p]
    · obtain ⟨u, hu, hu'⟩ := h.exists_eq (fun x => g (.inl x)) (fun x => g (.inr x)) hg
      refine ⟨u, ?_⟩
      rintro (x | x)
      exacts [hu x, hu' x]
  sign_outer := by
    rintro (p | p) <;> rfl

/-- The product of Fock spaces that belongs to gluing. -/
def glue (h : IsGluing B₂ B₁ B l r) : B₂.Space →ₗ[ℝ] B₁.Space →ₗ[ℝ] B.Space :=
  mul.compr₂ h.cut.glue

theorem glue_apply (h : IsGluing B₂ B₁ B l r) (z : B₂.Space) (w : B₁.Space) :
    h.glue z w = h.cut.glue (mul z w) :=
  rfl

theorem parity_glue (h : IsGluing B₂ B₁ B l r) (z : B₂.Space) (w : B₁.Space) :
    B.pieces.parity (h.glue z w) = h.glue (B₂.pieces.parity z) (B₁.pieces.parity w) := by
  rw [glue_apply, Cut.parity_glue, parity_mul, glue_apply]

end IsGluing

/-- A map of bordisms. -/
structure Map (B' : Bordism P' Q') (B : Bordism P Q) where
  /-- The map of the source. -/
  onSource : P'.Point → P.Point
  /-- The map of the target. -/
  onTarget : Q'.Point → Q.Point
  /-- The map of the pieces. -/
  onPiece : B'.Piece → B.Piece
  source_neg : ∀ p, onSource (-p) = -onSource p
  target_neg : ∀ p, onTarget (-p) = -onTarget p
  piece_neg : ∀ x, onPiece (-x) = -onPiece x
  piece_source : ∀ p, B.source (onSource p) = onPiece (B'.source p)
  piece_target : ∀ p, B.target (onTarget p) = onPiece (B'.target p)
  sign_source : ∀ p, P.sign (onSource p) = P'.sign p
  sign_target : ∀ p, Q.sign (onTarget p) = Q'.sign p

/-- A map of bordisms is an isomorphism. -/
structure Map.IsIso {B' : Bordism P' Q'} {B : Bordism P Q} (φ : Map B' B) : Prop where
  source : Bijective φ.onSource
  target : Bijective φ.onTarget
  piece : Bijective φ.onPiece

/-- The isomorphism of the pieces. -/
def Map.IsIso.iso {B' : Bordism P' Q'} {B : Bordism P Q} {φ : Map B' B} (h : φ.IsIso) :
    Iso B'.pieces B.pieces where
  onPiece := φ.onPiece
  onEnd := Sum.map φ.onSource φ.onTarget
  piece_neg := φ.piece_neg
  end_neg := by
    rintro (p | p)
    exacts [congrArg Sum.inl (φ.source_neg p), congrArg Sum.inr (φ.target_neg p)]
  bijective_piece := h.piece
  bijective_end := h.source.sumMap h.target
  piece_end := by
    rintro (p | p)
    exacts [φ.piece_source p, φ.piece_target p]
  sign_end := by
    rintro (p | p)
    exacts [congrArg Neg.neg (φ.sign_source p), φ.sign_target p]

/-- Two maps make a bordism the disjoint union of two others. -/
structure Map.IsUnion {B : Bordism P Q} {B' : Bordism P' Q'} {B'' : Bordism P'' Q''}
    (φ : Map B B'') (φ' : Map B' B'') : Prop where
  source : Bijective (Sum.elim φ.onSource φ'.onSource)
  target : Bijective (Sum.elim φ.onTarget φ'.onTarget)
  piece : Bijective (Sum.elim φ.onPiece φ'.onPiece)

/-- The isomorphism of the pieces. -/
def Map.IsUnion.iso {B : Bordism P Q} {B' : Bordism P' Q'} {B'' : Bordism P'' Q''}
    {φ : Map B B''} {φ' : Map B' B''} (h : φ.IsUnion φ') :
    Iso (B.pieces.sum B'.pieces) B''.pieces where
  onPiece := Sum.elim φ.onPiece φ'.onPiece
  onEnd := Sum.elim (Sum.map φ.onSource φ.onTarget) (Sum.map φ'.onSource φ'.onTarget)
  piece_neg := by
    rintro (x | x)
    exacts [φ.piece_neg x, φ'.piece_neg x]
  end_neg := by
    rintro ((p | p) | p | p)
    exacts [congrArg Sum.inl (φ.source_neg p), congrArg Sum.inr (φ.target_neg p),
      congrArg Sum.inl (φ'.source_neg p), congrArg Sum.inr (φ'.target_neg p)]
  bijective_piece := h.piece
  bijective_end := by
    refine (congrArg Bijective (funext ?_)).mp ((h.source.sumMap h.target).comp
      (Equiv.sumSumSumComm P.Point Q.Point P'.Point Q'.Point).bijective)
    rintro ((p | p) | p | p) <;> rfl
  piece_end := by
    rintro ((p | p) | p | p)
    exacts [φ.piece_source p, φ.piece_target p, φ'.piece_source p, φ'.piece_target p]
  sign_end := by
    rintro ((p | p) | p | p)
    exacts [congrArg Neg.neg (φ.sign_source p), φ.sign_target p,
      congrArg Neg.neg (φ'.sign_source p), φ'.sign_target p]

/-- The product of Fock spaces that belongs to a disjoint union. -/
abbrev Map.IsUnion.union {B : Bordism P Q} {B' : Bordism P' Q'} {B'' : Bordism P'' Q''}
    {φ : Map B B''} {φ' : Map B' B''} (h : φ.IsUnion φ') :
    B.Space →ₗ[ℝ] B'.Space →ₗ[ℝ] B''.Space :=
  h.iso.union

namespace IsGluing

/-- Isomorphisms commute with gluing. -/
theorem map_glue {B₂ : Bordism Q R} {B₁ : Bordism P Q} {B : Bordism P R} {l : B₂.Piece → B.Piece}
    {r : B₁.Piece → B.Piece} {B₂' : Bordism Q' R'} {B₁' : Bordism P' Q'} {B' : Bordism P' R'}
    {l' : B₂'.Piece → B'.Piece} {r' : B₁'.Piece → B'.Piece} (h : IsGluing B₂ B₁ B l r)
    (h' : IsGluing B₂' B₁' B' l' r') {φ₂ : Map B₂ B₂'} {φ₁ : Map B₁ B₁'} {φ : Map B B'}
    (i₂ : φ₂.IsIso) (i₁ : φ₁.IsIso) (i : φ.IsIso) (hl : ∀ x, l' (φ₂.onPiece x) = φ.onPiece (l x))
    (hr : ∀ x, r' (φ₁.onPiece x) = φ.onPiece (r x)) (hq : ∀ q, φ₂.onSource q = φ₁.onTarget q)
    (z : B₂.Space) (w : B₁.Space) :
    i.iso.map (h.glue z w) = h'.glue (i₂.iso.map z) (i₁.iso.map w) := by
  refine (Cut.glue_map (c := h.cut) (c' := h'.cut) (e := i₂.iso.sum i₁.iso) ?_ (fun q =>
    ⟨φ₂.onSource q, rfl, congrArg (fun q => Sum.inr (Sum.inr q)) (hq q).symm⟩) _).symm.trans
      (congrArg h'.cut.glue (Iso.sum_map_mul _ _ z w))
  rintro (x | x)
  exacts [hl x, hr x]

/-- Gluing is associative. -/
theorem glue_assoc {B₃ : Bordism R S} {B₂ : Bordism Q R} {B₁ : Bordism P Q} {B₁₂ : Bordism P R}
    {B₂₃ : Bordism Q S} {B : Bordism P S} {la : B₂.Piece → B₁₂.Piece} {ra : B₁.Piece → B₁₂.Piece}
    {lb : B₃.Piece → B.Piece} {rb : B₁₂.Piece → B.Piece} {lc : B₃.Piece → B₂₃.Piece}
    {rc : B₂.Piece → B₂₃.Piece} {ld : B₂₃.Piece → B.Piece} {rd : B₁.Piece → B.Piece}
    (a : IsGluing B₂ B₁ B₁₂ la ra) (b : IsGluing B₃ B₁₂ B lb rb) (c : IsGluing B₃ B₂ B₂₃ lc rc)
    (d : IsGluing B₂₃ B₁ B ld rd) (h₁ : ∀ x, rb (ra x) = rd x) (h₂ : ∀ x, rb (la x) = ld (rc x))
    (h₃ : ∀ x, lb x = ld (lc x)) (x : B₁.Space) (y : B₂.Space) (z : B₃.Space) :
    b.glue z (a.glue y x) = d.glue (c.glue z y) x := by
  let K := ((Cut.refl B₃.pieces).sum a.cut).trans b.cut
  let K' := (c.cut.sum (Cut.refl B₁.pieces)).trans d.cut
  have e₁ : b.glue z (a.glue y x) = K.glue (mul z (mul y x)) := by
    rw [Cut.glue_trans, Cut.glue_sum, Cut.glue_refl]
    rfl
  have e₂ : d.glue (c.glue z y) x = K'.glue (mul (mul z y) x) := by
    rw [Cut.glue_trans, Cut.glue_sum, Cut.glue_refl]
    rfl
  rw [e₁, e₂, ← Iso.sumAssoc_map]
  refine (Cut.glue_map (f := .refl B.pieces) ?_ ?_ _).trans (Iso.map_eq_self (fun _ => rfl) _)
  · rintro ((x | x) | x)
    exacts [h₃ x, h₂ x, h₁ x]
  · rintro ((p | p) | p)
    exacts [⟨.inr p, rfl, rfl⟩, p.elim, ⟨.inl (.inr p), rfl, rfl⟩]

/-- The unit for gluing on the right. -/
theorem glue_one {I : Bordism P P} {B : Bordism P Q} {l : B.Piece → B.Piece} {r : I.Piece → B.Piece}
    (h : IsGluing B I B l r) (hl : ∀ x, l x = x) (z : B.Space) :
    h.glue z (I.pieces.toSpace 1) = z := by
  obtain ⟨z, rfl⟩ := B.pieces.toSpace_surjective z
  have hσ : h.cut.isCut.IsSection (Chain.map inl inl_neg) := by
    refine ⟨Chain.hom_ext fun x => ?_, fun x => ?_⟩
    · rw [LinearMap.comp_apply, Chain.map_of, Chain.map_of]
      exact congrArg Chain.of (hl x)
    · rw [Chain.map_of]
      exact Submodule.subset_span ⟨inl x, hl x, rfl⟩
  rw [glue_apply, mul_mk, map_one, mul_one]
  exact hσ.glue_map z

/-- The unit for gluing on the left. -/
theorem one_glue {I : Bordism Q Q} {B : Bordism P Q} {l : I.Piece → B.Piece} {r : B.Piece → B.Piece}
    (h : IsGluing I B B l r) (hr : ∀ x, r x = x) (z : B.Space) :
    h.glue (I.pieces.toSpace 1) z = z := by
  obtain ⟨z, rfl⟩ := B.pieces.toSpace_surjective z
  have hσ : h.cut.isCut.IsSection (Chain.map inr inr_neg) := by
    refine ⟨Chain.hom_ext fun x => ?_, fun x => ?_⟩
    · rw [LinearMap.comp_apply, Chain.map_of, Chain.map_of]
      exact congrArg Chain.of (hr x)
    · rw [Chain.map_of]
      exact Submodule.subset_span ⟨inr x, hr x, rfl⟩
  rw [glue_apply, mul_mk, map_one, one_mul]
  exact hσ.glue_map z

variable {B₂ : Bordism Q R} {B₁ : Bordism P Q} {B : Bordism P R} {l : B₂.Piece → B.Piece}
  {r : B₁.Piece → B.Piece}

theorem glue_actTarget (h : IsGluing B₂ B₁ B l r) (p : R.Point) (x : B₂.Space) (y : B₁.Space) :
    h.glue (B₂.actTarget p x) y = B.actTarget p (h.glue x y) := by
  have h₁ : mul (B₂.actTarget p x) y = _ :=
    (act_inl_mul (A := B₂.pieces) (B := B₁.pieces) (Sum.inr p : Q.Point ⊕ R.Point) x y).symm
  rw [glue_apply, h₁]
  exact h.cut.isCut.glue_act_outer B.pieces.isEnds h.cut.sign_outer
    (Sum.inr p : P.Point ⊕ R.Point) _

theorem glue_actSource (h : IsGluing B₂ B₁ B l r) (p : P.Point) (x : B₂.Space) (y : B₁.Space) :
    h.glue (B₂.pieces.parity x) (B₁.actSource p y) = B.actSource p (h.glue x y) := by
  have h₁ : mul (B₂.pieces.parity x) (B₁.actSource p y) = _ :=
    (act_inr_mul (A := B₂.pieces) (B := B₁.pieces) (Sum.inl p : P.Point ⊕ Q.Point) x y).symm
  rw [glue_apply, h₁]
  exact h.cut.isCut.glue_act_outer B.pieces.isEnds h.cut.sign_outer
    (Sum.inl p : P.Point ⊕ R.Point) _

theorem glue_act (h : IsGluing B₂ B₁ B l r) (p : Q.Point) (x : B₂.Space) (y : B₁.Space) :
    h.glue (B₂.actSource p x) y = h.glue (B₂.pieces.parity x) (B₁.actTarget p y) := by
  have h₁ : mul (B₂.actSource p x) y = _ :=
    (act_inl_mul (A := B₂.pieces) (B := B₁.pieces) (Sum.inl p : Q.Point ⊕ R.Point) x y).symm
  have h₂ : mul (B₂.pieces.parity x) (B₁.actTarget p y) = _ :=
    (act_inr_mul (A := B₂.pieces) (B := B₁.pieces) (Sum.inr p : P.Point ⊕ Q.Point) x y).symm
  rw [glue_apply, glue_apply, h₁, h₂]
  exact h.cut.isCut.glue_act_fst p _

/-- Linear maps on the Fock space of a bordism that is glued from two others are the bilinear maps
for which the points where they are glued act on both factors in the same way. -/
theorem existsUnique_of_act (h : IsGluing B₂ B₁ B l r) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : B₂.Space →ₗ[ℝ] B₁.Space →ₗ[ℝ] W)
    (hb : ∀ p x y, b (B₂.actSource p x) y = b (B₂.pieces.parity x) (B₁.actTarget p y)) :
    ∃! L : B.Space →ₗ[ℝ] W, ∀ x y, L (h.glue x y) = b x y := by
  obtain ⟨F, hF, -⟩ := (isSum B₂.pieces B₁.pieces).existsUnique_mul b
  have hF' (p : Q.Point) (z) : F ((B₂.pieces.sum B₁.pieces).isEnds.act (.of (h.cut.fst p)) z) =
      F ((B₂.pieces.sum B₁.pieces).isEnds.act (.of (h.cut.snd p)) z) := by
    refine LinearMap.congr_fun ((isSum B₂.pieces B₁.pieces).hom_ext
      (f := F ∘ₗ (B₂.pieces.sum B₁.pieces).isEnds.act (.of (h.cut.fst p)))
      (g := F ∘ₗ (B₂.pieces.sum B₁.pieces).isEnds.act (.of (h.cut.snd p))) fun x y => ?_) z
    have h₁ := act_inl_mul (A := B₂.pieces) (B := B₁.pieces) (Sum.inl p : Q.Point ⊕ R.Point) x y
    have h₂ := act_inr_mul (A := B₂.pieces) (B := B₁.pieces) (Sum.inr p : P.Point ⊕ Q.Point) x y
    exact (congrArg F h₁).trans ((hF _ _).trans ((hb p x y).trans ((congrArg F h₂).trans
      (hF _ _)).symm))
  obtain ⟨L, hL, hL'⟩ := h.cut.isCut.existsUnique_glue (F := F) hF'
  refine ⟨L, fun x y => (hL _).trans (hF x y), fun L' h' => hL' L' fun z => ?_⟩
  exact LinearMap.congr_fun ((isSum B₂.pieces B₁.pieces).hom_ext (f := L' ∘ₗ h.cut.glue) (g := F)
    fun x y => (h' x y).trans (hF x y).symm) z

/-- The Fock space of a bordism that is glued from two others is their tensor product over the Fock
space of the identity. -/
theorem existsUnique_glue {I : Bordism Q Q} {l₂ : B₂.Piece → B₂.Piece} {r₂ : I.Piece → B₂.Piece}
    {l₁ : I.Piece → B₁.Piece} {r₁ : B₁.Piece → B₁.Piece} (h : IsGluing B₂ B₁ B l r)
    (h₂ : IsGluing B₂ I B₂ l₂ r₂) (h₁ : IsGluing I B₁ B₁ l₁ r₁) (hl : ∀ x, l₂ x = x)
    (hr : ∀ x, r₁ x = x) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : B₂.Space →ₗ[ℝ] B₁.Space →ₗ[ℝ] W)
    (hb : ∀ x a y, b (h₂.glue x a) y = b x (h₁.glue a y)) :
    ∃! L : B.Space →ₗ[ℝ] W, ∀ x y, L (h.glue x y) = b x y := by
  refine h.existsUnique_of_act b fun p x y => ?_
  have h₃ := hb (B₂.pieces.parity x) (I.actSource p (I.pieces.toSpace 1)) y
  rw [h₂.glue_actSource, h₂.glue_one hl, h₁.glue_act, Space.parity_mk, map_one,
    h₁.one_glue hr] at h₃
  exact h₃

/-- Gluing commutes with disjoint unions. -/
theorem glue_union {A₀ A₁ A₂ C₀ C₁ C₂ D₀ D₁ D₂ : Points.{u}} {B₂ : Bordism A₁ A₂}
    {B₁ : Bordism A₀ A₁} {B : Bordism A₀ A₂} {B₂' : Bordism C₁ C₂} {B₁' : Bordism C₀ C₁}
    {B' : Bordism C₀ C₂} {B₂'' : Bordism D₁ D₂} {B₁'' : Bordism D₀ D₁} {B'' : Bordism D₀ D₂}
    {l : B₂.Piece → B.Piece} {r : B₁.Piece → B.Piece} {l' : B₂'.Piece → B'.Piece}
    {r' : B₁'.Piece → B'.Piece} {l'' : B₂''.Piece → B''.Piece} {r'' : B₁''.Piece → B''.Piece}
    {a₂ : Map B₂ B₂''} {b₂ : Map B₂' B₂''} {a₁ : Map B₁ B₁''} {b₁ : Map B₁' B₁''} {a : Map B B''}
    {b : Map B' B''} (g : IsGluing B₂ B₁ B l r) (h : IsGluing B₂' B₁' B' l' r')
    (k : IsGluing B₂'' B₁'' B'' l'' r'') (w₂ : a₂.IsUnion b₂) (w₁ : a₁.IsUnion b₁)
    (w : a.IsUnion b) (hl : ∀ x, l'' (a₂.onPiece x) = a.onPiece (l x))
    (hr : ∀ x, r'' (a₁.onPiece x) = a.onPiece (r x))
    (hl' : ∀ x, l'' (b₂.onPiece x) = b.onPiece (l' x))
    (hr' : ∀ x, r'' (b₁.onPiece x) = b.onPiece (r' x)) (hq : ∀ q, a₂.onSource q = a₁.onTarget q)
    (hq' : ∀ q, b₂.onSource q = b₁.onTarget q) (x₂ : B₂.Space) {y₂ : B₂'.Space} {x₁ : B₁.Space}
    (y₁ : B₁'.Space) {p q : ℕ} (hy : B₂'.pieces.parity y₂ = (-1 : ℤ) ^ p • y₂)
    (hx : B₁.pieces.parity x₁ = (-1 : ℤ) ^ q • x₁) :
    k.glue (w₂.union x₂ y₂) (w₁.union x₁ y₁) =
      (-1 : ℤ) ^ (p * q) • w.union (g.glue x₂ x₁) (h.glue y₂ y₁) := by
  let V := (Iso.sumSumSumComm B₂.pieces B₁.pieces B₂'.pieces B₁'.pieces).trans (w₂.iso.sum w₁.iso)
  have h₁ := Iso.union_union (U₁ := w₂.iso) (U₂ := w₁.iso) (U := .refl _) (V₁ := .refl _)
    (V₂ := .refl _) (V := V) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) x₂ y₁ hy hx
  rw [Iso.refl_union, Iso.refl_union, Iso.refl_union] at h₁
  rw [glue_apply, h₁, map_zsmul]
  refine congrArg _ ((Cut.glue_map (c := g.cut.sum h.cut) (f := w.iso) ?_ ?_ _).trans
    (congrArg w.iso.map (Cut.glue_sum _ _ _ _)))
  · rintro ((x | x) | x | x)
    exacts [hl x, hr x, hl' x, hr' x]
  · rintro (q | q)
    exacts [⟨a₂.onSource q, rfl, congrArg (fun q => Sum.inr (Sum.inr q)) (hq q).symm⟩,
      ⟨b₂.onSource q, rfl, congrArg (fun q => Sum.inr (Sum.inr q)) (hq' q).symm⟩]

end IsGluing

end Bordism

end Fock

end
