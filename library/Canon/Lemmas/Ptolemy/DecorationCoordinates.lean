/-
Coordinates of decorated representations and decorations with given coordinates.
-/
import Canon.Lemmas.Ptolemy.CrossingPaths
import Canon.Lemmas.Ptolemy.GenericTuple
import Canon.Lemmas.Ptolemy.InteriorVertices

/-!
# Decorated representations and Ptolemy assignments

For an ordered gluing mapped off its vertices into a manifold, generic decorated representations
have coordinates in the Ptolemy variety; if path transports extend along the map every point of
the variety is the coordinates of one, and if paths lift along it two with the same coordinates
are equivalent. On a collapsed boundary the representation so obtained is unipotent.

Route: the source passes through cocycles on truncated tetrahedra; here the cosets of each
tetrahedron are chosen, and their changes across faces form local primitives whose holonomy is
the representation.

## Main results

* `Ptolemy.DecoratedRepresentation.exists_mem_variety`: coordinates exist.
* `Ptolemy.exists_decoration`: every point of the variety comes from a generic decoration.
* `Ptolemy.DecoratedRepresentation.equivalent_of_hasCoordinates`: uniqueness.
* `Ptolemy.isUnipotentOn_decorationRep`: unipotence on the boundary.
-/

noncomputable section

open Set Topology Matrix TetrahedralGluing
open scoped Manifold unitInterval

universe u v

namespace Ptolemy

variable {τ : Type v} {g : TetrahedralGluing τ} {n : ℕ}

/-- An assignment on the non-vertex points, continued by `1` at the vertices. -/
def extendCoord (c : τ → Index n → ℂ) (t : τ) (p : Fin 4 → ℕ) : ℂ :=
  if h : ∑ i, p i = n ∧ ∀ i, p i ≠ n then c t ⟨p, h⟩ else 1

lemma extendCoord_index (c : τ → Index n → ℂ) (t : τ) (p : Index n) :
    extendCoord c t p.1 = c t p :=
  dif_pos p.2

lemma extendCoord_single (c : τ → Index n → ℂ) (t : τ) (i : Fin 4) :
    extendCoord c t (Pi.single i n) = 1 :=
  dif_neg fun h => h.2 i (by simp)

lemma eq_single_of_eq {p : Fin 4 → ℕ} (hp : ∑ i, p i = n) {i : Fin 4} (hi : p i = n) :
    p = Pi.single i n := by
  funext l
  rcases eq_or_ne l i with rfl | hl
  · simp [hi]
  · rw [Pi.single_eq_of_ne hl]
    have := (Finset.sum_le_sum_of_subset_of_nonneg (s := {i, l}) (Finset.subset_univ _)
      fun k _ _ => Nat.zero_le (p k)).trans_eq hp
    rw [Finset.sum_pair hl.symm, hi] at this
    omega

lemma extendCoord_ne_zero {c : τ → Index n → ℂ} (hc : c ∈ variety g n) (t : τ) (p : Fin 4 → ℕ) :
    extendCoord c t p ≠ 0 := by
  rw [extendCoord]
  split_ifs
  · exact hc.2.1 _ _
  · exact one_ne_zero

lemma extendCoord_face {c : τ → Index n → ℂ} (hc : c ∈ variety g n) (f : τ × Fin 4)
    {p : Fin 4 → ℕ} (hp : ∑ i, p i = n) (h0 : p f.2 = 0) :
    extendCoord c (g.partner f).1 (fun k => p ((g.vertexMap f).symm k)) = extendCoord c f.1 p := by
  have hsum : ∑ i, p ((g.vertexMap f).symm i) = n :=
    (Equiv.sum_comp (g.vertexMap f).symm p).trans hp
  by_cases hv : ∀ i, p i ≠ n
  · simp only [extendCoord]
    rw [dif_pos ⟨hsum, fun i => hv _⟩, dif_pos ⟨hp, hv⟩]
    exact (hc.2.2.1 f ⟨p, hp, hv⟩ ⟨_, hsum, fun i => hv _⟩ h0
      fun k => congrArg p ((g.vertexMap f).symm_apply_apply k)).symm
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    simp only [extendCoord]
    rw [dif_neg fun h => h.2 (g.vertexMap f i) (by simpa using hi), dif_neg fun h => h.2 i hi]

lemma extendCoord_relation {c : τ → Index n → ℂ} (hc : c ∈ variety g n) (t : τ)
    {α : Fin 4 → ℕ} (hα : ∑ l, α l + 2 = n) :
    extendCoord c t (α + Pi.single 0 1 + Pi.single 3 1) *
          extendCoord c t (α + Pi.single 1 1 + Pi.single 2 1) +
        extendCoord c t (α + Pi.single 0 1 + Pi.single 1 1) *
          extendCoord c t (α + Pi.single 2 1 + Pi.single 3 1) =
      extendCoord c t (α + Pi.single 0 1 + Pi.single 2 1) *
        extendCoord c t (α + Pi.single 1 1 + Pi.single 3 1) := by
  let a : SubsimplexIndex n := ⟨fun i => ⟨α i, by
    have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega⟩, hα⟩
  have e : ∀ i j (h : i ≠ j),
      extendCoord c t (α + Pi.single i 1 + Pi.single j 1) = c t (a.point i j h) := by
    intro i j h
    have : α + Pi.single i 1 + Pi.single j 1 = (a.point i j h).1 := by
      funext k
      simp [SubsimplexIndex.point, a, Pi.single_apply]
    rw [this, extendCoord_index]
  rw [e 0 3 (by decide), e 1 2 (by decide), e 0 1 (by decide), e 2 3 (by decide),
    e 0 2 (by decide), e 1 3 (by decide)]
  exact hc.2.2.2 t a

lemma exists_three : ∀ a : Fin 4, ∃ i j k, i < j ∧ j < k ∧ i ≠ a ∧ j ≠ a ∧ k ≠ a ∧
    ∀ l, l ≠ a → l = i ∨ l = j ∨ l = k := by
  decide

/-- Cosets with the given coordinates on every tetrahedron, as frames. -/
theorem exists_frameSystem (hord : g.IsOrdered) {c : τ → Index n → ℂ} (hc : c ∈ variety g n) :
    ∃ F : g.FrameSystem (SpecialLinearGroup (Fin n) ℂ)
        (SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n),
      ∀ t p, ∑ i, p i = n → cosetDet (F.frame t) p = extendCoord c t p := by
  have h := fun t => exists_cosets (extendCoord c t) (fun p _ => extendCoord_ne_zero hc t p)
    (extendCoord_single c t) fun α hα => extendCoord_relation hc t hα
  choose q hq using h
  have hs : ∀ {i j k : Fin 4} {a b m : ℕ}, a + b + m = n →
      ∑ l, (Pi.single i a + Pi.single j b + Pi.single k m : Fin 4 → ℕ) l = n := by
    intro i j k a b m h
    simpa [Finset.sum_add_distrib] using h
  refine ⟨{ frame := q, isOrdered := hord, exists_match := fun f => ?_, free := ?_ }, hq⟩
  · obtain ⟨i, j, k, hij, hjk, hi, hj, hk, hall⟩ := exists_three f.2
    have key : ∀ p : Fin 4 → ℕ, ∑ l, p l = n → p f.2 = 0 →
        cosetDet (fun l => q (g.partner f).1 (g.vertexMap f l)) p = extendCoord c f.1 p := by
      intro p hp h0
      rw [← extendCoord_face hc f hp h0, ← hq _ _
        ((Equiv.sum_comp (g.vertexMap f).symm p).trans hp)]
      exact (cosetDet_comp_perm (g.vertexMap f) (p := fun k => p ((g.vertexMap f).symm k))
        (fun l => congrArg p ((g.vertexMap f).symm_apply_apply l))
        (fun a b ha hb hab => hord f a b (fun e => ha (e ▸ h0)) (fun e => hb (e ▸ h0)) hab)
        (fun _ _ => rfl) hp).symm
    have h0 : ∀ a b m : ℕ, (Pi.single i a + Pi.single j b + Pi.single k m : Fin 4 → ℕ) f.2 = 0 :=
      fun a b m => by simp [hi.symm, hj.symm, hk.symm]
    obtain ⟨m, mi, mj, mk⟩ := exists_smul_face
      (q := fun l => q (g.partner f).1 (g.vertexMap f l)) (q' := q f.1) hij hjk
      (fun a b m h => by rw [key _ (hs h) (h0 a b m)]; exact extendCoord_ne_zero hc _ _)
      (fun a b m h => by rw [key _ (hs h) (h0 a b m), hq _ _ (hs h)])
    refine ⟨m, fun l hl => ?_⟩
    rcases hall l hl with rfl | rfl | rfl <;> assumption
  · exact fun t i j hij m hi hj => eq_one_of_smul_eq hij
      (fun a b h => by
        rw [hq t _ (by simpa [Finset.sum_add_distrib] using h)]
        exact extendCoord_ne_zero hc t _) hi hj

section Representatives

variable {Y : Type u} [TopologicalSpace Y] {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y}

namespace DecoratedRepresentation

variable {d d' : DecoratedRepresentation g ι y₀ n}

lemma isGeneric_iff : d.IsGeneric ↔
    ∀ t ξ p, ∑ i, p i = n → cosetDet (d.coset t ξ) p ≠ 0 := by
  refine ⟨fun h t ξ p hp => ?_, fun h t ξ A hA p hp => ?_⟩
  · have := h t ξ (fun i => (d.coset t ξ i).out) (fun i => QuotientGroup.out_eq' _) p hp
    rwa [det_columnsMatrix] at this
  · rw [det_columnsMatrix, cosetDet_eq (fun i _ => hA i) hp]
    exact h t ξ p hp

lemma hasCoordinates_iff {c : τ → Index n → ℂ} :
    d.HasCoordinates c ↔ ∀ t ξ (p : Index n), c t p = cosetDet (d.coset t ξ) p.1 := by
  refine ⟨fun h t ξ p => ?_, fun h t ξ A hA p => ?_⟩
  · rw [h t ξ (fun i => (d.coset t ξ i).out) (fun i => QuotientGroup.out_eq' _) p,
      det_columnsMatrix]
    rfl
  · rw [det_columnsMatrix, cosetDet_eq (fun i _ => hA i) p.2.1]
    exact h t ξ p

lemma cosetDet_coset_eq {c : τ → Index n → ℂ} (h : d.HasCoordinates c) (t : τ)
    (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t))) {p : Fin 4 → ℕ} (hp : ∑ i, p i = n) :
    cosetDet (d.coset t ξ) p = extendCoord c t p := by
  by_cases hv : ∀ i, p i ≠ n
  · rw [extendCoord, dif_pos ⟨hp, hv⟩, hasCoordinates_iff.1 h t ξ ⟨p, hp, hv⟩]
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    rw [eq_single_of_eq hp hi, cosetDet_single, extendCoord_single]

/-- Coordinates in the variety make a decoration generic. -/
theorem isGeneric_of_hasCoordinates {c : τ → Index n → ℂ} (hc : c ∈ variety g n)
    (h : d.HasCoordinates c) : d.IsGeneric :=
  isGeneric_iff.2 fun t ξ p hp => by
    rw [cosetDet_coset_eq h t ξ hp]
    exact extendCoord_ne_zero hc t p

/-- The coordinates do not depend on the lift. -/
lemma cosetDet_coset_congr (t : τ) (ξ ξ' : Path.Homotopic.Quotient y₀ (ι (g.centre t)))
    {p : Fin 4 → ℕ} (hp : ∑ i, p i = n) :
    cosetDet (d.coset t ξ) p = cosetDet (d.coset t ξ') p := by
  let z : FundamentalGroup Y y₀ := (FundamentalGroup.fromPath (ξ'.trans ξ.symm))⁻¹
  have e : (FundamentalGroup.toPath z⁻¹).trans ξ = ξ' := by
    simp only [z, inv_inv]
    show (ξ'.trans ξ.symm).trans ξ = ξ'
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  conv_rhs => rw [← e, show d.coset t ((FundamentalGroup.toPath z⁻¹).trans ξ) =
    fun i => d.rep z • d.coset t ξ i from funext (d.coset_equivariant z t ξ)]
  rw [cosetDet_smul _ hp]

/-- The coordinates of a generic decoration exist and form a point of the variety. -/
theorem exists_mem_variety [PathConnectedSpace Y] (hord : g.IsOrdered) (hd : d.IsGeneric) :
    ∃ c ∈ variety g n, d.HasCoordinates c := by
  let ξ₀ : ∀ t, Path.Homotopic.Quotient y₀ (ι (g.centre t)) := fun t =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y₀ (ι (g.centre t)))
  refine ⟨fun t p => cosetDet (d.coset t (ξ₀ t)) p.1,
    ⟨hord, fun t p => isGeneric_iff.1 hd t _ _ p.2.1, fun f p q h0 hq => ?_, fun t a => ?_⟩,
    hasCoordinates_iff.2 fun t ξ p => cosetDet_coset_congr t _ _ p.2.1⟩
  · dsimp only
    rw [cosetDet_coset_congr (g.partner f).1 (ξ₀ (g.partner f).1)
      ((ξ₀ f.1).trans (Path.Homotopic.Quotient.mk ((g.crossing f).map ι.continuous))) q.2.1]
    exact (cosetDet_comp_perm (g.vertexMap f) hq
      (fun a b ha hb hab => hord f a b (fun e => ha (e ▸ h0)) (fun e => hb (e ▸ h0)) hab)
      (fun i hi => d.coset_crossing f _ i fun e => hi (e ▸ h0)) p.2.1).symm
  · have hα : ∑ l, (a.1 l : ℕ) + 2 = n := a.2
    have e : ∀ i j (h : i ≠ j), (a.point i j h).1 =
        (fun l => (a.1 l : ℕ)) + Pi.single i 1 + Pi.single j 1 := by
      intro i j h
      funext k
      simp [SubsimplexIndex.point, Pi.single_apply]
    simp only [e]
    refine cosetDet_ptolemy hα (isGeneric_iff.1 hd t _ _ ?_)
    simp [Finset.sum_add_distrib]
    omega

/-- Two decorations with the same coordinates in the variety are equivalent. -/
theorem equivalent_of_hasCoordinates [PathConnectedSpace Y] [Nonempty τ] [Finite τ]
    (hord : g.IsOrdered)
    (hloc : ∀ y : Y, ∃ B ∈ 𝓝 y, ∀ (a : Y) (γ : Path a a), range γ ⊆ B → γ.Homotopic (Path.refl a))
    (hsurj : ∀ (p q : ↥(g.idealVerticesᶜ)) (η : Path.Homotopic.Quotient (ι p) (ι q)),
      ∃ γ : Path p q, Path.Homotopic.Quotient.mk (γ.map ι.continuous) = η)
    {c : τ → Index n → ℂ} (hc : c ∈ variety g n) (h : d.HasCoordinates c)
    (h' : d'.HasCoordinates c) : d.Equivalent d' := by
  have hgen := isGeneric_iff.1 (isGeneric_of_hasCoordinates hc h)
  have hex : ∀ t ξ, ∃ a : SpecialLinearGroup (Fin n) ℂ,
      ∀ i, a • d.coset t ξ i = d'.coset t ξ i := fun t ξ =>
    exists_smul_eq (hgen t ξ) fun p hp => by
      rw [cosetDet_coset_eq h t ξ hp, cosetDet_coset_eq h' t ξ hp]
  choose a ha using hex
  have hpair : ∀ t ξ {i j : Fin 4} (_ : i < j) {x y : SpecialLinearGroup (Fin n) ℂ},
      x • d.coset t ξ i = y • d.coset t ξ i → x • d.coset t ξ j = y • d.coset t ξ j → x = y := by
    intro t ξ i j hij x y hi hj
    exact (inv_mul_eq_one.1 (eq_one_of_smul_eq (q := d.coset t ξ) hij
      (fun p q hpq => hgen t ξ _ (by simpa [Finset.sum_add_distrib] using hpq))
      (by rw [mul_smul, inv_smul_eq_iff, hi]) (by rw [mul_smul, inv_smul_eq_iff, hj]))).symm
  have hcross : ∀ (f : τ × Fin 4) ξ,
      a (g.partner f).1 (ξ.trans (Path.Homotopic.Quotient.mk ((g.crossing f).map ι.continuous))) =
        a f.1 ξ := by
    intro f ξ
    obtain ⟨i, j, -, hij, -, hi, hj, -, -⟩ := exists_three f.2
    have key : ∀ l, l ≠ f.2 → a (g.partner f).1
        (ξ.trans (Path.Homotopic.Quotient.mk ((g.crossing f).map ι.continuous))) •
          d.coset f.1 ξ l = a f.1 ξ • d.coset f.1 ξ l := fun l hl => by
      rw [ha, ← d.coset_crossing f ξ l hl, ← d'.coset_crossing f ξ l hl]
      exact ha _ _ _
    exact hpair f.1 ξ hij (key i hi) (key j hj)
  obtain ⟨t₀⟩ := ‹Nonempty τ›
  let ξ₀ : Path.Homotopic.Quotient y₀ (ι (g.centre t₀)) :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y₀ (ι (g.centre t₀)))
  have hconst : ∀ t ξ, a t ξ = a t₀ ξ₀ := fun t ξ =>
    g.eq_of_crossing_invariant hord hloc hsurj a hcross t t₀ ξ ξ₀
  refine ⟨a t₀ ξ₀, fun p => ?_, fun t ξ i => ?_⟩
  · have key : ∀ i, (d'.rep p * a t₀ ξ₀) • d.coset t₀ ξ₀ i =
        (a t₀ ξ₀ * d.rep p) • d.coset t₀ ξ₀ i := fun i => by
      rw [mul_smul, mul_smul, ha, ← d'.coset_equivariant, ← d.coset_equivariant,
        ← hconst t₀ ((FundamentalGroup.toPath p⁻¹).trans ξ₀), ha]
    exact eq_mul_inv_of_mul_eq (hpair t₀ ξ₀ (show (0 : Fin 4) < 1 by decide) (key 0) (key 1))
  · rw [← hconst t ξ, ha]

end DecoratedRepresentation

/-! ### The decoration of a point of the variety -/

variable (T : PathTransport Y (SpecialLinearGroup (Fin n) ℂ))
  (F : g.FrameSystem (SpecialLinearGroup (Fin n) ℂ)
    (SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n))

lemma hol_cast {p q p' q' : ↥(g.idealVerticesᶜ)} (γ : Path p q) (e : p' = p) (e' : q' = q) :
    F.primitives.hol (γ.cast e e') = F.primitives.hol γ := by
  subst e e'
  rfl

/-- The value of a path transport on a class of paths. -/
def transport {a b : Y} (ξ : Path.Homotopic.Quotient a b) : SpecialLinearGroup (Fin n) ℂ :=
  Quotient.lift (fun γ : Path a b => T.toFun γ) (fun _ _ h => T.map_homotopic h) ξ

lemma transport_trans {a b c : Y} (P : Path.Homotopic.Quotient a b)
    (Q : Path.Homotopic.Quotient b c) :
    transport T (P.trans Q) = transport T P * transport T Q := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  induction Q using Path.Homotopic.Quotient.ind with | mk Q => ?_
  exact T.map_trans P Q

/-- The representation given by a path transport. -/
def decorationRep : FundamentalGroup Y y₀ →* SpecialLinearGroup (Fin n) ℂ where
  toFun p := transport T (FundamentalGroup.toPath p⁻¹)
  map_one' := by
    rw [inv_one]
    exact T.map_refl _
  map_mul' p q := by
    rw [_root_.mul_inv_rev, show FundamentalGroup.toPath (q⁻¹ * p⁻¹) =
      (FundamentalGroup.toPath p⁻¹).trans (FundamentalGroup.toPath q⁻¹) from rfl,
      transport_trans]

/-- The decorated representation given by frames. -/
def decoration
    (hT : ∀ {p q} (γ : Path p q), T.toFun (γ.map ι.continuous) = F.primitives.hol γ) :
    DecoratedRepresentation g ι y₀ n where
  rep := decorationRep T
  coset t ξ i := (transport T ξ * F.change (centrePoint t)) • F.frame t i
  coset_crossing f ξ i hi := by
    obtain ⟨m, hm⟩ := F.exists_match_of_eq (z := facePoint f) (z' := facePoint (g.partner f))
      (g.faceCentre_eq f)
    have hch : F.change (facePoint (g.partner f)) = F.change (facePoint f) * m :=
      F.change_eq (z := facePoint f) (z' := facePoint (g.partner f)) (g.faceCentre_eq f) hm
    have hfa : (facePoint f).coord f.2 = 0 := by
      show (1 - ((1 : I) : ℝ)) / 4 + (if f.2 = f.2 then (0 : ℝ) else _) = 0
      simp
    have hfc : ∀ c, (facePoint (g.partner f)).coord (g.vertexMap f c) = (facePoint f).coord c := by
      intro c
      show (1 - ((1 : I) : ℝ)) / 4 + (if g.vertexMap f c = (g.partner f).2 then (0 : ℝ) else _) =
        (1 - ((1 : I) : ℝ)) / 4 + (if c = f.2 then (0 : ℝ) else _)
      simp [← g.vertexMap_self f]
    have hne : (facePoint f).coord i ≠ 0 := by
      show (1 - ((1 : I) : ℝ)) / 4 + (if i = f.2 then (0 : ℝ) else _) ≠ 0
      simp [hi]
    obtain ⟨φ, hφ, hmφ⟩ := hm
    have hi' := hmφ i hne
    rw [hφ.unique (g.carries_of_glued F.isOrdered hfa hfc) hne] at hi'
    have hcr : F.primitives.hol (g.crossing f) =
        F.change (centrePoint f.1) * (F.change (facePoint f))⁻¹ *
          (F.change (facePoint (g.partner f)) * (F.change (centrePoint (g.partner f).1))⁻¹) := by
      rw [crossing_eq]
      refine (F.primitives.hol_trans _ _).trans ?_
      exact congrArg₂ (· * ·) (F.hol_map_path _) ((hol_cast F _ _ _).trans (F.hol_map_path _))
    show (transport T (ξ.trans (Path.Homotopic.Quotient.mk ((g.crossing f).map ι.continuous)))
      * F.change (centrePoint (g.partner f).1)) • F.frame (g.partner f).1 (g.vertexMap f i) = _
    rw [transport_trans, show transport T (Path.Homotopic.Quotient.mk
      ((g.crossing f).map ι.continuous)) = F.primitives.hol (g.crossing f) from hT _, hcr, hch]
    have : transport T ξ * (F.change (centrePoint f.1) *
        (F.change (facePoint f))⁻¹ * (F.change (facePoint f) * m *
          (F.change (centrePoint (g.partner f).1))⁻¹)) * F.change (centrePoint (g.partner f).1) =
        (transport T ξ * F.change (centrePoint f.1)) * m := by group
    rw [this, mul_smul]
    exact congrArg _ hi'
  coset_equivariant p t ξ i := by
    rw [← mul_smul, ← mul_assoc, transport_trans]
    rfl

/-- If the holonomy of frames extends to path transports, every point of the variety gives a
generic decorated representation with the extended transport as representation. -/
theorem exists_decoration (hord : g.IsOrdered)
    (hext : ∀ F : g.FrameSystem (SpecialLinearGroup (Fin n) ℂ)
        (SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n),
      ∃ T : PathTransport Y (SpecialLinearGroup (Fin n) ℂ),
        ∀ {p q} (γ : Path p q), T.toFun (γ.map ι.continuous) = F.primitives.hol γ)
    {c : τ → Index n → ℂ} (hc : c ∈ variety g n) :
    ∃ (T : PathTransport Y (SpecialLinearGroup (Fin n) ℂ))
      (F : g.FrameSystem (SpecialLinearGroup (Fin n) ℂ)
        (SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n))
      (d : DecoratedRepresentation g ι y₀ n),
      (∀ {p q} (γ : Path p q), T.toFun (γ.map ι.continuous) = F.primitives.hol γ) ∧
      d.rep = decorationRep T ∧ d.IsGeneric ∧ d.HasCoordinates c := by
  obtain ⟨F, hF⟩ := exists_frameSystem hord hc
  obtain ⟨T, hT⟩ := hext F
  have hco : (decoration (y₀ := y₀) T F hT).HasCoordinates c :=
    DecoratedRepresentation.hasCoordinates_iff.2 fun t ξ p => by
      show c t p = cosetDet (fun i => (transport T ξ * _) • F.frame t i) p.1
      rw [cosetDet_smul _ p.2.1, hF t p.1 p.2.1, extendCoord_index]
  exact ⟨T, F, decoration T F hT, hT, rfl,
    DecoratedRepresentation.isGeneric_of_hasCoordinates hc hco, hco⟩

/-- A representation by the holonomy of frames is unipotent on a subset with a push into the
points near the vertices. -/
theorem isUnipotentOn_decorationRep {B : Set Y} (push : C(↥B, ↥(g.idealVerticesᶜ)))
    (hpush : ∀ a, push a ∈ FrameSystem.cornerSet)
    (Φ : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y)).Homotopy (ι.comp push))
    (hT : ∀ {p q} (γ : Path p q), T.toFun (γ.map ι.continuous) = F.primitives.hol γ) :
    FundamentalGroup.IsUnipotentOn B (decorationRep (y₀ := y₀) T) := by
  intro a γ
  let θ : Path.Homotopic.Quotient y₀ (ι (push a)) :=
    (Path.Homotopic.Quotient.mk γ.symm).trans (Path.Homotopic.Quotient.mk (Φ.evalAt a))
  refine ⟨(transport T θ • F.corner (push a)).out, fun z hz => ?_⟩
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hz
  induction w using Path.Homotopic.Quotient.ind with | mk α => ?_
  set p := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom
    (FundamentalGroup.map ⟨((↑) : B → Y), continuous_subtype_val⟩ a
      (Path.Homotopic.Quotient.mk α)) with hp
  have hpath : FundamentalGroup.toPath p = (Path.Homotopic.Quotient.mk γ.symm).trans
      ((Path.Homotopic.Quotient.mk (α.map continuous_subtype_val)).trans
        (Path.Homotopic.Quotient.mk γ)) := rfl
  let β : Path (push a) (push a) := α.map push.continuous
  have hnat := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt Φ α)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at hnat
  have hθ : (FundamentalGroup.toPath p⁻¹).trans θ =
      θ.trans (Path.Homotopic.Quotient.mk (β.symm.map ι.continuous)) := by
    have e : (FundamentalGroup.toPath p⁻¹) = (FundamentalGroup.toPath p).symm := rfl
    have h1 : (FundamentalGroup.toPath p).trans (θ.trans
        (Path.Homotopic.Quotient.mk (β.symm.map ι.continuous))) = θ := by
      rw [hpath]
      simp only [θ, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ),
        show (Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk γ.symm) =
          Path.Homotopic.Quotient.refl _ from Path.Homotopic.Quotient.trans_symm _,
        Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc
          (Path.Homotopic.Quotient.mk (α.map continuous_subtype_val))]
      congr 1
      refine (congrArg (fun v => Path.Homotopic.Quotient.trans v _) hnat).trans ?_
      rw [Path.Homotopic.Quotient.trans_assoc]
      refine Eq.trans (congrArg (fun v => Path.Homotopic.Quotient.trans _ v) ?_)
        (Path.Homotopic.Quotient.trans_refl _)
      exact Path.Homotopic.Quotient.trans_symm
        (Path.Homotopic.Quotient.mk (β.map ι.continuous))
    rw [e]
    conv_lhs => rw [← h1]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hmul : decorationRep T p * transport T θ =
      transport T θ * F.primitives.hol β.symm := by
    rw [← hT, ← show transport T (Path.Homotopic.Quotient.mk (β.symm.map ι.continuous)) =
      T.toFun (β.symm.map ι.continuous) from rfl, ← transport_trans, ← hθ,
      transport_trans T (FundamentalGroup.toPath p⁻¹) θ]
    rfl
  have hfix : decorationRep T p • (transport T θ • F.corner (push a)) =
      transport T θ • F.corner (push a) := by
    rw [← mul_smul, hmul, mul_smul, F.hol_smul_corner β.symm fun s => hpush _]
  set x := (transport T θ • F.corner (push a)).out
  rw [mul_assoc]
  refine QuotientGroup.eq.1 ?_
  show _ = decorationRep T p • (x : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)
  rw [QuotientGroup.out_eq', hfix]

end Representatives

/-! ### Manifolds -/

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

lemma exists_pushToCorners [CompactSpace M] [T2Space M] [Finite τ] (g : TetrahedralGluing τ)
    (h : g.space ≃ₜ BoundaryCollapse M)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) :
    ∃ push : C(↥((𝓡∂ 3).boundary M), ↥(g.idealVerticesᶜ)),
      (∀ a, push a ∈ FrameSystem.cornerSet) ∧
        Nonempty ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥((𝓡∂ 3).boundary M), M)).Homotopy
          ((g.complementMap h hcone).comp push)) := by
  obtain ⟨-, k, hk0, hkb⟩ := exists_push_and_collar (M := M)
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have hclosed : IsClosed ((𝓡∂ 3).boundary M) := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact TopManifold.isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  have : CompactSpace ↥((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1 hclosed.isCompact
  -- the glued points with a coordinate over `2 / 3`
  let P : g.space → Prop := Quot.lift (fun z => ∃ i, 2 / 3 < (z.2 : Fin 4 → ℝ) i)
    fun x y ⟨a, _, _, hc⟩ => propext
      ⟨fun ⟨i, hi⟩ => ⟨g.vertexMap (x.1, a) i, (hc i).symm ▸ hi⟩,
        fun ⟨j, hj⟩ => ⟨(g.vertexMap (x.1, a)).symm j, by rwa [← hc, Equiv.apply_symm_apply]⟩⟩
  have hP : IsOpen {p | P p} := by
    rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
    intro t
    have e : (Sigma.mk (β := fun _ : τ => ↥(stdSimplex ℝ (Fin 4))) t ⁻¹'
        (Quot.mk g.Glued ⁻¹' {p | P p})) =
        ⋃ i, {w : stdSimplex ℝ (Fin 4) | 2 / 3 < (w : Fin 4 → ℝ) i} := by ext w; simp [P]
    rw [e]
    exact isOpen_iUnion fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  let W : Set M := (fun x => h.symm (Quot.mk _ x : BoundaryCollapse M)) ⁻¹' {p | P p}
  have hW : IsOpen W := hP.preimage (h.symm.continuous.comp continuous_quot_mk)
  have hWb : ∀ a : ↥((𝓡∂ 3).boundary M), k (a, 0) ∈ W := fun a => by
    obtain ⟨_, ⟨⟨t, i⟩, rfl⟩, he⟩ := hcone ⟨a.1, a.2, rfl⟩
    show P (h.symm (Quot.mk _ (k (a, 0))))
    rw [hk0 a, ← he, h.symm_apply_apply]
    exact ⟨i, show (2 : ℝ) / 3 < (Pi.single i 1 : Fin 4 → ℝ) i by norm_num⟩
  obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma
    (isCompact_univ (X := ↥((𝓡∂ 3).boundary M))) (isCompact_singleton (x := (0 : I)))
    ((hW.sdiff (g.finite_interior_vertices h).isClosed).preimage k.continuous) (fun p hp => by
      obtain ⟨a, s⟩ := p
      obtain rfl : s = 0 := hp.2
      exact ⟨hWb a, fun hD => hD.2 (by rw [hk0]; exact a.2)⟩)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  let ε : I := ⟨min (ρ / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
  have hε : ε ≠ 0 := fun e => by
    have : min (ρ / 2) 1 = 0 := congrArg Subtype.val e
    linarith [lt_min (half_pos hρ) one_pos]
  have hεV : ε ∈ V := hρV (by
    rw [Metric.mem_ball, Subtype.dist_eq]
    show dist (min (ρ / 2) 1) 0 < ρ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (by linarith) zero_le_one)]
    linarith [min_le_left (ρ / 2) 1])
  have hrange : ∀ a, k (a, ε) ∈ range (g.complementMap h hcone) := fun a => by
    rw [g.range_complementMap_eq h hcone]
    exact fun hv => (hUV (show (a, ε) ∈ U ×ˢ V from ⟨hU (mem_univ a), hεV⟩)).2
      ⟨hv, fun hb => hε (hkb a ε hb)⟩
  let e := (g.isEmbedding_complementMap h hcone).toHomeomorph
  let push : C(↥((𝓡∂ 3).boundary M), ↥(g.idealVerticesᶜ)) :=
    ⟨fun a => e.symm ⟨k (a, ε), hrange a⟩, e.symm.continuous.comp
      ((k.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)⟩
  have hpush : ∀ a, g.complementMap h hcone (push a) = k (a, ε) := fun a =>
    congrArg Subtype.val (e.apply_symm_apply _)
  let sε : I → I := fun s =>
    ⟨(s : ℝ) * ε, mul_nonneg s.2.1 ε.2.1, mul_le_one₀ s.2.2 ε.2.1 ε.2.2⟩
  have hsε0 : sε 0 = 0 := Subtype.ext (by simp [sε])
  have hsε1 : sε 1 = ε := Subtype.ext (by simp [sε])
  refine ⟨push, fun a => ?_, ⟨{
    toFun := fun p => k (p.2, sε p.1)
    continuous_toFun := ?_
    map_zero_left := fun a => by
      show k (a, sε 0) = a.1
      rw [hsε0, hk0]
    map_one_left := fun a => by
      show k (a, sε 1) = g.complementMap h hcone (push a)
      rw [hsε1, hpush] }⟩⟩
  · have hw : k (a, ε) ∈ W := (hUV (show (a, ε) ∈ U ×ˢ V from ⟨hU (mem_univ a), hεV⟩)).1
    obtain ⟨z, hz⟩ := g.idealMk_surjective (push a)
    have : P (h.symm (Quot.mk _ (k (a, ε)))) := hw
    rw [← hpush a, g.mk_complementMap h hcone, h.symm_apply_apply, ← hz] at this
    obtain ⟨i, hi⟩ := this
    exact ⟨z, i, hz, hi⟩
  · refine k.continuous.comp (continuous_snd.prodMk ?_)
    exact Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const) _

end Ptolemy

end
