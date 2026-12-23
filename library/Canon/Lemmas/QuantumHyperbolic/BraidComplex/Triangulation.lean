/-
The glued complex of a closed braid as a charged D-triangulation with trivial character.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Charge
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Contraction
import Canon.Lemmas.SpineCalculus.Derived.LinkCurves
import Canon.Lemmas.SpineCalculus.Dilogarithm.ChargeGauge
import Canon.Lemmas.SpineCalculus.Dilogarithm.Homogeneous
import Canon.Lemmas.SpineCalculus.MoveVec

/-!
# The charged D-triangulation of a closed braid

With the coboundary of translations by distinct real parameters as cocycle, the glued complex of
a closed braid is a charged D-triangulation of the space onto which it is glued, for the trivial
character and the union of the edges of zero total.  If its signs are those of `BraidComplex.isPos`
its state sum is `BraidComplex.value`.

## Main definitions

* `QuantumHyperbolic.BraidComplex.linkSet`: the union of the edges of zero total.
* `QuantumHyperbolic.BraidComplex.dTriangulation`: the charged D-triangulation.

## Main results

* `QuantumHyperbolic.BraidComplex.mem_linkSet_iff`: the link edge by edge.
* `QuantumHyperbolic.BraidComplex.stateSum_dTriangulation`: the state sum is the value.
-/

noncomputable section

open TuraevViro SpineCalculus.Dilogarithm
open scoped Classical

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {M : Type*} [TopologicalSpace M]
  (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ M)

/-- The union of the edges of zero total. -/
def linkSet : Set M :=
  {p | ∃ (t : Tet w) (a b : Fin 4) (hab : ({a, b} : Finset (Fin 4)).card = 2),
    (tri w φ).edge t ⟨{a, b}, hab⟩ ∈ linkEdges w φ ∧
      p ∈ Set.range (edgePath (tri w φ) (not_ideal w φ) t a b)}

/-- The place of a pole. -/
def polePlace (z : Bool) : Fin 4 := bif z then 0 else 1

/-- A pair of a pole and a point by its places. -/
theorem pairEdge_polePair (z l : Bool) :
    (pairEdge (polePair z l)).1 = {polePlace z, pointPlace l} := by
  revert z l; decide

/-- The segment of the edge of a pole and an end, on the tetrahedron of its edge. -/
def poleSegment (h : End w) : Set M :=
  Set.range (edgePath (tri w φ) (not_ideal w φ) (.inr (edgeAt w h, false)) (polePlace h.2.1)
    (pointPlace (h.2.1 == reversed w (edgeAt w h))))

/-- The label of the segment of a pole and an end. -/
theorem edgeLabel_poleSegment (h : End w) :
    edgeLabel w (.inr (edgeAt w h, false))
      (pairEdge (polePair h.2.1 (h.2.1 == reversed w (edgeAt w h)))) = poleLabel w h.2.1 h := by
  rw [edgeLabel, show ∀ p, edgePair (pairEdge p) = p from edgePair.right_inv, pairLabel_polePair]
  refine congrArg _ ?_
  have hh := end_edgeAt w h
  cases hl : h.2.1 <;> cases hr : reversed w (edgeAt w h) <;> simp_all [endAt]

/-- At an end of the cut edge the pole on the side to which it leads is in the link. -/
theorem isLinkLabel_poleLabel {h : End w} (hc : isCut w (edgeAt w h) = true) :
    IsLinkLabel w (poleLabel w h.2.1 h) := by
  obtain ⟨c, l, i⟩ := h
  by_cases ho : l = isOver w (c, l, i)
  · have hi : i = !sgn w c := by
      revert ho
      cases l <;> cases i <;> cases hs : sgn w c <;> simp [isOver, hs]
    subst hi
    simpa [poleLabel, ← ho, IsLinkLabel] using hc
  · rw [poleLabel, show (l == isOver w (c, l, i)) = false by simpa using ho]
    exact ⟨hc, ho⟩

variable (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)

include hgen

/-- An edge is on a segment only through its class. -/
theorem range_edgePath_eq {t t' : Tet w} {a b a' b' : Fin 4} {s s' : TetEdge}
    (hs : s.1 = {a, b}) (hs' : s'.1 = {a', b'})
    (h : edgeLabel w t s = edgeLabel w t' s') :
    Set.range (edgePath (tri w φ) (not_ideal w φ) t a b) =
      Set.range (edgePath (tri w φ) (not_ideal w φ) t' a' b') := by
  have key : ∀ (t t' : Tet w) (a b a' b' : Fin 4) (s s' : TetEdge), s.1 = {a, b} →
      s'.1 = {a', b'} → (tri w φ).edge t s = (tri w φ).edge t' s' →
      Set.range (edgePath (tri w φ) (not_ideal w φ) t a b) ⊆
        Set.range (edgePath (tri w φ) (not_ideal w φ) t' a' b') := by
    intro t t' a b a' b' s s' hs hs' he
    have hmem : (fun r => edgePath (tri w φ) (not_ideal w φ) t a b r) ∈
        SpineCalculus.edgeCurves (not_ideal w φ) t' s' :=
      SpineCalculus.edgeCurves_eq_of_edge_eq (not_ideal w φ) he ▸ ⟨a, b, hs, rfl⟩
    obtain ⟨c, d, hcd, hfun⟩ := hmem
    rintro p ⟨r, rfl⟩
    rw [show edgePath (tri w φ) (not_ideal w φ) t a b r =
      edgePath (tri w φ) (not_ideal w φ) t' c d r from congrFun hfun r]
    rcases SpineCalculus.eq_or_swap_of_pair_eq a' b' c d
      (fun e => absurd s'.2 (by rw [hs', e]; simp)) (hs'.symm.trans hcd) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r, rfl⟩
    · exact ⟨unitInterval.symm r, (SpineCalculus.edgePath_symm (not_ideal w φ) _ _ _ r).symm⟩
  have he := (edge_eq_iff w φ hgen).2 h
  exact (key _ _ _ _ _ _ s s' hs hs' he).antisymm (key _ _ _ _ _ _ s' s hs' hs he.symm)

/-- The link edge by edge: the edges of the diagram but the cut one, the edge of the poles outside,
and the edges from the poles to the ends of the cut edge. -/
theorem mem_linkSet_iff {c₀ : Fin w.length} (h₀ : gen w c₀ = 0) (p : M) :
    p ∈ linkSet w φ ↔
      (∃ e : Edge w, isCut w e = false ∧
          p ∈ Set.range (edgePath (tri w φ) (not_ideal w φ) (.inr (e, false)) 2 3)) ∨
        p ∈ Set.range (edgePath (tri w φ) (not_ideal w φ) (.inl (c₀, true, false)) 0 1) ∨
        ∃ h : End w, isCut w (edgeAt w h) = true ∧ p ∈ poleSegment w φ h := by
  have e01 : (pairEdge (0, true)).1 = {0, 1} := rfl
  have e23 : (pairEdge (0, false)).1 = {2, 3} := rfl
  have lab : ∀ p, edgePair (pairEdge p) = p := edgePair.right_inv
  have houter : edgeLabel w (.inl (c₀, true, false)) (pairEdge (0, true)) = .outer := by
    rw [edgeLabel, lab]
    simp [pairLabel, regionLabel, cornerStrip, regionAt, h₀]
  have hedge : ∀ e, edgeLabel w (.inr (e, false)) (pairEdge (0, false)) = .edge e := fun e => by
    rw [edgeLabel, lab]; rfl
  constructor
  · rintro ⟨t, a, b, hab, hmem, hp⟩
    have hℓ := (edge_mem_linkEdges_iff w φ hgen t ⟨{a, b}, hab⟩).1 hmem
    have hp' : ∀ t' s' a' b', s'.1 = {a', b'} →
        edgeLabel w t ⟨{a, b}, hab⟩ = edgeLabel w t' s' →
        p ∈ Set.range (edgePath (tri w φ) (not_ideal w φ) t' a' b') := fun t' s' a' b' hs h =>
      range_edgePath_eq w φ hgen rfl hs h ▸ hp
    have hpole : ∀ h : End w, isCut w (edgeAt w h) = true →
        edgeLabel w t ⟨{a, b}, hab⟩ = poleLabel w h.2.1 h →
        ∃ h : End w, isCut w (edgeAt w h) = true ∧ p ∈ poleSegment w φ h := fun h hc e =>
      ⟨h, hc, hp' _ _ _ _ (pairEdge_polePair _ _) (e.trans (edgeLabel_poleSegment w h).symm)⟩
    cases hl : edgeLabel w t ⟨{a, b}, hab⟩ with
    | crossing c => rw [hl] at hℓ; exact hℓ.elim
    | region c => rw [hl] at hℓ; exact hℓ.elim
    | centre => rw [hl] at hℓ; exact hℓ.elim
    | outer => exact Or.inr (Or.inl (hp' _ _ _ _ e01 (hl.trans houter.symm)))
    | edge e =>
      rw [hl] at hℓ
      exact Or.inl ⟨e, hℓ, hp' _ _ _ _ e23 (hl.trans (hedge e).symm)⟩
    | poleCrossing z c =>
      rw [hl] at hℓ
      refine Or.inr (Or.inr (hpole (c, z, !sgn w c) hℓ (hl.trans ?_)))
      cases z <;> cases hs : sgn w c <;> simp [poleLabel, isOver, hs]
    | poleEnd h =>
      rw [hl] at hℓ
      refine Or.inr (Or.inr (hpole h hℓ.1 (hl.trans ?_)))
      rw [poleLabel, show (h.2.1 == isOver w h) = false by simpa using hℓ.2]
      rfl
  · have intro' : ∀ t s a b, s.1 = {a, b} → IsLinkLabel w (edgeLabel w t s) →
        p ∈ Set.range (edgePath (tri w φ) (not_ideal w φ) t a b) → p ∈ linkSet w φ := by
      rintro t ⟨_, hs'⟩ a b rfl hℓ hp
      exact ⟨t, a, b, hs', (edge_mem_linkEdges_iff w φ hgen t _).2 hℓ, hp⟩
    rintro (⟨e, hc, hp⟩ | hp | ⟨h, hc, hp⟩)
    · exact intro' _ _ _ _ e23 (by rw [hedge]; exact hc) hp
    · exact intro' _ _ _ _ e01 (by rw [houter]; trivial) hp
    · exact intro' _ _ _ _ (pairEdge_polePair _ _)
        (by rw [edgeLabel_poleSegment]; exact isLinkLabel_poleLabel w hc) hp

/-- Vertices with one number are one point. -/
theorem corner_eq_of_code_eq {t t' : Tet w} {a a' : Fin 4}
    (h : code w t a = code w t' a') :
    corner (tri w φ) (not_ideal w φ) t a = corner (tri w φ) (not_ideal w φ) t' a' := by
  let P : (tri w φ).Vertex → M := Quot.lift
    (fun x => corner (tri w φ) (not_ideal w φ) x.1.1 x.1.2) fun x y ⟨f, h1, h2, h3⟩ => by
      refine congrArg φ (Quot.sound ⟨f, h1, ?_, ?_, ?_⟩)
      · exact Pi.single_eq_of_ne (Ne.symm h2) 1
      · rw [h3]
      · rw [h3]
        funext k
        simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]
  refine congrArg P (?_ : vertexAt w φ t a = vertexAt w φ t' a')
  have c₀ : Fin w.length := by
    rcases t with k | ⟨e, s⟩
    exacts [k.1, e.1]
  rw [vertexAt_eq_standard w φ hgen c₀ t a, vertexAt_eq_standard w φ hgen c₀ t' a']
  simp only [h]

/-- Every vertex is on the link. -/
theorem corner_mem_linkSet (hn : 2 ≤ n) (t : Tet w) (a : Fin 4) :
    corner (tri w φ) (not_ideal w φ) t a ∈ linkSet w φ := by
  obtain ⟨c₀, h₀⟩ := hgen 0 (by omega)
  rw [mem_linkSet_iff w φ hgen h₀]
  have left : ∀ (t' : Tet w) (x y : Fin 4), code w t a = code w t' x →
      corner (tri w φ) (not_ideal w φ) t a ∈
        Set.range (edgePath (tri w φ) (not_ideal w φ) t' x y) := fun t' x y h =>
    ⟨0, (edgePath (tri w φ) (not_ideal w φ) t' x y).source.trans
      (corner_eq_of_code_eq w φ hgen h).symm⟩
  have right : ∀ (t' : Tet w) (x y : Fin 4), code w t a = code w t' y →
      corner (tri w φ) (not_ideal w φ) t a ∈
        Set.range (edgePath (tri w φ) (not_ideal w φ) t' x y) := fun t' x y h =>
    ⟨1, (edgePath (tri w φ) (not_ideal w φ) t' x y).target.trans
      (corner_eq_of_code_eq w φ hgen h).symm⟩
  by_cases h0 : code w t a = 0
  · exact Or.inr (Or.inl (left _ _ _ (h0.trans (code_zero_one w _).1.symm)))
  by_cases h1 : code w t a = 1
  · exact Or.inr (Or.inl (right _ _ _ (h1.trans (code_zero_one w _).2.symm)))
  have hlt := code_lt w t a
  set c : Fin w.length := ⟨(code w t a - 2) / 2, by omega⟩
  set h := cornerEnd w (c, false, false) (code w t a % 2 == 1)
  have hcode : code w t a = endCode w h := by
    simp only [endCode, h, isOver_cornerEnd, cornerEnd_fst, c]
    rcases Nat.mod_two_eq_zero_or_one (code w t a) with h2 | h2 <;> simp [h2] <;> omega
  have hplace : endCode w h = code w (.inr (edgeAt w h, false))
      (pointPlace (h.2.1 == reversed w (edgeAt w h))) := by
    rw [← code_edgeAt w h false, pointPlace]
  by_cases hc : isCut w (edgeAt w h) = true
  · exact Or.inr (Or.inr ⟨h, hc, right _ _ _ (hcode.trans hplace)⟩)
  · refine Or.inl ⟨edgeAt w h, by simpa using hc, ?_⟩
    cases hb : (h.2.1 == reversed w (edgeAt w h)) <;> rw [hb] at hplace
    · exact left _ _ _ (hcode.trans hplace)
    · exact right _ _ _ (hcode.trans hplace)

omit hgen

/-- The translation by `x`. -/
def translationSL (x : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The class of the translation to the parameter of a vertex. -/
def frame (a : ℕ → ℝ) (v : ℕ) : PSL2 := QuotientGroup.mk (translationSL (a v))

/-- The coboundary of the parameters. -/
def cocycle (a : ℕ → ℝ) (t : Tet w) (i j : Fin 4) : PSL2 :=
  (frame a (code w t i))⁻¹ * frame a (code w t j)

/-- The value on an edge moves `(0, 1)` to the difference of the parameters, up to sign. -/
theorem exists_moveVec_cocycle (a : ℕ → ℝ) (t : Tet w) (i j : Fin 4) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ moveVec (cocycle w a t i j) ![0, 1] =
      ε • ![(a (code w t j) : ℂ) - a (code w t i), 1] := by
  obtain ⟨ε, hε, e⟩ := exists_sq_eq_one_coe_eq_smul
    (A := (translationSL (a (code w t i)))⁻¹ * translationSL (a (code w t j)))
    (B := Quotient.out (cocycle w a t i j)) (by
      rw [QuotientGroup.out_eq']; rfl)
  refine ⟨ε, hε, ?_⟩
  rw [moveVec, e, Matrix.smul_mulVec]
  congr 1
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  ext k
  fin_cases k <;>
    simp [translationSL, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, sub_eq_add_neg]

/-- The coboundary represents the trivial character. -/
theorem represents_cocycle (a : ℕ → ℝ) {x₀ : M} : Represents (tri w φ) (not_ideal w φ) (cocycle w a)
    (1 : FundamentalGroup M x₀ →* PSL2) :=
  ⟨fun p _ => QuotientGroup.mk (translationSL (interpolate w φ (fun v => (a v : ℂ)) p)),
    fun t i j _ => by
      dsimp only
      rw [interpolate_corner w φ _ t i, interpolate_corner w φ _ t j]
      exact (mul_inv_cancel_left _ _).symm,
    fun _ _ _ => by simp⟩

/-- The complex of a closed braid as a charged D-triangulation with trivial character. -/
def dTriangulation (hn : 2 ≤ n) (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) {a : ℕ → ℝ}
    (ha : IsGeneric w a) (x₀ : M) :
    DTriangulation M (linkSet w φ) (1 : FundamentalGroup M x₀ →* PSL2) where
  tri := tri w φ
  not_ideal := not_ideal w φ
  corner_ne := corner_ne w φ
  H := linkEdges w φ
  link_eq := rfl
  corner_mem := corner_mem_linkSet w φ hgen hn
  rank _ := 1
  isBranching f _ _ hb hc := perm_lt_perm_iff w f hb hc
  z := cocycle w a
  isCocycle := ⟨fun _ _ _ _ => by simp [cocycle, mul_assoc], fun f i j hi hj => by
    show (frame a (code w _ _))⁻¹ * frame a (code w _ _) = _
    exact congrArg₂ (fun u v => (frame a u)⁻¹ * frame a v) (code_perm w f hi) (code_perm w f hj)⟩
  represents := represents_cocycle w φ a
  ne_infty t j := by
    obtain ⟨ε, hε, e⟩ := exists_moveVec_cocycle w a t 0 j
    show moveVec (cocycle w a t 0 j) ![0, 1] 1 ≠ 0
    rw [e]
    intro h
    simp at h
    simp [h] at hε
  full t j k hjk := by
    obtain ⟨ε, hε, e⟩ := exists_moveVec_cocycle w a t 0 j
    obtain ⟨η, hη, e'⟩ := exists_moveVec_cocycle w a t 0 k
    show det2 (moveVec (cocycle w a t 0 j) ![0, 1]) (moveVec (cocycle w a t 0 k) ![0, 1]) ≠ 0
    rw [e, e', det2_smul_smul]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · rintro rfl; simp at hε
    · rintro rfl; simp at hη
    · simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul,
        sub_sub_sub_cancel_right]
      exact sub_ne_zero.2 fun h => hjk ((strictMono_code w t).injective
        (ha _ _ (code_lt w t j) (code_lt w t k) (by exact_mod_cast h)))
  charge := tetCharge w
  isIntegralCharge := isIntegralCharge w φ hgen hn

/-- The root of a bracket changes its sign with the bracket. -/
theorem edgeRoot_sign_mul {N : ℕ} (hN : Odd N) {ε : ℂ} (hε : ε ^ 2 = 1) (b : ℂ) :
    edgeRoot N (ε * b) = ε * edgeRoot N b := by
  have hε' : ε = 1 ∨ ε = -1 := sq_eq_one_iff.1 hε
  refine eq_of_sq_eq_of_pow_eq hN ?_ ?_
  · rw [mul_pow, edgeRoot_sq, edgeRoot_sq, hε, one_mul, mul_pow, hε, one_mul]
  · rw [edgeRoot_pow hN, sign_mul_pow hN hε', edgeRoot_pow hN]

/-- The roots of the idealization are those of the complex, up to a common factor. -/
theorem exists_numeratorRoot_eq (hn : 2 ≤ n) (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)
    {a : ℕ → ℝ} (ha : IsGeneric w a) (x₀ : M) {N : ℕ} (hN : Odd N) (t : Tet w) :
    ∃ l : ℂ, l ≠ 0 ∧ numeratorRoot (dTriangulation w φ hn hgen ha x₀) N t =
      fun i => l * roots w N a t i := by
  set T := dTriangulation w φ hn hgen ha x₀
  choose ε hε e using fun j => exists_moveVec_cocycle w a t 0 j
  have hd : T.denominator t ^ (N : ℂ)⁻¹ ≠ 0 := (Complex.cpow_ne_zero_iff).2
    (Or.inl (Finset.prod_ne_zero_iff.2 fun k _ => T.ne_infty t k))
  have hε0 : ∀ j, ε j ≠ 0 := fun j h => by simpa [h] using hε j
  have hr : ∀ j k, edgeRoot N (det2 (moveVec (cocycle w a t 0 j) ![0, 1])
      (moveVec (cocycle w a t 0 k) ![0, 1])) =
      -(ε j * ε k) * edgeRoot N ((a (code w t k) - a (code w t j) : ℝ) : ℂ) := fun j k => by
    rw [← edgeRoot_sign_mul hN (by rw [neg_sq, mul_pow, hε, hε, one_mul]), e, e, det2_smul_smul]
    congr 1
    simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  refine ⟨ε 0 * ε 1 * ε 2 * ε 3 / T.denominator t ^ (N : ℂ)⁻¹,
    div_ne_zero (by simp [hε0]) hd, ?_⟩
  rw [numeratorRoot_eq_quadRoot_div T hN t]
  funext i
  show quadRoot N (fun k => moveVec (cocycle w a t 0 k) ![0, 1]) i / _ = _
  rw [div_mul_eq_mul_div]
  refine congrArg (· / T.denominator t ^ (N : ℂ)⁻¹) ?_
  fin_cases i <;> simp [quadRoot, roots, hr] <;> ring

/-- **The state sum is the value of the complex**, when the signs are those of the complex. -/
theorem stateSum_dTriangulation (hn : 2 ≤ n) (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)
    {a : ℕ → ℝ} (ha : IsGeneric w a) (x₀ : M) (N : ℕ) [NeZero N] (hN : Odd N)
    (μ : TopManifold.ROrientation ℤ 3 M)
    (hpos : ∀ t : Tet w, IsPositive (dTriangulation w φ hn hgen ha x₀) μ t ↔ isPos w t = true) :
    stateSum (dTriangulation w φ hn hgen ha x₀) N μ = value w N a := by
  set T := dTriangulation w φ hn hgen ha x₀ with hT
  obtain ⟨c₀, -⟩ := hgen 0 (by omega)
  have hterm : ∀ (σ : Face w → ZMod N) (t : Tet w),
      symDilog N (T.chargedTetrahedron μ t) (T.roots N μ t) (σ (T.oppositeFace t 3))
        (σ (T.oppositeFace t 1)) (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0))
        (T.turn N μ t) = weight w N a σ t := fun σ t => by
    obtain ⟨l, hl, hroot⟩ := exists_numeratorRoot_eq w φ hn hgen ha x₀ hN t
    rw [symDilog_eq]
    rw [T.turn_roots N μ t, hroot]
    show dilogEntry N _ _ (tetCharge w t (T.orderedEdge t 0 1 (by decide)))
      (tetCharge w t (T.orderedEdge t 1 2 (by decide))) (σ (face w t 3)) (σ (face w t 1))
      (σ (face w t 2)) (σ (face w t 0)) = _
    have hk : ∀ j k (hjk : j ≠ k) (p : Fin 3 × Bool), (pairEdge p).1 = {j, k} →
        tetCharge w t (T.orderedEdge t j k hjk) = charge w t p.1 := fun j k hjk p hp => by
      rw [show T.orderedEdge t j k hjk = pairEdge p from Subtype.ext hp.symm, tetCharge,
        show edgePair (pairEdge p) = p from edgePair.right_inv p]
    rw [hk 0 1 _ (0, true) rfl, hk 1 2 _ (1, false) rfl, dilogEntry_smul _ hl, weight]
    congr! 1
    exact (T.index_chargedTetrahedron_eq_one_iff μ t).trans (hpos t)
  rw [value, stateSum,
    show Nat.card T.tri.Vertex = 2 + 2 * w.length from card_vertex w φ hgen c₀]
  congr 1
  refine Finset.sum_congr (Finset.ext fun σ =>
    iff_of_true (@Finset.mem_univ _ (_) σ) (@Finset.mem_univ _ (_) σ)) fun σ _ => ?_
  exact Finset.prod_congr rfl fun t _ => hterm σ t

end QuantumHyperbolic.BraidComplex

end
