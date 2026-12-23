/-
The value of the bands glued from a system of pieces.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.RibbonSurgery.Contraction
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystem

/-!
# The value of the bands glued from a system of pieces

A *transport* of strips gives every strip a `2 × 2` matrix, the transposed one to the strip run
backwards and the product to a strip cut in two, and the values of a closed band and of a band
with ends are the trace and the entry `0 0` of its matrix.  Then the bands glued from a system of
pieces have as the product of their values the contraction of the matrices of the pieces
(`Skein.RibbonSurgery.exists_isBandSystem_prod_eq_contraction`).

## Main definitions

* `Skein.RibbonSurgery.IsStrip J T S ℓ`: a strip in the set `T`.
* `Skein.RibbonSurgery.IsStripTransport J T K kv av`: a transport with the band values `kv`, `av`.

## Main statements

* `Skein.RibbonSurgery.exists_isBandSystem_prod_eq_contraction`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

universe u

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] (T : Set M) {A : Type*} [CommRing A]

/-- The map `S` is a strip of length `ℓ` in `T`: smooth and immersed on `[0, ℓ] × [-1, 1]`, it
maps this rectangle into `T` and meets the boundary at most on its two ends. -/
structure IsStrip (S : ℝ × ℝ → M) (ℓ : ℝ) : Prop where
  /-- The length is positive. -/
  pos : 0 < ℓ
  /-- The strip is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ S (Icc 0 ℓ ×ˢ Icc (-1) 1)
  /-- The strip is immersed. -/
  injective_mfderivWithin : ∀ z ∈ Icc 0 ℓ ×ˢ Icc (-1 : ℝ) 1,
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J S (Icc 0 ℓ ×ˢ Icc (-1) 1) z)
  /-- The strip lies in `T`. -/
  mapsTo : MapsTo S (Icc 0 ℓ ×ˢ Icc (-1) 1) T
  /-- Between its ends the strip is off the boundary. -/
  notMem_boundary : ∀ x ∈ Ioo 0 ℓ, ∀ t ∈ Icc (-1 : ℝ) 1, S (x, t) ∉ J.boundary M

/-- The matrices `K S ℓ` form a *transport* of the strips in `T`, with the values `kv` and `av` of
bands: they see a strip on its rectangle only, a strip run backwards has the transposed matrix,
a strip cut in two the product, and the values of a closed band and of a band with ends, read at
constant speed, are the trace and the entry `0 0`. -/
structure IsStripTransport (K : (ℝ × ℝ → M) → ℝ → Matrix (Fin 2) (Fin 2) A)
    (kv av : (ℝ × ℝ → M) → A) : Prop where
  /-- A strip matters on its rectangle only. -/
  congr : ∀ S S' ℓ, IsStrip J T S ℓ → EqOn S S' (Icc 0 ℓ ×ˢ Icc (-1) 1) → K S ℓ = K S' ℓ
  /-- Running a strip backwards transposes its matrix. -/
  transpose : ∀ S ℓ, IsStrip J T S ℓ → K (fun q => S (ℓ - q.1, q.2)) ℓ = (K S ℓ)ᵀ
  /-- The matrices multiply along a strip. -/
  mul : ∀ S a b, 0 < a → 0 < b → IsStrip J T S (a + b) →
    K S (a + b) = K S a * K (fun q => S (a + q.1, q.2)) b
  /-- The value of a closed band is the trace. -/
  closed : ∀ b, IsBandFamily J (fun _ : Fin 1 => b) → MapsTo b (univ ×ˢ Icc (-1) 1) T →
    ∀ ℓ, 0 < ℓ → (K (fun q => b (q.1 / ℓ, q.2)) ℓ).trace = kv b
  /-- The value of a band with ends is the entry `0 0`. -/
  entry : ∀ b, IsBandSystem J (Fin.elim0 : Fin 0 → ℝ × ℝ → M) (fun _ : Fin 1 => b) →
    MapsTo b bandRect T → ∀ ℓ, 0 < ℓ → K (fun q => b (q.1 / ℓ, q.2)) ℓ 0 0 = av b

variable {J T} {P : Type u} {R : P → ℝ × ℝ → M} {ℓ : P → ℝ}
  {mate : P × Bool → Option (P × Bool)} {ρ : ℝ}

/-- The pieces of a system of pieces in `T` are strips in `T`. -/
theorem IsPieceSystem.isStrip (h : IsPieceSystem J R ℓ mate ρ)
    (hT : ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ⊆ T) (p : P) : IsStrip J T (R p) (ℓ p) := by
  refine ⟨h.len_pos p, h.contMDiffOn p, h.injective_mfderivWithin p,
    fun z hz => hT (mem_iUnion.2 ⟨p, mem_image_of_mem _ hz⟩), fun x hx t ht hb => ?_⟩
  obtain ⟨β, -, hxβ⟩ := (h.mem_boundary_iff p x (Ioo_subset_Icc_self hx) t ht).1 hb
  cases β <;> simp [endPos] at hxβ <;> linarith [hx.1, hx.2]

variable [IsManifold J ∞ M] {K : (ℝ × ℝ → M) → ℝ → Matrix (Fin 2) (Fin 2) A}
  {kv av : (ℝ × ℝ → M) → A}

omit [IsManifold J ∞ M] in
/-- One closed band of a family is a family. -/
private theorem isBandFamily_single {n : ℕ} {c : Fin n → ℝ × ℝ → M} (h : IsBandFamily J c)
    (i : Fin n) : IsBandFamily J (fun _ : Fin 1 => c i) :=
  IsBandFamily.reindex h (σ := fun _ : Fin 1 => i) fun _ _ _ => Subsingleton.elim _ _

omit [IsManifold J ∞ M] in
/-- One band with ends of a system is a system. -/
private theorem isBandSystem_single {n m : ℕ} {c : Fin n → ℝ × ℝ → M}
    {a : Fin m → ℝ × ℝ → M} (h : IsBandSystem J c a) (j : Fin m) :
    IsBandSystem J (Fin.elim0 : Fin 0 → ℝ × ℝ → M) (fun _ : Fin 1 => a j) := by
  obtain ⟨-, hs, himm, hinj, hbd, -⟩ := h
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun _ => hs j, fun _ => himm j,
    fun k k' p hp p' hp' e => ⟨Subsingleton.elim k k', (hinj j j p hp p' hp' e).2⟩,
    fun _ => hbd j, ?_⟩
  rw [disjoint_left]
  rintro x ⟨i, -⟩
  exact i.elim0

open Classical in
/-- The bands of a system of pieces in normal form. -/
private theorem prod_eq_contraction_of_self [Fintype P] (hK : IsStripTransport J T K kv av)
    (h : IsPieceSystem J R ℓ mate ρ) (hT : ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ⊆ T)
    (hself : ∀ e e', mate e = some e' → e'.1 = e.1) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M), IsBandSystem J c a ∧
      bandSystemSet c a = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      (∀ p, ∃ (k : Fin n ⊕ Fin m) (s₀ w : ℝ), w ≠ 0 ∧
        ∀ x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
          (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
          s₀ + w * x ∈ coreDom (n := n) (m := m) k ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c a k (s₀ + w * x, t) = R p (x, t)) ∧
      (∀ (j : Fin m) (η : Bool), ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      (∀ e, mate e = none → ∃ (j : Fin m) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      (∏ i, kv (c i)) * (∏ j, av (a j)) = contraction mate fun p => K (R p) (ℓ p) := by
  obtain ⟨n, m, c, a, hsys, ⟨ec, ea, hc, ha⟩, hset, hwin, hends, hends'⟩ :=
    exists_bands_of_forall_mate_self h hself
  have hcases : ∀ p, (∀ β, mate (p, β) = none) ∨ ∀ β, mate (p, β) = some (p, !β) := fun p => by
    by_cases hp : ∃ β, mate (p, β) ≠ none
    · obtain ⟨β, hβ⟩ := hp
      exact Or.inr (h.mate_eq_of_ne_none hself hβ)
    · exact Or.inl fun β => not_not.1 fun hne => hp ⟨β, hne⟩
  have hst := fun p => h.isStrip hT p
  have hkv : ∀ i, kv (c i) = (K (R (ec i).1) (ℓ (ec i).1)).trace := fun i => by
    rw [← hK.closed (c i) (isBandFamily_single hsys.1 i) ?_ _ (hst _).pos]
    · refine congrArg Matrix.trace (hK.congr _ _ _ (hst _) ?_).symm
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact (hc i x t ⟨by linarith [hx.1, h.rho_pos], by linarith [hx.2, h.rho_pos]⟩
        (abs_le.2 ht)).symm
    · rintro ⟨s, t⟩ ⟨-, ht⟩
      exact hT (hset ▸ Or.inl ⟨i, s, t, abs_le.2 ht, rfl⟩)
  have hav : ∀ j, av (a j) = K (R (ea j).1) (ℓ (ea j).1) 0 0 := fun j => by
    rw [← hK.entry (a j) (isBandSystem_single hsys j) ?_ _ (hst _).pos]
    · exact congrFun₂ (hK.congr _ _ _ (hst _) fun z _ => (ha j z.1 z.2).symm).symm 0 0
    · intro z hz
      exact hT (hset ▸ Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hz⟩))
  refine ⟨n, m, c, a, hsys, hset, hwin, hends, hends', ?_⟩
  rw [contraction_eq_prod hcases, ← Fintype.prod_subtype_mul_prod_subtype
    (fun p => mate (p, false) ≠ none),
    Fintype.prod_equiv ec (fun i => kv (c i))
      (fun p => (K (R p.1) (ℓ p.1)).trace) hkv]
  refine congrArg₂ (· * ·) (Fintype.prod_congr _ _ fun p => (if_neg p.2).symm) ?_
  let e' : {p // mate (p, false) = none} ≃ {p // ¬mate (p, false) ≠ none} :=
    Equiv.subtypeEquivRight fun p => not_not.symm
  exact Fintype.prod_equiv (ea.trans e') _ _ fun j =>
    (hav j).trans (if_pos (ea j).2 (t := K (R (ea j).1) (ℓ (ea j).1) 0 0)).symm

/-- **The value of the bands glued from pieces.**  A finite system of pieces in `T` is swept out
by a system of bands, with the same windows and ends as in
`Skein.RibbonSurgery.exists_isBandSystem_of_isPieceSystem`, whose values multiply to the
contraction of the matrices of the pieces. -/
theorem exists_isBandSystem_prod_eq_contraction (hK : IsStripTransport J T K kv av) [Fintype P]
    (h : IsPieceSystem J R ℓ mate ρ) (hT : ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ⊆ T) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M), IsBandSystem J c a ∧
      bandSystemSet c a = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      (∀ p, ∃ (k : Fin n ⊕ Fin m) (s₀ w : ℝ), w ≠ 0 ∧
        ∀ x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
          (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
          s₀ + w * x ∈ coreDom (n := n) (m := m) k ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c a k (s₀ + w * x, t) = R p (x, t)) ∧
      (∀ (j : Fin m) (η : Bool), ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      (∀ e, mate e = none → ∃ (j : Fin m) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      (∏ i, kv (c i)) * (∏ j, av (a j)) = contraction mate fun p => K (R p) (ℓ p) := by
  induction hN : Fintype.card P using Nat.strong_induction_on generalizing P R ℓ mate with
  | _ N ih =>
    classical
    by_cases hself : ∀ e e', mate e = some e' → e'.1 = e.1
    · exact prod_eq_contraction_of_self hK h hT hself
    push Not at hself
    obtain ⟨⟨p, β⟩, ⟨q, γ⟩, he, hne⟩ := hself
    have hpq : p ≠ q := fun hc => hne hc.symm
    let f : P → Bool := fun r => if r = p then !β else if r = q then γ else false
    have hfp : f p = !β := if_pos rfl
    have hfq : f q = γ := by simp [f, hpq.symm]
    have hm : flipMate f mate (p, true) = some (q, false) := by
      have e1 : flipEnd f (p, true) = (p, β) := by simp [flipEnd, hfp]
      have e2 : flipEnd f (q, γ) = (q, false) := by simp [flipEnd, hfq]
      rw [flipMate, e1, he, Option.map_some, e2]
    have hflip := h.flip f
    have h' := hflip.isPieceSystem_joinPiece hpq hm
    have hsub := (isSubdivision_flipPiece (ρ := ρ) f).trans
      (hflip.isSubdivision_joinPiece hpq hm)
    have hT' : ⋃ r, joinPiece (flipPiece f R ℓ) ℓ p q r ''
        (Icc 0 (joinLen ℓ p q r) ×ˢ Icc (-1) 1) ⊆ T := hsub.1.subset.trans hT
    have hcard : Fintype.card {r : P // r ≠ q} < N :=
      hN ▸ Fintype.card_subtype_lt (x := q) (fun hc => hc rfl)
    obtain ⟨n, m, c, a, hsys, hset, hwin, hends, hends', hval⟩ := ih _ hcard h' hT' rfl
    obtain ⟨hU, hw₁, hfree, hfree'⟩ := hsub
    refine ⟨n, m, c, a, hsys, hset.trans hU, fun r => ?_, fun j η => ?_, fun e hem => ?_, ?_⟩
    · obtain ⟨r', x₀, w₀, hw₀, hr'⟩ := hw₁ r
      obtain ⟨k, s₀, w, hw0, hk⟩ := hwin r'
      have hw₀0 : w₀ ≠ 0 := by
        rintro rfl
        simp at hw₀
      refine ⟨k, s₀ + w * x₀, w * w₀, mul_ne_zero hw0 hw₀0, fun x hx hx' => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hr' x hx hx'
      obtain ⟨h4, h5⟩ := hk _ h1 h2
      have hrw : s₀ + w * x₀ + w * w₀ * x = s₀ + w * (x₀ + w₀ * x) := by ring
      rw [hrw]
      exact ⟨h4, fun t ht => (h5 t ht).trans (h3 t ht)⟩
    · obtain ⟨e', he', hj⟩ := hends j η
      obtain ⟨e, hem, hje⟩ := hfree e' he'
      exact ⟨e, hem, fun t ht => (hj t ht).trans (hje t ht)⟩
    · obtain ⟨e', he', hje⟩ := hfree' e hem
      obtain ⟨j, η, hj⟩ := hends' e' he'
      exact ⟨j, η, fun t ht => (hj t ht).trans (hje t ht)⟩
    -- the contraction
    have hflipT : ⋃ r, flipPiece f R ℓ r '' (Icc 0 (ℓ r) ×ˢ Icc (-1) 1) ⊆ T :=
      (isSubdivision_flipPiece (ρ := ρ) (mate := mate) f).1.subset.trans hT
    have hKflip : (fun r => K (flipPiece f R ℓ r) (ℓ r)) =
        fun r => if f r then (K (R r) (ℓ r))ᵀ else K (R r) (ℓ r) := funext fun r => by
      cases hr : f r
      · exact congrArg (K · _) (funext fun ⟨x, t⟩ => by simp [flipPiece_apply, hr])
      · refine Eq.trans ?_ (hK.transpose _ _ (h.isStrip hT r))
        exact congrArg (K · _) (funext fun ⟨x, t⟩ => by simp [flipPiece_apply, hr])
    have hKjoin : (fun r => K (joinPiece (flipPiece f R ℓ) ℓ p q r) (joinLen ℓ p q r)) =
        fun r : {r : P // r ≠ q} => if r.1 = p then
          K (flipPiece f R ℓ p) (ℓ p) * K (flipPiece f R ℓ q) (ℓ q)
        else K (flipPiece f R ℓ r.1) (ℓ r.1) := funext fun r => by
      by_cases hr : r.1 = p
      · have hs := h'.isStrip hT' r
        rw [show joinPiece (flipPiece f R ℓ) ℓ p q r = joinStrip (flipPiece f R ℓ) ℓ p q from
          if_pos hr, show joinLen ℓ p q r = ℓ p + ℓ q from if_pos hr] at hs ⊢
        rw [if_pos hr, hK.mul _ _ _ (h.len_pos p) (h.len_pos q) hs]
        refine congrArg₂ (· * ·) (hK.congr _ _ _ (hflip.isStrip hflipT p) ?_).symm
          (hK.congr _ _ _ (hflip.isStrip hflipT q) ?_).symm
        · rintro ⟨x, t⟩ ⟨hx, ht⟩
          exact (hflip.joinStrip_eq_left hm (by linarith [hx.2, h.rho_pos]) (abs_le.2 ht)).symm
        · rintro ⟨x, t⟩ ⟨hx, ht⟩
          show _ = joinStrip (flipPiece f R ℓ) ℓ p q (ℓ p + x, t)
          rw [hflip.joinStrip_eq_right hm (by linarith [hx.1, h.rho_pos]) (abs_le.2 ht),
            add_sub_cancel_left]
      · rw [if_neg hr, show joinPiece (flipPiece f R ℓ) ℓ p q r = flipPiece f R ℓ r.1 from
          if_neg hr, show joinLen ℓ p q r = ℓ r.1 from if_neg hr]
    rw [hval, hKjoin, contraction_join (K := fun r => K (flipPiece f R ℓ r) (ℓ r)) hpq hm
      hflip.mate_symm, hKflip, contraction_flip]

end RibbonSurgery

end Skein

end
