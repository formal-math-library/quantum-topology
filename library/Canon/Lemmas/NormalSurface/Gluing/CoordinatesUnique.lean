/-
The piece coordinates of a surface are determined by it.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations

/-!
# Uniqueness of piece coordinates

Pieces are connected, closed and nonempty, so disjoint finite families of pieces with the same
union are the same family, and the type of a piece is told by its crossings on the six edges.
-/

open Set

namespace NormalSurface

/-- A piece is nonempty, closed and connected. -/
theorem isPieceOfType_topology {k : Fin 10} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsPieceOfType k D) : D.Nonempty ∧ IsClosed D ∧ IsPreconnected D := by
  induction k using Fin.addCases (m := 7) (n := 3) with
  | left k =>
    rw [show Fin.castAdd 3 k = k.castLE (by norm_num) from rfl, isPieceOfType_disc] at h
    have hD : IsNormalDisc D := h.isNormalDisc
      (by fin_cases k <;> simp [separatedCorners]) (by fin_cases k <;> decide)
    refine ⟨hD.nonempty, hD.isClosed, ?_⟩
    obtain ⟨φ, c, -, -, -, rfl⟩ := h
    refine IsPreconnected.image ?_ _ φ.continuous.continuousOn
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' {x : stdSimplex ℝ (Fin 4) | affineValue c x = 0} =
        stdSimplex ℝ (Fin 4) ∩ {v | ∑ i, c i * v i = 0} := by
      ext v
      exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun hv => ⟨⟨v, hv.1⟩, hv.2, rfl⟩⟩
    rw [himg]
    refine ((convex_stdSimplex ℝ (Fin 4)).inter ?_).isPreconnected
    intro u hu v hv p q _ _ _
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib] at hu hv ⊢
    rw [show ∑ i, c i * (p * u i) = p * ∑ i, c i * u i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
      show ∑ i, c i * (q * v i) = q * ∑ i, c i * v i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hu, hv]
    simp
  | right k =>
    rw [isPieceOfType_octagon] at h
    have ho : IsOctagon D := ⟨_, h⟩
    obtain ⟨p, hp⟩ := ho.inter_edgeOf_nonempty (show (0 : Fin 4) ≠ 1 by decide)
    refine ⟨⟨p, hp.1⟩, ?_, ho.isPreconnected⟩
    obtain ⟨φ, -, rfl⟩ := h
    refine φ.isClosedMap _ (isClosed_eq ?_ continuous_const)
    have hc : ∀ i, Continuous fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    exact ((((hc _).pow 2).add ((hc _).pow 2)).sub ((hc _).pow 2) |>.sub ((hc _).pow 2)).sub
      (continuous_const.mul (((hc _).mul (hc _)).sub ((hc _).mul (hc _))))

/-- A piece has only one type. -/
theorem IsPieceOfType.unique {k l : Fin 10} {D : Set (stdSimplex ℝ (Fin 4))}
    (hk : IsPieceOfType k D) (hl : IsPieceOfType l D) : k = l := by
  refine (by decide : ∀ k l : Fin 10, (∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    arcNumber k a b + arcNumber k a c = arcNumber l a b + arcNumber l a c) → k = l) k l
    fun a b c hab hac hbc => ?_
  exact_mod_cast (encard_inter_edgeOf hk hab hac hbc).symm.trans
    (encard_inter_edgeOf hl hab hac hbc)

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- Two systems of pieces of one surface in a tetrahedron have each piece in common. -/
theorem exists_eq_of_hasPieceCoordinates {t : τ} {S : Set g.space} {m m' : Fin 10 → ℕ}
    {D : (Σ k, Fin (m k)) → Set (stdSimplex ℝ (Fin 4))}
    {D' : (Σ k, Fin (m' k)) → Set (stdSimplex ℝ (Fin 4))}
    (hD : ∀ p, IsPieceOfType p.1 (D p)) (hD' : ∀ p, IsPieceOfType p.1 (D' p))
    (hdisj : Pairwise fun p q => Disjoint (D p) (D q))
    (hdisj' : Pairwise fun p q => Disjoint (D' p) (D' q))
    (hpart : g.tetrahedronPart t S = ⋃ p, D p) (hpart' : g.tetrahedronPart t S = ⋃ p, D' p)
    (p : Σ k, Fin (m k)) : ∃ q, D p = D' q := by
  have key : ∀ {n n' : Fin 10 → ℕ} {E : (Σ k, Fin (n k)) → Set (stdSimplex ℝ (Fin 4))}
      {E' : (Σ k, Fin (n' k)) → Set (stdSimplex ℝ (Fin 4))},
      (∀ p, IsPieceOfType p.1 (E p)) → (∀ p, IsPieceOfType p.1 (E' p)) →
      (Pairwise fun p q => Disjoint (E' p) (E' q)) → (⋃ p, E p) = (⋃ p, E' p) →
      ∀ p, ∃ q, E p ⊆ E' q := by
    intro n n' E E' hE hE' hdE hU p
    obtain ⟨⟨y, hy⟩, -, hconn⟩ := isPieceOfType_topology (hE p)
    have hy' : y ∈ ⋃ q, E' q := hU ▸ mem_iUnion_of_mem p hy
    obtain ⟨q, hq⟩ := mem_iUnion.1 hy'
    refine ⟨q, ?_⟩
    have hcover : E p ⊆ E' q ∪ ⋃ r ∈ ({q}ᶜ : Set _), E' r := fun z hz => by
      have hz' : z ∈ ⋃ q, E' q := hU ▸ mem_iUnion_of_mem p hz
      obtain ⟨r, hr⟩ := mem_iUnion.1 hz'
      by_cases hrq : r = q
      · exact Or.inl (hrq ▸ hr)
      · exact Or.inr (mem_biUnion hrq hr)
    have hclosed : IsClosed (⋃ r ∈ ({q}ᶜ : Set _), E' r) :=
      (toFinite _).isClosed_biUnion fun r _ => (isPieceOfType_topology (hE' r)).2.1
    by_contra hne
    obtain ⟨z, hz, hzq⟩ := not_subset.1 hne
    obtain ⟨w, -, hwq, hwr⟩ := isPreconnected_closed_iff.1 hconn _ _
      (isPieceOfType_topology (hE' q)).2.1 hclosed hcover ⟨y, hy, hq⟩
      ⟨z, hz, (hcover hz).resolve_left hzq⟩
    obtain ⟨r, hrq, hr⟩ := mem_iUnion₂.1 hwr
    exact disjoint_left.1 (hdE hrq) hr hwq
  obtain ⟨q, hq⟩ := key hD hD' hdisj' (hpart.symm.trans hpart') p
  obtain ⟨r, hr⟩ := key hD' hD hdisj (hpart'.symm.trans hpart) q
  obtain rfl : r = p := by
    by_contra hne
    obtain ⟨y, hy⟩ := (isPieceOfType_topology (hD p)).1
    exact disjoint_left.1 (hdisj hne) (hr (hq hy)) hy
  exact ⟨q, hq.antisymm hr⟩

/-- The piece coordinates of a surface are unique. -/
theorem HasPieceCoordinates.unique {S : Set g.space} {x y : τ × Fin 10 → ℕ}
    (hx : g.HasPieceCoordinates S x) (hy : g.HasPieceCoordinates S y) : x = y := by
  funext ⟨t, k⟩
  obtain ⟨D, hD, hdisj, hpart⟩ := hx t
  obtain ⟨D', hD', hdisj', hpart'⟩ := hy t
  have key : ∀ {m m' : Fin 10 → ℕ} {E : (Σ k, Fin (m k)) → Set (stdSimplex ℝ (Fin 4))}
      {E' : (Σ k, Fin (m' k)) → Set (stdSimplex ℝ (Fin 4))},
      (∀ p, IsPieceOfType p.1 (E p)) → (∀ p, IsPieceOfType p.1 (E' p)) →
      (Pairwise fun p q => Disjoint (E p) (E q)) → (Pairwise fun p q => Disjoint (E' p) (E' q)) →
      g.tetrahedronPart t S = (⋃ p, E p) → g.tetrahedronPart t S = (⋃ p, E' p) →
      m k ≤ m' k := by
    intro m m' E E' hE hE' hd hd' hp hp'
    have hex : ∀ i : Fin (m k), ∃ j : Fin (m' k), E ⟨k, i⟩ = E' ⟨k, j⟩ := fun i => by
      obtain ⟨⟨l, j⟩, hj⟩ := g.exists_eq_of_hasPieceCoordinates hE hE' hd hd' hp hp' ⟨k, i⟩
      obtain rfl : k = l := (hE ⟨k, i⟩).unique (hj ▸ hE' ⟨l, j⟩)
      exact ⟨j, hj⟩
    choose f hf using hex
    refine (Fintype.card_fin (m k)).symm.le.trans
      ((Fintype.card_le_of_injective f fun i j e => ?_).trans (Fintype.card_fin _).le)
    by_contra hne
    obtain ⟨z, hz⟩ := (isPieceOfType_topology (hE ⟨k, i⟩)).1
    exact disjoint_left.1 (hd fun h => hne (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) hz
      (by rw [hf j, ← e, ← hf i]; exact hz)
  exact (key hD hD' hdisj hdisj' hpart hpart').antisymm (key hD' hD hdisj' hdisj hpart' hpart)

end TetrahedralGluing
