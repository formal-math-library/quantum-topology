/-
The central exponents of the Chekhov–Fock algebra of a lifted triangulation of a punctured
surface.
-/
import Canon.Lemmas.QuantumTeichmuller.CoordinateChangeFamily
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Vertices
import Canon.Lemmas.Surface.EdgeFormKernel
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.QuantumTorus.RootOfUnity.Center

/-!
# The centre at a lifted triangulation of a punctured surface

Let an ideal triangulation `T` on the Farey set lie over a triangulation `T₀` of a surface of
type `(g, 0, p)`, and let `vtx` send a cusp to the vertex under it.  The weight `K w` of a vertex
`w` counts the ends of a lift of an edge that lie over `w`.  When `κ ^ 2` is a primitive `N`-th
root of unity with `N` odd, the central exponents of the Chekhov–Fock algebra of `T` are the
combinations modulo `N` of the weight `1` and the weights `K w` of all vertices but one, these
are independent modulo `N`, and the index of the central exponents is `(N ^ (3 g + p - 3)) ^ 2`
(Bonahon–Liu, Lemma 9 and Proposition 15, read on the lift).

## Main results

* `FareySet.IdealTriangulation.IsPatternUnder.mem_centralExponents_iff`: the central exponents.
* `FareySet.IdealTriangulation.IsPatternUnder.dvd_of_forall_dvd`: independence.
* `FareySet.IdealTriangulation.IsPatternUnder.index_centralExponents`: the index.
-/

open Skein Skein.QuantumTorus Surface.IdealRealization
open Surface (CornerGlued IsOfType)

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {g₀ p₀ n : ℕ}
  {T : IdealTriangulation G p cusp ι} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3} {vtx : C → Quot (CornerGlued T₀.side)}
  {K : Quot (CornerGlued T₀.side) → ι → ℤ}

/-- The numbers of ends over the vertices are the vertex weights of the surface pattern. -/
theorem IsPatternUnder.ends_eq [DecidableEq (Quot (CornerGlued T₀.side))]
    (h : T.IsPatternUnder T₀ π)
    (hvtx : ∀ v x y, IsCorner T.label v x y → vtx v = Quot.mk _ (π (v, x, y)))
    (hK : ∀ w (a b : C) (e : ι), T.label s(a, b) = some e →
      K w e = (if vtx a = w then 1 else 0) + (if vtx b = w then 1 else 0))
    (w : Quot (CornerGlued T₀.side)) (f : Fin n) (j : Fin 3) :
    K w (T₀.side f j) = (if Quot.mk (CornerGlued T₀.side) (f, j) = w then 1 else 0) +
      (if Quot.mk (CornerGlued T₀.side) (f, j + 1) = w then 1 else 0) := by
  obtain ⟨v, x, y, hc, hq⟩ := h.surjective (f, j)
  have hl := h.label_eq v x y hc
  rw [hq] at hl
  rw [hK w v x _ hl, hvtx v x y hc, hvtx x y v hc.rotate, h.map_rotate v x y hc, hq]

variable [Fintype ι]

/-- The edge form of a lifted triangulation is the edge form of the surface pattern. -/
theorem IsPatternUnder.edgeForm_eq (h : T.IsPatternUnder T₀ π) (a b : ι → ℤ) :
    T.edgeForm a b = Surface.edgeForm T₀.side a b := by
  classical
  rw [edgeForm_apply]
  conv_rhs => rw [← Finset.univ_sum_single a, ← Finset.univ_sum_single b]
  simp only [map_sum, AddMonoidHom.finsetSum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.adjacency_eq, Skein.ChekhovFock.edgeForm_single_single (m := a j) (n := b i)]
  ring

variable {k : Type*} [Field k] {κ : kˣ} {N : ℕ}

/-- A weight is a central exponent exactly when its pairings with all weights are divisible by
the order of `κ ^ 2`. -/
theorem mem_centralExponents_edgeFormInner_iff (hκ : IsPrimitiveRoot ((κ : k) ^ 2) N)
    (a : {j : ι // T.IsInnerEdge j} → ℤ) :
    a ∈ centralExponents κ T.edgeFormInner ↔ ∀ b, (N : ℤ) ∣ T.edgeFormInner a b := by
  have hκ' : IsPrimitiveRoot (κ ^ 2) N := by
    rw [← Units.val_pow_eq_pow_val] at hκ
    exact IsPrimitiveRoot.coe_units_iff.1 hκ
  refine mem_centralExponents.trans (forall_congr' fun b => ?_)
  have h1 : T.edgeFormInner b a = -T.edgeFormInner a b := T.edgeForm_antisymm _ _
  rw [h1, sub_neg_eq_add, ← two_mul, zpow_mul, zpow_ofNat, hκ'.zpow_eq_one_iff_dvd]

variable [DecidableEq (Quot (CornerGlued T₀.side))] [Fintype (Quot (CornerGlued T₀.side))]
  {w₀ : Quot (CornerGlued T₀.side)}
  (h : T.IsPatternUnder T₀ π)
  (hvtx : ∀ v x y, IsCorner T.label v x y → vtx v = Quot.mk _ (π (v, x, y)))
  (hK : ∀ w (a b : C) (e : ι), T.label s(a, b) = some e →
    K w e = (if vtx a = w then 1 else 0) + (if vtx b = w then 1 else 0))
include h hvtx hK

/-- **The central exponents of a lifted triangulation.** -/
theorem IsPatternUnder.mem_centralExponents_iff (hκ : IsPrimitiveRoot ((κ : k) ^ 2) N)
    (hN : Odd N) (a : {j : ι // T.IsInnerEdge j} → ℤ) :
    a ∈ centralExponents κ T.edgeFormInner ↔
      ∃ c : Option {w // w ≠ w₀} → ℤ, ∀ j, (N : ℤ) ∣
        a j - ∑ o, c o * o.elim (1 : ℤ) (fun w => K w.1 j.1) := by
  have hall := h.isInnerEdge
  have hKs : ∀ w f j, K w (T₀.side f j) =
      (if Quot.mk (CornerGlued T₀.side) (f, j) = w then 1 else 0) +
        (if Quot.mk (CornerGlued T₀.side) (f, j + 1) = w then 1 else 0) :=
    h.ends_eq hvtx hK
  rw [mem_centralExponents_edgeFormInner_iff hκ]
  have hlift : ∀ b, T.edgeFormInner a b =
      Surface.edgeForm T₀.side (fun i => a ⟨i, hall i⟩) (T.innerExtend b) := fun b => by
    rw [edgeFormInner_apply, h.edgeForm_eq]
    congr 2
    funext i
    exact T.innerExtend_apply a i (hall i)
  have hiff : (∀ b, (N : ℤ) ∣ T.edgeFormInner a b) ↔
      ∀ l, (N : ℤ) ∣ Surface.edgeForm T₀.side (fun i => a ⟨i, hall i⟩) l := by
    refine ⟨fun hb l => ?_, fun hl b => (hlift b).symm ▸ hl _⟩
    have := hb fun j => l j.1
    rwa [hlift, show T.innerExtend (fun j => l j.1) = l from
      funext fun i => T.innerExtend_apply _ i (hall i)] at this
  rw [hiff, Surface.forall_dvd_edgeForm_iff_exists_const_add
    (K := K) (by convert hKs) T₀.side_le_two h.not_isBoundarySide T₀.side_surjective hN w₀]
  have hsum : ∀ (r : Quot (CornerGlued T₀.side) → ℤ) (i : ι), r w₀ = 0 →
      ∑ w, r w * K w i = ∑ w : {w // w ≠ w₀}, r w.1 * K w.1 i := fun r i hr => by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun w => w ≠ w₀), add_eq_left]
    exact Finset.sum_eq_zero fun x _ => by rw [not_ne_iff.1 x.2, hr, zero_mul]
  constructor
  · rintro ⟨c, r, hr0, hr⟩
    refine ⟨fun o => o.elim c fun w => r w.1, fun j => ?_⟩
    have := hr j.1
    rw [hsum r _ hr0] at this
    simpa [Fintype.sum_option] using this
  · rintro ⟨c, hc⟩
    let r : Quot (CornerGlued T₀.side) → ℤ := fun w =>
      if hw : w = w₀ then 0 else c (some ⟨w, hw⟩)
    refine ⟨c none, r, dif_pos rfl, fun i => ?_⟩
    rw [hsum r i (dif_pos rfl)]
    have hr : ∀ w : {w // w ≠ w₀}, r w.1 = c (some w) := fun w => dif_neg w.2
    simp only [hr]
    simpa [Fintype.sum_option] using hc ⟨i, hall i⟩

omit [Fintype ι] in
/-- The generating weights are independent modulo `N`. -/
theorem IsPatternUnder.dvd_of_forall_dvd (hN : Odd N) (c : Option {w // w ≠ w₀} → ℤ)
    (hc : ∀ j : {j : ι // T.IsInnerEdge j},
      (N : ℤ) ∣ ∑ o, c o * o.elim (1 : ℤ) (fun w => K w.1 j.1)) :
    ∀ o, (N : ℤ) ∣ c o := by
  let r : Quot (CornerGlued T₀.side) → ℤ := fun w =>
    if hw : w = w₀ then 0 else c (some ⟨w, hw⟩)
  have hr : ∀ w : {w // w ≠ w₀}, r w.1 = c (some w) := fun w => dif_neg w.2
  obtain ⟨h0, h1⟩ := Surface.dvd_of_forall_dvd_const_add (K := K)
    (by convert h.ends_eq hvtx hK) T₀.side_surjective hN (v₀ := w₀) (c := c none) (r := r)
    (dif_pos rfl) fun i => by
      have h0 : ∑ x : {x // ¬x ≠ w₀}, r x.1 * K x.1 i = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [show r x.1 = 0 from dif_pos (not_ne_iff.1 x.2), zero_mul]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun w => w ≠ w₀), h0, add_zero]
      simp only [hr]
      simpa [r, Fintype.sum_option] using hc ⟨i, h.isInnerEdge i⟩
  rintro (_ | w)
  exacts [h0, hr w ▸ h1 w.1]

/-- **The index of the central exponents.** -/
theorem IsPatternUnder.index_centralExponents (hS : IsOfType S g₀ 0 p₀)
    (hgp : 2 < 2 * g₀ + p₀) (hκ : IsPrimitiveRoot ((κ : k) ^ 2) N) (hN : Odd N) :
    (centralExponents κ T.edgeFormInner).index = (N ^ (3 * g₀ + p₀ - 3)) ^ 2 := by
  have hall := h.isInnerEdge
  let φ : ({j : ι // T.IsInnerEdge j} → ℤ) ≃+ (ι → ℤ) :=
    { toFun := fun a i => a ⟨i, hall i⟩
      invFun := fun l j => l j.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hext : ∀ a, T.innerExtend a = φ a := fun a =>
    funext fun i => T.innerExtend_apply a i (hall i)
  have hidx := Surface.index_eq_pow_card_sub_card (K := K) (by convert h.ends_eq hvtx hK)
    T₀.side_le_two h.not_isBoundarySide T₀.side_surjective hN
    ((centralExponents κ T.edgeFormInner).comap φ.symm.toAddMonoidHom) fun l => by
      rw [AddSubgroup.mem_comap, mem_centralExponents_edgeFormInner_iff hκ]
      have hl : ∀ b, T.edgeFormInner (φ.symm.toAddMonoidHom l) b =
          Surface.edgeForm T₀.side l (φ b) := fun b => by
        rw [edgeFormInner_apply, h.edgeForm_eq, hext, hext]
        rfl
      simp only [hl]
      exact (φ.surjective.forall (p := fun m => (N : ℤ) ∣ Surface.edgeForm T₀.side l m)).symm
  rw [AddSubgroup.index_comap_of_surjective _ φ.symm.surjective] at hidx
  have hcard := T₀.card_vertices_of_isOfType hS
  have hedges := T₀.card_edges_add_six_of_isOfType hS
  rw [Nat.card_eq_fintype_card] at hcard hedges
  rw [hcard, show Fintype.card ι = (3 * g₀ + p₀ - 3) * 2 + p₀ by omega, pow_add, pow_mul] at hidx
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hN.pos) hidx

end IdealTriangulation

end FareySet
