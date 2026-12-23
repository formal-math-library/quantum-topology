import Canon.Other.Proofs.Manifold.Triangulation.Smooth
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Engulfing compact parts of the open simplices

Raising the barycentric coordinates to a positive power and normalising is a homeomorphism of the
realisation that fixes the barycentres and keeps every open simplex. As the power tends to zero it
carries a compact part of an open simplex uniformly to the barycentre. So an isotopy that fixes the
barycentres spreads any neighbourhood of them over given compact parts of all open simplices.

## Main results

* `Canon.Triangulation.exists_engulf`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

variable {V : Type*} [Fintype V]

/-- The coordinates raised to the power `p` and normalised to have sum one. -/
private def simplexPower (p : ℝ) (x : V → ℝ) : V → ℝ :=
  fun i => x i ^ p / ∑ j, x j ^ p

private theorem sum_rpow_pos {p : ℝ} {s : Finset V} {x : V → ℝ} (hx : x ∈ closedSimplex s) :
    0 < ∑ j, x j ^ p := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.1.2.trans_ne one_ne_zero)
  exact (Real.rpow_pos_of_pos ((hx.1.1 j).lt_of_ne' hj) p).trans_le
    (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hx.1.1 i) p) (Finset.mem_univ j))

private theorem simplexPower_mem {p : ℝ} (hp : 0 < p) {s : Finset V} {x : V → ℝ}
    (hx : x ∈ closedSimplex s) : simplexPower p x ∈ closedSimplex s := by
  refine ⟨⟨fun i => div_nonneg (Real.rpow_nonneg (hx.1.1 i) p) (sum_rpow_pos hx).le, ?_⟩,
    fun i hi => ?_⟩
  · simp only [simplexPower, ← Finset.sum_div, div_self (sum_rpow_pos hx).ne']
  · simp [simplexPower, hx.2 i hi, Real.zero_rpow hp.ne']

private theorem simplexPower_mem_realization {K : AbstractSimplicialComplex V} {p : ℝ} (hp : 0 < p)
    {x : V → ℝ} (hx : x ∈ geometricRealization K) :
    simplexPower p x ∈ geometricRealization K := by
  simp only [geometricRealization, mem_iUnion] at hx ⊢
  obtain ⟨s, hs, hxs⟩ := hx
  exact ⟨s, hs, simplexPower_mem hp hxs⟩

private theorem simplexPower_simplexPower (p q : ℝ) {s : Finset V} {x : V → ℝ}
    (hx : x ∈ closedSimplex s) : simplexPower q (simplexPower p x) = simplexPower (p * q) x := by
  have hS := sum_rpow_pos (p := p) hx
  have h : ∀ i, (x i ^ p / ∑ j, x j ^ p) ^ q = x i ^ (p * q) / (∑ j, x j ^ p) ^ q := fun i => by
    rw [Real.div_rpow (Real.rpow_nonneg (hx.1.1 i) p) hS.le, Real.rpow_mul (hx.1.1 i)]
  funext i
  simp only [simplexPower, h, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hS q).ne' _ _

private theorem simplexPower_one {s : Finset V} {x : V → ℝ} (hx : x ∈ closedSimplex s) :
    simplexPower 1 x = x := by
  funext i
  simp [simplexPower, hx.1.2]

private theorem simplexPower_simplexBarycentre [DecidableEq V] {p : ℝ} (hp : 0 < p) {s : Finset V}
    (hs : s.Nonempty) : simplexPower p (simplexBarycentre s) = simplexBarycentre s := by
  have hc : (0 : ℝ) < (s.card : ℝ)⁻¹ := by simpa using hs.card_pos
  funext i
  simp only [simplexPower, simplexBarycentre, apply_ite (fun y : ℝ => y ^ p),
    Real.zero_rpow hp.ne', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  split_ifs
  · field_simp [(Real.rpow_pos_of_pos hc p).ne']
  · simp

/-- On the points of a simplex with coordinates at least `δ` the powers tend uniformly to the
barycentre as the exponent tends to zero. -/
private theorem eventually_simplexPower_mem [DecidableEq V] {s : Finset V} (hs : s.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) {O : Set (V → ℝ)} (hO : IsOpen O) (hb : simplexBarycentre s ∈ O) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ x ∈ closedSimplex s, (∀ i ∈ s, δ ≤ x i) → simplexPower p x ∈ O := by
  set G : ℝ × (V → ℝ) → V → ℝ :=
    fun z i => if i ∈ s then z.2 i ^ z.1 / ∑ j ∈ s, z.2 j ^ z.1 else 0
  set K := {x ∈ closedSimplex s | ∀ i ∈ s, δ ≤ x i}
  have hK : IsCompact K := by
    refine (isCompact_stdSimplex ℝ V).of_isClosed_subset ?_ fun x hx => hx.1.1
    simp only [K, closedSimplex, ofPred_and, ofPred_forall]
    exact ((isClosed_stdSimplex ℝ V).inter (isClosed_biInter fun i _ =>
      isClosed_eq (continuous_apply i) continuous_const)).inter
      (isClosed_biInter fun i _ => isClosed_le continuous_const (continuous_apply i))
  have h : ∀ᶠ p in 𝓝 (0 : ℝ), ∀ x ∈ K, G (p, x) ∈ O := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have h1 : ∀ i ∈ s, ContinuousAt (fun z : ℝ × (V → ℝ) => z.2 i ^ z.1) (0, x) := fun i hi => by
      exact ContinuousAt.comp (g := fun w : ℝ × ℝ => w.1 ^ w.2)
        (Real.continuousAt_rpow_of_ne (x i, 0) (hδ.trans_le (hx.2 i hi)).ne')
        (f := fun z : ℝ × (V → ℝ) => (z.2 i, z.1))
        (((continuous_apply i).comp continuous_snd).prodMk continuous_fst).continuousAt
    have hG : ContinuousAt G (0, x) := continuousAt_pi.2 fun i => by
      by_cases hi : i ∈ s
      · simp only [G, hi, if_true]
        refine (h1 i hi).div (tendsto_finsetSum _ fun j hj => h1 j hj) ?_
        simpa using hs.card_pos.ne'
      · simp only [G, hi, if_false]
        exact continuousAt_const
    refine hG.preimage_mem_nhds (hO.mem_nhds ?_)
    convert hb using 1
    funext i
    simp [G, simplexBarycentre]
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with p hp (hp0 : 0 < p) x hx hδx
  convert hp x ⟨hx, hδx⟩ using 1
  funext i
  have hsum : ∑ j, x j ^ p = ∑ j ∈ s, x j ^ p := (Finset.sum_subset s.subset_univ fun j _ hj => by
    rw [hx.2 j hj, Real.zero_rpow hp0.ne']).symm
  by_cases hi : i ∈ s
  · simp [G, simplexPower, hi, hsum]
  · simp [G, simplexPower, hi, hx.2 i hi, Real.zero_rpow hp0.ne']

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- An isotopy that fixes the barycentres, and keeps every open simplex, spreads a neighbourhood
of the barycentres over the points with all nonzero coordinates at least `δ`. -/
theorem exists_engulf {δ : ℝ} (hδ : 0 < δ) {U : Set M} (hU : IsOpen U) (hb : T.barycentres ⊆ U) :
    ∃ φ : C(I × M, M), (∀ x, φ (0, x) = x) ∧ (∀ t, IsHomeomorph fun x => φ (t, x)) ∧
      (∀ t, ∀ z ∈ T.barycentres, φ (t, z) = z) ∧
      (∀ t, ∀ x : geometricRealization T.complex, ∀ i,
        ((T.homeo.symm (φ (t, T.homeo x)) : Fin T.numVertices → ℝ) i = 0 ↔
          (x : Fin T.numVertices → ℝ) i = 0)) ∧
      ∀ x : geometricRealization T.complex,
        (∀ i, (x : Fin T.numVertices → ℝ) i = 0 ∨ δ ≤ (x : Fin T.numVertices → ℝ) i) →
          T.homeo x ∈ (fun y => φ (1, y)) '' U := by
  classical
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (T.homeo.continuous.isOpen_preimage U hU)
  have hbO : ∀ s ∈ T.complex.faces, simplexBarycentre s ∈ O := fun s hs => by
    have hne := (T.complex.isRelLowerSet_faces hs).1
    have hx : simplexBarycentre s ∈ geometricRealization T.complex := by
      simp only [geometricRealization, mem_iUnion]
      refine ⟨s, hs, ⟨fun i => ?_, ?_⟩, fun i hi => by simp [simplexBarycentre, hi]⟩
      · unfold simplexBarycentre
        split_ifs <;> positivity
      · simp [simplexBarycentre, hne.card_pos.ne']
    exact (Set.ext_iff.1 hOU ⟨_, hx⟩).2 (hb ⟨⟨_, hx⟩, ⟨s, hs, rfl⟩, rfl⟩)
  have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ), p < 1 ∧ 0 < p ∧ ∀ s : Finset (Fin T.numVertices),
      s ∈ T.complex.faces → ∀ x ∈ closedSimplex s, (∀ i ∈ s, δ ≤ x i) → simplexPower p x ∈ O :=
    Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) (eventually_mem_nhdsWithin.and
      (eventually_all.2 fun s => eventually_imp_distrib_left.2 fun hs =>
        eventually_simplexPower_mem ((T.complex.isRelLowerSet_faces hs).1) hδ hO (hbO s hs)))
  obtain ⟨p, hp1, hp, hpO⟩ := hev.exists
  set e : I → ℝ := fun t => 1 + t * (p⁻¹ - 1)
  have he : ∀ t, 0 < e t := fun t => by
    have : (0 : ℝ) ≤ p⁻¹ - 1 := sub_nonneg.2 (one_le_inv_iff₀.2 ⟨hp, hp1.le⟩)
    simp only [e]
    nlinarith [t.2.1]
  have hmem : ∀ x : geometricRealization T.complex, ∃ s ∈ T.complex.faces,
      (x : Fin T.numVertices → ℝ) ∈ closedSimplex s := fun x => by
    simpa [geometricRealization] using x.2
  let P : ∀ q : ℝ, 0 < q → geometricRealization T.complex → geometricRealization T.complex :=
    fun q hq x => ⟨simplexPower q x, simplexPower_mem_realization hq x.2⟩
  have hP : Continuous fun z : I × geometricRealization T.complex => P (e z.1) (he z.1) z.2 := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : ∀ j, Continuous fun z : I × geometricRealization T.complex =>
        (z.2 : Fin T.numVertices → ℝ) j ^ e z.1 := fun j =>
      Continuous.rpow ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
        (by fun_prop) fun z => Or.inr (he z.1)
    exact (h1 i).div (continuous_finsetSum _ fun j _ => h1 j) fun z =>
      let ⟨s, _, hs⟩ := hmem z.2
      (sum_rpow_pos hs).ne'
  have hPP : ∀ q r (hq : 0 < q) (hr : 0 < r), q * r = 1 → ∀ x, P r hr (P q hq x) = x :=
    fun q r _ _ h x => Subtype.ext <| by
      obtain ⟨s, -, hs⟩ := hmem x
      exact (simplexPower_simplexPower q r hs).trans (h ▸ simplexPower_one hs)
  refine ⟨⟨fun z => T.homeo (P (e z.1) (he z.1) (T.homeo.symm z.2)),
    T.homeo.continuous.comp (hP.comp (continuous_fst.prodMk
      (T.homeo.symm.continuous.comp continuous_snd)))⟩, fun x => ?_, fun t => ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, -, hs⟩ := hmem (T.homeo.symm x)
    show T.homeo _ = x
    rw [show P (e 0) (he 0) (T.homeo.symm x) = T.homeo.symm x from
      Subtype.ext (by simpa [P, e] using simplexPower_one hs), T.homeo.apply_symm_apply]
  · have hinv : 0 < (e t)⁻¹ := inv_pos.2 (he t)
    have hc : ∀ q (hq : 0 < q), Continuous (P q hq) := fun q hq => by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      have h1 : ∀ j, Continuous fun x : geometricRealization T.complex =>
          (x : Fin T.numVertices → ℝ) j ^ q := fun j =>
        ((continuous_apply j).comp continuous_subtype_val).rpow_const fun _ => Or.inr hq.le
      exact (h1 i).div (continuous_finsetSum _ fun j _ => h1 j) fun x =>
        let ⟨s, _, hs⟩ := hmem x
        (sum_rpow_pos hs).ne'
    let h : geometricRealization T.complex ≃ₜ geometricRealization T.complex :=
      { toFun := P (e t) (he t)
        invFun := P (e t)⁻¹ hinv
        left_inv := hPP _ _ (he t) hinv (mul_inv_cancel₀ (he t).ne')
        right_inv := hPP _ _ hinv (he t) (inv_mul_cancel₀ (he t).ne')
        continuous_toFun := hc _ (he t)
        continuous_invFun := hc _ hinv }
    exact ((T.homeo.symm.trans h).trans T.homeo).isHomeomorph
  · rintro t _ ⟨x, ⟨s, hs, hx⟩, rfl⟩
    show T.homeo _ = _
    rw [T.homeo.symm_apply_apply]
    refine congrArg T.homeo (Subtype.ext ?_)
    show simplexPower _ (x : Fin T.numVertices → ℝ) = x
    rw [hx, simplexPower_simplexBarycentre (he t) ((T.complex.isRelLowerSet_faces hs).1)]
  · intro t x i
    obtain ⟨s, -, hs⟩ := hmem x
    simp [P, simplexPower, (sum_rpow_pos hs).ne', Real.rpow_eq_zero (hs.1.1 i) (he t).ne']
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := hmem x
    -- the support of the point is a face
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hxs.1.2.trans_ne one_ne_zero)
    set r := Finset.univ.filter fun v => (x : Fin T.numVertices → ℝ) v ≠ 0
    have hr : r ⊆ s := fun v hv => by
      by_contra h
      exact (Finset.mem_filter.1 hv).2 (hxs.2 v h)
    refine ⟨T.homeo (P p hp x), (Set.ext_iff.1 hOU _).1 (hpO r
      ((T.complex.isRelLowerSet_faces hs).2 hr ⟨j, by simp [r, hj]⟩) x
      ⟨hxs.1, fun v hv => by simpa [r] using hv⟩
      fun v hv => (hx v).resolve_left (Finset.mem_filter.1 hv).2), ?_⟩
    show T.homeo _ = T.homeo x
    rw [T.homeo.symm_apply_apply]
    refine congrArg T.homeo (hPP p (e 1) hp (he 1) ?_ x)
    simp [e, hp.ne']

end Triangulation

end Canon

end
