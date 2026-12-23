/-
The directions in which closed curves in normal position run through the truncation triangles.
-/
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Lemmas.Links3.Proofs.NormalSurface.StraightArcs
import Canon.Lemmas.SpineCalculus.TruncatedSpace
import Canon.Lemmas.ThreeDIndex.NormalCurves.Curves

/-!
# Directions of normal curves

Every arc in which closed curves in normal position meet a truncation triangle is run through by one
of the curves, in one direction.  Where an arc ends on a side, the curves go on in the neighbouring
triangle: exactly one of the two arcs that meet there runs towards the side.

## Main definitions

* `TuraevViro.GluedTetrahedra.NormalCurves.Meets`: a curve runs to a point of a side, or from it.

## Main results

* `TuraevViro.GluedTetrahedra.NormalCurves.runsAlong_or`: every arc has a direction.
* `TuraevViro.GluedTetrahedra.NormalCurves.meets_across_iff`: what happens at a side.
-/

noncomputable section

open Set Equiv NormalSurface Topology

namespace TuraevViro.GluedTetrahedra.NormalCurves

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (c : T.NormalCurves)

/-- The curves together are an embedding. -/
theorem isClosedEmbedding :
    IsClosedEmbedding fun x : Fin c.count × Circle => c.curve x.1 x.2 := by
  have := SpineCalculus.t2Space T
  exact (continuous_prod_of_discrete_left.2 fun i => (c.curve i).continuous).isClosedEmbedding
    c.injective

/-- A path on the curves follows one of them. -/
theorem exists_angle (q : C(unitInterval, M)) (hq : ∀ u, ∃ i z, q u = c.curve i z) :
    ∃ (i : Fin c.count) (θ : C(unitInterval, ℝ)), ∀ u, q u = c.curve i (Circle.exp (θ u)) := by
  choose i z h using hq
  have hc : Continuous fun u => (i u, z u) :=
    c.isClosedEmbedding.isEmbedding.continuous_iff.2 (q.continuous.congr h)
  obtain ⟨θ, hθ⟩ := Published2.Winding.exists_angle ⟨z, hc.snd⟩
  refine ⟨i 0, θ, fun u => ?_⟩
  have hi : i u = i 0 := PreconnectedSpace.constant inferInstance hc.fst
  rw [h u, hθ u, hi]
  rfl

/-- Two paths in triangles along one curve, with increasing parameters, that end at one parameter,
end at one point of one triangle. -/
theorem eq_of_strictMono {K : ℝ → M} {t t' : T.Tet} {a a' : Fin 4}
    {p p' : C(unitInterval, stdSimplex ℝ (Fin 4))} {θ θ' : C(unitInterval, ℝ)} (hθ : StrictMono θ)
    (hθ' : StrictMono θ') (h1 : θ 1 = θ' 1) (hp : ∀ u, T.triangleChart t a (p u) = K (θ u))
    (hp' : ∀ u, T.triangleChart t' a' (p' u) = K (θ' u))
    (hi : ∀ u ∈ Ioo 0 1, p u ∈ faceSet a ∧ ∀ i, i ≠ a → (p u : Fin 4 → ℝ) i ≠ 0)
    (hi' : ∀ u, p' u ∈ faceSet a') : t = t' ∧ a = a' ∧ p 1 = p' 1 := by
  have key {θ : C(unitInterval, ℝ)} (hθ : StrictMono θ) {U : Set unitInterval} (hU : U ∈ 𝓝 1) :
      ∀ᶠ w in 𝓝[<] θ 1, ∃ u ∈ U, u ∈ Ioo 0 1 ∧ θ u = w := by
    obtain ⟨l, hl, hlU⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨0, zero_lt_one⟩
    filter_upwards [Ioo_mem_nhdsLT (hθ hl)] with w hw
    obtain ⟨u, rfl⟩ := mem_range_of_exists_le_of_exists_ge θ.continuous ⟨l, hw.1.le⟩ ⟨1, hw.2.le⟩
    have hu : l < u ∧ u < 1 := ⟨hθ.lt_iff_lt.1 hw.1, hθ.lt_iff_lt.1 hw.2⟩
    exact ⟨u, hlU ⟨hu.1, hu.2.le⟩, ⟨unitInterval.nonneg'.trans_lt hu.1, hu.2⟩, rfl⟩
  have hit {U U' : Set unitInterval} (hU : U ∈ 𝓝 1) (hU' : U' ∈ 𝓝 1) :
      ∃ u ∈ U, ∃ v ∈ U', t = t' ∧ a = a' ∧ p u = p' v := by
    obtain ⟨w, ⟨u, hu, hu', e⟩, v, hv, -, e'⟩ := ((key hθ hU).and (h1 ▸ key hθ' hU')).exists
    exact ⟨u, hu, v, hv, triangleChart_eq_of_interior (hi u hu').1 (hi' v) (hi u hu').2
      (by rw [hp, hp', e, e'])⟩
  obtain ⟨-, -, -, -, ht, ha, -⟩ := hit Filter.univ_mem Filter.univ_mem
  refine ⟨ht, ha, by_contra fun hne => ?_⟩
  obtain ⟨U, V, hU, hV, h1U, h1V, hd⟩ := t2_separation hne
  obtain ⟨u, hu, v, hv, -, -, e⟩ := hit (p.continuous.continuousAt (hU.mem_nhds h1U))
    (p'.continuous.continuousAt (hV.mem_nhds h1V))
  exact disjoint_left.1 hd hu (show p u ∈ V from e ▸ hv)

/-- A curve runs inside the triangle to the point `x`, for `e = 1`, or from this point, for
`e = -1`. -/
def Meets (e : ℝ) (t : T.Tet) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ (i : Fin c.count) (p : C(unitInterval, stdSimplex ℝ (Fin 4))) (θ : C(unitInterval, ℝ)),
    p 1 = x ∧ StrictMono θ ∧ (∀ u, p u ∈ faceSet a) ∧
      (∀ u ∈ Ioo 0 1, ∀ i, i ≠ a → (p u : Fin 4 → ℝ) i ≠ 0) ∧
        ∀ u, T.triangleChart t a (p u) = c.curve i (Circle.exp (e * θ u))

/-- A point of the surface is approached in only one triangle. -/
theorem Meets.eq {c : T.NormalCurves} {e : ℝ} (he : e ≠ 0) {t t' : T.Tet} {a a' : Fin 4}
    {x x' : stdSimplex ℝ (Fin 4)} (h : c.Meets e t a x) (h' : c.Meets e t' a' x')
    (hx : T.triangleChart t a x = T.triangleChart t' a' x') : t = t' ∧ a = a' ∧ x = x' := by
  obtain ⟨i, p, θ, rfl, hθ, hf, hi, hp⟩ := h
  obtain ⟨i', p', θ', rfl, hθ', hf', hi', hp'⟩ := h'
  rw [hp, hp'] at hx
  obtain ⟨rfl, hz⟩ := Prod.mk.inj (c.injective (a₁ := (i, _)) (a₂ := (i', _)) hx)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hz
  refine eq_of_strictMono (K := fun r => c.curve i (Circle.exp (e * r)))
    (θ' := θ' + ContinuousMap.const _ (m * (2 * Real.pi) / e)) hθ (hθ'.add_const _) ?_ hp
    (fun u => ?_) (fun u hu => ⟨hf u, hi u hu⟩) hf'
  · show θ 1 = θ' 1 + m * (2 * Real.pi) / e
    field_simp
    linarith
  · show _ = c.curve i (Circle.exp (e * (θ' u + m * (2 * Real.pi) / e)))
    rw [hp' u, mul_add, mul_div_cancel₀ _ he]
    exact congrArg _ (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩)

/-- A function on the unit interval whose inner values are taken once is injective. -/
theorem injective_of_inner {θ : C(unitInterval, ℝ)}
    (h : ∀ u ∈ Ioo (0 : unitInterval) 1, ∀ v, θ u = θ v → u = v) : Function.Injective θ := by
  have h01 : θ 0 ≠ θ 1 := fun e => by
    let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hm : m ∈ Ioo (0 : unitInterval) 1 :=
      ⟨Subtype.coe_lt_coe.1 (by norm_num [m]), Subtype.coe_lt_coe.1 (by norm_num [m])⟩
    have hne : θ m ≠ θ 0 := fun e => hm.1.ne' (h m hm 0 e)
    have hw : (θ 0 + θ m) / 2 ∈ uIcc (θ 0) (θ m) := by
      rcases le_total (θ 0) (θ m) with hl | hl
      · rw [uIcc_of_le hl]; constructor <;> linarith
      · rw [uIcc_of_ge hl]; constructor <;> linarith
    obtain ⟨u, hu, hu'⟩ := intermediate_value_uIcc θ.continuous.continuousOn hw
    rw [e, uIcc_comm] at hw
    obtain ⟨v, hv, hv'⟩ := intermediate_value_uIcc θ.continuous.continuousOn hw
    rw [uIcc_of_le hm.1.le] at hu
    rw [uIcc_of_le hm.2.le] at hv
    have hu0 : 0 < u := hu.1.lt_of_ne' fun e0 => hne (by rw [e0] at hu'; linarith)
    have huv := h u ⟨hu0, hu.2.trans_lt hm.2⟩ v (by rw [hu', hv', e])
    have : u = m := le_antisymm hu.2 (huv ▸ hv.1)
    exact hne (by rw [this] at hu'; linarith)
  intro u v e
  rcases Published3.eq_zero_or_eq_one_or_mem_Ioo u with rfl | rfl | hu
  · rcases Published3.eq_zero_or_eq_one_or_mem_Ioo v with rfl | rfl | hv
    exacts [rfl, (h01 e).elim, (h v hv 0 e.symm).symm]
  · rcases Published3.eq_zero_or_eq_one_or_mem_Ioo v with rfl | rfl | hv
    exacts [(h01 e.symm).elim, rfl, (h v hv 1 e.symm).symm]
  · exact h u hu v e

/-- **Every normal arc on the curves has a direction.** -/
theorem runsAlong_or {t : T.Tet} {a b d e : Fin 4} (h : [a, b, d, e].Nodup)
    {A : Set (stdSimplex ℝ (Fin 4))} (hA : IsCornerArc a b A) (hs : A ⊆ c.part t a) :
    c.RunsAlong t a A d e ∨ c.RunsAlong t a A e d := by
  obtain ⟨k, l, h', p, hp, rfl, h0, h1, hi⟩ := Published3.isCornerArc_iff_exists_path.1
    (Published3.Links.StraightArcs.isCornerArc_iff.1 hA)
  obtain ⟨i, θ, hθ⟩ := c.exists_angle ((T.triangleChart t a).comp p) fun u => (hs ⟨u, rfl⟩).2
  have hinj : Function.Injective θ := injective_of_inner fun u hu v e => hp <|
    (triangleChart_eq_of_interior (hs ⟨u, rfl⟩).1 (hs ⟨v, rfl⟩).1
      (fun i hia h0 => hia ((hi u hu i).1 h0)) ((hθ u).trans (e ▸ (hθ v).symm))).2.2
  have key : c.RunsAlong t a (range p) l k ∨ c.RunsAlong t a (range p) k l := by
    rcases θ.continuous.strictMono_of_inj hinj with hm | hm
    · exact Or.inl ⟨i, p, θ, hp, rfl, (h0 l).2 (.inr rfl), (h1 k).2 (.inr rfl), hm, hθ⟩
    · refine Or.inr ⟨i, p.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
        θ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
        hp.comp unitInterval.symm_bijective.injective, ?_, ?_, ?_, fun u v huv => ?_, fun u => hθ _⟩
      · exact unitInterval.symm_bijective.surjective.range_comp p
      · exact (congrArg (fun x => (p x : Fin 4 → ℝ) k) unitInterval.symm_zero).trans
          ((h1 k).2 (.inr rfl))
      · exact (congrArg (fun x => (p x : Fin 4 → ℝ) l) unitInterval.symm_one).trans
          ((h0 l).2 (.inr rfl))
      · exact hm (unitInterval.strictAnti_symm huv)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (k = d ∧ l = e) ∨ (k = e ∧ l = d) := by
    clear * - h h'
    revert a b d e k l
    decide
  exacts [key.symm, key]

/-- Where a curve leaves an arc it arrives at the side, and where it enters it leaves the side. -/
theorem RunsAlong.meets {c : T.NormalCurves} {t : T.Tet} {a b d e : Fin 4}
    (h : [a, b, d, e].Nodup) {A : Set (stdSimplex ℝ (Fin 4))} (hA : IsCornerArc a b A)
    (hr : c.RunsAlong t a A d e) {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ A) :
    ((x : Fin 4 → ℝ) e = 0 → c.Meets 1 t a x) ∧ ((x : Fin 4 → ℝ) d = 0 → c.Meets (-1) t a x) := by
  obtain ⟨i, p, θ, hp, rfl, h0, h1, hθ, hq⟩ := hr
  have hA' := Published3.Links.StraightArcs.isCornerArc_iff.1 hA
  have hall : ∀ j, j ≠ a → j = b ∨ j = d ∨ j = e := by
    clear * - h
    revert a b d e
    decide
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  have he := hA'.existsUnique (Ne.symm h.1.2.2) (Ne.symm h.2.1.2)
  have hd := hA'.existsUnique (Ne.symm h.1.2.1) (Ne.symm h.2.1.1)
  have hf (u) : p u ∈ faceSet a := hA.subset_faceSet ⟨u, rfl⟩
  have hi : ∀ u ∈ Ioo (0 : unitInterval) 1, ∀ j, j ≠ a → (p u : Fin 4 → ℝ) j ≠ 0 := by
    intro u hu j hja hj
    obtain rfl | rfl | rfl := hall j hja
    · exact hA'.2 _ ⟨u, rfl⟩ hj
    · exact hu.1.ne' (hp (hd.unique ⟨⟨u, rfl⟩, hj⟩ ⟨⟨0, rfl⟩, h0⟩))
    · exact hu.2.ne (hp (he.unique ⟨⟨u, rfl⟩, hj⟩ ⟨⟨1, rfl⟩, h1⟩))
  refine ⟨fun hxe => ?_, fun hxd => ?_⟩
  · exact ⟨i, p, θ, he.unique ⟨⟨1, rfl⟩, h1⟩ ⟨hx, hxe⟩, hθ, hf, hi, fun u => by rw [hq, one_mul]⟩
  · let σ : C(unitInterval, unitInterval) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    refine ⟨i, p.comp σ, -θ.comp σ, ?_, fun u v huv => ?_, fun u => hf _, fun u hu => hi _ ?_,
      fun u => ?_⟩
    · exact (congrArg p unitInterval.symm_one).trans (hd.unique ⟨⟨0, rfl⟩, h0⟩ ⟨hx, hxd⟩)
    · exact neg_lt_neg (hθ (unitInterval.strictAnti_symm huv))
    · exact ⟨unitInterval.symm_one ▸ unitInterval.strictAnti_symm hu.2,
        unitInterval.symm_zero ▸ unitInterval.strictAnti_symm hu.1⟩
    · show _ = c.curve i (Circle.exp (-1 * -θ (σ u)))
      rw [neg_mul_neg, one_mul]
      exact hq _

variable {c} {t : T.Tet} {a b : Fin 4} {x : stdSimplex ℝ (Fin 4)}

/-- The points of the curves on a side of a triangle lie on no other side. -/
theorem eq_or_eq_of_mem_part (hx : x ∈ c.part t a) (hba : b ≠ a) (hb : (x : Fin 4 → ℝ) b = 0)
    {i : Fin 4} (hi : (x : Fin 4 → ℝ) i = 0) : i = a ∨ i = b := by
  obtain ⟨n, L, hL, hu⟩ := c.exists_layout t a
  obtain ⟨b', k, hk, hxk⟩ := mem_layoutUnion.1 (hu.superset hx)
  obtain ⟨d, e, -, p, -, hp, h0, h1, hin⟩ := Published3.isCornerArc_iff_exists_path.1
    (Published3.Links.StraightArcs.isCornerArc_iff.1 (hL.isCornerArc b' k hk))
  obtain ⟨u, rfl⟩ := hp.superset hxk
  rcases Published3.eq_zero_or_eq_one_or_mem_Ioo u with rfl | rfl | hu
  · rw [((h0 b).1 hb).resolve_left hba]
    exact (h0 i).1 hi
  · rw [((h1 b).1 hb).resolve_left hba]
    exact (h1 i).1 hi
  · exact (hba ((hin u hu b).1 hb)).elim

/-- At a side a curve arrives or leaves. -/
theorem meets_or (hx : x ∈ c.part t a) (hba : b ≠ a) (hb : (x : Fin 4 → ℝ) b = 0) :
    c.Meets 1 t a x ∨ c.Meets (-1) t a x := by
  obtain ⟨n, L, hL, hu⟩ := c.exists_layout t a
  obtain ⟨b', k, hk, hxk⟩ := mem_layoutUnion.1 (hu.superset hx)
  have hA := hL.isCornerArc b' k hk
  have hbb : b' ≠ b := by
    rintro rfl
    exact (Published3.Links.StraightArcs.isCornerArc_iff.1 hA).2 x hxk hb
  obtain ⟨d, h⟩ : ∃ d, [a, b', b, d].Nodup := by
    have := hA.1
    clear * - this hba hbb
    revert a b b'
    decide
  have h' : [a, b', d, b].Nodup := by
    clear * - h
    revert a b b' d
    decide
  have hs : L b' k ⊆ c.part t a := fun y hy => hu.subset (mem_layoutUnion.2 ⟨b', k, hk, hy⟩)
  rcases c.runsAlong_or h hA hs with hr | hr
  · exact Or.inr ((hr.meets h hA hxk).2 hb)
  · exact Or.inl ((hr.meets h' hA hxk).1 hb)

/-- No two curves arrive at one point of a side from both triangles. -/
theorem not_meets_across (hx : x ∈ c.part t a) (hba : b ≠ a) (hb : (x : Fin 4 → ℝ) b = 0) {e : ℝ}
    (he : e ≠ 0) (h : c.Meets e t a x) :
    ¬ c.Meets e (T.neighbourSide t b).1 (T.gluingPerm t b a) (permPoint (T.gluingPerm t b) x) := by
  intro h'
  obtain ⟨ht, ha, hx'⟩ := h.eq he h' (triangleChart_glue hba.symm hx.1 hb).symm
  have h0 : (x : Fin 4 → ℝ) (T.gluingPerm t b b) = 0 := by
    rw [hx', permPoint_apply, hb]
  rcases eq_or_eq_of_mem_part hx hba hb h0 with h1 | h1
  · exact hba ((T.gluingPerm t b).injective (h1.trans ha))
  · rw [gluingPerm_apply_self] at h1
    exact T.neighbourSide_ne t b (Prod.ext ht.symm h1)

/-- At a side a curve arrives exactly when it leaves the side in the neighbouring triangle. -/
theorem meets_across_iff (hx : x ∈ c.part t a) (hba : b ≠ a) (hb : (x : Fin 4 → ℝ) b = 0) :
    c.Meets 1 (T.neighbourSide t b).1 (T.gluingPerm t b a) (permPoint (T.gluingPerm t b) x) ↔
      ¬ c.Meets 1 t a x := by
  refine ⟨fun h h' => not_meets_across hx hba hb one_ne_zero h' h, fun h => ?_⟩
  refine (meets_or ((c.permPoint_mem_part_iff hba.symm hb).2 hx)
    ((T.gluingPerm t b).injective.ne hba) ((permPoint_apply _ x b).trans hb)).resolve_right ?_
  exact not_meets_across hx hba hb (by norm_num) ((meets_or hx hba hb).resolve_left h)

/-- At a side a curve leaves exactly when it does not arrive. -/
theorem meets_neg_iff (hx : x ∈ c.part t a) (hba : b ≠ a) (hb : (x : Fin 4 → ℝ) b = 0) :
    c.Meets (-1) t a x ↔ ¬ c.Meets 1 t a x := by
  refine ⟨fun h h' => ?_, fun h => (meets_or hx hba hb).resolve_left h⟩
  rcases meets_or ((c.permPoint_mem_part_iff hba.symm hb).2 hx)
    ((T.gluingPerm t b).injective.ne hba) ((permPoint_apply _ x b).trans hb) with h1 | h1
  · exact not_meets_across hx hba hb one_ne_zero h' h1
  · exact not_meets_across hx hba hb (by norm_num) h h1

end TuraevViro.GluedTetrahedra.NormalCurves

end
