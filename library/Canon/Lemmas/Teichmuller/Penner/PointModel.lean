/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.CuspOrder
import Canon.Lemmas.Teichmuller.Penner.CuspVectors
import Canon.Lemmas.Teichmuller.Penner.SignedLengthUnique
import Canon.Lemmas.Teichmuller.StandardFace

/-!
# Every decorated point is modelled by vectors

The vectors of the cusps of a decorated point are in the cyclic order of the cusps or in the
opposite one; in the second case the reflection of the half-plane puts them in order.

## Main statements

* `Teichmuller.IsVectorModel.mirror`: the reflected model.
* `Teichmuller.IsVectorModel.abs_vecDet_eq`: the lambda lengths are invariant.
* `Teichmuller.exists_isVectorModel_of_point`: every decorated point has a model in order.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The reflection as a homeomorphism. -/
def mirrorHomeomorph : ℍ ≃ₜ ℍ where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  continuous_toFun := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    exact (Complex.continuous_conj.neg.comp UpperHalfPlane.continuous_coe).congr fun z =>
      Complex.ext (by simp [mirror]) (by simp [mirror])
  continuous_invFun := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    exact (Complex.continuous_conj.neg.comp UpperHalfPlane.continuous_coe).congr fun z =>
      Complex.ext (by simp [mirror]) (by simp [mirror])

/-- The reflection as an isometry. -/
def mirrorIsometry : ℍ ≃ᵢ ℍ where
  toEquiv := mirrorHomeomorph.toEquiv
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    change dist (mirror z) (mirror w) = dist z w
    refine Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 dist_nonneg) ?_
    rw [cosh_dist_coord, cosh_dist_coord, mirror_re, mirror_re, mirror_im, mirror_im]
    ring

/-- Conjugating twice by the reflection. -/
theorem mirrorConj_mirrorConj (g : SL(2, ℝ)) : mirrorConj (mirrorConj g) = g :=
  Subtype.ext (by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [mirrorConj])

/-- The reflection of vectors goes with that of matrices. -/
theorem mobVec_mirrorConj (g : SL(2, ℝ)) (v : ℝ × ℝ) :
    mobVec (mirrorConj g) (-v.1, v.2) = (-(mobVec g v).1, (mobVec g v).2) := by
  simp [mobVec, mirrorConj]
  ring

/-- The reflection of a point and of a vector keeps the height. -/
theorem horoHeight_mirror (z : ℍ) (v : ℝ × ℝ) :
    horoHeight (mirror z) (-v.1, v.2) = horoHeight z v := by
  simp only [horoHeight, mirror_re, mirror_im]
  ring

/-- The reflection fixes the horoballs at infinity. -/
theorem tendsto_mirror_atImInfty : Tendsto mirror atImInfty atImInfty :=
  tendsto_comap_iff.2 tendsto_comap

/-- The reflection of a coordinate at a cusp. -/
theorem IsCuspCoordinate.mirror {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {j : S → Sbar} {P : ℍ → S} {q : Puncture j} {g : SL(2, ℝ)} (h : IsCuspCoordinate j P q g) :
    IsCuspCoordinate j (P ∘ Teichmuller.mirror) q (mirrorConj g) := by
  have e : ∀ z : ℍ, Teichmuller.mirror (mirrorConj g • z) = g • Teichmuller.mirror z := fun z => by
    rw [mirror_smul, mirrorConj_mirrorConj]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun z => ?_, fun τ hτ => ?_⟩
  · simpa [Function.comp_def, e] using h1.comp tendsto_mirror_atImInfty
  · have := h2 ((-1 : ℝ) +ᵥ Teichmuller.mirror z)
    rw [vadd_vadd, add_neg_cancel, zero_vadd] at this
    simp [Function.comp_apply, e, mirror_vadd, ← this]
  · obtain ⟨z, hz⟩ := h3 τ hτ
    refine ⟨Teichmuller.mirror (τ +ᵥ z), fun e' => hz ?_⟩
    rw [Function.comp_apply, Function.comp_apply, e, e,
      mirror_vadd τ (Teichmuller.mirror (τ +ᵥ z)), mirror_mirror, vadd_vadd, neg_add_cancel,
      zero_vadd] at e'
    exact e'.symm

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {T : IdealTriangulation G p cusp ι}
  {u : C → ℝ × ℝ} {Φ : E ≃ₜ ℍ} {x : DecoratedSpace j}

/-- The lambda lengths of a model are the same for all lifts of an edge. -/
theorem IsVectorModel.abs_vecDet_eq (hx : IsVectorModel T j u Φ x) {a b a' b' : C} {i : ι}
    (h : T.label s(a, b) = some i) (h' : T.label s(a', b') = some i) :
    |vecDet (u a) (u b)| = |vecDet (u a') (u b')| := by
  obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ _ h h'
  obtain ⟨N, hN⟩ := hx.exists_matrix g
  have e : |vecDet (u (g • a)) (u (g • b))| = |vecDet (u a) (u b)| := by
    rw [← vecDet_mobVec N (u a) (u b)]
    rcases hN a with ha | ha <;> rcases hN b with hb | hb <;> rw [ha, hb] <;>
      simp only [vecDet, Prod.fst_neg, Prod.snd_neg, neg_mul, mul_neg, neg_neg]
    · rw [← abs_neg]
      ring_nf
    · rw [← abs_neg]
      ring_nf
  rw [Sym2.map_mk, Sym2.eq_iff] at hg
  rcases hg with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e, e1, e2]
  rw [vecDet_swap, abs_neg]

/-- A surface of finite type has finitely many edges, so the lambda lengths of a model lie between
two positive bounds. -/
theorem IsVectorModel.exists_bounds [Finite ι] (hx : IsVectorModel T j u Φ x)
    (hne : ∀ a b, a ≠ b → vecDet (u a) (u b) ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ (∀ a b, T.IsEdge s(a, b) → m ≤ |vecDet (u a) (u b)|) ∧
      ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| ≤ M := by
  have hex : ∀ i : ι, ∃ a b, T.label s(a, b) = some i := fun i => by
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b => exact ⟨a, b, hs⟩
  choose a b hab using hex
  set l : ι → ℝ := fun i => |vecDet (u (a i)) (u (b i))| with hl
  have hpos : ∀ i, 0 < l i := fun i => abs_pos.2 (hne _ _ fun e => by
    have := hab i
    rw [T.label_eq_none_of_isDiag _ (Sym2.mk_isDiag_iff.2 e)] at this
    simp at this)
  obtain ⟨a₀, b₀, c₀, -, -, -⟩ := T.exists_three
  obtain ⟨v, y, z, hc, -⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three a₀
  obtain ⟨i₀, -⟩ := Option.isSome_iff_exists.1 hc.2.1
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i₁, h₁⟩ := Finite.exists_min l
  obtain ⟨i₂, h₂⟩ := Finite.exists_max l
  refine ⟨l i₁, l i₂, hpos _, fun c d h => ?_, fun c d h => ?_⟩ <;>
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h <;> rw [hx.abs_vecDet_eq hi (hab i)]
  · exact h₁ i
  · exact h₂ i

/-- **Every decorated point is modelled by vectors in the cyclic order of the cusps.** -/
theorem exists_isVectorModel_of_point [Finite ι] {g k : ℕ}
    (hS : Surface.IsPuncturedSurface j g k) (T : IdealTriangulation G p cusp ι)
    (x : DecoratedSpace j) :
    ∃ (Φ : E ≃ₜ ℍ) (u : C → ℝ × ℝ), IsVectorModel T j u Φ x ∧
      (∀ a b c, sbtw a c b → 0 < vecDet3 (u a) (u c) (u b)) ∧
      ∀ a b, a ≠ b → vecDet (u a) (u b) ≠ 0 := by
  obtain ⟨Φ, u, hm, hne⟩ := exists_cusp_vectors hS T x
  have hu0 : ∀ c, u c ≠ 0 := fun c e => by
    obtain ⟨a, b, -, hab, -, -⟩ := T.exists_three
    rcases eq_or_ne a c with rfl | hac
    · exact hne a b hab (by simp [e, vecDet])
    · exact hne a c hac (by simp [e, vecDet])
  rcases vecDet3_sbtw_pos_or_neg (Ψ := Φ) T hu0 hne
    (fun c => tendsto_comap.comp (tendsto_map.mono_right (hm.map_cusp c).le)) with hpos | hneg
  · exact ⟨Φ, u, hm, fun a b c h => hpos a c b h, hne⟩
  set u' : C → ℝ × ℝ := fun c => (-(u c).1, (u c).2) with hu'
  have hdet : ∀ a b, vecDet (u' a) (u' b) = -vecDet (u a) (u b) := fun a b => by
    simp only [hu', vecDet]
    ring
  have hdet3 : ∀ a b c, sbtw a c b → 0 < vecDet3 (u' a) (u' c) (u' b) := fun a b c h => by
    have h3 : vecDet3 (u' a) (u' c) (u' b) = -vecDet3 (u a) (u c) (u b) := by
      simp only [vecDet3, hdet]
      ring
    rw [h3]
    linarith [hneg a c b h]
  set Φ' : E ≃ₜ ℍ := Φ.trans mirrorHomeomorph
  have hsymm : ∀ z, Φ'.symm z = Φ.symm (mirror z) := fun z => rfl
  have hmobneg : ∀ (N : SL(2, ℝ)) c d,
      mobVec N (u c) = u d ∨ mobVec N (u c) = -u d →
        mobVec (mirrorConj N) (u' c) = u' d ∨ mobVec (mirrorConj N) (u' c) = -u' d := by
    intro N c d h
    simp only [hu', mobVec_mirrorConj]
    rcases h with h | h <;> rw [h] <;> simp
  have hmobneg' : ∀ (N : SL(2, ℝ)) c d,
      mobVec N (u' c) = u' d ∨ mobVec N (u' c) = -u' d →
        mobVec (mirrorConj N) (u c) = u d ∨ mobVec (mirrorConj N) (u c) = -u d := by
    intro N c d h
    have key := mobVec_mirrorConj N (u' c)
    simp only [hu', neg_neg] at key h
    rw [show u c = ((u c).1, (u c).2) from rfl, key]
    rcases h with h | h <;> rw [h] <;> simp [Prod.ext_iff]
  obtain ⟨hp, hfor⟩ := hm.forget_eq
  have hcusp' : ∀ c, map Φ' (cusp c) = comap (fun z => horoHeight z (u' c)) (𝓝 0) := by
    intro c
    change map (mirror ∘ Φ) (cusp c) = _
    rw [← map_map, hm.map_cusp, map_eq_comap_of_inverse (m := mirror) (n := mirror)
      (funext mirror_mirror) (funext mirror_mirror), comap_comap]
    refine congrArg (comap · (𝓝 0)) (funext fun z => ?_)
    rw [Function.comp_apply, ← horoHeight_mirror, mirror_mirror]
  have heq' : ∀ (g : G) (N : SL(2, ℝ)),
      (∀ c, mobVec N (u' c) = u' (g • c) ∨ mobVec N (u' c) = -u' (g • c)) →
        ∀ e, Φ' (g • e) = N • Φ' e := by
    intro g N hN e
    change mirror (Φ (g • e)) = N • mirror (Φ e)
    rw [hm.map_smul g (mirrorConj N) (fun c => hmobneg' N c _ (hN c)), mirror_smul,
      mirrorConj_mirrorConj]
  have hex' : ∀ g : G, ∃ N : SL(2, ℝ),
      ∀ c, mobVec N (u' c) = u' (g • c) ∨ mobVec N (u' c) = -u' (g • c) := fun g => by
    obtain ⟨N, hN⟩ := hm.exists_matrix g
    exact ⟨mirrorConj N, fun c => hmobneg N c _ (hN c)⟩
  obtain ⟨m, M, hm0, hlo, hhi⟩ := hm.exists_bounds hne
  have := T.isFareyAction
  have hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b := fun a b h => by
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
    exact T.isInnerEdge_of_isOfType hS.isOfType i a b hi
  obtain ⟨Δ, hΔ, -⟩ := exists_isUniformization_developed T Φ' heq' hex'
  have hp' : IsFiniteAreaUniformization (p ∘ Φ'.symm) :=
    ⟨⟨Δ, hΔ⟩, exists_finite_area_developed T Φ' hin (fun a b c _ h => hdet3 a b c h) hm0
      (fun a b h => by rw [hdet, abs_neg]; exact hlo a b h)
      (fun a b h => by rw [hdet, abs_neg]; exact hhi a b h) heq' hex'⟩
  refine ⟨Φ', u', ⟨hcusp', heq', hex', ⟨hp', ?_⟩, fun c => ?_⟩, hdet3,
    fun a b h => by rw [hdet]; exact neg_ne_zero.2 (hne a b h)⟩
  · rw [hfor]
    exact Quot.sound ⟨Homeomorph.refl S, mirrorIsometry, Homeomorph.IsotopicB.refl _,
      funext fun z => congrArg p (by
        rw [hsymm]
        exact (congrArg Φ.symm (mirror_mirror z)).symm)⟩
  · obtain ⟨q, g₀, t, hq, ht, hu, hco, hlen⟩ := hm.exists_coordinate c
    refine ⟨q, mirrorConj g₀, t, hq, ht, ?_, hco.mirror, hlen⟩
    have e : mobVec (mirrorConj g₀) (t, 0) = -mobVec (mirrorConj g₀) (-t, 0) := by
      rw [← mobVec_neg]
      simp
    rw [e, mobVec_mirrorConj g₀ (t, 0)]
    rcases hu with h | h <;> rw [h] <;> simp [hu']

end Teichmuller
