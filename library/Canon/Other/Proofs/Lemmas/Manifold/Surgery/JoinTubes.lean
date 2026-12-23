import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Tubes of moved and joined framed links

Scaling by a positive factor and translating a framed link carries its tubes, its framing numbers
and their longitudes along, and disjoint tubes of two framed links that lie apart are tubes of
their union.

## Main results

* `Canon.SpatialFramedLink.hasTubeFramings_moved`
* `Canon.SpatialFramedLink.hasTubeFramings_join`
* `Canon.SpatialFramedLink.hasTubeFramings_join_moved`
-/

noncomputable section

open Function Filter Topology
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A homothety with positive ratio keeps the Gauss integral. -/
theorem gaussLinkingIntegral_homothety {a : ℝ} (ha : 0 < a) (p : E) {γ δ : ℝ → E}
    (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ) :
    gaussLinkingIntegral (fun t => p + a • γ t) (fun t => p + a • δ t) =
      gaussLinkingIntegral γ δ := by
  have h : ∀ x : E, p + a • x = GridPolygon.cycleScale a 0 x + p := fun x => by
    ext j
    simp [GridPolygon.cycleScale_apply, add_comm]
  simp only [h]
  exact GridPolygon.gaussLinkingIntegral_cycleScale ha 0 p hγ hδ

namespace SpatialFramedLink

variable {A B : SpatialFramedLink} {τA : Fin A.numComponents → ℝ × ℂ → E}
  {τB : Fin B.numComponents → ℝ × ℂ → E}

/-- A homothety with positive ratio keeps the framing numbers. -/
theorem framingNumber_moved (F : SpatialFramedLink) {a : ℝ} (ha : 0 < a) (p : E)
    (i : Fin F.numComponents) : (F.moved ha.ne' p).framingNumber i = F.framingNumber i := by
  refine (F.moved ha.ne' p).framingNumber_eq_of_hasPushOffLinking i ?_
  have hlim : Tendsto (fun ε : ℝ => ε / a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).div_const a
    · filter_upwards [self_mem_nhdsWithin] with ε hε using div_pos hε ha
  filter_upwards [hlim.eventually (F.hasPushOffLinking_framingNumber i)] with ε hε
  show gaussLinkingIntegral (fun t => p + a • F.curve i t)
    (fun t => p + a • F.curve i t + ε • F.framing i t) = _
  rw [← hε, show (fun t => p + a • F.curve i t + ε • F.framing i t) =
    fun t => p + a • (F.curve i t + (ε / a) • F.framing i t) from funext fun t => by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ha.ne', add_assoc]]
  exact gaussLinkingIntegral_homothety ha p ((F.smooth i).differentiable (by simp))
    (((F.smooth i).differentiable (by simp)).add
      (((F.isFraming i).smooth.differentiable (by simp)).const_smul (ε / a)))

/-- A homothety with positive ratio carries tubes with the framing numbers to such tubes. -/
theorem hasTubeFramings_moved (hB : B.toLink.HasTubeFramings τB B.framingNumber) {a : ℝ}
    (ha : 0 < a) (p : E) :
    (B.moved ha.ne' p).toLink.HasTubeFramings (fun l q => p + a • τB l q)
      (B.moved ha.ne' p).framingNumber := by
  have hfam : (B.moved ha.ne' p).toLink.IsOpenTubeFamily fun l q => p + a • τB l q :=
    { smooth := fun l => contDiff_const.add ((hB.1.smooth l).const_smul a)
      periodic := fun (l : Fin B.numComponents) t z => by simp only [hB.1.periodic]
      deriv_bijective := fun (l : Fin B.numComponents) q => by
        rw [fderiv_const_add, fderiv_fun_const_smul ((hB.1.smooth l).differentiable (by simp) q)]
        refine ⟨fun x y e =>
          (hB.1.deriv_bijective l q).1 (smul_right_injective _ ha.ne' e), fun y => ?_⟩
        obtain ⟨x, hx⟩ := (hB.1.deriv_bijective l q).2 (a⁻¹ • y)
        exact ⟨x, by rw [smul_apply, hx, smul_inv_smul₀ ha.ne']⟩
      eq_imp := fun l m q r e =>
        hB.1.eq_imp l m q r (smul_right_injective _ ha.ne' (add_left_cancel e))
      core := fun (l : Fin B.numComponents) t => by
        show p + a • τB l (t, 0) = p + a • B.curve l t
        rw [hB.1.core l t] }
  refine ⟨hfam, fun (l : Fin B.numComponents) => ?_⟩
  obtain ⟨h, hl⟩ := hB.2 l
  refine ⟨⟨contDiff_const.add (h.contDiff_left.const_smul a),
    contDiff_const.add (h.contDiff_right.const_smul a), (B.moved ha.ne' p).periodic l,
    fun t => hfam.periodic l t 1,
    fun s t e => h.apply_ne s t (smul_right_injective _ ha.ne' (add_left_cancel e))⟩, ?_⟩
  erw [framingNumber_moved B ha p l, ← hl]
  exact congrArg round (gaussLinkingIntegral_homothety ha p
    (h.contDiff_left.differentiable one_ne_zero) (h.contDiff_right.differentiable one_ne_zero))

/-- Disjoint tubes of two framed links apart are tubes of their union. -/
theorem hasTubeFramings_join (hap : A.IsApart B)
    (hA : A.toLink.HasTubeFramings τA A.framingNumber)
    (hB : B.toLink.HasTubeFramings τB B.framingNumber) (hd : ∀ i j p q, τA i p ≠ τB j q) :
    (A.join B hap).toLink.HasTubeFramings (Fin.append τA τB) (A.join B hap).framingNumber := by
  have hfam : (A.join B hap).toLink.IsOpenTubeFamily (Fin.append τA τB) :=
    { smooth := fun i => by
        induction i using Fin.addCases <;> simp [hA.1.smooth, hB.1.smooth]
      periodic := fun i t z => by
        induction i using Fin.addCases <;> simp [hA.1.periodic, hB.1.periodic]
      deriv_bijective := fun i p => by
        induction i using Fin.addCases <;> simp [hA.1.deriv_bijective, hB.1.deriv_bijective]
      eq_imp := fun i j p q => by
        induction i using Fin.addCases <;> induction j using Fin.addCases <;>
          simp only [Fin.append_left, Fin.append_right] <;> intro e
        · exact ⟨congrArg _ (hA.1.eq_imp _ _ p q e).1, (hA.1.eq_imp _ _ p q e).2⟩
        · exact (hd _ _ _ _ e).elim
        · exact (hd _ _ _ _ e.symm).elim
        · exact ⟨congrArg _ (hB.1.eq_imp _ _ p q e).1, (hB.1.eq_imp _ _ p q e).2⟩
      core := fun i t => by
        induction i using Fin.addCases <;>
          simp [hA.1.core, hB.1.core, join] }
  refine ⟨hfam, fun i => ?_⟩
  induction i using Fin.addCases with
  | left i =>
    erw [join_curve_left, framingNumber_join_left, Fin.append_left]
    exact hA.2 i
  | right i =>
    erw [join_curve_right, framingNumber_join_right, Fin.append_right]
    exact hB.2 i

/-- Tubes of a framed link and moved tubes of another, disjoint from those, are tubes of the
union. -/
theorem hasTubeFramings_join_moved (hA : A.toLink.HasTubeFramings τA A.framingNumber)
    (hB : B.toLink.HasTubeFramings τB B.framingNumber) {a : ℝ} (ha : 0 < a) {p : E}
    (hap : A.IsApart (B.moved ha.ne' p)) (hd : ∀ k q l r, τA k q ≠ p + a • τB l r) :
    (A.join (B.moved ha.ne' p) hap).toLink.HasTubeFramings
      (Fin.append τA fun l q => p + a • τB l q)
      (A.join (B.moved ha.ne' p) hap).framingNumber :=
  hasTubeFramings_join hap hA (hasTubeFramings_moved hB ha p) fun k l q r => hd k q l r

end SpatialFramedLink

end Canon

end
