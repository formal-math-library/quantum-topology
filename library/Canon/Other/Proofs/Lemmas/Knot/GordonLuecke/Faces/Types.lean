import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Faces.Crossing
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Faces.Trace
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.TubeFaces

/-!
# The faces on the level of the dual knot do not represent all types

For good levels of a surgery pair the trace of the dual level meets each meridian over a gap of
the knot at the roots of order `framing` of the quotients of the meridian's point by the points of
the dual level: these are the corners of the faces, `|framing|` over each gap at each vertex, and
each is crossed with the sign of its vertex. So some type of the gaps is uniform on no disc face.

## Main results

* `Canon.GordonLuecke.SurgeryPair.GoodLevels.not_forall_uniform_face`
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

variable (S : SurgeryPair)

/-- The map on a circle about the knot. -/
theorem map_tube_exp (z : Circle) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    S.map (S.tube (z, (r : ℂ) * Circle.exp θ)) =
      S.dualTube (z * Circle.exp θ ^ (-S.framing), (r : ℂ) * Circle.exp θ) := by
  rw [S.map_tube _ _ (mul_ne_zero (mod_cast hr.ne') (Circle.coe_ne_zero _)),
    Complex.arg_real_mul _ hr, Circle.exp_arg]

/-- A point of the tube off its axis is off the knot. -/
theorem tube_notMem_coreCircle (z u : Circle) {r : ℝ} (hr : 0 < r) :
    S.tube (z, (r : ℂ) * u) ∉ coreCircle S.tube := by
  rintro ⟨w, hw⟩
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u)
    (congrArg Prod.snd (S.seifert.1.isOpenEmbedding.injective hw)).symm

variable {S}

/-- On the meridian circle of radius one half over a point the trace of a level of the dual knot is
crossed at each of the roots with the sign of the crossing of the dual knot times that of minus
the framing. -/
theorem eventually_meridian_sign (L : SphereLevel S.dualTube) {v : Circle}
    (hv : v ∈ L.points) {x θ₀ : ℝ} (h : Circle.exp θ₀ ^ S.framing * v = Circle.exp x) :
    ∀ᶠ θ in 𝓝 θ₀,
      0 < L.side (S.map (S.tube (Circle.exp x, ((1 / 2 : ℝ) : ℂ) * Circle.exp θ))) ↔
        0 < (((L.crossingSign v * if S.framing < 0 then 1 else -1 : ℤˣ) : ℤ) : ℝ) *
          (θ - θ₀) := by
  have hpow : ∀ θ : ℝ, Circle.exp x * Circle.exp θ ^ (-S.framing) =
      Circle.exp (x - (S.framing : ℝ) * θ) := fun θ => by
    rw [zpow_neg, ← Circle.exp_intCast_mul, ← Circle.exp_neg, ← Circle.exp_add, sub_eq_add_neg]
  have hval : Circle.exp (x - (S.framing : ℝ) * θ₀) = v := by
    rw [← hpow, ← h, zpow_neg, mul_comm _ v, mul_inv_cancel_right]
  have hg : Tendsto (fun θ : ℝ => x - (S.framing : ℝ) * θ) (𝓝 θ₀)
      (𝓝 (x - (S.framing : ℝ) * θ₀)) :=
    (Continuous.tendsto (by fun_prop) _)
  filter_upwards [hg.eventually (L.eventually_pos_iff
    S.dual_seifert.1.isOpenEmbedding.continuous hv hval)] with θ hθ
  have hnorm : ‖((1 / 2 : ℝ) : ℂ) * Circle.exp θ‖ ≤ 1 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  rw [S.map_tube_exp _ _ (by norm_num), hpow, hθ _ hnorm]
  rw [show x - (S.framing : ℝ) * θ - (x - (S.framing : ℝ) * θ₀) =
      -(S.framing : ℝ) * (θ - θ₀) by ring]
  split_ifs with hn
  · have : (0 : ℝ) < -(S.framing : ℝ) := by exact_mod_cast neg_pos.2 hn
    rw [mul_one, mul_left_comm, mul_pos_iff_of_pos_left this]
  · have : (0 : ℝ) < (S.framing : ℝ) := by
      exact_mod_cast lt_of_le_of_ne (not_lt.1 hn) S.framing_ne_zero.symm
    rw [show ((L.crossingSign v : ℤ) : ℝ) * (-(S.framing : ℝ) * (θ - θ₀)) = (S.framing : ℝ) *
      ((((L.crossingSign v * -1 : ℤˣ) : ℤ) : ℝ) * (θ - θ₀)) by push_cast; ring,
      mul_pos_iff_of_pos_left this]

open Classical in
/-- **Some type is uniform on no face of the dual level.** Let the trace of the dual level be cut
into faces meeting only in the level of the knot, the gaps be those between its points, and the
corners be the strips along the roots over the gaps. If each face in `D` has at least two corners
and they are joined in it off the level, then some type of the gaps has a constant product with
the signs of the vertices on the corners of no face in `D`. -/
theorem GoodLevels.not_forall_uniform_face (L : S.GoodLevels) {J Φ C : Type*} [Fintype J]
    [Finite Φ] [Fintype C] (a b : J → ℝ) (hab : ∀ i, a i < b i ∧ b i ≤ a i + 2 * π)
    (hdisj : Pairwise fun i k =>
      Disjoint (Circle.exp '' Ioo (a i) (b i)) (Circle.exp '' Ioo (a k) (b k)))
    (hfree : ∀ i, ∀ s ∈ Ioo (a i) (b i), Circle.exp s ∉ L.level.points)
    (hgaps : ∀ u, u ∉ L.level.points → ∃ i, u ∈ Circle.exp '' Ioo (a i) (b i))
    (Face : Φ → Set SphereThree)
    (hsub : ∀ x, Face x ⊆ (coreCircle S.tube)ᶜ ∩ {p | L.dualLevel.side (S.map p) = 0})
    (hclosed : ∀ x, IsClosed (Face x ∪ coreCircle S.tube))
    (hcover : (coreCircle S.tube)ᶜ ∩ {p | L.dualLevel.side (S.map p) = 0} ⊆ ⋃ x, Face x)
    (hmeet : Pairwise fun x y => Face x ∩ Face y ⊆ {p | L.level.side p = 0})
    (vertex : C → Circle) (hvertex : ∀ c, vertex c ∈ L.dualLevel.points)
    (gap : C → J) (ang : C → ℝ → ℝ)
    (hang : ∀ c, ContinuousOn (ang c) (Ioo (a (gap c)) (b (gap c))))
    (hroot : ∀ c, ∀ s ∈ Ioo (a (gap c)) (b (gap c)),
      Circle.exp (ang c s) ^ S.framing * vertex c = Circle.exp s)
    (hroots : ∀ i, ∀ v ∈ L.dualLevel.points, ∀ θ,
      Circle.exp θ ^ S.framing * v = Circle.exp ((a i + b i) / 2) →
      ∃ c, gap c = i ∧ Circle.exp (ang c ((a i + b i) / 2)) = Circle.exp θ)
    (hinj : ∀ c c', gap c = gap c' →
      Circle.exp (ang c ((a (gap c) + b (gap c)) / 2)) =
        Circle.exp (ang c' ((a (gap c') + b (gap c')) / 2)) → c = c')
    (face : C → Φ)
    (hstrip : ∀ c, ∀ s ∈ Ioo (a (gap c)) (b (gap c)), ∀ r ∈ Ioo (0 : ℝ) 1,
      S.tube (Circle.exp s, (r : ℂ) * Circle.exp (ang c s)) ∈ Face (face c))
    (D : Set Φ)
    (hjoin : ∀ x ∈ D, ∃ R, IsPreconnected R ∧ R ⊆ Face x \ {p | L.level.side p = 0} ∧
      ∀ c, face c = x → ∃ s ∈ Ioo (a (gap c)) (b (gap c)), ∃ r ∈ Ioo (0 : ℝ) 1,
        S.tube (Circle.exp s, (r : ℂ) * Circle.exp (ang c s)) ∈ R)
    (htwo : ∀ x ∈ D, 2 ≤ ((Finset.univ : Finset C).filter fun c => face c = x).card) :
    ¬ ∀ τ : J → ℤˣ, ∃ x ∈ D, ∀ c c', face c = x → face c' = x →
      L.dualLevel.crossingSign (vertex c) * τ (gap c) =
        L.dualLevel.crossingSign (vertex c') * τ (gap c') := by
  have : LocallyConnectedSpace
      ↥((coreCircle S.tube)ᶜ ∩ (fun p => L.dualLevel.side (S.map p)) ⁻¹' {0}) :=
    locallyConnectedSpace_trace L.dualLevel
  have hP : {p | L.level.side p = 0} = range fun y => L.level.collar (y, 0) :=
    ext fun p => L.level.side_eq_zero_iff p
  have hin : ∀ i, ∀ s ∈ Ioo (a i) (b i), ∀ w : ℂ, ‖w‖ ≤ 1 →
      S.tube (Circle.exp s, w) ∉ range fun y => L.level.collar (y, 0) :=
    fun i s hs w hw h => hfree i s hs
      ((L.level.tube_mem_iff _ w hw).1 ((L.level.side_eq_zero_iff _).2 h))
  have hmid : ∀ i, (a i + b i) / 2 ∈ Ioo (a i) (b i) := fun i =>
    ⟨by linarith [(hab i).1], by linarith [(hab i).1]⟩
  let flip : ℤˣ := if S.framing < 0 then 1 else -1
  intro hall
  refine not_forall_uniform_tube_face (h := fun p => L.dualLevel.side (S.map p))
    L.level.collar_isOpenEmbedding a b (fun i => (a i + b i) / 2) Face gap ang
    (fun c => L.dualLevel.crossingSign (vertex c) * flip) face S.seifert.1.isOpenEmbedding
    S.isOpen_compl_coreCircle (disjoint_left.2 fun _ hx => hx.1)
    (L.dualLevel.contMDiff_side.continuous.comp_continuousOn S.contMDiffOn_map.continuousOn)
    rfl (isClosed_trace_union L.dualLevel) hmid (fun i => (hab i).2) hdisj
    (fun i s hs w hw => hin i s hs w hw.le)
    (fun u hu => hgaps u fun h => hu ((L.level.side_eq_zero_iff _).1
      ((L.level.tube_mem_iff u 0 (by simp)).2 h)))
    hsub hclosed hcover (hP ▸ hmeet) hang hstrip hinj (fun i θ hθ => ?_) (fun c θ₀ hθ₀ => ?_) D
    (hP ▸ hjoin) htwo fun τ => ?_
  · have hmem : L.dualLevel.side (S.map _) = 0 := hθ.2
    rw [S.map_tube_exp _ _ (by norm_num), L.dualLevel.tube_mem_iff _ _ (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]; norm_num)] at hmem
    exact hroots i _ hmem θ (by rw [zpow_neg, mul_comm, inv_mul_cancel_right])
  · filter_upwards [eventually_meridian_sign L.dualLevel (hvertex c)
      (x := (a (gap c) + b (gap c)) / 2)
      (by rw [hθ₀]; exact hroot c _ (hmid _))]
      with θ hθ
    exact ⟨S.tube_notMem_coreCircle _ _ (by norm_num), hθ⟩
  · obtain ⟨x, hx, hu⟩ := hall τ
    refine ⟨x, hx, fun c c' hc hc' => ?_⟩
    rw [mul_right_comm, hu c c' hc hc', mul_right_comm]

end Canon.GordonLuecke.SurgeryPair
