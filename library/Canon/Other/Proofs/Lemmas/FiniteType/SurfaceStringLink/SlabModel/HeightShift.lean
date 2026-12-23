import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse
import Canon.Other.Proofs.Lemmas.Manifold.Link.Move

/-!
# Shifts of a thickened surface

A map of the surface together with an affine change of height over each of its points is a shift of
the thickened surface. Where the map is the identity and the heights stay, the shift rests up to
the ends of the cylinder, so it is a move of links there.

## Main definitions

* `Canon.SurfaceStringLink.heightDomain`, `Canon.SurfaceStringLink.heightShift`

## Main results

* `Canon.SurfaceStringLink.IsShift.isMoveOn`
* `Canon.SurfaceStringLink.contMDiffOn_heightShift`
* `Canon.SurfaceStringLink.IsLinkFamily.heightShift`: shifts move families of string links.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The points over `W` between the ends and all points over `N`. -/
def heightDomain (W N : Set S) : Set (S × unitInterval) :=
  {q | q.1 ∈ W ∧ ((q.2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∨ q.1 ∈ N)}

omit [ChartedSpace H S] in
theorem isOpen_heightDomain {W N : Set S} (hW : IsOpen W) (hN : IsOpen N) :
    IsOpen (heightDomain W N) :=
  (hW.preimage continuous_fst).inter
    ((isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)).union
      (hN.preimage continuous_fst))

/-- The shift by `g` over the surface and by `t ↦ c + d t` in the heights. -/
def heightShift (g : S → S) (c d : S → ℝ) (q : S × unitInterval) : S × unitInterval :=
  cylinderPoint (g q.1) (c q.1 + d q.1 * (q.2 : ℝ))

variable (I) in
/-- The data of a shift over `W` that rests over `N`. -/
structure IsShift (W N : Set S) (g : S → S) (c d : S → ℝ) : Prop where
  isOpen : IsOpen W
  isOpen_fixed : IsOpen N
  fixed_subset : N ⊆ W
  interior : ∀ p ∈ W, I.IsInteriorPoint p ∧ I.IsInteriorPoint (g p)
  smooth : ContMDiffOn I I ∞ g W
  smooth_start : ContMDiffOn I 𝓘(ℝ) ∞ c W
  smooth_factor : ContMDiffOn I 𝓘(ℝ) ∞ d W
  injOn : InjOn g W
  differential : ∀ p ∈ W, Injective (mfderiv I I g p)
  start_nonneg : ∀ p ∈ W, 0 ≤ c p
  factor_pos : ∀ p ∈ W, 0 < d p
  add_le_one : ∀ p ∈ W, c p + d p ≤ 1
  fixed : ∀ p ∈ N, g p = p ∧ c p = 0 ∧ d p = 1

/-- A map into the cylinder made of a smooth shadow and a smooth height in `[0, 1]` is smooth. -/
theorem contMDiffOn_cylinder_mk {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {p : M → S} {e : M → ℝ} {s : Set M}
    (hp : ContMDiffOn J I ∞ p s) (he : ContMDiffOn J 𝓘(ℝ) ∞ e s)
    (hm : MapsTo e s (Icc 0 1)) :
    ContMDiffOn J (surfaceCylinderModel I) ∞ (fun v => cylinderPoint (p v) (e v)) s := by
  rw [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right]
  exact hp.prodMk ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp he hm)

/-- An affine change of height with smooth coefficients is smooth. -/
private lemma contMDiffOn_affine {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {c d t : M → ℝ} {s : Set M}
    (hc : ContMDiffOn J 𝓘(ℝ) ∞ c s) (hd : ContMDiffOn J 𝓘(ℝ) ∞ d s)
    (ht : ContMDiffOn J 𝓘(ℝ) ∞ t s) :
    ContMDiffOn J 𝓘(ℝ) ∞ (fun v => c v + d v * t v) s :=
  ((contDiff_fst.add ((contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd)) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.1 + z.2.1 * z.2.2).contMDiff).comp_contMDiffOn
      (hc.prodMk_space (hd.prodMk_space ht))

/-- The shadow of a point of the cylinder depends smoothly on it. -/
theorem contMDiff_cylinder_fst :
    ContMDiff (surfaceCylinderModel I) I ∞ (Prod.fst : S × unitInterval → S) :=
  (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left _).2 contMDiff_fst

/-- The height of a point of the cylinder depends smoothly on it. -/
theorem contMDiff_cylinder_height :
    ContMDiff (surfaceCylinderModel I) 𝓘(ℝ) ∞ (fun q : S × unitInterval => (q.2 : ℝ)) :=
  (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left _).2
    ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp contMDiff_snd)

/-- A family of shifts, smooth in the parameter, is smooth. -/
theorem contMDiffOn_heightShift {W N : Set S} {g : ℝ → S → S} {c d : ℝ → S → ℝ}
    (h : ∀ u, IsShift I W N (g u) (c u) (d u))
    (hg : ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × S => g q.1 q.2) (univ ×ˢ W))
    (hc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × S => c q.1 q.2) (univ ×ˢ W))
    (hd : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × S => d q.1 q.2) (univ ×ˢ W)) :
    ContMDiffOn (𝓘(ℝ).prod (surfaceCylinderModel I)) (surfaceCylinderModel I) ∞
      (fun q : ℝ × (S × unitInterval) => heightShift (g q.1) (c q.1) (d q.1) q.2)
      (univ ×ˢ (Prod.fst ⁻¹' W)) := by
  have hS : ContMDiff (𝓘(ℝ).prod (surfaceCylinderModel I)) (𝓘(ℝ).prod I) ∞
      fun q : ℝ × (S × unitInterval) => (q.1, q.2.1) :=
    contMDiff_fst.prodMk (contMDiff_cylinder_fst.comp contMDiff_snd)
  have hm : MapsTo (fun q : ℝ × (S × unitInterval) => (q.1, q.2.1))
      (univ ×ˢ (Prod.fst ⁻¹' W)) (univ ×ˢ W) := fun q hq => ⟨trivial, hq.2⟩
  refine contMDiffOn_cylinder_mk (hg.comp hS.contMDiffOn hm)
    (contMDiffOn_affine (hc.comp hS.contMDiffOn hm) (hd.comp hS.contMDiffOn hm)
      (contMDiff_cylinder_height.comp contMDiff_snd).contMDiffOn) fun q hq => ?_
  obtain ⟨u, p, t⟩ := q
  have hp : p ∈ W := hq.2
  have h1 := (h u).start_nonneg p hp
  have h2 := (h u).factor_pos p hp
  have h3 := (h u).add_le_one p hp
  constructor <;> simp only <;> nlinarith [t.2.1, t.2.2]

namespace IsShift

variable {W N : Set S} {g : S → S} {c d : S → ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The height of a shifted point. -/
lemma _root_.Canon.SurfaceStringLink.heightShift_height (g : S → S) {c d : S → ℝ}
    (q : S × unitInterval) (h0 : 0 ≤ c q.1) (h1 : 0 ≤ d q.1) (h2 : c q.1 + d q.1 ≤ 1) :
    ((heightShift g c d q).2 : ℝ) = c q.1 + d q.1 * (q.2 : ℝ) :=
  cylinderPoint_height _ ⟨add_nonneg h0 (mul_nonneg h1 q.2.2.1), by nlinarith [q.2.2.2]⟩

/-- Between the ends a shift stays between the ends. -/
lemma height_mem (h : IsShift I W N g c d) {q : S × unitInterval} (hq : q.1 ∈ W)
    (ht : (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1) : ((heightShift g c d q).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rw [heightShift_height g q (h.start_nonneg _ hq) (h.factor_pos _ hq).le (h.add_le_one _ hq)]
  exact ⟨add_pos_of_nonneg_of_pos (h.start_nonneg _ hq) (mul_pos (h.factor_pos _ hq) ht.1),
    by nlinarith [h.add_le_one _ hq, h.factor_pos _ hq, ht.2]⟩

/-- Over `N` a shift rests. -/
lemma apply_eq (h : IsShift I W N g c d) {q : S × unitInterval} (hq : q.1 ∈ N) :
    heightShift g c d q = q := by
  obtain ⟨h1, h2, h3⟩ := h.fixed _ hq
  simp only [heightShift, h1, h2, h3, zero_add, one_mul]
  exact cylinderPoint_coe q

variable [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- A shift is smooth. -/
lemma contMDiffOn_apply (h : IsShift I W N g c d) :
    ContMDiffOn (surfaceCylinderModel I) (surfaceCylinderModel I) ∞ (heightShift g c d)
      (Prod.fst ⁻¹' W) :=
  contMDiffOn_cylinder_mk (h.smooth.comp contMDiff_cylinder_fst.contMDiffOn fun _ => id)
    (contMDiffOn_affine (h.smooth_start.comp contMDiff_cylinder_fst.contMDiffOn fun _ => id)
      (h.smooth_factor.comp contMDiff_cylinder_fst.contMDiffOn fun _ => id)
      contMDiff_cylinder_height.contMDiffOn) fun w hw =>
    ⟨add_nonneg (h.start_nonneg _ hw) (mul_nonneg (h.factor_pos _ hw).le w.2.2.1), by
      have := h.add_le_one _ hw
      have := h.factor_pos _ hw
      show c w.1 + d w.1 * (w.2 : ℝ) ≤ 1
      nlinarith [w.2.2.2]⟩

/-- Between the ends a shift has injective differential: an inverse shift undoes it. -/
private theorem injective_mfderiv (h : IsShift I W N g c d) {q : S × unitInterval}
    (hq : q.1 ∈ W) (ht : (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    Injective (mfderiv (surfaceCylinderModel I) (surfaceCylinderModel I)
      (heightShift g c d) q) := by
  have : Nonempty S := ⟨q.1⟩
  obtain ⟨hG, hgW⟩ := contMDiffAt_invFunOn_of_immersion (f := g) rfl h.isOpen h.injOn h.smooth hq
    (h.differential _ hq) (h.interior _ hq).1 (h.interior _ hq).2
  set G := invFunOn g W
  set R := heightShift g c d
  set R' : S × unitInterval → S × unitInterval := fun w =>
    cylinderPoint (G w.1) (((w.2 : ℝ) - c (G w.1)) / d (G w.1))
  have hGq : G (g q.1) = q.1 := h.injOn.leftInvOn_invFunOn hq
  have hfst : ContMDiffAt (surfaceCylinderModel I) I ∞
      (fun w : S × unitInterval => G w.1) (R q) :=
    hG.comp (R q) (contMDiff_cylinder_fst (R q))
  have hR1 : G (R q).1 = q.1 := hGq
  have hcoef : ∀ {a : S → ℝ}, ContMDiffOn I 𝓘(ℝ) ∞ a W →
      ContMDiffAt (surfaceCylinderModel I) 𝓘(ℝ) ∞ (fun w : S × unitInterval => a (G w.1)) (R q) :=
    fun {a} ha => (ha.contMDiffAt (h.isOpen.mem_nhds (hR1.symm ▸ hq))).comp (R q) hfst
  have hd0 : d (G (R q).1) ≠ 0 := by rw [hR1]; exact (h.factor_pos _ hq).ne'
  have he : ContMDiffAt (surfaceCylinderModel I) 𝓘(ℝ) ∞
      (fun w : S × unitInterval => ((w.2 : ℝ) - c (G w.1)) / d (G w.1)) (R q) :=
    (((contDiffAt_fst.sub (contDiffAt_fst.comp _ contDiffAt_snd)).div
        (contDiffAt_snd.comp _ contDiffAt_snd) hd0 :
      ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => (z.1 - z.2.1) / z.2.2)
        (((R q).2 : ℝ), c (G (R q).1), d (G (R q).1))).contMDiffAt).comp (R q)
      ((contMDiff_cylinder_height (R q)).prodMk_space
        ((hcoef h.smooth_start).prodMk_space (hcoef h.smooth_factor)))
  have hev : ((((R q).2 : ℝ) - c (G (R q).1)) / d (G (R q).1)) = q.2 := by
    rw [hR1, heightShift_height g q (h.start_nonneg _ hq) (h.factor_pos _ hq).le
      (h.add_le_one _ hq), add_sub_cancel_left, mul_div_cancel_left₀ _ (h.factor_pos _ hq).ne']
  have hR' : MDifferentiableAt (surfaceCylinderModel I) (surfaceCylinderModel I) R' (R q) := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    rw [ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right]
    exact hfst.prodMk (((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).contMDiffAt
      (by rw [hev]; exact Icc_mem_nhds ht.1 ht.2)).comp (R q) he)
  have hA : IsOpen ((Prod.fst : S × unitInterval → S) ⁻¹' W) := h.isOpen.preimage continuous_fst
  have hR : MDifferentiableAt (surfaceCylinderModel I) (surfaceCylinderModel I) R q :=
    (h.contMDiffOn_apply.contMDiffAt (hA.mem_nhds hq)).mdifferentiableAt (by simp)
  have hleft : R' ∘ R =ᶠ[𝓝 q] id := by
    filter_upwards [hA.mem_nhds hq] with w hw
    have hGw : G (R w).1 = w.1 := h.injOn.leftInvOn_invFunOn hw
    simp only [Function.comp_apply, R', hGw, id]
    rw [heightShift_height g w (h.start_nonneg _ hw) (h.factor_pos _ hw).le
      (h.add_le_one _ hw), add_sub_cancel_left, mul_div_cancel_left₀ _ (h.factor_pos _ hw).ne']
    exact cylinderPoint_coe w
  have hcomp := mfderiv_comp q hR' hR
  rw [hleft.mfderiv_eq, mfderiv_id] at hcomp
  intro v w e
  have hv := DFunLike.congr_fun hcomp v
  have hw := DFunLike.congr_fun hcomp w
  exact (hv.trans (congrArg (mfderiv (surfaceCylinderModel I) (surfaceCylinderModel I) R' (R q))
    e)).trans hw.symm

/-- A shift is a move of links. -/
theorem isMoveOn [T2Space S] (h : IsShift I W N g c d) :
    IsMoveOn (surfaceCylinderModel I) (heightDomain W N) (heightShift g c d) := by
  have hfix : ∀ q : S × unitInterval, q.1 ∈ N → heightShift g c d =ᶠ[𝓝 q] id := fun q hq => by
    filter_upwards [(h.isOpen_fixed.preimage continuous_fst).mem_nhds hq] with w hw
    exact h.apply_eq hw
  have hside : ∀ q ∈ heightDomain W N, q.1 ∈ N ∨ (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    hq.2.symm
  refine ⟨isOpen_heightDomain h.isOpen h.isOpen_fixed, h.contMDiffOn_apply.mono fun q hq => hq.1,
    fun a ha b hb e => ?_, fun q hq => ?_, fun q hq hi => ?_, fun q hq hb => ?_⟩
  · have e1 : a.1 = b.1 := h.injOn ha.1 hb.1 (congrArg Prod.fst e :)
    have e2 := congrArg (fun w : S × unitInterval => (w.2 : ℝ)) e
    rw [heightShift_height g a (h.start_nonneg _ ha.1) (h.factor_pos _ ha.1).le
      (h.add_le_one _ ha.1), heightShift_height g b (h.start_nonneg _ hb.1)
      (h.factor_pos _ hb.1).le (h.add_le_one _ hb.1), e1] at e2
    exact Prod.ext e1 (Subtype.ext (mul_left_cancel₀ (h.factor_pos _ hb.1).ne'
      (add_left_cancel e2)))
  · rcases hside q hq with hn | ht
    · rw [(hfix q hn).mfderiv_eq, mfderiv_id]; exact injective_id
    · exact h.injective_mfderiv hq.1 ht
  · have hint : I.IsInteriorPoint (g q.1) := (h.interior _ hq.1).2
    rw [(surfaceCylinderModel I).isInteriorPoint_iff_not_isBoundaryPoint,
      isBoundaryPoint_iff (show I.IsInteriorPoint (heightShift g c d q).1 from hint)]
    rcases hside q hq with hn | ht
    · rw [h.apply_eq hn, ← isBoundaryPoint_iff (h.interior _ hq.1).1]
      exact ((surfaceCylinderModel I).isInteriorPoint_iff_not_isBoundaryPoint q).1 hi
    · have := h.height_mem hq.1 ht
      rintro (h0 | h0) <;> linarith [this.1, this.2]
  · rcases hside q hq with hn | ht
    · exact hfix q hn
    · rw [isBoundaryPoint_iff (h.interior _ hq.1).1] at hb
      exfalso
      rcases hb with h0 | h0 <;> linarith [ht.1, ht.2]

end IsShift

/-- Shifts that depend smoothly on a parameter and rest over the end points take families of string
links over their domain to families of string links. -/
theorem IsLinkFamily.heightShift [IsManifold I ∞ S] [T2Space S] {n : ℕ} {x : Fin n → S}
    {Ψ : Fin n → ℝ × ℝ → S × unitInterval} (hΨ : IsLinkFamily I x Ψ) {W N : Set S}
    {g : ℝ → S → S} {c d : ℝ → S → ℝ} (h : ∀ u, IsShift I W N (g u) (c u) (d u))
    (hg : ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × S => g q.1 q.2) (univ ×ˢ W))
    (hc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × S => c q.1 q.2) (univ ×ˢ W))
    (hd : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × S => d q.1 q.2) (univ ×ˢ W))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hW : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, (Ψ i q).1 ∈ W) (hN : ∀ i, x i ∈ N) :
    IsLinkFamily I x fun i q =>
      SurfaceStringLink.heightShift (g (ρ q.1)) (c (ρ q.1)) (d (ρ q.1)) (Ψ i q) := by
  have hx : ∀ i, I.IsInteriorPoint (x i) := fun i =>
    ((h 0).interior _ ((h 0).fixed_subset (hN i))).1
  have hmem : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (u, t) ∈ heightDomain W N := fun i u t ht => by
    refine ⟨hW i (u, t) ⟨trivial, ht⟩, ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact Or.inr (by rw [hΨ.start]; exact hN i)
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact Or.inr (by rw [hΨ.finish]; exact hN i)
    exact Or.inl ((hΨ.profile hx u).height_mem i t ⟨h0, h1⟩)
  exact ⟨fun i => (contMDiffOn_heightShift h hg hc hd).comp
      ((hρ.comp contDiff_fst).contMDiff.contMDiffOn.prodMk (hΨ.smooth i))
      fun q hq => ⟨trivial, hW i q hq⟩,
    fun u => by
      convert (hΨ.link u).map (h (ρ u)).isMoveOn (fun i => i.elim0) fun i t ht => hmem i u t ht
        using 1,
    fun i u => by rw [hΨ.start]; exact (h (ρ u)).apply_eq (hN i),
    fun i u => by rw [hΨ.finish]; exact (h (ρ u)).apply_eq (hN i)⟩

end Canon.SurfaceStringLink
