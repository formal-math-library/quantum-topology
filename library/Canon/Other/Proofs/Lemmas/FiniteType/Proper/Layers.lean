import Canon.Other.Proofs.FiniteType.Goussarov.ProperVassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.SingularKnot
import Canon.Other.Proofs.Lemmas.FiniteType.PositiveTriple
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.Relink
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.Vassiliev
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy

/-!
# Layers with double points put into a link in a manifold

Layers with `d` double points in the place of a braid in a link with arcs give a singular link
with `d` double points, whose resolutions have signs in the place of zeros. So as a function of
the layers the class of the link, modulo the step `k + 1` of the Vassiliev–Goussarov filtration,
lets layers cancel their inverses and has order `k`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Module

namespace Canon.BraidWord

open Layer ComponentParam

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A frame carried by the differential of a positively oriented chart has the sign of its triple
product. -/
lemma isPositiveFrame_chart {o : Orientation ℝ V (Fin (finrank ℝ V))} (D : V →L[ℝ] V)
    (h : finrank ℝ V = 3)
    (hD : IsPositiveFrame o fun i => D (EuclideanSpace.single (Fin.cast h i) (1 : ℝ))) (ε : ℤˣ)
    {u v x : V} (hpos : 0 < ((ε : ℤ) : ℝ) * tripleProduct u v x) :
    IsPositiveFrame (if ε = 1 then o else -o) (![D u, D v, D x] ∘ Fin.cast h) := by
  obtain ⟨f, hf, rfl, hfv⟩ := hD
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr h.symm) with hb
  have hdet : b.det (![u, v, x] ∘ Fin.cast h) = tripleProduct u v x := by
    rw [hb, Module.Basis.det_reindex, ← basisFun_det_eq_tripleProduct]
    rfl
  have hbv : ∀ i, b i = EuclideanSpace.single (Fin.cast h i) (1 : ℝ) := fun i => by
    simp [hb, finCongr]
  have hval : f (![D u, D v, D x] ∘ Fin.cast h) =
      tripleProduct u v x * f fun i => D (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) := by
    have he := congrArg (fun g : V [⋀^Fin (finrank ℝ V)]→ₗ[ℝ] ℝ => g (![u, v, x] ∘ Fin.cast h))
      (AlternatingMap.eq_smul_basis_det b (f.compLinearMap D.toLinearMap))
    simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, smul_eq_mul,
      hdet] at he
    have e₁ : (fun i => (D.toLinearMap) ((![u, v, x] ∘ Fin.cast h) i)) =
        ![D u, D v, D x] ∘ Fin.cast h := by
      funext i
      obtain ⟨k, rfl⟩ := (finCongr h).symm.surjective i
      fin_cases k <;> rfl
    have e₂ : (fun i => D.toLinearMap (b i)) =
        fun i => D (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) := funext fun i => by
      rw [hbv]; rfl
    simp only [Function.comp_def] at e₁ he ⊢
    rw [e₁, e₂] at he
    rw [he, mul_comm]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos rfl, isPositiveFrame_rayOfNeZero, hval]
    exact mul_pos (by simpa using hpos) hfv
  · rw [if_neg (by decide), isPositiveFrame_neg_rayOfNeZero, hval]
    exact mul_neg_of_neg_of_pos (by simpa using hpos) hfv

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a m : ℕ}
  {e : V → M} {w : BraidWord m} {L : ProperLink J M c a}

/-- The curve of a parameter after the points have been moved. -/
lemma curve_map (ρ : M → M) (L : ProperLink J M c a) (p : ComponentParam c a) :
    p.curve (fun i t => ρ (L.circle i t)) (fun i t => ρ (L.arc i t)) =
      fun t => ρ (p.curve L.circle L.arc t) := by
  obtain ⟨i | i, t⟩ := p <;> rfl

lemma point_mem_image (L : ProperLink J M c a) {p : ComponentParam c a} (hp : p.IsValid) :
    p.point L.circle L.arc ∈ L.image := by
  obtain ⟨i | i, t⟩ := p
  · exact circle_mem_image L i t
  · exact arc_mem_image L i hp

lemma point_eq_of_isSame (L : ProperLink J M c a) {p q : ComponentParam c a} (hs : p.IsSame q) :
    p.point L.circle L.arc = q.point L.circle L.arc := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  obtain ⟨rfl, hk⟩ := hs
  rcases i with i | i
  · obtain ⟨k, hk⟩ := hk
    simp only at hk
    subst hk
    show L.circle i s = L.circle i (s + k)
    simpa using ((L.isProperLinkFamily.circle_periodic i).int_mul k s).symm
  · simp only [Sum.elim_inr] at hk
    subst hk
    rfl

/-- The speed at which the height in the box grows along a component. -/
def rate (e : V → M) (L : ProperLink J M c a) (p : ComponentParam c a) : ℝ :=
  deriv (fun s => Function.invFun e (p.curve L.circle L.arc s) 2) p.2

lemma rate_eq_of_isSame {p q : ComponentParam c a} (hs : p.IsSame q) :
    rate e L p = rate e L q := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  obtain ⟨rfl, hk⟩ := hs
  rcases i with i | i
  · obtain ⟨k, hk⟩ := hk
    simp only at hk
    subst hk
    set f : ℝ → ℝ := fun r => Function.invFun e (L.circle i r) 2
    have hf : Periodic f 1 := fun r => by simp only [f, L.isProperLinkFamily.circle_periodic i r]
    have hd : Periodic (deriv f) 1 := fun r => by
      rw [← deriv_comp_add_const, funext fun r => hf r]
    show deriv f s = deriv f (s + k)
    simpa using ((hd.int_mul k) s).symm
  · simp only [Sum.elim_inr] at hk
    subst hk
    rfl

namespace SeesBraidIn

variable (h : SeesBraidIn e w L)

include h

lemma exists_param (p : Fin m) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ q : ComponentParam c a, q.IsValid ∧ q.point L.circle L.arc = e (strand w p z) := by
  obtain ⟨hx, -⟩ := h.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, hz, rfl⟩, rfl⟩
  rcases hx with hx | hx <;> obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
  · exact ⟨(Sum.inl i, t), trivial, ht⟩
  · exact ⟨(Sum.inr i, t), ht.1, ht.2⟩

lemma isGraphs_strand : IsGraphs (strand w) :=
  (strand_eq_strands w ▸ isStrands_strands (Layer.ofWord w)
    (by rw [bottom_ofWord, h.isPure, inv_one]) (isSigned_ofWord w)).toIsGraphs

/-- An arc parameter on a strand is away from the ends. -/
lemma icc_mem_nhds {q : ComponentParam c a} (hq : q.IsValid) {p : Fin m} {z : ℝ}
    (hp : q.point L.circle L.arc = e (strand w p z)) (i : Fin a) (hi : q.1 = Sum.inr i) :
    Icc (0 : ℝ) 1 ∈ 𝓝 q.2 := by
  obtain ⟨_, t⟩ := q
  subst hi
  have hi := h.isInteriorPoint (strand w p z)
  rw [← hp, J.isInteriorPoint_iff_not_isBoundaryPoint] at hi
  have hne : ¬(t = 0 ∨ t = 1) := fun ht => hi ((L.isProperLinkFamily.arc_boundary i t hq).2 ht)
  push Not at hne
  exact Icc_mem_nhds (lt_of_le_of_ne hq.1 (Ne.symm hne.1)) (lt_of_le_of_ne hq.2 hne.2)

/-- Near an inner point of a strand a component is smooth and runs inside the link. -/
lemma curve_near {q : ComponentParam c a} (hq : q.IsValid) {p : Fin m} {z : ℝ}
    (hp : q.point L.circle L.arc = e (strand w p z)) :
    ContMDiffAt 𝓘(ℝ) J ∞ (q.curve L.circle L.arc) q.2 ∧
      (∀ᶠ s in 𝓝 q.2, q.curve L.circle L.arc s ∈ L.image) ∧
      curveVelocity J (q.curve L.circle L.arc) q.2 ≠ 0 := by
  have hL := L.isProperLinkFamily
  obtain ⟨i | i, t⟩ := q
  · exact ⟨hL.circle_smooth i t, Eventually.of_forall (circle_mem_image L i),
      hL.circle_velocity i t⟩
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 t := h.icc_mem_nhds hq hp i rfl
  refine ⟨(hL.arc_smooth i).contMDiffAt hI, ?_, ?_⟩
  · filter_upwards [hI] with s hs using arc_mem_image L i hs
  · have := hL.arc_velocity i t hq
    rwa [mfderivWithin_of_mem_nhds hI] at this

/-- Near a time at which a component is on a strand it is, where it meets the box, on that strand,
and it meets the box at inner heights. -/
lemma eventually_strand {q : ComponentParam c a} (hq : q.IsValid) {p : Fin m} {z : ℝ}
    (hp : q.point L.circle L.arc = e (strand w p z)) :
    ContDiffAt ℝ ∞ (fun s => Function.invFun e (q.curve L.circle L.arc s) 2) q.2 ∧
      ∀ᶠ s in 𝓝 q.2, (q.curve L.circle L.arc s ∈ e '' box m → q.curve L.circle L.arc s =
          e (strand w p (Function.invFun e (q.curve L.circle L.arc s) 2))) ∧
        (Function.invFun e (q.curve L.circle L.arc s) 2 ∈ Icc (0 : ℝ) 1 →
          q.curve L.circle L.arc s ∈ e '' box m) := by
  obtain ⟨hγ, himg, -⟩ := h.curve_near hq hp
  set γ := q.curve L.circle L.arc
  set t := q.2
  have hinv : ∀ y, Function.invFun e (e y) = y :=
    Function.leftInverse_invFun h.isOpenEmbedding.injective
  have ht : γ t = e (strand w p z) := hp
  have hy : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (fun s => Function.invFun e (γ s)) t :=
    (h.contMDiffAt_invFun (strand w p z)).comp_of_eq hγ ht
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp t
    (contMDiffAt_iff_contDiffAt.1 hy), ?_⟩
  set others : Set V := ⋃ q ∈ {q : Fin m | q ≠ p}, strand w q '' Icc 0 1
  have hclosed : IsClosed others := ((Set.toFinite _).isCompact_biUnion fun q _ =>
    isCompact_Icc.image (contDiff_strand w q).continuous).isClosed
  have hnot : strand w p z ∉ others := fun hc => by
    obtain ⟨q, hq, z', -, hqz⟩ := mem_iUnion₂.1 hc
    exact hq (strand_injective w hqz).1
  obtain ⟨⟨hx1, hx2⟩, hy1⟩ := strand_mem_box w p (w.length * (1 - z))
  rw [abs_le] at hy1
  set U : Set V := ((fun x : V => x 0) ⁻¹' Ioo (0 : ℝ) (m + 1) ∩
    (fun x : V => x 1) ⁻¹' Ioo (-1 : ℝ) 1) ∩ othersᶜ
  have hU : IsOpen U := ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))).inter hclosed.isOpen_compl
  have hmem : strand w p z ∈ U := by
    refine ⟨?_, hnot⟩
    simp only [mem_inter_iff, mem_preimage, mem_Ioo, strand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, by linarith [hy1.1], by linarith [hy1.2]⟩
  filter_upwards [himg, hγ.continuousAt.eventually_mem
    (by rw [ht]; exact h.isOpenEmbedding.isOpenMap.image_mem_nhds (hU.mem_nhds hmem))]
    with s hsi ⟨y, ⟨⟨h0, h1⟩, ho⟩, hys⟩
  refine ⟨fun hb => ?_, fun h2 => ?_⟩
  · obtain ⟨_, hv, hev⟩ := h.inter_box.subset ⟨hsi, hb⟩
    obtain ⟨r, x, hx, rfl⟩ := mem_iUnion.1 hv
    obtain rfl : r = p := by_contra fun hr => ho (mem_iUnion₂.2
      ⟨r, hr, x, hx, h.isOpenEmbedding.injective (hev.trans hys.symm)⟩)
    rw [← hev, hinv, strand_two]
  · rw [← hys, hinv] at h2
    exact ⟨y, ⟨Ioo_subset_Icc_self h0, Ioo_subset_Icc_self h1, h2⟩, hys⟩

/-- The velocity at an inner point of a strand after other graphs have taken its place. -/
lemma curveVelocity_relink {P : Fin m → ℝ → V} (hP : IsGraphs P) {q : ComponentParam c a}
    (hq : q.IsValid) {p : Fin m} {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hp : q.point L.circle L.arc = e (strand w p z)) :
    (curveVelocity J (fun s => relink e (strand w) P (q.curve L.circle L.arc s)) q.2 : V) =
      rate e L q • differential (𝓡 3) J e (P p z) (deriv (P p) z) := by
  obtain ⟨hy2, hon⟩ := h.eventually_strand hq hp
  obtain ⟨hγ, -, -⟩ := h.curve_near hq hp
  set γ := q.curve L.circle L.arc with hγdef
  set t := q.2
  have ht : γ t = e (strand w p z) := hp
  have e2 : Function.invFun e (γ t) 2 = z := by
    rw [ht, Function.leftInverse_invFun h.isOpenEmbedding.injective, strand_two]
  have hev : (fun s => relink e (strand w) P (γ s)) =ᶠ[𝓝 t]
      (fun z => e (P p z)) ∘ fun s => Function.invFun e (γ s) 2 := by
    filter_upwards [hon, hy2.continuousAt.eventually_mem (e2.symm ▸ isOpen_Ioo.mem_nhds hz)]
      with s hs hs2
    simp only [Function.comp_apply]
    rw [hs.1 (hs.2 (Ioo_subset_Icc_self hs2))]
    simp only [Function.leftInverse_invFun h.isOpenEmbedding.injective _, strand_two]
    exact h.relink_strand P p (Ioo_subset_Icc_self hs2)
  have hd : curveVelocity J (fun s => relink e (strand w) P (γ s)) t =
      curveVelocity J ((fun z => e (P p z)) ∘ fun s => Function.invFun e (γ s) 2) t := by
    simp only [curveVelocity, hev.mfderiv_eq]
    rfl
  refine hd.trans ?_
  have hPm : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (P p) z :=
    ((hP.contDiff p).differentiable (by simp) z).mdifferentiableAt
  have hem : MDifferentiableAt (𝓡 3) J e (P p z) := h.contMDiff.mdifferentiableAt (by simp)
  rw [curveVelocity_comp (by rw [e2]; exact hem.comp z hPm) (hy2.differentiableAt (by simp)), e2]
  refine congrArg (fun v : V => rate e L q • v) ?_
  show (mfderiv 𝓘(ℝ) J (e ∘ P p) z (1 : ℝ) : V) = _
  rw [mfderiv_comp z hem hPm]
  show differential (𝓡 3) J e (P p z) (mfderiv 𝓘(ℝ) (𝓡 3) (P p) z (1 : ℝ)) = _
  rw [mfderiv_eq_fderiv]
  exact congrArg _ (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := P p) (x := z))

lemma rate_ne_zero {q : ComponentParam c a} (hq : q.IsValid) {p : Fin m} {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (hp : q.point L.circle L.arc = e (strand w p z)) :
    rate e L q ≠ 0 := fun h0 => by
  have hv := h.curveVelocity_relink h.isGraphs_strand hq hz hp
  rw [h0, zero_smul] at hv
  rw [show (fun s => relink e (strand w) (strand w) (q.curve L.circle L.arc s)) =
    q.curve L.circle L.arc from funext fun s => relink_self _] at hv
  exact (h.curve_near hq hp).2.2 hv

section Singular

variable {l : List (Layer m)} (D : Doubles l) (hb : bottom l = 1) (hl : IsValid l)

include hb hl in
/-- Two parameters with one point in the layers are one or lie on the two strands of a double
point. -/
lemma meet {p q : ComponentParam c a} (hp : p.IsValid) (hq : q.IsValid)
    (hpq : relink e (strand w) (Layer.strands l) (p.point L.circle L.arc) =
      relink e (strand w) (Layer.strands l) (q.point L.circle L.arc)) (hne : ¬p.IsSame q) :
    ∃ j, relink e (strand w) (Layer.strands l) (p.point L.circle L.arc) =
        e (Layer.strands l (D.left j) (D.height j)) ∧
      (p.point L.circle L.arc = e (strand w (D.left j) (D.height j)) ∧
          q.point L.circle L.arc = e (strand w (D.right j) (D.height j)) ∨
        p.point L.circle L.arc = e (strand w (D.right j) (D.height j)) ∧
          q.point L.circle L.arc = e (strand w (D.left j) (D.height j))) := by
  obtain ⟨r, r', z, hr, hz, h₁, h₂, he⟩ := (h.eq_or_meet (isGraphs_of_isValid hb hl)
    (point_mem_image L hp) (point_mem_image L hq) hpq).resolve_left
      fun he => hne (L.isSame_of_point_eq hp hq he)
  obtain ⟨j, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := D.exists_meet hr he
  · exact ⟨j, by rw [h₁, h.relink_strand _ _ hz], Or.inl ⟨h₁, h₂⟩⟩
  · exact ⟨j, by rw [h₁, h.relink_strand _ _ hz, D.meet], Or.inr ⟨h₁, h₂⟩⟩

include hb hl in
lemma double_injective {j j' : Fin (zeros l)} (he : e (Layer.strands l (D.left j) (D.height j)) =
    e (Layer.strands l (D.left j') (D.height j'))) : j = j' :=
  D.eq_of_height j (by
    simpa [(isGraphs_of_isValid hb hl).height] using
      congrArg (fun x : V => x 2) (h.isOpenEmbedding.injective he))

include hb hl in
/-- The velocities at a double point are multiples of those of the two strands. -/
lemma velocity_double {q : ComponentParam c a} (hq : q.IsValid) {r : Fin m} (j : Fin (zeros l))
    (hr : r = D.left j ∨ r = D.right j)
    (hp : q.point L.circle L.arc = e (strand w r (D.height j))) :
    q.velocity J (fun i t => relink e (strand w) (Layer.strands l) (L.circle i t))
        (fun i t => relink e (strand w) (Layer.strands l) (L.arc i t)) =
      differential (𝓡 3) J e (Layer.strands l (D.left j) (D.height j))
        (rate e L q •
          !₂[if r = D.left j then -(2 * (l.length : ℝ)) else 2 * l.length, 0, 1]) := by
  have hv := h.curveVelocity_relink (isGraphs_of_isValid hb hl) hq (D.height_mem j) hp
  rw [D.deriv_strands j hb hl r hr] at hv
  rw [q.velocity_eq_curveVelocity (h.icc_mem_nhds hq hp),
    (congrArg (fun γ => (curveVelocity J γ q.2 : V)) (curve_map _ L q)).trans hv, map_smul]
  rcases hr with rfl | rfl
  · rfl
  · rw [D.meet]

/-- The singular link that carries the layers in the box. -/
def singularLink : SingularProperLink J M c a where
  circle i t := relink e (strand w) (Layer.strands l) (L.circle i t)
  arc i t := relink e (strand w) (Layer.strands l) (L.arc i t)
  isProperImmersionFamily := h.isProperImmersionFamily_relink (isGraphs_of_isValid hb hl)
  eq_or_eq p q r hp hq hr hpq hpr := by
    simp only [ComponentParam.point, curve_map] at hpq hpr
    by_contra hne
    push Not at hne
    obtain ⟨h₁, h₂, h₃⟩ := hne
    obtain ⟨j, e₁, hj⟩ := h.meet D hb hl hp hq hpq h₁
    obtain ⟨j', e₂, hj'⟩ := h.meet D hb hl hp hr hpr h₂
    obtain rfl := h.double_injective D hb hl (e₁.symm.trans e₂)
    have hLR : e (strand w (D.left j) (D.height j)) ≠ e (strand w (D.right j) (D.height j)) :=
      fun he => D.right_ne_left j (strand_injective w (h.isOpenEmbedding.injective he)).1.symm
    rcases hj with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;> rcases hj' with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
    · exact h₃ (L.isSame_of_point_eq hq hr (a₂.trans b₂.symm))
    · exact hLR (a₁.symm.trans b₁)
    · exact hLR (b₁.symm.trans a₁)
    · exact h₃ (L.isSame_of_point_eq hq hr (a₂.trans b₂.symm))
  interior_of_double p q hp hq hpq hne := by
    simp only [ComponentParam.point, curve_map] at hpq ⊢
    obtain ⟨j, e₁, -⟩ := h.meet D hb hl hp hq hpq hne
    exact e₁ ▸ h.isInteriorPoint _
  transverse p q hp hq hpq hne := by
    simp only [ComponentParam.point, curve_map] at hpq
    obtain ⟨j, -, hj⟩ := h.meet D hb hl hp hq hpq hne
    have hn : (0 : ℝ) < l.length := by
      linarith [D.length_lt j, (Nat.cast_nonneg (D.pre j).length : (0 : ℝ) ≤ _)]
    have key : ∀ {p q : ComponentParam c a}, p.IsValid → q.IsValid →
        p.point L.circle L.arc = e (strand w (D.left j) (D.height j)) →
        q.point L.circle L.arc = e (strand w (D.right j) (D.height j)) →
        LinearIndependent ℝ
          ![p.velocity J (fun i t => relink e (strand w) (Layer.strands l) (L.circle i t))
              (fun i t => relink e (strand w) (Layer.strands l) (L.arc i t)),
            q.velocity J (fun i t => relink e (strand w) (Layer.strands l) (L.circle i t))
              (fun i t => relink e (strand w) (Layer.strands l) (L.arc i t))] := by
      intro p q hp hq h₁ h₂
      rw [h.velocity_double D hb hl hp j (Or.inl rfl) h₁, if_pos rfl,
        h.velocity_double D hb hl hq j (Or.inr rfl) h₂, if_neg (D.right_ne_left j)]
      refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      have hinj : Function.Injective
          (differential (𝓡 3) J e (Layer.strands l (D.left j) (D.height j))) :=
        (h.bijective _).injective
      rw [← map_smul, ← map_smul, ← map_add] at hst
      have hv := hinj (hst.trans (map_zero _).symm)
      have h0 := congrArg (fun x : V => x 0) hv
      have h2 := congrArg (fun x : V => x 2) hv
      simp at h0 h2
      have hs : s * rate e L p = 0 := by nlinarith
      have ht : t * rate e L q = 0 := by linarith
      exact ⟨(mul_eq_zero.1 hs).resolve_right (h.rate_ne_zero hp (D.height_mem j) h₁),
        (mul_eq_zero.1 ht).resolve_right (h.rate_ne_zero hq (D.height_mem j) h₂)⟩
    rcases hj with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩
    · exact key hp hq a₁ a₂
    · exact LinearIndependent.pair_symm_iff.1 (key hq hp a₂ a₁)
  finite_doublePoints := by
    refine (Set.finite_range fun j => e (Layer.strands l (D.left j) (D.height j))).subset ?_
    rintro _ ⟨p, q, hp, hq, hne, rfl, hpq⟩
    simp only [ComponentParam.point, curve_map] at hpq ⊢
    obtain ⟨j, e₁, -⟩ := h.meet D hb hl hp hq hpq.symm hne
    exact ⟨j, e₁.symm⟩

include hb hl in
lemma exists_doublePoint_equiv :
    ∃ E : Fin (zeros l) ≃ (h.singularLink D hb hl).doublePoints,
      ∀ j, (E j : M) = e (Layer.strands l (D.left j) (D.height j)) := by
  classical
  have hmem : ∀ j, e (Layer.strands l (D.left j) (D.height j)) ∈
      (h.singularLink D hb hl).doublePoints := fun j => by
    rw [SingularProperLink.doublePoints, Set.Finite.mem_toFinset]
    obtain ⟨p, hp, h₁⟩ := h.exists_param (D.left j) (Ioo_subset_Icc_self (D.height_mem j))
    obtain ⟨q, hq, h₂⟩ := h.exists_param (D.right j) (Ioo_subset_Icc_self (D.height_mem j))
    refine ⟨p, q, hp, hq, fun hs => D.right_ne_left j (strand_injective w
      (h.isOpenEmbedding.injective ((h₂.symm.trans (point_eq_of_isSame L hs).symm).trans h₁))).1,
      ?_, ?_⟩ <;> simp only [ComponentParam.point, singularLink, curve_map]
    · exact (congrArg _ h₁).trans (h.relink_strand _ _ (Ioo_subset_Icc_self (D.height_mem j)))
    · exact ((congrArg _ h₂).trans (h.relink_strand _ _ (Ioo_subset_Icc_self
        (D.height_mem j)))).trans (congrArg e (D.meet j).symm)
  refine ⟨Equiv.ofBijective (fun j => ⟨_, hmem j⟩) ⟨fun j j' he => ?_, ?_⟩, fun j => rfl⟩
  · exact h.double_injective D hb hl (congrArg Subtype.val he)
  · rintro ⟨x, hx⟩
    rw [SingularProperLink.doublePoints, Set.Finite.mem_toFinset] at hx
    obtain ⟨p, q, hp, hq, hne, hpx, hqx⟩ := hx
    simp only [ComponentParam.point, singularLink, curve_map] at hpx hqx
    obtain ⟨j, e₁, -⟩ := h.meet D hb hl hp hq (hpx.trans hqx.symm) hne
    exact ⟨j, Subtype.ext (e₁.symm.trans hpx)⟩

end Singular

open Classical in
/-- The class of the link with other strands in the box. -/
def relinkClass (P : Fin m → ℝ → V) : ProperLinkType J M c a :=
  if hP : IsStrands P then (h.relinkLink hP).type else L.type

lemma relinkClass_eq {P : Fin m → ℝ → V} (hP : IsStrands P) :
    h.relinkClass P = (h.relinkLink hP).type := dif_pos hP

lemma relinkClass_family {P : ℝ → Fin m → ℝ → V}
    (hP : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, IsStrands (P s))
    (hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand ([] : BraidWord m) p z) :
    h.relinkClass (P 0) = h.relinkClass (P 1) := by
  rw [h.relinkClass_eq (hs 0 (by simp)), h.relinkClass_eq (hs 1 (by simp))]
  exact Quot.eqvGen_sound (.rel _ _ (h.isIsotopic_relinkLink hP hs hout))

section Resolution

variable {l : List (Layer m)} (D : Doubles l) (hb : bottom l = 1) (hl : IsValid l)
  (o : ManifoldOrientation J M)

include hb hl in
/-- With the signs turned by those of the crossings in the chart, the layers are the
resolution. -/
lemma isResolution_family (hpos : Skein.IsPositiveEmbedding o e) (σ : Fin (zeros l) → ℤˣ)
    (E : Fin (zeros l) ≃ (h.singularLink D hb hl).doublePoints)
    (hE : ∀ j, (E j : M) = e (Layer.strands l (D.left j) (D.height j)))
    (P Q : Fin (zeros l) → ComponentParam c a) (hP : ∀ j, (P j).IsValid ∧
      (P j).point L.circle L.arc = e (strand w (D.left j) (D.height j)))
    (hQ : ∀ j, (Q j).IsValid ∧
      (Q j).point L.circle L.arc = e (strand w (D.right j) (D.height j)))
    (ε : (h.singularLink D hb hl).doublePoints → ℤˣ)
    (hε : ∀ j, ε (E j) = σ j * if 0 < rate e L (P j) * rate e L (Q j) then 1 else -1) :
    (h.singularLink D hb hl).IsResolution o ε
      (h.relinkClass (Layer.strands (subst (Layer.seq σ) l))) := by
  have hL := L.isProperLinkFamily
  have hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, family l σ s p z = strand ([] : BraidWord m) p z :=
    fun s p z hz => graph_straight (Nat.cast_nonneg _)
      (straight_of_bottom _ (by rw [bottom_subst, hb])) p hz
  refine ⟨fun i q => relink e (strand w) (family l σ q.1) (L.circle i q.2),
    fun i q => relink e (strand w) (family l σ q.1) (L.arc i q.2),
    ⟨fun i => ?_, fun i => h.contMDiffOn_relink (contDiff_family σ) hout (hL.arc_smooth i)
      fun t ht => arc_mem_image L i ht, fun i t => ?_, fun i t _ => ?_, fun i u _ => ⟨?_, ?_⟩,
      fun u hu => h.isProperLinkFamily_relink (isStrands_family hb hl σ hu), ?_⟩,
    h.relinkLink (isStrands_family hb hl σ ⟨one_pos, le_rfl⟩), fun i t => rfl,
    fun i t _ => rfl, ?_⟩
  · rw [← contMDiffOn_univ, ← univ_prod_univ]
    exact h.contMDiffOn_relink (contDiff_family σ) hout (hL.circle_smooth i).contMDiffOn
      fun t _ => circle_mem_image L i t
  · simp only [family_zero]; rfl
  · simp only [family_zero]; rfl
  · have hbd := (hL.arc_boundary i 0 (by simp)).2 (Or.inl rfl)
    exact (h.relink_of_isBoundaryPoint _ hbd).trans (h.relink_of_isBoundaryPoint _ hbd).symm
  · have hbd := (hL.arc_boundary i 1 (by simp)).2 (Or.inr rfl)
    exact (h.relink_of_isBoundaryPoint _ hbd).trans (h.relink_of_isBoundaryPoint _ hbd).symm
  · intro x p q hp hq hpx hqx hne
    simp only [ComponentParam.point, singularLink, curve_map] at hpx hqx
    obtain ⟨j, e₁, hj⟩ := h.meet D hb hl hp hq (hpx.trans hqx.symm) hne
    obtain rfl : E j = x := Subtype.ext ((hE j).trans (e₁.symm.trans hpx))
    obtain ⟨-, -, hfin, hframe⟩ := hpos
    refine ⟨hfin, ?_⟩
    set X := Layer.strands l (D.left j) (D.height j)
    set dE := differential (𝓡 3) J e X
    have hshift : ∀ (q : ComponentParam c a) (r : Fin m), (r = D.left j ∨ r = D.right j) →
        q.point L.circle L.arc = e (strand w r (D.height j)) →
        q.shift J (fun i q => relink e (strand w) (family l σ q.1) (L.circle i q.2))
            (fun i q => relink e (strand w) (family l σ q.1) (L.arc i q.2)) =
          dE (deriv (fun u => family l σ u r (D.height j)) 0) := by
      intro q r hr hq
      have hfun : (fun u => Sum.elim
          (fun i q => relink e (strand w) (family l σ q.1) (L.circle i q.2))
          (fun i q => relink e (strand w) (family l σ q.1) (L.arc i q.2)) q.1 (u, q.2)) =
          e ∘ fun u => family l σ u r (D.height j) := funext fun u => by
        refine Eq.trans ?_ ((congrArg (relink e (strand w) (family l σ u)) hq).trans
          (h.relink_strand _ _ (Ioo_subset_Icc_self (D.height_mem j))))
        obtain ⟨i | i, t⟩ := q <;> rfl
      have h0 : family l σ 0 r (D.height j) = X := by
        rw [family_zero]
        rcases hr with rfl | rfl
        · rfl
        · exact (D.meet j).symm
      have hdiff : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (fun u => family l σ u r (D.height j)) 0 :=
        (((contDiff_family σ r).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by simp) 0).mdifferentiableAt
      rw [ComponentParam.shift, hfun]
      show (mfderiv 𝓘(ℝ) J (e ∘ fun u => family l σ u r (D.height j)) 0 (1 : ℝ) : V) = _
      rw [mfderiv_comp 0 (h.contMDiff.mdifferentiableAt (by simp)) hdiff, mfderiv_eq_fderiv]
      show differential (𝓡 3) J e _ (fderiv ℝ _ 0 1) = _
      exact (congrArg (differential (𝓡 3) J e _) (fderiv_apply_one_eq_deriv (𝕜 := ℝ)
        (f := fun u => family l σ u r (D.height j)) (x := 0))).trans (by rw [h0])
    have hdiff : deriv (fun u => family l σ u (D.left j) (D.height j)) 0 -
        deriv (fun u => family l σ u (D.right j) (D.height j)) 0 =
        ((σ j : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      have hd : ∀ r, DifferentiableAt ℝ (fun u => family l σ u r (D.height j)) 0 := fun r =>
        ((contDiff_family σ r).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
      rw [← deriv_fun_sub (hd _) (hd _), funext (family_left_sub_right D σ j),
        ((hasDerivAt_id' (0 : ℝ)).smul_const _).deriv, one_smul]
    have hn : (0 : ℝ) < l.length := by
      linarith [D.length_lt j, (Nat.cast_nonneg (D.pre j).length : (0 : ℝ) ≤ _)]
    have hcr : ∀ {p q : ComponentParam c a}, p.IsValid → q.IsValid →
        p.point L.circle L.arc = e (strand w (D.left j) (D.height j)) →
        q.point L.circle L.arc = e (strand w (D.right j) (D.height j)) →
        0 < ((ε (E j) : ℤ) : ℝ) * (rate e L p * rate e L q * ((σ j : ℤ) : ℝ)) := by
      intro p q hp hq h₁ h₂
      have hPp := rate_eq_of_isSame (e := e) (L := L)
        (L.isSame_of_point_eq (hP j).1 hp ((hP j).2.trans h₁.symm))
      have hQq := rate_eq_of_isSame (e := e) (L := L)
        (L.isSame_of_point_eq (hQ j).1 hq ((hQ j).2.trans h₂.symm))
      rw [hε j, hPp, hQq]
      have hne0 : rate e L p * rate e L q ≠ 0 := mul_ne_zero
        (h.rate_ne_zero hp (D.height_mem j) h₁) (h.rate_ne_zero hq (D.height_mem j) h₂)
      rcases lt_or_gt_of_ne hne0 with hneg | hps
      · rcases Int.units_eq_one_or (σ j) with e' | e' <;> simp [e', not_lt.2 hneg.le, hneg]
      · rcases Int.units_eq_one_or (σ j) with e' | e' <;> simp [e', hps]
    have hx : (if ε (E j) = 1 then o.orient (E j : M) else -o.orient (E j : M)) =
        if ε (E j) = 1 then o.orient (e X) else -o.orient (e X) := by rw [hE j]
    rw [hx]
    generalize ε (E j) = s at hcr ⊢
    simp only [singularLink]
    rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h.velocity_double D hb hl hp j (Or.inl rfl) h₁, if_pos rfl,
        h.velocity_double D hb hl hq j (Or.inr rfl) h₂, if_neg (D.right_ne_left j),
        hshift p _ (Or.inl rfl) h₁, hshift q _ (Or.inr rfl) h₂, ← map_sub, hdiff]
      refine isPositiveFrame_chart dE hfin (hframe X) _ ?_
      have := hcr hp hq h₁ h₂
      simp [tripleProduct, Matrix.det_fin_three]
      exact lt_of_lt_of_eq (mul_pos (mul_pos this hn) four_pos) (by ring)
    · rw [h.velocity_double D hb hl hp j (Or.inr rfl) h₁, if_neg (D.right_ne_left j),
        h.velocity_double D hb hl hq j (Or.inl rfl) h₂, if_pos rfl,
        hshift p _ (Or.inr rfl) h₁, hshift q _ (Or.inl rfl) h₂, ← map_sub, ← neg_sub, hdiff]
      refine isPositiveFrame_chart dE hfin (hframe X) _ ?_
      have := hcr hq hp h₂ h₁
      simp [tripleProduct, Matrix.det_fin_three]
      exact lt_of_lt_of_eq (mul_pos (mul_pos this hn) four_pos) (by ring)
  · rw [h.relinkClass_eq (by simpa [family] using isStrands_family hb hl σ ⟨one_pos, le_rfl⟩)]
    simp [family]

include hb hl in
/-- The alternating sum over layers with `d` double points lies in the step `d`. -/
theorem sum_relinkClass_mem (hpos : Skein.IsPositiveEmbedding o e) :
    ∑ σ : Fin (zeros l) → ℤˣ, ((∏ j, σ j : ℤˣ) : ℤ) • Finsupp.single
        (h.relinkClass (Layer.strands (subst (Layer.seq σ) l))) (1 : ℤ) ∈
      vassilievFiltration c a o (zeros l) := by
  classical
  obtain ⟨D⟩ := Doubles.exists_doubles l
  obtain ⟨E, hE⟩ := h.exists_doublePoint_equiv D hb hl
  choose P hP using fun j => h.exists_param (D.left j) (Ioo_subset_Icc_self (D.height_mem j))
  choose Q hQ using fun j => h.exists_param (D.right j) (Ioo_subset_Icc_self (D.height_mem j))
  set τ : Fin (zeros l) → ℤˣ := fun j => if 0 < rate e L (P j) * rate e L (Q j) then 1 else -1
  let T : (Fin (zeros l) → ℤˣ) ≃ ((h.singularLink D hb hl).doublePoints → ℤˣ) :=
    { toFun := fun σ p => σ (E.symm p) * τ (E.symm p)
      invFun := fun ε j => ε (E j) * τ j
      left_inv := fun σ => by funext j; simp [mul_assoc, Int.units_mul_self]
      right_inv := fun ε => by funext p; simp [mul_assoc, Int.units_mul_self] }
  let K := fun ε : (h.singularLink D hb hl).doublePoints → ℤˣ =>
    h.relinkClass (Layer.strands (subst (Layer.seq (T.symm ε)) l))
  have hmem : (∑ ε : (h.singularLink D hb hl).doublePoints → ℤˣ,
      Finsupp.single (K ε) ((∏ y, ε y : ℤˣ) : ℤ)) ∈ vassilievFiltration c a o (zeros l) := by
    refine AddSubgroup.subset_closure ⟨h.singularLink D hb hl, ?_, K, fun ε => ?_, rfl⟩
    · rw [← Fintype.card_coe, ← Fintype.card_congr E, Fintype.card_fin]
    · exact h.isResolution_family D hb hl o hpos (T.symm ε) E hE P Q hP hQ ε fun j => by
        show ε (E j) = ε (E j) * τ j * τ j
        rw [mul_assoc, Int.units_mul_self, mul_one]
  rw [← T.sum_comp] at hmem
  have hterm : ∀ σ : Fin (zeros l) → ℤˣ, Finsupp.single (K (T σ)) ((∏ y, T σ y : ℤˣ) : ℤ) =
      ((∏ j, τ j : ℤˣ) : ℤ) • (((∏ j, σ j : ℤˣ) : ℤ) • Finsupp.single
        (h.relinkClass (Layer.strands (subst (Layer.seq σ) l))) (1 : ℤ)) := by
    intro σ
    have h2 : (∏ p, T σ p : ℤˣ) = (∏ j, τ j) * ∏ j, σ j := by
      rw [← E.prod_comp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by simp [T, mul_comm]
    simp only [K, Equiv.symm_apply_apply, h2, Units.val_mul, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  simp only [hterm, ← Finset.smul_sum] at hmem
  rcases Int.units_eq_one_or (∏ j, τ j) with e' | e'
  · simpa [e'] using hmem
  · simpa [e'] using neg_mem hmem

end Resolution

end SeesBraidIn

end Canon.BraidWord
