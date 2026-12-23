import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems.Planar
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.CollarTwist
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ReversedRegluing

/-!
# An isotopy of the middle surface realised by the flow

An isotopy `Φ` of the middle surface of a flow with one source and one sink is put into the
collar. The new flow has the same zeros and graphs; on the same surface the points coming from a
given zero are the same and those going to one are moved by `Φ 1`. Orbits through the points
fixed by the isotopy are kept.

## Main results

* `HeegaardFlow.MiddleSurface.isotopyFlow`, `isotopySurface`: the moved flow and its middle
  surface.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)
  {Φ : ℝ → (m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)}
  {hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × m.surface.carrier => Φ p.1 p.2}
  {hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun p : ℝ × m.surface.carrier => (Φ p.1).symm p.2}

/-- The twisted collar preserves orientations. -/
theorem preservesOrientation_collar_collarTwistMap (h0 : ∀ q, Φ 0 q = q)
    (z : m.surface.carrier × ℝ) :
    PreservesOrientation
      (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (m.collar ∘ collarTwistMap Φ hΦ hΦ') z).toLinearMap
      (prodOrientation (m.surface.orientation.orient z.1) realOrientation)
      (M.orientation.orient (m.collar (collarTwistMap Φ hΦ hΦ' z))) := by
  let g : ℝ × (m.surface.carrier × ℝ) → M.carrier := fun a =>
    m.collar ((Φ (a.1 * smoothTransition a.2.2)).symm a.2.1, a.2.2)
  have hg : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) (𝓡 3) ∞ g :=
    m.isLocalDiffeomorph.contMDiff.comp <| (hΦ'.comp
      ((contMDiff_fst.smul (smoothTransition.contDiff.contMDiff.comp
        (contMDiff_snd.comp contMDiff_snd))).prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  let T : ℝ → (m.surface.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
      (m.surface.carrier × ℝ) := fun u =>
    collarTwistMap (fun a => Φ (u * a))
      (hΦ.comp ((((contDiff_const (c := u)).mul contDiff_id).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd))
      (hΦ'.comp ((((contDiff_const (c := u)).mul contDiff_id).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd))
  have hT : ∀ u, (fun w => g (u, w)) = m.collar ∘ T u := fun u => funext fun w => by
    simp [g, T, collarTwistMap_apply]
  have hone : m.collar ∘ collarTwistMap Φ hΦ hΦ' = fun w => g (1, w) := funext fun w => by
    simp [g, collarTwistMap_apply]
  have hzero : (fun w => g (0, w)) = m.collar := funext fun w => by
    simp only [g, zero_mul]
    exact congrArg m.collar (Prod.ext ((Φ 0).symm_apply_eq.2 (h0 w.1).symm) rfl)
  rw [show m.collar (collarTwistMap Φ hΦ hΦ' z) = g (1, z) from congrFun hone z, hone]
  refine preservesOrientation_family (fun t => (hg.of_le (by simp)).contMDiffAt) (fun t => ?_) _ _
    ?_
  · rw [hT t]
    exact bijective_differential
      (((T t).isLocalDiffeomorph z).comp (K := 𝓡 3) (P := M.carrier) (m.isLocalDiffeomorph _))
      (by simp)
  · rw [show g (0, z) = m.collar z from congrFun hzero z, hzero]
    exact m.preservesOrientation z

variable (hΦ hΦ') (h0 : ∀ q, Φ 0 q = q)

include h0 in
/-- There is a flow with one source and one sink which translates the twisted collar and is the
old one outside it. -/
theorem exists_isotopyFlow : ∃ H' : HeegaardFlow M, H'.zeros = H.zeros ∧
    H'.lowGraph = H.lowGraph ∧ H'.highGraph = H.highGraph ∧
    (∀ p s t, H'.flow t (m.collar (collarTwistMap Φ hΦ hΦ' (p, s))) =
      m.collar (collarTwistMap Φ hΦ hΦ' (p, t + s))) ∧
    (∀ x ∉ range m.collar, ∀ t, H'.flow t x = H.flow t x) ∧
    ∀ x ∉ m.collar '' (univ ×ˢ Icc (0 : ℝ) 1), H'.field x = H.field x := by
  have := m.connectedSpace
  obtain ⟨L, hz, hcol, hout, hfield, -⟩ := LinearZeroFlow.exists_twist (L := H.toLinearZeroFlow)
    (hΦ := hΦ) (hΦ' := hΦ') m.injective m.flow_collar (fun _ p hp => (hp (mem_univ p)).elim)
    isCompact_univ m.isLocalDiffeomorph h0
  have htop : ∀ {i : ℕ} {x q}, (i = 1 ∧ q ∈ H.zeros 1 ∨ i = 3 ∧ q ∈ H.zeros 3) →
      x ∈ range m.collar → Tendsto (fun t => L.flow t x) atTop (𝓝 q) → i = 3 := by
    rintro i x q (⟨rfl, hq⟩ | ⟨rfl, -⟩) hx hlim
    · exfalso
      obtain ⟨p, s, rfl⟩ := LinearZeroFlow.exists_collarTwistMap_eq (hΦ := hΦ) (hΦ' := hΦ') hx
      refine (m.mem_range_iff.1 (mem_range_self ((Φ 1).symm p, s))).1
        (Or.inr ⟨q, hq, hlim.congr' ?_⟩)
      filter_upwards [eventually_ge_atTop (1 - s)] with t ht
      rw [hcol, collarTwistMap_of_one_le (by linarith : (1 : ℝ) ≤ t + s), m.flow_collar]
    · rfl
  have hbot : ∀ {x q}, q ∈ H.zeros 2 → x ∈ range m.collar →
      ¬Tendsto (fun t => L.flow t x) atBot (𝓝 q) := fun {x q} hq hx hlim => by
    obtain ⟨p, s, rfl⟩ := LinearZeroFlow.exists_collarTwistMap_eq (hΦ := hΦ) (hΦ' := hΦ') hx
    refine (m.mem_range_iff.1 (mem_range_self (p, s))).2 (Or.inr ⟨q, hq, hlim.congr' ?_⟩)
    filter_upwards [eventually_le_atBot (-s)] with t ht
    rw [hcol, collarTwistMap_of_nonpos h0 (by linarith : t + s ≤ 0), m.flow_collar]
  have hone : ∀ {x q}, q ∈ H.zeros 1 → Tendsto (fun t => L.flow t x) atTop (𝓝 q) →
      x ∉ range m.collar := fun hq hlim hx =>
    absurd (htop (.inl ⟨rfl, hq⟩) hx hlim) (by norm_num)
  have hlow : L.lowGraph = H.lowGraph := by
    ext x
    simp only [LinearZeroFlow.lowGraph, hz, mem_union, mem_ofPred_eq]
    refine or_congr_right ⟨fun ⟨q, hq, hlim⟩ => ⟨q, hq, ?_⟩, fun ⟨q, hq, hlim⟩ => ⟨q, hq, ?_⟩⟩
    · exact hlim.congr fun t => hout x (hone hq hlim) t
    · refine hlim.congr fun t => (hout x (fun hx => ?_) t).symm
      exact (m.mem_range_iff.1 hx).1 (.inr ⟨q, hq, hlim⟩)
  have hhigh : L.highGraph = H.highGraph := by
    ext x
    simp only [LinearZeroFlow.highGraph, hz, mem_union, mem_ofPred_eq]
    refine or_congr_right ⟨fun ⟨q, hq, hlim⟩ => ⟨q, hq, ?_⟩, fun ⟨q, hq, hlim⟩ => ⟨q, hq, ?_⟩⟩
    · exact hlim.congr fun t => hout x (fun hx => hbot hq hx hlim) t
    · refine hlim.congr fun t => (hout x (fun hx => ?_) t).symm
      exact (m.mem_range_iff.1 hx).2 (.inr ⟨q, hq, hlim⟩)
  refine ⟨{
    toLinearZeroFlow := L
    hasBranchesToExtrema := ⟨fun x q hq hne hlim => ?_, fun x q hq hne hlim => ?_⟩
    card_zeros_zero := by rw [hz]; exact H.card_zeros_zero
    card_zeros_three := by rw [hz]; exact H.card_zeros_three }, hz, hlow, hhigh, hcol, hout,
    hfield⟩
  · rw [hz] at hq ⊢
    have e := hout x (hone hq hlim)
    obtain ⟨p, hp, hp'⟩ := H.hasBranchesToExtrema.1 x q hq hne (hlim.congr e)
    exact ⟨p, hp, hp'.congr fun t => (e t).symm⟩
  · rw [hz] at hq ⊢
    have e := hout x fun hx => hbot hq hx hlim
    obtain ⟨p, hp, hp'⟩ := H.hasBranchesToExtrema.2 x q hq hne (hlim.congr e)
    exact ⟨p, hp, hp'.congr fun t => (e t).symm⟩

/-- The flow moved by an isotopy of its middle surface. -/
def isotopyFlow : HeegaardFlow M := (m.exists_isotopyFlow hΦ hΦ' h0).choose

/-- The moved flow has the same zeros. -/
theorem isotopyFlow_zeros : (m.isotopyFlow hΦ hΦ' h0).zeros = H.zeros :=
  (m.exists_isotopyFlow hΦ hΦ' h0).choose_spec.1

/-- The moved flow has the same lower graph. -/
theorem isotopyFlow_lowGraph : (m.isotopyFlow hΦ hΦ' h0).lowGraph = H.lowGraph :=
  (m.exists_isotopyFlow hΦ hΦ' h0).choose_spec.2.1

/-- The moved flow has the same upper graph. -/
theorem isotopyFlow_highGraph : (m.isotopyFlow hΦ hΦ' h0).highGraph = H.highGraph :=
  (m.exists_isotopyFlow hΦ hΦ' h0).choose_spec.2.2.1

/-- The moved flow translates the twisted collar. -/
theorem isotopyFlow_collar (p : m.surface.carrier) (s t : ℝ) :
    (m.isotopyFlow hΦ hΦ' h0).flow t (m.collar (collarTwistMap Φ hΦ hΦ' (p, s))) =
      m.collar (collarTwistMap Φ hΦ hΦ' (p, t + s)) :=
  (m.exists_isotopyFlow hΦ hΦ' h0).choose_spec.2.2.2.1 p s t

/-- Off the collar the moved flow is the old one. -/
theorem isotopyFlow_of_notMem {x : M.carrier} (hx : x ∉ range m.collar) (t : ℝ) :
    (m.isotopyFlow hΦ hΦ' h0).flow t x = H.flow t x :=
  (m.exists_isotopyFlow hΦ hΦ' h0).choose_spec.2.2.2.2.1 x hx t

/-- The middle surface of the moved flow: the same surface, in the twisted collar. -/
def isotopySurface : (m.isotopyFlow hΦ hΦ' h0).MiddleSurface where
  surface := m.surface
  collar := m.collar ∘ collarTwistMap Φ hΦ hΦ'
  connectedSpace := m.connectedSpace
  isLocalDiffeomorph z := ((collarTwistMap Φ hΦ hΦ').isLocalDiffeomorph z).comp (K := 𝓡 3)
    (P := M.carrier) (m.isLocalDiffeomorph _)
  injective := m.injective.comp (collarTwistMap Φ hΦ hΦ').injective
  range_eq := by
    erw [(collarTwistMap Φ hΦ hΦ').surjective.range_comp];
    rw [ m.range_eq, m.isotopyFlow_lowGraph hΦ hΦ' h0,
      m.isotopyFlow_highGraph hΦ hΦ' h0]
  flow_collar := m.isotopyFlow_collar hΦ hΦ' h0
  preservesOrientation := m.preservesOrientation_collar_collarTwistMap h0

/-- The lower curves are unchanged. -/
theorem comingFrom_isotopySurface (a : M.carrier) :
    (m.isotopySurface hΦ hΦ' h0).comingFrom a = m.comingFrom a := by
  ext p
  refine tendsto_congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  exact congrArg m.collar (collarTwistMap_of_nonpos h0 (z := (p, t)) ht)

/-- The upper curves are moved by the end of the isotopy. -/
theorem comingFrom_reverse_isotopySurface (a : M.carrier) :
    (m.isotopySurface hΦ hΦ' h0).reverse.comingFrom a = Φ 1 '' m.reverse.comingFrom a := by
  have key : ∀ p, p ∈ (m.isotopySurface hΦ hΦ' h0).reverse.comingFrom a ↔
      (Φ 1).symm p ∈ m.reverse.comingFrom a := fun p => by
    refine tendsto_congr' ?_
    filter_upwards [eventually_le_atBot (-1)] with t ht
    exact congrArg m.collar (collarTwistMap_of_one_le (z := (p, -t)) (by simp; linarith))
  ext p
  rw [key]
  exact ⟨fun h => ⟨_, h, (Φ 1).apply_symm_apply p⟩,
    fun ⟨q, hq, e⟩ => e ▸ ((Φ 1).symm_apply_apply q).symm ▸ hq⟩

/-- The orbit over a point fixed by the isotopy is kept. -/
theorem isotopySurface_collar_of_fixed {p : m.surface.carrier} (hp : ∀ t, Φ t p = p) (t : ℝ) :
    (m.isotopySurface hΦ hΦ' h0).collar (p, t) = m.collar (p, t) := by
  refine congrArg m.collar (Prod.ext ?_ rfl)
  exact (Φ _).symm_apply_eq.2 (hp _).symm

end Canon.HeegaardFlow.MiddleSurface
