import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.NodeSheet
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.HalvesWinding
import Canon.Other.Proofs.Lemmas.Knot.Linking.Loop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery

/-!
# Framings survive surgery on an allowable clasper in space

The component of a half of an edge at a node bounds a disc in the region, met only by its partner
and by one other component at the node. So it links no component but its partner, and no curve
off the region. If surgery on the clasper in the sphere gives the sphere back, a component off
the region therefore keeps its framing number.

## Main results

* `Canon.winds_zero_of_shrinking_core`
* `Canon.GraphClasper.framing_eq_of_gluing`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff Real

namespace Canon

open Clasper YGraphSurgery
open Link (onSolidTorus continuous_onSolidTorus)
open UnknotTube (V)

/-- If a loop in space shrinks in the complement of a curve, then maps off the curve wind zero
on it. -/
theorem winds_zero_of_contraction {S : Set SphereThree} {Θ : SphereThree → Circle}
    (hΘ : ContinuousOn Θ Sᶜ) (H : C(Circle × ℝ, V)) {x : V} (h1 : ∀ z, H (z, 1) = x)
    (hH : ∀ q, toSphereThree (H q) ∉ S) :
    Winds (fun t => Θ (toSphereThree (H (Circle.exp t, 0)))) 0 :=
  Winds.of_homotopy (fun v : ℝ × ℝ => Θ (toSphereThree (H (Circle.exp v.1, 1 - v.2))))
    (hΘ.comp_continuous (continuous_toSphereThree.comp (H.continuous.comp (by fun_prop)))
      fun _ => hH _)
    (fun r => by simp) (f := fun _ => Θ (toSphereThree x)) (fun t => by simp [h1])
    (fun t => by simp) (winds_const _)

/-- If the core of a tube in space shrinks to a point off a loop, then maps to the circle off the
core wind zero on the loop. -/
theorem winds_zero_of_shrinking_core {τ : Circle × ℂ → V}
    (hτ : IsOrientedTube (standardOrientation 3) (coreCircle τ) τ) (P : C(Circle, V))
    (hP : ContDiff ℝ 1 fun t : ℝ => P (Circle.exp (2 * π * t))) (H : C(Circle × ℝ, V)) {x : V}
    (h0 : ∀ z, H (z, 0) = τ (z, 0)) (h1 : ∀ z, H (z, 1) = x) (hH : ∀ q z, H q ≠ P z)
    {Θ : SphereThree → Circle} (hΘ : ContinuousOn Θ (coreCircle (toSphereThree ∘ τ))ᶜ) :
    Winds (fun t => Θ (toSphereThree (P (Circle.exp t)))) 0 := by
  let T : Fin 1 → ℝ × ℂ → V := fun _ => τ ∘ Link.tubeCover
  have hT : IsTubeSystem T := isTubeSystem_comp_tubeCover (τ := fun _ : Fin 1 => τ)
    (fun _ => hτ.isLocalDiffeomorph) (fun _ => hτ.isOpenEmbedding.injective)
    fun i j _ _ _ => Subsingleton.elim i j
  set L : Link := hT.coreLink
  have hexp : ∀ t : ℝ, Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) := fun t =>
    Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  set γ : ℝ → V := fun t => P (Circle.exp (2 * π * t))
  have hγper : Periodic γ 1 := fun t => congrArg P (hexp t)
  have hd : ∀ j, AreDisjointLoops γ (L.curve j) := fun j =>
    ⟨hP, (L.smooth j).of_le (by simp), hγper, L.periodic j, fun s t e =>
      hH (Circle.exp (2 * π * t), 0) (Circle.exp (2 * π * s)) ((h0 _).trans e.symm)⟩
  have hconst : AreDisjointLoops (fun _ => x) γ :=
    ⟨contDiff_const, hP, fun _ => rfl, hγper, fun s t e =>
      hH (1, 1) _ ((h1 1).trans e)⟩
  have hzero : ∀ j, linkingNumber (hd j) = 0 := fun j => by
    have key := loopLinking_eq_of_homotopy (Γ := fun u s => H (Circle.exp (2 * π * s), u))
      (Δ := fun _ => γ) (H.continuous.comp (by fun_prop)) (hP.continuous.comp continuous_snd)
      (fun u s => congrArg (fun z => H (z, u)) (hexp s)) (fun _ => hγper)
      fun u _ s t => hH _ _
    rw [show (fun s => H (Circle.exp (2 * π * s), (0 : ℝ))) = L.curve j from
        funext fun s => h0 _,
      show (fun s => H (Circle.exp (2 * π * s), (1 : ℝ))) = fun _ => x from funext fun s => h1 _,
      loopLinking_eq_linkingNumber (hd j).symm, loopLinking_eq_linkingNumber hconst,
      linkingNumber_comm (hd j)] at key
    exact key.trans (linkingNumber_eq_of_eq_intCast _ (by simp [gaussLinkingIntegral,
      Matrix.det_fin_three]))
  let j₀ : Fin L.numComponents := (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  have honS : ∀ q, onSolidTorus (T j₀) q = τ q := fun q => by
    obtain ⟨p, rfl⟩ := Link.surjective_tubeCover q
    exact Link.onSolidTorus_tubeCover (hT.periodic j₀) p
  have hcore : ∀ j, coreCircle (Link.IsOpenTubeFamily.sphereTube (L := L) T j) =
      coreCircle (toSphereThree ∘ τ) := fun j => by
    obtain rfl : j = j₀ := Subsingleton.elim (α := Fin 1) j j₀
    refine congrArg range (funext fun z => ?_)
    show toSphereThree (onSolidTorus (T j₀) (z, 0)) = toSphereThree (τ (z, 0))
    rw [honS]
  have hoff : ∀ z, toSphereThree (P z) ∉ coreCircle (toSphereThree ∘ τ) := fun z ⟨w, hw⟩ =>
    hH (w, 0) z ((h0 w).trans (toSphereThree_injective hw))
  let q : C(Circle, ↥(⋃ j ∈ ({j₀} : Finset (Fin L.numComponents)),
      coreCircle (Link.IsOpenTubeFamily.sphereTube T j))ᶜ) :=
    ⟨fun z => ⟨toSphereThree (P z), fun hm => by
      obtain ⟨j, -, hm⟩ := mem_iUnion₂.1 hm
      exact hoff z (hcore j ▸ hm)⟩, (continuous_toSphereThree.comp P.continuous).subtype_mk _⟩
  obtain ⟨l, hl⟩ := exists_lift_of_isNullHomologousCurve
    (hT.isOpenTubeFamily.isNullHomologousCurve_of_linkingNumber {j₀} (γ := γ) (fun j _ => hd j)
      (fun j _ => hzero j) P (fun _ => rfl) q fun _ => rfl)
    ⟨fun p => Θ p.1, hΘ.comp_continuous continuous_subtype_val fun p hm =>
      p.2 (mem_iUnion₂.2 ⟨j₀, Finset.mem_singleton_self _, (hcore j₀).symm ▸ hm⟩)⟩
  exact ⟨⟨fun t => l (Circle.exp t), by fun_prop⟩, fun t => hl _, by simp⟩

namespace GraphClasper

open Link.IsOpenTubeFamily (sphereTube)

variable {G : GraphClasper (standardOrientation 3)} {κ : Fin G.numEdges × Bool → Circle × ℂ → V}
  {σ : Fin G.numEdges × Bool → Circle × ℂ → SphereThree} {ψ : SphereThree → SphereThree}

/-- Surgery on an allowable clasper in space that gives the sphere back carries a component off
the region, with its tube, to a component with the same framing number. -/
theorem framing_eq_of_gluing (ha : G.IsAllowable) (hκ : G.IsSurgeryLink κ)
    (hg : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (fun c => toSphereThree ∘ κ c) σ ψ)
    {L L' : Link} {T : Fin L.numComponents → ℝ × ℂ → V}
    {T' : Fin L'.numComponents → ℝ × ℂ → V} {n : Fin L.numComponents → ℤ}
    {n' : Fin L'.numComponents → ℤ} (hT : L.HasTubeFramings T n) (hT' : L'.HasTubeFramings T' n')
    {i : Fin L.numComponents} {i' : Fin L'.numComponents}
    (ho : IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T i))
      (sphereTube T i))
    (ho' : IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T' i'))
      (sphereTube T' i'))
    (hK : Disjoint (range (L.curve i)) G.region)
    (hdis : ∀ c, Disjoint (range (sphereTube T i)) (range (toSphereThree ∘ κ c)))
    (hψ : sphereTube T' i' = ψ ∘ sphereTube T i) : n' i' = n i := by
  obtain ⟨F, hF, hFm⟩ := ho.exists_winds_meridian
  obtain ⟨F', hF', hF'm⟩ := ho'.exists_winds_meridian
  have hne : ∀ {L : Link} {T : Fin L.numComponents → ℝ × ℂ → V} (hT : L.IsOpenTubeFamily T)
      (i : Fin L.numComponents) (t : ℝ),
      sphereTube T i (Circle.exp t, 1) ∈ (coreCircle (sphereTube T i))ᶜ :=
    fun hT i t ⟨w, hw⟩ => one_ne_zero (congrArg Prod.snd (hT.sphereTube_eq hw).2).symm
  obtain ⟨m, hm⟩ := exists_winds (f := fun t => F (sphereTube T i (Circle.exp t, 1)))
    (hF.comp_continuous ((hT.1.isOpenEmbedding_sphereTube i).continuous.comp (by fun_prop))
      (hne hT.1 i)) (by simp)
  obtain ⟨m', hm'⟩ := exists_winds (f := fun t => F' (sphereTube T' i' (Circle.exp t, 1)))
    (hF'.comp_continuous ((hT'.1.isOpenEmbedding_sphereTube i').continuous.comp (by fun_prop))
      (hne hT'.1 i')) (by simp)
  rw [← hT.winds_longitude_eq i ho hF hFm hm, ← hT'.winds_longitude_eq i' ho' hF' hF'm hm']
  rw [hψ] at hF' hF'm hm'
  have hons : ∀ t : ℝ, onSolidTorus (T i) (Circle.exp (2 * π * t), 0) = L.curve i t := fun t =>
    (Link.onSolidTorus_tubeCover (hT.1.periodic i) (t, 0)).trans (hT.1.core i t)
  -- the component as a loop
  let PK : C(Circle, V) := ⟨fun z => onSolidTorus (T i) (z, 0),
    (continuous_onSolidTorus (hT.1.periodic i) (hT.1.smooth i).continuous).comp (by fun_prop)⟩
  have hPK : ∀ z, PK z ∉ G.region := fun z hz => by
    obtain ⟨p, hp⟩ := Link.surjective_tubeCover (z, (0 : ℂ))
    have e : PK z = L.curve i p.1 := by
      show onSolidTorus (T i) (z, 0) = _
      rw [← hons, show Circle.exp (2 * π * p.1) = z from congrArg Prod.fst hp]
    exact disjoint_left.1 hK ⟨p.1, e.symm⟩ hz
  have hPKs : ContDiff ℝ 1 fun t : ℝ => PK (Circle.exp (2 * π * t)) := by
    rw [show (fun t : ℝ => PK (Circle.exp (2 * π * t))) = L.curve i from funext hons]
    exact (L.smooth i).of_le (by simp)
  -- the components of the clasper as loops
  have hsys : IsTubeSystem fun j : Fin _ => κ ((Fintype.equivFin _).symm j) ∘ Link.tubeCover :=
    isTubeSystem_comp_tubeCover (fun j => (hκ.1.tube _).isLocalDiffeomorph)
      (fun j => (hκ.1.tube _).isOpenEmbedding.injective) fun a b p q e => by_contra fun hab =>
        disjoint_left.1 (hκ.1.disjoint ((Fintype.equivFin _).symm.injective.ne hab))
          (mem_range_self p) (e ▸ mem_range_self q)
  let Pc : Fin G.numEdges × Bool → ℂ → C(Circle, V) := fun c w =>
    ⟨fun z => κ c (z, w), (hκ.1.tube c).isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have hPcs : ∀ c w, ContDiff ℝ 1 fun t : ℝ => Pc c w (Circle.exp (2 * π * t)) := fun c w => by
    have := (hsys.contDiff (Fintype.equivFin _ c)).comp
      (contDiff_id.prodMk (contDiff_const (c := w)) : ContDiff ℝ ∞ fun t : ℝ => (t, w))
    simp only [Equiv.symm_apply_apply] at this
    exact this.of_le (by simp)
  have hcore : ∀ c z, κ c (z, 0) ∈ G.halfEdgeImage c hairpin := fun c z =>
    (hκ.2 c).2.1.subset ⟨z, rfl⟩
  have hmemcore : ∀ {c : Fin G.numEdges × Bool} {x : V},
      toSphereThree x ∈ coreCircle (toSphereThree ∘ κ c) → x ∈ G.halfEdgeImage c hairpin :=
    fun {c x} ⟨z, hz⟩ => toSphereThree_injective hz ▸ hcore c z
  -- a component at a node shrinks in its disc
  have hshrink : ∀ c, G.kind (G.attach c).1 = .node → ∃ (H : C(Circle × ℝ, V)) (x : V),
      (∀ z, H (z, 0) = κ c (z, 0)) ∧ (∀ z, H (z, 1) = x) ∧
        ∀ q, H q ∈ G.halfChart c '' ovalPlate :=
    fun c hc => exists_contraction_component hc (Pc c 0) (hcore c)
  have hplate : ∀ c, G.kind (G.attach c).1 = .node → ∀ {x : V},
      x ∈ G.halfChart c '' ovalPlate → x ∈ G.region := fun c hc x ⟨p, hp, e⟩ =>
    e ▸ halfChart_sheet_mem_region hc (ovalPlate_subset_ovalSheet hp)
  have hρd : ∀ c, Disjoint (range (sphereTube T i)) (coreCircle (toSphereThree ∘ κ c)) := fun c =>
    (hdis c).mono_right (coreCircle_subset_range _)
  refine winds_longitude_eq_of_halves hg ho hdis (fun c => G.kind (G.attach c).1 = .node) G.farEnd
    G.farEnd_farEnd ha.node_or_node (fun c hc Θ hΘ => ?_) (fun c hc Θ hΘ => ?_)
    (fun c hc k hk Θ hΘ => ?_) hF hF' hFm hF'm hm hm'
  · obtain ⟨H, x, h0, h1, hH⟩ := hshrink c hc
    refine (winds_core_iff ho.isOpenEmbedding.continuous hΘ
      fun p hp => disjoint_left.1 (hρd c) (mem_range_self p) hp).1 ?_
    exact winds_zero_of_shrinking_core (hκ.1.tube c) PK hPKs H h0 h1
        (fun q z e => hPK z (e ▸ hplate c hc (hH q))) hΘ
  · obtain ⟨H, x, h0, h1, hH⟩ := hshrink c hc
    have h := winds_zero_of_contraction hΘ H h1 fun q ⟨z, hz⟩ =>
      hPK z ((toSphereThree_injective hz : PK z = H q) ▸ hplate c hc (hH q))
    simp only [h0] at h
    exact (winds_core_iff (hg.link.tube c).isOpenEmbedding.continuous hΘ fun p hp =>
      disjoint_left.1 (hdis c) (coreCircle_subset_range _ hp) (mem_range_self p)).1 h
  obtain ⟨H, x, h0, h1, hH⟩ := hshrink c hc
  by_cases hkc : k = c
  · subst hkc
    have hoff : ∀ z, Pc k 1 z ∉ G.halfEdgeImage k hairpin := fun z hz => by
      rw [← (hκ.2 k).2.1] at hz
      exact (hκ.1.tube k).notMem (p := (z, 1)) one_ne_zero hz
    rcases exists_contraction_pushOff hc (Pc k 1) (fun z => by
        show κ k (z, 1) ∈ _
        simpa using (hκ.2 k).2.2 z 1 (right_mem_Icc.2 (by norm_num))) hoff with hout | hin
    · exact winds_zero_of_shrinking_core (hκ.1.tube k) (Pc k 1) (hPcs k 1) H h0 h1
        (fun q z e => hout z (e ▸ hH q)) hΘ
    · obtain ⟨H', x', h0', h1', hH'⟩ := hin
      have h := winds_zero_of_contraction hΘ H' h1' fun q hq => hH' q (hmemcore hq)
      simpa [h0', Pc] using h
  have hk1 : k.1 ≠ c.1 := fun e => (eq_or_eq_farEnd e).elim hkc hk
  have hck : ∀ p, toSphereThree (κ c p) ∈ (coreCircle (toSphereThree ∘ κ k))ᶜ := fun p hp =>
    disjoint_left.1 (hg.link.disjoint (Ne.symm hkc)) (mem_range_self p)
      (coreCircle_subset_range _ hp)
  refine (winds_core_iff (hg.link.tube c).isOpenEmbedding.continuous hΘ hck).1 ?_
  rcases disjoint_plate_or hc hk1 with hd | ⟨hkn, hd⟩
  · have h := winds_zero_of_contraction hΘ H h1 fun q hq =>
      disjoint_left.1 hd (hH q) (hmemcore hq)
    simpa [h0] using h
  · obtain ⟨H', x', h0', h1', hH'⟩ := hshrink k hkn
    exact winds_zero_of_shrinking_core (hκ.1.tube k) (Pc c 0) (hPcs c 0) H' h0' h1'
      (fun q z e => disjoint_left.1 hd (hH' q) (e ▸ hcore c z)) hΘ

end GraphClasper

end Canon

end
