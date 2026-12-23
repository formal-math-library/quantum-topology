import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Data
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Shift
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Feet of boxes on a dotted ball

When the orbits through the sides of disjoint boxes cross the section of a dotted ball, different
points of the sides on different orbits, the crossing points are the feet of the boxes. The time
from the section to the sides extends to a smooth function on the sphere vanishing near the link,
and the section moved by it carries the boxes as tubes on the ball.

## Main definitions

* `Canon.FlowHandle.closedSide`: the closed side of a box.

## Main results

* `Canon.IsDottedData.exists_flowTubes`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

namespace FlowHandle

/-- The closed side `‖x‖ = 1`, `‖y‖ ≤ 2` of a box. -/
def closedSide : Set (ℂ × ℂ) := sphere 0 1 ×ˢ closedBall 0 2

/-- A point of the closed side. -/
theorem mem_closedSide {p : ℂ × ℂ} : p ∈ closedSide ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 2 := by
  simp [closedSide]

/-- The points moved into the box by a fixed time: more than the closed side. -/
private def wideDomain : Set (ℂ × ℂ) := boxFlow (-Real.log (3 / 2)) ⁻¹' boxDomain

/-- The points moved into the box form an open set. -/
private theorem isOpen_wideDomain : IsOpen wideDomain :=
  isOpen_boxDomain.preimage (boxFlow _).continuous

/-- The closed side is moved into the box. -/
private theorem closedSide_subset : closedSide ⊆ wideDomain := fun p hp => by
  obtain ⟨h1, h2⟩ := mem_closedSide.1 hp
  refine ⟨?_, ?_⟩ <;>
    simp only [boxFlow_apply, neg_neg, norm_smul, Real.norm_eq_abs, Real.exp_neg,
      Real.exp_log (show (0 : ℝ) < 3 / 2 by norm_num)]
  · rw [h1]; norm_num
  · linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- A box read after a fixed time. -/
private def wideBox (φ : ℝ → M → M) (c : ℂ × ℂ → M) (p : ℂ × ℂ) : M :=
  φ (Real.log (3 / 2)) (c (boxFlow (-Real.log (3 / 2)) p))

variable [IsManifold (𝓡 4) ∞ M] {V : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {c : ℂ × ℂ → M}

/-- It is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_wideBox (hφ : IsFlowOf φ V) (hc : IsFlowBox φ c) {p : ℂ × ℂ}
    (hp : p ∈ wideDomain) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (wideBox φ c) p := by
  have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (boxFlow (-Real.log (3 / 2))) p :=
    (boxFlow (-Real.log (3 / 2))).toDiffeomorph.isLocalDiffeomorph p
  have h₂ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (c ∘ boxFlow (-Real.log (3 / 2))) p :=
    h₁.comp (K := 𝓡 4) (P := M) (g := c) (hg := hc.isLocalDiffeomorphAt _ hp)
  exact h₂.comp (K := 𝓡 4) (P := M) (g := φ (Real.log (3 / 2)))
    (hg := hφ.isLocalDiffeomorph_time _ _)

omit [IsManifold (𝓡 4) ∞ M] in
/-- Inside the box it is the box. -/
private theorem wideBox_eq (hc : IsFlowBox φ c) {p : ℂ × ℂ} (hp : p ∈ wideDomain)
    (hd : p ∈ boxDomain) : wideBox φ c p = c p := by
  have e : boxFlow (Real.log (3 / 2)) (boxFlow (-Real.log (3 / 2)) p) = p := by
    rw [← boxFlow_add, add_neg_cancel]; simp
  rw [wideBox, hc.flow_eq _ hp _ (by rwa [e]), e]

/-- The flow moves it linearly. -/
private theorem flow_wideBox (hφ : IsFlowOf φ V) (hc : IsFlowBox φ c) {p : ℂ × ℂ}
    (hp : p ∈ wideDomain) {t : ℝ} (ht : boxFlow t p ∈ wideDomain) :
    φ t (wideBox φ c p) = wideBox φ c (boxFlow t p) := by
  have e : boxFlow t (boxFlow (-Real.log (3 / 2)) p) =
      boxFlow (-Real.log (3 / 2)) (boxFlow t p) := by
    rw [← boxFlow_add, ← boxFlow_add, add_comm]
  rw [wideBox, wideBox, ← e, ← hc.flow_eq _ hp t (e.symm ▸ ht), ← hφ.map_add, ← hφ.map_add,
    add_comm]

/-- On the closed side it is the box when the box is continuous up to the rim. -/
private theorem eqOn_wideBox [T2Space M] (hφ : IsFlowOf φ V) (hc : IsFlowBox φ c)
    (hcont : ContinuousOn c {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 2}) :
    EqOn c (wideBox φ c) closedSide := by
  refine EqOn.of_subset_closure (s := sphere 0 1 ×ˢ ball 0 2) (fun p hp => ?_)
    (hcont.mono fun p hp => ⟨(mem_closedSide.1 hp).1.le, (mem_closedSide.1 hp).2⟩)
    (fun p hp => (isLocalDiffeomorphAt_wideBox hφ hc
      (closedSide_subset hp)).contMDiffAt.continuousAt.continuousWithinAt)
    (prod_mono_right ball_subset_closedBall) ?_
  · have h1 := mem_sphere_zero_iff_norm.1 hp.1
    have h2 := mem_ball_zero_iff.1 hp.2
    exact (wideBox_eq hc (closedSide_subset (mem_closedSide.2 ⟨h1, h2.le⟩))
      ⟨h1.trans_lt one_lt_two, h2⟩).symm
  · rw [closure_prod_eq, closure_ball _ two_ne_zero, isClosed_sphere.closure_eq]
    exact subset_rfl

/-- Values along an injective image of a compact set off a closed set of the sphere, locally
those of smooth functions, are those of a smooth function supported off the closed set. -/
private theorem exists_contMDiff_of_injOn {A : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) {F : A → SphereThree} (hF : ContinuousOn F K) (hi : InjOn F K)
    {Z : Set SphereThree} (hZ : IsClosed Z) (hFZ : ∀ k ∈ K, F k ∉ Z) (v : A → ℝ)
    (hloc : ∀ k ∈ K, ∃ U ∈ 𝓝 (F k), ∃ T : SphereThree → ℝ,
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ T U ∧ ∀ᶠ k' in 𝓝[K] k, T (F k') = v k') :
    ∃ g : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ Disjoint (tsupport g) Z ∧
      ∀ k ∈ K, g (F k) = v k := by
  have hFK : IsClosed (F '' K) := (hK.image_of_continuousOn hF).isClosed
  obtain ⟨W, hW, hZW, hWK⟩ := normal_exists_closure_subset hZ hFK.isOpen_compl
    fun q hq ⟨k, hk, e⟩ => hFZ k hk (e ▸ hq)
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3)
    (t := fun q : SphereThree =>
      {z : ℝ | (∀ k ∈ K, F k = q → z = v k) ∧ (q ∈ closure W → z = 0)})
    (fun q z hz z' hz' a b _ _ hab =>
      ⟨fun k hk hkq => by rw [hz.1 k hk hkq, hz'.1 k hk hkq, ← add_smul, hab, one_smul],
        fun hq => by rw [hz.2 hq, hz'.2 hq]; simp⟩) fun q => by
    by_cases hq : q ∈ F '' K
    · obtain ⟨k, hk, rfl⟩ := hq
      obtain ⟨U, hU, T, hT, hev⟩ := hloc k hk
      obtain ⟨N, hN, hkN, hNeq⟩ := mem_nhdsWithin.1 hev
      have hbad : IsClosed (F '' (K \ N)) :=
        ((hK.diff hN).image_of_continuousOn (hF.mono sdiff_subset)).isClosed
      refine ⟨U ∩ (closure W)ᶜ ∩ (F '' (K \ N))ᶜ, inter_mem (inter_mem hU
        (isClosed_closure.isOpen_compl.mem_nhds fun h => hWK h (mem_image_of_mem F hk)))
        (hbad.isOpen_compl.mem_nhds fun ⟨k', hk', e⟩ => hk'.2 (hi hk'.1 hk e ▸ hkN)), T,
        hT.mono fun y hy => hy.1.1, fun y hy => ⟨fun k' hk' e => ?_, fun h => absurd h hy.1.2⟩⟩
      subst e
      exact hNeq ⟨by_contra fun hn => hy.2 (mem_image_of_mem F ⟨hk', hn⟩), hk'⟩
    · exact ⟨(F '' K)ᶜ, hFK.isOpen_compl.mem_nhds hq, fun _ => 0, contMDiffOn_const,
        fun y hy => ⟨fun k hk e => absurd (e ▸ mem_image_of_mem F hk) hy, fun _ => rfl⟩⟩
  exact ⟨g, g.contMDiff, (disjoint_compl_left.mono (closure_minimal
      (fun q hq hqW => hq ((hg q).2 (subset_closure hqW))) hW.isClosed_compl) hZW),
    fun k hk => (hg (F k)).1 k hk rfl⟩

end FlowHandle

open FlowHandle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- A dotted ball whose section is moved along the orbits is a dotted ball with the same orbits
of the surgery. -/
theorem IsDottedData.exists_shift [T2Space M] {V : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} (hφ : IsFlowOf φ V) {o : ManifoldOrientation (𝓡 4) M} {low : Set M}
    {U : SpatialFramedLink} {Δ : Fin U.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
    {τ : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {Ψ : EuclideanSpace ℝ (Fin 4) → M} {κ : SphereThree → M}
    {s : Fin U.numComponents → ℝ × ℂ → M} (hD : IsDottedData o φ low U Δ τ Ψ κ s)
    {g : SphereThree → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgZ : Disjoint (tsupport g) U.toLink.sphereImage) :
    ∃ Ψ', IsDottedData o φ low U Δ τ Ψ' (fun q => φ (g q) (κ q)) s ∧
      surgeryOrbits φ U.toLink (fun q => φ (g q) (κ q)) s =
        surgeryOrbits φ U.toLink κ s := by
  obtain ⟨Ψ', hball, hor, himage, hneg⟩ := hD.flowBall.exists_shift hφ hD.neg_mem hg hgZ
  refine ⟨Ψ', ⟨hD.link_eq, hD.framing, hD.discs, hD.tubeFramings, hball, hor hD.positive, hneg,
    himage.trans hD.image_union, ⟨hD.surgery.tubes, hball.isLocalDiffeomorphAt_orbit,
      hball.injOn_orbit, hD.surgery.solid_localDiffeomorph, hD.surgery.solid_periodic,
      fun i t u r hr => ?_, hD.surgery.core_eq_imp, fun i t a => ?_⟩, hD.core_mem⟩, ?_⟩
  · obtain ⟨a, ha⟩ := hD.surgery.gluing i t u r hr
    set q := toSphereThree (τ i (u, r * unitPoint t))
    exact ⟨a - g q, by rw [← hφ.map_add, sub_add_cancel]; exact ha⟩
  · rintro ⟨q, hq, he⟩
    refine hD.surgery.core_notMem i t (-g q + a) ⟨q, hq, ?_⟩
    rw [hφ.map_add, ← he]
    exact (hφ.neg_apply _ _).symm
  · ext x
    constructor <;> rintro ⟨y, hy | hy, t, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨κ q, .inl (mem_image_of_mem κ hq), t + g q, hφ.map_add _ _ _⟩
    · exact ⟨y, .inr hy, t, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨_, .inl ⟨q, hq, rfl⟩, t - g q, by rw [← hφ.map_add, sub_add_cancel]⟩
    · exact ⟨y, .inr hy, t, rfl⟩

/-- Disjoint boxes whose sides cross the section of a dotted ball, different points on different
orbits, and whose cocores avoid the low part, are tubes on the ball with its section moved along
the orbits onto the sides. -/
theorem IsDottedData.exists_flowTubes [T2Space M] {V : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} (hφ : IsFlowOf φ V) {o : ManifoldOrientation (𝓡 4) M} {low : Set M}
    {U : SpatialFramedLink} {Δ : Fin U.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
    {τ : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {Ψ : EuclideanSpace ℝ (Fin 4) → M} {κ : SphereThree → M}
    {s : Fin U.numComponents → ℝ × ℂ → M} (hD : IsDottedData o φ low U Δ τ Ψ κ s)
    {n : ℕ} {c : Fin n → ℂ × ℂ → M} (hc : ∀ j, IsFlowBox φ (c j))
    (hdisj : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain))
    (hside : ∀ j u w, ‖u‖ = 1 → ‖w‖ ≤ 2 → ∃ t y,
      toSphereThree y ∉ U.toLink.sphereImage ∧ φ t (c j (u, w)) = κ (toSphereThree y))
    (hsideCont : ∀ j, ContinuousOn (c j) {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 2})
    (hone : ∀ i j, ∀ p ∈ closedSide, ∀ p' ∈ closedSide, ∀ t, φ t (c i p) = c j p' →
      i = j ∧ p = p')
    (hco : ∀ j y, ‖y‖ < 2 → ∀ t, φ t (c j (0, y)) ∉ low) :
    ∃ Ψ' κ' foot, IsDottedData o φ low U Δ τ Ψ' κ' s ∧
      IsFlowTubes φ U.toLink.sphereImage (U.toLink.dottedBall Finset.univ Δ) Ψ' κ' c foot ∧
      (∀ j u w, ‖u‖ = 1 → ‖w‖ < 2 → ∃ y, toSphereThree y = foot j (u, w)) ∧
      surgeryOrbits φ U.toLink κ' s = surgeryOrbits φ U.toLink κ s := by
  set Z := U.toLink.sphereImage
  have h := hD.flowBall
  have : Nonempty (ℝ × SphereThree) := ⟨(0, toSphereThree 0)⟩
  let P := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := orbitMap φ κ)
    (U := univ ×ˢ Zᶜ) (fun q : (univ ×ˢ Zᶜ : Set (ℝ × SphereThree)) =>
      h.isLocalDiffeomorphAt_orbit q.1.2 q.2.2 q.1.1) h.injOn_orbit
    (isOpen_univ.prod h.isClosed.isOpen_compl)
  -- the crossings of the sides
  set K : Set (Fin n × (ℂ × ℂ)) := univ ×ˢ closedSide
  set cr : Fin n × (ℂ × ℂ) → ℝ × SphereThree := fun k => P.symm (c k.1 k.2)
  have hcross : ∀ k ∈ K, ∃ y, (cr k).2 = toSphereThree y ∧ (cr k).2 ∉ Z ∧
      φ (cr k).1 (κ (cr k).2) = c k.1 k.2 ∧ c k.1 k.2 ∈ P.target := by
    rintro ⟨j, u, w⟩ ⟨-, hp⟩
    obtain ⟨hu, hw⟩ := mem_closedSide.1 hp
    obtain ⟨t, y, hy, he⟩ := hside j u w hu hw
    have hmem : ((-t, toSphereThree y) : ℝ × SphereThree) ∈ univ ×ˢ Zᶜ := ⟨mem_univ _, hy⟩
    have ho : c j (u, w) = orbitMap φ κ (-t, toSphereThree y) := by
      rw [orbitMap, ← he, hφ.neg_apply]
    have hcr : cr (j, (u, w)) = (-t, toSphereThree y) := by
      simp only [cr, ho]
      exact P.left_inv hmem
    refine ⟨y, by rw [hcr], by rw [hcr]; exact hy, by rw [hcr]; exact ho.symm, ?_⟩
    show c j (u, w) ∈ P.target
    exact ho.symm ▸ P.map_source hmem
  have hK : IsCompact K :=
    isCompact_univ.prod ((isCompact_sphere 0 1).prod (isCompact_closedBall 0 2))
  have hcK : ContinuousOn (fun k : Fin n × (ℂ × ℂ) => c k.1 k.2) K := by
    rintro ⟨j, p⟩ ⟨-, hp⟩
    have hcj : ContinuousWithinAt (c j) closedSide p := (hsideCont j).mono
      (fun q hq => ⟨(mem_closedSide.1 hq).1.le, (mem_closedSide.1 hq).2⟩) p hp
    have hev : (fun k : Fin n × (ℂ × ℂ) => c k.1 k.2) =ᶠ[𝓝[K] (j, p)] fun k => c j k.2 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_discrete {j}).preimage continuous_fst |>.mem_nhds rfl)] with k hk
      rw [show k.1 = j from hk]
    exact (hcj.comp (f := fun k : Fin n × (ℂ × ℂ) => k.2) continuousWithinAt_snd
      fun k hk => hk.2).congr_of_eventuallyEq hev rfl
  have hcr : ContinuousOn cr K :=
    P.symm.contMDiffOn_toFun.continuousOn.comp hcK fun k hk => (hcross k hk).choose_spec.2.2.2
  have hinj : InjOn (fun k => (cr k).2) K := fun k hk k' hk' e => by
    obtain ⟨-, -, -, e₁, -⟩ := hcross k hk
    obtain ⟨-, -, -, e₂, -⟩ := hcross k' hk'
    have he : φ ((cr k').1 - (cr k).1) (c k.1 k.2) = c k'.1 k'.2 := by
      rw [← e₁, ← e₂, ← hφ.map_add, sub_add_cancel]
      exact congrArg (fun q => φ (cr k').1 (κ q)) e
    obtain ⟨h1, h2⟩ := hone k.1 k'.1 k.2 hk.2 k'.2 hk'.2 _ he
    exact Prod.ext h1 h2
  -- near each crossing the time is smooth
  have hloc : ∀ k ∈ K, ∃ U' ∈ 𝓝 (cr k).2, ∃ T : SphereThree → ℝ,
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ T U' ∧ ∀ᶠ k' in 𝓝[K] k, T (cr k').2 = (cr k').1 := by
    rintro ⟨j, p₀⟩ hk
    obtain ⟨-, -, hq₀, e₀, -⟩ := hcross _ hk
    have hwide : ∀ k ∈ K, c k.1 k.2 = wideBox φ (c k.1) k.2 := fun k hk =>
      eqOn_wideBox hφ (hc k.1) (hsideCont k.1) hk.2
    have hp₀ := closedSide_subset hk.2
    obtain ⟨Φ, hpΦ, heΦ⟩ := isLocalDiffeomorphAt_wideBox hφ (hc j) hp₀
    set a₀ := (cr (j, p₀)).1
    set G : SphereThree → M := fun q => orbitMap φ κ (a₀, q)
    have hG : ∀ q ∉ Z, ContMDiffAt (𝓡 3) (𝓡 4) ∞ G q := fun q hq =>
      (h.isLocalDiffeomorphAt_orbit q hq a₀).contMDiffAt.comp q
        (contMDiffAt_const.prodMk contMDiffAt_id)
    have hGq : G (cr (j, p₀)).2 = Φ p₀ := by
      rw [← heΦ hpΦ]
      exact e₀.trans (hwide _ hk)
    set T : SphereThree → ℝ := fun q => a₀ + Real.log ‖(Φ.symm (G q)).1‖
    set U' : Set SphereThree := {q | q ∉ Z ∧ G q ∈ Φ.target ∧ (Φ.symm (G q)).1 ≠ 0}
    have hU' : U' ∈ 𝓝 (cr (j, p₀)).2 := by
      have hGc := (hG _ hq₀).continuousAt
      have hsc : ContinuousAt (fun q => (Φ.symm (G q)).1) (cr (j, p₀)).2 := by
        refine ContinuousAt.fst (ContinuousAt.comp ?_ hGc)
        rw [hGq]
        exact Φ.symm.contMDiffOn_toFun.continuousOn.continuousAt
          (Φ.open_target.mem_nhds (Φ.map_source hpΦ))
      filter_upwards [h.isClosed.isOpen_compl.mem_nhds hq₀,
        hGc.preimage_mem_nhds (Φ.open_target.mem_nhds (hGq ▸ Φ.map_source hpΦ)),
        hsc.eventually_ne (y := (0 : ℂ)) (by
          rw [hGq, show Φ.symm (Φ p₀) = p₀ from Φ.left_inv hpΦ]
          exact norm_ne_zero_iff.1 (by rw [(mem_closedSide.1 hk.2).1]; exact one_ne_zero))]
        with q h1 h2 h3
      exact ⟨h1, h2, h3⟩
    refine ⟨U', hU', T, fun q hq => ?_, ?_⟩
    · refine ContMDiffAt.contMDiffWithinAt ?_
      have hi : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ (fun q => Φ.symm (G q)) q :=
        (Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hq.2.1)).comp q (hG q hq.1)
      refine contMDiffAt_const.add ?_
      exact ((((contDiffAt_norm ℝ hq.2.2).log (norm_ne_zero_iff.2 hq.2.2)).comp
        (Φ.symm (G q)) contDiffAt_fst).contMDiffAt).comp q hi
    · have hct : ContinuousWithinAt (fun k' => boxFlow (a₀ - (cr k').1) k'.2) K (j, p₀) := by
        simp only [boxFlow_apply]
        have h1 := continuousWithinAt_const (b := a₀) |>.sub (hcr _ hk).fst
        exact (h1.neg.rexp.smul continuousWithinAt_snd.fst).prodMk
          (h1.rexp.smul continuousWithinAt_snd.snd)
      filter_upwards [hct.preimage_mem_nhdsWithin
          ((Φ.open_source.inter isOpen_wideDomain).mem_nhds (by
            simpa [a₀] using And.intro hpΦ hp₀)),
        self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_discrete {j}).preimage continuous_fst |>.mem_nhds rfl)] with k' hsrc hk' hj
      obtain ⟨-, -, hq, e', -⟩ := hcross k' hk'
      have hGk : G (cr k').2 = Φ (boxFlow (a₀ - (cr k').1) k'.2) := by
        rw [← heΦ hsrc.1, ← flow_wideBox hφ (hc j) (closedSide_subset hk'.2) hsrc.2,
          ← show k'.1 = j from hj, ← hwide k' hk', ← e', ← hφ.map_add, sub_add_cancel]
        rfl
      have e2 : Φ.symm (G (cr k').2) = boxFlow (a₀ - (cr k').1) k'.2 := by
        rw [hGk]
        exact Φ.left_inv hsrc.1
      simp only [T, e2, boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp,
        (mem_closedSide.1 hk'.2).1, mul_one, Real.log_exp]
      ring
  obtain ⟨g, hg, hgZ, hgK⟩ := exists_contMDiff_of_injOn hK hcr.snd hinj h.isClosed
    (fun k hk => (hcross k hk).choose_spec.2.1) (fun k => (cr k).1) hloc
  obtain ⟨Ψ', hD', horb⟩ := hD.exists_shift hφ hg hgZ
  have hmem : ∀ j u w, ‖u‖ = 1 → ‖w‖ < 2 → (j, (u, w)) ∈ K := fun j u w hu hw =>
    ⟨mem_univ _, mem_closedSide.2 ⟨hu, hw.le⟩⟩
  refine ⟨Ψ', fun q => φ (g q) (κ q), fun j p => (cr (j, p)).2, hD',
    ⟨hc, hdisj, fun j u w hu hw => (hcross _ (hmem j u w hu hw)).choose_spec.2.1,
      fun j u w hu hw => ?_, fun j y hy t hbad => hco j y hy t ?_⟩,
    fun j u w hu hw => ?_, horb⟩
  · obtain ⟨-, -, -, e, -⟩ := hcross _ (hmem j u w hu hw)
    show φ (g _) (κ _) = c j (u, w)
    rw [hgK _ (hmem j u w hu hw)]
    exact e
  · rw [← hD'.image_union]
    exact hbad.imp id fun ⟨q, hq, e⟩ => ⟨q, hq, 0, le_rfl, (hφ.map_zero _).trans e⟩
  · obtain ⟨y, e, -⟩ := hcross _ (hmem j u w hu hw)
    exact ⟨y, e.symm⟩

end Canon
