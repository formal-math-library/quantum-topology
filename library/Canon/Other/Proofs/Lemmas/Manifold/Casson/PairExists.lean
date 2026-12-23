import Canon.Other.Proofs.Lemmas.Manifold.Casson.DiagonalPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing

/-!
# Every knot in a homology sphere has a pair presentation

Let a homology sphere be surgery on a link without linking and with framings `±1`, and take a knot
in it. An isotopy carries the knot off the new cores into space, where it has a winding about each
component: the growth of the solid angle over a period, which is the linking number. A finger
across the core of a new tube changes the winding about that component by the framing, which is
`±1`, and keeps the others, so finitely many fingers leave a curve without linking. The link with
this curve as one more component, of framing `0`, presents the knot.

## Main definitions

* `Canon.Link.HasWinding`: the growth of the angle of a component along a closed curve.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_isotopy_winding_add`: the effect of a finger on windings;
* `Canon.Link.IsSurgeryGluing.exists_isotopy_unlinked`: a knot is isotopic to one without linking;
* `Canon.OrientedHomologySphere.exists_isPairPresentation`: every knot has a pair presentation
  on a given presentation of the sphere;
* `Canon.IsOrientedTube.exists_isPairPresentation`: every knot has a pair presentation.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff Real

namespace Canon

open GaussIntegral (sphereAngle)
open SphereThree (northPole)

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

private local instance nonempty_sphereThree : Nonempty SphereThree := ⟨northPole⟩

namespace Link

variable {L : Link} {i : Fin L.numComponents}

/-- Two lifts of one map to the circle differ by a constant on a preconnected set. -/
theorem sub_eq_sub_of_lifts {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {θ θ' : X → ℝ} (h : ContinuousOn θ S) (h' : ContinuousOn θ' S)
    (he : ∀ x ∈ S, ((θ x : ℝ) : AddCircle (1 : ℝ)) = ((θ' x : ℝ) : AddCircle (1 : ℝ))) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : θ x - θ y = θ' x - θ' y := by
  have key := (AddCircle.isCoveringMap_coe (1 : ℝ)).eqOn_of_comp_eqOn hS h
    (g₂ := fun z => θ' z + (θ y - θ' y)) (h'.add continuousOn_const) (fun z hz => ?_) hy
    (by ring) hx
  · rw [key]; ring
  · simp only [comp_apply, AddCircle.coe_add, AddCircle.coe_sub, he z hz, he y hy, sub_self,
      add_zero]

/-- A family of points off a link, invariant under a shift of its parameters, has a lift of the
angle of each component that grows by a fixed integer along the shift. -/
theorem exists_lift_angle (L : Link) (i : Fin L.numComponents) {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {G : X → SphereThree}
    (hG : Continuous G) (hoff : ∀ x, G x ∉ L.sphereImage) {S : X → X} (hS : Continuous S)
    (hGS : ∀ x, G (S x) = G x) :
    ∃ (Θ : C(X, ℝ)) (k : ℤ),
      (∀ x, ((Θ x : ℝ) : AddCircle (1 : ℝ)) = sphereAngle (L.curve i) (G x)) ∧
      ∀ x, Θ (S x) = Θ x + k := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let c : C(X, AddCircle (1 : ℝ)) :=
    (L.componentAngle i).comp ⟨fun x => ⟨G x, hoff x⟩, hG.subtype_mk _⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨e₀, he⟩ := QuotientAddGroup.mk_surjective (c x₀)
  obtain ⟨Θ, ⟨-, hΘ⟩, -⟩ := cov.existsUnique_continuousMap_lifts c x₀ e₀ he
  have hΘ' : ∀ x, ((Θ x : ℝ) : AddCircle (1 : ℝ)) = sphereAngle (L.curve i) (G x) := congrFun hΘ
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := Θ (S x₀) - Θ x₀)).1 (by
    rw [AddCircle.coe_sub, hΘ', hΘ', hGS, sub_self])
  refine ⟨Θ, k, hΘ', fun x => ?_⟩
  have := sub_eq_sub_of_lifts isPreconnected_univ (Θ.continuous.comp hS).continuousOn
    Θ.continuous.continuousOn
    (fun y _ => (hΘ' (S y)).trans ((congrArg _ (hGS y)).trans (hΘ' y).symm))
    (mem_univ x) (mem_univ x₀)
  simp only [comp_apply] at this
  rw [zsmul_one] at hk
  linarith

/-- The angle of the component `i` grows by `k` over each period of the curve `c`. -/
def HasWinding (L : Link) (i : Fin L.numComponents) (c : ℝ → SphereThree) (k : ℤ) : Prop :=
  ∃ θ : C(ℝ, ℝ), (∀ s, ((θ s : ℝ) : AddCircle (1 : ℝ)) = sphereAngle (L.curve i) (c s)) ∧
    ∀ s, θ (s + 1) = θ s + k

/-- A closed curve off the link has a winding about each component. -/
theorem exists_hasWinding (L : Link) (i : Fin L.numComponents) {c : ℝ → SphereThree}
    (hc : Continuous c) (hp : Periodic c 1) (hoff : ∀ s, c s ∉ L.sphereImage) :
    ∃ k, L.HasWinding i c k := by
  obtain ⟨θ, k, hθ, hk⟩ := L.exists_lift_angle i hc hoff (continuous_add_const 1) hp
  exact ⟨k, θ, hθ, hk⟩

/-- Every lift over a period computes the winding. -/
theorem HasWinding.sub_eq {c : ℝ → SphereThree} {k : ℤ} (h : L.HasWinding i c k) {θ : ℝ → ℝ}
    {a : ℝ} (hθ : ContinuousOn θ (Icc a (a + 1)))
    (he : ∀ s ∈ Icc a (a + 1), ((θ s : ℝ) : AddCircle (1 : ℝ)) = sphereAngle (L.curve i) (c s)) :
    θ (a + 1) - θ a = k := by
  obtain ⟨θ₀, h₀, h₁⟩ := h
  rw [sub_eq_sub_of_lifts isPreconnected_Icc hθ θ₀.continuous.continuousOn
    (fun s hs => (he s hs).trans (h₀ s).symm) (right_mem_Icc.2 (by linarith))
    (left_mem_Icc.2 (by linarith)), h₁, add_sub_cancel_left]

/-- A curve has one winding about each component. -/
theorem HasWinding.unique {c : ℝ → SphereThree} {k k' : ℤ} (h : L.HasWinding i c k)
    (h' : L.HasWinding i c k') : k = k' := by
  obtain ⟨θ, h₀, h₁⟩ := h'
  have := h.sub_eq (a := 0) θ.continuous.continuousOn fun s _ => h₀ s
  rw [h₁, add_sub_cancel_left] at this
  exact_mod_cast this.symm

/-- Along a loop in space the winding is the linking number. -/
theorem HasWinding.eq_linkingNumber {δ : ℝ → V3} (h : AreDisjointLoops (L.curve i) δ) {k : ℤ}
    (hk : L.HasWinding i (fun s => toSphereThree (δ s)) k) : k = Canon.linkingNumber h := by
  obtain ⟨G, hG, hG1⟩ := GaussIntegral.exists_lift_sphereAngle h
  have hG' : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), IccExtend zero_le_one G s = G ⟨s, hs⟩ := fun s hs =>
    IccExtend_of_mem _ _ hs
  have := hk.sub_eq (a := 0) (θ := IccExtend zero_le_one G) G.continuous.Icc_extend'.continuousOn
    fun s hs => by
      rw [zero_add] at hs
      rw [hG' s hs]; exact hG ⟨s, hs⟩
  rw [zero_add, hG' 0 (left_mem_Icc.2 zero_le_one), hG' 1 (right_mem_Icc.2 zero_le_one)] at this
  exact_mod_cast this.symm.trans hG1

/-- Freely homotopic curves off the link have the same windings. -/
theorem HasWinding.of_homotopy {G : ℝ × ℝ → SphereThree} (hG : Continuous G)
    (hp : ∀ u s, G (u, s + 1) = G (u, s)) (hoff : ∀ p, G p ∉ L.sphereImage) {u₀ : ℝ} {k : ℤ}
    (h : L.HasWinding i (fun s => G (u₀, s)) k) (u : ℝ) :
    L.HasWinding i (fun s => G (u, s)) k := by
  obtain ⟨Θ, m, hΘ, hm⟩ := L.exists_lift_angle i hG hoff
    (S := fun p => (p.1, p.2 + 1)) (by fun_prop) fun p => hp p.1 p.2
  have hw : ∀ u, L.HasWinding i (fun s => G (u, s)) m := fun u =>
    ⟨Θ.comp ⟨fun s => (u, s), by fun_prop⟩, fun s => hΘ _, fun s => hm (u, s)⟩
  exact (hw u₀).unique h ▸ hw u

/-- Two curves that agree outside an arc, where they are read in one family of tori and end one
turn apart along the first parameter, have windings one winding of that parameter apart. -/
theorem HasWinding.eq_add {c c' : ℝ → SphereThree} {k k' d : ℤ}
    {G : ℝ × ℝ × ℝ → SphereThree} (hG : Continuous G) (hoff : ∀ p, G p ∉ L.sphereImage)
    (hp : ∀ p, G (p + (1, 0, 0)) = G p) (hd : L.HasWinding i (fun u => G (u, 0, 0)) d)
    (h : L.HasWinding i c k) (h' : L.HasWinding i c' k') {a b : ℝ} (hab : a ≤ b) (hba : b ≤ a + 1)
    {P P' : C(ℝ, ℝ × ℝ × ℝ)} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hc : ∀ s ∈ Icc a b, G (P s) = c s) (hc' : ∀ s ∈ Icc a b, G (P' s) = c' s)
    (ha : P' a = P a) (hb : P' b = P b + ((e : ℝ), 0, 0))
    (hout : ∀ s ∈ Icc b (a + 1), c' s = c s) : k' = k + e * d := by
  obtain ⟨Θ, m, hΘ, hm⟩ := L.exists_lift_angle i hG hoff (continuous_add_const _) hp
  obtain rfl : m = d := HasWinding.unique (c := fun u => G (u, 0, 0))
    ⟨Θ.comp ⟨fun u => (u, 0, 0), by fun_prop⟩, fun u => hΘ _, fun u => by
      simpa using hm (u, 0, 0)⟩ hd
  have hshift : Θ (P' b) = Θ (P b) + e * m := by
    rw [hb]
    rcases he with rfl | rfl
    · simpa using hm (P b)
    · have := hm (P b + (((-1 : ℤ) : ℝ), 0, 0))
      rw [add_assoc, show (((-1 : ℤ) : ℝ), (0 : ℝ), (0 : ℝ)) + (1, 0, 0) = 0 by simp,
        add_zero] at this
      push_cast at this ⊢
      linarith
  obtain ⟨θ, hθ, hθ₁⟩ := h
  obtain ⟨θ', hθ', hθ'₁⟩ := h'
  have e₁ := sub_eq_sub_of_lifts (θ := fun s => Θ (P s)) isPreconnected_Icc
    (Θ.comp P).continuous.continuousOn
    θ.continuous.continuousOn
    (fun s hs => ((hΘ (P s)).trans (congrArg _ (hc s hs))).trans (hθ s).symm)
    (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)
  have e₂ := sub_eq_sub_of_lifts (θ := fun s => Θ (P' s)) isPreconnected_Icc
    (Θ.comp P').continuous.continuousOn
    θ'.continuous.continuousOn
    (fun s hs => ((hΘ (P' s)).trans (congrArg _ (hc' s hs))).trans (hθ' s).symm)
    (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)
  have e₃ := sub_eq_sub_of_lifts isPreconnected_Icc θ'.continuous.continuousOn
    θ.continuous.continuousOn
    (fun s hs => ((hθ' s).trans (congrArg _ (hout s hs))).trans (hθ s).symm)
    (right_mem_Icc.2 hba) (left_mem_Icc.2 hba)
  rw [hθ₁ a, hθ'₁ a] at e₃
  rw [ha, hshift] at e₂
  have : (k' : ℝ) = k + e * m := by linarith
  exact_mod_cast this

/-- In a link without linking, the longitude of a tube winds round its own component by the
framing and round no other. -/
theorem HasTubeFramings.hasWinding_longitude {T : Fin L.numComponents → ℝ × ℂ → V3}
    {f : Fin L.numComponents → ℤ} (hT : L.HasTubeFramings T f)
    (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0) (i j : Fin L.numComponents) :
    L.HasWinding i (fun u => toSphereThree (T j (u, 1))) (if i = j then f j else 0) := by
  have hoff : ∀ u, toSphereThree (T j (u, 1)) ∉ L.sphereImage := fun u ⟨y, hy, e⟩ => by
    obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hy
    exact one_ne_zero (hT.1.eq_imp j l _ _ ((toSphereThree_injective e).symm.trans
      (hT.1.core l t).symm)).2.1
  obtain ⟨k, hk⟩ := L.exists_hasWinding i (continuous_toSphereThree.comp
    ((hT.1.smooth j).continuous.comp (continuous_id.prodMk continuous_const)))
    (fun u => congrArg toSphereThree (hT.1.periodic j u 1)) hoff
  obtain ⟨v, hv, hf⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L f
  have h : AreDisjointLoops (L.curve i) fun u => T j (u, 1) :=
    { contDiff_left := (L.smooth i).of_le (by simp)
      contDiff_right := ((hT.1.smooth j).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      periodic_left := L.periodic i
      periodic_right := fun u => hT.1.periodic j u 1
      apply_ne := fun s u e => hoff u ⟨_, mem_iUnion.2 ⟨i, s, e⟩, rfl⟩ }
  have hl := SpatialFramedLink.linkingNumber_longitude (F := ⟨L, v, hv⟩)
    ⟨hT.1, fun l => (hf l).symm ▸ hT.2 l⟩ j i h.symm
  rw [linkingNumber_comm h, ← hk.eq_linkingNumber h] at hl
  suffices hd : k = if i = j then f j else 0 by rw [← hd]; exact hk
  rw [hl, SpatialFramedLink.linkingMatrix]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl, dif_pos rfl]; exact hf i
  · rw [if_neg hij, dif_neg hij.symm]; exact hlk j i hij.symm

namespace IsSurgeryGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {T : Fin L.numComponents → ℝ × ℂ → V3} {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A point off the new cores comes from a point off the link. -/
theorem invFunOn_spec (g : L.IsSurgeryGluing o T ψ σ) {y : M} (hy : y ∉ tubeCores σ) :
    invFunOn ψ L.sphereImageᶜ y ∉ L.sphereImage ∧ ψ (invFunOn ψ L.sphereImageᶜ y) = y := by
  have : Nonempty (UnitSphere 3) := ⟨northPole⟩
  have h := g.isSurgeryExchange.invFunOn_spec hy
  rwa [g.tubes.tubeCores_toSphereThree] at h

/-- Off the new cores the way back is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_invFunOn [T2Space M] (g : L.IsSurgeryGluing o T ψ σ) {y : M}
    (hy : y ∉ tubeCores σ) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn ψ L.sphereImageᶜ) y := by
  have : Nonempty (UnitSphere 3) := ⟨northPole⟩
  have h := g.isSurgeryExchange.isLocalDiffeomorphAt_invFunOn hy
  rwa [g.tubes.tubeCores_toSphereThree] at h

/-- Off its core a new tube comes from the old one with the circle factors exchanged. -/
theorem invFunOn_apply_solid (g : L.IsSurgeryGluing o T ψ σ) (i : Fin L.numComponents) (t u : ℝ)
    {r : ℝ} (hr : 0 < r) :
    invFunOn ψ L.sphereImageᶜ (σ i (t, r * unitPoint u)) =
      toSphereThree (T i (u, r * unitPoint t)) := by
  rw [g.gluing i t u r hr]
  refine g.exterior_injective.leftInvOn_invFunOn fun ⟨y, hy, e⟩ => ?_
  obtain ⟨l, s, rfl⟩ := mem_iUnion.1 hy
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
    (g.tubes.eq_imp i l _ _ ((toSphereThree_injective e).symm.trans (g.tubes.core l s).symm)).2.1

variable {f : Fin L.numComponents → ℤ}

/-- A curve off the new cores and the image of the added point, pushed across the core of a new
tube, has its winding round that component changed by the framing and the others kept. -/
theorem exists_isotopy_winding_add [T2Space M] [PreconnectedSpace M]
    (g : L.IsSurgeryGluing o T ψ σ) (hT : L.HasTubeFramings T f)
    (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0) (hfar : ∀ j p, σ j p ≠ ψ northPole)
    {τ : Fin 1 → ℝ × ℂ → M} (hτ : IsTubeSystem τ)
    (hoff : ∀ s, τ 0 (s, 0) ∉ insert (ψ northPole) (tubeCores σ))
    {v : Fin L.numComponents → ℤ}
    (hv : ∀ i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (τ 0 (s, 0))) (v i))
    (j : Fin L.numComponents) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) univ h ∧
      (∀ s, h (τ 0 (s, 0)) ∉ insert (ψ northPole) (tubeCores σ)) ∧
      ∀ i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (h (τ 0 (s, 0))))
        (v i + if i = j then e * f j else 0) := by
  have hσ := g.isSurgeryExchange.target_tubes
  set Z := insert (ψ northPole) (tubeCores σ)
  have hZ : IsClosed Z := (isClosed_singleton (x := ψ northPole)).union
    hσ.isCompact_tubeCores.isClosed
  have hcont : ∀ {X : Type} [TopologicalSpace X] {F : X → M}, Continuous F → (∀ x, F x ∉ Z) →
      Continuous fun x => invFunOn ψ L.sphereImageᶜ (F x) := fun {X} _ {F} hF hFZ =>
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (f := F)
      (g.isLocalDiffeomorphAt_invFunOn fun h => hFZ x (.inr h)).contMDiffAt.continuousAt
      hF.continuousAt
  have hioff : ∀ {y}, y ∉ Z → invFunOn ψ L.sphereImageᶜ y ∉ L.sphereImage := fun hy =>
    (g.invFunOn_spec fun h => hy (.inr h)).1
  have hγc : Continuous fun s => τ 0 (s, 0) :=
    (hτ.isLocalDiffeomorph 0).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hγp : ∀ s, τ 0 (s + 1, 0) = τ 0 (s, 0) := fun s => hτ.periodic 0 s 0
  -- a point of the curve is pushed into the tube
  have hq : σ j (0, 1) ∉ Z := fun h => h.elim (hfar j _) fun h =>
    one_ne_zero (hσ.mem_tubeCores_iff.1 h)
  have hU : IsPreconnected Zᶜ :=
    isPreconnected_compl_of_subset_curves (I := 𝓡 3) (ι := Option (Fin L.numComponents)) (by simp)
      (γ := fun a t => a.elim (ψ northPole) fun i => σ i (t, 0)) (s := fun _ => univ)
      (by
        rintro (_ | a) t -
        · exact contMDiffAt_const
        · exact (((hσ.isLocalDiffeomorph a).contMDiff.of_le (by simp)) _).comp t
            (contMDiffAt_id.prodMk_space contMDiffAt_const))
      hZ (insert_subset (mem_iUnion.2 ⟨none, 0, trivial, rfl⟩) (iUnion_subset fun a =>
        subset_iUnion_of_subset (some a) (by simp)))
  obtain ⟨p, hp, hpq⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) hZ.isOpen_compl hU (hoff 0) hq
  have hpoff : ∀ s, p (τ 0 (s, 0)) ∉ Z := fun s => hp.mapsTo (hoff s)
  have hvp : ∀ i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (p (τ 0 (s, 0)))) (v i) := by
    obtain ⟨Φ, hΦ, -, hΦ0, rfl, K, hK, hKU, hΦK⟩ := id hp
    have hΦZ : ∀ u s, Φ u (τ 0 (s, 0)) ∉ Z := fun u s hm => hoff s (by
      have := (Φ u).injective (hΦK u _ fun hx => hKU hx hm)
      rwa [← this])
    have hG : Continuous fun x : ℝ × ℝ => Φ x.1 (τ 0 (x.2, 0)) :=
      hΦ.continuous.comp (continuous_fst.prodMk (hγc.comp continuous_snd))
    intro i
    exact HasWinding.of_homotopy (hcont hG fun x => hΦZ x.1 x.2)
      (fun u s => by simp only [hγp]) (fun x => hioff (hΦZ x.1 x.2)) (u₀ := 0)
      (by simpa only [hΦ0] using hv i) 1
  -- the finger
  obtain ⟨φ, hφ⟩ := hp.exists_diffeomorph
  have hτp : IsTubeSystem fun i => p ∘ τ i := hτ.comp (U := univ) (fun _ _ => mem_univ _)
    (fun x _ => hφ ▸ φ.isLocalDiffeomorph x) hp.bijective.injective.injOn
  obtain ⟨h, a, b, P, P', hh, hcore, hab, hba, hfix, hP, hP', hPa, hPb⟩ :=
    hσ.exists_signed_finger hτp j 0 (fun s hm => hpoff s (.inr hm)) ⟨0, (0, 1), hpq.symm⟩
      (e := (e : ℝ)) (by rcases he with rfl | rfl <;> simp)
  have hhoff : ∀ s, h (p (τ 0 (s, 0))) ∉ Z := fun s hm => hm.elim (fun e => hpoff s (.inl
    (hh.bijective.injective (e.trans (hh.apply_of_notMem fun ⟨x, hx⟩ => hfar j x hx).symm))))
    (hcore s)
  refine ⟨h ∘ p, (hh.mono (subset_univ _)).comp (hp.mono (subset_univ _)), hhoff, fun i => ?_⟩
  obtain ⟨k, hk⟩ := L.exists_hasWinding i (hcont (hh.contMDiff.continuous.comp
    (hp.contMDiff.continuous.comp hγc)) hhoff) (fun s => by simp only [comp_apply, hγp])
    fun s => hioff (hhoff s)
  let G : ℝ × ℝ × ℝ → SphereThree := fun x =>
    toSphereThree (T j (x.1, Real.exp x.2.1 * unitPoint x.2.2))
  have hG : Continuous G := continuous_toSphereThree.comp ((hT.1.smooth j).continuous.comp
    (continuous_fst.prodMk ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_snd.fst)).mul
        (contDiff_unitPoint.continuous.comp continuous_snd.snd))))
  have hGoff : ∀ x, G x ∉ L.sphereImage := fun x ⟨y, hy, e⟩ => by
    obtain ⟨l, s, rfl⟩ := mem_iUnion.1 hy
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (Circle.coe_ne_zero _)
      (hT.1.eq_imp j l _ _ ((toSphereThree_injective e).symm.trans (hT.1.core l s).symm)).2.1
  have hread : ∀ (Q : C(ℝ, ℝ × ℝ × ℝ)) (y : ℝ → M),
      (∀ s ∈ Icc a b, σ j ((Q s).2.2, Real.exp (Q s).2.1 * unitPoint (Q s).1) = y s) →
      ∀ s ∈ Icc a b, G (Q s) = invFunOn ψ L.sphereImageᶜ (y s) := fun Q y hQ s hs => by
    rw [← hQ s hs, g.invFunOn_apply_solid j _ _ (Real.exp_pos _)]
  have hd : L.HasWinding i (fun u => G (u, 0, 0)) (if i = j then f j else 0) := by
    simpa [G, unitPoint] using hT.hasWinding_longitude hlk i j
  have := HasWinding.eq_add hG hGoff
    (fun x => by simp [G, hT.1.periodic]) hd (hvp i) hk hab.le hba.le he
    (hread P _ hP) (hread P' _ hP') hPa hPb
    fun s hs => congrArg (invFunOn ψ L.sphereImageᶜ) (hfix s hs)
  rw [this, mul_ite, mul_zero] at hk
  exact hk

/-- An isotopy carries a knot to one in space without linking with the components of a diagonal
unit framed link presenting the manifold. -/
theorem exists_isotopy_unlinked [T2Space M] [PreconnectedSpace M]
    (g : L.IsSurgeryGluing o T ψ σ) (hT : L.HasTubeFramings T f) (hu : ∀ i, IsUnit (f i))
    (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0) (hfar : ∀ j p, σ j p ≠ ψ northPole)
    {τ : Fin 1 → ℝ × ℂ → M} (hτ : IsTubeSystem τ) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) univ h ∧
      (∀ s, h (τ 0 (s, 0)) ∉ insert (ψ northPole) (tubeCores σ)) ∧
      ∀ i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (h (τ 0 (s, 0)))) 0 := by
  have hσ := g.isSurgeryExchange.target_tubes
  set Z := insert (ψ northPole) (tubeCores σ)
  have hZ : IsClosed Z := (isClosed_singleton (x := ψ northPole)).union
    hσ.isCompact_tubeCores.isClosed
  have hsys : ∀ {h : M → M}, IsIsotopicToIdIn (𝓡 3) univ h →
      IsTubeSystem fun i => h ∘ τ i := fun hh => by
    obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
    exact hτ.comp (U := univ) (fun _ _ => mem_univ _)
      (fun x _ => hφ ▸ φ.isLocalDiffeomorph x) hh.bijective.injective.injOn
  suffices key : ∀ (N : ℕ) (h : M → M) (v : Fin L.numComponents → ℤ),
      IsIsotopicToIdIn (𝓡 3) univ h → (∀ s, h (τ 0 (s, 0)) ∉ Z) →
      (∀ i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (h (τ 0 (s, 0)))) (v i)) →
      ∑ i, (v i).natAbs ≤ N → ∃ h, IsIsotopicToIdIn (𝓡 3) univ h ∧
        (∀ s, h (τ 0 (s, 0)) ∉ Z) ∧
        ∀ i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (h (τ 0 (s, 0)))) 0 by
    obtain ⟨h, hh, hd⟩ := exists_isIsotopicToIdIn_disjoint_curves
      (m := ∞)
      (k := fun (a : Option (Fin L.numComponents)) t => a.elim (ψ northPole) fun i => σ i (t, 0))
      (fun a => by
        rcases a with _ | i
        · exact contMDiff_const
        · exact (hσ.isLocalDiffeomorph i).contMDiff.comp
            (contMDiff_id.prodMk_space contMDiff_const))
      hZ (insert_subset (mem_iUnion.2 ⟨none, 0, rfl⟩)
        (iUnion_subset fun a => subset_iUnion_of_subset (some a) subset_rfl))
      (γ := fun i t => τ i (t, 0)) (S := fun _ => Icc (0 : ℝ) 1) (fun _ => isCompact_Icc)
      (fun _ => convex_Icc 0 1)
      (fun i => ((hτ.isLocalDiffeomorph i).contMDiff.comp
        (contMDiff_id.prodMk_space contMDiff_const)).contMDiffOn)
      (B := ∅) isCompact_empty (empty_disjoint _) isOpen_univ fun _ => subset_univ _
    have hoff : ∀ s, h (τ 0 (s, 0)) ∉ Z := fun s => by
      rw [← hτ.congr_apply (i := 0) (j := 0) (p := (Int.fract s, 0)) (q := (s, 0))
        ⟨rfl, rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩]
      exact disjoint_left.1 hd ⟨_, .inr (mem_iUnion.2 ⟨0, _,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩), rfl⟩
    have hc : Continuous fun s => invFunOn ψ L.sphereImageᶜ (h (τ 0 (s, 0))) :=
      continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (f := fun s => h (τ 0 (s, 0)))
        (g.isLocalDiffeomorphAt_invFunOn fun hm => hoff s (.inr hm)).contMDiffAt.continuousAt
        (hh.contMDiff.continuous.comp ((hτ.isLocalDiffeomorph 0).contMDiff.continuous.comp
          (continuous_id.prodMk continuous_const))).continuousAt
    choose v hv using fun i => L.exists_hasWinding i hc
      (fun s => by simp only [hτ.periodic 0 s])
      fun s => (g.invFunOn_spec fun hm => hoff s (.inr hm)).1
    exact key _ h v hh hoff hv le_rfl
  intro N
  induction N with
  | zero =>
    intro h v hh hoff hv hN
    refine ⟨h, hh, hoff, fun i => ?_⟩
    have : v i = 0 := Int.natAbs_eq_zero.1
      ((Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hN)) i (Finset.mem_univ i))
    exact this ▸ hv i
  | succ N ih =>
    intro h v hh hoff hv hN
    by_cases h0 : ∀ i, v i = 0
    · exact ⟨h, hh, hoff, fun i => h0 i ▸ hv i⟩
    push Not at h0
    obtain ⟨j, hj⟩ := h0
    -- the direction that lowers the winding round the component `j`
    obtain ⟨e, he, hej⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (v j + e * f j).natAbs < (v j).natAbs := by
      rcases lt_or_gt_of_ne hj with hneg | hpos <;>
        rcases Int.isUnit_iff.1 (hu j) with hf | hf <;> rw [hf]
      · exact ⟨1, .inl rfl, by omega⟩
      · exact ⟨-1, .inr rfl, by omega⟩
      · exact ⟨-1, .inr rfl, by omega⟩
      · exact ⟨1, .inl rfl, by omega⟩
    obtain ⟨h', hh', hoff', hv'⟩ :=
      g.exists_isotopy_winding_add hT hlk hfar (hsys hh) hoff hv j he
    refine ih (h' ∘ h) _ (hh'.comp hh) hoff' hv' (Nat.lt_succ_iff.1 (lt_of_lt_of_le ?_ hN))
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, by simpa using hej⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa using hej.le
    · simp [hij]

end IsSurgeryGluing

namespace IsSurgeryGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {T : Fin L.numComponents → ℝ × ℂ → V3} {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A surgery gluing with the components numbered otherwise. -/
theorem reindex (g : L.IsSurgeryGluing o T ψ σ) {L' : Link}
    (e : Fin L'.numComponents ≃ Fin L.numComponents) (hT : L'.IsOpenTubeFamily (T ∘ e)) :
    L'.IsSurgeryGluing o (T ∘ e) ψ (σ ∘ e) := by
  have G := g.isSurgeryExchange
  have hsys : ∀ {X : Type _} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
      {τ : Fin L.numComponents → ℝ × ℂ → X}, IsTubeSystem τ → IsTubeSystem (τ ∘ e) :=
    fun h => ⟨fun i => h.isLocalDiffeomorph _, fun i => h.periodic _,
      fun i j p q h' => ⟨e.injective (h.eq_imp _ _ p q h').1, (h.eq_imp _ _ p q h').2⟩⟩
  have hcores : ∀ {X : Type _} (τ : Fin L.numComponents → ℝ × ℂ → X),
      tubeCores (τ ∘ e) = tubeCores τ :=
    fun τ => e.surjective.iUnion_comp fun i => range fun t => τ i (t, 0)
  refine hT.isSurgeryGluing_of_isSurgeryExchange (o := o)
    { source_tubes := hT.isTubeSystem_toSphereThree
      target_tubes := hsys G.target_tubes
      isLocalDiffeomorphAt := fun x hx => G.isLocalDiffeomorphAt x fun h => hx ?_
      injOn := ?_
      image_compl := ?_
      preservesOrientation := fun x hx => G.preservesOrientation x fun h => hx ?_
      exchange := fun i => G.exchange (e i) }
  all_goals
    have hc := hcores fun i p => toSphereThree (T i p)
    simp only [comp_def] at hc ⊢
  · rwa [hc]
  · rw [hc]; exact G.injOn
  · rw [hc, G.image_compl]
    exact congrArg compl (e.surjective.iUnion_comp fun i => range fun t => σ i (t, 0)).symm
  · rwa [hc]

end IsSurgeryGluing

open IsOpenTubeFamily

variable {L₀ : Link} {c : ℝ → V3} {f₀ : Fin L₀.numComponents → ℤ}
  {T : Fin L₀.numComponents → ℝ × ℂ → V3}

/-- A link without linking stays so with one more curve that links none of its components. -/
theorem linkingNumber_snoc_eq_zero (hce : L₀.IsExtraCurve c)
    (hlk : ∀ i j (h : i ≠ j), L₀.linkingNumber h = 0)
    (hc0 : ∀ i (hd : AreDisjointLoops (L₀.curve i) c), Canon.linkingNumber hd = 0) :
    ∀ i j (hij : i ≠ j), (L₀.snoc hce).linkingNumber hij = 0 := by
  set L := L₀.snoc hce
  set k₀ : Fin L.numComponents := Fin.last L₀.numComponents
  have hcast : ∀ i, L.curve i.castSucc = L₀.curve i := fun i =>
    Fin.snoc_castSucc (α := fun _ => ℝ → V3) ..
  have hlast : L.curve k₀ = c := Fin.snoc_last (α := fun _ => ℝ → V3) ..
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast j =>
      have hd : AreDisjointLoops (L₀.curve j) c :=
        hlast ▸ hcast j ▸ L.areDisjointLoops hij.symm
      refine Eq.trans ?_ ((linkingNumber_comm hd).trans (hc0 j hd))
      simp only [Link.linkingNumber, Canon.linkingNumber, hcast]
      rw [show L.curve (Fin.last L₀.numComponents) = c from hlast]
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      have hd : AreDisjointLoops (L₀.curve i) c := hlast ▸ hcast i ▸ L.areDisjointLoops hij
      refine Eq.trans ?_ (hc0 i hd)
      simp only [Link.linkingNumber, Canon.linkingNumber, hcast]
      rw [show L.curve (Fin.last L₀.numComponents) = c from hlast]
    | cast j =>
      refine Eq.trans ?_ (hlk i j fun e => hij (congrArg Fin.castSucc e))
      simp only [Link.linkingNumber, Canon.linkingNumber, hcast]

/-- Positive tubes of a link, made thinner, extend by a tube with any framing about one more
curve. -/
theorem HasTubeFramings.exists_snoc (hT : L₀.HasTubeFramings T f₀)
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T))
    (hce : L₀.IsExtraCurve c) (m : ℤ) :
    ∃ (T' : Fin (L₀.snoc hce).numComponents → ℝ × ℂ → V3) (ε : Fin L₀.numComponents → ℝ),
      (∀ i, 0 < ε i) ∧ (L₀.snoc hce).HasTubeFramings T' (Fin.snoc (α := fun _ => ℤ) f₀ m) ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T') ∧
      ∀ i : Fin L₀.numComponents, T' i.castSucc = fun p => T i (p.1, squeeze (ε i) p.2) := by
  set L := L₀.snoc hce
  set k₀ : Fin L.numComponents := Fin.last L₀.numComponents
  set f : Fin L.numComponents → ℤ := Fin.snoc (α := fun _ => ℤ) f₀ m
  have hcast : ∀ i, L.curve i.castSucc = L₀.curve i := fun i =>
    Fin.snoc_castSucc (α := fun _ => ℝ → V3) ..
  have hlast : L.curve k₀ = c := Fin.snoc_last (α := fun _ => ℝ → V3) ..
  have hcoff : ∀ s, toSphereThree (c s) ∉ L₀.sphereImage := fun s ⟨y, hy, e⟩ => by
    obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hy
    exact hce.ne_curve k s u (toSphereThree_injective e).symm
  obtain ⟨Tn, hTn, hln⟩ := L.exists_orientedTubes f
  have hcore : ∀ s, toSphereThree (Tn k₀ (s, 0)) = toSphereThree (c s) := fun s => by
    rw [hTn.1.core, hlast]
  have hcoreset : ∀ {L' : Link} {T' : Fin L'.numComponents → ℝ × ℂ → V3},
      L'.IsOpenTubeFamily T' → ∀ i z, sphereTube T' i (z, 0) ∈ L'.sphereImage := fun hT' i z =>
    ⟨_, mem_iUnion.2 ⟨i, _, rfl⟩, congrArg toSphereThree (hT'.core i _).symm⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    L₀.isClosed_sphereImage.isCompact
    (isCompact_range (f := fun z : Circle => sphereTube Tn k₀ (z, 0))
      ((hTn.1.isOpenEmbedding_sphereTube _).continuous.comp (by fun_prop)))
    (disjoint_right.2 fun y ⟨z, hz⟩ hm => by
      obtain ⟨s, hs⟩ := surjective_tubeCover (z, 0)
      rw [← hz] at hm
      refine hcoff s.1 ?_
      rw [← hcore, ← onSolidTorus_tubeCover (hTn.1.periodic _), show tubeCover (s.1, 0) = (z, 0)
        from Prod.ext (congrArg Prod.fst hs :) rfl]
      exact hm)
  obtain ⟨ε, hε, hlε, hεU, -⟩ := hl.exists_squeeze (W := fun _ => U) (fun _ => hU)
    fun i => range_subset_iff.2 fun z => hAU (hcoreset hT.1 i z)
  classical
  obtain ⟨η, hη, hlη, hηV, -⟩ :=
    hln.exists_squeeze (W := fun i => if i = k₀ then V else univ)
      (fun i => by split_ifs <;> simp [hV]) (fun i => by
        split_ifs with hi
        · exact hi ▸ hBV
        · exact subset_univ _)
  have hsq : ∀ {δ : ℝ}, 0 < δ → BorromeanTubes.squeeze δ = squeeze δ := fun hδ => funext fun z => by
    rw [squeeze_eq hδ, BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
  simp only [hsq, hε, hη] at hlε hεU hlη hηV
  replace hηV := hηV k₀
  rw [if_pos rfl] at hηV
  let T' : Fin L.numComponents → ℝ × ℂ → V3 := Fin.snoc (α := fun _ => ℝ × ℂ → V3)
    (fun i p => T i (p.1, squeeze (ε i) p.2)) fun p => Tn k₀ (p.1, squeeze (η k₀) p.2)
  have hT'cast : ∀ i, T' i.castSucc = fun p => T i (p.1, squeeze (ε i) p.2) := fun i =>
    Fin.snoc_castSucc (α := fun _ => ℝ × ℂ → V3) ..
  have hT'last : T' k₀ = fun p => Tn k₀ (p.1, squeeze (η k₀) p.2) :=
    Fin.snoc_last (α := fun _ => ℝ × ℂ → V3) ..
  have hTε := hT.shrink hε
  have hTη := hTn.shrink hη
  have hdis : ∀ (i : Fin L₀.numComponents) p q, T' i.castSucc p ≠ T' k₀ q := fun i p q e => by
    rw [hT'cast, hT'last] at e
    exact disjoint_left.1 hUV
      (hεU i ⟨tubeCover p, congrArg toSphereThree
        (onSolidTorus_tubeCover (f := fun p => T i (p.1, squeeze (ε i) p.2)) (hTε.1.periodic i) p)⟩)
      (hηV ⟨tubeCover q, congrArg toSphereThree
        ((onSolidTorus_tubeCover (f := fun p => Tn k₀ (p.1, squeeze (η k₀) p.2))
          (hTη.1.periodic k₀) q).trans e.symm)⟩)
  have hF : L.IsOpenTubeFamily T' := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j p q e => ?_, fun i => ?_⟩
    · cases i using Fin.lastCases with
      | last => rw [hT'last]; exact hTη.1.smooth _
      | cast i => rw [hT'cast]; exact hTε.1.smooth i
    · cases i using Fin.lastCases with
      | last => rw [hT'last]; exact hTη.1.periodic _
      | cast i => rw [hT'cast]; exact hTε.1.periodic i
    · cases i using Fin.lastCases with
      | last => rw [hT'last]; exact hTη.1.deriv_bijective _
      | cast i => rw [hT'cast]; exact hTε.1.deriv_bijective i
    · cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => rw [hT'last] at e; exact ⟨rfl, (hTη.1.eq_imp _ _ p q e).2⟩
        | cast j => exact absurd e.symm (hdis j q p)
      | cast i =>
        cases j using Fin.lastCases with
        | last => exact absurd e (hdis i p q)
        | cast j =>
          rw [hT'cast, hT'cast] at e
          exact ⟨congrArg Fin.castSucc (hTε.1.eq_imp i j p q e).1, (hTε.1.eq_imp i j p q e).2⟩
    · cases i using Fin.lastCases with
      | last => rw [hT'last]; exact hTη.1.core _
      | cast i => rw [hT'cast, hcast]; exact hTε.1.core i
  have hT' : L.HasTubeFramings T' f := ⟨hF, fun i => by
    cases i using Fin.lastCases with
    | last => rw [hT'last]; exact hTη.2 _
    | cast i =>
      simp only [hT'cast, hcast, f, Fin.snoc_castSucc]
      exact hTε.2 i⟩
  have hl' : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T') := by
    refine ⟨fun i => ?_, fun i j hij => disjoint_left.2 ?_, inferInstance⟩
    · cases i using Fin.lastCases with
      | last =>
        show IsOrientedTube _ (coreCircle (sphereTube T' k₀)) (sphereTube T' k₀)
        simp only [sphereTube, hT'last]
        exact hlη.tube k₀
      | cast i => simp only [sphereTube, hT'cast]; exact hlε.tube i
    · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hij (hF.sphereTube_eq hq).1.symm
  exact ⟨T', ε, hε, hT', hl', hT'cast⟩

namespace IsSurgeryGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}

/-- Surgery on a link is surgery on the components before the last of the link with one more
curve. -/
theorem exists_snoc {σ : Fin L₀.numComponents → ℝ × ℂ → M} (g : L₀.IsSurgeryGluing o T ψ σ)
    (hce : L₀.IsExtraCurve c) {T' : Fin (L₀.snoc hce).numComponents → ℝ × ℂ → V3}
    (hF : (L₀.snoc hce).IsOpenTubeFamily T')
    (hT' : ∀ i : Fin L₀.numComponents, T' i.castSucc = T i) :
    ∃ σ', ((L₀.snoc hce).sublink ((L₀.snoc hce).otherComponents
        (Fin.last L₀.numComponents))).IsSurgeryGluing o
      (fun a => T' (((L₀.snoc hce).otherComponents (Fin.last L₀.numComponents)).orderEmbOfFin
        rfl a)) ψ σ' := by
  let k₀ : Fin (L₀.snoc hce).numComponents := Fin.last L₀.numComponents
  let S := (L₀.snoc hce).otherComponents k₀
  have hne : ∀ a, S.orderEmbOfFin rfl a ≠ k₀ := fun a =>
    Finset.ne_of_mem_erase (S.orderEmbOfFin_mem rfl a)
  let e : Fin S.card ≃ Fin L₀.numComponents :=
    Equiv.ofBijective (fun a => (S.orderEmbOfFin rfl a).castPred (hne a))
      ⟨fun a b h => (S.orderEmbOfFin rfl).injective (Fin.castPred_inj.1 h), fun i => by
        obtain ⟨a, ha⟩ : i.castSucc ∈ range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_erase.2 ⟨(Fin.castSucc_lt_last i).ne, Finset.mem_univ _⟩
        exact ⟨a, by simp [ha]⟩⟩
  have he : ∀ a, (e a).castSucc = S.orderEmbOfFin rfl a := fun a => Fin.castSucc_castPred _ (hne a)
  have hTe : (fun a => T' (S.orderEmbOfFin rfl a)) = T ∘ e :=
    funext fun a => (congrArg T' (he a).symm).trans (hT' (e a))
  refine ⟨σ ∘ e, ?_⟩
  convert g.reindex (L' := (L₀.snoc hce).sublink S) e (hTe ▸ hF.sublink S) using 1
  · exact hTe
  · rfl

/-- A knot in a manifold that is surgery on a link without linking and with framings `±1` is
carried, by an orientation-preserving diffeomorphism, from a curve in space that links none of the
components. -/
theorem exists_unlinked_curve [T2Space M] [PreconnectedSpace M] {L : Link}
    {T : Fin L.numComponents → ℝ × ℂ → V3} {σ : Fin L.numComponents → ℝ × ℂ → M}
    (g : L.IsSurgeryGluing o T ψ σ) {f : Fin L.numComponents → ℤ} (hT : L.HasTubeFramings T f)
    (hu : ∀ i, IsUnit (f i)) (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0)
    {P : Fin 1 → ℝ × ℂ → M} (hP : IsTubeSystem P) :
    ∃ (c : ℝ → V3) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M), L.IsExtraCurve c ∧
      IsOrientationPreserving o o Φ ∧
      (∀ i (hd : AreDisjointLoops (L.curve i) c), Canon.linkingNumber hd = 0) ∧
      ∀ s, Φ (ψ (toSphereThree (c s))) = P 0 (s, 0) := by
  -- thinner tubes keep off the image of the added point
  have hσ := g.isSurgeryExchange.target_tubes
  obtain ⟨δ, hδ, hfar⟩ := hσ.exists_shrink_subset (isOpen_compl_singleton (x := ψ northPole))
    fun y hy e => by
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      exact g.core_notMem i s ⟨northPole,
        fun ⟨x, _, hx⟩ => toSphereThree_ne_northPole x hx, e.symm⟩
  -- the knot is moved to unlink the components
  obtain ⟨h, hh, hoff, hwind⟩ := (g.shrink fun _ => hδ).exists_isotopy_unlinked
    (hT.shrink fun _ => hδ) hu hlk (fun i p => hfar i p) hP
  rw [tubeCores_squeeze] at hoff
  set Z := insert (ψ northPole) (tubeCores σ)
  have hZ : IsClosed Z := (isClosed_singleton (x := ψ northPole)).union
    hσ.isCompact_tubeCores.isClosed
  -- the moved knot read in space
  obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
  have hhP : IsTubeSystem fun i => h ∘ P i := hP.comp (U := univ) (fun _ _ => mem_univ _)
    (fun x _ => hφ ▸ φ.isLocalDiffeomorph x) hh.bijective.injective.injOn
  obtain ⟨δ', hδ', hin⟩ := hhP.exists_shrink_subset hZ.isOpen_compl fun y hy => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
    rw [Subsingleton.elim i 0]
    exact hoff s
  have hΨsys : IsTubeSystem fun i p => invFunOn ψ L.sphereImageᶜ
      (h (P i (p.1, squeeze δ' p.2))) :=
    (hhP.shrink hδ').comp (U := Zᶜ) hin
      (fun y hy => g.isLocalDiffeomorphAt_invFunOn fun hm => hy (.inr hm))
      fun y hy y' hy' e => by
        rw [← (g.invFunOn_spec fun hm => hy (.inr hm)).2, e,
          (g.invFunOn_spec fun hm => hy' (.inr hm)).2]
  have hnorth : ∀ i (p : ℝ × ℂ),
      invFunOn ψ L.sphereImageᶜ (h (P i (p.1, squeeze δ' p.2))) ≠ northPole := fun i p e =>
    hin i p (.inl (((g.invFunOn_spec fun hm => hin i p (.inr hm)).2).symm.trans (congrArg ψ e)))
  set C := (hΨsys.ofSphereThree hnorth).coreLink
  set c : ℝ → V3 := C.curve (0 : Fin 1)
  have hc : ∀ s, toSphereThree (c s) = invFunOn ψ L.sphereImageᶜ (h (P 0 (s, 0))) := fun s => by
    refine (toSphereThree_ofSphereThree (hnorth 0 (s, 0))).trans ?_
    rw [squeeze_zero]
  have hcoff : ∀ s, toSphereThree (c s) ∉ L.sphereImage := fun s => hc s ▸
    (g.invFunOn_spec fun hm => hoff s (.inr hm)).1
  have hce : L.IsExtraCurve c :=
    { smooth := C.smooth _
      periodic := C.periodic _
      deriv_ne_zero := C.deriv_ne_zero _
      eq_imp := fun a b e => (C.eq_imp _ _ a b e).2
      ne_curve := fun k a b e => hcoff a ⟨_, mem_iUnion.2 ⟨k, b, e.symm⟩, rfl⟩ }
  obtain ⟨D, hD, hDl, -⟩ := hh.exists_inverse
  obtain ⟨Φ, rfl⟩ := hD.exists_diffeomorph
  refine ⟨c, Φ, hce, hD.isCompactlyIsotopicToId.isOrientationPreserving,
    fun i hd => (HasWinding.eq_linkingNumber hd (by simpa only [hc] using hwind i)).symm,
    fun s => ?_⟩
  rw [hc, (g.invFunOn_spec fun hm => hoff s (.inr hm)).2, hDl]

end IsSurgeryGluing

end Link

open Link IsOpenTubeFamily in
/-- **Every knot has a pair presentation.** A homology sphere that is surgery on a link without
linking and with framings `±1` is presented, together with any knot in it, by that link with one
more component: an isotopy carries the knot into space, where fingers across the new cores remove
its linking with the components. -/
theorem OrientedHomologySphere.exists_isPairPresentation (M : OrientedHomologySphere) {L₀ : Link}
    {f₀ : Fin L₀.numComponents → ℤ} (hlk : ∀ i j (h : i ≠ j), L₀.linkingNumber h = 0)
    (hu : ∀ i, IsUnit (f₀ i)) (hL : L₀.IsIntegralSurgery f₀ M.orientation) {K : Set M.carrier}
    {t : Circle × ℂ → M.carrier} (ht : IsOrientedTube M.orientation K t) :
    ∃ L k₀ f, IsPairPresentation M K L k₀ f := by
  have : ConnectedSpace M.carrier := M.isIntegralHomologySphere.connectedSpace
  obtain ⟨T₀, ψ, σ₀, hT₀, g₀⟩ := hL
  obtain ⟨T, σ, hT, g, hl⟩ := g₀.exists_oriented hT₀
  obtain ⟨c, Φ, hce, hΦ, hc0, hΦc⟩ := g.exists_unlinked_curve hT hu hlk
    (P := fun _ => t ∘ tubeCover) (isTubeSystem_comp_tubeCover (fun _ => ht.isLocalDiffeomorph)
      (fun _ => ht.isOpenEmbedding.injective) fun i j _ _ _ => Subsingleton.elim i j)
  obtain ⟨T', ε, hε, hT', hl', hcast⟩ := hT.exists_snoc hl hce 0
  obtain ⟨σ', g'⟩ := (g.shrink hε).exists_snoc hce hT'.1 hcast
  refine ⟨L₀.snoc hce, Fin.last L₀.numComponents, _, Fin.snoc_last (α := fun _ => ℤ) ..,
    fun i hi => ?_, linkingNumber_snoc_eq_zero hce hlk hc0, T', _, _, hT', hl',
    g'.comp_orientationPreserving Φ hΦ, ?_⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    simp only [Fin.snoc_castSucc]
    exact hu i
  have hst : ∀ z : Circle, sphereTube T' (Fin.last L₀.numComponents) (z, 0) =
      toSphereThree (c (Complex.arg z / (2 * π))) := fun z => congrArg toSphereThree
    ((hT'.1.core _ _).trans (congrFun (Fin.snoc_last (α := fun _ => ℝ → V3) ..) _))
  rw [coreCircle, ← range_comp, ← ht.range_core]
  exact congrArg range (funext fun z => by
    rw [comp_apply, hst, comp_apply, hΦc, comp_apply, tubeCover_arg])

/-- Every knot with a tube in a homology sphere has a pair presentation. -/
theorem IsOrientedTube.exists_isPairPresentation {M : OrientedHomologySphere} {K : Set M.carrier}
    {t : Circle × ℂ → M.carrier} (ht : IsOrientedTube M.orientation K t) :
    ∃ L k₀ f, IsPairPresentation M K L k₀ f := by
  obtain ⟨L₀, f₀, hlk, hu, hL⟩ := M.exists_splitLink_integralSurgery
  exact M.exists_isPairPresentation hlk hu hL ht

end Canon

end
