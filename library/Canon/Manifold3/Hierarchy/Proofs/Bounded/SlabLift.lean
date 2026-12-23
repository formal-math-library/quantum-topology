/-
Lifts of circle maps across a slab.
-/
import Canon.Manifold3.Hierarchy.Proofs.Bounded.CircleMaps

/-!
# Lifts across a slab

Surgery of a surface along an annulus replaces a band of the surface by two copies of the annulus,
and the space between the copies is a slab on one side of the band. A map to the circle with a
lift off the surface has one off the surgered surface: the jump across the connected band is
constant, and it is added on the slab.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_lift_compl_of_germ`
* `NormalSurfaces.Haken.Hierarchy.exists_lift_band`
* `NormalSurfaces.Haken.Hierarchy.exists_lift_compl_of_slab`
-/

noncomputable section

open Set Filter Topology Function unitInterval

namespace NormalSurfaces.Haken.Hierarchy

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [PreconnectedSpace B]

/-- Along a connected band a map to the circle with a lift off the band has a lift across it,
which differs from the given one by a constant on the far side. -/
theorem exists_lift_band (f : C(X, Circle)) {S : Set X} {θ : X → ℝ}
    (hθ : ContinuousOn θ Sᶜ) (hθf : ∀ x ∉ S, Circle.exp (θ x) = f x)
    {e : B × Ioo (-1 : ℝ) 1 → X} (he : Continuous e)
    (h0 : ∀ p, e p ∈ S ↔ (p.2 : ℝ) = 0) :
    ∃ (η : B × Ioo (-1 : ℝ) 1 → ℝ) (c : ℝ), Circle.exp c = 1 ∧
      (∀ p, |(p.2 : ℝ)| < 1 / 2 → ContinuousAt η p ∧ Circle.exp (η p) = f (e p)) ∧
      (∀ p, -(1 / 2) < (p.2 : ℝ) → (p.2 : ℝ) < 0 → η p = θ (e p)) ∧
      ∀ p, 0 < (p.2 : ℝ) → (p.2 : ℝ) < 1 / 2 → η p = θ (e p) + c := by
  let sh : I → Ioo (-1 : ℝ) 1 := fun s => ⟨(s : ℝ) - 1 / 2, by
    constructor <;> linarith [s.2.1, s.2.2]⟩
  have hσ : Continuous sh := by fun_prop
  let τ : Ioo (-1 : ℝ) 1 → I := fun t => projIcc 0 1 zero_le_one ((t : ℝ) + 1 / 2)
  have hστ : ∀ t : Ioo (-1 : ℝ) 1, |(t : ℝ)| < 1 / 2 → sh (τ t) = t := fun t ht => by
    rw [abs_lt] at ht
    refine Subtype.ext ?_
    show ((projIcc 0 1 zero_le_one ((t : ℝ) + 1 / 2) : I) : ℝ) - 1 / 2 = t
    rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
    simp
  let E : I × B → X := fun sb => e (sb.2, sh sb.1)
  have hE : Continuous E := he.comp (by fun_prop)
  have hES : ∀ sb : I × B, (sb.1 : ℝ) ≠ 1 / 2 → E sb ∈ Sᶜ := fun sb hs h =>
    hs (sub_eq_zero.1 ((h0 _).1 h))
  let F : C(B, ℝ) := ⟨fun b => θ (E (0, b)),
    hθ.comp_continuous (by fun_prop) fun b => hES (0, b) (by norm_num)⟩
  let H : C(I × B, Circle) := ⟨fun sb => f (E sb), f.continuous.comp hE⟩
  have hH : ∀ b, H (0, b) = Circle.exp (F b) := fun b => (hθf _ (hES (0, b) (by norm_num))).symm
  let L : C(I × B, ℝ) := Circle.isCoveringMap_exp.liftHomotopy H F hH
  have hL : ∀ sb, Circle.exp (L sb) = f (E sb) := fun sb =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H F hH) sb
  have hL0 : ∀ b, L (0, b) = θ (E (0, b)) := fun b =>
    Circle.isCoveringMap_exp.liftHomotopy_zero H F hH b
  have hconst : ∀ J : Set I, IsPreconnected J → (∀ s ∈ J, (s : ℝ) ≠ 1 / 2) →
      ∀ s ∈ J, ∀ b s', s' ∈ J → ∀ b',
        L (s', b') - θ (E (s', b')) = L (s, b) - θ (E (s, b)) := by
    intro J hJ hne s hs b s' hs' b'
    exact sub_eq_sub_of_circleExp_eqOn (s := J ×ˢ univ) (hJ.prod isPreconnected_univ)
      L.continuous.continuousOn (hθ.comp hE.continuousOn fun sb hsb => hES sb (hne _ hsb.1))
      (fun sb hsb => (hL sb).trans (hθf _ (hES sb (hne _ hsb.1))).symm) ⟨hs, trivial⟩
      ⟨hs', trivial⟩
  have hlow : IsPreconnected {s : I | (s : ℝ) < 1 / 2} :=
    OrdConnected.isPreconnected (OrdConnected.mk fun (a : I) _ b (hb : (b : ℝ) < 1 / 2) x hx =>
      (show (x : ℝ) ≤ b from hx.2).trans_lt hb)
  have hhigh : IsPreconnected {s : I | 1 / 2 < (s : ℝ)} :=
    OrdConnected.isPreconnected (OrdConnected.mk fun (a : I) (ha : 1 / 2 < (a : ℝ)) b _ x hx =>
      ha.trans_le (show (a : ℝ) ≤ x from hx.1))
  obtain ⟨c, hc, hcL⟩ : ∃ c, Circle.exp c = 1 ∧
      ∀ s : I, 1 / 2 < (s : ℝ) → ∀ b, L (s, b) = θ (E (s, b)) + c := by
    rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
    · exact ⟨0, Circle.exp_zero, fun _ _ b => (hB.false b).elim⟩
    refine ⟨L (1, b₀) - θ (E (1, b₀)), ?_, fun s hs b => ?_⟩
    · rw [Circle.exp_sub, hL, hθf _ (hES (1, b₀) (by norm_num)), div_self']
    · linarith [hconst _ hhigh (fun s hs => ne_of_gt hs) 1 (by norm_num) b₀ s hs b]
  refine ⟨fun p => L (τ p.2, p.1), c, hc, fun p hp => ⟨?_, ?_⟩, fun p hp hp' => ?_,
    fun p hp hp' => ?_⟩
  · exact (L.continuous.comp (by fun_prop)).continuousAt
  · rw [hL]
    simp only [E, hστ _ hp]
  · have ht : sh (τ p.2) = p.2 := hστ _ (abs_lt.2 ⟨hp, by linarith⟩)
    have hs : (τ p.2 : ℝ) < 1 / 2 := by
      linarith [show (τ p.2 : ℝ) - 1 / 2 = p.2 from congrArg Subtype.val ht]
    have h := hconst _ hlow (fun s hs => ne_of_lt hs) 0 (by norm_num) p.1 _ hs p.1
    rw [hL0, sub_self, sub_eq_zero] at h
    simpa only [E, ht] using h
  · have ht : sh (τ p.2) = p.2 := hστ _ (abs_lt.2 ⟨by linarith, hp'⟩)
    have hs : 1 / 2 < (τ p.2 : ℝ) := by
      linarith [show (τ p.2 : ℝ) - 1 / 2 = p.2 from congrArg Subtype.val ht]
    simpa only [E, ht] using hcL _ hs p.1

/-- If `S` outside `T` lies in a connected band and a part `Ω` of the complement of both sets is
its positive side near `S \\ T`, a map to the circle with a lift off `S` has one off `T`. -/
theorem exists_lift_compl_of_germ (f : C(X, Circle)) {S T Ω : Set X} (hS : IsClosed S)
    {θ : X → ℝ} (hθ : ContinuousOn θ Sᶜ)
    (hθf : ∀ x ∉ S, Circle.exp (θ x) = f x) {e : B × Ioo (-1 : ℝ) 1 → X} (he : IsOpenEmbedding e)
    (h0 : ∀ p, e p ∈ S ↔ (p.2 : ℝ) = 0) (hband : S \ T ⊆ range e) (hΩ : IsOpen Ω)
    (hΩS : Disjoint Ω S) (hΩc : IsOpen ((S ∪ T)ᶜ \ Ω))
    (hside : ∀ p, e p ∈ S \ T → ∀ᶠ q in 𝓝 p, (q.2 : ℝ) ≠ 0 → (e q ∈ Ω ↔ 0 < (q.2 : ℝ))) :
    ∃ θ' : X → ℝ, ContinuousOn θ' Tᶜ ∧ ∀ x ∉ T, Circle.exp (θ' x) = f x := by
  classical
  obtain ⟨η, c, hc, hη, hminus, hplus⟩ := exists_lift_band f hθ hθf he.continuous h0
  let θ' : X → ℝ := fun x =>
    if x ∈ S then extend e η θ x else if x ∈ Ω then θ x + c else θ x
  have hband' : ∀ p, e p ∈ S \ T → θ' =ᶠ[𝓝 (e p)] extend e η θ := fun p hp => by
    have hp0 : |(p.2 : ℝ)| < 1 / 2 := by rw [(h0 p).1 hp.1]; norm_num
    rw [← he.map_nhds_eq]
    refine eventually_map.2 ?_
    filter_upwards [hside p hp, (isOpen_lt (f := fun q : B × Ioo (-1 : ℝ) 1 => |(q.2 : ℝ)|)
      (g := fun _ => (1 : ℝ) / 2) (by fun_prop) continuous_const).mem_nhds hp0] with q hq hq'
    rw [he.injective.extend_apply]
    rw [abs_lt] at hq'
    rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
    · simp [θ', h0, hq h.ne, h.ne, h.not_gt, hminus q hq'.1 h]
    · simp [θ', h0, h, he.injective.extend_apply]
    · simp [θ', h0, hq h.ne', h.ne', h, hplus q h hq'.2]
  refine ⟨θ', fun x hxT => (?_ : ContinuousAt θ' x).continuousWithinAt, fun x hxT => ?_⟩
  · by_cases hxS : x ∈ S
    · obtain ⟨p, rfl⟩ := hband ⟨hxS, hxT⟩
      have hp : |(p.2 : ℝ)| < 1 / 2 := by rw [(h0 p).1 hxS]; norm_num
      refine (ContinuousAt.congr ?_ (hband' p ⟨hxS, hxT⟩).symm)
      rw [← he.continuousAt_iff, extend_comp he.injective]
      exact (hη p hp).1
    have hθx : ContinuousAt θ x := hθ.continuousAt (hS.isOpen_compl.mem_nhds hxS)
    by_cases hxΩ : x ∈ Ω
    · refine (hθx.add (continuousAt_const (y := c))).congr ?_
      filter_upwards [hΩ.mem_nhds hxΩ] with y hy
      simp [θ', disjoint_left.1 hΩS hy, hy]
    · refine hθx.congr ?_
      filter_upwards [hΩc.mem_nhds ⟨by simp [hxS, show x ∉ T from hxT], hxΩ⟩] with y hy
      simp [θ', show y ∉ S from fun h => hy.1 (.inl h), hy.2]
  · by_cases hxS : x ∈ S
    · obtain ⟨p, rfl⟩ := hband ⟨hxS, hxT⟩
      have hp : |(p.2 : ℝ)| < 1 / 2 := by rw [(h0 p).1 hxS]; norm_num
      rw [(hband' p ⟨hxS, hxT⟩).self_of_nhds, he.injective.extend_apply, (hη p hp).2]
    · by_cases hxΩ : x ∈ Ω <;> simp [θ', hxS, hxΩ, Circle.exp_add, hc, hθf x hxS]

/-- If the part of `S` outside `T` is a connected band with a slab `Ω` of the complement of both
sets on one side, a map to the circle with a lift off `S` has one off `T`. -/
theorem exists_lift_compl_of_slab (f : C(X, Circle)) {S T Ω : Set X} (hS : IsClosed S)
    {θ : X → ℝ} (hθ : ContinuousOn θ Sᶜ)
    (hθf : ∀ x ∉ S, Circle.exp (θ x) = f x) {e : B × Ioo (-1 : ℝ) 1 → X} (he : IsOpenEmbedding e)
    (h0 : ∀ p, e p ∈ S ↔ (p.2 : ℝ) = 0) (hband : S \ T ⊆ range e) (hΩ : IsOpen Ω)
    (hΩS : Disjoint Ω S) (hΩc : IsOpen ((S ∪ T)ᶜ \ Ω))
    (hside : ∀ p, (p.2 : ℝ) ≠ 0 → (e p ∈ Ω ↔ 0 < (p.2 : ℝ))) :
    ∃ θ' : X → ℝ, ContinuousOn θ' Tᶜ ∧ ∀ x ∉ T, Circle.exp (θ' x) = f x :=
  exists_lift_compl_of_germ f hS hθ hθf he h0 hband hΩ hΩS hΩc
    fun _ _ => Eventually.of_forall hside

end NormalSurfaces.Haken.Hierarchy

end
