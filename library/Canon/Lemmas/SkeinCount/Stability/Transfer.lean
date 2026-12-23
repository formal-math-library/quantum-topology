/-
Chain hits and linking numbers of the curves near a given one.
-/
import Canon.Lemmas.SkeinCount.ChainNumber
import Canon.Lemmas.SkeinCount.Stability.Hits
import Canon.Lemmas.SkeinCount.WeightedScheme

/-!
# Chain hits in a space of curves

A reparametrisation carries the chain hits off an open set of a nearby curve to those of a map
near the given one in the first derivatives, so their count is locally constant.  For a curve
without nodes the open set may be empty, and the linking number is locally constant.

## Main results

* `SkeinsOnBranes.HasCurveTopology.eventually_chainHits_eq`: the count off `O` is locally constant.
* `SkeinsOnBranes.HasCurveTopology.eventually_chainNumber_eq`: so is the linking number.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function Manifold Module AlgebraicTopology

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {A' : Type*} [TopologicalSpace A'] [ChartedSpace HA A'] [IsManifold IA 1 A']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {oA : Orientation IA A} {oA' : Orientation IA A'} {oB : Orientation IB B}
  {oN : Orientation IN N}

omit [FiniteDimensional ℝ EN] in
/-- A reparametrisation preserving orientation keeps the sign of a crossing. -/
theorem intersectionSign_comp_of_preservesAt {ψ : A → A'} {f : A' → N} {g : B → N} {a : A} {b : B}
    (hψ : MDifferentiableAt IA IA ψ a) (hf : MDifferentiableAt IA IN f (ψ a))
    (hp : oA.PreservesAt oA' ψ a) :
    intersectionSign oA oB oN (f ∘ ψ) g a b = intersectionSign oA' oB oN f g (ψ a) b := by
  classical
  obtain ⟨T, hT, hor⟩ := hp
  by_cases he : f (ψ a) = g b
  swap
  · rw [intersectionSign_of_ne (f := f ∘ ψ) he, intersectionSign_of_ne he]
  let TA : EA ≃ₗ[ℝ] EA := T
  have hcomm : ∀ w, sumDeriv IA IB IN (f ∘ ψ) g a b w =
      sumDeriv IA IB IN f g (ψ a) b (TA w.1, w.2) := fun w => by
    change (show EN from mfderiv IA IN (f ∘ ψ) a w.1) + (show EN from mfderiv IB IN g b w.2) =
      (show EN from mfderiv IA IN f (ψ a) (T w.1)) + (show EN from mfderiv IB IN g b w.2)
    rw [mfderiv_comp a hf hψ]
    exact congrArg (fun z => (show EN from mfderiv IA IN f (ψ a) z) +
      (show EN from mfderiv IB IN g b w.2)) (hT w.1).symm
  have hsum : ⇑(sumDeriv IA IB IN (f ∘ ψ) g a b) =
      sumDeriv IA IB IN f g (ψ a) b ∘ TA.prodCongr (LinearEquiv.refl ℝ EB) := funext hcomm
  by_cases hb : Bijective (sumDeriv IA IB IN f g (ψ a) b)
  swap
  · rw [intersectionSign_of_not_bijective hb, intersectionSign_of_not_bijective]
    rw [hsum]
    exact fun hc => hb ((Bijective.of_comp_iff _ (LinearEquiv.bijective _)).1 hc)
  have h1 := (intersectionSign_eq_of_frames (oA := oA) (oB := oB) (oN := oN) (f := f ∘ ψ) he hb
    TA (LinearEquiv.refl ℝ EB) (LinearEquiv.refl ℝ EN) hcomm).2
  have h2 := (intersectionSign_eq_of_frames (oA := oA') (oB := oB) (oN := oN) (f := f) he hb
    (LinearEquiv.refl ℝ EA) (LinearEquiv.refl ℝ EB) (LinearEquiv.refl ℝ EN) fun w => rfl).2
  rw [h1, h2]
  refine if_congr (iff_of_eq (congrArg₂ Eq (congrArg _ (congrArg₂
    (fun (o : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)))
      (o' : _root_.Orientation ℝ EB (Fin (finrank ℝ EB))) => o.prod o') ?_ rfl)) rfl)) rfl rfl
  simp only [_root_.Orientation.map_refl]
  exact (Orientation.reindex_finCongr_self TA.finrank_eq _).symm.trans hor

end Manifold

namespace SkeinsOnBranes

section C1Filter

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [LocallyCompactSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ F' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
  [IsManifold J 1 Z] {u : Y → Z} {R : Set Y}

omit [LocallyCompactSpace F] in
/-- Maps close in the first derivatives take a compact set into a given open set. -/
theorem eventually_mapsTo_c1Filter {K : Set Y} (hK : IsCompact K) (hKR : K ⊆ R) {O : Set Z}
    (hO : IsOpen O) (h : MapsTo u K O) : ∀ᶠ f in c1Filter I J u R, MapsTo f K O := by
  filter_upwards [eventually_c1Filter_tangentMap_mem (J := J) (u := u)
    (hK.image (Bundle.Trivialization.continuous_zeroSection ℝ : Continuous fun y =>
      (⟨y, 0⟩ : TangentBundle I Y))) (by rintro _ ⟨y, hy, rfl⟩; exact hKR hy)
    (isOpen_univ.prod (hO.preimage (FiberBundle.continuous_proj F' (TangentSpace J))))
    (by rintro _ ⟨y, hy, rfl⟩; exact ⟨trivial, h hy⟩)] with f hf y hy
  exact (hf _ ⟨y, hy, rfl⟩).2

omit [LocallyCompactSpace F] in
/-- Maps close in the first derivatives over a closed region are close there. -/
theorem tendsto_apply_c1Filter [LocallyCompactSpace Y] (hu : Continuous u) (hR : IsClosed R)
    {q : Y} :
    Tendsto (fun p : (Y → Z) × Y => p.1 p.2) (c1Filter I J u R ×ˢ 𝓝[R] q) (𝓝 (u q)) := by
  intro O hO
  obtain ⟨O', hO', hO'o, hqO⟩ := mem_nhds_iff.1 hO
  obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds ((hO'o.preimage hu).mem_nhds hqO)
  refine mem_map.2 ?_
  filter_upwards [(eventually_mapsTo_c1Filter (hKc.inter_right hR) inter_subset_right hO'o
    fun p hp => hKO hp.1).prod_mk (show ∀ᶠ p in 𝓝[R] q, p ∈ K ∩ R from
      inter_mem (mem_nhdsWithin_of_mem_nhds hK) self_mem_nhdsWithin)] with p hp
  exact hO' (hp.1 hp.2)

/-- Differentiable maps close in the first derivatives over a region tend to the map with their
tangent maps at its interior points. -/
theorem tendstoC1At_c1Filter (hu : ContMDiff I J 1 u) {q : Y} (hq : q ∈ interior R) :
    TendstoC1At I J (c1Filter I J u R ⊓ 𝓟 {f | ∀ p ∈ R, MDifferentiableAt I J f p}) id u q := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace (ModelProd H F) := inferInstanceAs (LocallyCompactSpace (H × F))
  have : LocallyCompactSpace (TangentBundle I Y) :=
    ChartedSpace.locallyCompactSpace (ModelProd H F) (TangentBundle I Y)
  refine ⟨⟨R, mem_interior_iff_mem_nhds.1 hq, mem_inf_of_right (mem_principal_self _)⟩,
    fun v hv O hO => ?_⟩
  obtain ⟨O', hO', hO'o, hvO⟩ := mem_nhds_iff.1 hO
  have hA : IsOpen (tangentMap I J u ⁻¹' O' ∩ Bundle.TotalSpace.proj ⁻¹' interior R) :=
    (hO'o.preimage (hu.continuous_tangentMap le_rfl)).inter
      (isOpen_interior.preimage (FiberBundle.continuous_proj F _))
  obtain ⟨K, hK, hKA, hKc⟩ := local_compact_nhds (hA.mem_nhds ⟨hvO, show v.proj ∈ _ by rwa [hv]⟩)
  have hev := eventually_c1Filter_tangentMap_mem (J := J) (u := u) (R := R) hKc
    (fun w hw => interior_subset (s := R) (hKA hw).2) (N := univ ×ˢ O') (isOpen_univ.prod hO'o)
    fun w hw => ⟨trivial, (hKA hw).1⟩
  refine mem_map.2 ?_
  filter_upwards [(hev.filter_mono inf_le_left).prod_mk
    (show ∀ᶠ w in 𝓝 v, w ∈ K from hK)] with p hp
  exact hO' (hp.1 p.2 hp.2).2

end C1Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace NodalMap

variable (u v : NodalMap E X) (B : BraneFamily σ IM M)

/-- A reparametrisation over a part containing every point sent off `O` keeps the hits off `O`. -/
theorem chainHits_comp {ψ : u.carrier → v.carrier} {V R : Set u.carrier} {O : Set X} {s : ℝ}
    (hV : IsOpen V) (hψ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ V) (hinj : InjOn ψ V)
    (hp : ∀ p ∈ V, u.orientation.PreservesAt v.orientation ψ p ∧
      (p ∈ (𝓡∂ 2).boundary u.carrier ↔ ψ p ∈ (𝓡∂ 2).boundary v.carrier))
    (hRV : R ⊆ V) (hcov : ∀ y, v.toFun y ∉ O → y ∈ ψ '' R) :
    chainHits v B v.toFun s univ O = chainHits u B (v.toFun ∘ ψ) s R O := by
  have hint : ∀ p ∈ V, p ∈ (𝓡∂ 2).interior u.carrier ↔ ψ p ∈ (𝓡∂ 2).interior v.carrier :=
    fun p hpV => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) p).trans
      ((not_congr (hp p hpV).2).trans
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) (ψ p)).symm)
  refine (finsum_mem_eq_of_bijOn (fun x : u.carrier × B.Chain => (ψ x.1, x.2)) ⟨?_, ?_, ?_⟩
    fun x hx => ?_).symm
  · rintro ⟨p, w⟩ ⟨hi, hR, hO⟩
    exact ⟨(hint p (hRV hR)).1 hi, trivial, hO⟩
  · rintro ⟨p, w⟩ hx ⟨q, w'⟩ hy h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (hinj (hRV hx.2.1) (hRV hy.2.1) h1) h2
  · rintro ⟨y, w⟩ ⟨hi, -, hO⟩
    obtain ⟨p, hpR, rfl⟩ := hcov y hO
    exact ⟨(p, w), ⟨(hint p (hRV hpR)).2 hi, hpR, hO⟩, rfl⟩
  · have hxV : x.1 ∈ V := hRV hx.2.1
    rw [intersectionSign_comp_of_preservesAt
      (((hψ x.1 hxV).contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp))
      ((v.contMDiff_toFun _).mdifferentiableAt (by simp)) (hp x.1 hxV).1]

/-- The count over a region containing every point sent off `O` is the full count. -/
theorem chainHits_eq_univ {R : Set u.carrier} {O : Set X} {s : ℝ}
    (hR : ∀ p, u.toFun p ∉ O → p ∈ R) :
    chainHits u B u.toFun s R O = chainHits u B u.toFun s univ O := by
  have : {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧ x.1 ∈ R ∧ u.toFun x.1 ∉ O} =
      {x | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧ x.1 ∈ univ ∧ u.toFun x.1 ∉ O} :=
    Set.ext fun x => ⟨fun h => ⟨h.1, trivial, h.2.2⟩, fun h => ⟨h.1, hR _ h.2.2, h.2.2⟩⟩
  unfold chainHits
  rw [this]

/-- The linking number is the count of all hits. -/
theorem chainNumber_eq_chainHits (s : ℝ) :
    u.chainNumber B s = chainHits u B u.toFun s univ ∅ := by
  classical
  unfold chainNumber chainHits
  refine finsum_congr fun x => ?_
  rw [finsum_eq_if]
  exact if_congr ⟨fun h => ⟨h, trivial, fun hc => hc⟩, fun h => h.1⟩ rfl rfl

end NodalMap

variable {Ω : Type*} [TopologicalSpace Ω] {curve : Ω → NodalMap E X} {B : BraneFamily σ IM M}
  {s₀ : ℝ} {c₀ : Ω} {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **The chain hits off an open set are locally constant.**  Let `c₀` be transverse outside `Z`,
let the open `O` contain the image of `Z` and the closure of an open `U` around the nodes, and
let no interior hit lie on its frontier.  Then the curves near `c₀` with boundary on the nearby
Lagrangians have the count of `c₀` off `O`. -/
theorem HasCurveTopology.eventually_chainHits_eq [T2Space X] (h : HasCurveTopology curve)
    (hdim : finrank ℝ E = 6) {Z : Set (curve c₀).carrier}
    (htr : (curve c₀).IsTransverseOff B s₀ Z)
    (hhol : (curve c₀).IsHolomorphicOn J ((𝓡∂ 2).boundary _))
    (hJt : (σ s₀).IsTamed J) (hJc : B.IsCompatible s₀ J) {U O : Set X} (hU : IsOpen U)
    (hnodes : ∀ p q, s(p, q) ∈ (curve c₀).nodes → (curve c₀).toFun p ∈ U)
    (hO : IsOpen O) (hUO : closure U ⊆ O) (hZ : ∀ p ∈ Z, (curve c₀).toFun p ∈ O)
    (hfr : ∀ p ∈ (𝓡∂ 2).interior (curve c₀).carrier, ∀ w,
      (curve c₀).toFun p = B.chainMap s₀ w → (curve c₀).toFun p ∉ frontier O) :
    ∀ᶠ x : ℝ × Ω in 𝓝 (s₀, c₀),
      MapsTo (curve x.2).toFun ((𝓡∂ 2).boundary (curve x.2).carrier) (range (B.map x.1)) →
        (curve x.2).chainHits B (curve x.2).toFun x.1 univ O =
          (curve c₀).chainHits B (curve c₀).toFun s₀ univ O := by
  set u := curve c₀ with hu
  set R := u.toFun ⁻¹' Uᶜ with hR
  have hcont := u.contMDiff_toFun.continuous
  have hRc : IsCompact R := (hU.isClosed_compl.preimage hcont).isCompact
  have hRO : u.toFun ⁻¹' Oᶜ ⊆ interior R := fun p hp =>
    interior_maximal (show u.toFun ⁻¹' (closure U)ᶜ ⊆ R from fun q hq hqU =>
      hq (subset_closure hqU)) (isClosed_closure.isOpen_compl.preimage hcont) fun hc => hp (hUO hc)
  let good : Set (ℝ × (u.carrier → X)) := {x |
    (∀ p ∈ R, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) x.2 p) ∧
      MapsTo x.2 ((𝓡∂ 2).boundary u.carrier ∩ R) (range (B.map x.1))}
  set l := (𝓝 s₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u.toFun R) ⊓ 𝓟 good with hl
  have hsnd : Tendsto (fun x : ℝ × (u.carrier → X) => x.2) l
      (c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u.toFun R ⊓
        𝓟 {f | ∀ p ∈ R, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) f p}) :=
    tendsto_inf.2 ⟨tendsto_snd.mono_left inf_le_left,
      tendsto_principal.2 ((eventually_inf_principal.2 (Eventually.of_forall fun x hx => hx.1)))⟩
  have hstab := NodalMap.eventually_chainHits_eq u B (l := l) (s := fun x => x.1)
    (h := fun x => x.2) hdim ((tendsto_fst.mono_left inf_le_left)) htr hhol hJt hJc hZ hRc hO hRO
    hfr
    (fun q hq => (tendsto_apply_c1Filter hcont (hU.isClosed_compl.preimage hcont)).comp
      ((tendsto_snd.mono_left inf_le_left).prodMap tendsto_id))
    (fun q hq => (tendstoC1At_c1Filter (u.contMDiff_toFun.of_le (by simp)) hq).comp_tendsto hsnd)
    (eventually_inf_principal.2 (Eventually.of_forall fun x hx => hx.2))
  obtain ⟨ps, hps, pf, hpf, hP⟩ := eventually_prod_iff.1 (eventually_inf_principal.1 hstab)
  have hrep := h.eventually_exists_reparam_mapsTo c₀ hU hnodes
    (K := u.toFun ⁻¹' closure U) ((isClosed_closure.preimage hcont).isCompact) hO
    (fun p hp => hUO hp) hpf
  rw [nhds_prod_eq]
  filter_upwards [hps.prod_mk hrep] with x ⟨hxs, _, V, ψ, hV, hsub, hψ, hinj, hp, hPf, hK, hrest⟩
    hmap
  have hcov : ∀ y, (curve x.2).toFun y ∉ O → y ∈ ψ '' R := fun y hy => by
    by_cases hyV : y ∈ ψ '' V
    · obtain ⟨p, hpV, rfl⟩ := hyV
      by_cases hpR : p ∈ R
      · exact ⟨p, hpR, rfl⟩
      · exact absurd (hK ⟨subset_closure (not_not.1 hpR), hpV⟩) hy
    · exact absurd (hUO (subset_closure (hrest ⟨y, hyV, rfl⟩))) hy
  rw [NodalMap.chainHits_comp u (curve x.2) B hV hψ hinj hp hsub hcov,
    ← NodalMap.chainHits_eq_univ u B (R := R) fun p hp hpU => hp (hUO (subset_closure hpU))]
  refine hP hxs hPf ⟨fun p hpR => ?_, fun p hp' => hmap ((hp p (hsub hp'.2)).2.1 hp'.1)⟩
  exact (((curve x.2).contMDiff_toFun _).comp p
    ((hψ p (hsub hpR)).contMDiffAt (hV.mem_nhds (hsub hpR)))).mdifferentiableAt (by simp)

/-- **The linking number is locally constant** at a transverse curve without nodes, among the
curves with boundary on the nearby Lagrangians. -/
theorem HasCurveTopology.eventually_chainNumber_eq [T2Space X] (h : HasCurveTopology curve)
    (hdim : finrank ℝ E = 6) (hn : (curve c₀).nodes = ∅)
    (htr : (curve c₀).IsTransverse B s₀) (hhol : (curve c₀).IsHolomorphicOn J ((𝓡∂ 2).boundary _))
    (hJt : (σ s₀).IsTamed J) (hJc : B.IsCompatible s₀ J) :
    ∀ᶠ x : ℝ × Ω in 𝓝 (s₀, c₀),
      MapsTo (curve x.2).toFun ((𝓡∂ 2).boundary (curve x.2).carrier) (range (B.map x.1)) →
        (curve x.2).chainNumber B x.1 = (curve c₀).chainNumber B s₀ := by
  filter_upwards [h.eventually_chainHits_eq hdim htr hhol hJt hJc (U := ∅) (O := ∅) isOpen_empty
    (fun p q hpq => absurd hpq (by simp [hn])) isOpen_empty (by simp) (fun p hp => hp.elim)
    (fun p _ w _ => by simp)] with x hx hmap
  rw [NodalMap.chainNumber_eq_chainHits, NodalMap.chainNumber_eq_chainHits, hx hmap]

/-- The curves of a scheme near an embedded transverse one have its linking number. -/
theorem WeightedScheme.eventually_chainNumber [T2Space X] (S : WeightedScheme B)
    (hdim : finrank ℝ E = 6) {l₀ : S.Param} {c₀ : S.Point} (hc : c₀ ∈ S.moduli l₀)
    (he : (S.curve c₀).IsEmbedded) (htr : (S.curve c₀).IsTransverse B (S.time l₀)) :
    ∀ᶠ x : ℝ × S.Point in 𝓝 (S.time l₀, c₀),
      MapsTo (S.curve x.2).toFun ((𝓡∂ 2).boundary (S.curve x.2).carrier) (range (B.map x.1)) →
        (S.curve x.2).chainNumber B x.1 = (S.curve c₀).chainNumber B (S.time l₀) :=
  S.hasCurveTopology.eventually_chainNumber_eq hdim he.1 htr
    (S.isHolomorphicAlongBoundary l₀ c₀ hc) (S.isTamed l₀) (S.isCompatible l₀)

end SkeinsOnBranes
