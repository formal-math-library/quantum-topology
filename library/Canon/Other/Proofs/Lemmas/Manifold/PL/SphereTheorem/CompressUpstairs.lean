import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelEuler
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.CompressLift
import Canon.Other.Proofs.Lemmas.Topology.CoveringLocallyCompact
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.Lemmas.Topology.SeparatingComponent

/-!
# The compressed surface and its lift

Let the exterior of the band of a separating surface be cut along a disc on one side, and let a
function with a collar level of the exposed boundary be given. The lift of the band goes on over
what is removed and over the collar, and some component of the level there is a separating lift of
a new surface.
-/

open Set Topology Filter
open scoped Manifold

namespace Canon.SphereTheorem

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsPLManifold (𝓡∂ 3) M]
variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : X → M} {K : Geometry.SimplicialComplex ℝ E} {ρ : E → M} {P : E → ℝ}
  {S : Set E} {h : X → ℝ} {η : ℝ}

/-- **Compression upstairs.** Of the levels in a collar of what a cut along a disc exposes on one
side of a separating surface, one is again a separating surface. -/
theorem IsSeparatingSurface.exists_of_exterior_cut [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hS : IsSeparatingSurface p K ρ P S h) (hp : IsCoveringMap p)
    (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) {δ ε : ℝ} (hε : |ε| = 1) (hδ : 0 < δ)
    (hδη : δ < η / 2) {L : Geometry.SimplicialComplex ℝ F} {ρ' : F → M} (hL : L.faces.Finite)
    (hρ' : IsPLMapOn (𝓡∂ 3) ρ' L.space) (hρi : InjOn ρ' L.space)
    (hLo : IsOpen (ρ' '' (L.space \ plBoundary 3 L.space)))
    (hLi : ρ' '' L.space ⊆ (𝓡∂ 3).interior M)
    (hLd : Disjoint (ρ' '' L.space) (ρ '' {y | y ∈ levelBand K P η S ∧ |vertexMap K P y| < δ}))
    (hLb : ρ '' {y | y ∈ levelBand K P η S ∧ δ ≤ |vertexMap K P y| ∧ |vertexMap K P y| ≤ η / 2} ⊆
      ρ' '' L.space)
    (hlev : ∀ t, |t| = δ →
      L.space ∩ ρ' ⁻¹' (ρ '' {y | y ∈ levelBand K P η S ∧ vertexMap K P y = t}) ⊆
        plBoundary 3 L.space)
    {B₀ Q : Set F} (hB₀ : B₀ =
      L.space ∩ ρ' ⁻¹' (ρ '' {y | y ∈ levelBand K P η S ∧ vertexMap K P y = ε * δ}))
    {j : (Fin 2 → ℝ) → F} {H : ℝ × F → F} (hj : IsPLDiscIn L.space B₀ j) (hQ : IsCompact Q)
    (hjQ : j '' plBall 2 ⊆ Q) (hQb : Q ∩ plBoundary 3 L.space ⊆ B₀)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ Q))
    (hHQ : ∀ x ∈ Q, H (0, x) = x ∧ H (1, x) ∈ j '' plBall 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, H (t, x) ∈ Q ∧ (x ∈ B₀ → H (t, x) ∈ B₀))
    {K₁ : Geometry.SimplicialComplex ℝ F} {P₁ : F → ℝ} {π : F → F} (hK₁ : K₁.faces.Finite)
    (hK₁m : IsPLManifoldSet 3 K₁.space) (hK₁Q : K₁.space ∪ Q = L.space)
    (hK₁i : K₁.space \ plBoundary 3 K₁.space = L.space \ (plBoundary 3 L.space ∪ Q))
    (hP₁ : ∀ v, P₁ v ≠ 0)
    (hB : ∀ b ∈ K₁.space ∩ (B₀ ∪ Q), vertexMap K₁ P₁ b = -(1 / 2))
    (hN : {y | y ∈ K₁.space ∧ vertexMap K₁ P₁ y ≤ 1 / 4} ∩ plBoundary 3 K₁.space =
      K₁.space ∩ (B₀ ∪ Q))
    (hπ : ContinuousOn π {y | y ∈ K₁.space ∧ vertexMap K₁ P₁ y ≤ 1 / 4})
    (hπB : MapsTo π {y | y ∈ K₁.space ∧ vertexMap K₁ P₁ y ≤ 1 / 4} (K₁.space ∩ (B₀ ∪ Q)))
    (hπid : EqOn π id (K₁.space ∩ (B₀ ∪ Q)))
    (hπseg : ∀ y ∈ {y | y ∈ K₁.space ∧ vertexMap K₁ P₁ y ≤ 1 / 4},
      segment ℝ (π y) y ⊆ {y | y ∈ K₁.space ∧ vertexMap K₁ P₁ y ≤ 1 / 4})
    {n : ℤ} (hcomp : ∀ b ∈ K₁.space ∩ (B₀ ∪ Q),
      let B' := connectedComponentIn (K₁.space ∩ (B₀ ∪ Q)) b
      (∃ U, IsOpen U ∧ B' = U ∩ (K₁.space ∩ (B₀ ∪ Q))) ∧
        _root_.IsConnected {y | y ∈ K₁.space ∧ vertexMap K₁ P₁ y = 0 ∧ π y ∈ B'} ∧
        n < crossingSum hK₁ {y | y ∈ K₁.space ∧ vertexMap K₁ P₁ y = 0 ∧ π y ∈ B'}) :
    ∃ (S' : Set F) (h' : X → ℝ),
      IsSeparatingSurface p K₁ ρ' P₁ S' h' ∧ n < crossingSum hK₁ S' := by
  classical
  have : T2Space X := t2Space_of_isCoveringMap hp
  have : LocallyCompactSpace (EuclideanHalfSpace 3) := (𝓡∂ 3).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  have : LocallyCompactSpace X := locallyCompactSpace_of_isCoveringMap hp
  have hε0 : ε ≠ 0 := fun e ↦ by simp [e] at hε
  have hη : 0 < η := by linarith
  have hεδ : |ε * δ| = δ := by rw [abs_mul, hε, one_mul, abs_of_pos hδ]
  set k := vertexMap K P with hk
  set k₁ := vertexMap K₁ P₁ with hk₁
  set N := {y | y ∈ K₁.space ∧ k₁ y ≤ 1 / 4} with hNdef
  set B := K₁.space ∩ (B₀ ∪ Q) with hBdef
  set W := levelBand K P η S
  set R₁ := ρ '' {x | x ∈ W ∧ |k x| ≤ δ} with hR₁
  have hLc : IsCompact L.space := hL.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hK₁c : IsCompact K₁.space := hK₁.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hk₁c : ContinuousOn k₁ K₁.space := (isPiecewiseAffineOn_vertexMap hK₁ P₁).1
  have hK₁L : K₁.space ⊆ L.space := hK₁Q ▸ subset_union_left
  have hQL : Q ⊆ L.space := hK₁Q ▸ subset_union_right
  have hNK : N ⊆ K₁.space := fun y hy ↦ hy.1
  have hNL : N ⊆ L.space := hNK.trans hK₁L
  have hNc : IsCompact N := hK₁c.of_isClosed_subset
    (hk₁c.preimage_isClosed_of_isClosed hK₁c.isClosed isClosed_Iic) hNK
  have hBN : B ⊆ N := fun y hy ↦ ⟨hy.1, by rw [hB y hy]; norm_num⟩
  have hlev0 : ∀ y ∈ S, y ∈ K.space ∧ k y = 0 := fun y hy ↦ hS.mem_level hy
  have hslab : ∀ {r}, r < η → IsCompact (ρ '' {x | x ∈ W ∧ |k x| ≤ r}) := fun {r} hr ↦ by
    refine IsCompact.image_of_continuousOn ?_ (hS.isPLMapOn.1.mono fun x hx ↦ hx.1.1)
    convert (isCompact_levelBand hP hS.finite hS.isCompact hlev0 hr).1 using 1
    ext x
    exact ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.1.trans_lt hr, h.2.2⟩, h.2.1⟩⟩
  have hR₁c : IsClosed R₁ := (hslab (by linarith)).isClosed
  have hB₀c : IsCompact B₀ := by
    rw [hB₀]
    refine hLc.of_isClosed_subset (hρ'.1.preimage_isClosed_of_isClosed hLc.isClosed ?_)
      inter_subset_left
    have hYc : IsCompact {x | x ∈ W ∧ |k x| ≤ δ} := by
      convert (isCompact_levelBand hP hS.finite hS.isCompact hlev0 (r := δ) (by linarith)).1 using 1
      ext x
      exact ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2.2⟩,
        fun h ↦ ⟨⟨h.1, h.2.1.trans_lt (by linarith), h.2.2⟩, h.2.1⟩⟩
    refine (IsCompact.image_of_continuousOn (hYc.of_isClosed_subset
      (((isPiecewiseAffineOn_vertexMap hS.finite P).1.mono fun x hx ↦ hx.1.1
        ).preimage_isClosed_of_isClosed hYc.isClosed (isClosed_singleton (x := ε * δ)))
      inter_subset_left) (hS.isPLMapOn.1.mono fun x hx ↦ hx.1.1.1)).isClosed |> Eq.mpr ?_
    congr 1
    refine congrArg (ρ '' ·) (Set.ext fun x ↦
      ⟨fun hx ↦ ⟨⟨hx.1, ?_⟩, hx.2⟩, fun hx ↦ ⟨hx.1.1, hx.2⟩⟩)
    show |k x| ≤ δ
    rw [show k x = ε * δ from hx.2, hεδ]
  have hBc : IsCompact B := hK₁c.inter_right (hB₀c.union hQ).isClosed
  -- the points of the exterior in the closed band
  have hnoS : ∀ z, p z ∈ ρ' '' L.space → h z ≠ 0 := by
    intro z hz h0
    obtain ⟨x, hxS, hxz⟩ := hS.image_zero.subset (mem_image_of_mem p h0)
    refine disjoint_left.1 hLd hz (hxz ▸ mem_image_of_mem ρ ⟨⟨(hlev0 x hxS).1, ?_, ?_⟩, ?_⟩)
    · show |k x| < η
      rw [(hlev0 x hxS).2, abs_zero]; exact hη
    · rwa [show (0 : ℝ) = vertexMap K P x from (hlev0 x hxS).2.symm, levelFlow_self]
    · show |k x| < δ
      rwa [(hlev0 x hxS).2, abs_zero]
  have hband : ∀ y ∈ L.space, ∀ x, x ∈ W → |k x| ≤ δ → ρ x = ρ' y → |k x| = δ ∧
      y ∈ plBoundary 3 L.space := by
    intro y hy x hx hxδ hxy
    have he : |k x| = δ := hxδ.antisymm (not_lt.1 fun hlt ↦ disjoint_left.1 hLd
      (mem_image_of_mem ρ' hy) ⟨x, ⟨hx, hlt⟩, hxy⟩)
    exact ⟨he, hlev (k x) he ⟨hy, x, ⟨hx, rfl⟩, hxy⟩⟩
  have hQs : ∀ y ∈ Q, ρ' y ∈ R₁ → y ∈ B₀ := fun y hy ⟨x, hx, hxy⟩ ↦
    hQb ⟨hy, (hband y (hQL hy) x hx.1 hx.2 hxy).2⟩
  have hNbd : ∀ y ∈ N, y ∈ plBoundary 3 L.space → y ∈ B ∧ y ∈ B₀ := by
    intro y hy hyb
    have hyB : y ∈ B := hN.subset ⟨hy, by_contra fun hyb' ↦
      (hK₁i.subset ⟨hy.1, hyb'⟩).2 (.inl hyb)⟩
    exact ⟨hyB, hyB.2.elim id fun hyQ ↦ hQb ⟨hyQ, hyb⟩⟩
  have hNs : ∀ y ∈ N, ρ' y ∈ R₁ → y ∈ B ∧ y ∈ B₀ := fun y hy ⟨x, hx, hxy⟩ ↦
    hNbd y hy (hband y (hNL hy) x hx.1 hx.2 hxy).2
  have hQN : Q ∩ N ⊆ B := fun y hy ↦ ⟨hy.2.1, .inr hy.1⟩
  have hB₀b : B₀ ⊆ plBoundary 3 L.space := hB₀ ▸ hlev _ hεδ
  -- the lift
  obtain ⟨T₁, hT₁, hzT₁, hT₁o, hT₁s⟩ := hS.exists_slab_lift hp hP hδ.le (by linarith : δ < η)
  obtain ⟨T₂, hT₂, hT₂o, hcompat, hT₂s⟩ := hS.exists_cut_lift hp hε hδ hρ'.1 hρi hnoS hR₁c hT₁
    hT₁o hT₁s hB₀ hj.isPiecewiseAffineOn.1 hj.injOn hj.rim_subset
    (fun y hy ↦ hj.inter_plBoundary.subset ⟨hy.1, hB₀b hy.2⟩) hQ hQL hjQ hQs hH hHQ hNc hNL hBN
    hBc inter_subset_right hQN hNs hπ hπB hπid hπseg
  have hR₂c : IsClosed (ρ' '' (Q ∪ N)) :=
    ((hQ.union hNc).image_of_continuousOn (hρ'.1.mono (union_subset hQL hNL))).isClosed
  obtain ⟨O, hO, hTeq⟩ := exists_isOpen_union_inter (hR₁c.preimage hp.continuous)
    (hR₂c.preimage hp.continuous) hT₁o hT₂o hcompat
  set T := T₁ ∪ T₂ with hT
  have hTc : IsCompact T := hT₁.union hT₂
  set R := R₁ ∪ ρ' '' (Q ∪ N) with hR
  have hTR : ∀ z ∈ T, z ∈ O ∧ p z ∈ R := fun z hz ↦ ⟨(hTeq.subset hz).1, (hTeq.subset hz).2⟩
  have hT₂mem : ∀ z ∈ T, p z ∈ ρ' '' (Q ∪ N) → z ∈ T₂ := fun z hz hzp ↦
    hz.elim (fun h' ↦ (hcompat.subset ⟨h', hzp⟩).1) id
  -- the function on the base
  let inv := Function.invFunOn ρ' L.space
  have hinvc : ContinuousOn inv (ρ' '' L.space) := continuousOn_invFunOn hLc hρ'.1 hρi
  have hinv : ∀ y ∈ L.space, inv (ρ' y) = y := fun y hy ↦ hρi.leftInvOn_invFunOn hy
  let v : F → ℝ := fun y ↦ if y ∈ N then k₁ y else -(1 / 2)
  have hvQ : ∀ y ∈ Q, v y = -(1 / 2) := fun y hy ↦ by
    by_cases hyN : y ∈ N
    · simp only [v, if_pos hyN, hB y (hQN ⟨hy, hyN⟩)]
    · simp only [v, if_neg hyN]
  have hvc : ContinuousOn v (Q ∪ N) :=
    (continuousOn_const.congr hvQ).union_of_isClosed ((hk₁c.mono hNK).congr fun y hy ↦ if_pos hy)
      hQ.isClosed hNc.isClosed
  let u : M → ℝ := fun m ↦ if m ∈ ρ' '' (Q ∪ N) then v (inv m) else -(1 / 2)
  have huL : ∀ y ∈ Q ∪ N, u (ρ' y) = v y := fun y hy ↦ by
    simp only [u, if_pos (mem_image_of_mem ρ' hy)]
    rw [hinv y (union_subset hQL hNL hy)]
  have huR₁ : ∀ m ∈ R₁, u m = -(1 / 2) := by
    intro m hm
    by_cases hm' : m ∈ ρ' '' (Q ∪ N)
    · obtain ⟨y, hy, rfl⟩ := hm'
      rw [huL y hy]
      rcases hy with hy | hy
      · exact hvQ y hy
      · simp only [v, if_pos hy, hB y (hNs y hy hm).1]
    · exact if_neg hm'
  have huc : ContinuousOn u R := by
    refine (continuousOn_const.congr huR₁).union_of_isClosed ?_ hR₁c hR₂c
    refine (hvc.comp (hinvc.mono (image_mono (union_subset hQL hNL))) ?_).congr fun m hm ↦ if_pos hm
    rintro _ ⟨y, hy, rfl⟩
    rwa [hinv y (union_subset hQL hNL hy)]
  -- where the base is a neighbourhood
  have hint : ∀ m ∈ R, (∀ y ∈ N, ρ' y = m → k₁ y ≠ 1 / 4) →
      (∀ x ∈ W, ρ x = m → k x ≠ -(ε * δ)) → R ∈ 𝓝 m := by
    intro m hm hm₁ hm₂
    have key : ∀ y ∈ Q ∪ N, ρ' y = m → ∀ᶠ m' in 𝓝 m, m' ∈ ρ' '' L.space → m' ∈ R := by
      intro y hy hym
      have hyL : y ∈ L.space := union_subset hQL hNL hy
      have hnear : ∀ᶠ y' in 𝓝[L.space] y, y' ∈ Q ∪ N := by
        have hK : ∀ᶠ y' in 𝓝 y, y' ∈ K₁.space → k₁ y' ≤ 1 / 4 := by
          by_cases hyK : y ∈ K₁.space
          · have hlt : k₁ y < 1 / 4 := by
              rcases hy with hy | hy
              · rw [hB y ⟨hyK, .inr hy⟩]; norm_num
              · exact lt_of_le_of_ne hy.2 (hm₁ y hy hym)
            exact (eventually_nhdsWithin_iff.1 ((hk₁c y hyK).eventually_lt_const hlt)).mono
              fun y' h' hy' ↦ (h' hy').le
          · filter_upwards [hK₁c.isClosed.isOpen_compl.mem_nhds hyK] with y' hy' hy'K
            exact absurd hy'K hy'
        filter_upwards [mem_nhdsWithin_of_mem_nhds hK, self_mem_nhdsWithin] with y' hy' hy'L
        rcases hK₁Q.superset hy'L with h' | h'
        exacts [.inr ⟨h', hy' h'⟩, .inl h']
      have hc := hinvc (ρ' y) (mem_image_of_mem ρ' hyL)
      rw [ContinuousWithinAt, hinv y hyL] at hc
      have hc' : Tendsto inv (𝓝[ρ' '' L.space] ρ' y) (𝓝[L.space] y) :=
        tendsto_nhdsWithin_iff.2 ⟨hc, eventually_nhdsWithin_of_forall fun m' ⟨a, ha, e⟩ ↦
          e ▸ (hinv a ha).symm ▸ ha⟩
      have hev := eventually_nhdsWithin_iff.1 (hc'.eventually hnear)
      rw [hym] at hev
      filter_upwards [hev] with m' hm' hm'L
      obtain ⟨a, ha, rfl⟩ := hm'L
      exact .inr ⟨a, hinv a ha ▸ hm' ⟨a, ha, rfl⟩, rfl⟩
    by_cases hm' : m ∈ R₁
    · obtain ⟨x, ⟨hx, hxδ⟩, rfl⟩ := hm'
      obtain ⟨⟨U, hU, hWU⟩, hWb⟩ := hS.levelBand_spec hP
      obtain ⟨O₁, hO₁, hO₁eq⟩ := continuousOn_iff'.1
        (isPiecewiseAffineOn_vertexMap hS.finite P).1.abs (Iio (η / 2)) isOpen_Iio
      rcases hxδ.lt_or_eq with hlt | heq
      · obtain ⟨O₂, hO₂, hO₂eq⟩ := continuousOn_iff'.1
          (isPiecewiseAffineOn_vertexMap hS.finite P).1.abs (Iio δ) isOpen_Iio
        refine mem_of_superset ((hS.isOpen_image (O := O₂ ∩ W) ⟨O₂ ∩ U, hO₂.inter hU, by
          rw [show W = U ∩ K.space from hWU, inter_assoc]⟩
          (hWb.mono_left inter_subset_right)).mem_nhds
          ⟨x, ⟨(hO₂eq.subset ⟨hlt, hx.1⟩).1, hx⟩, rfl⟩) ?_
        rintro _ ⟨x', ⟨hx'O, hx'⟩, rfl⟩
        exact .inl ⟨x', ⟨hx', le_of_lt (hO₂eq.superset ⟨hx'O, hx'.1⟩).1⟩, rfl⟩
      · have hkx : k x = ε * δ := by
          rcases abs_eq_abs.1 (show |k x| = |ε * δ| by rw [heq, hεδ]) with e | e
          exacts [e, absurd e (hm₂ x hx rfl)]
        obtain ⟨y, hy, hyx⟩ := hLb ⟨x, ⟨hx, heq.ge, show |k x| ≤ η / 2 by rw [heq]; linarith⟩, rfl⟩
        have hyQN : y ∈ Q ∪ N := by
          rcases hK₁Q.superset hy with hyK | hyQ
          · exact .inr (hBN ⟨hyK, .inl (hB₀.superset ⟨hy, x, ⟨hx, hkx⟩, hyx.symm⟩)⟩)
          · exact .inl hyQ
        filter_upwards [key y hyQN hyx, (hS.isOpen_image (O := O₁ ∩ W) ⟨O₁ ∩ U, hO₁.inter hU, by
          rw [show W = U ∩ K.space from hWU, inter_assoc]⟩
          (hWb.mono_left inter_subset_right)).mem_nhds
          ⟨x, ⟨(hO₁eq.subset ⟨show |k x| < η / 2 by rw [heq]; exact hδη, hx.1⟩).1, hx⟩, rfl⟩]
          with m' hm'₁ hm'₂
        obtain ⟨x', ⟨hx'O, hx'⟩, rfl⟩ := hm'₂
        by_cases hx'δ : |k x'| ≤ δ
        · exact .inl ⟨x', ⟨hx', hx'δ⟩, rfl⟩
        · exact hm'₁ (hLb ⟨x', ⟨hx', (lt_of_not_ge hx'δ).le,
            le_of_lt (hO₁eq.superset ⟨hx'O, hx'.1⟩).1⟩, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := hm.resolve_left hm'
      have hyint : y ∈ L.space \ plBoundary 3 L.space := by
        refine ⟨union_subset hQL hNL hy, fun hyb ↦ hm' ?_⟩
        have hyB : y ∈ B₀ := hy.elim (fun h' ↦ hQb ⟨h', hyb⟩) fun h' ↦ (hNbd y h' hyb).2
        obtain ⟨x, hx, hxy⟩ := (hB₀.subset hyB).2
        exact ⟨x, ⟨hx.1, show |k x| ≤ δ by rw [show k x = _ from hx.2, hεδ]⟩, hxy⟩
      filter_upwards [key y hy rfl, hLo.mem_nhds (mem_image_of_mem ρ' hyint)] with m' h₁ h₂
      exact h₁ (image_mono sdiff_subset h₂)
  have hTint : ∀ z ∈ T, R ∈ 𝓝 (p z) → T ∈ 𝓝 z := fun z hz hzR ↦ by
    refine mem_of_superset (inter_mem (hO.mem_nhds (hTR z hz).1)
      (hp.continuous.continuousAt.preimage_mem_nhds hzR)) fun w hw ↦ hTeq.superset ⟨hw.1, ?_⟩
    exact hw.2
  have hhint : ∀ z, h z = 0 → z ∈ interior T := fun z hz ↦ by
    have hzT : z ∈ T := .inl (hzT₁ hz)
    refine mem_interior_iff_mem_nhds.2 (hTint z hzT (hint _ (hTR z hzT).2
      (fun y hy hyz ↦ absurd hz (hnoS z ⟨y, hNL hy, hyz⟩)) fun x hx hxz hkx ↦ ?_))
    obtain ⟨x', hx'S, hxz'⟩ := hS.image_zero.subset (mem_image_of_mem p hz)
    rw [hS.injOn hx.1 (hlev0 x' hx'S).1 (hxz.trans hxz'.symm), (hlev0 x' hx'S).2] at hkx
    have := hεδ
    rw [show ε * δ = 0 by linarith, abs_zero] at this
    linarith
  -- the new function
  set σ : X → ℝ := fun z ↦ if ε * h z < 0 then -(1 / 2) else 1 / 4 with hσ
  let h' : X → ℝ := fun z ↦ if z ∈ T then u (p z) else σ z
  have hh' : Continuous h' := by
    refine continuous_if (fun z hz ↦ ?_) ?_ ?_
    · rw [show {a | a ∈ T} = T from rfl, hTc.isClosed.frontier_eq] at hz
      obtain ⟨hzT, hzi⟩ := hz
      rw [mem_interior_iff_mem_nhds] at hzi
      have hnR : R ∉ 𝓝 (p z) := fun h'' ↦ hzi (hTint z hzT h'')
      by_cases hN4 : ∃ y ∈ N, ρ' y = p z ∧ k₁ y = 1 / 4
      · obtain ⟨y, hy, hyz, hy4⟩ := hN4
        rw [← hyz, huL y (.inr hy)]
        simp only [v, if_pos hy, hy4, hσ]
        rw [if_neg (hT₂s z (hT₂mem z hzT ⟨y, .inr hy, hyz⟩)).le.not_gt]
      · obtain ⟨x, hx, hxz, hkx⟩ : ∃ x ∈ W, ρ x = p z ∧ k x = -(ε * δ) := by
          by_contra! hno
          exact hnR (hint _ (hTR z hzT).2 (fun y hy hyz h4 ↦ hN4 ⟨y, hy, hyz, h4⟩) hno)
        have hxδ : |k x| ≤ δ := by rw [hkx, abs_neg, hεδ]
        have hzR₁ : p z ∈ R₁ := ⟨x, ⟨hx, hxδ⟩, hxz⟩
        have hzT₁' : z ∈ T₁ := hzT.elim id fun h'' ↦ (hcompat.superset ⟨h'', hzR₁⟩).1
        have hsgn : SignType.sign (h z) = SignType.sign (k x) := hT₁s z hzT₁' x ⟨hx, hxδ⟩ hxz
        have hneg : ε * h z < 0 := by
          rw [← sign_eq_neg_one_iff, sign_mul, hsgn, ← sign_mul, hkx, sign_eq_neg_one_iff]
          have : 0 < ε * ε := mul_self_pos.2 hε0
          nlinarith
        simp only [hσ, if_pos hneg]
        exact huR₁ _ hzR₁
    · rw [show {a | a ∈ T} = T from rfl, hTc.isClosed.closure_eq]
      exact huc.comp hp.continuous.continuousOn fun z hz ↦ (hTR z hz).2
    · rw [show {a | a ∉ T} = Tᶜ from rfl, closure_compl]
      intro z hz
      have hne : ε * h z ≠ 0 := mul_ne_zero hε0 fun h0 ↦ hz (hhint z h0)
      refine (continuousAt_const (y := σ z)).congr ?_ |>.continuousWithinAt
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · filter_upwards [((continuous_const.mul hS.continuous).tendsto z).eventually_lt_const hlt]
          with w hw
        simp only [hσ]
        rw [if_pos hlt, if_pos]
        exact hw
      · filter_upwards [((continuous_const.mul hS.continuous).tendsto z).eventually_const_lt hlt]
          with w hw
        simp only [hσ]
        rw [if_neg hlt.le.not_gt, if_neg]
        exact hw.le.not_gt
  -- its zeros
  have hzero : ∀ z, h' z = 0 → z ∈ T ∧ ∃ y ∈ N, ρ' y = p z ∧ k₁ y = 0 := by
    intro z hz
    by_cases hzT : z ∈ T
    · simp only [h', if_pos hzT] at hz
      refine ⟨hzT, ?_⟩
      rcases (hTR z hzT).2 with h'' | ⟨y, hy, hyz⟩
      · rw [huR₁ _ h''] at hz; norm_num at hz
      · rw [← hyz, huL y hy] at hz
        rcases hy with hy | hy
        · rw [hvQ y hy] at hz; norm_num at hz
        · exact ⟨y, hy, hyz, by simpa only [v, if_pos hy] using hz⟩
    · simp only [h', if_neg hzT, hσ] at hz
      split_ifs at hz <;> norm_num at hz
  have hnearz : ∀ z, h' z = 0 → T ∈ 𝓝 z ∧ ∀ᶠ w in 𝓝 z, p w ∈ ρ' '' N ∧
      ∀ y ∈ L.space, ρ' y = p w → y ∈ N ∧ h' w = k₁ y := by
    intro z hz
    obtain ⟨hzT, y, hy, hyz, hy0⟩ := hzero z hz
    have hyB : y ∉ B := fun h'' ↦ by
      rw [hB y h''] at hy0; norm_num at hy0
    have hzR₁ : p z ∉ R₁ := fun h'' ↦ hyB (hNs y hy (hyz ▸ h'')).1
    have hzQ : p z ∉ ρ' '' Q := by
      rintro ⟨a, ha, haz⟩
      rw [← hyz] at haz
      exact hyB (hQN ⟨hρi (hQL ha) (hNL hy) haz ▸ ha, hy⟩)
    have hTn := hTint z hzT (hint _ (hTR z hzT).2
      (fun a ha haz h4 ↦ by
        rw [hρi (hNL ha) (hNL hy) (haz.trans hyz.symm), hy0] at h4
        norm_num at h4)
      fun x hx hxz hkx ↦ hzR₁ ⟨x, ⟨hx, by rw [hkx, abs_neg, hεδ]⟩, hxz⟩)
    refine ⟨hTn, ?_⟩
    have hQc : IsClosed (ρ' '' Q) := (hQ.image_of_continuousOn (hρ'.1.mono hQL)).isClosed
    filter_upwards [hTn, hp.continuous.continuousAt.preimage_mem_nhds
      ((hR₁c.union hQc).isOpen_compl.mem_nhds fun h'' ↦ h''.elim hzR₁ hzQ)] with w hwT hw
    have hwN : p w ∈ ρ' '' N := by
      rcases (hTR w hwT).2 with h'' | ⟨a, ha | ha, haw⟩
      · exact absurd (Or.inl h'') hw
      · exact absurd (Or.inr ⟨a, ha, haw⟩) hw
      · exact ⟨a, ha, haw⟩
    refine ⟨hwN, fun a ha haw ↦ ?_⟩
    obtain ⟨b, hb, hbw⟩ := hwN
    obtain rfl := hρi ha (hNL hb) (haw.trans hbw.symm)
    refine ⟨hb, ?_⟩
    simp only [h', if_pos hwT]
    rw [← hbw, huL a (.inr hb)]
    exact if_pos hb
  have hzc : IsCompact {z | h' z = 0} :=
    hTc.of_isClosed_subset (isClosed_eq hh' continuous_const) fun z hz ↦ (hzero z hz).1
  have hloc : ∀ z, h' z = 0 →
      ∀ᶠ w in 𝓝 z, h' w = 0 → w ∈ connectedComponentIn {z | h' z = 0} z := by
    intro z hz
    obtain ⟨hzT, y, hy, hyz, hy0⟩ := hzero z hz
    obtain ⟨hTn, hev⟩ := hnearz z hz
    obtain ⟨e, hze, rfl⟩ := hp.isLocalHomeomorph z
    have hyL := hNL hy
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K₁ hy.1
    obtain ⟨V, hV, hyV, hVs⟩ := exists_star_nhds hK₁ hs hys
    have hgood : ∀ᶠ a in 𝓝[L.space] y, ρ' a ∈ e.target ∧ (∀ b ∈ L.space, ρ' b = ρ' a →
        b ∈ N ∧ h' (e.symm (ρ' a)) = k₁ b) ∧ a ∈ V := by
      refine ((hρ'.1 y hyL).eventually (show ∀ᶠ m in 𝓝 (ρ' y), m ∈ e.target ∧
        ∀ b ∈ L.space, ρ' b = m → b ∈ N ∧ h' (e.symm m) = k₁ b from ?_)).and
        (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV)) |>.mono fun a ha ↦ ⟨ha.1.1, ha.1.2, ha.2⟩
      rw [hyz]
      filter_upwards [(e.open_target.eventually_mem (e.map_source hze)).and
        ((e.tendsto_symm hze).eventually hev)] with m hm
      refine ⟨hm.1, fun b hb hbm ↦ hm.2.2 b hb ?_⟩
      rw [hbm, e.right_inv hm.1]
    obtain ⟨r, hr, hrgood⟩ := Metric.mem_nhdsWithin_iff.1 hgood
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ e.source ∧ inv (e w) ∈ Metric.ball y r := by
      refine (e.open_source.eventually_mem hze).and ?_
      have hLn : ∀ᶠ w in 𝓝 z, e w ∈ ρ' '' L.space := hev.mono fun w hw ↦ image_mono hNL hw.1
      have hc : Tendsto (fun w ↦ inv (e w)) (𝓝 z) (𝓝 y) := by
        have h1 := hinvc (e z) (hyz ▸ mem_image_of_mem ρ' hyL)
        rw [ContinuousWithinAt, ← hyz, hinv y hyL, hyz] at h1
        exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨(e.continuousAt hze).tendsto, hLn⟩)
      exact hc.eventually_mem (Metric.ball_mem_nhds y hr)
    filter_upwards [hnear, hev] with w ⟨hwe, hwr⟩ hw hw0
    obtain ⟨b, hb, hbw⟩ := hw.1
    obtain ⟨-, hb0⟩ := hw.2 b (hNL hb) hbw
    rw [hw0] at hb0
    rw [← hbw, hinv b (hNL hb)] at hwr
    obtain ⟨t, ht, hst, hbt⟩ := hVs b ⟨hb.1, (hrgood ⟨hwr, hNL hb⟩).2.2⟩
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K₁.indep ht) P₁
    set C := Metric.ball y r ∩ convexHull ℝ (t : Set F) ∩ (g : F →ᵃ[ℝ] ℝ) ⁻¹' {0}
    have hCk : ∀ a ∈ C, k₁ a = 0 := fun a ha ↦
      (vertexMap_eq_affine ht ha.1.2 hg).trans ha.2
    have hCL : C ⊆ L.space := fun a ha ↦ hK₁L (K₁.convexHull_subset_space ht ha.1.2)
    have hCt : ∀ a ∈ C, ρ' a ∈ e.target := fun a ha ↦ (hrgood ⟨ha.1.1, hCL ha⟩).1
    have hCp : IsPreconnected C :=
      (((convex_ball y r).inter (convex_convexHull ℝ _)).inter
        ((convex_singleton (0 : ℝ)).affine_preimage _)).isPreconnected
    have hmemC : ∀ a ∈ convexHull ℝ (t : Set F), a ∈ Metric.ball y r → k₁ a = 0 → a ∈ C :=
      fun a hat har ha0 ↦ ⟨⟨har, hat⟩, (vertexMap_eq_affine ht hat hg).symm.trans ha0⟩
    have hyC : y ∈ C := hmemC y (convexHull_mono (Finset.coe_subset.2 hst)
      (openFace_subset_convexHull s hys)) (Metric.mem_ball_self hr) hy0
    have hbC : b ∈ C := hmemC b (openFace_subset_convexHull t hbt) hwr hb0.symm
    refine ((hCp.image (fun a ↦ e.symm (ρ' a)) (e.continuousOn_symm.comp (hρ'.1.mono hCL) hCt)
      ).subset_connectedComponentIn ⟨y, hyC, by simp only [hyz, e.left_inv hze]⟩ ?_)
      ⟨b, hbC, by simp only [hbw, e.left_inv hwe]⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ((hrgood ⟨ha.1.1, hCL ha⟩).2.1 a (hCL ha) rfl).2.trans (hCk a ha)
  -- a component with large sides
  have hbd : Disjoint (closure (p ⁻¹' (𝓡∂ 3).boundary M)) {z | h' z = 0} := by
    rw [(isClosed_boundary.preimage hp.continuous).closure_eq, disjoint_left]
    intro z hzb hz0
    obtain ⟨-, y, hy, hyz, -⟩ := hzero z hz0
    have := hLi (hyz ▸ mem_image_of_mem ρ' (hNL hy))
    rw [← ModelWithCorners.compl_boundary] at this
    exact this hzb
  have hTb : ∀ z ∈ T, p z ∉ (𝓡∂ 3).boundary M := by
    intro z hz
    have : p z ∈ (𝓡∂ 3).interior M := by
      rcases (hTR z hz).2 with ⟨x, hx, hxz⟩ | ⟨y, hy, hyz⟩
      · exact hxz ▸ hS.map_levelBand_mem_interior hP hx.1
      · exact hyz ▸ hLi (mem_image_of_mem ρ' (union_subset hQL hNL hy))
    rwa [← ModelWithCorners.compl_boundary] at this
  have hlarge : (IsCompact {z | 0 ≤ ε * h z} → ∃ z, 0 ≤ ε * h z ∧ p z ∈ (𝓡∂ 3).boundary M) ∧
      (IsCompact {z | ε * h z ≤ 0} → ∃ z, ε * h z ≤ 0 ∧ p z ∈ (𝓡∂ 3).boundary M) := by
    rcases eq_or_eq_neg_of_abs_eq (hε.trans abs_one.symm) with rfl | rfl
    · simpa using And.intro hS.large_pos hS.large_neg
    · simpa using And.intro hS.large_neg hS.large_pos
  obtain ⟨H', hH', hHc, hHconn, hHsub, hHeq, -, hpos, hneg⟩ :=
    exists_large_component hh' hzc hloc hbd
      (fun hcpt ↦ by
        obtain ⟨z, hz, hzb⟩ := hlarge.1 ((hcpt.union hTc).of_isClosed_subset
          (isClosed_le continuous_const (continuous_const.mul hS.continuous)) fun z hz ↦ by
            by_cases hzT : z ∈ T
            · exact .inr hzT
            · left
              show 0 ≤ h' z
              simp only [h', if_neg hzT, hσ, if_neg (not_lt.2 (show 0 ≤ ε * h z from hz))]
              norm_num)
        refine ⟨z, ?_, hzb⟩
        have hzT : z ∉ T := fun h'' ↦ hTb z h'' hzb
        simp only [h', if_neg hzT, hσ, if_neg (not_lt.2 hz)]
        norm_num)
      (fun hcpt ↦ by
        have hσneg : ∀ z ∉ T, ε * h z ≤ 0 → h' z ≤ 0 := fun z hzT hz ↦ by
          have hne : ε * h z ≠ 0 :=
            mul_ne_zero hε0 fun h0 ↦ hzT (interior_subset (hhint z h0))
          simp only [h', if_neg hzT, hσ, if_pos (lt_of_le_of_ne hz hne)]
          norm_num
        obtain ⟨z, hz, hzb⟩ := hlarge.2 ((hcpt.union hTc).of_isClosed_subset
          (isClosed_le (continuous_const.mul hS.continuous) continuous_const)
            fun z hz ↦ (em (z ∈ T)).elim .inr fun hzT ↦ .inl (hσneg z hzT hz))
        exact ⟨z, hσneg z (fun h'' ↦ hTb z h'' hzb) hz, hzb⟩)
  -- its image is a whole level over a component of the exposed part
  obtain ⟨z₀, hz₀⟩ := hHconn.nonempty
  obtain ⟨-, y₀, hy₀, hy₀z, hy₀0⟩ := hzero z₀ (hHsub hz₀)
  obtain ⟨⟨U, hU, hBU⟩, hconn, hn⟩ := hcomp (π y₀) (hπB hy₀)
  set B' := connectedComponentIn B (π y₀)
  set S' := {y | y ∈ K₁.space ∧ k₁ y = 0 ∧ π y ∈ B'}
  have hS'N : S' ⊆ N := fun y hy ↦ ⟨hy.1, by rw [hy.2.1]; norm_num⟩
  set C := inv '' (p '' {z | H' z = 0})
  have hpN : p '' {z | H' z = 0} ⊆ ρ' '' L.space := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨-, y, hy, hyz, -⟩ := hzero z (hHsub hz)
    exact ⟨y, hNL hy, hyz⟩
  have hpc : IsPreconnected (p '' {z | H' z = 0}) :=
    hHconn.isPreconnected.image p hp.continuous.continuousOn
  have hCcon : IsPreconnected C := hpc.image inv (hinvc.mono hpN)
  have hCmem : ∀ {a}, a ∈ C → a ∈ N ∧ k₁ a = 0 ∧ ∃ z, H' z = 0 ∧ ρ' a = p z := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨-, y, hy, hyz, hy0⟩ := hzero z (hHsub hz)
    rw [← hyz, hinv y (hNL hy)]
    exact ⟨hy, hy0, z, hz, hyz⟩
  have hC₀ : y₀ ∈ C := ⟨p z₀, mem_image_of_mem p hz₀, by rw [← hy₀z, hinv y₀ (hNL hy₀)]⟩
  have hCS : C ⊆ S' := fun a ha ↦ ⟨(hCmem ha).1.1, (hCmem ha).2.1,
    (hCcon.image π (hπ.mono fun b hb ↦ (hCmem hb).1)).subset_connectedComponentIn
      (mem_image_of_mem π hC₀) (by rintro _ ⟨b, hb, rfl⟩; exact hπB (hCmem hb).1)
      (mem_image_of_mem π ha)⟩
  have hCc : IsCompact C := (hHc.image hp.continuous).image_of_continuousOn (hinvc.mono hpN)
  have hopen : ∀ x ∈ C, ∀ᶠ a in 𝓝[L.space] x, a ∈ S' → a ∈ C := by
    intro x hx
    obtain ⟨hxN, -, z, hz, hxz⟩ := hCmem hx
    obtain ⟨e, hze, rfl⟩ := hp.isLocalHomeomorph z
    have hev := (hnearz z (hHsub hz)).2.and (hHeq z hz)
    refine (hρ'.1 x (hNL hxN)).eventually (p := fun m ↦ ∀ a ∈ L.space, ρ' a = m → a ∈ S' → a ∈ C)
      ?_ |>.and self_mem_nhdsWithin |>.mono fun a ha ↦ ha.1 a ha.2 rfl
    rw [hxz]
    filter_upwards [(e.open_target.eventually_mem (e.map_source hze)).and
      ((e.tendsto_symm hze).eventually hev)] with m ⟨hm, ⟨_, hw⟩, hHw⟩ a haL ham haS
    refine ⟨e (e.symm m), mem_image_of_mem _ ?_,
      by rw [e.right_inv hm, ← ham, hinv a haL]⟩
    show H' (e.symm m) = 0
    rw [hHw, (hw a haL (by rw [e.right_inv hm, ham])).2, haS.2.1]
  have hSC : S' ⊆ C := by
    refine fun a ha ↦ mem_of_isPreconnected_of_isCompact hCc
      ⟨interior {x | x ∈ L.space → x ∈ S' → x ∈ C}, _root_.isOpen_interior,
        Subset.antisymm (fun x hx ↦ ⟨mem_interior_iff_mem_nhds.2
          (eventually_nhdsWithin_iff.1 (hopen x hx)), hCS hx⟩)
          fun x hx ↦ interior_subset hx.1 (hNL (hS'N hx.2)) hx.2⟩
      hconn.isPreconnected subset_rfl (hCS hC₀) ha hC₀
  have hSeq : S' = C := hSC.antisymm hCS
  obtain ⟨U', hU', hU'eq⟩ := continuousOn_iff'.1 hπ U hU
  refine ⟨S', H', ⟨hK₁, hK₁m, hρ'.mono hK₁L, hρi.mono hK₁L, ?_, ?_, fun s _ w _ ↦ hP₁ w,
    ⟨U', hU', Subset.antisymm (fun a ha ↦ ?_) fun a ha ↦ ?_⟩, hSeq ▸ hCc, hconn, ?_, hH', hHc,
    hHconn, ?_, fun z hz ↦ ?_, hpos, hneg⟩, hn⟩
  · rw [hK₁i]
    have e : ρ' '' (L.space \ (plBoundary 3 L.space ∪ Q)) =
        ρ' '' (L.space \ plBoundary 3 L.space) \ ρ' '' Q := by
      rw [← Set.sdiff_sdiff]
      ext m
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ⟨ha, haQ⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ haQ (hρi (hQL hb) ha.1 hba ▸ hb)⟩
      · rintro ⟨⟨a, ha, rfl⟩, hn'⟩
        exact ⟨a, ⟨ha, fun haQ ↦ hn' (mem_image_of_mem ρ' haQ)⟩, rfl⟩
    rw [e]
    exact hLo.sdiff (hQ.image_of_continuousOn (hρ'.1.mono hQL)).isClosed
  · rw [← ModelWithCorners.compl_interior, disjoint_compl_right_iff_subset]
    exact (image_mono (sdiff_subset.trans hK₁L)).trans hLi
  · exact ⟨(hU'eq.subset ⟨(hBU.subset ha.2.2).1, hS'N ha⟩).1, ha.1, ha.2.1⟩
  · have haN : a ∈ N := ⟨ha.2.1, by rw [show k₁ a = 0 from ha.2.2]; norm_num⟩
    exact ⟨ha.2.1, ha.2.2, hBU.superset ⟨(hU'eq.superset ⟨ha.1, haN⟩).1, hπB haN⟩⟩
  · refine disjoint_left.2 fun a ha hab ↦ ?_
    have := hB a (hN.subset ⟨hS'N ha, hab⟩)
    rw [ha.2.1] at this
    norm_num at this
  · rw [hSeq]
    ext m
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, hb, hbz⟩ := hpN (mem_image_of_mem p hz)
      exact ⟨inv (p z), mem_image_of_mem inv (mem_image_of_mem p hz), by rw [← hbz, hinv b hb]⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨-, -, z, hz, haz⟩ := hCmem ha
      exact ⟨z, hz, haz.symm⟩
  · filter_upwards [(hnearz z (hHsub hz)).2, hHeq z hz] with w hw hw' a ha haw
    rw [hw', (hw.2 a (hK₁L ha) haw).2]

end Canon.SphereTheorem
