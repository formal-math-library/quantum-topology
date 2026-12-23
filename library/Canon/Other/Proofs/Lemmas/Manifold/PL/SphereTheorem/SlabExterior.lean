import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelEuler
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Side

/-!
# The outside of a slab around a separating surface

Near a compact set of the interior which keeps off the slab of a separating surface, and near the
rest of the band of that surface, the outside of a slightly thinner slab is a polyhedral manifold.
The two faces of the slab are parts of its boundary with the crossing sum as Euler characteristic.
-/

open Set Topology
open scoped Manifold

namespace Canon.SphereTheorem

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsPLManifold (𝓡∂ 3) M]
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {p : X → M} {K : Geometry.SimplicialComplex ℝ E} {ρ : E → M} {P : E → ℝ}
  {S : Set E} {h : X → ℝ} {η : ℝ}

/-- A compact set off the slab of a separating surface lies with the rest of the band in a
polyhedral manifold off a thinner slab, whose faces are parts of the boundary. -/
theorem IsSeparatingSurface.exists_slab_exterior (hS : IsSeparatingSurface p K ρ P S h) (hη : 0 < η)
    (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) {C : Set M} (hC : IsCompact C)
    (hCi : C ⊆ (𝓡∂ 3).interior M)
    (hCS : Disjoint C (ρ '' {y | y ∈ levelBand K P η S ∧ |vertexMap K P y| < η / 2})) :
    ∃ (δ : ℝ) (κ : Type) (_ : Fintype κ) (L : Geometry.SimplicialComplex ℝ (κ → ℝ))
      (ρ' : (κ → ℝ) → M),
      0 < δ ∧ δ < η / 2 ∧ L.faces.Finite ∧ IsPLManifoldSet 3 L.space ∧
      IsPLMapOn (𝓡∂ 3) ρ' L.space ∧ InjOn ρ' L.space ∧
      IsOpen (ρ' '' (L.space \ plBoundary 3 L.space)) ∧ ρ' '' L.space ⊆ (𝓡∂ 3).interior M ∧
      Disjoint (ρ' '' L.space) (ρ '' {y | y ∈ levelBand K P η S ∧ |vertexMap K P y| < δ}) ∧
      C ∪ ρ '' {y | y ∈ levelBand K P η S ∧ δ ≤ |vertexMap K P y| ∧ |vertexMap K P y| ≤ η / 2} ⊆
        ρ' '' L.space ∧
      ∀ t, |t| = δ →
        let A := L.space ∩ ρ' ⁻¹' (ρ '' {y | y ∈ levelBand K P η S ∧ vertexMap K P y = t})
        A ⊆ plBoundary 3 L.space ∧ (∃ U, IsOpen U ∧ A = U ∩ plBoundary 3 L.space) ∧
          HasPLEulerChar A (crossingSum hS.finite S) := by
  classical
  set W := levelBand K P η S with hW
  set k := vertexMap K P with hk
  have hK := hS.finite
  have hlev : ∀ y ∈ S, y ∈ K.space ∧ k y = 0 := fun y hy ↦ hS.mem_level hy
  have hr : 0 < η / 2 := half_pos hη
  have hrη : η / 2 < η := half_lt_self hη
  obtain ⟨U₀, hU₀, hSU⟩ := hS.exists_isOpen
  have hk_cont : ContinuousOn k K.space := (isPiecewiseAffineOn_vertexMap hK P).1
  -- the closed band and the open band
  set Bd := {x | x ∈ W ∧ |k x| ≤ η / 2} with hBd
  set O := {x | x ∈ W ∧ |k x| < η / 2} with hO
  have hBdK : Bd ⊆ K.space := fun y hy ↦ hy.1.1
  have hBdc : IsCompact Bd := by
    convert (isCompact_levelBand hP hK hS.isCompact hlev hrη).1 using 1
    ext y
    exact ⟨fun hy ↦ ⟨hy.1.1, hy.2, hy.1.2.2⟩,
      fun hy ↦ ⟨⟨hy.1, hy.2.1.trans_lt hrη, hy.2.2⟩, hy.2.1⟩⟩
  obtain ⟨⟨UW, hUW, hWeq⟩, hWb⟩ := hS.levelBand_spec hP
  have hopen : ∀ (V : Set ℝ), IsOpen V → IsOpen (ρ '' (W ∩ k ⁻¹' V)) := fun V hV ↦ by
    obtain ⟨U₁, hU₁, hU₁eq⟩ := continuousOn_iff'.1 hk_cont V hV
    refine hS.isOpen_image ⟨UW ∩ U₁, hUW.inter hU₁, ?_⟩ (hWb.mono_left inter_subset_left)
    ext y
    exact ⟨fun hy ↦ ⟨⟨(hWeq.subset hy.1).1, (hU₁eq.subset ⟨hy.2, hy.1.1⟩).1⟩, hy.1.1⟩,
      fun hy ↦ ⟨hWeq.superset ⟨hy.1.1, hy.2⟩, (hU₁eq.superset ⟨hy.1.2, hy.2⟩).1⟩⟩
  have : Nonempty M := ⟨ρ hS.isConnected.nonempty.some⟩
  have hρBd : ContinuousOn ρ Bd := hS.isPLMapOn.1.mono hBdK
  obtain ⟨κ, hκ, Φ, N, Pc, K₁, hΦ, hK₁, hK₁m, hK₁N, hK₁V, hK₁o, hCK₁⟩ :=
    exists_polyhedral_neighbourhood (hC.union (hBdc.image_of_continuousOn hρBd))
      ((isClosed_boundary (M := M)).isOpen_compl)
      (union_subset (fun z hz ↦ by
        rw [ModelWithCorners.compl_boundary]
        exact hCi hz) (by
        rintro _ ⟨y, hy, rfl⟩
        rw [ModelWithCorners.compl_boundary]
        exact hS.map_levelBand_mem_interior hP hy.1)) disjoint_compl_left
  set ρ' := Function.invFunOn Φ N
  have hρN : MapsTo ρ' K₁.space N := fun w hw ↦ Function.invFunOn_mem (hK₁N hw)
  have hΦρ : ∀ w ∈ K₁.space, Φ (ρ' w) = w := fun w hw ↦ Function.invFunOn_eq (hK₁N hw)
  have hρinj : InjOn ρ' K₁.space := fun a ha b hb e ↦ by rw [← hΦρ a ha, e, hΦρ b hb]
  have hρc : ContinuousOn ρ' K₁.space := hΦ.continuousOn_invFunOn.mono hK₁N
  have hK₁c : IsCompact K₁.space := hK₁.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  -- the band read in the coordinates
  set ψ := Φ ∘ ρ with hψ
  have hback : ∀ w ∈ K₁.space, ∀ y, ρ' w = ρ y → ψ y = w := fun w hw y e ↦ by
    show Φ (ρ y) = w
    rw [← e, hΦρ w hw]
  have hψBd : ∀ y ∈ Bd, ψ y ∈ K₁.space ∧ ψ y ∉ plBoundary 3 K₁.space ∧ ρ' (ψ y) = ρ y := by
    intro y hy
    obtain ⟨w, hw, e⟩ := hCK₁ (.inr (mem_image_of_mem ρ hy))
    rw [hback w hw.1 y e]
    exact ⟨hw.1, hw.2, e⟩
  have hψinj : InjOn ψ Bd := fun a ha b hb e ↦ hS.injOn (hBdK ha) (hBdK hb) <| by
    rw [← (hψBd a ha).2.2, e, (hψBd b hb).2.2]
  have hψpa : IsPiecewiseAffineOn ψ Bd := (hΦ.isPiecewiseAffineOn_comp hS.isPLMapOn).mono hBdK
  obtain ⟨Lb, hLb, hLbs, -⟩ := (hasPLEulerChar_level hK hP hlev hS.isCompact ⟨U₀, hU₀, hSU⟩
    (t := 0) (by rwa [abs_zero])).2 (η / 2) hr hrη
  rw [← hBd] at hLbs
  obtain ⟨-, gb, -, -, hgb, hgbl⟩ := exists_inverse_of_injOn hLb (hLbs.symm ▸ hψpa)
    (hLbs.symm ▸ hψinj)
  rw [hLbs] at hgb hgbl
  -- the distance to the level, cut off at half the width
  have hO' : O = W ∩ k ⁻¹' Ioo (-(η / 2)) (η / 2) := by
    ext y; exact and_congr_right fun _ ↦ abs_lt
  have hψO : ψ '' O = K₁.space ∩ ρ' ⁻¹' (ρ '' O) := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h₁, -, h₃⟩ := hψBd y ⟨hy.1, hy.2.le⟩
      exact ⟨h₁, y, hy, h₃.symm⟩
    · rintro ⟨hw, y, hy, e⟩
      exact ⟨y, hy, hback w hw y e.symm⟩
  set R := K₁.space \ ψ '' O
  have hR : IsClosed R := by
    obtain ⟨G, hG, hGeq⟩ := continuousOn_iff'.1 hρc _ (hopen (Ioo (-(η / 2)) (η / 2)) isOpen_Ioo)
    rw [← hO', inter_comm (ρ' ⁻¹' _), ← hψO] at hGeq
    have : R = K₁.space \ G := by
      ext w
      refine ⟨fun hw ↦ ⟨hw.1, fun hwG ↦ hw.2 (hGeq.superset ⟨hwG, hw.1⟩)⟩,
        fun hw ↦ ⟨hw.1, fun hwO ↦ hw.2 (hGeq.subset hwO).1⟩⟩
    rw [this]
    exact (hK₁c.diff hG).isClosed
  set Bb := ψ '' Bd
  have hBb : IsClosed Bb := (hBdc.image_of_continuousOn hψpa.1).isClosed
  have hBbK : Bb ⊆ K₁.space := image_subset_iff.2 fun y hy ↦ (hψBd y hy).1
  have hgm : MapsTo gb Bb K.space := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hgbl hy]; exact hBdK hy
  let g : (κ → ℝ) → ℝ := Bb.piecewise (fun w ↦ |k (gb w)|) fun _ ↦ η / 2
  have hgval : ∀ y ∈ Bd, g (ψ y) = |k y| := fun y hy ↦ by
    show Bb.piecewise _ _ _ = _
    rw [piecewise_eq_of_mem _ _ _ (show ψ y ∈ Bb from mem_image_of_mem ψ hy), hgbl hy]
  have hgout : ∀ w ∈ R, g w = η / 2 := fun w hw ↦ by
    by_cases hwB : w ∈ Bb
    · obtain ⟨y, hy, rfl⟩ := hwB
      rw [hgval y hy]
      exact hy.2.antisymm (not_lt.1 fun h' ↦ hw.2 (mem_image_of_mem ψ ⟨hy.1, h'⟩))
    · exact piecewise_eq_of_notMem _ _ _ hwB
  have hcov : K₁.space = Bb ∪ R := by
    refine Subset.antisymm (fun w hw ↦ ?_) (union_subset hBbK sdiff_subset)
    by_cases hwO : w ∈ ψ '' O
    · obtain ⟨y, hy, rfl⟩ := hwO
      exact .inl (mem_image_of_mem ψ ⟨hy.1, hy.2.le⟩)
    · exact .inr ⟨hw, hwO⟩
  have hgpa : IsPiecewiseAffineOn g K₁.space := by
    rw [hcov]
    refine IsPiecewiseAffineOn.union hBb hR ?_ ?_
    · have hkg : IsPiecewiseAffineOn (fun w ↦ k (gb w)) Bb :=
        (isPiecewiseAffineOn_vertexMap hK P).comp hgb hgm
      have hneg : IsPiecewiseAffineOn (fun w ↦ -k (gb w)) Bb :=
        ((isPiecewiseAffineOn_continuousAffineMap (-ContinuousAffineMap.id ℝ ℝ) univ).comp hkg
          (mapsTo_univ _ _)).congr fun w _ ↦ by simp
      exact (hkg.max hneg).congr fun w hw ↦ by simp [g, piecewise_eq_of_mem _ _ _ hw, abs]
    · exact (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ _ (η / 2)) R).congr fun w hw ↦ by simp [hgout w hw]
  obtain ⟨K₂, hK₂, hsub, haff⟩ := exists_subdivision_affineOn hK₁ hgpa
  have hsp : K₂.space = K₁.space := hsub.space_eq
  have hval : ∀ w ∈ K₁.space, vertexMap K₂ g w = g w := fun w hw ↦ by
    obtain ⟨s, hs, hws⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hsp.superset hw)
    obtain ⟨a, ha⟩ := haff s hs
    rw [vertexMap_eq_affine hs hws fun v hv ↦ (ha (subset_convexHull ℝ _ hv)).symm, ha hws]
  -- a thinner slab through no vertex
  obtain ⟨δ, ⟨hδ0, hδr⟩, hδv⟩ : ∃ δ ∈ Ioo 0 (η / 2), ∀ s ∈ K₂.faces, ∀ v ∈ s, g v ≠ δ := by
    obtain ⟨δ, hδ, hn⟩ := (Ioo_infinite hr).exists_notMem_finset
      ((hK₂.toFinset.biUnion id).image g)
    exact ⟨δ, hδ, fun s hs v hv e ↦ hn (e ▸ Finset.mem_image_of_mem g
      (Finset.mem_biUnion.2 ⟨s, hK₂.mem_toFinset.2 hs, hv⟩))⟩
  obtain ⟨L, hL, hLs, -, -⟩ := exists_triangulation_superlevel hK₂ g δ (S := ∅) finite_empty
  obtain ⟨hLm, hLb'⟩ := isPLManifoldSet_superlevel (n := 3) hK₂ hδv
    fun w hw _ ↦ hsp.symm ▸ hK₁m w (hsp.subset hw)
  rw [← hLs, hsp] at hLb'
  rw [← hLs] at hLm
  have hLeq : L.space = {w | w ∈ K₁.space ∧ δ ≤ g w} := by
    rw [hLs, hsp]
    ext w
    exact and_congr_right fun hw ↦ by rw [hval w hw]
  have hLK : L.space ⊆ K₁.space := fun w hw ↦ (hLeq.subset hw).1
  have hint : ρ' '' (L.space \ plBoundary 3 L.space) =
      ρ' '' (K₁.space \ plBoundary 3 K₁.space) \ ρ' '' {w | w ∈ K₁.space ∧ g w ≤ δ} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hwb⟩, rfl⟩
      obtain ⟨hwK, hwg⟩ := hLeq.subset hw
      have hne : g w ≠ δ := fun e ↦ hwb (hLb'.superset (.inl ⟨hwK, (hval w hwK).trans e⟩))
      refine ⟨⟨w, ⟨hwK, fun hb ↦ hwb (hLb'.superset (.inr ⟨hb, (hval w hwK).ge.trans' hwg⟩))⟩,
        rfl⟩, ?_⟩
      rintro ⟨v, ⟨hv, hvg⟩, e⟩
      rw [hρinj hv hwK e] at hvg
      exact hne (hvg.antisymm hwg)
    · rintro ⟨⟨w, ⟨hw, hwb⟩, rfl⟩, hn⟩
      have hlt : δ < g w := not_le.1 fun h' ↦ hn ⟨w, ⟨hw, h'⟩, rfl⟩
      refine ⟨w, ⟨hLeq.superset ⟨hw, hlt.le⟩, fun hb ↦ ?_⟩, rfl⟩
      rcases hLb'.subset hb with h' | h'
      · exact hlt.ne' ((hval w hw).symm.trans h'.2)
      · exact hwb h'.1
  have hlow : IsCompact {w | w ∈ K₁.space ∧ g w ≤ δ} :=
    hK₁c.of_isClosed_subset (hgpa.1.preimage_isClosed_of_isClosed hK₁c.isClosed isClosed_Iic)
      fun w hw ↦ hw.1
  refine ⟨δ, κ, hκ, L, ρ', hδ0, hδr, hL, hLm, ?_, hρinj.mono hLK, ?_, ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · exact (hΦ.isPLMapOn_invFunOn (g := id)
      (hL.isClosed_biUnion fun s _ ↦ s.finite_toSet.isClosed_convexHull ℝ)
      ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (κ → ℝ)) _).congr
        fun _ _ ↦ rfl)
      fun w hw ↦ hK₁N (hLK hw))
  · rw [hint]
    exact hK₁o.sdiff (hlow.image_of_continuousOn (hρc.mono fun w hw ↦ hw.1)).isClosed
  · rintro _ ⟨w, hw, rfl⟩
    rw [← ModelWithCorners.compl_boundary]
    exact hK₁V (mem_image_of_mem ρ' (hLK hw))
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨y, ⟨hyW, hyd⟩, e⟩
    obtain ⟨hwK, hwg⟩ := hLeq.subset hw
    have hy : y ∈ Bd := ⟨hyW, (hyd.trans hδr).le⟩
    rw [← hback w hwK y e.symm, hgval y hy] at hwg
    exact (hwg.trans_lt hyd).false
  · rintro z (hz | ⟨y, ⟨hyW, hy₁, hy₂⟩, rfl⟩)
    · obtain ⟨w, hw, rfl⟩ := hCK₁ (.inl hz)
      refine ⟨w, hLeq.superset ⟨hw.1, ?_⟩, rfl⟩
      rw [hgout w ⟨hw.1, fun hwO ↦ disjoint_left.1 hCS hz (hψO.subset hwO).2⟩]
      exact hδr.le
    · obtain ⟨h₁, -, h₃⟩ := hψBd y ⟨hyW, hy₂⟩
      exact ⟨ψ y, hLeq.superset ⟨h₁, by rw [hgval y ⟨hyW, hy₂⟩]; exact hy₁⟩, h₃⟩
  · intro A
    have htη : |t| < η := ht ▸ hδr.trans hrη
    have hA : A = ψ '' {y | y ∈ W ∧ k y = t} := by
      ext w
      constructor
      · rintro ⟨hw, y, hy, e⟩
        exact ⟨y, hy, hback w (hLK hw) y e.symm⟩
      · rintro ⟨y, ⟨hyW, hyt⟩, rfl⟩
        have hyB : y ∈ Bd := ⟨hyW, by rw [hyt, ht]; exact hδr.le⟩
        obtain ⟨h₁, -, h₃⟩ := hψBd y hyB
        exact ⟨hLeq.superset ⟨h₁, by rw [hgval y hyB, hyt, ht]⟩, y, ⟨hyW, hyt⟩, h₃.symm⟩
    have hAb : A ⊆ plBoundary 3 L.space := by
      rw [hA]
      rintro _ ⟨y, ⟨hyW, hyt⟩, rfl⟩
      have hyB : y ∈ Bd := ⟨hyW, by rw [hyt, ht]; exact hδr.le⟩
      refine hLb'.superset (.inl ⟨(hψBd y hyB).1, ?_⟩)
      rw [hval _ (hψBd y hyB).1, hgval y hyB, hyt, ht]
    refine ⟨hAb, ?_, ?_⟩
    · obtain ⟨G, hG, hGeq⟩ := continuousOn_iff'.1 hρc _
        (hopen (Ioo (-(η / 2)) (η / 2) ∩ {a | 0 < a * t})
          (isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_id.mul continuous_const))))
      refine ⟨G, hG, Subset.antisymm (fun w hw ↦ ⟨?_, hAb hw⟩) fun w ⟨hwG, hwb⟩ ↦ ?_⟩
      · obtain ⟨hwL, y, ⟨hyW, hyt⟩, e⟩ := hw
        refine (hGeq.subset ⟨⟨y, ⟨hyW, ?_, ?_⟩, e⟩, hLK hwL⟩).1
        · rw [hyt]; exact abs_lt.1 (ht ▸ hδr)
        · show 0 < k y * t
          rw [hyt, ← sq, ← sq_abs, ht]
          positivity
      · obtain ⟨y, ⟨hyW, hyI, hyt⟩, e⟩ := (hGeq.superset ⟨hwG, hLK hwb.1⟩).1
        have hyB : y ∈ Bd := ⟨hyW, (abs_lt.2 hyI).le⟩
        have hwK := hLK hwb.1
        refine ⟨hwb.1, y, ⟨hyW, ?_⟩, e⟩
        have hwy := hback w hwK y e.symm
        rcases hLb'.subset hwb with h' | h'
        · have habs : |k y| = |t| := by rw [← hgval y hyB, ht, hwy, ← hval w hwK]; exact h'.2
          rcases abs_eq_abs.1 habs with h'' | h''
          · exact h''
          · have hyt' : 0 < k y * t := hyt
            rw [h''] at hyt'
            nlinarith [mul_self_nonneg t]
        · exact absurd h'.1 (hwy ▸ (hψBd y hyB).2.1)
    · rw [hA]
      have hsub : {y | y ∈ W ∧ k y = t} ⊆ Bd := fun y hy ↦ ⟨hy.1, by rw [hy.2, ht]; exact hδr.le⟩
      exact (hasPLEulerChar_level hK hP hlev hS.isCompact ⟨U₀, hU₀, hSU⟩ htη).1.image
        (hψpa.mono hsub) (hψinj.mono hsub)

end Canon.SphereTheorem
