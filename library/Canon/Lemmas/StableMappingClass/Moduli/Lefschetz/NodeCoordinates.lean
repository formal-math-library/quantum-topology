/-
Coordinates of the branches and of the total space at a node of a fibre.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Critical
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.PlumbingChart
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Isomorphism

/-!
# Coordinates at a node of a fibre of a Lefschetz family

At a node of a fibre there is a plumbing chart of the total space, as small as one likes, in which
the two branches of the fibre are the axes, with unit discs in given neighbourhoods of the two
points of the normalisation.

## Main results

* `StableMappingClass.Moduli.exists_nodeCoordinates`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E]
  [ChartedSpace (Fin (d + 1) → ℂ) E] {π : E → Fin d → ℂ} {b₀ : Fin d → ℂ} {g n : ℕ}
  {C : StableNodalCurve g n} {i : C.carrier → E}

/-- Coordinates of the total space and the normalisation at a critical point of a node chart. -/
theorem exists_scaledAxes {e : OpenPartialHomeomorph E (Fin (d + 1) → ℂ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (d + 1) → ℂ) ω E)
    {c : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)} {k : Fin d}
    (hmaps : MapsTo π e.source c.source)
    (h : ∀ y ∈ e.source, ∀ j, c (π y) j =
      if j = k then e y k.castSucc * e y (Fin.last d) else e y j.castSucc)
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) i)
    (hglue : ∀ x y, i x = i y ↔ C.toGlued x = C.toGlued y) (hrange : range i = π ⁻¹' {b₀})
    {x : C.carrier} (hx : i x ∈ e.source) (hk : e (i x) k.castSucc = 0)
    (hd : e (i x) (Fin.last d) = 0) :
    ∃ P : Bool → C.carrier, Injective P ∧ (∀ β, i (P β) = i x) ∧
      ∀ N : Bool → Set C.carrier, (∀ β, N β ∈ 𝓝 (P β)) → (∀ y, i y = i x → ∃ β, y = P β) →
        ∀ O ∈ 𝓝 (i x), ∃ (Γ : PlumbingChart (Fin (d + 1) → ℂ) π b₀)
          (z : Bool → OpenPartialHomeomorph C.carrier ℂ), Γ.source ⊆ e.source ∩ O ∧
          (∀ y ∈ Γ.source, Γ.val y = 0 → e y k.castSucc = 0 ∧ e y (Fin.last d) = 0) ∧
          ∀ β, z β ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier ∧ P β ∈ (z β).source ∧
            z β (P β) = 0 ∧ closedBall 0 1 ⊆ (z β).target ∧ ∀ w, ‖w‖ ≤ 1 →
              (z β).symm w ∈ N β ∧ i ((z β).symm w) ∈ Γ.source ∧
                Γ.val (i ((z β).symm w)) = Pi.single β w := by
  have := C.compactSpace
  have hπi : ∀ x, π (i x) = b₀ := fun x => hrange.subset (mem_range_self x)
  obtain rfl := hπi x
  obtain ⟨φ, hφ, ψ, hψ, p, hp, q, hq, hpq, hip, hiq, hφe, hψe⟩ :=
    exists_axisCharts he hmaps h hi hglue hrange hx hk hd
  -- the two axes together
  obtain ⟨l, hl, hl'⟩ : ∃ l : Bool → Fin (d + 1), l false = k.castSucc ∧ l true = Fin.last d :=
    ⟨fun β => bif β then Fin.last d else k.castSucc, rfl, rfl⟩
  have hlne : ∀ β, l β ≠ l !β := by
    rintro (_ | _)
    · rw [Bool.not_false, hl, hl']
      exact (Fin.castSucc_lt_last k).ne
    · rw [Bool.not_true, hl, hl']
      exact (Fin.castSucc_lt_last k).ne'
  have hl0 : ∀ β, e (i x) (l β) = 0 := by
    rintro (_ | _)
    exacts [hl ▸ hk, hl' ▸ hd]
  obtain ⟨χ, P, hP, hχ, hχP, hiP, hχe⟩ : ∃ (χ : Bool → OpenPartialHomeomorph C.carrier ℂ)
      (P : Bool → C.carrier), Injective P ∧
      (∀ β, χ β ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier) ∧ (∀ β, P β ∈ (χ β).source) ∧
      (∀ β, i (P β) = i x) ∧
      ∀ β, ∀ z ∈ (χ β).source, i z ∈ e.source ∧ e (i z) = update (e (i x)) (l β) (χ β z) := by
    refine ⟨fun β => bif β then ψ else φ, fun β => bif β then q else p, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _) (_ | _) h'
      exacts [rfl, (hpq h').elim, (hpq h'.symm).elim, rfl]
    · rintro (_ | _)
      exacts [hφ, hψ]
    · rintro (_ | _)
      exacts [hp, hq]
    · rintro (_ | _)
      exacts [hip, hiq]
    · rintro (_ | _)
      exacts [hl ▸ hφe, hl' ▸ hψe]
  refine ⟨P, hP, hiP, fun N hN hfib O hO => ?_⟩
  -- a neighbourhood of the critical point with preimage near the two branches
  let M : Bool → Set C.carrier := fun β => interior (N β) ∩ (χ β).source
  have hM : IsOpen (⋃ β, M β) := isOpen_iUnion fun β => isOpen_interior.inter (χ β).open_source
  have hPM : ∀ β, P β ∈ M β := fun β => ⟨mem_interior_iff_mem_nhds.2 (hN β), hχP β⟩
  have hO' : (i '' (⋃ β, M β)ᶜ)ᶜ ∈ 𝓝 (i x) := by
    refine (hi.continuous.isClosedMap _ hM.isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨y, hy, hyx⟩
    obtain ⟨β, rfl⟩ := hfib y hyx
    exact hy (mem_iUnion.2 ⟨β, hPM β⟩)
  obtain ⟨Γ, hΓe, hΓx, R, hR, hΓ⟩ := exists_plumbingChart he hmaps h hx hk hd (inter_mem hO hO')
  have hΓl : ∀ y β, Γ.val y β = e y (l β) / R := by
    rintro y (_ | _)
    exacts [hl ▸ (hΓ y).1, hl' ▸ (hΓ y).2]
  -- the points of the axes
  have key : ∀ β w, ‖w‖ ≤ 1 → ∃ y ∈ M β, χ β y = R * w ∧ i y ∈ Γ.source ∧
      Γ.val (i y) = Pi.single β w := by
    intro β w hw
    obtain ⟨h1, h2, h3⟩ := Γ.point_mem (Pi.single β w) (π (i x)) (by rwa [Pi.norm_single])
      (mem_ball_self Γ.radius_pos) (by cases β <;> simp [Γ.smoothing_centre])
    have h2' : Γ.val (Γ.point (Pi.single β w) (π (i x))) = Pi.single β w := funext h2
    obtain ⟨y, hy⟩ := hrange.symm.subset h3
    rw [← hy] at h1 h2'
    obtain ⟨β', hβ'⟩ := mem_iUnion.1 (not_not.1 fun hyM => (hΓe h1).2.2 ⟨y, hyM, rfl⟩)
    have h4 : e (i y) (l β) = R * w := by
      have h5 := hΓl (i y) β
      rw [h2', Pi.single_eq_same, eq_div_iff hR] at h5
      rw [← h5, mul_comm]
    by_cases hβ : β' = β
    · subst hβ
      refine ⟨y, hβ', ?_, h1, h2'⟩
      rw [← h4, (hχe β' y hβ'.2).2, update_self]
    · obtain rfl : β' = !β := by cases β <;> cases β' <;> simp_all
      rw [(hχe _ y hβ'.2).2, update_of_ne (hlne β), hl0] at h4
      have hw0 : w = 0 := (mul_eq_zero.1 h4.symm).resolve_left hR
      have h5 := (hχe β (P β) (hχP β)).2
      refine ⟨P β, hPM β, ?_, by rwa [hiP], funext fun β' => ?_⟩
      · rw [hiP] at h5
        rw [hw0, mul_zero, ← hl0 β]
        nth_rw 1 [h5]
        rw [update_self]
      · rw [hΓl, hiP, hl0, zero_div, hw0, Pi.single_zero]
        rfl
  let z : Bool → OpenPartialHomeomorph C.carrier ℂ := fun β =>
    (χ β).transHomeomorph (affineHomeomorph 0 (inv_ne_zero hR))
  have hzχ : ∀ β y, z β y = R⁻¹ * χ β y := fun β y => zero_add _
  have hz : ∀ β w, ‖w‖ ≤ 1 → w ∈ (z β).target ∧ (z β).symm w ∈ M β ∧
      i ((z β).symm w) ∈ Γ.source ∧ Γ.val (i ((z β).symm w)) = Pi.single β w := by
    intro β w hw
    obtain ⟨y, hy, hyw, h1, h2⟩ := key β w hw
    have h3 : z β y = w := by rw [hzχ, hyw, inv_mul_cancel_left₀ hR]
    have h4 : (z β).symm w = y := by rw [← h3, (z β).left_inv hy.2]
    exact ⟨h3 ▸ (z β).map_source hy.2, h4 ▸ hy, h4 ▸ h1, h4 ▸ h2⟩
  refine ⟨Γ, z, hΓe.trans (inter_subset_inter_right _ inter_subset_left), fun y hy hy0 => ?_,
    fun β => ⟨transHomeomorph_affine_mem_maximalAtlas (hχ β) _ _, hχP β, ?_, fun w hw =>
      (hz β w (mem_closedBall_zero_iff.1 hw)).1, fun w hw => ?_⟩⟩
  · have h1 := fun β => (hΓl y β).symm.trans (congrFun hy0 β)
    exact ⟨hl ▸ (div_eq_zero_iff.1 (h1 false)).resolve_right hR,
      hl' ▸ (div_eq_zero_iff.1 (h1 true)).resolve_right hR⟩
  · have h5 := congrFun (hχe β (P β) (hχP β)).2 (l β)
    rw [update_self, hiP, hl0] at h5
    rw [hzχ, ← h5, mul_zero]
  · obtain ⟨-, h1, h2⟩ := hz β w hw
    exact ⟨interior_subset h1.1, h2⟩

/-- **Coordinates at a node** of a fibre. -/
theorem exists_nodeCoordinates [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E]
    (hπ : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π)
    (hnode : ∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x) ∨
      StableNodalCurve.IsNodeProjection π x)
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) i)
    (hglue : ∀ x y, i x = i y ↔ C.toGlued x = C.toGlued y) (hrange : range i = π ⁻¹' {b₀})
    (k₀ : Fin C.nodes) {N : Bool → Set C.carrier}
    (hN : ∀ β, N β ∈ 𝓝 (specialPoint C (.inl (k₀, β)))) {O : Set E}
    (hO : O ∈ 𝓝 (i (specialPoint C (.inl (k₀, false))))) :
    ∃ (Γ : PlumbingChart (Fin (d + 1) → ℂ) π b₀) (z : Bool → OpenPartialHomeomorph C.carrier ℂ),
      Γ.source ⊆ O ∧ (∀ y ∈ Γ.source, Γ.val y = 0 →
        ¬ Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π y)) ∧
      ∀ β, z β ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier ∧
        specialPoint C (.inl (k₀, β)) ∈ (z β).source ∧ z β (specialPoint C (.inl (k₀, β))) = 0 ∧
        closedBall 0 1 ⊆ (z β).target ∧ ∀ w, ‖w‖ ≤ 1 → (z β).symm w ∈ N β ∧
          i ((z β).symm w) ∈ Γ.source ∧ Γ.val (i ((z β).symm w)) = Pi.single β w := by
  set x : Bool → C.carrier := fun β => specialPoint C (.inl (k₀, β))
  have hpair : s(x false, x true) ∈ C.nodePairs := specialPoint_mem_nodePairs C k₀ false
  have hcrit := mt (surjective_mfderiv_iff_notMem_branchSet hπ hnode hi hglue hrange (x false)).1
    (not_not.2 (mem_branchSet_iff.2 ⟨_, hpair, Sym2.mem_mk_left _ _⟩))
  obtain ⟨e, he, c, hc, k, hxe, hmaps, h⟩ := (hnode (i (x false))).resolve_left hcrit
  have hcrit' := fun y hy => surjective_mfderiv_iff_of_nodeChart he hc hmaps h (y := y) hy (hπ y)
  obtain ⟨hk, hd⟩ := not_not.1 (mt (hcrit' _ hxe).2 hcrit)
  obtain ⟨P, hP, hiP, hΓ⟩ := exists_scaledAxes he hmaps h hi hglue hrange hxe hk hd
  -- the two branches
  have hx : ∀ y, i y = i (x false) → y = x false ∨ y = x true := fun y hy => by
    refine (toGlued_eq_iff.1 ((hglue _ _).1 hy)).imp_right fun hyx => ?_
    have h1 := eq_of_mem_nodePairs hyx hpair (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    rw [Sym2.eq_swap] at h1
    exact Sym2.congr_right.1 h1
  obtain hPx | hPx : (∀ β, P β = x β) ∨ ∀ β, P β = x !β := by
    have h0 : P false ≠ P true := hP.ne (by simp)
    rcases hx _ (hiP false) with h1 | h1 <;> rcases hx _ (hiP true) with h2 | h2
    · exact (h0 (h1.trans h2.symm)).elim
    · exact Or.inl fun β => by cases β <;> assumption
    · exact Or.inr fun β => by cases β <;> assumption
    · exact (h0 (h1.trans h2.symm)).elim
  · obtain ⟨Γ, z, h1, h2, h3⟩ := hΓ N (fun β => by rw [hPx]; exact hN β)
      (fun y hy => (hx y hy).elim (fun h => ⟨false, by rw [hPx, h]⟩) fun h =>
        ⟨true, by rw [hPx, h]⟩) O hO
    refine ⟨Γ, z, h1.trans inter_subset_right, fun y hy hy0 hs =>
      (hcrit' y (h1 hy).1).1 hs (h2 y hy hy0), fun β => ?_⟩
    rw [show specialPoint C (.inl (k₀, β)) = P β from (hPx β).symm]
    exact h3 β
  · obtain ⟨Γ, z, h1, h2, h3⟩ := hΓ (fun β => N !β) (fun β => by rw [hPx]; exact hN !β)
      (fun y hy => (hx y hy).elim (fun h => ⟨true, by rw [hPx, h]; rfl⟩) fun h =>
        ⟨false, by rw [hPx, h]; rfl⟩) O hO
    refine ⟨Γ.swap, fun β => z !β, h1.trans inter_subset_right, fun y hy hy0 hs =>
      (hcrit' y (h1 hy).1).1 hs (h2 y hy (funext fun β => ?_)), fun β => ?_⟩
    · simpa [PlumbingChart.val, PlumbingChart.swap] using congrFun hy0 !β
    · obtain ⟨h4, h5, h6, h7, h8⟩ := h3 !β
      rw [show specialPoint C (.inl (k₀, β)) = P !β by rw [hPx, Bool.not_not]]
      refine ⟨h4, h5, h6, h7, fun w hw => ?_⟩
      obtain ⟨h9, h10, h11⟩ := h8 w hw
      refine ⟨by simpa using h9, h10, funext fun β' => (congrFun h11 !β').trans ?_⟩
      cases β <;> cases β' <;> simp

end StableMappingClass.Moduli
