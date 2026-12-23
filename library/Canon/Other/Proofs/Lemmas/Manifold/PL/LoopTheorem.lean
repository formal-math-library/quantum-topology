import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.RimWalk
import Canon.Other.Proofs.Lemmas.Manifold.PL.Separate
import Canon.Other.Proofs.Lemmas.Manifold.PL.Top
import Canon.Other.Proofs.Lemmas.Manifold.PL.Transversal

/-!
# The loop theorem for polyhedra

A singular disc in a polyhedral 3-manifold with essential rim in the boundary is lifted up a tower
of double covers of neighbourhoods of its image, each step leaving fewer coincidences among finitely
many points that follow its fibres. At the top every cocycle is a coboundary and an embedded disc
exists; on each step down a transversal singular disc is cut and pasted into an embedded one.
-/

open Set Topology Geometry
open Canon.TriangleSurface

namespace Canon

universe u v

/-- A disc with essential rim in a double cover gives one below. -/
theorem exists_isPLDiscIn_of_doubleCover {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type v} [TopologicalSpace Y] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) {V : Finset E}
    (hV : ∀ s ∈ K.faces, s ⊆ V) {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c) {R : Set E}
    (hR : ∃ U, IsOpen U ∧ R = plBoundary 3 K.space ∩ U) (ρ : C(R, Y))
    {R' : Set (E × (V × ZMod 2 → ℝ))}
    (hR' : R' = (DoubleCover.complex V hc hV).space ∩ Prod.fst ⁻¹' R) (ρ' : C(R', Y))
    (hρ' : ∀ z, ρ' z = ρ ⟨z.1.1, ((hR'.subset z.2) : _ ∧ _).2⟩) {j : (Fin 2 → ℝ) → _}
    (hj : IsPLDiscIn (DoubleCover.complex V hc hV).space R' j)
    (hess : IsEssential R' ρ' (j '' plSphere 1)) :
    ∃ j, IsPLDiscIn K.space R j ∧ IsEssential R ρ (j '' plSphere 1) := by
  classical
  subst hR'
  obtain ⟨K', hK', hspace, T, σ, φ, y₀, hT, hl⟩ :=
    exists_isTransversalDisc hK hX hV hc hR ρ ρ' hρ' hj hess
  obtain ⟨U, hU, hRU⟩ := hR
  rw [← hspace]
  exact hT.exists_isPLDiscIn hK' (hspace.symm ▸ hX) hU (by rw [hRU, inter_comm, hspace]) hl

/-- The induction of the tower: a bound on the coincidences among points following the fibres. -/
theorem exists_isPLDiscIn_of_coincidences_le {Y : Type v} [TopologicalSpace Y] (n : ℕ) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {K : SimplicialComplex ℝ E}, K.faces.Finite → IsPLManifoldSet 3 K.space →
      ∀ {V : Set E}, IsOpen V → ∀ (ρ : C((plBoundary 3 K.space ∩ V : Set E), Y))
        {f : (Fin 2 → ℝ) → E}, IsPiecewiseAffineOn f (plBall 2) → MapsTo f (plBall 2) K.space →
      ∀ (hrim : ∀ w : plSphere 1, f w ∈ plBoundary 3 K.space ∩ V),
        (∀ δ : C(plSphere 1, Y), (∀ w, δ w = ρ ⟨f w, hrim w⟩) → ¬ δ.Nullhomotopic) →
      ∀ Z : Finset (Fin 2 → ℝ), ↑Z ⊆ plBall 2 → FollowsFibres f (plBall 2) Z →
        (coincidences f Z).ncard ≤ n →
        ∃ j, IsPLDiscIn K.space (plBoundary 3 K.space ∩ V) j ∧
          IsEssential (plBoundary 3 K.space ∩ V) ρ (j '' plSphere 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ K hK hX V hV ρ f hf hfm hrim hne Z hZD hZ hn
  classical
  obtain ⟨K₁, O, hK₁, hX₁, hsub, hfm₁, hbd, hO, hfO, hbdO, hcob⟩ :=
    exists_neighbourhood hK hX hf hfm
  have hR₁ : plBoundary 3 K₁.space ∩ (V ∩ O) ⊆ plBoundary 3 K.space ∩ V :=
    fun x hx ↦ ⟨hbdO ⟨hx.1, hx.2.2⟩, hx.2.1⟩
  let ρ₁ : C((plBoundary 3 K₁.space ∩ (V ∩ O) : Set E), Y) :=
    ρ.comp ⟨Set.inclusion hR₁, continuous_inclusion hR₁⟩
  have hsph : plSphere 1 ⊆ plBall 2 := fun w hw ↦ hw.1
  have hrim₁ : ∀ w : plSphere 1, f w ∈ plBoundary 3 K₁.space ∩ (V ∩ O) := fun w ↦
    ⟨hbd ⟨(hrim w).1, hfm₁ (hsph w.2)⟩, (hrim w).2, hfO (mem_image_of_mem f (hsph w.2))⟩
  -- a disc of the neighbourhood serves
  suffices h : ∃ j, IsPLDiscIn K₁.space (plBoundary 3 K₁.space ∩ (V ∩ O)) j ∧
      IsEssential (plBoundary 3 K₁.space ∩ (V ∩ O)) ρ₁ (j '' plSphere 1) by
    obtain ⟨j, hj, hrimR, hess⟩ := h
    refine ⟨j, ⟨hj.isPiecewiseAffineOn, hj.injOn, fun w hw ↦ hsub (hj.mapsTo hw), ?_,
      hrimR.trans hR₁⟩, hrimR.trans hR₁, hess⟩
    refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦
      ⟨image_mono hsph hx, (hR₁ (hrimR hx)).1⟩
    obtain ⟨w, hw, rfl⟩ := hx.1
    exact hj.inter_plBoundary.subset ⟨hx.1, hbd ⟨hx.2, hj.mapsTo hw⟩⟩
  have hne₁ : ∀ δ : C(plSphere 1, Y), (∀ w, δ w = ρ₁ ⟨f w, hrim₁ w⟩) → ¬ δ.Nullhomotopic :=
    fun δ hδ ↦ hne δ hδ
  by_cases htop : ∀ K₂ : SimplicialComplex ℝ E, K₂.faces.Finite → IsSubdivision K₂ K₁ →
      ∀ c, IsEdgeCocycle K₂ c →
        ∃ φ : E → ZMod 2, ∀ s ∈ K₂.faces, ∀ a ∈ s, ∀ b ∈ s, c a b = φ a + φ b
  · -- the top of the tower
    obtain ⟨K₂, y₀, l, hK₂, hsub₂, hl, hprod⟩ := exists_walk_of_rim hK₁ hf hfm₁ ρ₁ hrim₁ hne₁
    have htop₂ : ∀ K₃, IsSubdivision K₃ K₂ → IsSubdivision K₃ K₁ := fun K₃ h₃ ↦
      ⟨h₃.space_eq.trans hsub₂.space_eq, fun s hs ↦
        let ⟨t, ht, hst⟩ := h₃.exists_face s hs
        let ⟨u, hu, htu⟩ := hsub₂.exists_face t ht
        ⟨u, hu, hst.trans (convexHull_min htu (convex_convexHull ℝ _))⟩⟩
    obtain ⟨j, hj, hess⟩ := exists_disc_of_walk hK₂ (hsub₂.space_eq.symm ▸ hX₁)
      (fun K₃ hK₃ h₃ ↦ htop K₃ hK₃ (htop₂ K₃ h₃))
      ⟨V ∩ O, hV.inter hO, by rw [hsub₂.space_eq]⟩ ρ₁ l hl hprod
    exact ⟨j, hsub₂.space_eq ▸ hj, hess⟩
  -- a step up
  push Not at htop
  obtain ⟨K₂, hK₂, hsub₂, c, hc, hnc⟩ := htop
  have hX₂ : IsPLManifoldSet 3 K₂.space := hsub₂.space_eq.symm ▸ hX₁
  let W₀ : Finset E := hK₂.toFinset.biUnion id
  have hV₂ : ∀ s ∈ K₂.faces, s ⊆ W₀ := fun s hs x hx ↦
    Finset.mem_biUnion.2 ⟨s, hK₂.mem_toFinset.2 hs, hx⟩
  obtain ⟨hXW, hbdW⟩ := DoubleCover.isPLManifoldSet_and_plBoundary hc hV₂ hK₂ hX₂
  let a : Fin 2 → ℝ := ![1, 1]
  have ha : a ∈ plBall 2 := Fin.forall_fin_two.2 (by simp [a])
  obtain ⟨e, he, hea⟩ := (DoubleCover.image_fst hc hV₂).symm.subset
    (hsub₂.space_eq.symm.subset (hfm₁ ha))
  have hconv : Convex ℝ (plBall 2) := convex_plBall 2
  obtain ⟨g, hg, hgm, hgf, -⟩ := DoubleCover.exists_lift hc hV₂ hK₂ hconv hf
    (fun w hw ↦ hsub₂.space_eq.symm.subset (hfm₁ hw)) ha he hea
  obtain ⟨hZg, hsubc, hfac⟩ := hZ.lift hc hV₂ hK₂ hg.1 hgm hgf hZD
  have hfin : (coincidences f Z).Finite :=
    (Z ×ˢ Z).finite_toSet.subset fun p hp ↦ Finset.mem_product.2 ⟨hp.1, hp.2.1⟩
  have hlt : (coincidences g Z).ncard < (coincidences f Z).ncard := by
    refine ncard_lt_ncard ⟨hsubc, fun h ↦ ?_⟩ hfin
    have hcpt : IsCompact (plBall 2) := isCompact_plBall 2
    obtain ⟨σ, hσc, hσ⟩ := exists_continuousOn_factor hcpt hf.1 hg.1 (hfac h)
    obtain ⟨φ, hφ⟩ := DoubleCover.exists_coboundary_of_section hc hV₂ hK₂ hσc
      (by rintro _ ⟨w, hw, rfl⟩; rw [hσ w hw]; exact hgm hw)
      (by rintro _ ⟨w, hw, rfl⟩; rw [hσ w hw]; exact hgf w hw)
    obtain ⟨ψ, hψ⟩ := hcob K₂ hK₂ hsub₂ c hc φ hφ
    obtain ⟨s, hs, x, hx, y, hy, hxy⟩ := hnc ψ
    exact hxy (hψ s hs x hx y hy)
  let W := (DoubleCover.complex W₀ hc hV₂).space
  have hR₂ : plBoundary 3 W ∩ Prod.fst ⁻¹' (V ∩ O) =
      W ∩ Prod.fst ⁻¹' (plBoundary 3 K₁.space ∩ (V ∩ O)) := by
    rw [hbdW, hsub₂.space_eq, preimage_inter (t := V ∩ O), inter_assoc]
  have hfst : ∀ z ∈ plBoundary 3 W ∩ Prod.fst ⁻¹' (V ∩ O),
      z.1 ∈ plBoundary 3 K₁.space ∩ (V ∩ O) := fun z hz ↦
    (hR₂.subset hz).2
  let ρ₂ : C((plBoundary 3 W ∩ Prod.fst ⁻¹' (V ∩ O) : Set _), Y) :=
    ρ₁.comp ⟨fun z ↦ ⟨z.1.1, hfst z.1 z.2⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  have hrim₂ : ∀ w : plSphere 1, g w ∈ plBoundary 3 W ∩ Prod.fst ⁻¹' (V ∩ O) := fun w ↦ by
    refine hR₂.superset ⟨hgm (hsph w.2), ?_⟩
    rw [mem_preimage, hgf w (hsph w.2)]
    exact hrim₁ w
  obtain ⟨j, hj, hess⟩ := ih _ (lt_of_lt_of_le hlt hn) (DoubleCover.finite_faces hc hV₂ hK₂) hXW
    ((hV.inter hO).preimage continuous_fst) ρ₂ hg hgm hrim₂
    (fun δ hδ ↦ hne₁ δ fun w ↦ (hδ w).trans (congrArg ρ₁ (Subtype.ext (hgf w (hsph w.2)))))
    Z hZD hZg le_rfl
  obtain ⟨j, hj, hess⟩ := exists_isPLDiscIn_of_doubleCover hK₂ hX₂ hV₂ hc
    ⟨V ∩ O, hV.inter hO, by rw [hsub₂.space_eq]⟩ ρ₁ hR₂ ρ₂ (fun z ↦ rfl) hj hess
  exact ⟨j, hsub₂.space_eq ▸ hj, hess⟩

/-- The loop theorem for polyhedra: a piecewise-affine singular disc of a polyhedral 3-manifold
whose rim lies in an open part of the boundary and is not null-homotopic under a map of that part
gives an embedded disc, proper, whose rim is essential for the map. -/
theorem exists_isPLDiscIn_isEssential {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type v} [TopologicalSpace Y] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) {V : Set E} (hV : IsOpen V)
    (ρ : C((plBoundary 3 K.space ∩ V : Set E), Y)) {f : (Fin 2 → ℝ) → E}
    (hf : IsPiecewiseAffineOn f (plBall 2)) (hfm : MapsTo f (plBall 2) K.space)
    (hrim : ∀ w : plSphere 1, f w ∈ plBoundary 3 K.space ∩ V)
    (hne : ∀ δ : C(plSphere 1, Y), (∀ w, δ w = ρ ⟨f w, hrim w⟩) → ¬ δ.Nullhomotopic) :
    ∃ j, IsPLDiscIn K.space (plBoundary 3 K.space ∩ V) j ∧
      IsEssential (plBoundary 3 K.space ∩ V) ρ (j '' plSphere 1) := by
  classical
  obtain ⟨T, hT, hTspace, hTaff⟩ := exists_complex_affineOn hf
  obtain ⟨Z, hZ⟩ := exists_followsFibres hT hTaff
  rw [hTspace] at hZ
  refine exists_isPLDiscIn_of_coincidences_le _ hK hX hV ρ hf hfm hrim hne
    (Z.filter (· ∈ plBall 2)) (fun x hx ↦ (Finset.mem_filter.1 hx).2) (fun x hx y hy hxy ↦ ?_)
    le_rfl
  obtain ⟨C, hC, hCD, hCf, hmem, p, hp, h₁, h₂⟩ := hZ x hx y hy hxy
  exact ⟨C, hC, hCD, hCf, hmem, p, hp, Finset.mem_filter.2 ⟨h₁, (hCD hp).1⟩,
    Finset.mem_filter.2 ⟨h₂, (hCD hp).2⟩⟩

end Canon
