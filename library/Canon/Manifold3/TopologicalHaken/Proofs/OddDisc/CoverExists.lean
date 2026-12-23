/-
A compressible boundary gives an odd disc in a cover with at most two sheets.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.Cover
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.CoverLift

/-!
# A compressible boundary and odd discs in double covers

By the loop theorem a compressible boundary of a polyhedral orientable three-manifold bounds a disc
with essential rim.  A rim that bounds no chain of the boundary mod two is odd for some map of the
boundary to the circle.  One that does has two sides, neither a disc; a cocycle that is a coboundary
on neither side gives a double cover in which the lifted rim bounds no chain, so the lifted disc is
odd there.  The cover may be changed by any cocycle that is a coboundary on the boundary.

## Main results

* `NormalSurfaces.Haken.exists_oddDisc_or_doubleCover`.
-/

open Set Geometry Topology
open Canon Canon.TriangleSurface Canon.DoubleCover
open scoped unitInterval

namespace NormalSurfaces.Haken

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The rim of a disc is a cycle. -/
theorem edgeSum_boundary_eq_zero [DecidableEq E] {S D : Finset (Finset E)} {l : List E}
    (hl : IsRim D l) (hZS : TriangleSurface.boundary D ⊆ edges S) (v : E) :
    edgeSum (TriangleSurface.boundary D) (fun _ => 1) v = 0 := by
  set Z := TriangleSurface.boundary D
  have hset : ((cyclicPairs l).map fun p => ({p.1, p.2} : Finset E)).toFinset = Z :=
    hl.toFinset_eq
  have h := edgeSum_cycle_eq_zero hl.nodup hl.three_le (hset.symm ▸ hZS) v
  simp only [hset] at h
  rw [edgeSum] at h ⊢
  refine Eq.trans ?_ h
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨⟨hZS h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A circle of a closed surface that bounds a chain has a side at each of its two triangles at
an edge. -/
theorem exists_two_sides [DecidableEq E] {S Z : Finset (Finset E)} (hS : IsSurface S)
    (hS0 : TriangleSurface.boundary S = ∅) (hcirc : IsCircuit Z) (hZS : Z ⊆ edges S)
    (hR₀ : ∃ R, ∀ e ∈ edges S, coboundary S R e = if e ∈ Z then 1 else 0) {e₁ : Finset E}
    (he₁ : e₁ ∈ Z) :
    ∃ (a₁ b₁ : Finset E) (A B : Finset (Finset E)), a₁ ≠ b₁ ∧
      S.filter (e₁ ⊆ ·) = {a₁, b₁} ∧
      (A ⊆ S ∧ a₁ ∈ A ∧ IsSurface A ∧ TriangleSurface.IsConnected A ∧
        TriangleSurface.boundary A = Z) ∧
      B ⊆ S ∧ b₁ ∈ B ∧ IsSurface B ∧ TriangleSurface.IsConnected B ∧
        TriangleSurface.boundary B = Z := by
  obtain ⟨R₀, hR₀⟩ := hR₀
  obtain ⟨a₁, b₁, hab₁, hpair₁⟩ := Finset.card_eq_two.1
    (show (S.filter (e₁ ⊆ ·)).card = 2 from degree_eq_two_of_closed hS hS0 (hZS he₁))
  have hflip : ∀ e ∈ edges S, ∀ R : Finset E → ZMod 2,
      coboundary S (fun t => R t + 1) e = coboundary S R e := fun e he R => by
    rw [coboundary, coboundary, Finset.sum_add_distrib, Finset.sum_const, ← degree,
      degree_eq_two_of_closed hS hS0 he, two_nsmul, CharTwo.add_self_eq_zero, add_zero]
  obtain ⟨R₁, hR₁, hs1⟩ : ∃ R : Finset E → ZMod 2,
      (∀ e ∈ edges S, coboundary S R e = if e ∈ Z then 1 else 0) ∧ R a₁ = 1 := by
    by_cases h : R₀ a₁ = 1
    · exact ⟨R₀, hR₀, h⟩
    · refine ⟨fun t => R₀ t + 1, fun e he => (hflip e he R₀).trans (hR₀ e he), ?_⟩
      exact (by decide : ∀ r : ZMod 2, r ≠ 1 → r + 1 = 1) _ h
  have ha₁ := Finset.mem_filter.1 (hpair₁ ▸ Finset.mem_insert_self a₁ {b₁} :
    a₁ ∈ S.filter (e₁ ⊆ ·))
  have hb₁ := Finset.mem_filter.1 (hpair₁ ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self b₁) : b₁ ∈ S.filter (e₁ ⊆ ·))
  have ht1 : R₁ b₁ + 1 = 1 := by
    have h := hR₁ e₁ (hZS he₁)
    rw [if_pos he₁, coboundary, hpair₁, Finset.sum_pair hab₁, hs1, add_comm] at h
    exact h
  obtain ⟨A, hA₁, haA, -, hA, hAc, hAb⟩ :=
    exists_circuit_side hS hS0 hcirc hR₁ ha₁.1 hs1 he₁ ha₁.2
  obtain ⟨B, hB₁, hbB, -, hB, hBc, hBb⟩ := exists_circuit_side hS hS0 hcirc
    (fun e he => (hflip e he R₁).trans (hR₁ e he)) hb₁.1 ht1 he₁ hb₁.2
  exact ⟨a₁, b₁, A, B, hab₁, hpair₁,
    ⟨hA₁.trans (Finset.filter_subset _ _), haA, hA, hAc, hAb⟩,
    hB₁.trans (Finset.filter_subset _ _), hbB, hB, hBc, hBb⟩

/-- A cocycle is a coboundary on the edges of a set of triangles. -/
def IsCoboundaryOn [DecidableEq E] (X : Finset (Finset E)) (c : E → E → ZMod 2) : Prop :=
  ∃ φ : E → ZMod 2, ∀ a b, a ≠ b → {a, b} ∈ edges X → c a b = φ a + φ b

/-- A side of an essential rim is no disc, so some cocycle pulls back to no coboundary on it. -/
theorem exists_not_coboundary_side [DecidableEq E] {K' : SimplicialComplex ℝ E}
    (hK' : K'.faces.Finite) (hX' : IsPLManifoldSet 3 K'.space) (hsub : IsSubdivision K' K)
    {j : (Fin 2 → ℝ) → E} {Z : Finset (Finset E)}
    (hrim : ⋃ e ∈ Z, convexHull ℝ (e : Set E) = j '' plSphere 1)
    (hjR : j '' plSphere 1 ⊆ plBoundary 3 K.space)
    (hess : ¬ ((ContinuousMap.id (plBoundary 3 K.space)).comp
      ⟨inclusion hjR, continuous_inclusion hjR⟩).Nullhomotopic)
    (hcirc : IsCircuit Z) (X : Finset (Finset E))
    (hXS : X ⊆ boundaryTriangles (topFaces hK' 3)) (hXsurf : IsSurface X)
    (hXc : TriangleSurface.IsConnected X) (hXb : TriangleSurface.boundary X = Z) :
    ∃ c, IsEdgeCocycle K c ∧ ¬ IsCoboundaryOn X (pullback K c) := by
  classical
  have hQ := isThreeManifoldComplex_topFaces hK' hX'
  have hlink := hasVertexLinks_topFaces hK' hX'
  by_contra hnone
  push Not at hnone
  have hac : IsAcyclic X := by
    refine isAcyclic_side hQ hlink hXS (hXb.symm ▸ hcirc) fun c hc => ?_
    obtain ⟨c₀, hc₀, ψ, hψ⟩ := exists_pullback_eq hK' hsub (c := c) fun s hs x hx y hy z hz => by
      obtain ⟨q, hq, hsq⟩ := exists_topFace_superset hK' hX' hs
      exact hc q hq x (hsq hx) y (hsq hy) z (hsq hz)
    obtain ⟨φ, hφ⟩ := hnone c₀ hc₀
    refine ⟨fun v => φ v + ψ v, fun a b hab he => ?_⟩
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
    rw [hψ t ((mem_boundaryTriangles_topFaces hK').1 (hXS ht)).1 a (het (by simp)) b
      (het (by simp)), hφ a b hab he]
    ring
  have hXne : (TriangleSurface.boundary X).Nonempty := hXb.symm ▸ hcirc.nonempty
  have hdisc : IsDisc X := ⟨hXsurf, hXc, hXne, (isAcyclic_iff_eulerChar_eq_one hXsurf.card_eq
    hXsurf.degree_le hXc hXne).1 hac⟩
  have hXK : ∀ t ∈ X, t ∈ K'.faces := fun t ht =>
    ((mem_boundaryTriangles_topFaces hK').1 (hXS ht)).1
  obtain ⟨i, hi, hirim⟩ := hdisc.exists_bijOn_plBall (g := id)
    (fun t ht => K'.indep (hXK t ht)) fun s hs t ht => by
      simpa only [image_id, Finset.coe_inter] using
        K'.inter_subset_convexHull (hXK s hs) (hXK t ht)
  simp only [image_id] at hi hirim
  rw [hXb, hrim] at hirim
  -- the rim would die in the boundary
  refine hess ?_
  have hconv := convex_plBall 2
  have : CompactSpace (plBall 2) := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
  have : ContractibleSpace (plBall 2) := hconv.contractibleSpace ⟨0, by simp [plBall]⟩
  set W := ⋃ t ∈ X, convexHull ℝ (t : Set E)
  have hUR : W ⊆ plBoundary 3 K.space := hsub.space_eq ▸ iUnion₂_subset fun t ht =>
    convexHull_subset_plBoundary hK' hX' (hXS ht)
  let e : plBall 2 ≃ₜ (i '' plBall 2 : Set E) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn i (plBall 2) hi.bijOn.injOn)
    ((continuousOn_iff_continuous_domRestrict.1 hi.isPiecewiseAffineOn.1).subtype_mk _)
  have hUi : i '' plBall 2 = W := hi.bijOn.image_eq
  have : ContractibleSpace W :=
    ((Homeomorph.setCongr hUi.symm).trans e.symm).contractibleSpace
  have hrimU : j '' plSphere 1 ⊆ W := by
    rw [← hirim, ← hUi]
    exact image_mono (plSphere_subset_plBall 1)
  exact ((id_nullhomotopic W).comp_left
    ⟨Set.inclusion hrimU, continuous_inclusion hrimU⟩).comp_right
      (⟨Set.inclusion hUR, continuous_inclusion hUR⟩ : C(W, plBoundary 3 K.space))

omit [FiniteDimensional ℝ E] in
/-- One cocycle pulls back to a coboundary on neither side. -/
theorem exists_not_coboundary_both [DecidableEq E] {A B : Finset (Finset E)}
    {cA cB : E → E → ZMod 2} (hcA : IsEdgeCocycle K cA)
    (hcAA : ¬ IsCoboundaryOn A (pullback K cA)) (hcB : IsEdgeCocycle K cB)
    (hcBB : ¬ IsCoboundaryOn B (pullback K cB)) :
    ∃ c, IsEdgeCocycle K c ∧ ¬ IsCoboundaryOn A (pullback K c) ∧
      ¬ IsCoboundaryOn B (pullback K c) := by
  by_cases h₁ : IsCoboundaryOn B (pullback K cA)
  swap
  · exact ⟨cA, hcA, hcAA, h₁⟩
  by_cases h₂ : IsCoboundaryOn A (pullback K cB)
  swap
  · exact ⟨cB, hcB, h₂, hcBB⟩
  refine ⟨cA + cB, fun s hs x hx y hy z hz => ?_, fun ⟨φ, hφ⟩ => ?_, fun ⟨φ, hφ⟩ => ?_⟩
  · simp only [Pi.add_apply, ← hcA s hs x hx y hy z hz, ← hcB s hs x hx y hy z hz]
    ring
  · obtain ⟨ψ, hψ⟩ := h₂
    refine hcAA ⟨fun v => φ v + ψ v, fun a b hab he => ?_⟩
    have := hφ a b hab he
    have h' := hψ a b hab he
    simp only [pullback, Pi.add_apply] at this h' ⊢
    rw [h'] at this
    exact (by decide : ∀ x p q r s : ZMod 2, x + (r + s) = p + q → x = p + r + (q + s))
      _ _ _ _ _ this
  · obtain ⟨ψ, hψ⟩ := h₁
    refine hcBB ⟨fun v => φ v + ψ v, fun a b hab he => ?_⟩
    have := hφ a b hab he
    have h' := hψ a b hab he
    simp only [pullback, Pi.add_apply] at this h' ⊢
    rw [h'] at this
    exact (by decide : ∀ x p q r s : ZMod 2, (r + s) + x = p + q → x = p + r + (q + s))
      _ _ _ _ _ this

section Lifted

variable [DecidableEq E] {K' : SimplicialComplex ℝ E} {W₀ : Finset E} {c : E → E → ZMod 2}
  (hc : IsEdgeCocycle K' c) (hV' : ∀ s ∈ K'.faces, s ⊆ W₀) {Z : Finset (Finset E)}
  {φ₀ : E → ZMod 2}

omit [FiniteDimensional ℝ E] in
open scoped Classical in
include hc hV' in
/-- The lifted rim consists of edges of the lifted boundary. -/
theorem lifted_subset_edges (hK' : K'.faces.Finite) (hZK : ∀ e ∈ Z, e ∈ K'.faces)
    (hZS : Z ⊆ edges (boundaryTriangles (topFaces hK' 3)))
    (hφ₀ : ∀ a b, {a, b} ∈ Z → c a b = φ₀ a + φ₀ b) :
    (Z.image fun e => e.image fun u => liftVertex W₀ u (φ₀ u)) ⊆
      edges (liftTriangles (liftVertex W₀) c (boundaryTriangles (topFaces hK' 3))) := by
  have hinjZ : ∀ e ∈ Z, InjOn (fun u => liftVertex W₀ u (φ₀ u)) e := fun e he a ha b _ h =>
    (liftVertex_inj (hV' e (hZK e he) ha) h).1
  intro f hf
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨hc2, t, ht, het⟩ := TriangleSurface.mem_edges.1 (hZS he)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc2
  refine TriangleSurface.mem_edges.2 ⟨(Finset.card_image_of_injOn (hinjZ _ he)).trans hc2,
    liftSimplex (liftVertex W₀) c t a (φ₀ a), ?_, fun x hx => ?_⟩
  · exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2
      ⟨(a, φ₀ a), Finset.mem_product.2 ⟨het (by simp), Finset.mem_univ _⟩, rfl⟩⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨u, het hu, ?_⟩
    have haa : c a a = 0 :=
      hc.self_eq_zero ((mem_boundaryTriangles_topFaces hK').1 ht).1 (het (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · rw [haa, add_zero]
    · rw [hφ₀ a u he, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

omit [FiniteDimensional ℝ E] in
open scoped Classical in
include hV' in
/-- The lifted rim is a cycle. -/
theorem edgeSum_lifted_eq_zero (hZK : ∀ e ∈ Z, e ∈ K'.faces)
    (heven : ∀ v, edgeSum Z (fun _ => 1) v = 0) (φ₀ : E → ZMod 2) (v : E × (W₀ × ZMod 2 → ℝ)) :
    edgeSum (Z.image fun e => e.image fun u => liftVertex W₀ u (φ₀ u)) (fun _ => 1) v = 0 := by
  rw [edgeSum]
  by_cases hv : ∃ u, (∃ e ∈ Z, u ∈ e) ∧ liftVertex W₀ u (φ₀ u) = v
  swap
  · refine Finset.sum_eq_zero fun f hf => absurd ?_ hv
    obtain ⟨hf, hvf⟩ := Finset.mem_filter.1 hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨u, hu, hu'⟩ := Finset.mem_image.1 hvf
    exact ⟨u, ⟨e, he, hu⟩, hu'⟩
  obtain ⟨u, ⟨e₂, he₂, hue₂⟩, rfl⟩ := hv
  have hu : u ∈ W₀ := hV' e₂ (hZK e₂ he₂) hue₂
  have hfil : (Z.image fun e => e.image fun u => liftVertex W₀ u (φ₀ u)).filter
      (liftVertex W₀ u (φ₀ u) ∈ ·) =
      (Z.filter (u ∈ ·)).image fun e => e.image fun u => liftVertex W₀ u (φ₀ u) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hm⟩
      obtain ⟨w, hw, hwu⟩ := Finset.mem_image.1 hm
      exact ⟨e, ⟨he, (liftVertex_inj hu hwu.symm).1 ▸ hw⟩, rfl⟩
    · rintro ⟨e, ⟨he, hue⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, Finset.mem_image_of_mem _ hue⟩
  have hback : ∀ e ∈ Z, (e.image fun u => liftVertex W₀ u (φ₀ u)).image Prod.fst = e :=
    fun e _ => by
    rw [Finset.image_image]
    exact Finset.image_id
  rw [hfil, Finset.sum_image fun e he e' he' h => by
    rw [← hback e (Finset.mem_filter.1 he).1, ← hback e' (Finset.mem_filter.1 he').1, h]]
  exact heven u

end Lifted

/-- An odd rim of a lifted disc over a subdivision is one over the complex. -/
theorem exists_oddDisc_of_lift (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) {K' : SimplicialComplex ℝ E} (hsub : IsSubdivision K' K)
    (hK' : K'.faces.Finite) (hX' : IsPLManifoldSet 3 K'.space) {c' : E → E → ZMod 2}
    (hc' : IsEdgeCocycle K c') {V W₀ : Finset E} (hV : ∀ s ∈ K.faces, s ⊆ V)
    (hV' : ∀ s ∈ K'.faces, s ⊆ W₀) {U : Set E} {j : (Fin 2 → ℝ) → E}
    (hj : IsPLDiscIn K.space (plBoundary 3 K.space) j)
    (hjR : j '' plSphere 1 ⊆ plBoundary 3 K.space) (hjU : ∀ x ∈ j '' plSphere 1, x ∈ U)
    {J : (Fin 2 → ℝ) → E × (W₀ × ZMod 2 → ℝ)} (hJ : IsPiecewiseAffineOn J (plBall 2))
    (hJm : MapsTo J (plBall 2) (complex W₀ (isEdgeCocycle_pullback hsub hc') hV').space)
    (hJf : ∀ x ∈ plBall 2, (J x).1 = j x) {Z' : Finset (Finset (E × (W₀ × ZMod 2 → ℝ)))}
    (hrim' : ⋃ f ∈ Z', convexHull ℝ (f : Set _) = J '' plSphere 1)
    {θ : E × (W₀ × ZMod 2 → ℝ) → ℂ}
    (hθ : ContinuousOn θ (plBoundary 3 (complex W₀ (isEdgeCocycle_pullback hsub hc') hV').space))
    (hθ0 : ∀ x, θ x ≠ 0)
    (hroot : ¬ ∃ h : E × (W₀ × ZMod 2 → ℝ) → ℂ,
      ContinuousOn h (⋃ f ∈ Z', convexHull ℝ (f : Set _)) ∧
        ∀ x ∈ ⋃ f ∈ Z', convexHull ℝ (f : Set _), h x ^ 2 = θ x) :
    ∃ (θ : E × (V × ZMod 2 → ℝ) → ℂ) (j : (Fin 2 → ℝ) → E × (V × ZMod 2 → ℝ)),
      ContinuousOn θ (plBoundary 3 (complex V hc' hV).space) ∧ (∀ x, θ x ≠ 0) ∧
      IsPLDiscIn (complex V hc' hV).space (plBoundary 3 (complex V hc' hV).space) j ∧
      (∀ x ∈ j '' plSphere 1, x.1 ∈ U) ∧
      ¬ ∃ h, ContinuousOn h (j '' plSphere 1) ∧ ∀ x ∈ j '' plSphere 1, h x ^ 2 = θ x := by
  classical
  set hc'' := isEdgeCocycle_pullback hsub hc'
  obtain ⟨hXW, hbdW⟩ := isPLManifoldSet_and_plBoundary hc'' hV' hK' hX'
  -- the cover of the complex
  obtain ⟨g, hg, hgb, hgf⟩ := exists_coverMap hK' hsub hc' hV hV'
  set W := (complex V hc' hV).space
  set W' := (complex W₀ hc'' hV').space
  have hWc : IsCompact W' := (finite_faces hc'' hV' hK').isCompact_biUnion fun t _ =>
    t.finite_toSet.isCompact_convexHull ℝ
  have : CompactSpace W' := isCompact_iff_compactSpace.1 hWc
  let eg : W' ≃ₜ W := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hgb.bijective)
    ((continuousOn_iff_continuous_domRestrict.1 hg.1).subtype_mk fun z => hgb.mapsTo z.2)
  obtain ⟨hXV, hbdV⟩ := isPLManifoldSet_and_plBoundary hc' hV hK hX
  let θ₀ : E × (V × ZMod 2 → ℝ) → ℂ := fun y => if h : y ∈ W then θ (eg.symm ⟨y, h⟩) else 1
  have hegfst : ∀ y : W, ((eg.symm y : W') : E × (W₀ × ZMod 2 → ℝ)).1 =
      (y.1 : E × (V × ZMod 2 → ℝ)).1 := fun y => by
    obtain ⟨z, rfl⟩ := eg.surjective y
    rw [eg.symm_apply_apply]
    exact (hgf z z.2).symm
  refine ⟨θ₀, g ∘ J, ?_, fun y => ?_, ⟨hg.comp hJ hJm, ?_, hgb.mapsTo.comp hJm, ?_, ?_⟩, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hm : ∀ y : plBoundary 3 W, ((eg.symm ⟨y, y.2.1⟩ : W') : E × _) ∈ plBoundary 3 W' :=
      fun y => hbdW.symm.subset ⟨(eg.symm ⟨y, y.2.1⟩).2, by
        rw [mem_preimage, hegfst, hsub.space_eq]
        exact (hbdV.subset y.2).2⟩
    refine ((continuousOn_iff_continuous_domRestrict.1 hθ).comp (Continuous.subtype_mk
      (continuous_subtype_val.comp (eg.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun y : plBoundary 3 W => y.2.1))) hm)).congr
      fun y => ?_
    simp [θ₀, Set.domRestrict, dif_pos y.2.1]
  · simp only [θ₀]
    split_ifs
    exacts [hθ0 _, one_ne_zero]
  · exact fun x hx x' hx' h => hj.injOn hx hx' (by
      rw [← hJf x hx, ← hJf x' hx', ← hgf _ (hJm hx), ← hgf _ (hJm hx')]
      exact congrArg Prod.fst h)
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have hjx : j x ∈ plBoundary 3 K.space := by
        have := (hbdV.subset hy).2
        rwa [mem_preimage, Function.comp_apply, hgf _ (hJm hx), hJf x hx] at this
      obtain ⟨x', hx', hxe⟩ := hj.inter_plBoundary.subset ⟨mem_image_of_mem j hx, hjx⟩
      exact ⟨x', hx', by rw [hj.injOn (plSphere_subset_plBall 1 hx') hx hxe]⟩
    · rintro ⟨x, hx, rfl⟩
      have hxb := plSphere_subset_plBall 1 hx
      refine ⟨mem_image_of_mem _ hxb, hbdV.symm.subset ⟨hgb.mapsTo (hJm hxb), ?_⟩⟩
      rw [mem_preimage, Function.comp_apply, hgf _ (hJm hxb), hJf x hxb]
      exact hjR (mem_image_of_mem j hx)
  · rintro _ ⟨x, hx, rfl⟩
    have hxb := plSphere_subset_plBall 1 hx
    refine hbdV.symm.subset ⟨hgb.mapsTo (hJm hxb), ?_⟩
    rw [mem_preimage, Function.comp_apply, hgf _ (hJm hxb), hJf x hxb]
    exact hjR (mem_image_of_mem j hx)
  · rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, hgf _ (hJm (plSphere_subset_plBall 1 hx)),
      hJf x (plSphere_subset_plBall 1 hx)]
    exact hjU _ (mem_image_of_mem j hx)
  · rintro ⟨h, hh, hsq⟩
    have hJs : J '' plSphere 1 ⊆ W' := by
      rintro _ ⟨x, hx, rfl⟩
      exact hJm (plSphere_subset_plBall 1 hx)
    refine hroot ⟨h ∘ g, ?_, fun z hz => ?_⟩
    · rw [hrim']
      exact hh.comp (hg.1.mono hJs) fun z ⟨x, hx, hxz⟩ => ⟨x, hx, congrArg g hxz⟩
    · rw [hrim'] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hxW : J x ∈ W' := hJm (plSphere_subset_plBall 1 hx)
      refine (hsq _ (mem_image_of_mem _ hx)).trans ?_
      simp only [θ₀, Function.comp_apply, dif_pos (hgb.mapsTo hxW)]
      rw [show (⟨g (J x), hgb.mapsTo hxW⟩ : W) = eg ⟨J x, hxW⟩ from rfl, eg.symm_apply_apply]

/-- **A compressible boundary gives an odd disc.**  A closed curve in an open part of the boundary
of a polyhedral orientable three-manifold which dies in the whole and not in the boundary gives a
piecewise linear disc whose rim lies over this part and has no square root of a nowhere zero
function of the boundary, either in the manifold itself or in the double cover of every cocycle with
a certain class on the boundary, which is not zero. -/
theorem exists_oddDisc_or_doubleCover [DecidableEq E] (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) {M : Type*} [TopologicalSpace M]
    (hM : IsOrientableManifold 3 M) {ρ : E → M} (hρ : ContinuousOn ρ K.space)
    (hρi : InjOn ρ K.space) {U : Set E} (hU : IsOpen U)
    {γ : C(Circle, plBoundary 3 K.space)} (hγU : ∀ z, (γ z : E) ∈ U) (hγ : ¬ γ.Nullhomotopic)
    (hnull : ((⟨Set.inclusion fun _ hx => hx.1, continuous_inclusion _⟩ :
      C(plBoundary 3 K.space, K.space)).comp γ).Nullhomotopic) :
    (∃ (θ : E → ℂ) (j : (Fin 2 → ℝ) → E), ContinuousOn θ (plBoundary 3 K.space) ∧
        (∀ x, θ x ≠ 0) ∧ IsPLDiscIn K.space (plBoundary 3 K.space) j ∧
        (∀ x ∈ j '' plSphere 1, x ∈ U) ∧
        ¬ ∃ h : E → ℂ, ContinuousOn h (j '' plSphere 1) ∧
          ∀ x ∈ j '' plSphere 1, h x ^ 2 = θ x) ∨
      ∃ c, IsEdgeCocycle K c ∧
        (¬ ∃ φ : E → ZMod 2, ∀ t ∈ boundaryTriangles (topFaces hK 3), ∀ a ∈ t, ∀ b ∈ t,
          c a b = φ a + φ b) ∧
        ∀ c' (hc' : IsEdgeCocycle K c'), (∃ φ : E → ZMod 2,
            ∀ t ∈ boundaryTriangles (topFaces hK 3), ∀ a ∈ t, ∀ b ∈ t,
              c' a b = c a b + φ a + φ b) →
          ∀ (V : Finset E) (hV : ∀ s ∈ K.faces, s ⊆ V),
            ∃ (θ : E × (V × ZMod 2 → ℝ) → ℂ) (j : (Fin 2 → ℝ) → E × (V × ZMod 2 → ℝ)),
              ContinuousOn θ (plBoundary 3 (complex V hc' hV).space) ∧ (∀ x, θ x ≠ 0) ∧
              IsPLDiscIn (complex V hc' hV).space (plBoundary 3 (complex V hc' hV).space) j ∧
              (∀ x ∈ j '' plSphere 1, x.1 ∈ U) ∧
              ¬ ∃ h, ContinuousOn h (j '' plSphere 1) ∧
                ∀ x ∈ j '' plSphere 1, h x ^ 2 = θ x := by
  classical
  obtain ⟨j, hj, hjU, hjR, hess⟩ := exists_essentialDisc hK hX hU hγU hγ hnull
  obtain ⟨K', hK', hsub, D₀, hD₀, hD₀K, -, hbd, hrim⟩ := exists_full_disc_of_isPLDiscIn hK hj
  have hX' : IsPLManifoldSet 3 K'.space := hsub.space_eq.symm ▸ hX
  have hQ := isThreeManifoldComplex_topFaces hK' hX'
  have hlink := hasVertexLinks_topFaces hK' hX'
  obtain ⟨hS, hS0⟩ := isSurface_boundaryTriangles hQ hlink
  set S := boundaryTriangles (topFaces hK' 3) with hSdef
  obtain ⟨P, hP⟩ := SphereTheorem.exists_tetrahedralOrientation hM hK'
    (ρ := ρ) (hsub.space_eq.symm ▸ hρ) (hsub.space_eq.symm ▸ hρi)
  -- the rim
  obtain ⟨l, hl⟩ := hD₀.exists_rim
  set Z := TriangleSurface.boundary D₀ with hZdef
  have hcirc : IsCircuit Z := by
    have := isCircuit_of_nodup hl.nodup hl.three_le
    rwa [hl.toFinset_eq] at this
  have hZK : ∀ e ∈ Z, e ∈ K'.faces := fun e he => by
    obtain ⟨hc2, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    exact K'.down_closed (hD₀K t ht) het (Finset.card_pos.1 (by omega))
  have hZS : Z ⊆ edges S := fun e he => by
    obtain ⟨hc2, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    have hne : e.Nonempty := Finset.card_pos.1 (by omega)
    exact mem_edges_boundaryTriangles hK' hX' (hZK e he) hc2
      ((hbd e (mem_simplices.2 ⟨hne, t, ht, het⟩)).2
        (mem_simplices.2 ⟨hne, e, he, subset_rfl⟩))
  have heven : ∀ v, edgeSum Z (fun _ => 1) v = 0 := edgeSum_boundary_eq_zero hl hZS
  by_cases hR₀ : ∃ R, ∀ e ∈ edges S, coboundary S R e = if e ∈ Z then 1 else 0
  swap
  · obtain ⟨θ, hθ, hθ0, hroot⟩ := exists_angle_of_not_bounding hK' hX' hP hZS heven hR₀
    exact Or.inl ⟨θ, j, hsub.space_eq ▸ hθ, hθ0, hj, hjU, fun ⟨h, hh, hsq⟩ =>
      hroot ⟨h, hrim.symm ▸ hh, hrim.symm ▸ hsq⟩⟩
  -- the two sides
  obtain ⟨e₁, he₁⟩ := hcirc.nonempty
  obtain ⟨a₁, b₁, A, B, hab₁, hpair₁, ⟨hAS, haA, hA, hAc, hAb⟩, hBS, hbB, hB, hBc, hBb⟩ :=
    exists_two_sides hS hS0 hcirc hZS hR₀ he₁
  -- no side is a disc, so some pulled back cocycle is no coboundary on it
  obtain ⟨cA, hcA, hcAA⟩ :=
    exists_not_coboundary_side hK' hX' hsub hrim hjR hess hcirc A hAS hA hAc hAb
  obtain ⟨cB, hcB, hcBB⟩ :=
    exists_not_coboundary_side hK' hX' hsub hrim hjR hess hcirc B hBS hB hBc hBb
  obtain ⟨c, hc, hcA', hcB'⟩ := exists_not_coboundary_both hcA hcAA hcB hcBB
  -- anchors of the ends of an edge of the boundary
  have hanch : ∀ {a b}, ({a, b} : Finset E) ∈ edges S → ∃ t ∈ boundaryTriangles (topFaces hK 3),
      anchor K a ∈ t ∧ anchor K b ∈ t := by
    intro a b he
    obtain ⟨-, u, hu, heu⟩ := TriangleSurface.mem_edges.1 he
    obtain ⟨t, ht, hut⟩ := hsub.exists_boundaryTriangle hK' hK hX hu
    have hh := convexHull_subset_of_openFace_subset hut
    have htK := ((mem_boundaryTriangles_topFaces hK).1 ht).1
    exact ⟨t, ht, anchor_mem htK (hh (subset_convexHull ℝ _ (heu (by simp)))),
      anchor_mem htK (hh (subset_convexHull ℝ _ (heu (by simp))))⟩
  refine Or.inr ⟨c, hc, fun ⟨φ, hφ⟩ => hcA' ⟨fun v => φ (anchor K v), fun a b _ he => ?_⟩,
    fun c' hc' ⟨φ, hφ⟩ V hV => ?_⟩
  · obtain ⟨t, ht, ha, hb⟩ := hanch (edges_mono hAS he)
    exact hφ t ht _ ha _ hb
  have hnc : ∀ X ⊆ S, ¬ IsCoboundaryOn X (pullback K c) → ¬ IsCoboundaryOn X (pullback K c') := by
    intro X hXS hn ⟨ψ, hψ⟩
    refine hn ⟨fun v => ψ v + φ (anchor K v), fun a b hab he => ?_⟩
    obtain ⟨t, ht, ha, hb⟩ := hanch (edges_mono hXS he)
    have := hψ a b hab he
    simp only [pullback, hφ t ht _ ha _ hb] at this ⊢
    exact (by decide : ∀ x p q r s : ZMod 2, x + r + s = p + q → x = p + r + (q + s))
      _ _ _ _ _ this
  -- the lifted disc
  set W₀ : Finset E := hK'.toFinset.biUnion id
  have hV' : ∀ s ∈ K'.faces, s ⊆ W₀ := fun s hs x hx =>
    Finset.mem_biUnion.2 ⟨s, hK'.mem_toFinset.2 hs, hx⟩
  set hc'' := isEdgeCocycle_pullback hsub hc'
  obtain ⟨hXW, -⟩ := isPLManifoldSet_and_plBoundary hc'' hV' hK' hX'
  obtain ⟨J, φ₀, hJ, hJm, hJf, hφ₀, hJrim⟩ := exists_disc_lift hc'' hV' hK'
    (show IsPLDiscIn K'.space (plBoundary 3 K'.space) j by rw [hsub.space_eq]; exact hj) hZK hrim
  set L : E → ZMod 2 → E × (W₀ × ZMod 2 → ℝ) := liftVertex W₀
  set Z' := Z.image fun e => e.image fun u => L u (φ₀ u) with hZ'
  have hbdS := boundaryTriangles_cover hc'' hV' hK' hX'
  have hinjS : ∀ u ∈ vertices S, ∀ v i k, L u i = L v k → u = v ∧ i = k := fun u hu v i k h => by
    obtain ⟨t, ht, hut⟩ := TriangleSurface.mem_vertices.1 hu
    exact liftVertex_inj (hV' t ((mem_boundaryTriangles_topFaces hK').1 ht).1 hut) h
  have hZ'S : Z' ⊆ edges (boundaryTriangles (topFaces (finite_faces hc'' hV' hK') 3)) :=
    hbdS ▸ lifted_subset_edges hc'' hV' hK' hZK hZS hφ₀
  have heven' : ∀ v, edgeSum Z' (fun _ => 1) v = 0 := edgeSum_lifted_eq_zero hV' hZK heven φ₀
  obtain ⟨θ, hθ, hθ0, hroot⟩ := exists_angle_of_not_bounding (finite_faces hc'' hV' hK') hXW
    (isTetrahedralOrientation_cover hc'' hV' hK' hP) hZ'S heven' fun ⟨R', hR'⟩ => by
      rw [hbdS] at hR'
      obtain ⟨R, hR, htriv⟩ := exists_lifted_chain hinjS
        (fun t ht => hc'' t ((mem_boundaryTriangles_topFaces hK').1 ht).1) hZS hφ₀ hR'
      have h := hR e₁ (hZS he₁)
      rw [if_pos he₁, coboundary, hpair₁, Finset.sum_pair hab₁] at h
      have hdeg : ∀ X ⊆ S, ∀ e ∈ edges X, e ∉ Z → degree S e = 2 := fun X hXS e he _ =>
        degree_eq_two_of_closed hS hS0 (edges_mono hXS he)
      rcases (by decide : ∀ p q : ZMod 2, p + q = 1 → p = 1 ∨ q = 1) _ _ h with h' | h'
      · exact hnc A hAS hcA' (htriv A hAS hA hAc hAb (hdeg A hAS) ⟨a₁, haA, h'⟩)
      · exact hnc B hBS hcB' (htriv B hBS hB hBc hBb (hdeg B hBS) ⟨b₁, hbB, h'⟩)
  exact exists_oddDisc_of_lift hK hX hsub hK' hX' hc' hV hV' hj hjR hjU hJ hJm hJf
    (by rw [hJrim, hZ', Finset.set_biUnion_finset_image]; simp only [Finset.coe_image])
    hθ hθ0 hroot

end NormalSurfaces.Haken
