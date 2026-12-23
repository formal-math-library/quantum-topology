import Canon.Other.Proofs.Lemmas.Manifold.PL.Push
import Canon.Other.Proofs.Lemmas.Manifold.PL.RimLift
import Canon.Other.Proofs.Lemmas.Manifold.PL.TransversalCut
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Colex

/-!
# Transversal singular discs from double covers

A disc with essential rim in a double cover of a polyhedral 3-manifold is pushed to a nearby one
cut out by a generic map affine on the faces. Its projection is a singular disc with transversal
double curves, still with essential rim.
-/

open Set Topology Geometry
open Canon.TriangleSurface
open scoped Classical

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Vertex values can be chosen which are positive and small on given vertices, negative on the
others, and whose ratios to the values at the translated vertices separate the vertices. -/
theorem exists_generic_values {α : Type*} (τ : α → α) (hτ : Function.Involutive τ)
    (S A : Finset α) (hτS : ∀ a ∈ S, τ a ≠ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : α → ℝ, (∀ a ∈ A, 0 < h a) ∧ (∀ b, b ∉ A → h b < 0) ∧
      (∀ a ∈ A, ∀ b, b ∉ A → h a < ε * |h b|) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → b ≠ τ a → h a * h (τ b) ≠ h b * h (τ a) := by
  set S' := S ∪ S.image τ
  let i : α → ℕ := fun a ↦ if ha : a ∈ S' then (S'.equivFin ⟨a, ha⟩ : ℕ) else 0
  have hi : ∀ a ∈ S', ∀ b ∈ S', i a = i b → a = b := fun a ha b hb hab ↦ by
    simp only [i, dif_pos ha, dif_pos hb] at hab
    simpa using S'.equivFin.injective (Fin.ext hab)
  have hiS : ∀ a, i a ≤ S'.card := fun a ↦ by
    simp only [i]
    split_ifs
    exacts [(Fin.isLt _).le, Nat.zero_le _]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (pow_pos two_pos (2 ^ S'.card)))
    (show (1 / 3 : ℝ) < 1 by norm_num)
  let h : α → ℝ := fun a ↦
    if a ∈ A then (2 : ℝ) ^ (2 ^ i a) * (1 / 3) ^ N else -(2 : ℝ) ^ (2 ^ i a)
  refine ⟨h, fun a ha ↦ ?_, fun b hb ↦ ?_, fun a ha b hb ↦ ?_, fun a ha b hb hab hba heq ↦ ?_⟩
  · simp only [h, if_pos ha]
    positivity
  · simp only [h, if_neg hb]
    have : (0 : ℝ) < 2 ^ (2 ^ i b) := by positivity
    linarith
  · simp only [h, if_pos ha, if_neg hb, abs_neg]
    rw [abs_of_pos (by positivity)]
    have h1 : (2 : ℝ) ^ (2 ^ i a) ≤ 2 ^ (2 ^ S'.card) :=
      pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right two_pos (hiS a))
    have h2 : (1 : ℝ) ≤ 2 ^ (2 ^ i b) := one_le_pow₀ one_le_two
    calc (2 : ℝ) ^ (2 ^ i a) * (1 / 3) ^ N ≤ 2 ^ (2 ^ S'.card) * (1 / 3) ^ N :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ < 2 ^ (2 ^ S'.card) * (ε / 2 ^ (2 ^ S'.card)) := mul_lt_mul_of_pos_left hN (by positivity)
      _ = ε * 1 := by field_simp
      _ ≤ ε * 2 ^ (2 ^ i b) := mul_le_mul_of_nonneg_left h2 hε.le
  · -- absolute values times a power of three are natural numbers
    let d : α → ℕ := fun a ↦ if a ∈ A then 0 else N
    have habs : ∀ a, |h a| * 3 ^ N = ((2 ^ (2 ^ i a) * 3 ^ d a : ℕ) : ℝ) := fun a ↦ by
      have hp : (0 : ℝ) < 2 ^ (2 ^ i a) := by positivity
      simp only [h, d]
      split_ifs
      · rw [abs_of_pos (by positivity), mul_assoc, ← mul_pow]
        norm_num
      · rw [abs_neg, abs_of_pos hp]
        norm_num
    have hnat : 2 ^ (2 ^ i a + 2 ^ i (τ b)) * 3 ^ (d a + d (τ b)) =
        2 ^ (2 ^ i b + 2 ^ i (τ a)) * 3 ^ (d b + d (τ a)) := by
      have key : |h a| * 3 ^ N * (|h (τ b)| * 3 ^ N) = |h b| * 3 ^ N * (|h (τ a)| * 3 ^ N) := by
        rw [mul_mul_mul_comm, ← abs_mul, heq, abs_mul, mul_mul_mul_comm]
      rw [habs, habs, habs, habs] at key
      norm_cast at key
      linear_combination (norm := (simp only [pow_add]; ring1)) key
    have hexp : 2 ^ i a + 2 ^ i (τ b) = 2 ^ i b + 2 ^ i (τ a) := by
      have h2 : ∀ p r : ℕ, (2 ^ p * 3 ^ r).factorization 2 = p := fun p r ↦ by
        rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
        simp
      have := congrArg (fun m : ℕ ↦ m.factorization 2) hnat
      simpa only [h2] using this
    have haS : a ∈ S' := Finset.mem_union_left _ ha
    have hbS : b ∈ S' := Finset.mem_union_left _ hb
    have haτ : τ a ∈ S' := Finset.mem_union_right _ (Finset.mem_image_of_mem τ ha)
    have hbτ : τ b ∈ S' := Finset.mem_union_right _ (Finset.mem_image_of_mem τ hb)
    have hne₁ : i a ≠ i (τ b) := fun he ↦ hba (by rw [hi a haS _ hbτ he, hτ b])
    have hne₂ : i b ≠ i (τ a) := fun he ↦ hba (hi b hbS _ haτ he)
    have hpair : ({i a, i (τ b)} : Finset ℕ) = {i b, i (τ a)} :=
      Finset.geomSum_injective (n := 2) le_rfl (by
        simpa only [Finset.sum_pair hne₁, Finset.sum_pair hne₂] using hexp)
    have hmem : i a ∈ ({i b, i (τ a)} : Finset ℕ) := hpair ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hmem with he | he
    · exact hab (hi a haS b hbS he)
    · exact hτS a ha (hi a haS _ haτ (Finset.mem_singleton.1 he)).symm

variable [FiniteDimensional ℝ F]

/-- The triangles of a complex inside a disc which is a union of faces form a disc. -/
theorem exists_disc_triangles [DecidableEq F] {W : SimplicialComplex ℝ F} (hW : W.faces.Finite)
    {j : (Fin 2 → ℝ) → F} (hj : IsPiecewiseAffineOn j (plBall 2)) (hinj : InjOn j (plBall 2))
    (hsub : j '' plBall 2 ⊆ W.space)
    (hclosed : ∀ s ∈ W.faces, (openFace s ∩ j '' plBall 2).Nonempty →
      convexHull ℝ (s : Set F) ⊆ j '' plBall 2) :
    ∃ T, IsDisc T ∧
      (∀ s, s ∈ simplices T ↔ s ∈ W.faces ∧ convexHull ℝ (s : Set F) ⊆ j '' plBall 2) ∧
      ⋃ e ∈ boundary T, convexHull ℝ (e : Set F) = j '' plSphere 1 ∧
      j '' plBall 2 ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set F) := by
  let K : SimplicialComplex ℝ F :=
    { faces := {s | s ∈ W.faces ∧ convexHull ℝ (s : Set F) ⊆ j '' plBall 2}
      isRelLowerSet_faces := fun s hs ↦ ⟨W.nonempty_of_mem_faces hs.1, fun u hu hne ↦
        ⟨W.down_closed hs.1 hu hne, (convexHull_mono (Finset.coe_subset.2 hu)).trans hs.2⟩⟩
      indep := fun hs ↦ W.indep hs.1
      inter_subset_convexHull := fun hs ht ↦ W.inter_subset_convexHull hs.1 ht.1 }
  have hKfin : K.faces.Finite := hW.subset fun s hs ↦ hs.1
  have hspace : j '' plBall 2 = K.space := by
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace W (hsub hx)
      exact K.convexHull_subset_space (s := s) ⟨hs, hclosed s hs ⟨x, hxs, hx⟩⟩
        (openFace_subset_convexHull s hxs)
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact hs.2 hxs
  obtain ⟨hT, hrim, hsimp⟩ := isDisc_topFaces_of_image_eq hKfin hj hinj hspace
  refine ⟨topFaces hKfin 2, hT, fun s ↦ by rw [hsimp, hKfin.mem_toFinset]; rfl, hrim, fun x hx ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hspace.subset hx)
  obtain ⟨-, t, ht, hst⟩ := mem_simplices.1 (hsimp.superset (hKfin.mem_toFinset.2 hs))
  exact mem_iUnion₂.2 ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hst) hxs⟩

variable [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]

/-- A disc with essential rim in a double cover gives, in a subdivision of the manifold below, a
transversal singular disc whose rim has non-trivial product of labels. -/
theorem exists_isTransversalDisc {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) {V : Finset E} (hV : ∀ s ∈ K.faces, s ⊆ V)
    {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c) {R : Set E}
    (hR : ∃ U, IsOpen U ∧ R = plBoundary 3 K.space ∩ U) (ρ : C(R, Y))
    (ρ' : C(((DoubleCover.complex V hc hV).space ∩ Prod.fst ⁻¹' R :
      Set (E × (V × ZMod 2 → ℝ))), Y))
    (hρ' : ∀ z, ρ' z = ρ ⟨z.1.1, z.2.2⟩) {j : (Fin 2 → ℝ) → E × (V × ZMod 2 → ℝ)}
    (hj : IsPLDiscIn (DoubleCover.complex V hc hV).space
      ((DoubleCover.complex V hc hV).space ∩ Prod.fst ⁻¹' R) j)
    (hess : IsEssential _ ρ' (j '' plSphere 1)) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = K.space ∧
      ∃ (T : Finset (Finset (E × (V × ZMod 2 → ℝ)))) (σ : E × (V × ZMod 2 → ℝ) → _)
        (φ : E × (V × ZMod 2 → ℝ) → Finset E → E →ᴬ[ℝ] ℝ) (y₀ : Y),
        IsTransversalDisc K' R T Prod.fst σ φ ∧
        ∃ l, IsRim T l ∧ rimProd (rimLabel y₀ ρ) (l.map Prod.fst) ≠ 1 := by
  let _ : DecidableEq (E × (V × ZMod 2 → ℝ)) := fun a b ↦ Classical.propDecidable (a = b)
  let W₀ := DoubleCover.complex V hc hV
  set p := ContinuousLinearMap.fst ℝ E (V × ZMod 2 → ℝ)
  set τ := DoubleCover.deck V
  obtain ⟨hXW, hbdW⟩ := DoubleCover.isPLManifoldSet_and_plBoundary hc hV hK hX
  have h₀ := DoubleCover.isTwoSheeted hc hV
  have hW₀ := DoubleCover.finite_faces hc hV hK
  set D₀ := j '' plBall 2
  -- make the disc a full subcomplex of a symmetric subdivision
  obtain ⟨Q, -, hQ, hQs, -, -⟩ := exists_complex_image_plBall hj.isPiecewiseAffineOn hj.injOn
  obtain ⟨L₀, hL₀⟩ := exists_isSignClosed_convexHull hQ
  have hD₀ : IsSignClosed L₀ D₀ := by
    show IsSignClosed L₀ (j '' plBall 2)
    rw [← hQs]
    exact IsSignClosed.biUnion hL₀
  obtain ⟨W, hW, hsub, h₁, -, hfull⟩ := h₀.exists_subdivision hW₀ L₀
  replace hfull := hfull D₀ hD₀
  obtain ⟨T₁, hT₁, hsimp₁, hrim₁, -⟩ := exists_disc_triangles hW hj.isPiecewiseAffineOn hj.injOn
    (fun x hx ↦ hsub.space_eq.symm ▸ hj.mapsTo.image_subset hx)
    fun s hs h ↦ hfull s hs (.inr h)
  have hXW' : IsPLManifoldSet 3 W.space := hsub.space_eq.symm ▸ hXW
  have hTW : ∀ t ∈ T₁, t ∈ W.faces ∧ convexHull ℝ (t : Set _) ⊆ D₀ := fun t ht ↦ (hsimp₁ t).1
    (mem_simplices_self ht (Finset.card_pos.1 (by rw [hT₁.card_eq t ht]; norm_num)))
  -- push it off
  let R' : Set (E × (V × ZMod 2 → ℝ)) := W₀.space ∩ Prod.fst ⁻¹' R
  have hR' : ∃ U, IsOpen U ∧ R' = plBoundary 3 W.space ∩ U := by
    obtain ⟨U, hU, hRU⟩ := hR
    refine ⟨Prod.fst ⁻¹' U, hU.preimage continuous_fst, ?_⟩
    rw [hsub.space_eq, hbdW]
    simp only [R', hRU, preimage_inter, inter_assoc]
    rfl
  have hinter : D₀ ∩ plBoundary 3 W.space = j '' plSphere 1 :=
    hsub.space_eq.symm ▸ hj.inter_plBoundary
  obtain ⟨ε, hε, hpush⟩ := exists_pushed_disc (T := T₁) hW hXW' hT₁ (fun t ht ↦ (hTW t ht).1)
    (fun s hs hsV ↦ (mem_simplices.1 ((hsimp₁ s).2 ⟨hs, hfull s hs (.inl fun x hx ↦ by
      obtain ⟨t, ht, hxt⟩ := mem_vertices.1 (hsV hx)
      exact (hTW t ht).2 (subset_convexHull ℝ _ hxt))⟩)).2)
    (.inl fun s hs ↦ by
      obtain ⟨hsW, hsD⟩ := (hsimp₁ s).1 hs
      refine ⟨fun hb ↦ ?_, fun hsb x hx ↦ ?_⟩
      · obtain ⟨x, hx⟩ := openFace_nonempty (W.nonempty_of_mem_faces hsW)
        have hxs := openFace_subset_convexHull s hx
        obtain ⟨e, he, hxe⟩ :=
          mem_iUnion₂.1 (hrim₁.superset (hinter.subset ⟨hsD hxs, hb hxs⟩))
        obtain ⟨hec, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
        exact mem_simplices.2 ⟨W.nonempty_of_mem_faces hsW, e, he, face_subset_of_mem hsW
          (W.down_closed (hTW t ht).1 het (Finset.card_pos.1 (by omega))) hx hxe⟩
      · obtain ⟨-, e, he, hse⟩ := mem_simplices.1 hsb
        exact (hinter.superset (hrim₁.subset
          (mem_iUnion₂.2 ⟨e, he, convexHull_mono (Finset.coe_subset.2 hse) hx⟩))).2)
    hR' ρ' (hrim₁.symm ▸ hess)
  set S := hW.toFinset.biUnion id
  have hS : ∀ s ∈ W.faces, ∀ a ∈ s, a ∈ S := fun s hs a ha ↦
    Finset.mem_biUnion.2 ⟨s, hW.mem_toFinset.2 hs, ha⟩
  obtain ⟨h, hpos, hneg, hsmall, hgen⟩ :=
    exists_generic_values τ h₀.involutive S (vertices T₁) (fun a ha ↦ by
      obtain ⟨s, hs, has⟩ := Finset.mem_biUnion.1 ha
      exact h₁.ne a (W.convexHull_subset_space (hW.mem_toFinset.1 hs)
        (subset_convexHull ℝ _ has))) hε
  have hP : HasIndependentValues W h fun a ↦ h (τ a) := by
    refine ⟨fun s hs a ha ↦ ?_, fun s hs a ha b hb hab ↦
      hgen a (hS s hs a ha) b (hS s hs b hb) hab fun he ↦
        h₁.not_mem_of_mem hs (subset_convexHull ℝ _ ha) (he ▸ subset_convexHull ℝ _ hb)⟩
    by_cases hA : a ∈ vertices T₁
    exacts [(hpos a hA).ne', (hneg a hA).ne]
  obtain ⟨j₁, hj₁, hess₁, U, hU, hjU⟩ :=
    hpush h hpos (fun b _ hb ↦ hneg b hb) fun a ha b _ hb ↦ hsmall a ha b hb
  -- a second subdivision, along the cut
  obtain ⟨Q₁, -, hQ₁, hQ₁s, -, -⟩ :=
    exists_complex_image_plBall hj₁.isPiecewiseAffineOn hj₁.injOn
  obtain ⟨L₁, hL₁⟩ := exists_isSignClosed_convexHull hQ₁
  choose a ha using fun s : hW.toFinset ↦
    exists_affine_interpolation (W.indep (hW.mem_toFinset.1 s.2)) h
  obtain ⟨W₂, hW₂, hsub₂, h₂, hsign, hfull₂⟩ := h₁.exists_subdivision hW (L₁ ∪ Finset.univ.image a)
  replace hfull₂ := hfull₂ (j₁ '' plBall 2)
    (by rw [← hQ₁s]; exact (IsSignClosed.biUnion hL₁).mono Finset.subset_union_left)
  have hj₁W : IsPLDiscIn W.space R' j₁ := hj₁
  obtain ⟨T, hT, hsimp, hrim, hcover⟩ := exists_disc_triangles hW₂ hj₁.isPiecewiseAffineOn
    hj₁.injOn (fun x hx ↦ hsub₂.space_eq.symm ▸ hj₁.mapsTo.image_subset hx)
    fun s hs h ↦ hfull₂ s hs (.inr h)
  obtain ⟨K', hK', hK'fin, hK's⟩ := h₁.exists_projection hW
  have hKs : K'.space = K.space := by
    rw [hK's, hsub.space_eq]
    exact DoubleCover.image_fst hc hV
  obtain ⟨σ, φ, hTD⟩ := exists_isTransversalDisc_of_cut (K := K') (R := R) (R' := R') hW h₁ hXW'
    hP hW₂ h₂ hsub₂ (fun s hs x hx y hy ↦ by
      obtain ⟨t, ht, hst⟩ := hsub₂.exists_openFace_subset hs
      let t' : hW.toFinset := ⟨t, hW.mem_toFinset.2 ht⟩
      rw [vertexMap_eq_affine ht (openFace_subset_convexHull t (hst hx)) (ha t'),
        vertexMap_eq_affine ht (openFace_subset_convexHull t (hst hy)) (ha t')]
      exact hsign _ (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ t')))
        s hs x hx y hy)
    hK' (by rw [hKs, hsub.space_eq, hbdW]; rfl) (fun z hz ↦ hz.2) hj₁W ⟨U, hU, hjU⟩ hT hsimp hrim
    hcover
  obtain ⟨y₀, l, hl, hne⟩ := exists_rimProd_ne_one (p := p) (K := W₂) hT
    (fun t ht ↦ ((hsimp t).1
      (mem_simplices_self ht (Finset.card_pos.1 (by rw [hT.card_eq t ht]; norm_num)))).1)
    (fun z (hz : z ∈ R') ↦ hz.2) ρ ρ' (fun z ↦ hρ' z) (hrim.symm ▸ hess₁)
  exact ⟨K', hK'fin, hKs, T, σ, φ, y₀, by convert hTD; rfl, l, by convert hl, hne⟩

end Canon
