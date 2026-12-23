import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.SubtypeHalfSpaceChart
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# Two-sidedness from a choice of sides

A compact locally bicollared surface in a three-manifold is two-sided as soon as two disjoint open
sets are given which with it cover a neighbourhood of it and to both of which all its points
adhere: either set with the surface is a manifold with boundary the surface, and the two collars
of the boundary form a bicollar. As a consequence two-sidedness is not lost by adding a point at
which the surface is bicollared.

## Main results

* `Canon.isTwoSided_of_sides`
* `Canon.isTwoSided_of_diff_singleton`
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S A B : Set M}

/-- The plane times the line as space, the line first. -/
private def lineFirst : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun a := !₂[a.2, a.1 0, a.1 1]
  invFun v := (!₂[v 1, v 2], v 0)
  left_inv a := Prod.ext (PiLp.ext fun l => by fin_cases l <;> simp) (by simp)
  right_inv v := PiLp.ext fun l => by fin_cases l <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Near each of its points a surface with chosen sides is a hyperplane, the sides the two
half-spaces. -/
private theorem exists_chart_sides [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hb : IsLocallyBicollared S) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hAS : Disjoint A S) (hBS : Disjoint B S) (hO : IsOpen (A ∪ S ∪ B)) (hSA : S ⊆ closure A)
    (hSB : S ⊆ closure B) (x : S) : ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      (x : M) ∈ φ.source ∧ φ x 0 = 0 ∧ ∀ y ∈ φ.source, y ∈ A ∪ S ↔ 0 ≤ φ y 0 := by
  obtain ⟨U, hU, hxU, c, hc, hc₀⟩ := hb x
  obtain ⟨W₀, hW₀, hUW⟩ := isOpen_induced_iff.1 hU
  obtain ⟨T, J, hT, hJ, hxT, hJ0, hTJ⟩ := isOpen_prod_iff.1
    ((hO.inter hW₀).preimage hc.continuous) ⟨x, hxU⟩ ⟨0, by simp⟩
    (by rw [mem_preimage, hc₀]; exact ⟨Or.inl (Or.inr x.2), hUW.ge hxU⟩)
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 hJ _ hJ0
  set ε := min δ 1 with hε
  have hεpos : 0 < ε := lt_min hδ one_pos
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hT' : IsOpen (Subtype.val '' T : Set S) := hU.isOpenMap_subtype_val T hT
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hT') (e x)
    ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact ⟨⟨x, hxU⟩, hxT, rfl⟩⟩
  set V : Set U := {u | (u : S) ∈ e.source ∧ e u ∈ Metric.ball (e x) r}
  have hVT : V ⊆ T := fun u hu => by
    obtain ⟨t, ht, htu⟩ := (hball hu.2).2
    rw [e.left_inv hu.1] at htu
    rwa [← Subtype.ext htu]
  have hVo : IsOpen V :=
    (e.isOpen_inter_preimage Metric.isOpen_ball).preimage continuous_subtype_val
  have hVc : IsPreconnected V := by
    have : Subtype.val '' V = e.symm '' Metric.ball (e x) r := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨_, hu.2, e.left_inv hu.1⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨t, -, ht⟩ := (hball hv).2
        refine ⟨⟨e.symm v, ht ▸ t.2⟩, ⟨e.map_target (hball hv).1, ?_⟩, rfl⟩
        rwa [e.right_inv (hball hv).1]
    rw [← IsInducing.subtypeVal.isPreconnected_image, this]
    exact (convex_ball _ _).isPreconnected.image _
      (e.continuousOn_symm.mono fun v hv => (hball hv).1)
  set R : Set (U × Ioo (-1 : ℝ) 1) := {q | q.1 ∈ V ∧ |(q.2 : ℝ)| < ε}
  have hRin : ∀ q ∈ R, c q ∈ (A ∪ S ∪ B) ∩ W₀ := fun q hq =>
    hTJ (show q ∈ T ×ˢ J from ⟨hVT hq.1, hδJ (by
      simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
      exact hq.2.trans_le (min_le_left _ _))⟩)
  have hRS : ∀ q ∈ R, c q ∈ S → (q.2 : ℝ) = 0 := fun q hq hqS => by
    have hqU : (⟨c q, hqS⟩ : S) ∈ U := hUW.le (hRin q hq).2
    exact (congrArg (fun p => (p.2 : ℝ)) (hc.injective (hc₀ ⟨_, hqU⟩))).symm
  have hhalf : ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, |t| < ε ∧ t ≠ 0) →
      (∀ q ∈ R, (q.2 : ℝ) ∈ I → c q ∈ A) ∨ ∀ q ∈ R, (q.2 : ℝ) ∈ I → c q ∈ B := by
    intro I hI hIε
    have hsub : I ⊆ range (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) := fun t ht => by
      have := (hIε t ht).1.trans_le (min_le_right δ 1)
      exact ⟨⟨t, abs_lt.1 this⟩, rfl⟩
    have hP : IsPreconnected (c '' (V ×ˢ (Subtype.val ⁻¹' I))) :=
      (hVc.prod (IsInducing.subtypeVal.isPreconnected_image.1 (by
        rwa [image_preimage_eq_of_subset hsub]))).image _ hc.continuous.continuousOn
    rcases hP.subset_or_subset hA hB hAB (by
        rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
        rcases (hRin q ⟨h1, (hIε _ h2).1⟩).1 with (h | h) | h
        · exact Or.inl h
        · exact absurd (hRS q ⟨h1, (hIε _ h2).1⟩ h) (hIε _ h2).2
        · exact Or.inr h) with h | h
    · exact Or.inl fun q hq hqI => h ⟨q, ⟨hq.1, hqI⟩, rfl⟩
    · exact Or.inr fun q hq hqI => h ⟨q, ⟨hq.1, hqI⟩, rfl⟩
  have hRo : IsOpen R := (hVo.preimage continuous_fst).inter
    (isOpen_lt ((continuous_subtype_val.comp continuous_snd).abs) continuous_const)
  have hxR : ((⟨x, hxU⟩ : U), (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)) ∈ R :=
    ⟨⟨hxe, Metric.mem_ball_self hr⟩, by simpa using hεpos⟩
  have hmeet : ∀ C : Set M, S ⊆ closure C → ∃ q ∈ R, c q ∈ C := fun C hC => by
    obtain ⟨_, ⟨q, hq, rfl⟩, hqC⟩ := mem_closure_iff.1 (hC x.2) _ (hc.isOpenMap _ hRo)
      ⟨_, hxR, hc₀ _⟩
    exact ⟨q, hq, hqC⟩
  -- the two halves lie on different sides
  obtain ⟨σ, hσ, hσR⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ q ∈ R, c q ∈ A ∪ S ↔ 0 ≤ σ * q.2 := by
    have hz : ∀ q ∈ R, (q.2 : ℝ) = 0 → c q ∈ S := fun q hq h => by
      rw [show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext h), hc₀]
      exact q.1.1.2
    have hnB : ∀ y, y ∈ B → y ∉ A ∪ S := fun y hy h => h.elim
      (fun h => disjoint_left.1 hAB h hy) fun h => disjoint_left.1 hBS hy h
    have hsame : ∀ C D : Set M, Disjoint C D → Disjoint D S → S ⊆ closure D →
        (∀ q ∈ R, (q.2 : ℝ) ∈ Ioo 0 ε → c q ∈ C) → (∀ q ∈ R, (q.2 : ℝ) ∈ Ioo (-ε) 0 → c q ∈ C) →
        False := fun C D hCD hDS hD hp hm => by
      obtain ⟨q, hq, hqD⟩ := hmeet D hD
      rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
      · exact disjoint_left.1 hCD (hm q hq ⟨(abs_lt.1 hq.2).1, h⟩) hqD
      · exact disjoint_left.1 hDS hqD (hz q hq h)
      · exact disjoint_left.1 hCD (hp q hq ⟨h, (abs_lt.1 hq.2).2⟩) hqD
    rcases hhalf (Ioo 0 ε) isPreconnected_Ioo fun t ht =>
        ⟨by rw [abs_of_pos ht.1]; exact ht.2, ht.1.ne'⟩ with hp | hp <;>
      rcases hhalf (Ioo (-ε) 0) isPreconnected_Ioo fun t ht =>
        ⟨by rw [abs_of_neg ht.2]; linarith [ht.1], ht.2.ne⟩ with hm | hm
    · exact (hsame A B hAB hBS hSB hp hm).elim
    · refine ⟨1, one_ne_zero, fun q hq => ?_⟩
      rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
      · exact iff_of_false (hnB _ (hm q hq ⟨(abs_lt.1 hq.2).1, h⟩)) (by linarith)
      · exact iff_of_true (Or.inr (hz q hq h)) (by simp [h])
      · exact iff_of_true (Or.inl (hp q hq ⟨h, (abs_lt.1 hq.2).2⟩)) (by linarith)
    · refine ⟨-1, by norm_num, fun q hq => ?_⟩
      rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
      · exact iff_of_true (Or.inl (hm q hq ⟨(abs_lt.1 hq.2).1, h⟩)) (by linarith)
      · exact iff_of_true (Or.inr (hz q hq h)) (by simp [h])
      · exact iff_of_false (hnB _ (hp q hq ⟨h, (abs_lt.1 hq.2).2⟩)) (by linarith)
    · exact (hsame B A hAB.symm hAS hSA hp hm).elim
  have : Nonempty (U × Ioo (-1 : ℝ) 1) := ⟨(⟨x, hxU⟩, ⟨0, by simp⟩)⟩
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  let K := hc.toOpenPartialHomeomorph c
  let P := ((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e).prod
    (((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      _).trans (Homeomorph.mulLeft₀ σ hσ).toOpenPartialHomeomorph)
  refine ⟨((K.symm.trans P).trans lineFirst.toOpenPartialHomeomorph).restrOpen (c '' R)
    (hc.isOpenMap _ hRo), ?_, ?_, ?_⟩
  · refine ⟨?_, _, hxR, hc₀ _⟩
    have hK : K.symm (x : M) = (⟨x, hxU⟩, ⟨0, by simp⟩) := by
      conv_lhs => rw [← hc₀ ⟨x, hxU⟩]
      exact hc.toOpenPartialHomeomorph_left_inv c
    simp [K, P, hK, hxe]
    exact ⟨x, x.2, hxU, 0, by norm_num, hc₀ ⟨x, hxU⟩⟩
  · have hK : K.symm (x : M) = (⟨x, hxU⟩, ⟨0, by simp⟩) := by
      conv_lhs => rw [← hc₀ ⟨x, hxU⟩]
      exact hc.toOpenPartialHomeomorph_left_inv c
    simp [K, P, hK, lineFirst]
  · rintro _ ⟨-, q, hq, rfl⟩
    simp [K, P, lineFirst, hc.toOpenPartialHomeomorph_left_inv c, hσR q hq]

/-- A compact surface with chosen sides is with one side a manifold with boundary, collared inside
that side. -/
private theorem exists_side_collar [T2Space M] [SecondCountableTopology M]
    (hM : manifoldInterior 3 M = univ) [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hS : IsCompact S) (hb : IsLocallyBicollared S) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S) (hO : IsOpen (A ∪ S ∪ B))
    (hSA : S ⊆ closure A) (hSB : S ⊆ closure B) :
    ∃ c : S × Ico (0 : ℝ) 1 → M, Continuous c ∧ Function.Injective c ∧
      (∀ x, c (x, ⟨0, by simp⟩) = x) ∧ ∀ q, c q ∈ A ∪ S ∧ (c q ∈ S → (q.2 : ℝ) = 0) := by
  set X : Set M := A ∪ S
  have hedge : ∀ x : X, (x : M) ∈ S → ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 3),
      x ∈ e.source ∧ (e x).val 0 = 0 := fun x hx => by
    obtain ⟨φ, hφ, h0, hφX⟩ := exists_chart_sides hb hA hB hAB hAS hBS hO hSA hSB ⟨x, hx⟩
    exact (exists_subtype_halfSpace_chart φ hφX hφ).imp fun e he => ⟨he.1, by rw [he.2]; exact h0⟩
  have hin : ∀ x : X, (x : M) ∉ S → x ∈ manifoldInterior 3 X := fun x hx => by
    obtain ⟨d, hd⟩ := (hM ▸ mem_univ (x : M) : (x : M) ∈ manifoldInterior 3 M)
    set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 - d x 0)
    set φ := ((d.restrOpen A hA).trans (Homeomorph.addRight v).toOpenPartialHomeomorph).trans
      (OpenPartialHomeomorph.ofSet {y : EuclideanSpace ℝ (Fin 3) | 0 < y 0}
        (isOpen_lt continuous_const (by fun_prop)))
    obtain ⟨e, he, hev⟩ := exists_subtype_halfSpace_chart φ (S := X) (fun y hy => by
      simp only [φ, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.ofSet_source] at hy
      exact iff_of_true (Or.inl hy.1.1.2) (le_of_lt hy.2))
      (show (x : M) ∈ φ.source by simp [φ, v, hd, x.2.resolve_right hx])
    rw [OpenPartialHomeomorph.mem_manifoldInterior_iff e he]
    refine mem_manifoldInterior_of_pos ?_
    rw [hev]
    simp [φ, v]
  have hX : IsTopologicalManifoldWithBoundary 3 X := by
    refine ⟨inferInstance, inferInstance, fun x => ?_⟩
    by_cases hx : (x : M) ∈ S
    · exact (hedge x hx).imp fun e he => he.1
    · exact exists_halfSpace_chart_of_mem_manifoldInterior (hin x hx)
  have hbd : ∀ x : X, x ∈ manifoldBoundary 3 X ↔ (x : M) ∈ S := fun x =>
    ⟨fun h => by_contra fun hx => h (hin x hx),
      fun hx => hX.mem_manifoldBoundary_iff.2 (hedge x hx)⟩
  have hC : IsCompact (Subtype.val ⁻¹' S : Set X) :=
    IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact subset_union_right)])
  obtain ⟨U, c, -, hCU, hc, hc₀, hcb, -⟩ := hX.exists_collar hC
  let ι : S → U := fun s =>
    ⟨⟨⟨s, Or.inr s.2⟩, (hbd _).2 s.2⟩, hCU _ s.2⟩
  have hι : Continuous ι := by fun_prop
  refine ⟨fun q => (c (ι q.1, q.2) : M), continuous_subtype_val.comp
    (hc.continuous.comp (by fun_prop)), fun p q hpq => ?_, fun x => ?_, fun q => ⟨(c _).2, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (Subtype.ext hpq))
    exact Prod.ext (Subtype.ext (congrArg (fun u : U => (u.1.1 : M)) h1)) h2
  · simp only [hc₀]
    rfl
  · exact fun hq => hcb (ι q.1, q.2) ((hbd _).2 hq)

/-- A compact locally bicollared surface in a three-manifold with chosen sides is two-sided. -/
theorem isTwoSided_of_sides [T2Space M] [SecondCountableTopology M]
    (hM : manifoldInterior 3 M = univ) [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hS : IsCompact S) (hb : IsLocallyBicollared S) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S) (hO : IsOpen (A ∪ S ∪ B))
    (hSA : S ⊆ closure A) (hSB : S ⊆ closure B) : IsTwoSided S := by
  classical
  obtain ⟨a, ha, hai, ha₀, haS⟩ := exists_side_collar hM hS hb hA hB hAB hAS hBS hO hSA hSB
  obtain ⟨b, hbc, hbi, hb₀, hbS⟩ := exists_side_collar hM hS hb hB hA hAB.symm hBS hAS
    (by rwa [union_comm (B ∪ S), union_comm B S, ← union_assoc]) hSB hSA
  let top : S × Ioo (-1 : ℝ) 1 → S × Ico (0 : ℝ) 1 := fun q =>
    (q.1, ⟨max (q.2 : ℝ) 0, le_max_right _ _, max_lt q.2.2.2 one_pos⟩)
  let bot : S × Ioo (-1 : ℝ) 1 → S × Ico (0 : ℝ) 1 := fun q =>
    (q.1, ⟨max (-(q.2 : ℝ)) 0, le_max_right _ _, max_lt (by linarith [q.2.2.1]) one_pos⟩)
  let d : S × Ioo (-1 : ℝ) 1 → M := fun q => if 0 ≤ (q.2 : ℝ) then a (top q) else b (bot q)
  have hd : Continuous d := by
    refine continuous_if_le continuous_const (by fun_prop)
      (ha.comp (by fun_prop)).continuousOn (hbc.comp (by fun_prop)).continuousOn fun q hq => ?_
    simp [top, bot, ← hq]
    exact (ha₀ q.1).trans (hb₀ q.1).symm
  have hsign : ∀ q, (0 < (q.2 : ℝ) → d q ∈ A) ∧ ((q.2 : ℝ) < 0 → d q ∈ B) := fun q => by
    constructor <;> intro h
    · simp only [d, if_pos h.le]
      refine (haS _).1.resolve_right fun hq => ?_
      have := (haS _).2 hq
      simp [top, h.le] at this
      linarith
    · simp only [d, if_neg h.not_ge]
      refine (hbS _).1.resolve_right fun hq => ?_
      have := (hbS _).2 hq
      simp [bot, h.le] at this
      linarith
  have hd₀ : ∀ q : S × Ioo (-1 : ℝ) 1, (q.2 : ℝ) = 0 → d q = q.1 := fun q h => by
    simp [d, top, h]
    exact ha₀ q.1
  have hmemA : ∀ q, d q ∈ A ↔ 0 < (q.2 : ℝ) := fun q => by
    refine ⟨fun hq => ?_, (hsign q).1⟩
    rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
    · exact absurd hq (disjoint_right.1 hAB ((hsign q).2 h))
    · exact absurd (hd₀ q h ▸ hq) (disjoint_right.1 hAS q.1.2)
    · exact h
  have hmemB : ∀ q, d q ∈ B ↔ (q.2 : ℝ) < 0 := fun q => by
    refine ⟨fun hq => ?_, (hsign q).2⟩
    rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
    · exact h
    · exact absurd (hd₀ q h ▸ hq) (disjoint_right.1 hBS q.1.2)
    · exact absurd hq (disjoint_left.1 hAB ((hsign q).1 h))
  have hinj : Function.Injective d := fun p q h => by
    rcases lt_trichotomy (p.2 : ℝ) 0 with hp | hp | hp
    · have hq : (q.2 : ℝ) < 0 := (hmemB q).1 (h ▸ (hmemB p).2 hp)
      simp only [d, if_neg hp.not_ge, if_neg hq.not_ge] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hbi h)
      simp [bot, hp.le, hq.le] at h2
      exact Prod.ext h1 (Subtype.ext h2)
    · have hq : (q.2 : ℝ) = 0 := le_antisymm
        (le_of_not_gt fun hq => lt_irrefl (0 : ℝ) (hp ▸ (hmemA p).1 (h.symm ▸ (hmemA q).2 hq)))
        (le_of_not_gt fun hq => lt_irrefl (0 : ℝ) (hp ▸ (hmemB p).1 (h.symm ▸ (hmemB q).2 hq)))
      exact Prod.ext (Subtype.ext ((hd₀ p hp).symm.trans (h.trans (hd₀ q hq))))
        (Subtype.ext (hp.trans hq.symm))
    · have hq : 0 < (q.2 : ℝ) := (hmemA q).1 (h ▸ (hmemA p).2 hp)
      simp only [d, if_pos hp.le, if_pos hq.le] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hai h)
      simp [top, hp.le, hq.le] at h2
      exact Prod.ext h1 (Subtype.ext h2)
  have hint : ∀ q : S × Ioo (-1 : ℝ) 1, q ∈ manifoldInterior 3 (S × Ioo (-1 : ℝ) 1) := fun q => by
    have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨q.2⟩
    exact ⟨((chartAt (EuclideanSpace ℝ (Fin 2)) q.1).prod
      ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        _)).trans planeProdLine.toOpenPartialHomeomorph, by simp⟩
  exact ⟨d, .of_continuous_injective_isOpenMap hd hinj
    (isOpenMap_of_injective_interior hint (fun y => hM ▸ mem_univ y) hd hinj),
    fun x => hd₀ _ rfl⟩

/-- A bicollar at a point of a surface may be cut down to one with connected middle that meets
the surface only there. -/
private theorem exists_nice_bicollar [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {x : S}
    {U : Set S} (hU : IsOpen U) (hxU : x ∈ U) {c : U × Ioo (-1 : ℝ) 1 → M}
    (hc : IsOpenEmbedding c) (hc₀ : ∀ u : U, c (u, ⟨0, by simp⟩) = u.1) :
    ∃ (V : Set S) (W P N : Set M), IsOpen V ∧ x ∈ V ∧ IsPreconnected V ∧ IsOpen W ∧
      IsOpen P ∧ IsOpen N ∧ Disjoint P N ∧ P ∪ N = W \ S ∧ (∀ v : S, (v : M) ∈ W ↔ v ∈ V) ∧
      (∀ v ∈ V, (v : M) ∈ closure P) ∧ ∀ v ∈ V, (v : M) ∈ closure N := by
  obtain ⟨W₀, hW₀, hUW⟩ := isOpen_induced_iff.1 hU
  obtain ⟨T, J, hT, hJ, hxT, hJ0, hTJ⟩ := isOpen_prod_iff.1
    (hW₀.preimage hc.continuous) ⟨x, hxU⟩ ⟨0, by simp⟩
    (by rw [mem_preimage, hc₀]; exact hUW.ge hxU)
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 hJ _ hJ0
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (e.isOpen_inter_preimage_symm (hU.isOpenMap_subtype_val T hT)) (e x)
    ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact ⟨⟨x, hxU⟩, hxT, rfl⟩⟩
  set V : Set S := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have hV : IsOpen V := e.isOpen_inter_preimage Metric.isOpen_ball
  have hVT : ∀ v ∈ V, ∃ h : v ∈ U, (⟨v, h⟩ : U) ∈ T := fun v hv => by
    obtain ⟨t, ht, htv⟩ := (hball hv.2).2
    rw [e.left_inv hv.1] at htv
    subst htv
    exact ⟨t.2, ht⟩
  have hVc : IsPreconnected V := by
    have : V = e.symm '' Metric.ball (e x) r := by
      rw [e.symm_image_eq_source_inter_preimage fun v hv => (hball hv).1]
    rw [this]
    exact (convex_ball _ _).isPreconnected.image _
      (e.continuousOn_symm.mono fun v hv => (hball hv).1)
  set R : Set (U × Ioo (-1 : ℝ) 1) := {q | (q.1 : S) ∈ V ∧ |(q.2 : ℝ)| < δ}
  have hR : IsOpen R := (hV.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isOpen_lt ((continuous_subtype_val.comp continuous_snd).abs) continuous_const)
  have hRS : ∀ q ∈ R, c q ∈ S → (q.2 : ℝ) = 0 := fun q hq hqS => by
    have hqW : c q ∈ W₀ := hTJ (show q ∈ T ×ˢ J from ⟨(hVT _ hq.1).2, hδJ (by
      simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
      exact hq.2)⟩)
    exact (congrArg (fun p => (p.2 : ℝ)) (hc.injective (hc₀ ⟨⟨c q, hqS⟩, hUW.le hqW⟩))).symm
  have hz : ∀ q ∈ R, (q.2 : ℝ) = 0 → c q = ((q.1 : S) : M) := fun q hq h => by
    rw [show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext h), hc₀]
  have hval : Continuous fun q : U × Ioo (-1 : ℝ) 1 => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hclos : ∀ Z : Set ℝ, (0 : ℝ) ∈ closure Z → ∀ v ∈ V,
      (v : M) ∈ closure (c '' (R ∩ (fun q => (q.2 : ℝ)) ⁻¹' Z)) := fun Z hZ v hv => by
    refine image_closure_subset_closure_image hc.continuous
      ⟨(⟨v, (hVT v hv).1⟩, ⟨0, by simp⟩), hR.inter_closure ⟨⟨hv, by simpa using hδ⟩, ?_⟩, hc₀ _⟩
    rw [← (show IsOpenMap fun q : U × Ioo (-1 : ℝ) 1 => (q.2 : ℝ) from
      isOpen_Ioo.isOpenMap_subtype_val.comp
        isOpenMap_snd).preimage_closure_eq_closure_preimage hval]
    exact hZ
  refine ⟨V, c '' R, c '' (R ∩ (fun q => (q.2 : ℝ)) ⁻¹' Ioi 0),
    c '' (R ∩ (fun q => (q.2 : ℝ)) ⁻¹' Iio 0), hV, ⟨hxe, Metric.mem_ball_self hr⟩, hVc,
    hc.isOpenMap _ hR, hc.isOpenMap _ (hR.inter (isOpen_Ioi.preimage hval)),
    hc.isOpenMap _ (hR.inter (isOpen_Iio.preimage hval)),
    (disjoint_image_iff hc.injective).2
      (disjoint_left.2 fun q h h' => lt_asymm (a := (q.2 : ℝ)) h'.2 h.2),
    ?_, fun v => ?_, hclos _ (by simp), hclos _ (by simp)⟩
  · ext y
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact ⟨⟨q, hq.1, rfl⟩, fun h => hq.2.out.ne' (hRS q hq.1 h)⟩
      · exact ⟨⟨q, hq.1, rfl⟩, fun h => hq.2.out.ne (hRS q hq.1 h)⟩
    · rintro ⟨⟨q, hq, rfl⟩, hqS⟩
      rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
      · exact Or.inr ⟨q, ⟨hq, h⟩, rfl⟩
      · exact absurd (hz q hq h ▸ (q.1 : S).2) hqS
      · exact Or.inl ⟨q, ⟨hq, h⟩, rfl⟩
  · constructor
    · rintro ⟨q, hq, hqv⟩
      have h0 := hRS q hq (hqv ▸ v.2)
      rw [show v = (q.1 : S) from Subtype.ext (hqv.symm.trans (hz q hq h0))]
      exact hq.1
    · exact fun hv => ⟨(⟨v, (hVT v hv).1⟩, ⟨0, by simp⟩), ⟨hv, by simpa using hδ⟩, hc₀ _⟩

/-- A compact surface that is two-sided off one of its points and bicollared at that point is
two-sided. -/
theorem isTwoSided_of_diff_singleton [T2Space M] [SecondCountableTopology M]
    (hM : manifoldInterior 3 M = univ) [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hS : IsCompact S) {p : M} (hp : p ∈ S) (h : IsTwoSided (S \ {p}))
    {U : Set S} (hU : IsOpen U) (hpU : (⟨p, hp⟩ : S) ∈ U) {c : U × Ioo (-1 : ℝ) 1 → M}
    (hc : IsOpenEmbedding c) (hc₀ : ∀ u : U, c (u, ⟨0, by simp⟩) = u.1) : IsTwoSided S := by
  classical
  obtain ⟨b, hb, hb₀⟩ := h
  replace hb₀ : ∀ v, b (v, ⟨0, by simp⟩) = v := hb₀
  obtain ⟨V, W, P, N, hV, hpV, hVc, hW, hP, hN, hPN, hPNW, hWS, hVP, hVN⟩ :=
    exists_nice_bicollar hU hpU hc hc₀
  have hz : ∀ q : ↥(S \ {p}) × Ioo (-1 : ℝ) 1, (q.2 : ℝ) = 0 → b q = q.1 := fun q h => by
    rw [show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext h), hb₀]
  have hval : Continuous fun q : ↥(S \ {p}) × Ioo (-1 : ℝ) 1 => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  let ι : ↥(S \ {p}) → S := fun v => ⟨v, v.2.1⟩
  have hι : Continuous ι := by fun_prop
  set D : Set ↥(S \ {p}) := ι ⁻¹' V
  have hDc : IsPreconnected D := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have : Subtype.val '' D = Subtype.val '' (V \ {⟨p, hp⟩}) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨ι v, ⟨hv, fun h => v.2.2 (congrArg Subtype.val h)⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hne⟩, rfl⟩
        exact ⟨⟨v, v.2, fun h => hne (Subtype.ext h)⟩, hv, rfl⟩
    rw [this]
    exact (isPreconnected_diff_singleton (E := EuclideanSpace ℝ (Fin 2))
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) hV hVc
      _).image _ continuous_subtype_val.continuousOn
  have hacc : ∀ T : Set M, IsOpen T → p ∈ T → ∃ v : ↥(S \ {p}), ι v ∈ V ∧ (v : M) ∈ T :=
    fun T hT hpT => by
      let e := chartAt (EuclideanSpace ℝ (Fin 2)) (⟨p, hp⟩ : S)
      have he : (⟨p, hp⟩ : S) ∈ e.source := mem_chart_source _ _
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1
        (e.isOpen_inter_preimage_symm (hV.inter (hT.preimage continuous_subtype_val))) _
        ⟨e.map_source he, by rw [mem_preimage, e.left_inv he]; exact ⟨hpV, hpT⟩⟩
      set w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (ρ / 2)
      have hw : ‖w‖ = ρ / 2 := by simp [w, abs_of_pos hρ]
      obtain ⟨hwt, hwV, hwT⟩ := hball (show e ⟨p, hp⟩ + w ∈ Metric.ball (e ⟨p, hp⟩) ρ by
        simp [hw]; linarith)
      refine ⟨⟨e.symm (e ⟨p, hp⟩ + w), (e.symm _).2, fun h => ?_⟩, hwV, hwT⟩
      have := congrArg e (Subtype.ext h : e.symm (e ⟨p, hp⟩ + w) = ⟨p, hp⟩)
      rw [e.right_inv hwt, add_eq_left] at this
      simp [this] at hw
      linarith
  have hbS : ∀ q : ↥(S \ {p}) × Ioo (-1 : ℝ) 1, b q ∈ S → (q.2 : ℝ) = 0 := fun q hq => by
    rcases eq_or_ne (b q) p with hqp | hqp
    · by_contra h0
      obtain ⟨v, -, q', hq', hv⟩ := hacc _
        (hb.isOpenMap _ (isOpen_ne_fun hval continuous_const)) ⟨q, h0, hqp⟩
      exact hq' (by rw [hb.injective (hv.trans (hb₀ v).symm)])
    · exact (congrArg (fun a => (a.2 : ℝ)) (hb.injective (hb₀ ⟨b q, hq, hqp⟩))).symm
  have hbp : ∀ q : ↥(S \ {p}) × Ioo (-1 : ℝ) 1, b q ≠ p := fun q h =>
    q.1.2.2 ((hz q (hbS q (h ▸ hp))).symm.trans h)
  -- the heights up to which the collar line of a point stays near `p`
  let L : Set (↥(S \ {p}) × Ioo (-1 : ℝ) 1) := {q | ∀ r : unitInterval, b (q.1, ⟨r * q.2, by
    have := abs_lt.2 q.2.2
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg r.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) r.2.2).trans_lt this⟩) ∈ W}
  have hL : IsOpen L := by
    refine isOpen_iff_eventually.2 fun q hq => ?_
    refine (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (q : ↥(S \ {p}) × Ioo (-1 : ℝ) 1)
      (r : unitInterval) => _) fun r _ => ?_).mono fun q h r => h r (mem_univ r)
    exact (hb.continuous.comp (by fun_prop)).continuousAt.preimage_mem_nhds (hW.mem_nhds (hq r))
  have hLW : ∀ q ∈ L, b q ∈ W := fun q hq => by simpa using hq 1
  have hline : ∀ (q : ↥(S \ {p}) × Ioo (-1 : ℝ) 1), q ∈ L →
      ∀ t : Ioo (-1 : ℝ) 1, (∃ r : unitInterval, (t : ℝ) = r * q.2) →
      b (q.1, t) ∈ W := fun q hq t ⟨r, hr⟩ => by
    convert hq r using 3
    exact Subtype.ext hr
  -- on either side of the surface the lines stay on one side near `p`
  have hhalf : ∀ I : Set ℝ, IsOpen I → (0 : ℝ) ∈ closure I → (∀ s ∈ I, ∀ t ∈ I, 0 < s * t) →
      (∀ t ∈ I, ∀ r : ℝ, 0 < r → r ≤ 1 → r * t ∈ I) →
      (∀ q ∈ L, q.1 ∈ D → (q.2 : ℝ) ∈ I → b q ∈ P) ∨
        ∀ q ∈ L, q.1 ∈ D → (q.2 : ℝ) ∈ I → b q ∈ N := by
    intro I hI hIcl hIs hIr
    have hI0 : ∀ t ∈ I, t ≠ 0 := fun t ht h => by simpa [h] using hIs t ht t ht
    let Γ : Set (↥(S \ {p}) × Ioo (-1 : ℝ) 1) := L ∩ (Prod.fst ⁻¹' D ∩ (fun q => (q.2 : ℝ)) ⁻¹' I)
    have hΓ : IsOpen Γ := hL.inter (((hV.preimage hι).preimage continuous_fst).inter
      (hI.preimage hval))
    have hside : ∀ q ∈ Γ, b q ∈ P ∪ N := fun q hq => by
      rw [hPNW]
      exact ⟨hLW q hq.1, fun h => hI0 _ hq.2.2 (hbS q h)⟩
    have hfib : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 = q'.1 → b q ∈ P → b q' ∈ N → False := by
      intro q hq q' hq' hv hqP hqN
      obtain ⟨u, hu, huv, hsub⟩ : ∃ u ∈ Γ, u.1 = q.1 ∧
          {(q.2 : ℝ), (q'.2 : ℝ)} ⊆ (fun r : ℝ => r * u.2) '' Ioc (0 : ℝ) 1 := by
        have key : ∀ s ∈ I, ∀ t ∈ I, |s| ≤ |t| → s ∈ (fun r : ℝ => r * t) '' Ioc (0 : ℝ) 1 :=
          fun s hs t ht hst => by
            have hpos : 0 < s / t := by
              have := mul_pos (hIs s hs t ht) (inv_pos.2 (mul_self_pos.2 (hI0 t ht)))
              rwa [← div_eq_mul_inv, mul_div_mul_right _ _ (hI0 t ht)] at this
            refine ⟨s / t, ⟨hpos, ?_⟩, div_mul_cancel₀ _ (hI0 t ht)⟩
            rw [← abs_of_pos hpos, abs_div]
            exact div_le_one_of_le₀ hst (abs_nonneg _)
        rcases le_total |(q'.2 : ℝ)| |(q.2 : ℝ)| with hle | hle
        · exact ⟨q, hq, rfl, insert_subset (key _ hq.2.2 _ hq.2.2 le_rfl)
            (singleton_subset_iff.2 (key _ hq'.2.2 _ hq.2.2 hle))⟩
        · exact ⟨q', hq', hv.symm, insert_subset (key _ hq.2.2 _ hq'.2.2 hle)
            (singleton_subset_iff.2 (key _ hq'.2.2 _ hq'.2.2 le_rfl))⟩
      have hseg : IsPreconnected ((fun r : ℝ => r * u.2) '' Ioc (0 : ℝ) 1) :=
        isPreconnected_Ioc.image _ (by fun_prop)
      have hrange : (fun r : ℝ => r * u.2) '' Ioc (0 : ℝ) 1 ⊆
          range (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) := by
        rintro _ ⟨r, hr, rfl⟩
        refine ⟨⟨_, abs_lt.1 ?_⟩, rfl⟩
        rw [abs_mul, abs_of_pos hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans_lt (abs_lt.2 u.2.2)
      have hline' := ((isPreconnected_singleton (x := u.1)).prod
        (IsInducing.subtypeVal.isPreconnected_image.1 (by
          rw [image_preimage_eq_of_subset hrange]; exact hseg))).image _ hb.continuous.continuousOn
      rcases hline'.subset_or_subset hP hN hPN (by
          rintro _ ⟨⟨v, t⟩, ⟨rfl, r, hr, hrt⟩, rfl⟩
          rw [hPNW]
          exact ⟨hline u hu.1 t ⟨⟨r, hr.1.le, hr.2⟩, hrt.symm⟩, fun h =>
            hI0 _ (hIr _ hu.2.2 r hr.1 hr.2) (hrt.trans (hbS _ h))⟩) with h | h
      · exact disjoint_left.1 hPN (h ⟨q', ⟨(hv.symm.trans huv.symm), hsub (by simp)⟩, rfl⟩) hqN
      · exact disjoint_left.1 hPN hqP (h ⟨q, ⟨huv.symm, hsub (by simp)⟩, rfl⟩)
    have hne : ∀ v ∈ D, ∃ q ∈ Γ, q.1 = v := fun v hv => by
      have hopen : IsOpen ((fun t : Ioo (-1 : ℝ) 1 => (v, t)) ⁻¹' L) := hL.preimage (by fun_prop)
      obtain ⟨t, htL, htI⟩ := mem_closure_iff_nhds.1 hIcl _
        (((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenMap_subtype_val _ hopen).mem_nhds
          ⟨⟨0, by simp⟩, fun r => by simpa [hb₀] using (hWS (ι v)).2 hv, rfl⟩)
      obtain ⟨t, ht, rfl⟩ := htL
      exact ⟨(v, t), ⟨ht, hv, htI⟩, rfl⟩
    have hcovD : D ⊆ Prod.fst '' (Γ ∩ b ⁻¹' P) ∪ Prod.fst '' (Γ ∩ b ⁻¹' N) := fun v hv => by
      obtain ⟨q, hq, rfl⟩ := hne v hv
      exact (hside q hq).imp (fun h => ⟨q, ⟨hq, h⟩, rfl⟩) fun h => ⟨q, ⟨hq, h⟩, rfl⟩
    rcases hDc.subset_or_subset (isOpenMap_fst _ (hΓ.inter (hP.preimage hb.continuous)))
        (isOpenMap_fst _ (hΓ.inter (hN.preimage hb.continuous)))
        (disjoint_left.2 fun v ⟨q, ⟨hq, hqP⟩, h1⟩ ⟨q', ⟨hq', hqN⟩, h2⟩ =>
          hfib q hq q' hq' (h1.trans h2.symm) hqP hqN) hcovD with h | h
    · refine Or.inl fun q hq hqD hqI => (hside q ⟨hq, hqD, hqI⟩).resolve_right fun hqN => ?_
      obtain ⟨q', ⟨hq', hqP⟩, he⟩ := h hqD
      exact hfib q' hq' q ⟨hq, hqD, hqI⟩ he hqP hqN
    · refine Or.inr fun q hq hqD hqI => (hside q ⟨hq, hqD, hqI⟩).resolve_left fun hqP => ?_
      obtain ⟨q', ⟨hq', hqN⟩, he⟩ := h hqD
      exact hfib q ⟨hq, hqD, hqI⟩ q' hq' he.symm hqP hqN
  have hD0 : ∀ v ∈ D, (v, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)) ∈ L := fun v hv r => by
    simpa [hb₀] using (hWS (ι v)).2 hv
  have hnS : ∀ y ∈ P ∪ N, y ∉ S := fun y hy => by rw [hPNW] at hy; exact hy.2
  obtain ⟨P', N', hP', hN', hd', hPN', hP'p, hN'p, hpos, hneg⟩ : ∃ P' N' : Set M, IsOpen P' ∧
      IsOpen N' ∧ Disjoint P' N' ∧ P' ∪ N' = P ∪ N ∧ p ∈ closure P' ∧ p ∈ closure N' ∧
      (∀ q ∈ L, q.1 ∈ D → 0 < (q.2 : ℝ) → b q ∈ P') ∧
      ∀ q ∈ L, q.1 ∈ D → (q.2 : ℝ) < 0 → b q ∈ N' := by
    have hsame : ∀ C E : Set M, Disjoint C E → (∀ y ∈ E, y ∉ S) → (∀ v ∈ V, (v : M) ∈ closure E) →
        (∀ q ∈ L, q.1 ∈ D → (q.2 : ℝ) ∈ Ioo 0 1 → b q ∈ C) →
        (∀ q ∈ L, q.1 ∈ D → (q.2 : ℝ) ∈ Ioo (-1) 0 → b q ∈ C) → False :=
      fun C E hCE hES hE hu hl => by
      obtain ⟨v, hv, -⟩ := hacc univ isOpen_univ trivial
      obtain ⟨_, ⟨q, ⟨hq, hqD⟩, rfl⟩, hqE⟩ := mem_closure_iff.1 (hE _ hv) _
        (hb.isOpenMap _ (hL.inter ((hV.preimage hι).preimage continuous_fst)))
        ⟨(v, ⟨0, by simp⟩), ⟨hD0 v hv, hv⟩, hb₀ v⟩
      rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
      · exact disjoint_left.1 hCE (hl q hq hqD ⟨q.2.2.1, h⟩) hqE
      · exact hES _ hqE (hz q h ▸ q.1.2.1)
      · exact disjoint_left.1 hCE (hu q hq hqD ⟨h, q.2.2.2⟩) hqE
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) ∧ (0 : ℝ) ∈ closure (Ioo (-1 : ℝ) 0) := by simp
    rcases hhalf (Ioo 0 1) isOpen_Ioo h0.1 (fun s hs t ht => mul_pos hs.1 ht.1)
        (fun t ht r hr hr1 => ⟨mul_pos hr ht.1,
          (mul_le_of_le_one_left ht.1.le hr1).trans_lt ht.2⟩) with hu | hu <;>
      rcases hhalf (Ioo (-1) 0) isOpen_Ioo h0.2 (fun s hs t ht => mul_pos_of_neg_of_neg hs.2 ht.2)
        (fun t ht r hr hr1 => ⟨by nlinarith [ht.1, ht.2], mul_neg_of_pos_of_neg hr ht.2⟩)
        with hl | hl
    · exact (hsame P N hPN (fun y hy => hnS y (Or.inr hy)) hVN hu hl).elim
    · exact ⟨P, N, hP, hN, hPN, rfl, hVP _ hpV, hVN _ hpV,
        fun q hq hqD h => hu q hq hqD ⟨h, q.2.2.2⟩, fun q hq hqD h => hl q hq hqD ⟨q.2.2.1, h⟩⟩
    · exact ⟨N, P, hN, hP, hPN.symm, union_comm N P, hVN _ hpV, hVP _ hpV,
        fun q hq hqD h => hu q hq hqD ⟨h, q.2.2.2⟩, fun q hq hqD h => hl q hq hqD ⟨q.2.2.1, h⟩⟩
    · exact (hsame N P hPN.symm (fun y hy => hnS y (Or.inl hy)) hVP hu hl).elim
  have hnS' : ∀ y ∈ P' ∪ N', y ∉ S := hPN' ▸ hnS
  have := isCompact_iff_compactSpace.1 hS
  obtain ⟨C, hCp, hC, hCV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hpV)
  -- the collar lines of length one half that start away from `p`
  let K : Set M := b '' ((ι ⁻¹' (interior C)ᶜ) ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2)))
  have hK : IsCompact K := by
    refine (IsCompact.prod ?_ ?_).image hb.continuous
    · rw [(show IsEmbedding ι from
        IsEmbedding.inclusion sdiff_subset).isCompact_iff, image_preimage_eq_of_subset]
      · exact isOpen_interior.isClosed_compl.isCompact
      · intro v hv
        exact ⟨⟨v, v.2, fun h => hv ((show v = ⟨p, hp⟩ from Subtype.ext h) ▸
          mem_interior_iff_mem_nhds.2 hCp)⟩, rfl⟩
    · rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
      · exact isCompact_Icc
      · rw [Subtype.range_coe]
        exact Icc_subset_Ioo (by norm_num) (by norm_num)
  let G : Set (↥(S \ {p}) × Ioo (-1 : ℝ) 1) :=
    {q | |(q.2 : ℝ)| < 1 / 2} ∩ ((fun q => ι q.1) ⁻¹' Cᶜ ∪ L)
  have hG : IsOpen G := (isOpen_lt hval.abs continuous_const).inter
    ((hC.isOpen_compl.preimage (hι.comp continuous_fst)).union hL)
  have hcase : ∀ q ∈ G, (b q ∈ K) ∨ (q.1 ∈ D ∧ q ∈ L) := fun q ⟨ht, hq⟩ => by
    by_cases hv : ι q.1 ∈ C
    · exact Or.inr ⟨hCV hv, hq.resolve_left fun h => h hv⟩
    · exact Or.inl ⟨q, ⟨fun h => hv (interior_subset h), abs_le.1 (le_of_lt ht)⟩, rfl⟩
  have hG0 : ∀ v : ↥(S \ {p}), (v, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)) ∈ G := fun v =>
    ⟨by norm_num, (em (ι v ∈ C)).symm.imp id fun h => hD0 v (hCV h)⟩
  set A := b '' (G ∩ (fun q => (q.2 : ℝ)) ⁻¹' Ioi 0) ∪ (P' \ K)
  set B := b '' (G ∩ (fun q => (q.2 : ℝ)) ⁻¹' Iio 0) ∪ (N' \ K)
  have hdisj : Disjoint A B := disjoint_left.2 fun y hyA hyB => by
    rcases hyA with ⟨q, ⟨hq, hqt⟩, rfl⟩ | hyA <;> rcases hyB with ⟨q', ⟨hq', hqt'⟩, he⟩ | hyB
    · rw [hb.injective he] at hqt'
      exact lt_asymm (a := (q.2 : ℝ)) hqt' hqt
    · rcases hcase q hq with h | ⟨hv, hL'⟩
      · exact hyB.2 h
      · exact disjoint_left.1 hd' (hpos q hL' hv hqt) hyB.1
    · subst he
      rcases hcase q' hq' with h | ⟨hv, hL'⟩
      · exact hyA.2 h
      · exact disjoint_left.1 hd' hyA.1 (hneg q' hL' hv hqt')
    · exact disjoint_left.1 hd' hyA.1 hyB.1
  have hoff : Disjoint A S ∧ Disjoint B S := by
    constructor <;> rw [disjoint_left] <;> rintro y (⟨q, ⟨-, hq⟩, rfl⟩ | ⟨hy, -⟩) hyS
    · exact (ne_of_gt (show (0 : ℝ) < q.2 from hq)) (hbS q hyS)
    · exact hnS' y (Or.inl hy) hyS
    · exact (ne_of_lt (show (q.2 : ℝ) < 0 from hq)) (hbS q hyS)
    · exact hnS' y (Or.inr hy) hyS
  have hcover : A ∪ S ∪ B = b '' G ∪ (W \ K) := by
    refine Subset.antisymm ?_ ?_
    · have hW' : ∀ y ∈ P' ∪ N', y ∈ W := fun y hy => by rw [hPN', hPNW] at hy; exact hy.1
      rintro y (((⟨q, hq, rfl⟩ | ⟨hy, hyK⟩) | hy) | (⟨q, hq, rfl⟩ | ⟨hy, hyK⟩))
      · exact Or.inl ⟨q, hq.1, rfl⟩
      · exact Or.inr ⟨hW' y (Or.inl hy), hyK⟩
      · rcases eq_or_ne y p with rfl | hne
        · exact Or.inr ⟨(hWS ⟨y, hp⟩).2 hpV, fun ⟨q, _, hq⟩ => hbp q hq⟩
        · exact Or.inl ⟨_, hG0 ⟨y, hy, hne⟩, hb₀ _⟩
      · exact Or.inl ⟨q, hq.1, rfl⟩
      · exact Or.inr ⟨hW' y (Or.inr hy), hyK⟩
    · rintro y (⟨q, hq, rfl⟩ | ⟨hyW, hyK⟩)
      · rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
        · exact Or.inr (Or.inl ⟨q, ⟨hq, h⟩, rfl⟩)
        · exact Or.inl (Or.inr (hz q h ▸ q.1.2.1))
        · exact Or.inl (Or.inl (Or.inl ⟨q, ⟨hq, h⟩, rfl⟩))
      · by_cases hyS : y ∈ S
        · exact Or.inl (Or.inr hyS)
        · rcases (hPN'.trans hPNW).superset ⟨hyW, hyS⟩ with h | h
          · exact Or.inl (Or.inl (Or.inr ⟨h, hyK⟩))
          · exact Or.inr (Or.inr ⟨h, hyK⟩)
  have hclos : ∀ (Z : Set ℝ) (T : Set M), (0 : ℝ) ∈ closure Z → p ∈ closure T →
      S ⊆ closure (b '' (G ∩ (fun q => (q.2 : ℝ)) ⁻¹' Z) ∪ (T \ K)) := fun Z T hZ hT y hy => by
    rw [closure_union]
    rcases eq_or_ne y p with rfl | hne
    · refine Or.inr ?_
      rw [sdiff_eq, inter_comm]
      exact hK.isClosed.isOpen_compl.inter_closure ⟨fun ⟨q, _, hq⟩ => hbp q hq, hT⟩
    · refine Or.inl (image_closure_subset_closure_image hb.continuous
        ⟨_, hG.inter_closure ⟨hG0 ⟨y, hy, hne⟩, ?_⟩, hb₀ _⟩)
      rw [← (show IsOpenMap fun q : ↥(S \ {p}) × Ioo (-1 : ℝ) 1 => (q.2 : ℝ) from
        isOpen_Ioo.isOpenMap_subtype_val.comp
          isOpenMap_snd).preimage_closure_eq_closure_preimage hval]
      exact hZ
  refine isTwoSided_of_sides hM hS (fun x => ?_)
    ((hb.isOpenMap _ (hG.inter (isOpen_Ioi.preimage hval))).union (hP'.sdiff hK.isClosed))
    ((hb.isOpenMap _ (hG.inter (isOpen_Iio.preimage hval))).union (hN'.sdiff hK.isClosed))
    hdisj hoff.1 hoff.2
    (hcover ▸ (hb.isOpenMap _ hG).union (hW.sdiff hK.isClosed))
    (hclos _ _ (by simp) hP'p) (hclos _ _ (by simp) hN'p)
  rcases eq_or_ne (x : M) p with hx | hx
  · exact ⟨U, hU, (show (⟨p, hp⟩ : S) = x from Subtype.ext hx.symm) ▸ hpU, c, hc, hc₀⟩
  · let e : ({v : S | (v : M) ≠ p} : Set S) ≃ₜ ↥(S \ {p}) :=
      { toFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
        invFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨_, isOpen_ne_fun continuous_subtype_val continuous_const, hx,
      b ∘ e.prodCongr (Homeomorph.refl _), hb.comp (Homeomorph.isOpenEmbedding _),
      fun u => hb₀ (e u)⟩

end Canon
