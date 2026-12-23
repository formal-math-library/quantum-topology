/-
The lifts of the vertices of a subdivision to the tetrahedra.
-/
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideLifts
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideCrossingPath
import Canon.Lemmas.NormalSurfaces.Sweep.Padding

/-!
# Lifts of the vertices of a subdivision

The vertices of a subdivision of the second subdivision lift to finitely many points of each
tetrahedron.  Corners and middles of edges are among them, consecutive lifts on an edge span
lifted edges, and every face of the subdivision lifts to a chamber.

## Main definitions

* `NormalSurfaces.liftSet`, `NormalSurfaces.coordValues`: the lifts and their coordinates.

## Main results

* `NormalSurfaces.eq_single_of_spot_eq_vertex`: only corners go to the vertices of the gluing.
* `NormalSurfaces.isLiftedEdge_of_consecutive`: consecutive lifts span lifted edges.
-/

open Equiv Set Finset Geometry Canon Canon.BarycentricChamber

noncomputable section

namespace NormalSurfaces

variable {σ : Type} (K : TetrahedralGluing σ) [DecidableEq K.secondSubdivision.Vertices]
  [Fintype K.secondSubdivision.Vertices]
  (T : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ))

/-- The lifts of vertices with all coordinates off `S` zero. -/
def liftSet (t : σ) (S : Finset (Fin 4)) : Set (Fin 4 → ℝ) :=
  {y | y ∈ stdSimplex ℝ (Fin 4) ∧ (∀ d, d ∉ S → y d = 0) ∧ spot K t y ∈ T.vertices}

omit [Fintype K.secondSubdivision.Vertices] in
/-- There are finitely many lifts. -/
theorem finite_liftSet (hfin : T.faces.Finite) (t : σ) (S : Finset (Fin 4)) :
    (liftSet K T t S).Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun q : Perm (Fin 4) × Perm (Fin 4) =>
    (Set.Finite.of_finite_image (s := chamber q.1 q.2 ∩ spot K t ⁻¹' T.vertices)
      ((hfin.preimage Finset.singleton_injective.injOn).subset
        (image_subset_iff.2 inter_subset_right))
      ((injOn_spot K t q.1 q.2).mono inter_subset_left))) fun y hy => ?_
  obtain ⟨π, ρ, h⟩ := exists_mem_chamber hy.1
  exact mem_iUnion.2 ⟨(π, ρ), h, hy.2.2⟩

/-- The values of a coordinate at the lifts. -/
def coordValues (hfin : T.faces.Finite) (t : σ) (S : Finset (Fin 4)) (c : Fin 4) : Finset ℝ :=
  ((finite_liftSet K T hfin t S).image fun y => y c).toFinset

omit [Fintype K.secondSubdivision.Vertices] in
/-- The values are those taken. -/
theorem mem_coordValues {hfin : T.faces.Finite} {t : σ} {S : Finset (Fin 4)} {c : Fin 4} {x : ℝ} :
    x ∈ coordValues K T hfin t S c ↔ ∃ y ∈ liftSet K T t S, y c = x := by
  simp [coordValues]

omit [Fintype K.secondSubdivision.Vertices] in
/-- The corners of the tetrahedra go to the original vertices. -/
theorem spot_single (t : σ) (a : Fin 4) :
    spot K t (Pi.single a 1) = K.secondWeights (K.vertex t a) := by
  rw [spot, K.pointIn_of_mem t (single_mem_stdSimplex ℝ a)]
  rfl

variable {K T}

omit [Fintype K.secondSubdivision.Vertices] in
/-- A point of a tetrahedron with the image of a vertex is a corner. -/
theorem eq_single_of_spot_eq_vertex {t t' : σ} {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    {a : Fin 4} (h : spot K t y = K.secondWeights (K.vertex t' a)) :
    ∃ b, y = Pi.single b 1 := by
  rw [spot, K.pointIn_of_mem t hy] at h
  obtain ⟨b, hb⟩ := TetrahedralGluing.mem_of_mk_eq (G := K)
    (S := {q | ∃ b, ∀ c, c ≠ b → (q.2 : Fin 4 → ℝ) c = 0})
    (fun x ⟨b, hb⟩ z hxz => by
      obtain ⟨e, -, -, hc⟩ := hxz
      refine ⟨K.vertexMap (x.1, e) b, fun c hcb => ?_⟩
      rw [← Equiv.apply_symm_apply (K.vertexMap (x.1, e)) c, hc]
      exact hb _ fun he => hcb (by rw [← he, Equiv.apply_symm_apply]))
    (p := ⟨t', Pi.single a 1, single_mem_stdSimplex ℝ a⟩)
    ⟨a, fun c hc => Pi.single_eq_of_ne hc _⟩ (K.injective_secondWeights h).symm
  refine ⟨b, funext fun c => ?_⟩
  rcases eq_or_ne c b with rfl | hc
  · rw [Pi.single_eq_same]
    exact (Fintype.sum_eq_single c hb).symm.trans hy.2
  · rw [Pi.single_eq_of_ne hc]
    exact hb c hc

/-- A point of the simplex sent by the centred coordinates to a corner is a vertex of the second
subdivision. -/
theorem spot_mem_vertices_of_toCentred (hT : IsSubdivision T (subdivisionComplex K)) (t : σ)
    {π : Perm (Fin 4)} {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) (hπ : Antitone (y ∘ π))
    {j : Fin 4} (h : toCentred (y ∘ π) = Pi.single j 1) : spot K t y ∈ T.vertices := by
  have ea : Antitone (Pi.single 0 1 : Fin 4 → ℝ) := Fin.antitone_iff_succ_le.2 fun i => by
    fin_cases i <;> simp
  have er : toCentred (y ∘ π) ∘ swap 0 j = Pi.single 0 1 := funext fun i => by
    rw [Function.comp_apply, h]
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne]
      intro e
      exact hi (by simpa using congrArg (swap 0 j) e)
  have hc : y ∈ chamber π (swap 0 j) := ⟨hy, hπ, er ▸ ea⟩
  have ec : toCentred (Pi.single 0 1) = Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [toCentred]
  have he : spot K t y =
      SpineModels.corner (K.secondSubdivision.cornerVertex (((t, π), swap 0 j), 0)) := by
    funext v
    rw [spot_eq K t hc, K.chamberWeights_apply]
    simp only [er, ec]
    rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
    simp [SpineModels.corner, Pi.single_apply, eq_comm]
  rw [he]
  exact singleton_corner_mem_faces K hT _

/-- A corner of a tetrahedron is a lift. -/
theorem single_mem_liftSet (hT : IsSubdivision T (subdivisionComplex K)) (t : σ) {a : Fin 4}
    {S : Finset (Fin 4)} (ha : a ∈ S) : Pi.single a 1 ∈ liftSet K T t S := by
  refine ⟨single_mem_stdSimplex ℝ a, fun d hd => Pi.single_eq_of_ne (fun e : d = a => hd (e ▸ ha))
      _,
    ?_⟩
  have e : (Pi.single a 1 : Fin 4 → ℝ) ∘ swap 0 a = Pi.single 0 1 := funext fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [Function.comp_apply, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne]
      intro e; exact hi (by simpa using congrArg (swap 0 a) e)
  refine spot_mem_vertices_of_toCentred hT t (single_mem_stdSimplex ℝ a) (π := swap 0 a)
    (e ▸ Fin.antitone_iff_succ_le.2 fun i => by fin_cases i <;> simp) (j := 0) ?_
  rw [e]
  funext i; fin_cases i <;> simp [toCentred]

/-- The middle of an edge of a tetrahedron is a lift. -/
theorem middle_mem_liftSet (hT : IsSubdivision T (subdivisionComplex K)) (t : σ) {a b : Fin 4}
    (hab : a ≠ b) :
    (fun c => if c = a ∨ c = b then (1 / 2 : ℝ) else 0) ∈ liftSet K T t {a, b} := by
  obtain ⟨π, h₀, h₁⟩ : ∃ π : Perm (Fin 4), π 0 = a ∧ π 1 = b :=
    (by decide : ∀ a b : Fin 4, a ≠ b → ∃ π : Perm (Fin 4), π 0 = a ∧ π 1 = b) a b hab
  set y : Fin 4 → ℝ := fun c => if c = a ∨ c = b then (1 / 2 : ℝ) else 0 with hy
  have e : y ∘ π = ![1 / 2, 1 / 2, 0, 0] := funext fun i => by
    simp only [Function.comp_apply, hy, ← h₀, ← h₁, π.injective.eq_iff]
    fin_cases i <;> simp
  have hmem : y ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun c => ?_, ?_⟩
    · simp only [hy]; split_ifs <;> norm_num
    · rw [← Equiv.sum_comp π, Fin.sum_univ_four]
      have := congrFun e
      simp only [Function.comp_apply] at this
      simp only [this, Matrix.cons_val]
      norm_num
  refine ⟨hmem, fun d hd => by simp_all, spot_mem_vertices_of_toCentred hT t hmem (π := π)
    (e ▸ Fin.antitone_iff_succ_le.2 fun i => by fin_cases i <;> simp) (j := 1) ?_⟩
  rw [e]
  funext i; fin_cases i <;> simp [toCentred]

omit [Fintype K.secondSubdivision.Vertices] in
/-- A lift on an edge is known by one coordinate. -/
theorem liftSet_apply_snd {t : σ} {a b : Fin 4} (hab : a ≠ b) {y : Fin 4 → ℝ}
    (hy : y ∈ liftSet K T t {a, b}) : y b = 1 - y a := by
  have := (Fintype.sum_eq_add a b hab fun e he => hy.2.1 e (by simp [he.1, he.2])).symm.trans hy.1.2
  linarith

omit [Fintype K.secondSubdivision.Vertices] in
/-- The lifts on an edge with one coordinate are equal. -/
theorem liftSet_ext {t : σ} {a b : Fin 4} (hab : a ≠ b) {y z : Fin 4 → ℝ}
    (hy : y ∈ liftSet K T t {a, b}) (hz : z ∈ liftSet K T t {a, b}) (h : y a = z a) : y = z := by
  funext c
  by_cases hc : c = a ∨ c = b
  · rcases hc with rfl | rfl
    · exact h
    · rw [liftSet_apply_snd hab hy, liftSet_apply_snd hab hz, h]
  · rw [hy.2.1 c (by simpa using hc), hz.2.1 c (by simpa using hc)]

/-- Neighbouring lifts on an edge span a lifted edge. -/
theorem isLiftedEdge_of_consecutive (hT : IsSubdivision T (subdivisionComplex K)) {t : σ}
    {a b : Fin 4} (hab : a ≠ b) {y z : Fin 4 → ℝ} (hy : y ∈ liftSet K T t {a, b})
    (hz : z ∈ liftSet K T t {a, b}) (hlt : y a < z a)
    (hgap : ∀ x ∈ liftSet K T t {a, b}, x a ≤ y a ∨ z a ≤ x a) : IsLiftedEdge K T t y z := by
  classical
  set m : Fin 4 → ℝ := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z with hm
  have hmS : m ∈ stdSimplex ℝ (Fin 4) :=
    convex_stdSimplex ℝ _ hy.1 hz.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨π, ρ, hmc⟩ := exists_mem_chamber hmS
  obtain ⟨s₀, hs₀, hms₀⟩ :=
    SimplicialComplex.mem_space_iff.1 (hT.space_eq.symm ▸ spot_mem_space K t m)
  obtain ⟨s, hss, hne, hms⟩ := Canon.exists_mem_openFace hms₀
  have hs := T.down_closed hs₀ hss hne
  obtain ⟨l, w, hl, hw₁, hwm⟩ := exists_lifts K T hT t hmc hs hms
  have hlift : ∀ v ∈ s, l v ∈ liftSet K T t {a, b} := fun v hv => by
    refine ⟨(hl v hv).1.1, fun d hd => ?_, ?_⟩
    · refine eq_zero_of_sum_eq_zero (fun u hu => (hl u hu).1.1) (fun u hu => (hl u hu).2.2) ?_ hv
      rw [hwm]
      simp [hm, hy.2.1 d hd, hz.2.1 d hd]
    · rw [(hl v hv).2.1]
      exact T.down_closed hs (by simpa using hv) (Finset.singleton_nonempty _)
  have hma : ∑ v ∈ s, w v * l v a = (y a + z a) / 2 := by
    have := congrFun hwm a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    simp [hm]
    ring
  obtain ⟨v, hv, hva⟩ : ∃ v ∈ s, l v a ≤ y a := by
    by_contra! h
    have : ∑ v ∈ s, w v * z a ≤ ∑ v ∈ s, w v * l v a := Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left ((hgap _ (hlift v hv)).resolve_left (h v hv).not_ge)
        (hl v hv).2.2.le
    rw [← Finset.sum_mul, hw₁, hma] at this
    linarith
  obtain ⟨u, hu, hua⟩ : ∃ u ∈ s, z a ≤ l u a := by
    by_contra! h
    have : ∑ v ∈ s, w v * l v a ≤ ∑ v ∈ s, w v * y a := Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left ((hgap _ (hlift v hv)).resolve_right (h v hv).not_ge)
        (hl v hv).2.2.le
    rw [← Finset.sum_mul, hw₁, hma] at this
    linarith
  have hedge : IsLiftedEdge K T t (l v) (l u) := by
    refine ⟨fun e => ?_, ⟨π, ρ, (hl v hv).1, (hl u hu).1⟩, ?_⟩
    · rw [← e] at hua; linarith
    · rw [(hl v hv).2.1, (hl u hu).2.1]
      exact T.down_closed hs (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hu))
        (Finset.insert_nonempty _ _)
  have between : ∀ x ∈ liftSet K T t {a, b}, l v a ≤ x a → x a ≤ l u a → x = l v ∨ x = l u := by
    intro x hx h₁ h₂
    refine hedge.eq_of_mem_segment (mem_segment_of_apply hab (fun e he he' =>
      ⟨(hlift v hv).2.1 e (by simp [he, he']), (hlift u hu).2.1 e (by simp [he, he']),
        hx.2.1 e (by simp [he, he'])⟩) (hlift v hv).1 (hlift u hu).1 hx.1 ?_) hx.2.2
    rw [segment_eq_Icc (h₁.trans h₂)]
    exact ⟨h₁, h₂⟩
  obtain rfl : y = l v := (between y hy hva (hlt.le.trans hua)).resolve_right fun e => by
    rw [← e] at hua; linarith
  obtain rfl : z = l u := (between z hz (hva.trans hlt.le) hua).resolve_left fun e => by
    have := congrFun e a
    linarith
  exact hedge

/-- Every face of the subdivision lifts to a chamber of some tetrahedron. -/
theorem exists_lifts_of_mem_faces (hT : IsSubdivision T (subdivisionComplex K))
    {s : Finset (K.secondSubdivision.Vertices → ℝ)} (hs : s ∈ T.faces) :
    ∃ (t : σ) (π ρ : Perm (Fin 4)) (l : (K.secondSubdivision.Vertices → ℝ) → Fin 4 → ℝ),
      ∀ v ∈ s, l v ∈ chamber π ρ ∧ spot K t (l v) = v := by
  have hne : s.Nonempty := T.nonempty_of_mem_faces hs
  set z := ∑ v ∈ s, (s.card : ℝ)⁻¹ • v with hz
  have hopen : z ∈ openFace s := ⟨fun _ => (s.card : ℝ)⁻¹, fun v _ => by
    simpa using hne.card_pos, by simp [hne.card_pos.ne'], rfl⟩
  have hX : z ∈ (subdivisionComplex K).space :=
    hT.space_eq ▸ T.convexHull_subset_space hs (Canon.openFace_subset_convexHull s hopen)
  rw [subdivisionComplex, ← K.range_secondWeights] at hX
  obtain ⟨x, hx⟩ := hX
  obtain ⟨⟨t, y⟩, rfl⟩ := Quot.mk_surjective x
  obtain ⟨π, ρ, hy⟩ := exists_mem_chamber y.2
  obtain ⟨l, w, hl, -⟩ := exists_lifts K T hT t hy hs
    (by rwa [spot, K.pointIn_of_mem t y.2, hx])
  exact ⟨t, π, ρ, l, fun v hv => ⟨(hl v hv).1, (hl v hv).2.1⟩⟩

omit [Fintype K.secondSubdivision.Vertices] in
/-- The numbers of lifts are bounded. -/
theorem exists_liftSet_bound [Finite σ] : ∃ M, ∀ t, (liftSet K T t Finset.univ).ncard ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun t => (liftSet K T t Finset.univ).ncard).bddAbove
  exact ⟨M, fun t => hM ⟨t, rfl⟩⟩

/-- A point of an edge with a given weight. -/
theorem exists_point {N : ℕ} {a b : Fin 4} (hab : a ≠ b) {k : ℕ} (hk : k ≤ N + 1) :
    ∃ p : Point N, (∀ c, c ≠ a → c ≠ b → p.1 c = 0) ∧ p.1 a = k :=
  ⟨⟨fun c => if c = a then k else if c = b then N + 1 - k else 0,
    (Fintype.sum_eq_add a b hab fun c hc => by simp [hc.1, hc.2]).trans (by
      simp [hab.symm]; omega), a, b, fun c hca hcb => by simp [hca, hcb]⟩,
    fun c hca hcb => by simp [hca, hcb], by simp⟩

omit [DecidableEq K.secondSubdivision.Vertices] [Fintype K.secondSubdivision.Vertices] in
/-- The edge of a point. -/
theorem exists_pair {N : ℕ} (p : Point N) :
    ∃ a b, a ≠ b ∧ ∀ c, c ≠ a → c ≠ b → p.1 c = 0 := by
  obtain ⟨a, b, h⟩ := p.2.2
  rcases eq_or_ne a b with rfl | hab
  · obtain ⟨d, hd⟩ := exists_ne a
    exact ⟨a, d, hd.symm, fun c hc _ => h c hc hc⟩
  · exact ⟨a, b, hab, h⟩

end NormalSurfaces
