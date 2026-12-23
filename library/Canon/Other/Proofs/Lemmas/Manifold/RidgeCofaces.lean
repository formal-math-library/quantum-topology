import Canon.Other.Proofs.Lemmas.Manifold.PL.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Simplex.BoundarySphere
import Canon.Other.Proofs.Lemmas.Topology.LocalDimension

/-!
# The two cofaces of a ridge

In a finite complex whose realisation is locally Euclidean of dimension `n`, a face on `n` vertices
lies in exactly two faces on `n + 1`: with none its neighbourhood would be a disc, with one a
half-ball, and two already fill a neighbourhood. So where the link of a vertex is a combinatorial
sphere, the ridges at that vertex lie in two top simplices.

## Main results

* `Canon.exists_pair_cofaces`
* `Canon.SimplicialComplex.exists_pair_cofaces_of_vertexLink`
-/

noncomputable section

open Set Metric
open scoped Topology

namespace Canon

universe u

variable {W : Type u} [Fintype W] [DecidableEq W]

/-- In a complex whose realisation is locally Euclidean of dimension `n`, a face on `n` vertices
lies in exactly two larger ones. -/
theorem exists_pair_cofaces {n : ℕ} (hn : 0 < n) (L : AbstractSimplicialComplex W)
    (hL : ∀ x : geometricRealization L,
      ∃ e : OpenPartialHomeomorph (geometricRealization L) (EuclideanSpace ℝ (Fin n)),
        x ∈ e.source)
    {s : Finset W} (hs : s ∈ L.faces) (hcard : s.card = n) :
    ∃ a b, a ≠ b ∧ a ∉ s ∧ b ∉ s ∧ insert a s ∈ L.faces ∧ insert b s ∈ L.faces ∧
      ∀ c, c ∉ s → insert c s ∈ L.faces → c = a ∨ c = b := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hnle : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  -- the barycentre of the face
  set c₀ : W → ℝ := fun v => if v ∈ s then (n : ℝ)⁻¹ else 0 with hc₀
  have hsum₀ : ∑ v, c₀ v = 1 := by
    simp [hc₀, Finset.sum_ite_mem, hcard, mul_inv_cancel₀ (show (n : ℝ) ≠ 0 by linarith)]
  have hc₀s : c₀ ∈ closedSimplex s :=
    ⟨⟨fun v => by simp only [hc₀]; split_ifs <;> linarith, hsum₀⟩, fun v hv => by simp [hc₀, hv]⟩
  let x₀ : geometricRealization L := ⟨c₀, mem_biUnion hs hc₀s⟩
  obtain ⟨e, hx₀⟩ := hL x₀
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 e.open_source x₀ hx₀
  set ε := min ε₀ ((n : ℝ)⁻¹ / 4) with hεdef
  have hε : 0 < ε := lt_min hε₀ (by linarith)
  have hεn : ε ≤ (n : ℝ)⁻¹ / 4 := min_le_right _ _
  have hAs : ball x₀ ε ⊆ e.source := (ball_subset_ball (min_le_left _ _)).trans hball
  -- near the barycentre the coordinates of the face are positive
  have hpos : ∀ y : W → ℝ, dist y c₀ < ε → ∀ v ∈ s, 0 < y v := fun y hy v hv => by
    have h1 := (dist_le_pi_dist y c₀ v).trans_lt hy
    rw [Real.dist_eq, show c₀ v = (n : ℝ)⁻¹ by simp [hc₀, hv]] at h1
    linarith [abs_lt.1 h1]
  -- so only the simplices at the face matter
  have hsupp : ∀ x ∈ ball x₀ ε, ∃ t ∈ L.faces, s ⊆ t ∧ x.1 ∈ closedSimplex t := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
    refine ⟨t, ht, fun v hv => ?_, hxt⟩
    by_contra hvt
    exact (hpos x.1 hx v hv).ne' (hxt.2 v hvt)
  have hext : ∀ t ∈ L.faces, s ⊆ t → ∀ a ∈ t, insert a s ∈ L.faces :=
    fun t ht hst a ha => (L.isRelLowerSet_faces ht).2
      (Finset.insert_subset ha hst) (Finset.insert_nonempty _ _)
  -- there is a coface, else a neighbourhood would fit into a disc of smaller dimension
  obtain ⟨a, has, haL⟩ : ∃ a, a ∉ s ∧ insert a s ∈ L.faces := by
    by_contra hU
    push Not at hU
    have hA : ∀ x ∈ ball x₀ ε, x.1 ∈ closedSimplex s := by
      intro x hx
      obtain ⟨t, ht, hst, hxt⟩ := hsupp x hx
      exact ⟨hxt.1, fun v hv => hxt.2 v fun hvt => hU v hv (hext t ht hst v hvt)⟩
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
    let g : (W → ℝ) → {v // v ∈ s.erase p} → ℝ := fun y v => y v
    have hle := finrank_le_of_continuousOn_injOn (h := fun u => g (e.symm u).1)
      (e.isOpen_image_of_subset_source isOpen_ball hAs)
      ⟨e x₀, x₀, mem_ball_self hε, rfl⟩
      ((continuous_pi fun v : {v // v ∈ s.erase p} => continuous_apply v.1).comp_continuousOn
        (continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.mono
          (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hAs hx)))))
      (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hxx
        simp only [e.left_inv (hAs hx), e.left_inv (hAs hx')] at hxx
        refine congrArg e (Subtype.ext (funext fun v => ?_))
        have heq : ∀ w ∈ s.erase p, x.1 w = x'.1 w := fun w hw => congrFun hxx ⟨w, hw⟩
        by_cases hvs : v ∈ s
        · by_cases hvp : v = p
          · have h1 := (hA x hx).1.2
            have h2 := (hA x' hx').1.2
            rw [← Finset.sum_subset s.subset_univ fun w _ hw => (hA x hx).2 w hw,
              ← Finset.add_sum_erase _ _ hp] at h1
            rw [← Finset.sum_subset s.subset_univ fun w _ hw => (hA x' hx').2 w hw,
              ← Finset.add_sum_erase _ _ hp, ← Finset.sum_congr rfl heq] at h2
            subst hvp
            linarith
          · exact heq v (Finset.mem_erase.2 ⟨hvp, hvs⟩)
        · rw [(hA x hx).2 v hvs, (hA x' hx').2 v hvs])
    rw [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_coe,
      Finset.card_erase_of_mem hp, hcard] at hle
    omega
  -- there is a second one, else a neighbourhood would be a half-ball
  obtain ⟨b, hba, hbs, hbL⟩ : ∃ b, b ≠ a ∧ b ∉ s ∧ insert b s ∈ L.faces := by
    by_contra hno
    push Not at hno
    have hA : ∀ x ∈ ball x₀ ε, x.1 ∈ closedSimplex (insert a s) := by
      intro x hx
      obtain ⟨t, ht, hst, hxt⟩ := hsupp x hx
      refine ⟨hxt.1, fun v hv => hxt.2 v fun hvt => ?_⟩
      rw [Finset.mem_insert, not_or] at hv
      exact hno v hv.1 hv.2 (hext t ht hst v hvt)
    refine not_contractibleSpace_punctured e (ball_mem_nhds x₀ hε) hAs ?_
    let T : Set (W → ℝ) := {y | (y ∈ closedSimplex (insert a s) ∧ dist y c₀ < ε) ∧ y ≠ c₀}
    let Φ : {x : geometricRealization L // x ∈ ball x₀ ε ∧ x ≠ x₀} ≃ₜ T :=
      { toFun := fun x => ⟨x.1.1, ⟨hA _ x.2.1, x.2.1⟩, fun hy => x.2.2 (Subtype.ext hy)⟩
        invFun := fun y => ⟨⟨y.1, mem_biUnion haL y.2.1.1⟩, y.2.1.2,
          fun hy => y.2.2 (congrArg Subtype.val hy)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have hconv : Convex ℝ {y : W → ℝ | y ∈ closedSimplex (insert a s) ∧ dist y c₀ < ε} := by
      intro y hy z hz p q hp hq hpq
      refine ⟨⟨convex_stdSimplex ℝ W hy.1.1 hz.1.1 hp hq hpq, fun v hv => ?_⟩,
        convex_ball c₀ ε hy.2 hz.2 hp hq hpq⟩
      simp [hy.1.2 v hv, hz.1.2 v hv]
    set c : W → ℝ := (1 - ε / 2) • c₀ + (ε / 2) • Pi.single a (1 : ℝ) with hc
    have hca : c a = ε / 2 := by simp [hc, hc₀, has]
    have hcmem : c ∈ closedSimplex (insert a s) := by
      refine ⟨convex_stdSimplex ℝ W hc₀s.1 (single_mem_stdSimplex ℝ a) (by linarith) (by linarith)
        (by ring), fun v hv => ?_⟩
      rw [Finset.mem_insert, not_or] at hv
      simp [hc, hc₀, hv.1, hv.2]
    have hcdist : dist c c₀ < ε := by
      refine (dist_pi_lt_iff hε).2 fun v => ?_
      rw [Real.dist_eq, abs_lt]
      simp only [hc, hc₀, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      constructor <;> split_ifs <;> nlinarith
    have hcT : c ∈ T := ⟨⟨hcmem, hcdist⟩, fun h' => by
      have := congrFun h' a
      rw [hca, show c₀ a = 0 by simp [hc₀, has]] at this
      linarith⟩
    have hstar : StarConvex ℝ c T := by
      intro y hy p q hp hq hpq
      refine ⟨hconv ⟨hcmem, hcdist⟩ hy.1 hp hq hpq, fun h' => ?_⟩
      have h0 : p * c a + q * y a = 0 := by simpa [hc₀, has] using congrFun h' a
      have hya : 0 ≤ y a := hy.1.1.1.1 a
      rw [hca] at h0
      have hp0 : p = 0 := by nlinarith [mul_nonneg hq hya]
      subst hp0
      rw [zero_add] at hpq
      subst hpq
      exact hy.2 (by simpa using h')
    have := hstar.contractibleSpace ⟨c, hcT⟩
    exact Φ.contractibleSpace
  refine ⟨a, b, hba.symm, has, hbs, haL, hbL, fun c hcs hcL => ?_⟩
  -- the two fill a neighbourhood, by invariance of domain
  by_contra hcab
  rw [not_or] at hcab
  let q := s.equivFinOfCardEq hcard
  let t : EuclideanSpace ℝ (Fin n) → ℝ := fun z => 1 - ∑ i, z i
  let φ : EuclideanSpace ℝ (Fin n) → W → ℝ := fun z v =>
    if hv : v ∈ s then z (q ⟨v, hv⟩) + 2 * min (t z) 0 / n
    else if v = a then max (t z) 0 else if v = b then max (-t z) 0 else 0
  have htc : Continuous t := by fun_prop
  have hφc : Continuous φ := continuous_pi fun v => by
    simp only [φ]
    split_ifs <;> fun_prop
  have hφa : ∀ z, φ z a = max (t z) 0 := fun z => by simp [φ, has]
  have hφb : ∀ z, φ z b = max (-t z) 0 := fun z => by simp [φ, hbs, hba]
  have hφ0 : ∀ z v, v ∉ s → v ≠ a → v ≠ b → φ z v = 0 := fun z v h h' h'' => by simp [φ, h, h', h'']
  have hφsum : ∀ z, ∑ v ∈ s, φ z v = ∑ i, z i + 2 * min (t z) 0 := fun z => by
    rw [← Finset.sum_coe_sort, ← q.symm.sum_comp]
    simp only [φ, Finset.coe_mem, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hφinj : Function.Injective φ := fun z z' hzz => by
    have hmm : ∀ w, t w = φ w a - φ w b := fun w => by
      rw [hφa, hφb]
      rcases le_total (t w) 0 with h | h <;> simp [h]
    have ht : t z = t z' := by rw [hmm, hmm, hzz]
    ext i
    have := congrFun hzz (q.symm i : W)
    simpa [φ, ht] using this
  let z₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ => (n : ℝ)⁻¹
  have hφz : φ z₀ = c₀ := by
    have ht : t z₀ = 0 := by
      simp [t, z₀, mul_inv_cancel₀ (show (n : ℝ) ≠ 0 by linarith)]
    funext v
    by_cases hv : v ∈ s <;> simp [φ, hv, ht, z₀, hc₀]
  let O : Set (EuclideanSpace ℝ (Fin n)) := φ ⁻¹' ball c₀ ε
  have hφL : ∀ z ∈ O, φ z ∈ geometricRealization L := fun z hz => by
    have hz' : ∀ v ∈ s, 0 < φ z v := hpos _ hz
    rcases le_total 0 (t z) with h | h
    · refine mem_biUnion haL ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
      · by_cases hv : v ∈ s
        · exact (hz' v hv).le
        · simp only [φ, dif_neg hv]
          split_ifs <;> simp
      · rw [← Finset.sum_subset (insert a s).subset_univ fun v _ hv => ?_,
          Finset.sum_insert has, hφa, hφsum, max_eq_left h, min_eq_right h]
        · simp [t]
        · rw [Finset.mem_insert, not_or] at hv
          by_cases hvb : v = b
          · rw [hvb, hφb, max_eq_right (neg_nonpos.2 h)]
          · exact hφ0 z v hv.2 hv.1 hvb
      · rw [Finset.mem_insert, not_or] at hv
        by_cases hvb : v = b
        · rw [hvb, hφb, max_eq_right (neg_nonpos.2 h)]
        · exact hφ0 z v hv.2 hv.1 hvb
    · refine mem_biUnion hbL ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
      · by_cases hv : v ∈ s
        · exact (hz' v hv).le
        · simp only [φ, dif_neg hv]
          split_ifs <;> simp
      · rw [← Finset.sum_subset (insert b s).subset_univ fun v _ hv => ?_,
          Finset.sum_insert hbs, hφb, hφsum, max_eq_left (neg_nonneg.2 h), min_eq_left h]
        · simp [t]
          ring
        · rw [Finset.mem_insert, not_or] at hv
          by_cases hva : v = a
          · rw [hva, hφa, max_eq_right h]
          · exact hφ0 z v hv.2 hva hv.1
      · rw [Finset.mem_insert, not_or] at hv
        by_cases hva : v = a
        · rw [hva, hφa, max_eq_right h]
        · exact hφ0 z v hv.2 hva hv.1
  let ψ : EuclideanSpace ℝ (Fin n) → geometricRealization L := fun z =>
    if hz : φ z ∈ geometricRealization L then ⟨φ z, hz⟩ else x₀
  have hψ : ∀ z ∈ O, (ψ z).1 = φ z := fun z hz => by simp [ψ, hφL z hz]
  have hψm : MapsTo ψ O (ball x₀ ε) := fun z hz => by
    show dist (ψ z).1 c₀ < ε
    rw [hψ z hz]
    exact hz
  have hψc : ContinuousOn ψ O := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hφc.continuousOn.congr hψ
  have hopen := isOpen_image_of_continuousOn_injOn (isOpen_ball.preimage hφc)
    (e.continuousOn.comp hψc fun z hz => hAs (hψm hz)) fun z hz z' hz' hzz => hφinj (by
      rw [← hψ z hz, ← hψ z' hz', e.injOn (hAs (hψm hz)) (hAs (hψm hz')) hzz])
  have hz₀ : z₀ ∈ O := by simp [O, hφz, hε]
  have hψ₀ : ψ z₀ = x₀ := Subtype.ext ((hψ z₀ hz₀).trans hφz)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1
    (e.isOpen_inter_preimage hopen) x₀ ⟨hx₀, z₀, hz₀, congrArg e hψ₀⟩
  set η : ℝ := min (δ / 2) (ε / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (by linarith)
  set y : W → ℝ := (1 - η) • c₀ + η • Pi.single c (1 : ℝ) with hy
  have hycL : y ∈ geometricRealization L := mem_biUnion hcL
    ⟨convex_stdSimplex ℝ W hc₀s.1 (single_mem_stdSimplex ℝ c) (by linarith) hη0.le (by ring),
      fun v hv => by
        rw [Finset.mem_insert, not_or] at hv
        simp [hy, hc₀, hv.1, hv.2]⟩
  have hyd : dist y c₀ ≤ η := (dist_pi_le_iff hη0.le).2 fun v => by
    rw [Real.dist_eq, abs_le]
    simp only [hy, hc₀, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    constructor <;> split_ifs <;> nlinarith
  have hmem : (⟨y, hycL⟩ : geometricRealization L) ∈ ball x₀ δ :=
    lt_of_le_of_lt (show dist (⟨y, hycL⟩ : geometricRealization L) x₀ ≤ η from hyd)
      ((min_le_left _ _).trans_lt (by linarith))
  obtain ⟨-, z, hz, hzy⟩ := hδsub hmem
  have hzc : φ z c = y c := by
    rw [← hψ z hz, e.injOn (hAs (hψm hz)) (hAs
      (lt_of_le_of_lt (show dist (⟨y, hycL⟩ : geometricRealization L) x₀ ≤ η from hyd)
        ((min_le_right _ _).trans_lt (by linarith)))) hzy]
  rw [hφ0 z c hcs hcab.1 hcab.2] at hzc
  simp [hy, hc₀, hcs] at hzc
  linarith

namespace SimplicialComplex

variable {V : Type u} [DecidableEq V]

/-- Where the link of a vertex `v` is a combinatorial sphere of dimension `n`, a face on `n + 1`
vertices containing `v` lies in exactly two faces with one vertex more. -/
theorem exists_pair_cofaces_of_vertexLink {K : AbstractSimplicialComplex V} {v : V} {n : ℕ}
    (hn : 0 < n) [Fintype (linkVertices K {v})]
    (h : IsCombinatorialSphere n (vertexLink K v)) {t : Finset V} (ht : t ∈ K.faces) (hv : v ∈ t)
    (hcard : t.card = n + 1) :
    ∃ a b, a ≠ b ∧ a ∉ t ∧ b ∉ t ∧ insert a t ∈ K.faces ∧ insert b t ∈ K.faces ∧
      ∀ c, c ∉ t → insert c t ∈ K.faces → c = a ∨ c = b := by
  classical
  obtain ⟨h⟩ := h
  let h' : geometricRealization (vertexLink K v) ≃ₜ geometricRealization (simplexBoundary n) :=
    { toFun := fun x => ⟨h.toFun x, h.mapsTo x.2⟩
      invFun := fun y => ⟨h.invFun y, h.mapsTo_inv y.2⟩
      left_inv := fun x => Subtype.ext (h.leftInvOn x.2)
      right_inv := fun y => Subtype.ext (h.rightInvOn y.2)
      continuous_toFun := (h.isPiecewiseAffineOn.1.domRestrict).subtype_mk _
      continuous_invFun := (h.isPiecewiseAffineOn_inv.1.domRestrict).subtype_mk _ }
  have hchart : ∀ x : geometricRealization (vertexLink K v),
      ∃ e : OpenPartialHomeomorph (geometricRealization (vertexLink K v))
        (EuclideanSpace ℝ (Fin n)), x ∈ e.source := fun x => by
    obtain ⟨e, he⟩ := exists_chart_simplexBoundary (h' x)
    exact ⟨h'.toOpenPartialHomeomorph.trans e, by simp [he]⟩
  have hw : ∀ w ∈ t.erase v, w ∈ linkVertices K {v} := fun w hw => by
    rw [Finset.mem_erase] at hw
    refine ⟨by simp [hw.1], (K.isRelLowerSet_faces ht).2 ?_ (Finset.insert_nonempty _ _)⟩
    exact Finset.insert_subset hw.2 (Finset.singleton_subset_iff.2 hv)
  let σ := (t.erase v).subtype (· ∈ linkVertices K {v})
  have hσ : insert v (σ.map (Function.Embedding.subtype _)) = t := by
    rw [Finset.subtype_map_of_mem hw, Finset.insert_erase hv]
  have hσc : σ.card = n := by
    rw [← Finset.card_map (Function.Embedding.subtype _), Finset.subtype_map_of_mem hw,
      Finset.card_erase_of_mem hv, hcard, Nat.add_sub_cancel]
  have hσf : σ ∈ (vertexLink K v).faces := ⟨Finset.card_pos.1 (by omega), by rw [hσ]; exact ht⟩
  obtain ⟨a, b, hab, ha, hb, haf, hbf, huniq⟩ := Canon.exists_pair_cofaces hn _ hchart hσf hσc
  have key : ∀ c, c ∉ σ → insert c σ ∈ (vertexLink K v).faces →
      (c : V) ∉ t ∧ insert (c : V) t ∈ K.faces := by
    intro c hc hcf
    have hcv : (c : V) ≠ v := fun e => c.2.1 (Finset.mem_singleton.2 e)
    refine ⟨fun hm => hc (by simp [σ, hcv, hm]), ?_⟩
    have := hcf.2
    rwa [Finset.map_insert, Finset.insert_comm, hσ] at this
  refine ⟨a, b, fun e => hab (Subtype.ext e), (key a ha haf).1, (key b hb hbf).1,
    (key a ha haf).2, (key b hb hbf).2, fun c hc hcf => ?_⟩
  have hcv : c ≠ v := fun e => hc (e ▸ hv)
  have hcl : c ∈ linkVertices K {v} := ⟨by simp [hcv], (K.isRelLowerSet_faces hcf).2
    (Finset.insert_subset (Finset.mem_insert_self c t)
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hv))) (Finset.insert_nonempty _ _)⟩
  have := huniq ⟨c, hcl⟩ (by simp [σ, hc]) ⟨Finset.insert_nonempty _ _, by
    rwa [Finset.map_insert, Finset.insert_comm, hσ]⟩
  exact this.imp (congrArg Subtype.val) (congrArg Subtype.val)

end SimplicialComplex

end Canon

end
