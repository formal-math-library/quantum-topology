/-
The signs of a triangulated collapsed manifold exist, are unique and are opposite across faces.
-/
import Canon.Lemmas.Ptolemy.SignsExistence
import Canon.Lemmas.StatementNotions.Ptolemy.AvoidExcluded
import Canon.Ptolemy.CollapseSigns

/-!
# Signs of the tetrahedra, cone points off the vertices allowed

A gluing with a homeomorphism onto an oriented compact 3-manifold with collapsed boundary has one
tuple of signs, each `1` or `-1`; for a finite ordered gluing the induced signs of two paired
faces are opposite; when every cone point is a vertex they are the signs of the complement of the
vertices in the manifold.

Route: near a point of a common face that is no cone point two tetrahedra are parametrised by
one map, as near the centre of the face when no cone point lies there.

## Main results

* `Ptolemy.existsUnique_hasCollapseSigns_of_compactSpace`: the signs.
* `Ptolemy.HasCollapseSigns.eq_one_or_neg_one`: they are units.
* `Ptolemy.HasCollapseSigns.neg_orientation`: those of the opposite orientation.
* `Ptolemy.HasCollapseSigns.partner_eq_neg`: opposite signs across a face.
* `Ptolemy.hasSigns_complementMap_iff_hasCollapseSigns`: the case that all cone points are vertices.
-/

noncomputable section

open Set Filter Topology TetrahedralGluing
open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) 1 M] {τ : Type v} {g : TetrahedralGluing τ}
  {h : g.space ≃ₜ BoundaryCollapse M} {ε : τ → ℤ}

/-- Every gluing and homeomorphism onto a compact collapsed manifold have one tuple of signs. -/
theorem existsUnique_hasCollapseSigns_of_compactSpace [CompactSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (g : TetrahedralGluing τ)
    (h : g.space ≃ₜ BoundaryCollapse M) : ∃! ε, HasCollapseSigns o g h ε := by
  choose s hs using exists_sign_of_openTetrahedron g h o
  refine ⟨s, fun t y f hy hb hev => hs t y f hy hb hev, fun ε hε => funext fun t => ?_⟩
  obtain ⟨F, f, -, -, hop, ⟨y, hy⟩, -, -, hl, -⟩ := exists_openTetrahedron_lift g h t
  have hev : ∀ᶠ z in 𝓝 y, LiftsAt g h t f z :=
    eventually_of_mem (hop.mem_nhds hy) fun z hz => (hl z hz).2
  exact hasLocalSign_unique_of_lift hy.1 (hl y hy).1 hev (hε t y f hy.1 (hl y hy).1 hev)
    (hs t y f hy.1 (hl y hy).1 hev)

variable {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The signs are `1` and `-1`. -/
theorem HasCollapseSigns.eq_one_or_neg_one [CompactSpace M] (hε : HasCollapseSigns o g h ε)
    (t : τ) : ε t = 1 ∨ ε t = -1 := by
  obtain ⟨F, f, -, -, hop, ⟨y, hy⟩, -, -, hl, -⟩ := exists_openTetrahedron_lift g h t
  exact (hε t y f hy.1 (hl y hy).1
    (eventually_of_mem (hop.mem_nhds hy) fun z hz => (hl z hz).2)).eq_one_or_neg_one

/-- The signs for the opposite orientation are the negatives. -/
theorem HasCollapseSigns.neg_orientation (hε : HasCollapseSigns o g h ε) :
    HasCollapseSigns (-o) g h (-ε) :=
  fun t y f hy hb hev => hasLocalSign_neg_orientation (hε t y f hy hb hev)

/-- When every cone point is a vertex these are the signs of the complement of the vertices in
the manifold. -/
theorem hasSigns_complementMap_iff_hasCollapseSigns
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) :
    HasSigns o g (g.complementMap h hcone) ε ↔ g.IsOrdered ∧ HasCollapseSigns o g h ε := by
  have hO := isOpen_openTetrahedron
  have hcentre : (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)) ∈ openTetrahedron :=
    fun i => Fin.cases (by norm_num [simplexPoint]) (fun j => by norm_num [simplexPoint]) i
  set ι := g.complementMap h hcone
  have hι := g.isEmbedding_complementMap h hcone
  have hc : ∀ t, ContinuousOn (tetrahedronMap g ι t) openTetrahedron := fun t =>
    (continuousOn_tetrahedronMap g ι t).mono fun _ => mem_domain_of_mem_openTetrahedron
  have hlift : ∀ t, ∀ y ∈ openTetrahedron, LiftsAt g h t (tetrahedronMap g ι t) y ∧
      tetrahedronMap g ι t y ∉ (𝓡∂ 3).boundary M := by
    intro t y hy
    have hd := mem_domain_of_mem_openTetrahedron hy
    rw [tetrahedronMap_of_mem g ι hd]
    refine ⟨⟨hd.1, ?_⟩, g.notMem_boundary_complementMap h hcone _⟩
    exact (congrArg (Quot.mk _) (tetrahedronMap_of_mem g ι hd)).trans (g.mk_complementMap h hcone _)
  constructor
  · intro hs
    refine ⟨hs.isOrdered, fun t y f hy _ hev => ?_⟩
    exact ((hs.sign t).of_isPreconnected (by norm_num) hO (hc t)
      (injOn_tetrahedronMap hι.injective t) convex_openTetrahedron.isPreconnected subset_rfl
      hcentre (z := y) hy).congr (eventuallyEq_of_lift hev
        (eventually_of_mem (hO.mem_nhds hy) fun z hz => (hlift t z hz).1)
        (eventually_of_mem (hO.mem_nhds hy) fun z hz => (hlift t z hz).2)).symm
  · rintro ⟨hord, hs⟩
    exact ⟨hord, hι, fun t => hs t _ _ hcentre (hlift t _ hcentre).2
      (eventually_of_mem (hO.mem_nhds hcentre) fun z hz => (hlift t z hz).1)⟩

private lemma simplexPoint_add_smul_sub (y p q : EuclideanSpace ℝ (Fin 3)) (s : ℝ) (c : Fin 4) :
    simplexPoint (y + s • (p - q)) c =
      simplexPoint y c + s * (simplexPoint p c - simplexPoint q c) := by
  refine Fin.cases ?_ (fun j => ?_) c
  · simp [simplexPoint, Fin.sum_univ_three]
    ring
  · simp [simplexPoint]

/-- **Two faces that are glued have opposite induced signs.** -/
theorem HasCollapseSigns.partner_eq_neg [CompactSpace M] [Finite τ] (hord : g.IsOrdered)
    (hε : HasCollapseSigns o g h ε) (f : τ × Fin 4) :
    ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)) := by
  classical
  set σ := g.vertexMap f with hσ
  have hdet := det_reflectMatrix σ f.2 (hord f)
  rw [g.vertexMap_self f] at hdet
  set a := f.2 with ha
  set d : ℤ := -(-1) ^ ((a : ℕ) + ((g.partner f).2 : ℕ)) with hd
  have hD' : (reflectLinear σ a).det = (d : ℝ) := by rw [det_reflectLinear, hdet]
  have hd1 : d = 1 ∨ d = -1 := by
    rcases neg_one_pow_eq_or ℤ ((a : ℕ) + ((g.partner f).2 : ℕ)) with h | h <;> simp [d, h]
  have hne : (reflectLinear σ a).det ≠ 0 := by
    rw [hD']
    rcases hd1 with h | h <;> norm_num [h]
  let L := (reflectLinear σ a).toContinuousLinearEquivOfDetNeZero hne
  -- the two tetrahedra near a face point off the excluded points
  obtain ⟨y, -, hyt, -, hy0, -, -, hyE, hy6⟩ := g.exists_facePoint_avoid h f
  let j := ContinuousMap.id ↥(g.idealVerticesᶜ)
  let off : ↥(g.idealVerticesᶜ) → M := fun p =>
    if hp : p.1 ∈ g.excludedPoints h then g.excludedMap h ⟨_, hyE⟩ else g.excludedMap h ⟨p.1, hp⟩
  have hoff : ∀ (p : ↥(g.idealVerticesᶜ)) (hp : p.1 ∉ g.excludedPoints h),
      off p = g.excludedMap h ⟨p.1, hp⟩ := fun p hp => dif_neg hp
  have hlift : ∀ t, ∀ w ∈ openTetrahedron, (tetrahedronMap g j t w).1 ∉ g.excludedPoints h →
      (off ∘ tetrahedronMap g j t) w ∉ (𝓡∂ 3).boundary M ∧
        ∀ᶠ z in 𝓝 w, LiftsAt g h t (off ∘ tetrahedronMap g j t) z := by
    intro t w hw hp
    refine ⟨by rw [Function.comp_apply, hoff _ hp]; exact g.notMem_boundary_excludedMap h _, ?_⟩
    have hcont : ContinuousOn (fun z => (tetrahedronMap g j t z).1) openTetrahedron :=
      continuous_subtype_val.comp_continuousOn ((continuousOn_tetrahedronMap g j t).mono fun _ =>
        mem_domain_of_mem_openTetrahedron)
    filter_upwards [(hcont.isOpen_inter_preimage isOpen_openTetrahedron
      (g.isClosed_excludedPoints h).isOpen_compl).mem_nhds ⟨hw, hp⟩] with z hz
    have hd := mem_domain_of_mem_openTetrahedron hz.1
    refine ⟨hd.1, ?_⟩
    rw [Function.comp_apply, hoff _ hz.2, g.mk_excludedMap h]
    exact congrArg (fun p : ↥(g.idealVerticesᶜ) => h p.1) (tetrahedronMap_of_mem g j hd)
  let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => y.coord i.succ
  have hy₀ : simplexPoint y₀ = y.coord := simplexPoint_toLp y.1.2.2.2
  have hy₀N : y₀ ∈ faceNhd a := by
    simp only [faceNhd, mem_ofPred_eq, hy₀, ha, hy0]
    exact ⟨by norm_num, by norm_num, hy6⟩
  set P := pairMap g j f
  have hP₀ : (P y₀).1 ∉ g.excludedPoints h := by
    have hz : 0 ≤ simplexPoint y₀ f.2 := by rw [hy₀, hy0]
    rw [show P y₀ = tetrahedronMap g j f.1 y₀ from if_pos hz,
      tetrahedronMap_of_mem g j (mem_domain_of_nonneg hy₀N hz)]
    have e : (⟨f.1, ⟨simplexPoint y₀, (mem_domain_of_nonneg hy₀N hz).1⟩⟩ :
        Σ _ : τ, stdSimplex ℝ (Fin 4)) = y.1 := Sigma.ext hyt.symm (heq_of_eq (Subtype.ext hy₀))
    show Quot.mk g.Glued _ ∉ g.excludedPoints h
    rw [e]
    exact hyE
  obtain ⟨r, hr, hW⟩ := Metric.isOpen_iff.1
    ((continuous_subtype_val.comp_continuousOn (continuousOn_pairMap f)).isOpen_inter_preimage
      isOpen_faceNhd (g.isClosed_excludedPoints h).isOpen_compl) y₀ ⟨hy₀N, hP₀⟩
  set W := Metric.ball y₀ r
  have hcL : ContinuousOn (off ∘ P) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((g.excludedMap h).continuous.comp ((continuous_subtype_val.comp
      (continuousOn_iff_continuous_domRestrict.1 ((continuousOn_pairMap f).mono
        fun z hz => (hW hz).1))).subtype_mk fun z : W => (hW z.2).2)).congr fun z => ?_
    exact (hoff _ (hW z.2).2).symm
  have hiL : InjOn (off ∘ P) W := fun z hz z' hz' e => by
    rw [Function.comp_apply, Function.comp_apply, hoff _ (hW hz).2, hoff _ (hW hz').2] at e
    have e' : (P z).1 = (P z').1 := congrArg (fun p : ↥(g.excludedPoints h)ᶜ => p.1)
      ((g.isEmbedding_excludedMap h).injective e)
    exact injOn_pairMap (g := g) (ι := j) Function.injective_id f (hW hz).1 (hW hz').1
      (Subtype.ext e')
  -- points of the two sides
  set v := nearFacePoint a (1 / 48) - nearFacePoint a 0
  have hva : ∀ s : ℝ, simplexPoint (y₀ + s • v) a = s / 48 := fun s => by
    rw [simplexPoint_add_smul_sub, hy₀, show y.coord a = 0 from hy0, simplexPoint_nearFacePoint,
      simplexPoint_nearFacePoint]
    simp
    ring
  have hcs : Continuous fun s : ℝ => y₀ + s • v := by fun_prop
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (hcs.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (show y₀ + (0 : ℝ) • v ∈ W by simp [W, hr])))
  set p := y₀ + (ρ / 2) • v
  set q := y₀ + (-(ρ / 2)) • v
  have hpW : p ∈ W := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hρ)]; linarith)
  have hqW : q ∈ W := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hρ)]; linarith)
  have hqa : simplexPoint q a < 0 := by rw [hva]; linarith
  have hpa : 0 < simplexPoint p a := by rw [hva]; linarith
  -- the sign on the far side
  have hRq := reflectThrough_mem_openTetrahedron (σ := σ) (hW hqW).1 hqa
  have hPq : P q = tetrahedronMap g j (g.partner f).1 (reflectThrough σ a q) := if_neg hqa.not_ge
  obtain ⟨hb, hev⟩ := hlift (g.partner f).1 _ hRq (hPq ▸ (hW hqW).2)
  have hfar := hε _ _ _ hRq hb hev
  rw [reflectThrough_eq] at hfar
  have hsq : o.HasLocalSign (off ∘ P) q (d * ε (g.partner f).1) := by
    refine (Manifold.Orientation.HasLocalSign.comp_linear_add (d := d) L _ ?_ hfar).congr ?_
    · have e : LinearMap.det L.toLinearEquiv.toLinearMap = (d : ℝ) := hD'
      rcases hd1 with h | h
      · exact Or.inl ⟨h, by rw [e, h]; norm_num⟩
      · exact Or.inr ⟨h, by rw [e, h]; norm_num⟩
    · filter_upwards [((continuous_apply a).comp continuous_simplexPoint).continuousAt.eventually
        (gt_mem_nhds hqa)] with w hw
      refine Eq.trans ?_ (congrArg off (if_neg hw.not_ge : P w = _)).symm
      rw [← hσ, ← ha, reflectThrough_eq w]
      rfl
  -- the sign on the near side
  have hpT : p ∈ openTetrahedron := fun i => by
    rcases eq_or_ne i a with rfl | hi
    · exact hpa
    · exact lt_trans (by norm_num) ((hW hpW).1.2.2 i hi)
  have hPp : P p = tetrahedronMap g j f.1 p := if_pos hpa.le
  obtain ⟨hb', hev'⟩ := hlift f.1 p hpT (hPp ▸ (hW hpW).2)
  have hsp : o.HasLocalSign (off ∘ P) p (ε f.1) := by
    refine (hε f.1 p _ hpT hb' hev').congr ?_
    filter_upwards [isOpen_openTetrahedron.mem_nhds hpT] with w hw
    simp only [Function.comp_apply, P, pairMap, if_pos (hw _).le]
  have hkey := hsp.unique Metric.isOpen_ball hcL hiL hpW
    (hsq.of_isPreconnected (by norm_num) Metric.isOpen_ball hcL hiL
      (convex_ball y₀ r).isPreconnected subset_rfl hqW hpW)
  rw [hkey, hd, pow_add]
  have hsq1 : ((-1 : ℤ) ^ (a : ℕ)) * (-1) ^ (a : ℕ) = 1 := by rw [← mul_pow]; simp
  linear_combination (-ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ)) * hsq1

end Ptolemy

end
