/-
An almost normal sphere in a triangulation with two vertices.
-/
import Canon.Lemmas.NormalSurfaces.Tube.Parallel
import Canon.Lemmas.NormalSurfaces.TubeSolid
import Canon.NormalSurfaces.ZeroEfficient.Proofs.VertexLinks.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.BallUnion

/-!
# Two vertices give an almost normal sphere

When two corners of one tetrahedron lie at different vertices of a glued closed manifold, their
linking spheres are disjoint; a tube along the edge between the corners makes one sphere of them,
which is almost normal.  A connected gluing with two vertices has such a tetrahedron.

## Main results

* `NormalSurfaces.exists_almostNormal_sphere_of_vertex_ne`
* `NormalSurfaces.exists_almostNormal_sphere_of_two_vertices`
-/

open Set Metric Topology Function TetrahedralGluing NormalSurface
open scoped unitInterval

noncomputable section

namespace NormalSurfaces

/-- A disc in a topological sphere inside a space has a complementary disc. -/
theorem exists_disc_complement_of_homeomorph {M : Type*} [TopologicalSpace M] {Z : Set M}
    (e : Z ≃ₜ Canon.Sphere2) {f : Canon.planeDisc → M} (hf : IsEmbedding f) (hfZ : range f ⊆ Z) :
    ∃ g : Canon.planeDisc → M, IsEmbedding g ∧ f '' {p | ‖p.1‖ = 1} = g '' {p | ‖p.1‖ = 1} ∧
      range f ∩ range g ⊆ f '' {p | ‖p.1‖ = 1} ∧ range f ∪ range g = Z := by
  set back : Canon.Sphere2 → M := fun x => (e.symm x : M) with hbackdef
  have hback : IsEmbedding back := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hbackr : range back = Z := by
    rw [hbackdef]
    exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  let f₀ : Canon.planeDisc → Canon.Sphere2 := fun p => e ⟨f p, hfZ (mem_range_self p)⟩
  have hff₀ : f = back ∘ f₀ := funext fun p => by simp [back, f₀]
  have hf₀ : IsEmbedding f₀ :=
    e.isEmbedding.comp (hf.codRestrict Z fun p => hfZ (mem_range_self p))
  let val : Canon.Sphere2 → EuclideanSpace ℝ (Fin 3) := Subtype.val
  obtain ⟨g', hg', hrim, hint, hun⟩ := Canon.exists_disc_complement
    (φ := (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → _)) IsEmbedding.subtypeVal
    (f := val ∘ f₀) (IsEmbedding.subtypeVal.comp hf₀) (by
      rintro _ ⟨p, rfl⟩
      exact ⟨⟨_, sphere_subset_closedBall (f₀ p).2⟩, mem_sphere_zero_iff_norm.1 (f₀ p).2, rfl⟩)
  have hS : Subtype.val '' {p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | ‖p.1‖ = 1} =
      range val := by
    ext v
    exact ⟨fun ⟨p, hp, h⟩ => ⟨⟨v, mem_sphere_zero_iff_norm.2 (h ▸ hp)⟩, rfl⟩,
      fun ⟨x, hx⟩ => hx ▸ ⟨⟨_, sphere_subset_closedBall x.2⟩, mem_sphere_zero_iff_norm.1 x.2, rfl⟩⟩
  rw [hS] at hun
  obtain ⟨g₀, rfl⟩ : ∃ g₀, g' = val ∘ g₀ :=
    ⟨fun p => (hun.subset (.inr (mem_range_self p))).choose,
      funext fun p => (hun.subset (.inr (mem_range_self p))).choose_spec.symm⟩
  have hinj : Injective (Set.image val) := image_injective.2 Subtype.val_injective
  simp only [image_comp, range_comp] at hrim hint hun
  rw [← image_inter Subtype.val_injective, image_subset_image_iff Subtype.val_injective] at hint
  rw [← image_univ (f := val), ← image_union] at hun
  refine ⟨back ∘ g₀, hback.comp ((IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 hg'), ?_, ?_,
    ?_⟩
  · rw [hff₀, image_comp, image_comp, hinj hrim]
  · rw [hff₀, range_comp, range_comp, image_comp, ← image_inter hback.injective]
    exact image_mono hint
  · rw [hff₀, range_comp, range_comp, ← image_union, hinj hun, image_univ, hbackr]

/-- Finitely many corner triangles of one tetrahedron are normal pieces. -/
theorem isNormalPieces_cornerTriangles (P : Set (Fin 4)) :
    IsNormalPieces (⋃ c ∈ P, cornerTriangle c) :=
  ⟨cornerTriangle '' P, (toFinite P).image _,
    (by
      rintro _ ⟨c, -, rfl⟩ _ ⟨c', -, rfl⟩ hne
      exact disjoint_cornerTriangle fun e => hne (e ▸ rfl)),
    (by
      rintro _ ⟨c, -, rfl⟩
      exact (isDiscSeparating_cornerTriangle c).isNormalDisc (Finset.singleton_nonempty c)
        (by fin_cases c <;> decide)),
    sUnion_image _ _⟩

variable {τ : Type} [Fintype τ] (g : TetrahedralGluing τ)

/-- The linking sphere of a vertex off the inside of a disc in one of its corners is a disc with
the same rim. -/
theorem exists_disc_linkSet (hM : TopManifold.IsClosedManifold 3 g.space) (t : τ) (c : Fin 4)
    {f : Canon.planeDisc → stdSimplex ℝ (Fin 4)} (hf : Continuous f) (hfi : Injective f)
    (hpos : ∀ u i, f u i ≠ 0) (hfc : ∀ u, f u c = 3 / 4) :
    ∃ G : Canon.planeDisc → g.space, IsEmbedding G ∧
      (∀ u, ‖u.1‖ = 1 → G u = Quot.mk g.Glued ⟨t, f u⟩) ∧ ∀ y, y ∈ range G ↔
        y ∈ linkSet g (g.vertex t c) ∧ ¬∃ u, ‖u.1‖ < 1 ∧ Quot.mk g.Glued ⟨t, f u⟩ = y := by
  have := g.t2Space_space
  set Z := linkSet g (g.vertex t c)
  obtain ⟨e⟩ := nonempty_homeomorph_linkSet_of_isClosedManifold g hM t c
  let φ : Canon.planeDisc → g.space := fun u => Quot.mk g.Glued ⟨t, f u⟩
  have hφi : Injective φ := fun u w h =>
    hfi (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_mk_eq_of_interior (hpos u) h)).2)
  have hφc : Continuous φ := continuous_quot_mk.comp (continuous_sigmaMk.comp hf)
  have hφ : IsEmbedding φ := (hφc.isClosedEmbedding hφi).isEmbedding
  have hφZ : range φ ⊆ Z := by
    rintro _ ⟨u, rfl⟩
    exact (mem_tetrahedronPart_linkSet g).2 ⟨c, rfl, hfc u⟩
  obtain ⟨G₁, hG₁, hrim, hint, hun⟩ := exists_disc_complement_of_homeomorph e hφ hφZ
  obtain ⟨G, hG, hGr, hagree⟩ := Canon.exists_disc_eq_on_rim hφ hG₁ hrim
  rw [← hGr] at hint hun
  refine ⟨G, hG, hagree, fun y => ⟨fun hy => ⟨hun.subset (.inr hy), ?_⟩, fun ⟨hy, hno⟩ => ?_⟩⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw, he⟩ := hint ⟨mem_range_self u, hy⟩
    exact hu.ne (hφi he ▸ hw)
  · obtain ⟨u, rfl⟩ | h := hun.superset hy
    · rcases (mem_closedBall_zero_iff.1 u.2).lt_or_eq with hu | hu
      exacts [absurd ⟨u, hu, rfl⟩ hno, ⟨u, hagree u hu⟩]
    · exact h

/-- The radial retraction of the plane onto the closed disc. -/
def discRetract (v : EuclideanSpace ℝ (Fin 2)) : Canon.planeDisc :=
  ⟨(max 1 ‖v‖)⁻¹ • v, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_one₀ (lt_max_of_lt_left one_pos)]
    exact le_max_right _ _⟩

/-- The retraction fixes the disc. -/
theorem discRetract_of_norm_le {v : EuclideanSpace ℝ (Fin 2)} (h : ‖v‖ ≤ 1) :
    (discRetract v).1 = v := by
  simp [discRetract, max_eq_left h]

/-- Outside the disc the retraction goes to the rim. -/
theorem discRetract_of_one_le {v : EuclideanSpace ℝ (Fin 2)} (h : 1 ≤ ‖v‖) :
    (discRetract v).1 = ‖v‖⁻¹ • v ∧ ‖(discRetract v).1‖ = 1 := by
  have h0 : 0 < ‖v‖ := one_pos.trans_le h
  simp [discRetract, max_eq_right h, norm_smul, h0.ne']

/-- The direction of a point of the disc, stretched twice: the rim beyond radius one half. -/
def collarDir (p : Canon.planeDisc) : Canon.planeDisc :=
  discRetract ((2 : ℝ) • p.1)

/-- The time of a point of the disc in the collar outside radius one half. -/
def collarTime (p : Canon.planeDisc) : I :=
  ⟨2 * (1 - max (1 / 2) ‖p.1‖),
    by linarith [max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) (mem_closedBall_zero_iff.1 p.2)],
    by linarith [le_max_left (1 / 2 : ℝ) ‖p.1‖]⟩

/-- Inside radius one half the direction is twice the point. -/
theorem collarDir_inner {p : Canon.planeDisc} (hp : ‖p.1‖ ≤ 1 / 2) :
    (collarDir p).1 = (2 : ℝ) • p.1 :=
  discRetract_of_norm_le (by rw [norm_smul, Real.norm_two]; linarith)

/-- Outside radius one half direction and time are polar coordinates. -/
theorem collarDir_outer {p : Canon.planeDisc} (hp : 1 / 2 ≤ ‖p.1‖) :
    (collarDir p).1 = ‖p.1‖⁻¹ • p.1 ∧ ‖(collarDir p).1‖ = 1 ∧
      (collarTime p : ℝ) = 2 * (1 - ‖p.1‖) := by
  have hn : ‖(2 : ℝ) • p.1‖ = 2 * ‖p.1‖ := by rw [norm_smul, Real.norm_two]
  obtain ⟨h1, h2⟩ := discRetract_of_one_le (v := (2 : ℝ) • p.1) (by rw [hn]; linarith)
  refine ⟨?_, h2, show 2 * (1 - max (1 / 2) ‖p.1‖) = _ by rw [max_eq_right hp]⟩
  rw [collarDir, h1, hn, smul_smul]
  congr 1
  field_simp

/-- The direction is continuous. -/
theorem continuous_collarDir : Continuous collarDir := by
  have h2 : Continuous fun p : Canon.planeDisc => (2 : ℝ) • p.1 :=
    continuous_subtype_val.const_smul (2 : ℝ)
  exact (((continuous_const.max (continuous_norm.comp h2)).inv₀
    fun p => (lt_max_of_lt_left one_pos).ne').smul h2).subtype_mk _

/-- The time is continuous. -/
theorem continuous_collarTime : Continuous collarTime :=
  (continuous_const.mul (continuous_const.sub
    (continuous_const.max (continuous_norm.comp continuous_subtype_val)))).subtype_mk _

/-- A disc and a collar at its rim form a disc. -/
theorem exists_disc_collar {M : Type*} [TopologicalSpace M] [T2Space M] {G : Canon.planeDisc → M}
    {T : Canon.planeDisc × I → M} (hG : IsEmbedding G) (hTc : Continuous T) (hTi : Injective T)
    (hagree : ∀ u, ‖u.1‖ = 1 → G u = T (u, 1))
    (hoff : ∀ u s, ‖u.1‖ = 1 → T (u, s) ∈ range G → s = 1) :
    ∃ h : Canon.planeDisc → M, IsEmbedding h ∧ (∀ u, ‖u.1‖ = 1 → h u = T (u, 0)) ∧
      range h = range G ∪ T '' {q | ‖q.1.1‖ = 1} := by
  obtain ⟨h, hin, hout⟩ : ∃ h : Canon.planeDisc → M,
      (∀ p, ‖p.1‖ ≤ 1 / 2 → h p = G (collarDir p)) ∧
      ∀ p, 1 / 2 ≤ ‖p.1‖ → h p = T (collarDir p, collarTime p) := by
    refine ⟨fun p => if ‖p.1‖ ≤ 1 / 2 then G (collarDir p) else T (collarDir p, collarTime p),
      fun p hp => if_pos hp, fun p hp => ?_⟩
    rcases hp.eq_or_lt with hp' | hp'
    · have ht : collarTime p = 1 := Subtype.ext (by
        rw [(collarDir_outer hp).2.2, ← hp', Icc.coe_one]
        norm_num)
      rw [ht]
      exact (if_pos hp'.ge).trans (hagree _ (collarDir_outer hp).2.1)
    · exact if_neg hp'.not_ge
  have hcont : Continuous h := by
    have hn : Continuous fun p : Canon.planeDisc => ‖p.1‖ :=
      continuous_norm.comp continuous_subtype_val
    refine (Continuous.if_le (hG.continuous.comp continuous_collarDir)
      (hTc.comp (continuous_collarDir.prodMk continuous_collarTime)) hn
      (continuous_const (y := (1 / 2 : ℝ))) fun p hp => ?_).congr fun p => ?_
    · exact (hin p hp.le).symm.trans (hout p hp.ge)
    · split_ifs with hp
      exacts [(hin p hp).symm, (hout p (not_le.1 hp).le).symm]
  have hcross : ∀ p q : Canon.planeDisc, ‖p.1‖ ≤ 1 / 2 → 1 / 2 < ‖q.1‖ → h p ≠ h q := by
    intro p q hp hq e
    obtain ⟨-, h2, h3⟩ := collarDir_outer hq.le
    rw [hin p hp, hout q hq.le] at e
    have := congrArg Subtype.val (hoff _ _ h2 ⟨_, e⟩)
    rw [h3, Icc.coe_one] at this
    linarith
  have hinj : Injective h := by
    intro p q e
    rcases le_or_gt ‖p.1‖ (1 / 2) with hp | hp <;> rcases le_or_gt ‖q.1‖ (1 / 2) with hq | hq
    · rw [hin p hp, hin q hq] at e
      have := congrArg Subtype.val (hG.injective e)
      rw [collarDir_inner hp, collarDir_inner hq] at this
      exact Subtype.ext (smul_right_injective _ (two_ne_zero' ℝ) this)
    · exact absurd e (hcross p q hp hq)
    · exact absurd e.symm (hcross q p hq hp)
    · obtain ⟨a1, -, a3⟩ := collarDir_outer hp.le
      obtain ⟨b1, -, b3⟩ := collarDir_outer hq.le
      rw [hout p hp.le, hout q hq.le] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hTi e)
      have e3 : (collarTime p : ℝ) = collarTime q := congrArg Subtype.val e2
      have hn : ‖p.1‖ = ‖q.1‖ := by linarith
      have e4 : (collarDir p).1 = (collarDir q).1 := congrArg Subtype.val e1
      rw [a1, b1, ← hn] at e4
      exact Subtype.ext
        (smul_right_injective _ (inv_ne_zero (by linarith : ‖p.1‖ ≠ 0)) e4)
  refine ⟨h, (hcont.isClosedEmbedding hinj).isEmbedding, fun u hu => ?_, ?_⟩
  · obtain ⟨a1, -, a3⟩ := collarDir_outer (p := u) (by linarith)
    rw [hout u (by linarith)]
    refine congrArg T (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · rw [a1, hu, inv_one, one_smul]
    · rw [a3, hu, Icc.coe_zero]
      norm_num
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨p, rfl⟩
      rcases le_or_gt ‖p.1‖ (1 / 2) with hp | hp
      · exact .inl ⟨collarDir p, (hin p hp).symm⟩
      · exact .inr ⟨(collarDir p, collarTime p), (collarDir_outer hp.le).2.1, (hout p hp.le).symm⟩
    · rintro _ ⟨q, rfl⟩
      have hq := mem_closedBall_zero_iff.1 q.2
      have hn : ‖(1 / 2 : ℝ) • q.1‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      obtain ⟨p, hp⟩ : ∃ p : Canon.planeDisc, p.1 = (1 / 2 : ℝ) • q.1 :=
        ⟨⟨(1 / 2 : ℝ) • q.1, by rw [mem_closedBall_zero_iff]; linarith⟩, rfl⟩
      rw [← hp] at hn
      refine ⟨p, (hin p hn).trans (congrArg G (Subtype.ext ?_))⟩
      rw [collarDir_inner (p := p) hn, hp, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        one_smul]
    · rintro _ ⟨⟨u, s⟩, hu, rfl⟩
      obtain ⟨hs, hs'⟩ := s.2
      have hn : ‖(1 - (s : ℝ) / 2) • u.1‖ = 1 - (s : ℝ) / 2 := by
        rw [norm_smul, show ‖u.1‖ = 1 from hu, mul_one, Real.norm_of_nonneg (by linarith)]
      obtain ⟨p, hp⟩ : ∃ p : Canon.planeDisc, p.1 = (1 - (s : ℝ) / 2) • u.1 :=
        ⟨⟨(1 - (s : ℝ) / 2) • u.1, by rw [mem_closedBall_zero_iff]; linarith⟩, rfl⟩
      rw [← hp] at hn
      obtain ⟨a1, -, a3⟩ := collarDir_outer (p := p) (by linarith)
      refine ⟨p, (hout p (by linarith)).trans
        (congrArg T (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))⟩
      · rw [a1, hn, hp, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
      · rw [a3, hn]
        ring

omit [Fintype τ] in
/-- The linking spheres of two vertices are disjoint. -/
theorem disjoint_linkSet {v w : g.space} (h : v ≠ w) : Disjoint (linkSet g v) (linkSet g w) := by
  refine disjoint_left.2 fun y => Quot.inductionOn y fun ⟨s, x⟩ h₁ h₂ => ?_
  obtain ⟨c, hc, hx⟩ := (mem_tetrahedronPart_linkSet g).1 h₁
  obtain ⟨c', hc', hx'⟩ := (mem_tetrahedronPart_linkSet g).1 h₂
  rcases eq_or_ne c c' with rfl | hne
  exacts [h (hc.symm.trans hc'), disjoint_left.1 (disjoint_cornerTriangle hne) hx hx']

/-- The solid tube stays off the corner triangles away from its two corners. -/
theorem solidTubePoint_notMem_cornerTriangle (π : Equiv.Perm (Fin 4))
    (q : Canon.planeDisc × I) {c : Fin 4} (hc0 : c ≠ π 0) (hc1 : c ≠ π 1) :
    solidTubePoint π q ∉ cornerTriangle c := by
  intro (hx : _ = _)
  obtain ⟨⟨-, h2⟩, -, h3⟩ := coord_bounds π (x := solidTubePoint π q) (by
    rw [tubeRadiusSq_solidTubePoint]
    nlinarith [norm_nonneg q.1.1, mem_closedBall_zero_iff.1 q.1.2])
  obtain ⟨k, rfl⟩ := π.surjective c
  rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with rfl | rfl | rfl | rfl
  exacts [hc0 rfl, hc1 rfl, by linarith, by linarith]

omit [Fintype τ] in
/-- The solid tube meets the linking spheres at its two ends alone. -/
theorem solidTube_linkSet (π : Equiv.Perm (Fin 4)) (t : τ) {q : Canon.planeDisc × I} {u : g.space}
    (hq : (Quot.mk g.Glued ⟨t, solidTubePoint π q⟩ : g.space) ∈ linkSet g u) :
    q.2 = 0 ∧ u = g.vertex t (π 0) ∨ q.2 = 1 ∧ u = g.vertex t (π 1) := by
  obtain ⟨c, hc, hx⟩ := (mem_tetrahedronPart_linkSet g).1 hq
  by_cases hc0 : c = π 0
  · subst hc0
    exact .inl ⟨eq_zero_of_solidTubePoint_apply π hx, hc.symm⟩
  by_cases hc1 : c = π 1
  · subst hc1
    exact .inr ⟨eq_one_of_solidTubePoint_apply π hx, hc.symm⟩
  exact absurd hx (solidTubePoint_notMem_cornerTriangle π q hc0 hc1)

/-- The linking spheres of two vertices at the corners `π 0` and `π 1` of one tetrahedron, joined
by a tube, are an almost normal sphere. -/
theorem exists_almostNormal_sphere_of_tube (hM : TopManifold.IsClosedManifold 3 g.space) (t : τ)
    (π : Equiv.Perm (Fin 4)) (h : g.vertex t (π 0) ≠ g.vertex t (π 1)) :
    ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have := g.t2Space_space
  set v := g.vertex t (π 0) with hv
  set w := g.vertex t (π 1) with hw
  let T : Canon.planeDisc × I → g.space := fun q => Quot.mk g.Glued ⟨t, solidTubePoint π q⟩
  have hTeq : ∀ {q s x}, T q = Quot.mk g.Glued ⟨s, x⟩ → s = t ∧ solidTubePoint π q = x :=
    fun {q s x} e => by
      have := Sigma.mk.inj_iff.1 (eq_of_mk_eq_of_interior (solidTubePoint_ne_zero π q) e)
      exact ⟨this.1.symm, eq_of_heq this.2⟩
  have hTc : Continuous T :=
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_solidTubePoint π))
  have hTi : Injective T := fun p q e => injective_solidTubePoint π (hTeq e).2
  have hTlink : ∀ q u, T q ∈ linkSet g u → q.2 = 0 ∧ u = v ∨ q.2 = 1 ∧ u = w :=
    fun _ _ hq => solidTube_linkSet g π t hq
  -- the two punctured spheres
  obtain ⟨Gv, hGv, hGvrim, hGvmem⟩ := exists_disc_linkSet g hM t (π 0)
    (f := fun u => solidTubePoint π (u, 0))
    ((continuous_solidTubePoint π).comp (Continuous.prodMk_left 0))
    (fun a b e => (Prod.ext_iff.1 (injective_solidTubePoint π e)).1)
    (fun u => solidTubePoint_ne_zero π _) (solidTubePoint_zero_apply π)
  obtain ⟨Gw, hGw, hGwrim, hGwmem⟩ := exists_disc_linkSet g hM t (π 1)
    (f := fun u => solidTubePoint π (u, 1))
    ((continuous_solidTubePoint π).comp (Continuous.prodMk_left 1))
    (fun a b e => (Prod.ext_iff.1 (injective_solidTubePoint π e)).1)
    (fun u => solidTubePoint_ne_zero π _) (solidTubePoint_one_apply π)
  obtain ⟨H, hH, hHrim, hHr⟩ := exists_disc_collar hGw hTc hTi hGwrim fun u s _ hu =>
    ((hTlink _ _ ((hGwmem _).1 hu).1).resolve_left fun e => h e.2.symm).1
  have hrim : ∀ u : Canon.planeDisc, ‖u.1‖ = 1 → Gv u = H u := fun u hu =>
    (hGvrim u hu).trans (hHrim u hu).symm
  have hint : range Gv ∩ range H ⊆ Gv '' {p | ‖p.1‖ = 1} := by
    rintro y ⟨hy, hy'⟩
    have hyv := ((hGvmem y).1 hy).1
    rw [hHr] at hy'
    obtain hy' | ⟨⟨u, s⟩, hu, rfl⟩ := hy'
    · exact absurd ((hGwmem y).1 hy').1 (disjoint_left.1 (disjoint_linkSet g h) hyv)
    · obtain rfl : s = 0 := ((hTlink _ _ hyv).resolve_right fun e => h e.2).1
      exact ⟨u, hu, hGvrim u hu⟩
  suffices hdec : ∃ A B : Set (stdSimplex ℝ (Fin 4)), A = tubePiece π ∧ IsNormalPieces B ∧
      Disjoint A B ∧ g.tetrahedronPart t (range Gv ∪ range H) = A ∪ B ∧
      ∀ s, s ≠ t → IsNormalPieces (g.tetrahedronPart s (range Gv ∪ range H)) by
    obtain ⟨A, B, rfl, hB, hAB, hp, hrest⟩ := hdec
    exact ⟨range Gv ∪ range H, ⟨t, _, B, .inr (isTubedPiece_tubePiece π), hB, hAB, hp, hrest⟩,
      not_hasParallelTube_of_edge_once (.inr (isTubedPiece_tubePiece π))
        (exists_edge_once_tubePiece π) hB hAB hp hrest,
      Canon.nonempty_homeomorph_sphere_of_discs hGv hH (image_congr hrim) hint⟩
  -- almost normal
  have hpart : ∀ s x, x ∈ g.tetrahedronPart s (range Gv ∪ range H) ↔
      ((∃ c, g.vertex s c = v ∧ x ∈ cornerTriangle c) ∧
          ¬∃ u : Canon.planeDisc, ‖u.1‖ < 1 ∧ s = t ∧ solidTubePoint π (u, 0) = x) ∨
        ((∃ c, g.vertex s c = w ∧ x ∈ cornerTriangle c) ∧
          ¬∃ u : Canon.planeDisc, ‖u.1‖ < 1 ∧ s = t ∧ solidTubePoint π (u, 1) = x) ∨
        ∃ q : Canon.planeDisc × I, ‖q.1.1‖ = 1 ∧ s = t ∧ solidTubePoint π q = x := by
    intro s x
    have hmk : ∀ q, T q = Quot.mk g.Glued ⟨s, x⟩ ↔ s = t ∧ solidTubePoint π q = x :=
      fun q => ⟨hTeq, fun ⟨e, e'⟩ => by rw [e, ← e']⟩
    change Quot.mk g.Glued ⟨s, x⟩ ∈ range Gv ∪ range H ↔ _
    rw [mem_union, hGvmem, hHr, mem_union, hGwmem, mem_image]
    simp only [← mem_tetrahedronPart_linkSet g, ← hmk]
    exact Iff.rfl
  refine ⟨tubePiece π,
    ⋃ c ∈ {c | c ≠ π 0 ∧ c ≠ π 1 ∧ (g.vertex t c = v ∨ g.vertex t c = w)}, cornerTriangle c,
    rfl, isNormalPieces_cornerTriangles _, ?_, ?_, fun s hs => ?_⟩
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨c, ⟨hc0, hc1, -⟩, hxc⟩ := mem_iUnion₂.1 hx'
    rcases (mem_tubePiece_iff π).1 hx with ⟨ha, -⟩ | ⟨hb, -⟩ | ⟨q, -, rfl⟩
    exacts [disjoint_left.1 (disjoint_cornerTriangle hc0) hxc ha,
      disjoint_left.1 (disjoint_cornerTriangle hc1) hxc hb,
      solidTubePoint_notMem_cornerTriangle π q hc0 hc1 hxc]
  · ext x
    simp only [hpart, mem_union, mem_tubePiece_iff, mem_iUnion₂, mem_ofPred_eq, true_and,
      exists_prop]
    constructor
    · rintro (⟨⟨c, hc, hx⟩, hno⟩ | ⟨⟨c, hc, hx⟩, hno⟩ | hq)
      · by_cases hc0 : c = π 0
        · exact .inl (.inl ⟨hc0 ▸ hx, hno⟩)
        · exact .inr ⟨c, ⟨hc0, fun e => h (hc.symm.trans (congrArg _ e)), .inl hc⟩, hx⟩
      · by_cases hc1 : c = π 1
        · exact .inl (.inr (.inl ⟨hc1 ▸ hx, hno⟩))
        · exact .inr ⟨c, ⟨fun e => h ((congrArg _ e).symm.trans hc), hc1, .inr hc⟩, hx⟩
      · exact .inl (.inr (.inr hq))
    · rintro ((⟨hx, hno⟩ | ⟨hx, hno⟩ | hq) | ⟨c, ⟨hc0, hc1, hc⟩, hx⟩)
      · exact .inl ⟨⟨_, rfl, hx⟩, hno⟩
      · exact .inr (.inl ⟨⟨_, rfl, hx⟩, hno⟩)
      · exact .inr (.inr hq)
      · rcases hc with hc | hc
        · refine .inl ⟨⟨c, hc, hx⟩, ?_⟩
          rintro ⟨u, -, rfl⟩
          exact solidTubePoint_notMem_cornerTriangle π _ hc0 hc1 hx
        · refine .inr (.inl ⟨⟨c, hc, hx⟩, ?_⟩)
          rintro ⟨u, -, rfl⟩
          exact solidTubePoint_notMem_cornerTriangle π _ hc0 hc1 hx
  · have : g.tetrahedronPart s (range Gv ∪ range H) =
        ⋃ c ∈ {c | g.vertex s c = v ∨ g.vertex s c = w}, cornerTriangle c := by
      ext x
      simp only [hpart, hs, mem_iUnion₂, mem_ofPred_eq, exists_prop, false_and, and_false,
        exists_false, not_false_iff, and_true, or_false, or_and_right, exists_or]
    exact this ▸ isNormalPieces_cornerTriangles _

/-- Two corners of one tetrahedron at different vertices give an almost normal sphere. -/
theorem exists_almostNormal_sphere_of_vertex_ne (hM : TopManifold.IsClosedManifold 3 g.space)
    {t : τ} {a b : Fin 4} (h : g.vertex t a ≠ g.vertex t b) :
    ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  set e₀ := Equiv.swap 0 a with he₀
  have hne : e₀.symm b ≠ 0 := fun e => h (congrArg (g.vertex t) (by
    rw [e₀.symm_apply_eq] at e
    rw [e, he₀, Equiv.swap_apply_left]))
  refine exists_almostNormal_sphere_of_tube g hM t ((Equiv.swap 1 (e₀.symm b)).trans e₀) ?_
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  rwa [Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm, he₀, Equiv.swap_apply_left]

omit [Fintype τ] in
/-- In a connected gluing with two vertices some tetrahedron has corners at two vertices. -/
theorem exists_vertex_ne [ConnectedSpace g.space] {c d : τ × Fin 4}
    (h : g.vertex c.1 c.2 ≠ g.vertex d.1 d.2) : ∃ t a b, g.vertex t a ≠ g.vertex t b := by
  by_contra! hall
  let F : g.space → g.space := Quot.lift (fun p => g.vertex p.1 0) (by
    rintro p q ⟨i, -, hq, -⟩
    obtain ⟨k, hk⟩ := exists_ne i
    exact (hall p.1 0 k).trans
      ((vertex_vertexMap g hk.symm).symm.trans (hq ▸ hall _ _ 0)))
  have hF : IsLocallyConstant F := fun s => by
    rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
    intro t
    by_cases ht : g.vertex t 0 ∈ s
    · convert isOpen_univ
      exact eq_univ_of_forall fun _ => ht
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun _ => ht
  have := hF.apply_eq_of_preconnectedSpace (g.vertex c.1 c.2) (g.vertex d.1 d.2)
  exact h ((hall c.1 c.2 0).trans (this.trans (hall d.1 0 d.2)))

/-- A connected closed gluing with two or more vertices contains an almost normal sphere. -/
theorem exists_almostNormal_sphere_of_two_vertices [ConnectedSpace g.space]
    (hM : TopManifold.IsClosedManifold 3 g.space) {c d : τ × Fin 4}
    (h : g.vertex c.1 c.2 ≠ g.vertex d.1 d.2) :
    ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  let ⟨_, _, _, hne⟩ := exists_vertex_ne g h
  exists_almostNormal_sphere_of_vertex_ne g hM hne

end NormalSurfaces

end
