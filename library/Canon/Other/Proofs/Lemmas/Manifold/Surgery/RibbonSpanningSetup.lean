import Canon.Other.Proofs.Lemmas.Manifold.Surgery.RibbonSpanning
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ScaledTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpaceChain
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores

/-!
# Seifert chains of ribbons on a surgery

A homeomorphism carries the new cores of a surgery onto a subcomplex of a subdivided
triangulation. Read through it, thin tubes of the link lie where the weight off the subcomplex is
small and small weight lies in thin tubes. So, if the added point is on no ribbon, ribbon cycles
that generate the thin shells give Seifert chains with boundary longitudes with meridians, made of
their surfaces, chains of high weight and chains in thin collars of small weight.

## Main results

* `Canon.IsTubeSystem.exists_radius_mem`;
* `Canon.Link.IsSurgeryGluing.exists_thinCollar_subset`,
  `Canon.Link.IsSurgeryGluing.exists_thinCollar_of_lt`;
* `Canon.Link.IsSurgeryGluing.exists_seifert_of_reading`.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- An open set containing the cores contains thin tubes about them. -/
theorem IsTubeSystem.exists_radius_mem {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} {σ : Fin n → ℝ × ℂ → M} (h : IsTubeSystem σ) {U : Set M}
    (hU : IsOpen U) (hc : tubeCores σ ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ i (p : ℝ × ℂ), ‖p.2‖ < d → σ i p ∈ U := by
  obtain ⟨d, hd, hmem⟩ := h.exists_shrink_subset hU hc
  refine ⟨d, hd, fun i p hp => ?_⟩
  have := hmem i (p.1, (OpenPartialHomeomorph.univBall (0 : ℂ) d).symm p.2)
  rwa [squeeze, OpenPartialHomeomorph.right_inv _ (by
    rw [OpenPartialHomeomorph.univBall_target 0 hd]; simpa using hp)] at this

namespace Link.IsSurgeryGluing

open FieldDegree SphereThree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link} {τ : Fin L.numComponents → ℝ × ℂ →
      (EuclideanSpace ℝ (Fin 3))}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M}
  (g : L.IsSurgeryGluing o τ ψ σ)

/-- A homeomorphism after the placing of the complement of the link. -/
def readMap (Φ : M ≃ₜ M) : C(↥L.complement, M) := (Φ : C(M, M)).comp g.spatial

variable {g} {Φ : M ≃ₜ M} {w : M → ℝ}

theorem isEmbedding_readMap : IsEmbedding (g.readMap Φ) :=
  Φ.isEmbedding.comp g.isOpenEmbedding_spatial.isEmbedding

include g

/-- A point of a punctured new solid torus is the placing of a point of its tube of the same
radius. -/
theorem exists_tube_eq_solid (i : Fin L.numComponents) (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∃ y : ℝ × ℂ, y.2 ≠ 0 ∧ ‖y.2‖ = ‖z‖ ∧ ψ (toSphereThree (τ i y)) = σ i (t, z) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hpolar : z = (‖z‖ : ℂ) * unitPoint (Complex.arg z / (2 * Real.pi)) := by
    rw [unitPoint, show 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z by
      field_simp, Circle.coe_exp]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  refine ⟨(Complex.arg z / (2 * Real.pi), (‖z‖ : ℂ) * unitPoint t),
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _), ?_, ?_⟩
  · rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
  · exact (g.gluing i t _ _ hr).symm.trans (congrArg (fun w => σ i (t, w)) hpolar.symm)

/-- Thin punctured tubes of the link are read at small weight. -/
theorem exists_thinCollar_subset (hw : Continuous w)
    (hcores : ∀ q, w q = 0 ↔ q ∈ Φ '' tubeCores σ) {e : ℝ} (he : 0 < e) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ thinCollar τ c₀, w (Φ (ψ (toSphereThree x))) < e := by
  obtain ⟨d, hd, hmem⟩ := (isTubeSystem_solid g).exists_radius_mem (U := {y | w (Φ y) < e})
    (isOpen_lt (hw.comp Φ.continuous) continuous_const) fun y hy =>
      ((hcores (Φ y)).2 (mem_image_of_mem Φ hy)).trans_lt he
  refine ⟨d, hd, fun x hx => ?_⟩
  obtain ⟨i, p, hp, e'⟩ := g.exists_solid_eq_of_mem_thinCollar hx
  exact e' ▸ hmem i p hp

/-- Small weight is read only in thin punctured tubes of the link. -/
theorem exists_thinCollar_of_lt [CompactSpace M] (hw : Continuous w) (hw0 : ∀ q, 0 ≤ w q)
    (hcores : ∀ q, w q = 0 ↔ q ∈ Φ '' tubeCores σ) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ L.complement, w (Φ (ψ (toSphereThree x))) < ε → x ∈ thinCollar τ c := by
  set V : Set M := ⋃ i, σ i '' {p | ‖p.2‖ < c}
  have hV : IsOpen V := isOpen_iUnion fun i =>
    (IsLocalDiffeomorph.isLocalHomeomorph (g.solid_localDiffeomorph i)).isOpenMap _
      (isOpen_lt continuous_snd.norm continuous_const)
  obtain ⟨ε, hε, hle⟩ := hV.isClosed_compl.isCompact.exists_forall_le' (a := 0)
    (hw.comp Φ.continuous).continuousOn fun y hy => (hw0 (Φ y)).lt_of_ne' fun h0 => hy (by
      obtain ⟨z, hz, e⟩ := (hcores (Φ y)).1 h0
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨i, (t, 0), by simpa using hc, Φ.injective e⟩)
  refine ⟨ε, hε, fun x hx hlt => ?_⟩
  obtain ⟨i, ⟨t, z⟩, hz, e⟩ := mem_iUnion.1
    (by_contra fun hn => (hle (ψ (toSphereThree x)) hn).not_gt hlt : ψ (toSphereThree x) ∈ V)
  have hz0 : z ≠ 0 := fun h0 =>
    g.core_notMem i t ⟨_, (L.complementMap ⟨x, hx⟩).2, (h0 ▸ e).symm⟩
  obtain ⟨y, hy, hyn, hex⟩ := g.exists_tube_eq_solid i t hz0
  refine ⟨i, y, hy, hyn.trans_lt hz, (toSphereThree_injective (g.exterior_injective
    (L.complementMap ⟨x, hx⟩).2
    (L.complementMap ⟨_, g.tubes.apply_notMem_image y.1 hy⟩).2 (e.symm.trans hex.symm))).symm⟩

omit g

variable [CompactSpace M] [Nonempty M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)} {δ : ℝ}
  {κ : Type} [Fintype κ] {R : κ → SmoothTriangulation.RibbonCycle F C δ}

/-- Let cores be read onto the zeros of the weight and the added point on no ribbon, at weight at
most `a`. In tubes read at weight below `e`, then, every component bounds a longitude with meridians
by surfaces of ribbons from any small distance, without those that bound in the shells, a chain
at weights above `a` off given points and a chain in the thin collar at weights below `e`. -/
theorem exists_seifert_of_reading (g : L.IsSurgeryGluing o τ ψ σ)
    {cf : Fin L.numComponents → Fin L.numComponents → ℤ}
    (h₀ : ∀ i {r : ℝ}, 0 < r → ∃ S₀ ∈ chainsWithin L.complement 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S₀ = tubeBoundary g.tubes i (cf i) r)
    (Φ : M ≃ₜ M) (hcores : ∀ q, (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) q = 0 ↔ q ∈ Φ
        '' tubeCores σ)
    (hpole : ∀ k, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (R k).loop l t ≠ Φ (ψ northPole))
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hq₀ : (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C))
        (Φ (ψ northPole)) ≤ a)
    (hgen : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ∀ lam (hlam : lam ∈ Icc (0 : ℝ) 1), lam ∈ Ioo a b →
      ∀ c ∈ chainsWithin ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹' Ioo a b) 1,
          singularBoundary M 0 c = 0 →
        ∃ n : κ → ℤ, ∃ d ∈ chainsWithin ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹'
            Ioo a b) 2,
          singularBoundary M 1 d = c - ∑ k, n k • (pathSimplex ((R k).loopEdge hlam)).toChain)
    {P : κ → Prop}
    (hnull : ∀ k, ¬P k → ∀ ε : ℝ, 0 < ε → ∃ l₁ : ℝ, 0 < l₁ ∧ ∀ l (hl : l ∈ Icc (0 : ℝ) 1),
      l ∈ Ioc 0 l₁ → ∃ d ∈ chainsWithin ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹'
          Ioo 0 ε) 2,
        singularBoundary M 1 d = (pathSimplex ((R k).loopEdge hl)).toChain)
    {e c : ℝ} (he : 0 < e) (hc : 0 < c)
    (hsub : ∀ x ∈ thinCollar τ c, (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C))
        (Φ (ψ (toSphereThree x))) < e) :
    ∀ r ∈ Ioo 0 c, ∃ l₁ : ℝ, 0 < l₁ ∧
      ∀ l₀ ∈ Ioc 0 l₁, ∀ Q : Set (EuclideanSpace ℝ (Fin 3)), Q.Finite → ∃ (hl : l₀ ∈ Icc (0 : ℝ) 1)
          (lam : ℝ)
        (hlam : lam ∈ Icc (0 : ℝ) 1), lam ∈ Ioo a 1 ∧ l₀ < e ∧ ∀ i,
      ∃ n : κ → ℤ, (∀ k, ¬P k → n k = 0) ∧
        ∃ rib : κ → singularChains ↥L.complement 2,
          (∀ k, rib k ∈ chainsWithin
              (g.readMap Φ ⁻¹' image2 (R k).loop (uIcc l₀ lam) (Icc 0 1)) 2 ∧
            (P k → pushChain (g.readMap Φ) 2 (rib k) = (R k).surface hl hlam)) ∧
        ∃ S ∈ chainsWithin ({x | x ∈ L.complement ∧ a <
            (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (Φ (ψ (toSphereThree x)))} \ Q) 2,
        ∃ D ∈ chainsWithin
            (thinCollar τ c ∩ {x | (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C))
                (Φ (ψ (toSphereThree x))) < e}) 2,
          singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
              ((∑ k, n k • pushChain (subtypeInclusion L.complement) 2 (rib k)) + S + D) =
            tubeBoundary g.tubes i (cf i) r := by
  classical
  have hw : Continuous (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) :=
      SmoothTriangulation.continuous_offWeight _
  have hw0 : ∀ q, 0 ≤ (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) q := fun q => by
    obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
    exact Finset.sum_nonneg fun v _ => hy.1.1 v
  set q₀ := Φ (ψ northPole)
  have hrange : ∀ q, 0 < (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) q → q ≠ q₀ → q ∈
      range (g.readMap Φ) := by
    intro q hq hne
    obtain ⟨y, rfl⟩ := Φ.surjective q
    obtain ⟨x, hx⟩ : y ∈ range g.spatial := by
      rw [g.range_spatial]
      exact ⟨fun h => hq.ne' ((hcores _).2 (mem_image_of_mem Φ h)), fun h => hne (h ▸ rfl)⟩
    exact ⟨x, congrArg Φ hx⟩
  have hpos : ∀ x, 0 < (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g.readMap Φ x) := fun
      x => (hw0 _).lt_of_ne' fun h => by
    obtain ⟨y, hy, e'⟩ := (hcores _).1 h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact g.core_notMem i t ⟨_, (L.complementMap x).2, (Φ.injective e').symm⟩
  have hq₀0 : 0 < (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) q₀ := (hw0 _).lt_of_ne' fun
      h => by
    obtain ⟨y, hy, e'⟩ := (hcores _).1 h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact g.core_notMem i t ⟨_, L.northPole_notMem_sphereImage, (Φ.injective e').symm⟩
  intro r hr
  obtain ⟨ε', hε', hlow⟩ := g.exists_thinCollar_of_lt hw hw0 hcores hc
  set ε := min (min ε' ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) q₀)) (min e 1)
  have hε : 0 < ε := lt_min (lt_min hε' hq₀0) (lt_min he one_pos)
  have hεe : ε ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hεq : ε ≤ (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) q₀ :=
      (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε ≤ ε' := (min_le_left _ _).trans (min_le_left _ _)
  choose lk hlk hnull' using fun k : {k // ¬P k} => hnull k k.2 ε hε
  obtain ⟨l₁, hl₁, hl₁k⟩ : ∃ d : ℝ, 0 < d ∧ ∀ k, d ≤ lk k := by
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ k, d ≤ lk k := eventually_all.2 fun k =>
      (eventually_le_nhds (hlk k)).filter_mono nhdsWithin_le_nhds
    obtain ⟨d, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨d, h2, h1⟩
  refine ⟨min l₁ (ε / 2), lt_min hl₁ (half_pos hε), fun l₀ hl₀ Q hQ => ?_⟩
  have hl₀ε : l₀ < ε := (hl₀.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hl : l₀ ∈ Icc (0 : ℝ) 1 := ⟨hl₀.1.le, hl₀ε.le.trans hε1⟩
  -- an outer distance at which no given point lies
  let val : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => if hx : x ∈ L.complement then
      (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g.readMap Φ ⟨x, hx⟩) else 0
  obtain ⟨lam, hlam, hlamQ⟩ := ((Ioo_infinite ha.2).sdiff (hQ.image val)).nonempty
  have hlam' : lam ∈ Icc (0 : ℝ) 1 := ⟨(ha.1.trans hlam.1).le, hlam.2.le⟩
  refine ⟨hl, lam, hlam', hlam, hl₀ε.trans_le hεe, fun i => ?_⟩
  have hdc := g.tubes.scale hc.ne'
  have hW : Subtype.val '' {x : ↥L.complement | ε ≤
      (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g.readMap Φ x)} ⊆ L.complement := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  -- near the link the weight is small
  have hclosed : IsClosed (Subtype.val '' {x : ↥L.complement | ε ≤
      (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g.readMap Φ x)}) := by
    obtain ⟨d, hd, hdsub⟩ := g.exists_thinCollar_subset hw hcores hε
    refine isClosed_of_closure_subset fun x hx => ?_
    by_cases hxL : x ∈ L.complement
    · refine ⟨⟨x, hxL⟩, ?_, rfl⟩
      refine (isClosed_le continuous_const (hw.comp (g.readMap Φ).continuous)).closure_subset ?_
      rw [closure_subtype]
      exact hx
    · exfalso
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 (not_not.1 hxL : x ∈ L.image)
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx _ (isOpen_openTubes (g.tubes.scale hd.ne'))
        (mem_iUnion.2 ⟨j, (t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, by
          simp [g.tubes.core]⟩)
      obtain ⟨⟨y, hy⟩, hyε, rfl⟩ := hy2
      have hm : y ∈ tubeCollars fun i => τ i ∘ tubeScale d := by
        rw [← openTubes_inter_complement (g.tubes.scale hd.ne')]
        exact ⟨hy1, hy⟩
      refine (hdsub y ?_).not_ge hyε
      have := (thinCollar_scale (τ := τ) hd 1).le (show y ∈ thinCollar _ 1 from hm)
      rwa [mul_one] at this
  have hlow' : (Subtype.val '' {x : ↥L.complement | ε ≤
      (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (g.readMap Φ x)})ᶜ ⊆
      openTubes (fun i => τ i ∘ tubeScale c) ∪ ∅ := fun x hx => by
    left
    by_cases hxL : x ∈ L.complement
    · obtain ⟨j, p, -, hp, rfl⟩ := hlow x hxL (not_le.1 fun h =>
        hx ⟨⟨x, hxL⟩, (hεc.trans h), rfl⟩)
      refine mem_iUnion.2 ⟨j, tubeScale c⁻¹ p, ⟨mem_univ _, ?_⟩,
        congrArg (τ j) (tubeScale_tubeScale_inv hc.ne' p)⟩
      rw [mem_ball_zero_iff, norm_tubeScale_snd (inv_nonneg.2 hc.le), inv_mul_lt_iff₀ hc,
        mul_one]
      exact hp
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 (not_not.1 hxL : x ∈ L.image)
      exact mem_iUnion.2 ⟨j, (t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, by simp [g.tubes.core]⟩
  obtain ⟨n, hn, rib, hrib, S, hS, D, hD, hb⟩ :=
    SmoothTriangulation.exists_seifert_of_ribbons (g := g.readMap Φ) (R := R) (P := P) (ε := ε)
      (a := a) (b := 1) (l₀ := l₀) (lam := lam) hdc (c := cf) (r := r / c)
      (div_pos hr.1 hc) ((div_lt_one hc).2 hr.2)
      (fun i => by
        rw [g.tubes.tubeBoundary_scale hc.ne', mul_div_cancel₀ _ hc.ne']
        exact h₀ i hr.1)
      L.isCompact_image.isClosed.isOpen_compl isEmbedding_readMap hpos subset_rfl hclosed
      isOpen_empty (empty_subset _) (disjoint_empty _) hlow'
      (fun q hq => hrange q hq.1 fun h => (h ▸ hεq).not_gt hq.2)
      ha.1.le hlam le_rfl (fun q hq => hrange q (ha.1.trans hq.1) fun h => (h ▸ hq₀).not_gt hq.1)
      hl hlam' (hgen 0 ε le_rfl hε1 l₀ hl ⟨hl₀.1, hl₀ε⟩)
      (fun k hk => hnull' ⟨k, hk⟩ l₀ hl
        ⟨hl₀.1, (hl₀.2.trans (min_le_left _ _)).trans (hl₁k _)⟩)
      (fun k _ => by
        rintro _ ⟨l, hlu, t, ht, rfl⟩
        refine hrange _ ?_ (hpole k l (uIcc_subset_Icc hl hlam' hlu) t ht)
        rw [(R k).offWeight_loop (uIcc_subset_Icc hl hlam' hlu)]
        exact (lt_min hl₀.1 (ha.1.trans hlam.1)).trans_le hlu.1)
      hQ (fun k _ x hx t _ h => hlamQ ⟨x, hx, by
        simp only [val, dif_pos x.2]
        rw [show (⟨(x : (EuclideanSpace ℝ (Fin 3))), x.2⟩ : ↥L.complement) = x from rfl, h,
            (R k).offWeight_loop hlam']⟩)
      i
  rw [union_empty] at hD
  refine ⟨n, hn, rib, hrib, S, chainsWithin_mono ?_ hS, D, chainsWithin_mono ?_ hD, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hxQ⟩
    exact ⟨⟨x.2, hx⟩, hxQ⟩
  · intro x hx
    have hx' := (thinCollar_scale (τ := τ) hc 1).le (show x ∈ thinCollar _ 1 from hx)
    rw [mul_one] at hx'
    exact ⟨hx', hsub x hx'⟩
  · rw [hb, g.tubes.tubeBoundary_scale hc.ne', mul_div_cancel₀ _ hc.ne']

end Link.IsSurgeryGluing

end Canon

end
