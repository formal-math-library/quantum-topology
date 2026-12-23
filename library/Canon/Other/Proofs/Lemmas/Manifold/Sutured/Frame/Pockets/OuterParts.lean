import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRims
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Arcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Closure
import Canon.Other.Proofs.Lemmas.Topology.Plane.ChordParts

/-!
# The parts of a disc outside a pocket

The sheet crosses the disc of the piece of a pocket in disjoint crosscuts, and the piece is a
region between them. So its closure is a disc and the crosscuts in it cut off discs, which are
apart and with it fill the disc; with some that reach no core and without the other crosscuts it
is simply connected above the edge.

## Main results

* `Canon.Sutured.Frame.exists_crosscuts`
* `Canon.Sutured.Frame.IsPocket.exists_disc_closure_piece`
* `Canon.Sutured.Frame.IsPocket.exists_outer_parts`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}

/-- A disc is parametrised with rim where it comes to the edge or reaches a core. -/
theorem exists_param_rim {D : Set N} (hD : D ∈ F.discs) :
    ∃ g : ℂ → N, IsDiscMap g ∧ g '' closedBall 0 1 = D ∧
      ∀ w, ‖w‖ ≤ 1 → (‖w‖ = 1 ↔ P.height (g w) = 0 ∨ ∃ i, F.core i (g w) = 0) := by
  obtain ⟨x, hx, rfl⟩ := hD
  obtain ⟨e⟩ := F.isDisc x hx
  obtain ⟨g, hg, hgD, hgS⟩ := exists_isDiscMap_of_homeomorph_closedBall e
  obtain ⟨hM, hbd⟩ := F.isTopologicalManifoldWithBoundary_discSet
  refine ⟨g, hg, hgD, fun w hw => ?_⟩
  have hwb : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw
  have hgw : g w ∈ connectedComponentIn (discSet P F.core F.disc) x :=
    hgD ▸ mem_image_of_mem g hwb
  rw [← mem_sphere_zero_iff_norm,
    ← hg.injOn.mem_image_iff sphere_subset_closedBall hwb, hgS]
  refine Iff.trans ?_ (Set.ext_iff.1 hbd ⟨g w, connectedComponentIn_subset _ _ hgw⟩)
  refine Iff.trans ⟨?_, fun h => ⟨⟨g w, hgw⟩, h, rfl⟩⟩
    (mem_manifoldBoundary_iff_of_isOpenEmbedding
      (hM.isOpenEmbedding_inclusion_component hx) ⟨g w, hgw⟩).symm
  rintro ⟨y, hy, hyw⟩
  exact (show y = ⟨g w, hgw⟩ from Subtype.ext hyw) ▸ hy

omit [SigmaCompactSpace N] in
/-- The arcs of the sheet on a disc are disjoint crosscuts of its parameter. -/
theorem exists_crosscuts (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ) {D : Set N}
    (hD : D ∈ F.discs) {g : ℂ → N} (hg : IsDiscMap g) (hgD : g '' closedBall 0 1 = D)
    (hrim : ∀ w, ‖w‖ ≤ 1 → (‖w‖ = 1 ↔ P.height (g w) = 0 ∨ ∃ i, F.core i (g w) = 0)) :
    ∃ (κ : Type) (_ : Finite κ) (c : κ → ℝ → ℂ), (∀ k, IsCrosscut (c k)) ∧
      (Pairwise fun k l => Disjoint (c k '' Icc 0 1) (c l '' Icc 0 1)) ∧
      (∀ w, ‖w‖ ≤ 1 → (φ (g w) = 1 ↔ ∃ k, w ∈ c k '' Icc 0 1)) := by
  classical
  have hDd := F.subset_discSet hD
  set A := D ∩ φ ⁻¹' {1}
  have : CompactSpace A := isCompact_iff_compactSpace.1
    ((F.isCompact_of_mem_discs hD).inter_right
      (isClosed_singleton.preimage hφ.contMDiff.continuous))
  have hM := F.oneManifoldBoundary hφ hD hpos.off_cores (fun x hx => hpos.transverse x (hDd hx))
    (fun x hx => hpos.transverse_edge x (hDd hx))
  have harc : ∀ x : A, ∃ E : Icc (0 : ℝ) 1 ≃ₜ connectedComponent x,
      ∀ t, P.height (E t).1.1 = 0 ↔ t.1 = 0 ∨ t.1 = 1 := fun x => by
    refine (hM.arc_or_circle x).resolve_right ?_
    rintro ⟨-, hall⟩
    obtain ⟨y, hy, hy0⟩ := hpos.arcs x (hDd x.2.1) x.2.2
    have hsub : connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x ⊆ A := fun v hv => by
      refine ⟨?_, (connectedComponentIn_subset _ _ hv).2⟩
      rw [← F.eq_of_mem_discs hD x.2.1]
      exact connectedComponentIn_mono _ inter_subset_left hv
    have hy' := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn
        (show (x : N) ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} from ⟨hDd x.2.1, x.2.2⟩)) hsub hy
    rw [connectedComponentIn_eq_image x.2] at hy'
    obtain ⟨y', hy', rfl⟩ := hy'
    exact (hall y' hy').ne' hy0
  choose pick hpick using fun k : range (connectedComponent : A → Set A) => k.2
  choose E hE using fun k => harc (pick k)
  have : Finite (range (connectedComponent : A → Set A)) := hM.finite_components
  set K := invFunOn g (closedBall (0 : ℂ) 1)
  have hin : ∀ v : A, (v : N) ∈ g '' closedBall 0 1 := fun v => hgD.symm ▸ v.2.1
  have hKn : ∀ v : A, ‖K v‖ ≤ 1 := fun v => mem_closedBall_zero_iff.1 (invFunOn_mem (hin v))
  have hgK : ∀ v : A, g (K v) = v := fun v => invFunOn_eq (hin v)
  set pt : range (connectedComponent : A → Set A) → ℝ → A :=
    fun k t => (E k (projIcc 0 1 zero_le_one t)).1
  have hpt : ∀ k, pt k '' Icc 0 1 = connectedComponent (pick k) := fun k => by
    refine Subset.antisymm (image_subset_iff.2 fun t _ => (E k _).2) fun v hv => ?_
    obtain ⟨t, ht⟩ := (E k).surjective ⟨v, hv⟩
    exact ⟨t, t.2, by simp only [pt, projIcc_val, ht]⟩
  have hrim' : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (‖K (pt k t)‖ = 1 ↔ t = 0 ∨ t = 1) := fun k t ht => by
    rw [hrim _ (hKn _), hgK, or_iff_left (fun ⟨i, hi⟩ => hpos.off_cores i _
      (hDd (pt k t).2.1).1.1 hi.ge (pt k t).2.2)]
    exact (hE k _).trans (by rw [projIcc_of_mem zero_le_one ht])
  refine ⟨range (connectedComponent : A → Set A), this, fun k t => K (pt k t), fun k => ?_,
    fun k l hkl => ?_, fun w hw => ?_⟩
  · refine ⟨Continuous.continuousOn ?_, fun a ha a' ha' he => ?_,
      (hrim' k 0 (left_mem_Icc.2 zero_le_one)).2 (.inl rfl),
      (hrim' k 1 (right_mem_Icc.2 zero_le_one)).2 (.inr rfl),
      fun t ht => (hKn _).lt_of_ne fun h1 => ?_⟩
    · exact (continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn
        ).comp_continuous (continuous_subtype_val.comp (continuous_subtype_val.comp
          ((E k).continuous.comp continuous_projIcc))) fun t => hin _
    · have := congrArg g he
      rw [hgK, hgK] at this
      have he' := (E k).injective (Subtype.ext (Subtype.ext this))
      rw [projIcc_of_mem _ ha, projIcc_of_mem _ ha'] at he'
      exact congrArg Subtype.val he'
    · exact ((hrim' k t (Ioo_subset_Icc_self ht)).1 h1).elim ht.1.ne' ht.2.ne
  · refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', he⟩
    have := congrArg g he
    rw [hgK, hgK] at this
    refine hkl (Subtype.ext ?_)
    have h1 := connectedComponent_eq (hpt k ▸ mem_image_of_mem (pt k) ha)
    have h2 := connectedComponent_eq (hpt l ▸ mem_image_of_mem (pt l) ha')
    rw [← hpick k, ← hpick l, h1, h2, Subtype.ext this]
  · have hwb : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw
    constructor
    · intro h1
      set v : A := ⟨g w, hgD ▸ mem_image_of_mem g hwb, h1⟩
      set k : range (connectedComponent : A → Set A) := ⟨connectedComponent v, v, rfl⟩
      obtain ⟨t, ht, htv⟩ := (hpt k).ge
        (show v ∈ connectedComponent (pick k) from (hpick k).symm ▸ mem_connectedComponent)
      exact ⟨k, t, ht, show K (pt k t) = w by
        rw [htv]; exact hg.injOn.leftInvOn_invFunOn hwb⟩
    · rintro ⟨k, t, -, rfl⟩
      show φ (g (K (pt k t))) = 1
      rw [hgK]
      exact (pt k t).2.2

/-- The lower half of the rim of the disc beyond a crosscut is its part of the circle. -/
private theorem lower_eq {c : ℝ → ℂ} (hc : IsCrosscut c) {h : ℂ → ℂ} (hh : IsDiscMap h)
    {O₁ : Set ℂ} (hup : h '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = c '' Icc 0 1)
    (hsph : h '' sphere 0 1 = O₁ ∩ sphere 0 1 ∪ c '' Icc 0 1) (hO : c '' Icc 0 1 ⊆ O₁) :
    h '' {w | ‖w‖ = 1 ∧ w.im ≤ 0} = O₁ ∩ sphere 0 1 := by
  have hlb : ∀ {w : ℂ}, ‖w‖ = 1 → w ∈ closedBall (0 : ℂ) 1 := fun hw =>
    mem_closedBall_zero_iff.2 hw.le
  have hopen : ∀ w : ℂ, ‖w‖ = 1 → w.im < 0 → h w ∈ O₁ ∩ sphere 0 1 := fun w hw hlt => by
    refine (hsph.subset (mem_image_of_mem h (mem_sphere_zero_iff_norm.2 hw))).resolve_right
      fun hm => ?_
    obtain ⟨v, hv, he⟩ := hup.symm.subset hm
    exact hlt.not_ge (hh.injOn (hlb hv.1) (hlb hw) he ▸ hv.2)
  -- the ends of the half circle go to the ends of the crosscut
  have hend : ∀ w : ℂ, ‖w‖ = 1 → w.im = 0 → h w ∈ O₁ ∩ sphere 0 1 := fun w hw him => by
    refine ⟨hO (hup.subset ⟨w, ⟨hw, him.ge⟩, rfl⟩), ?_⟩
    have hne : w.re ≠ 0 := fun h0 => by
      have : w = 0 := Complex.ext h0 him
      simp [this] at hw
    have ht : Tendsto (fun a : ℝ => Complex.exp ((a : ℂ) * Complex.I) * w) (𝓝 0) (𝓝 w) :=
      (by fun_prop : Continuous fun a : ℝ => Complex.exp ((a : ℂ) * Complex.I) * w).tendsto' 0 w
        (by simp)
    have hcl : w ∈ closure {v : ℂ | ‖v‖ = 1 ∧ v.im < 0} := by
      rcases hne.lt_or_gt with hneg | hgt
      · refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (ht.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with a ha
        refine ⟨by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hw, one_mul], ?_⟩
        rw [Complex.mul_im, Complex.exp_ofReal_mul_I_im, him, mul_zero, zero_add]
        exact mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) hneg
      · refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (ht.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos Real.pi_pos)] with a ha
        refine ⟨by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hw, one_mul], ?_⟩
        rw [Complex.mul_im, Complex.exp_ofReal_mul_I_im, him, mul_zero, zero_add]
        exact mul_neg_of_neg_of_pos (Real.sin_neg_of_neg_of_neg_pi_lt ha.2 ha.1) hgt
    have := ((hh.continuousOn w (hlb hw)).mono
      (fun v hv => hlb hv.1 : {v : ℂ | ‖v‖ = 1 ∧ v.im < 0} ⊆ closedBall 0 1)).mem_closure_image hcl
    refine closure_minimal ?_ isClosed_sphere this
    rintro _ ⟨v, hv, rfl⟩
    exact (hopen v hv.1 hv.2).2
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨w, ⟨hw, him⟩, rfl⟩
    exact him.lt_or_eq.elim (hopen w hw) (hend w hw)
  obtain ⟨w, hw, rfl⟩ := hsph.superset (.inl hx)
  rw [mem_sphere_zero_iff_norm] at hw
  rcases le_or_gt w.im 0 with him | him
  · exact ⟨w, ⟨hw, him⟩, rfl⟩
  -- a point of the crosscut on the circle is one of its two ends
  exfalso
  have hpt : ∀ v : ℂ, ‖v‖ = 1 → 0 ≤ v.im → h v ∈ sphere (0 : ℂ) 1 → h v = c 0 ∨ h v = c 1 :=
    fun v hv hv0 hs => by
    obtain ⟨t, ht, hte⟩ := hup.subset ⟨v, ⟨hv, hv0⟩, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact .inl hte.symm
    rcases ht.2.eq_or_lt with rfl | h1
    · exact .inr hte.symm
    exact absurd (mem_sphere_zero_iff_norm.1 (hte ▸ hs)) (hc.norm_lt t ⟨h0, h1⟩).ne
  have hm1 : (1 : ℂ) ≠ -1 := by norm_num
  have hw1 : w ≠ 1 := fun e => by simp [e] at him
  have hw2 : w ≠ -1 := fun e => by simp [e] at him
  have e1 := hpt 1 norm_one (by simp) (hend 1 norm_one (by simp)).2
  have e2 := hpt (-1) (by simp) (by simp) (hend (-1) (by simp) (by simp)).2
  have key : ∀ {u v : ℂ}, ‖u‖ = 1 → ‖v‖ = 1 → h u = h v → u = v := fun hu hv he =>
    hh.injOn (hlb hu) (hlb hv) he
  rcases hpt w hw him.le hx.2 with e | e <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  all_goals first
    | exact hw1 (key hw norm_one (e.trans e1.symm))
    | exact hw2 (key hw (by simp) (e.trans e2.symm))
    | exact hm1 (key norm_one (by simp) (e1.trans e2.symm))

namespace IsPocket

variable {z : N} {s σ : ℝ} {R : Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include h hφ hpos

/-- The disc of the piece is parametrised so that the piece is a region between crosscuts. -/
private theorem exists_piece_param :
    ∃ (g : ℂ → N) (κ : Type) (_ : Finite κ) (c : κ → ℝ → ℂ) (w : ℂ), IsDiscMap g ∧
      g '' closedBall 0 1 = connectedComponentIn (discSet P F.core F.disc) z ∧
      (∀ u, ‖u‖ ≤ 1 → (‖u‖ = 1 ↔ P.height (g u) = 0 ∨ ∃ i, F.core i (g u) = 0)) ∧
      (∀ k, IsCrosscut (c k)) ∧
      (Pairwise fun k l => Disjoint (c k '' Icc 0 1) (c l '' Icc 0 1)) ∧
      (∀ u, ‖u‖ ≤ 1 → (φ (g u) = 1 ↔ ∃ k, u ∈ c k '' Icc 0 1)) ∧
      w ∈ ball (0 : ℂ) 1 \ ⋃ k, c k '' Icc 0 1 ∧
      g '' connectedComponentIn (ball (0 : ℂ) 1 \ ⋃ k, c k '' Icc 0 1) w = F.openPiece φ z ∧
      g '' closure (connectedComponentIn (ball (0 : ℂ) 1 \ ⋃ k, c k '' Icc 0 1) w) =
        closure (F.openPiece φ z) := by
  classical
  obtain ⟨hzS, hzU⟩ := h.mem
  set D := connectedComponentIn (discSet P F.core F.disc) z
  have hD : D ∈ F.discs := mem_image_of_mem _ hzS
  have hzD : z ∈ D := mem_connectedComponentIn hzS
  obtain ⟨g, hg, hgD, hrim⟩ := exists_param_rim hD
  obtain ⟨κ, _, c, hc, hcd, hcov⟩ := exists_crosscuts hφ hpos hD hg hgD hrim
  set K := invFunOn g (closedBall (0 : ℂ) 1)
  have hKin : ∀ y ∈ D, K y ∈ closedBall (0 : ℂ) 1 := fun y hy => invFunOn_mem (hgD.symm.subset hy)
  have hgK : ∀ y ∈ D, g (K y) = y := fun y hy => invFunOn_eq (hgD.symm.subset hy)
  set U := ball (0 : ℂ) 1 \ ⋃ k, c k '' Icc 0 1
  have hPD : F.openPiece φ z ⊆ D := (F.isPreconnected_openPiece φ z).subset_connectedComponentIn
    (mem_openPiece h.mem) ((F.openPiece_subset φ z).trans inter_subset_left)
  have hU : ∀ y ∈ F.openPiece φ z, K y ∈ U := fun y hy => by
    have hyD := hPD hy
    have hyU := (F.openPiece_subset φ z hy).2
    have hw := mem_closedBall_zero_iff.1 (hKin y hyD)
    refine ⟨mem_ball_zero_iff.2 (hw.lt_of_ne fun h1 => ?_), fun hm => ?_⟩
    · rcases (hrim _ hw).1 h1 with h0 | ⟨i, hi⟩
      · exact (Piece.pos_of_mem_openCut hyU).ne' (hgK y hyD ▸ h0)
      · exact disjoint_left.1 (h.core_free i) hy (hgK y hyD ▸ hi)
    · exact Piece.ne_one_of_mem_openCut hyU
        (hgK y hyD ▸ (hcov _ hw).2 (mem_iUnion.1 hm))
  have hKzU := hU z (mem_openPiece h.mem)
  set C := connectedComponentIn U (K z)
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  have hUb : U ⊆ closedBall (0 : ℂ) 1 := fun w hw => ball_subset_closedBall hw.1
  have hpiece : g '' C = F.openPiece φ z := by
    refine Subset.antisymm ?_ fun y hy => ⟨K y, ?_, hgK y (hPD hy)⟩
    · refine (isPreconnected_connectedComponentIn.image g
        (hg.continuousOn.mono (hCU.trans hUb))).subset_connectedComponentIn
          ⟨K z, mem_connectedComponentIn hKzU, hgK z hzD⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have hwb := hUb (hCU hw)
      have hw1 := mem_ball_zero_iff.1 (hCU hw).1
      have hgS : g w ∈ discSet P F.core F.disc :=
        F.subset_discSet hD (hgD ▸ mem_image_of_mem g hwb)
      refine ⟨hgS, Piece.mem_openCut (hgS.1.1.lt_of_ne fun h0 => hw1.ne
        ((hrim w hw1.le).2 (.inl h0.symm))) fun h1 => (hCU hw).2
          (mem_iUnion.2 ((hcov w hw1.le).1 h1))⟩
    · refine ((F.isPreconnected_openPiece φ z).image K ((continuousOn_invFunOn
        (isCompact_closedBall _ _) hg.continuousOn hg.injOn).mono (hPD.trans hgD.symm.subset))
        ).subset_connectedComponentIn (mem_image_of_mem K (mem_openPiece h.mem))
          (image_subset_iff.2 hU) (mem_image_of_mem K hy)
  have hclb : closure C ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (hCU.trans hUb) isClosed_closedBall
  have hcl : g '' closure C = closure (F.openPiece φ z) := by
    rw [← hpiece]
    refine Subset.antisymm (hg.continuousOn.mono hclb).image_closure (closure_minimal
      (image_mono subset_closure) ?_)
    exact (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hclb
      ).image_of_continuousOn (hg.continuousOn.mono hclb)).isClosed
  exact ⟨g, κ, inferInstance, c, K z, hg, hgD, hrim, hc, hcd, hcov, hKzU, hpiece, hcl⟩

/-- The closure of the piece of a pocket is a disc whose rim is where it meets the edge or the
sheet. -/
theorem exists_disc_closure_piece :
    ∃ q : ℂ → N, IsDiscMap q ∧ q '' closedBall 0 1 = closure (F.openPiece φ z) ∧
      q '' ball 0 1 = F.openPiece φ z ∧
      q '' sphere 0 1 = closure (F.openPiece φ z) ∩ (P.edge ∪ φ ⁻¹' {1}) := by
  obtain ⟨g, κ, _, c, w, hg, hgD, hrim, hc, hcd, hcov, hw, hpiece, hcl⟩ :=
    h.exists_piece_param hφ hpos
  obtain ⟨J, -, -, ⟨f, hf, hfc, hfi⟩, -, hball, -⟩ := exists_chord_parts hc hcd hw.1
    fun k hk => hw.2 (mem_iUnion.2 ⟨k, hk⟩)
  set C := connectedComponentIn (ball (0 : ℂ) 1 \ ⋃ k, c k '' Icc 0 1) w
  have hclb : closure C ⊆ closedBall (0 : ℂ) 1 := closure_minimal
    ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans ball_subset_closedBall))
    isClosed_closedBall
  have hfm : MapsTo f (closedBall 0 1) (closedBall 0 1) :=
    fun u hu => hclb (hfc.subset (mem_image_of_mem f hu))
  refine ⟨g ∘ f, hg.comp hf hfm, by rw [image_comp, hfc, hcl], by rw [image_comp, hfi, hpiece], ?_⟩
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hub := sphere_subset_closedBall hu
    have hfu : f u ∈ closure C := hfc.subset (mem_image_of_mem f hub)
    refine ⟨hcl.subset (mem_image_of_mem g hfu), ?_⟩
    have hnC : f u ∉ C := fun hC => by
      rw [← hfi, hf.injOn.mem_image_iff ball_subset_closedBall hub] at hC
      exact (mem_ball_zero_iff.1 hC).ne (mem_sphere_zero_iff_norm.1 hu)
    by_cases hb : f u ∈ ball (0 : ℂ) 1
    · obtain ⟨k, -, t, ht, hte⟩ :=
        mem_iUnion₂.1 ((hball.subset ⟨hfu, hb⟩).resolve_left hnC)
      exact .inr ((hcov _ (mem_ball_zero_iff.1 hb).le).2 ⟨k, t, Ioo_subset_Icc_self ht, hte⟩)
    · have h1 : ‖f u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 (hclb hfu))
        (not_lt.1 fun h1 => hb (mem_ball_zero_iff.2 h1))
      rcases (hrim _ h1.le).1 h1 with h0 | ⟨i, hi⟩
      · exact .inl h0
      · exact absurd hi (h.core_neg_of_mem_closure_piece hpos hφ.contMDiff.continuous
          (hcl.subset (mem_image_of_mem g hfu)) i).ne
  · rintro ⟨hx, hrimx⟩
    rw [← hcl, ← hfc] at hx
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hx
    refine ⟨u, mem_sphere_zero_iff_norm.2
      ((mem_closedBall_zero_iff.1 hu).eq_of_not_lt fun h1 => ?_),
      rfl⟩
    have hK : g (f u) ∈ F.openPiece φ z :=
      hpiece.subset (mem_image_of_mem g (hfi.subset (mem_image_of_mem f (mem_ball_zero_iff.2 h1))))
    have hU := (F.openPiece_subset φ z hK).2
    exact hrimx.elim (Piece.pos_of_mem_openCut hU).ne' (Piece.ne_one_of_mem_openCut hU)

/-- The disc of the piece of a pocket is the closure of the piece and the discs cut off from it by
the arcs of the sheet in the closure. With some of these that reach no core and without the other
arcs it is simply connected above the edge. -/
theorem exists_outer_parts :
    ∃ (n : ℕ) (arc part : Fin n → Set N),
      closure (F.openPiece φ z) ∩ φ ⁻¹' {1} = ⋃ j, arc j ∧
      (∀ j, (arc j ∩ P.edge).Nonempty ∧ IsConnected (arc j) ∧ IsClosed (arc j)) ∧
      connectedComponentIn (discSet P F.core F.disc) z =
        closure (F.openPiece φ z) ∪ ⋃ j, part j ∧
      (∀ j, part j ∩ closure (F.openPiece φ z) = arc j) ∧
      (Pairwise fun i j => Disjoint (part i) (part j)) ∧
      (∀ j, ∃ g : ℂ → N, IsDiscMap g ∧ g '' closedBall 0 1 = part j ∧
        g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = arc j ∧
        g '' {w | ‖w‖ = 1 ∧ w.im ≤ 0} = part j ∩ (P.edge ∪ ⋃ i, {x | F.core i x = 0})) ∧
      ∀ S : Finset (Fin n), (∀ j ∈ S, ∀ x ∈ part j, ∀ i, F.core i x < 0) →
        SimplyConnectedSpace ↥(((closure (F.openPiece φ z) ∪ ⋃ j ∈ S, part j) \
          ⋃ j ∈ (S : Set (Fin n))ᶜ, arc j) ∩ {x | 0 < P.height x}) := by
  classical
  obtain ⟨g, κ, _, c, w, hg, hgD, hrim, hc, hcd, hcov, hw, hpiece, hcl⟩ :=
    h.exists_piece_param hφ hpos
  set D := connectedComponentIn (discSet P F.core F.disc) z
  have hD : D ∈ F.discs := mem_image_of_mem _ h.mem.1
  obtain ⟨J, O', hJ, -, hcover, -, hOC, hOd, hdisc, hsc⟩ := exists_chord_parts hc hcd hw.1
    fun k hk => hw.2 (mem_iUnion.2 ⟨k, hk⟩)
  set C := connectedComponentIn (ball (0 : ℂ) 1 \ ⋃ k, c k '' Icc 0 1) w
  have hclb : closure C ⊆ closedBall (0 : ℂ) 1 := closure_minimal
    ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans ball_subset_closedBall))
    isClosed_closedBall
  have hcb : ∀ k, c k '' Icc 0 1 ⊆ closedBall (0 : ℂ) 1 := fun k =>
    image_subset_iff.2 fun t ht => mem_closedBall_zero_iff.2 ((hc k).norm_le ht)
  have hOb : ∀ k ∈ J, O' k ⊆ closedBall (0 : ℂ) 1 := fun k hk =>
    hcover.symm ▸ (subset_iUnion₂ (s := fun i _ => O' i) k hk).trans subset_union_right
  set f := J.equivFin.symm
  have hfJ : ∀ j, (f j : κ) ∈ J := fun j => (f j).2
  have hf : ∀ k ∈ J, ∃ j, (f j : κ) = k := fun k hk =>
    ⟨J.equivFin ⟨k, hk⟩, by simp [f]⟩
  refine ⟨J.card, fun j => g '' (c (f j) '' Icc 0 1), fun j => g '' O' (f j),
    ?_, fun j => ⟨?_, ?_, ?_⟩, ?_, fun j => ?_, fun i j hij => ?_, fun j => ?_, fun S hS => ?_⟩
  · rw [← hcl]
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h1⟩
      obtain ⟨k, hk⟩ := (hcov w (mem_closedBall_zero_iff.1 (hclb hw))).1 h1
      obtain ⟨j, hj⟩ := hf k ((hJ k).2 ⟨w, hw, hk⟩)
      exact ⟨j, mem_image_of_mem g (hj.symm ▸ hk)⟩
    · rintro ⟨j, w, hw, rfl⟩
      exact ⟨mem_image_of_mem g ((hOC _ (hfJ j)).symm.subset hw).2,
        (hcov w (mem_closedBall_zero_iff.1 (hcb _ hw))).2 ⟨_, hw⟩⟩
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    refine ⟨g (c (f j) 0), mem_image_of_mem g (mem_image_of_mem _ h0), ?_⟩
    have hn := (hrim _ (hc (f j)).norm_zero.le).1 (hc (f j)).norm_zero
    refine hn.resolve_right fun ⟨i, hi⟩ => ?_
    have hgS : g (c (f j) 0) ∈ discSet P F.core F.disc :=
      F.subset_discSet hD (hgD ▸ mem_image_of_mem g (hcb _ (mem_image_of_mem _ h0)))
    exact hpos.off_cores i _ hgS.1.1 hi.ge
      ((hcov _ (hc (f j)).norm_zero.le).2 ⟨_, mem_image_of_mem _ h0⟩)
  · exact ((isConnected_Icc zero_le_one).image _ (hc _).continuousOn).image g
      (hg.continuousOn.mono (hcb _))
  · exact ((isCompact_Icc.image_of_continuousOn (hc _).continuousOn).image_of_continuousOn
      (hg.continuousOn.mono (hcb _))).isClosed
  · show D = _
    rw [← hcl, ← hgD, hcover, image_union, image_iUnion₂]
    refine congrArg _ (Subset.antisymm (iUnion₂_subset fun k hk => ?_)
      (iUnion_subset fun j => subset_iUnion₂ (s := fun i _ => g '' O' i) _ (hfJ j)))
    obtain ⟨j, rfl⟩ := hf k hk
    exact subset_iUnion (fun j => g '' O' (f j)) j
  · rw [← hcl, ← hg.injOn.image_inter (hOb _ (hfJ j)) hclb, hOC _ (hfJ j)]
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hw'
    exact disjoint_left.1 (hOd (hfJ i) (hfJ j) fun e => hij (f.injective (Subtype.ext e))) hw
      ((hg.injOn.mem_image_iff (hOb _ (hfJ j)) (hOb _ (hfJ i) hw)).1 hw')
  · obtain ⟨q, hq, hqc, hqu, hqs⟩ := hdisc _ (hfJ j)
    have hqm : MapsTo q (closedBall 0 1) (closedBall 0 1) := fun w hw =>
      hOb _ (hfJ j) (hqc.subset (mem_image_of_mem q hw))
    refine ⟨g ∘ q, hg.comp hq hqm, by rw [image_comp, hqc], by rw [image_comp, hqu], ?_⟩
    rw [image_comp, lower_eq (hc _) hq hqu hqs
      (fun w hw => ((hOC _ (hfJ j)).symm.subset hw).1)]
    ext y
    simp only [mem_inter_iff, Piece.edge, mem_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hw, hw1⟩, rfl⟩
      exact ⟨mem_image_of_mem g hw, (hrim w (mem_sphere_zero_iff_norm.1 hw1).le).1
        (mem_sphere_zero_iff_norm.1 hw1)⟩
    · rintro ⟨⟨w, hw, rfl⟩, hy⟩
      exact ⟨w, ⟨hw, mem_sphere_zero_iff_norm.2
        ((hrim w (mem_closedBall_zero_iff.1 (hOb _ (hfJ j) hw))).2 hy)⟩, rfl⟩
  · set S' := S.image fun j => (f j : κ)
    have hS' : S' ⊆ J := Finset.image_subset_iff.2 fun j _ => hfJ j
    have := hsc S' hS'
    have hpart : (⋃ j ∈ S, g '' O' (f j)) = g '' ⋃ k ∈ S', O' k := by
      rw [Finset.set_biUnion_finset_image, image_iUnion₂]
    have hkept : (⋃ j ∈ (S : Set (Fin J.card))ᶜ, g '' (c (f j) '' Icc 0 1)) =
        g '' ⋃ k ∈ (J : Set κ) \ S', c k '' Icc 0 1 := by
      rw [image_iUnion₂]
      refine Subset.antisymm (iUnion₂_subset fun j hj => subset_iUnion₂
        (s := fun k _ => g '' (c k '' Icc 0 1)) (f j : κ) ⟨hfJ j, fun hm => hj ?_⟩)
        (iUnion₂_subset fun k hk => ?_)
      · obtain ⟨j', hj', e⟩ := Finset.mem_image.1 hm
        exact f.injective (Subtype.ext e) ▸ hj'
      · obtain ⟨j, rfl⟩ := hf k hk.1
        exact subset_iUnion₂ (s := fun j _ => g '' (c (f j) '' Icc 0 1)) j
          fun hj => hk.2 (Finset.mem_image_of_mem _ hj)
    rw [hpart, hkept, ← hcl, ← image_union]
    set A' := closure C ∪ ⋃ k ∈ S', O' k
    set B' := ⋃ k ∈ (J : Set κ) \ S', c k '' Icc 0 1
    have hA' : A' ⊆ closedBall (0 : ℂ) 1 :=
      union_subset hclb (iUnion₂_subset fun k hk => hOb k (hS' hk))
    have hB' : B' ⊆ closedBall (0 : ℂ) 1 := iUnion₂_subset fun k _ => hcb k
    have hneg : ∀ w ∈ A', ∀ i, F.core i (g w) < 0 := by
      rintro w (hw | hw) i
      · exact h.core_neg_of_mem_closure_piece hpos hφ.contMDiff.continuous
          (hcl ▸ mem_image_of_mem g hw) i
      · obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 hw
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
        exact hS j hj (g w) (mem_image_of_mem g hwk) i
    suffices heq : (g '' A' \ g '' B') ∩ {x | 0 < P.height x} =
        g '' ((A' \ B') ∩ ball 0 1) by
      rw [heq]
      exact hg.simplyConnectedSpace_image (inter_subset_right.trans ball_subset_closedBall)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨w, hw, rfl⟩, hn⟩, h0⟩
      have hw1 := mem_closedBall_zero_iff.1 (hA' hw)
      refine ⟨w, ⟨⟨hw, fun hwB => hn (mem_image_of_mem g hwB)⟩,
        mem_ball_zero_iff.2 (hw1.lt_of_ne fun h1 => ?_)⟩, rfl⟩
      rcases (hrim w hw1).1 h1 with e | ⟨i, hi⟩
      · exact (ne_of_gt (show 0 < P.height (g w) from h0)) e
      · exact (hneg w hw i).ne hi
    · rintro _ ⟨w, ⟨⟨hw, hwB⟩, hw1⟩, rfl⟩
      have hwb := hA' hw
      refine ⟨⟨mem_image_of_mem g hw, fun hm => hwB ((hg.injOn.mem_image_iff hB' hwb).1 hm)⟩, ?_⟩
      have hgS : g w ∈ discSet P F.core F.disc :=
        F.subset_discSet hD (hgD ▸ mem_image_of_mem g hwb)
      exact hgS.1.1.lt_of_ne fun e => (mem_ball_zero_iff.1 hw1).ne
        ((hrim w (mem_closedBall_zero_iff.1 hwb)).2 (.inl e.symm))

end IsPocket

end Canon.Sutured.Frame

end
