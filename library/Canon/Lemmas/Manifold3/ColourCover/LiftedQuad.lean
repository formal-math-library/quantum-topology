/-
Squares of the graph of lifted discs.
-/
import Canon.Lemmas.Manifold3.ColourCover.Algebra
import Canon.Lemmas.Manifold3.ColourCover.Lifted
import Canon.Lemmas.TopManifold.Basic

/-!
# Squares of the graph of lifted discs

The rim of a shaded disc is not covered by its arcs with the three plain discs next to it, and
every gap is the side of a square. Two of these squares have different pairs of plain discs, for
otherwise two sides and two arcs would close up to the rim and leave no room for the third arc.
So the graph of lifted discs has two different squares. Conversely each square of that graph is
the lift of a square of the pattern.

## Main results

* `Manifold3.ColourPattern.exists_square_rim`: a gap of a rim is on the side of a square.
* `Manifold3.ColourPattern.exists_two_squares`: two squares with different plain sides.
* `Manifold3.ColourPattern.exists_two_isMedialSquare`: two squares of the lifted graph.
* `Manifold3.ColourPattern.exists_square_of_isMedialSquare`: a square of that graph is a lift.
-/

noncomputable section

open Set Topology TopManifold Metric
open scoped unitInterval

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] [T2Space N] (P : ColourPattern N)
  {p : W → N}

omit [T2Space N] in
/-- A square whose interior holds a point next to a colour chart's third side holds all nearby
points of that side, by invariance of domain. -/
theorem eventually_mem_square {φ : OpenPartialHomeomorph N (EuclideanQuadrant 3)}
    (hφ : P.IsColourChart φ) {q : I × I → N} (hq : IsEmbedding q)
    (hb : range q ⊆ boundary 3 N)
    (hs : ∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
      ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1))
    {s : I × I} (hsφ : q s ∈ φ.source) (ht : q s ∉ P.colourSet true)
    (hf : q s ∉ P.colourSet false) :
    ∀ᶠ d in 𝓝 (⟨(φ (q s)).1 0, (φ (q s)).1 1⟩ : ℂ),
      ∀ Q : EuclideanQuadrant 3, Q.1 0 = d.re → Q.1 1 = d.im → Q.1 2 = 0 → φ.symm Q ∈ range q := by
  let E : ℂ → N := fun w => q (projIcc 0 1 zero_le_one w.re, projIcc 0 1 zero_le_one w.im)
  have hE : Continuous E := hq.continuous.comp
    ((continuous_projIcc.comp Complex.continuous_re).prodMk
      (continuous_projIcc.comp Complex.continuous_im))
  set O := {w : ℂ | (0 < w.re ∧ w.re < 1) ∧ 0 < w.im ∧ w.im < 1} ∩ E ⁻¹' φ.source
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ (φ.open_source.preimage hE)
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have h2 : ∀ w ∈ O, (φ (E w)).1 2 = 0 := fun w hw => by
    refine coord_two_eq_zero hφ hw.2 (hb (mem_range_self _)) (fun hc => ?_) fun hc => ?_
    · rcases (hs _).1.1 (P.mem_colourSet.1 hc) with e | e <;>
        simp [Subtype.ext_iff, projIcc_of_mem _ ⟨hw.1.1.1.le, hw.1.1.2.le⟩] at e <;>
        linarith [hw.1.1.1, hw.1.1.2]
    · rcases (hs _).2.1 (P.mem_colourSet.1 hc) with e | e <;>
        simp [Subtype.ext_iff, projIcc_of_mem _ ⟨hw.1.2.1.le, hw.1.2.2.le⟩] at e <;>
        linarith [hw.1.2.1, hw.1.2.2]
  set g : ℂ → ℂ := fun w => ⟨(φ (E w)).1 0, (φ (E w)).1 1⟩
  have hgc : ContinuousOn g O := by
    have hc : ContinuousOn (fun w => (φ (E w)).1) O :=
      continuous_subtype_val.comp_continuousOn
        (φ.continuousOn.comp hE.continuousOn fun w hw => hw.2)
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((PiLp.continuous_apply 2 _ 0).comp_continuousOn hc).prodMk
        ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hc))
  have hgi : InjOn g O := fun v hv w hw hvw => by
    have key : φ (E v) = φ (E w) := by
      apply EuclideanQuadrant.ext
      ext i
      fin_cases i
      · exact congrArg Complex.re hvw
      · exact congrArg Complex.im hvw
      · exact (h2 v hv).trans (h2 w hw).symm
    have h := hq.injective (φ.injOn hv.2 hw.2 key)
    simp only [Prod.mk.injEq, projIcc_of_mem _ ⟨hv.1.1.1.le, hv.1.1.2.le⟩,
      projIcc_of_mem _ ⟨hw.1.1.1.le, hw.1.1.2.le⟩, projIcc_of_mem _ ⟨hv.1.2.1.le, hv.1.2.2.le⟩,
      projIcc_of_mem _ ⟨hw.1.2.1.le, hw.1.2.2.le⟩] at h
    exact Complex.ext (congrArg Subtype.val h.1) (congrArg Subtype.val h.2)
  have hin : ∀ {t : I}, ¬ (t = 0 ∨ t = 1) → 0 < (t : ℝ) ∧ (t : ℝ) < 1 := fun {t} h =>
    ⟨lt_of_le_of_ne t.2.1 fun e => h (.inl (Subtype.ext e.symm)),
      lt_of_le_of_ne t.2.2 fun e => h (.inr (Subtype.ext e))⟩
  have hEs : E ⟨s.1, s.2⟩ = q s := by simp [E, projIcc_val]
  have hsO : (⟨s.1, s.2⟩ : ℂ) ∈ O :=
    ⟨⟨hin fun h => ht (P.mem_colourSet.2 ((hs s).1.2 h)),
      hin fun h => hf (P.mem_colourSet.2 ((hs s).2.2 h))⟩, by rwa [mem_preimage, hEs]⟩
  filter_upwards [(Brouwer.isOpen_image_of_injOn hO hgc hgi).mem_nhds
    ⟨_, hsO, by simp only [g, hEs]⟩] with d ⟨w, hw, hwd⟩ Q hQ0 hQ1 hQ2
  have key : Q = φ (E w) := by
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i
    · exact hQ0.trans (congrArg Complex.re hwd).symm
    · exact hQ1.trans (congrArg Complex.im hwd).symm
    · exact hQ2.trans (h2 w hw).symm
  rw [key, φ.left_inv hw.2]
  exact mem_range_self _

/-- **A point of a rim off the plain discs is on the side of a square.** -/
theorem exists_square_rim (hN : IsTopologicalManifold 3 N) {f : P.Face} (hf : P.colour f = true)
    {x : N} (hxf : x ∈ P.face f) (hx : x ∉ P.colourSet false)
    (h2 : ∀ φ : OpenPartialHomeomorph N (EuclideanQuadrant 3),
      P.IsColourChart φ → x ∈ φ.source → (φ x).1 2 = 0) :
    ∃ q : I × I → N, IsEmbedding q ∧ range q ⊆ boundary 3 N ∧
      (∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
        ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) ∧
      (∀ t, q (0, t) ∈ P.face f) ∧ ∃ t, q (0, t) = x := by
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isColourChart x
  have h20 := h2 φ hφ hxφ
  have h00 : (φ x).1 0 = 0 := (hφ x hxφ true).1 (P.mem_colourSet.2 ⟨f, hf, hxf⟩)
  have h10 : 0 < (φ x).1 1 :=
    lt_of_le_of_ne ((φ x).2 1) fun h => hx ((hφ x hxφ false).2 h.symm)
  -- a segment of the third side leaves `x` for the inside of a square
  let γ : ℝ → EuclideanQuadrant 3 := fun t => ⟨!₂[|t|, (φ x).1 1, 0], fun i => by
    fin_cases i
    exacts [abs_nonneg _, h10.le, le_rfl]⟩
  have hγ : Continuous γ := by fun_prop
  have hγ0 : γ 0 = φ x := by
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i <;> simp [γ, h00, h20]
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (φ.open_target.preimage hγ) 0
    (show γ 0 ∈ φ.target from hγ0 ▸ φ.map_source hxφ)
  set γ' : ℝ → N := fun t => φ.symm (γ t)
  have hc : ContinuousOn γ' (ball 0 ε) :=
    φ.continuousOn_symm.comp hγ.continuousOn fun t ht => hsub ht
  have hx0 : γ' 0 = x := by rw [show γ' 0 = φ.symm (γ 0) from rfl, hγ0, φ.left_inv hxφ]
  have hsrc : ∀ t ∈ ball (0 : ℝ) ε, γ' t ∈ φ.source := fun t ht => φ.map_target (hsub ht)
  have hright : ∀ t ∈ ball (0 : ℝ) ε, φ (γ' t) = γ t := fun t ht => φ.right_inv (hsub ht)
  have hbd : ∀ t ∈ ball (0 : ℝ) ε, γ' t ∈ boundary 3 N := fun t ht =>
    (hN.mem_boundary_iff _).2 fun ⟨e, he⟩ =>
      exists_coord_eq_zero_of_not_interior φ e (hsrc t ht) he 2 (by simp [hright t ht, γ])
  set K := Ioo (0 : ℝ) ε
  have hK : K ⊆ ball (0 : ℝ) ε := fun t ht => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
  have hoff : ∀ t ∈ K, ∀ b, γ' t ∉ P.colourSet b := fun t ht b hb => by
    rw [hφ _ (hsrc t (hK ht)) b, hright t (hK ht)] at hb
    cases b <;> simp [γ, sideCoord, h10.ne', ht.1.ne'] at hb
  have hε2 : ε / 2 ∈ K := ⟨half_pos hε, half_lt_self hε⟩
  rcases P.exists_square (γ' (ε / 2)) (hbd _ (hK hε2))
      (fun g hg => hoff _ hε2 (P.colour g) (P.mem_colourSet.2 ⟨g, rfl, hg⟩)) with
    hdisj | ⟨q, hq, hb, ⟨s₀, hs₀⟩, hs⟩
  · have hIcc : IsPreconnected (γ' '' Icc 0 (ε / 2)) :=
      isPreconnected_Icc.image _ (hc.mono fun t ht => by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2])
    refine absurd hxf ((hdisj f).notMem_of_mem_left (hIcc.subset_connectedComponentIn
      ⟨ε / 2, ⟨(half_pos hε).le, le_rfl⟩, rfl⟩ ?_ ⟨0, ⟨le_rfl, (half_pos hε).le⟩, hx0⟩))
    rintro _ ⟨t, ht, rfl⟩
    exact hbd t (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2])
  -- the square holds the whole segment, hence its end
  have hqc : IsClosed (range q) := (isCompact_range hq.continuous).isClosed
  set A := {t ∈ K | γ' t ∈ range q}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun t ⟨htK, s, hst⟩ => by
    have hsφ : q s ∈ φ.source := hst ▸ hsrc t (hK htK)
    have he := eventually_mem_square P hφ hq hb hs hsφ (hst ▸ hoff t htK true)
      (hst ▸ hoff t htK false)
    rw [hst, hright t (hK htK)] at he
    filter_upwards [isOpen_Ioo.mem_nhds htK,
      (show ContinuousAt (fun t' : ℝ => (⟨(γ t').1 0, (γ t').1 1⟩ : ℂ)) t from
        (Complex.equivRealProdCLM.symm.continuous.comp
          (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp hγ)).prodMk
            ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp hγ)))).continuousAt)
        he] with t' ht' h'
    exact ⟨ht', h' (γ t') rfl rfl (by simp [γ])⟩
  have hKA : K ⊆ A := by
    refine isPreconnected_Ioo.subset_left_of_subset_union (u := A) (v := {t ∈ K | γ' t ∉ range q})
      hA ?_ (disjoint_left.2 fun t h h' => h'.2 h.2)
      (fun t ht => (em (γ' t ∈ range q)).imp (⟨ht, ·⟩) (⟨ht, ·⟩))
      ⟨ε / 2, hε2, hε2, s₀, hs₀⟩
    exact (hc.mono hK).isOpen_inter_preimage isOpen_Ioo hqc.isOpen_compl
  have hxq : γ' 0 ∈ range q := by
    have hcl : (0 : ℝ) ∈ closure K := by rw [closure_Ioo hε.ne]; exact ⟨le_rfl, hε.le⟩
    have h := ((hc 0 (mem_ball_self hε)).mono (hK)).mem_closure_image hcl
    exact hqc.closure_subset_iff.2 (image_subset_iff.2 fun t ht => (hKA ht).2) h
  obtain ⟨s, hsx⟩ := hx0 ▸ hxq
  obtain ⟨l, l', m, m', hl, hl', -, -, -, -, hL, hR, -, -⟩ := P.exists_square_faces hq hb hs
  rcases (hs s).1.1 ⟨f, hf, hsx ▸ hxf⟩ with h | h
  · obtain ⟨a, b⟩ := s
    subst h
    exact ⟨q, hq, hb, hs, fun t => P.face_injective (hl.trans hf.symm) (hsx ▸ hL b) hxf ▸ hL t,
      b, hsx⟩
  · obtain ⟨a, b⟩ := s
    subst h
    refine ⟨q ∘ Prod.map unitInterval.symm id,
      hq.comp (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl I)).isEmbedding,
      (range_comp_subset_range _ _).trans hb, fun s' => ?_, fun t => ?_, b, by simpa using hsx⟩
    · obtain ⟨h1, h2⟩ := hs (unitInterval.symm s'.1, s'.2)
      exact ⟨h1.trans (by simp [or_comm]), h2⟩
    · have : l' = f := P.face_injective (hl'.trans hf.symm) (hsx ▸ hR b) hxf
      simpa [← this] using hR t

omit [T2Space N] in
/-- Two disjoint closed sets on a circle do not cover it. -/
theorem exists_mem_range_notMem {r : Circle → N} (hr : IsEmbedding r) {K A : Set N}
    (hK : IsClosed K) (hA : IsClosed A) (hKA : Disjoint K A) (hKn : (range r ∩ K).Nonempty)
    (hAn : (range r ∩ A).Nonempty) : ∃ x ∈ range r, x ∉ K ∧ x ∉ A := by
  by_contra! h
  obtain ⟨x, -, hxK, hxA⟩ := isPreconnected_closed_iff.1 (isPreconnected_range hr.continuous)
    K A hK hA (fun x hx => (em (x ∈ K)).imp id (h x hx)) hKn hAn
  exact hKA.notMem_of_mem_left hxK hxA

/-- **Two squares with different plain sides at one shaded disc.** -/
theorem exists_two_squares (hN : IsTopologicalManifold 3 N) {f : P.Face}
    (hf : P.colour f = true) :
    ∃ q q' : I × I → N,
      (IsEmbedding q ∧ range q ⊆ boundary 3 N ∧
        ∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
          ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) ∧
      (IsEmbedding q' ∧ range q' ⊆ boundary 3 N ∧
        ∀ s, ((∃ f, P.colour f = true ∧ q' s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
          ((∃ f, P.colour f = false ∧ q' s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) ∧
      ∃ g g' k k', P.colour g = false ∧ P.colour g' = false ∧ P.colour k = false ∧
        P.colour k' = false ∧ q (0, 0) ∈ P.face g ∧ q (0, 1) ∈ P.face g' ∧
        q' (0, 0) ∈ P.face k ∧ q' (0, 1) ∈ P.face k' ∧ ({g, g'} : Set P.Face) ≠ {k, k'} := by
  have := P.finite_face
  obtain ⟨r, hr, hrf, hrim, hr2⟩ := P.exists_rim hf
  set T := {h | P.colour h = false ∧ (P.face f ∩ P.face h).Nonempty}
  obtain ⟨g₁, g₂, g₃, h12, h13, h23, hT⟩ := ncard_eq_three.1 (P.ncard_shaded f hf)
  replace hT : T = {g₁, g₂, g₃} := hT
  have hAr : ∀ {h}, P.colour h = false → P.face f ∩ P.face h ⊆ range r :=
    fun {h} hh x hx => hrim x hx.1 (Or.inl (P.mem_colourSet.2 ⟨h, hh, hx.2⟩))
  have hAc : ∀ h, IsClosed (P.face f ∩ P.face h) := fun h =>
    (P.isClosed_face f).inter (P.isClosed_face h)
  have hAd : ∀ {h h'}, P.colour h = false → P.colour h' = false → h ≠ h' →
      Disjoint (P.face f ∩ P.face h) (P.face f ∩ P.face h') := fun hh hh' hne =>
    (P.disjoint_face _ _ hne (hh.trans hh'.symm)).mono inter_subset_right inter_subset_right
  have hT1 : g₁ ∈ T := hT ▸ mem_insert _ _
  have hT2 : g₂ ∈ T := hT ▸ mem_insert_of_mem _ (mem_insert _ _)
  have hT3 : g₃ ∈ T := hT ▸ mem_insert_of_mem _ (mem_insert_of_mem _ rfl)
  obtain ⟨z₁, hz₁⟩ := hT1.2
  obtain ⟨z₃, hz₃⟩ := hT3.2
  obtain ⟨x, hxr, hxK, hx3⟩ := exists_mem_range_notMem hr ((hAc g₁).union (hAc g₂)) (hAc g₃)
    ((hAd hT1.1 hT3.1 h13).union_left (hAd hT2.1 hT3.1 h23)) ⟨z₁, hAr hT1.1 hz₁, Or.inl hz₁⟩
    ⟨z₃, hAr hT3.1 hz₃, hz₃⟩
  have hxp : x ∉ P.colourSet false := fun hc => by
    obtain ⟨h, hh, hxh⟩ := P.mem_colourSet.1 hc
    have hmem : h ∈ T := ⟨hh, x, hrf hxr, hxh⟩
    rw [hT] at hmem
    rcases hmem with rfl | rfl | rfl
    exacts [hxK (Or.inl ⟨hrf hxr, hxh⟩), hxK (Or.inr ⟨hrf hxr, hxh⟩), hx3 ⟨hrf hxr, hxh⟩]
  obtain ⟨q, hq, hb, hs, hL, t₀, ht₀⟩ :=
    P.exists_square_rim hN hf (hrf hxr) hxp (hr2 x hxr hxp)
  obtain ⟨-, -, g, g', -, -, hg, hg', -, hgg, -, -, hB, hT'⟩ := P.exists_square_faces hq hb hs
  -- the third arc
  obtain ⟨h, hhT, hhg, hhg'⟩ : ∃ h ∈ T, h ≠ g ∧ h ≠ g' := by
    by_contra! hc
    have h3 := ncard_le_ncard (show T ⊆ {g, g'} from fun h hh =>
      (em (h = g)).imp id (hc h hh)) (toFinite _)
    rw [P.ncard_shaded f hf] at h3
    exact absurd (h3.trans (ncard_insert_le g {g'})) (by simp)
  have hgT : g ∈ T := ⟨hg, _, hL 0, hB 0⟩
  have hg'T : g' ∈ T := ⟨hg', _, hL 1, hT' 0⟩
  set L := range fun t => q (0, t)
  have hLr : L ⊆ range r := range_subset_iff.2 fun t =>
    hrim _ (hL t) (Or.inr (P.side_mem_closure hq.continuous hb hs (Or.inl rfl) t))
  -- a plain point of the side is one of its ends
  have hends : ∀ {t : I} {h : P.Face}, P.colour h = false → q (0, t) ∈ P.face h →
      h = g ∨ h = g' := fun {t h} hh ht => by
    rcases (hs _).2.1 ⟨h, hh, ht⟩ with e | e <;> simp only at e <;> subst e
    exacts [Or.inl (P.face_injective (hh.trans hg.symm) ht (hB 0)),
      Or.inr (P.face_injective (hh.trans hg'.symm) ht (hT' 0))]
  set K := (P.face f ∩ P.face g ∪ L) ∪ P.face f ∩ P.face g'
  have hKd : Disjoint K (P.face f ∩ P.face h) := by
    refine ((hAd hg hhT.1 hhg.symm).union_left (disjoint_left.2 ?_)).union_left
      (hAd hg' hhT.1 hhg'.symm)
    rintro _ ⟨t, rfl⟩ ⟨-, ht⟩
    exact (hends hhT.1 ht).elim hhg hhg'
  have hKp : IsPreconnected K := by
    have harc : ∀ {h}, h ∈ T → IsPreconnected (P.face f ∩ P.face h) := fun {h} hh => by
      obtain ⟨α, hα, hαr⟩ := P.inter_arc f h (by simp [hf, hh.1]) hh.2
      exact hαr ▸ isPreconnected_range hα.continuous
    exact IsPreconnected.union (q (0, 1)) (Or.inr ⟨1, rfl⟩) ⟨hL 1, hT' 0⟩
      ((harc hgT).union (q (0, 0)) ⟨hL 0, hB 0⟩ ⟨0, rfl⟩
        (isPreconnected_range (hq.continuous.comp (by fun_prop)))) (harc hg'T)
  have hKr : K ⊆ range r := union_subset (union_subset (hAr hg) hLr) (hAr hg')
  obtain ⟨z, hz⟩ := hhT.2
  obtain ⟨x', hx'r, hx'K, hx'h⟩ := exists_mem_range_notMem hr
    (((hAc g).union (isCompact_range (hq.continuous.comp (by fun_prop))).isClosed).union (hAc g'))
    (hAc h) hKd ⟨q (0, 0), hKr (Or.inl (Or.inl ⟨hL 0, hB 0⟩)), Or.inl (Or.inl ⟨hL 0, hB 0⟩)⟩
    ⟨z, hAr hhT.1 hz, hz⟩
  have hx'p : x' ∉ P.colourSet false := fun hc => by
    obtain ⟨k, hk, hxk⟩ := P.mem_colourSet.1 hc
    have h4 : ({g, g', h} : Set P.Face).ncard = 3 :=
      ncard_eq_three.2 ⟨g, g', h, hgg, hhg.symm, hhg'.symm, rfl⟩
    have h5 : ({g, g', h} : Set P.Face) = T := eq_of_subset_of_ncard_le
      (by simp [insert_subset_iff, hgT, hg'T, hhT]) (by rw [h4, P.ncard_shaded f hf]) (toFinite _)
    have hmem : k ∈ T := ⟨hk, x', hrf hx'r, hxk⟩
    rw [← h5] at hmem
    rcases hmem with rfl | rfl | rfl
    exacts [hx'K (Or.inl (Or.inl ⟨hrf hx'r, hxk⟩)), hx'K (Or.inr ⟨hrf hx'r, hxk⟩),
      hx'h ⟨hrf hx'r, hxk⟩]
  obtain ⟨q', hq', hb', hs', hL', t', ht'⟩ :=
    P.exists_square_rim hN hf (hrf hx'r) hx'p (hr2 x' hx'r hx'p)
  obtain ⟨-, -, k, k', -, -, hk, hk', -, hkk, -, -, hB', hT''⟩ :=
    P.exists_square_faces hq' hb' hs'
  refine ⟨q, q', ⟨hq, hb, hs⟩, ⟨hq', hb', hs'⟩, g, g', k, k', hg, hg', hk, hk', hB 0, hT' 0,
    hB' 0, hT'' 0, fun he => ?_⟩
  -- a second side with the same plain discs closes up the rim
  set L' := range fun t => q' (0, t)
  have hend : ∀ {i : P.Face}, i = k ∨ i = k' → ∀ {y}, y ∈ P.face f ∩ P.face i → y ∈ K := by
    intro i hi y hy
    have : i ∈ ({g, g'} : Set P.Face) := he ▸ hi
    rcases this with rfl | rfl
    exacts [Or.inl (Or.inl hy), Or.inr hy]
  have hinj : IsEmbedding fun t => q' (0, t) := hq'.comp (isEmbedding_prodMkRight 0)
  by_cases hc : IsPreconnected (L' ∩ K)
  · have h0 : IsPreconnected ((fun t => q' (0, t)) ⁻¹' K) := by
      rw [← hinj.isInducing.isPreconnected_image, image_preimage_eq_inter_range, inter_comm]
      exact hc
    have h1 := h0.ordConnected.out (show (0 : I) ∈ _ from hend (Or.inl rfl) ⟨hL' 0, hB' 0⟩)
      (show (1 : I) ∈ _ from hend (Or.inr rfl) ⟨hL' 1, hT'' 0⟩)
      (show t' ∈ Icc 0 1 from ⟨t'.2.1, t'.2.2⟩)
    rw [mem_preimage, ht'] at h1
    exact hx'K h1
  · rcases subset_union_of_not_isPreconnected_inter hr
        (isPreconnected_range hinj.continuous) hKp (range_subset_iff.2 fun t =>
          hrim _ (hL' t) (Or.inr (P.side_mem_closure hq'.continuous hb' hs' (Or.inl rfl) t)))
        hKr hc (hAr hhT.1 hz) with ⟨t, htz⟩ | hzK
    · have htz : q' (0, t) = z := htz
      have hmem : h ∈ ({k, k'} : Set P.Face) := by
        rcases (hs' _).2.1 ⟨h, hhT.1, htz ▸ hz.2⟩ with e | e <;> simp only at e <;> subst e
        exacts [Or.inl (P.face_injective (hhT.1.trans hk.symm) hz.2 (htz ▸ hB' 0)),
          Or.inr (P.face_injective (hhT.1.trans hk'.symm) hz.2 (htz ▸ hT'' 0))]
      rw [← he] at hmem
      exact hmem.elim hhg hhg'
    · exact hKd.notMem_of_mem_left hzK hz

/-- A square of the pattern lifts through every point over it to a square of the lifted graph. -/
theorem exists_isMedialSquare_of_square (hp : IsCoveringMap p) (hps : Function.Surjective p)
    {q : I × I → N} (hq : IsEmbedding q) (hb : range q ⊆ boundary 3 N)
    (hs : ∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
      ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1))
    {g g' : P.Face} (hg : P.colour g = false) (hg' : P.colour g' = false)
    (h0 : q (0, 0) ∈ P.face g) (h1 : q (0, 1) ∈ P.face g') :
    ∃ a c v v', IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v' ∧
      a.1.1 = g ∧ c.1.1 = g' := by
  obtain ⟨w, hw⟩ := hps (q (0, 0))
  obtain ⟨Q, hQ, -⟩ := exists_lift_square hp hq.continuous
    (show p w ∈ range q from ⟨(0, 0), hw.symm⟩)
  subst hQ
  obtain ⟨v, v', a, c, hv, hv', ha, hc, hvv, hac, hva, hvc, hv'a, hv'c, -, -, haQ, hcQ⟩ :=
    P.exists_lifted_square_faces Q.continuous hq hb hs
  exact ⟨a, c, v, v', ⟨hac, hvv, ha, hc, hv, hv', hva.symm, hv'a.symm, hvc.symm, hv'c.symm⟩,
    P.face_injective (ha.trans hg.symm) (a.mem_face (haQ 0)) h0,
    P.face_injective (hc.trans hg'.symm) (c.mem_face (hcQ 0)) h1⟩

/-- **The graph of lifted discs has two different squares.** -/
theorem exists_two_isMedialSquare (hN : IsTopologicalManifold 3 N) (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∃ f, P.colour f = true) :
    ∃ a c v v' a' c' w w' : P.LiftedFace p,
      IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v' ∧
      IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a' c' w w' ∧
      ({a, c, v, v'} : Set (P.LiftedFace p)) ≠ {a', c', w, w'} := by
  obtain ⟨f, hf⟩ := hcol
  obtain ⟨q, q', ⟨hq, hb, hs⟩, ⟨hq', hb', hs'⟩, g, g', k, k', hg, hg', hk, hk', h0, h1, h0', h1',
    hne⟩ := P.exists_two_squares hN hf
  obtain ⟨a, c, v, v', hsq, rfl, rfl⟩ :=
    P.exists_isMedialSquare_of_square hp hps hq hb hs hg hg' h0 h1
  obtain ⟨a', c', w, w', hsq', rfl, rfl⟩ :=
    P.exists_isMedialSquare_of_square hp hps hq' hb' hs' hk hk' h0' h1'
  refine ⟨a, c, v, v', a', c', w, w', hsq, hsq', fun he => hne ?_⟩
  have key : ∀ {a c v v' : P.LiftedFace p},
      IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v' →
      {u ∈ ({a, c, v, v'} : Set (P.LiftedFace p)) | LiftedFace.colour P u = false} = {a, c} := by
    intro a c v v' h
    ext u
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hu⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd (h.shaded_left.symm.trans hu) (by decide),
        absurd (h.shaded_right.symm.trans hu) (by decide)]
    · rintro (rfl | rfl)
      exacts [⟨Or.inl rfl, h.plain_left⟩, ⟨Or.inr (Or.inl rfl), h.plain_right⟩]
  have hpair : ({a, c} : Set (P.LiftedFace p)) = {a', c'} := by rw [← key hsq, he, key hsq']
  have := congrArg (image fun u : P.LiftedFace p => u.1.1) hpair
  simpa [image_insert_eq] using this

omit [T2Space N] in
/-- A connected piece over a disc that touches a lift of the disc lies in that lift. -/
theorem mem_of_side {u : P.LiftedFace p} {Q : C(I × I, W)} {γ : I → I × I} (hγ : Continuous γ)
    (hside : ∀ t, p (Q (γ t)) ∈ P.face u.1.1) {t₀ : I} (h₀ : Q (γ t₀) ∈ u.1.2) (t : I) :
    Q (γ t) ∈ u.1.2 := by
  rw [u.eq_connectedComponentIn h₀]
  exact (isPreconnected_range (Q.continuous.comp hγ)).subset_connectedComponentIn ⟨t₀, rfl⟩
    (range_subset_iff.2 hside) (mem_range_self t)

omit [T2Space N] in
/-- A point of a lift over the arc to an adjacent lift lies in that lift. -/
theorem mem_of_adj (hp : IsCoveringMap p) {u v : P.LiftedFace p} (h : (P.faceGraph p).Adj u v)
    {w : W} (hw : w ∈ u.1.2) (hwv : p w ∈ P.face v.1.1) : w ∈ v.1.2 := by
  obtain ⟨β, -, hβ, -, hpβ⟩ := LiftedFace.exists_arc hp h
  obtain ⟨x, hx⟩ : p w ∈ range (p ∘ β) := hpβ.symm ▸ ⟨u.mem_face hw, hwv⟩
  have hm : β x ∈ u.1.2 ∩ v.1.2 := hβ ▸ mem_range_self x
  rw [(u.bijOn hp).injOn hw hm.1 hx.symm]
  exact hm.2

omit [T2Space N] in
/-- **A square of the graph of lifted discs is the lift of a square of the pattern.** -/
theorem exists_square_of_isMedialSquare (hp : IsCoveringMap p) {a c v v' : P.LiftedFace p}
    (h : IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v') :
    ∃ Q : C(I × I, W), IsEmbedding (p ∘ Q) ∧ range (p ∘ Q) ⊆ boundary 3 N ∧
      (∀ s, ((∃ f, P.colour f = true ∧ p (Q s) ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
        ((∃ f, P.colour f = false ∧ p (Q s) ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) ∧
      (∀ t, Q (t, 0) ∈ a.1.2) ∧ (∀ t, Q (t, 1) ∈ c.1.2) ∧
      (∀ t, Q (0, t) ∈ v.1.2) ∧ ∀ t, Q (1, t) ∈ v'.1.2 := by
  have hmeet : ∀ {x y : P.LiftedFace p}, (P.faceGraph p).Adj x y →
      (P.face y.1.1 ∩ P.face x.1.1).Nonempty := fun {x y} hxy => by
    obtain ⟨w, hx, hy⟩ := hxy.2
    exact ⟨p w, y.mem_face hy, x.mem_face hx⟩
  obtain ⟨q, hq, hb, hs, hL, hR, hB, hT⟩ := P.exists_square_of_quad v.1.1 v'.1.1 a.1.1 c.1.1
    (fun e => h.shaded_ne ((LiftedFace.bijOn_neighbours hp a).injOn h.adj_left_left
      h.adj_left_right e))
    (fun e => h.plain_ne ((LiftedFace.bijOn_neighbours hp v).injOn h.adj_left_left.symm
      h.adj_right_left.symm e))
    h.shaded_left h.shaded_right h.plain_left h.plain_right (hmeet h.adj_left_left)
    (hmeet h.adj_right_left) (hmeet h.adj_left_right) (hmeet h.adj_right_right)
  -- start at the corner of the first two
  obtain ⟨w, hw, hwq⟩ := (v.bijOn hp).surjOn (hL 0)
  obtain ⟨Q, hQ, s, hsw⟩ := exists_lift_square hp hq.continuous
    (show p w ∈ range q from ⟨(0, 0), hwq.symm⟩)
  have hpQ : ∀ s, p (Q s) = q s := congrFun hQ
  have hs0 : s = (0, 0) := hq.injective (by rw [← hpQ, hsw, hwq])
  subst hs0
  have hv0 : Q (0, 0) ∈ v.1.2 := hsw ▸ hw
  have hv : ∀ t, Q (0, t) ∈ v.1.2 := P.mem_of_side (γ := fun t => (0, t)) (by fun_prop)
    (fun t => (hpQ _).symm ▸ hL t) (t₀ := 0) hv0
  have ha : ∀ t, Q (t, 0) ∈ a.1.2 := P.mem_of_side (γ := fun t => (t, 0)) (by fun_prop)
    (fun t => (hpQ _).symm ▸ hB t) (t₀ := 0)
    (P.mem_of_adj hp h.adj_left_left.symm hv0 ((hpQ _).symm ▸ hB 0))
  have hc : ∀ t, Q (t, 1) ∈ c.1.2 := P.mem_of_side (γ := fun t => (t, 1)) (by fun_prop)
    (fun t => (hpQ _).symm ▸ hT t) (t₀ := 0)
    (P.mem_of_adj hp h.adj_right_left.symm (hv 1) ((hpQ _).symm ▸ hT 0))
  have hv' : ∀ t, Q (1, t) ∈ v'.1.2 := P.mem_of_side (γ := fun t => (1, t)) (by fun_prop)
    (fun t => (hpQ _).symm ▸ hR t) (t₀ := 0)
    (P.mem_of_adj hp h.adj_left_right (ha 1) ((hpQ _).symm ▸ hR 0))
  exact ⟨Q, hQ ▸ hq, hQ ▸ hb, fun s => hpQ s ▸ hs s, ha, hc, hv, hv'⟩

end Manifold3.ColourPattern

end
