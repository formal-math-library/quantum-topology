/-
The open part of the boundary along which a chamber is attached.
-/
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Basic
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Lemmas.TopManifold.DiscWithOpenArc

/-!
# Where a chamber is attached

A chamber meets those before it along some of its lifted discs, which are pairwise adjacent.  The
points of these discs that lie over no other disc and not over the rest are an open part of the
boundary.  In a colour chart the points of a disc off the other colour and off the rest are those
inside the disc, and the points of an arc off the rest are those inside the arc, by invariance
of domain.  So one disc gives an open disc, and two give two open discs joined along an open arc,
again a plane.

## Main definitions

* `Manifold3.ColourPattern.attachSet`: the open part of the boundary.

## Main results

* `Manifold3.ColourPattern.exists_lifted_colourChart`: colour charts of the covering space;
* `Manifold3.ColourPattern.exists_isOpen_inter_boundary_eq_attachSet`: it is open in the boundary;
* `Manifold3.ColourPattern.nonempty_homeomorph_attachSet_singleton`,
  `Manifold3.ColourPattern.nonempty_homeomorph_attachSet_pair`: it is a plane.
-/

noncomputable section

open Set Topology TopManifold Metric CoxeterExtension
open scoped unitInterval

namespace Manifold3.ColourPattern

/-- **Inside and outside of a piece of a coordinate plane.**  An embedded closed set of a
parameter space that makes up, near one of its points, the points of a chart with some coordinates
zero has that parameter inside exactly when the other coordinates are positive there. -/
theorem mem_interior_iff_coord_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Type*} [TopologicalSpace N] {S : Set E} {e : S → N}
    (he : IsEmbedding e) (φ : OpenPartialHomeomorph N (EuclideanQuadrant 3)) {s : Set (Fin 3)}
    {P : EuclideanSpace ℝ (Fin 3) → E} {J : E → EuclideanSpace ℝ (Fin 3)}
    (hP : Continuous P) (hJ : Continuous J) (hPJ : ∀ c, P (J c) = c)
    (hJ0 : ∀ c, ∀ i ∈ s, J c i = 0) (hJP : ∀ v, (∀ i ∈ s, v i = 0) → J (P v) = v)
    (he0 : ∀ w, e w ∈ φ.source → ∀ i ∈ s, (φ (e w)).1 i = 0) {z : S} (hz : e z ∈ φ.source)
    {U : Set N} (hU : IsOpen U) (hzU : e z ∈ U)
    (hUe : ∀ y ∈ U ∩ φ.source, (∀ i ∈ s, (φ y).1 i = 0) → y ∈ range e) :
    z.1 ∈ interior S ↔ ∀ i ∉ s, 0 < (φ (e z)).1 i := by
  classical
  constructor
  · intro hzS i hi
    let g : E → N := fun c => if h : c ∈ S then e ⟨c, h⟩ else e z
    have hgS : ∀ w : S, g w = e w := fun w => dif_pos w.2
    have hg : ContinuousOn g (interior S) := (continuousOn_iff_continuous_domRestrict.2
      (show Continuous (S.domRestrict g) from
        he.continuous.congr fun w => (hgS w).symm)).mono interior_subset
    set O := interior S ∩ g ⁻¹' φ.source
    have hO : IsOpen O := hg.isOpen_inter_preimage isOpen_interior φ.open_source
    have hOe : ∀ c ∈ O, ∃ w : S, w.1 = c ∧ g c = e w := fun c hc =>
      ⟨⟨c, interior_subset hc.1⟩, rfl, dif_pos _⟩
    have hv : ∀ c ∈ O, J (P (φ (g c)).1) = (φ (g c)).1 := fun c hc => by
      obtain ⟨w, -, hw⟩ := hOe c hc
      exact hJP _ fun j hj => by rw [hw]; exact he0 w (hw ▸ hc.2) j hj
    have hinj : InjOn (fun c => P (φ (g c)).1) O := fun c hc d hd hcd => by
      obtain ⟨w, rfl, hw⟩ := hOe c hc
      obtain ⟨w', rfl, hw'⟩ := hOe d hd
      have h1 : φ (g w.1) = φ (g w'.1) :=
        Subtype.ext ((hv _ hc).symm.trans ((congrArg J hcd).trans (hv _ hd)))
      rw [hw, hw'] at h1
      rw [he.injective (φ.injOn (hw ▸ hc.2) (hw' ▸ hd.2) h1)]
    have hopen := Brouwer.isOpen_image_of_injOn hO (hP.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn
        (φ.continuousOn.comp (hg.mono inter_subset_left) fun c hc => hc.2))) hinj
    have hzO : z.1 ∈ O := ⟨hzS, by rw [mem_preimage, hgS]; exact hz⟩
    by_contra hle
    have hzero : (φ (e z)).1 i = 0 := le_antisymm (not_lt.1 hle) ((φ (e z)).2 i)
    -- go a little below zero in that coordinate
    set v := (φ (e z)).1
    let γ : ℝ → E := fun ε => P (v + EuclideanSpace.single i (-ε))
    have hγ : Continuous γ := hP.comp (continuous_const.add
      ((PiLp.continuous_toLp 2 _).comp ((continuous_single i).comp continuous_neg)))
    have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), γ ε ∈ (fun c => P (φ (g c)).1) '' O :=
      ((hγ.tendsto 0).eventually_mem (hopen.mem_nhds ⟨z.1, hzO, by
        show P (φ (g z.1)).1 = P (v + _)
        rw [hgS, show EuclideanSpace.single i (-(0 : ℝ)) = 0 by ext j; simp,
          add_zero]⟩)).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, ⟨c, hc, hcε⟩, hε⟩ := (hmem.and self_mem_nhdsWithin).exists
    have : J (γ ε) = v + EuclideanSpace.single i (-ε) := hJP _ fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [v, he0 z hz j hj, hji]
    have hneg : (J (γ ε)) i = -ε := by rw [this]; simp [v, hzero]
    rw [← show P (φ (g c)).1 = γ ε from hcε, hv c hc] at hneg
    have : (0 : ℝ) < ε := hε
    linarith [(φ (g c)).2 i]
  · intro hpos
    let pt : E → EuclideanQuadrant 3 := fun c =>
      ⟨WithLp.toLp 2 fun i => max 0 (J c i), fun i => le_max_left 0 (J c i)⟩
    have hptc : Continuous pt := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      continuous_const.max ((PiLp.continuous_apply 2 _ i).comp hJ))).subtype_mk _
    set c₀ := P (φ (e z)).1
    have hv₀ : J c₀ = (φ (e z)).1 := hJP _ (he0 z hz)
    set Q : Set E := ⋂ i, {c | i ∉ s → 0 < J c i}
    have hQ : IsOpen Q := isOpen_iInter_of_finite fun i => by
      by_cases hi : i ∈ s
      · simp [hi]
      · simpa [hi] using isOpen_lt continuous_const
          ((PiLp.continuous_apply 2 (fun _ => ℝ) i).comp hJ)
    set O := (Q ∩ pt ⁻¹' φ.target) ∩ (fun c => φ.symm (pt c)) ⁻¹' U
    have hcont : ContinuousOn (fun c => φ.symm (pt c)) (Q ∩ pt ⁻¹' φ.target) :=
      φ.continuousOn_symm.comp hptc.continuousOn fun c hc => hc.2
    have hO : IsOpen O :=
      hcont.isOpen_inter_preimage (hQ.inter (φ.open_target.preimage hptc)) hU
    have hpt : ∀ c ∈ Q, (pt c).1 = J c := fun c hc => by
      ext i
      refine max_eq_right ?_
      by_cases hi : i ∈ s
      · exact (hJ0 c i hi).ge
      · exact (mem_iInter.1 hc i hi).le
    have hrange : ∀ c ∈ O, φ.symm (pt c) ∈ range e := fun c hc =>
      hUe _ ⟨hc.2, φ.map_target hc.1.2⟩ fun i hi => by
        rw [φ.right_inv hc.1.2, hpt c hc.1.1, hJ0 c i hi]
    let τ : E → E := fun c =>
      if h : φ.symm (pt c) ∈ range e then (he.toHomeomorph.symm ⟨_, h⟩).1 else 0
    have hτ : ∀ c ∈ O, ∃ w : S, w.1 = τ c ∧ e w = φ.symm (pt c) := fun c hc =>
      ⟨he.toHomeomorph.symm ⟨_, hrange c hc⟩, (dif_pos (hrange c hc) : τ c = _).symm,
        congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨_, hrange c hc⟩)⟩
    have hτc : ContinuousOn τ O := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun c : O => φ.symm (pt c) :=
        continuousOn_iff_continuous_domRestrict.1 (hcont.mono inter_subset_left)
      refine (continuous_subtype_val.comp (he.toHomeomorph.symm.continuous.comp
        (h1.subtype_mk fun c => hrange c c.2))).congr fun c => ?_
      exact (dif_pos (hrange c c.2) : τ c.1 = _).symm
    have hinj : InjOn τ O := fun c hc d hd hcd => by
      obtain ⟨w, hw, hwe⟩ := hτ c hc
      obtain ⟨w', hw', hwe'⟩ := hτ d hd
      obtain rfl : w = w' := Subtype.ext (hw.trans (hcd.trans hw'.symm))
      have h1 : pt c = pt d := φ.symm.injOn hc.1.2 hd.1.2 (hwe.symm.trans hwe')
      rw [← hPJ c, ← hPJ d, ← hpt c hc.1.1, ← hpt d hd.1.1, h1]
    have hc₀Q : c₀ ∈ Q := mem_iInter.2 fun i hi => by
      show 0 < J c₀ i
      rw [hv₀]; exact hpos i hi
    have hpt₀ : pt c₀ = φ (e z) := Subtype.ext ((hpt _ hc₀Q).trans hv₀)
    have hc₀ : c₀ ∈ O := by
      refine ⟨⟨hc₀Q, ?_⟩, ?_⟩
      · rw [mem_preimage, hpt₀]; exact φ.map_source hz
      · rw [mem_preimage, hpt₀, φ.left_inv hz]; exact hzU
    refine interior_maximal (s := S) ?_ (Brouwer.isOpen_image_of_injOn hO hτc hinj)
      ⟨c₀, hc₀, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨w, hw, -⟩ := hτ c hc
      exact hw ▸ w.2
    · obtain ⟨w, hw, hwe⟩ := hτ c₀ hc₀
      rw [hpt₀, φ.left_inv hz] at hwe
      rw [← hw, he.injective hwe]

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] {P : ColourPattern N} {p : W → N}

/-- A point of a disc is inside it exactly when it is off the other colour and off the rest. -/
theorem norm_lt_one_iff [T2Space N] (hN : IsTopologicalManifold 3 N) {f : P.Face} {b : Bool}
    (hb : P.colour f = b) {e : closedBall (0 : ℂ) 1 → N} (he : IsEmbedding e)
    (hef : range e = P.face f) (z : closedBall (0 : ℂ) 1) :
    ‖z.1‖ < 1 ↔ e z ∉ P.colourSet (!b) ∧ e z ∉ P.rest := by
  have := P.finite_face
  obtain ⟨φ, hφ, hz⟩ := P.exists_isColourChart (e z)
  have hzf : e z ∈ P.face f := hef ▸ mem_range_self z
  have hzb : ∀ w, e w ∈ φ.source → (φ (e w)).1 (sideCoord b) = 0 := fun w hw =>
    (hφ _ hw b).1 (P.mem_colourSet.2 ⟨f, hb, hef ▸ mem_range_self w⟩)
  have h := mem_interior_iff_coord_pos he φ (s := {sideCoord b})
    (P := fun v => (⟨v (sideCoord (!b)), v 2⟩ : ℂ))
    (J := fun c => WithLp.toLp 2 fun i =>
      if i = sideCoord b then 0 else if i = 2 then c.im else c.re)
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 (fun _ => ℝ) _).prodMk (PiLp.continuous_apply 2 (fun _ => ℝ) 2)))
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by split_ifs <;> fun_prop))
    (fun c => by cases b <;> apply Complex.ext <;> simp [sideCoord])
    (fun c i hi => by simp [mem_singleton_iff.1 hi])
    (fun v hv => by
      have := hv _ rfl
      ext i
      cases b <;> fin_cases i <;> simp_all [sideCoord])
    (fun w hw i hi => mem_singleton_iff.1 hi ▸ hzb w hw) hz
    (U := (⋃ g ∈ {g | g ≠ f ∧ P.colour g = b}, P.face g)ᶜ)
    ((toFinite _).isClosed_biUnion fun g _ => P.isClosed_face g).isOpen_compl
    (fun hm => by
      obtain ⟨g, ⟨hgf, hgb⟩, hzg⟩ := mem_iUnion₂.1 hm
      exact hgf (P.face_injective (hgb.trans hb.symm) hzg hzf))
    (fun y ⟨hy, hys⟩ h0 => by
      obtain ⟨g, hg, hyg⟩ := P.mem_colourSet.1 ((hφ y hys b).2 (h0 _ rfl))
      rw [hef, show f = g from by_contra fun hne =>
        hy (mem_biUnion (show g ∈ {g | g ≠ f ∧ P.colour g = b} from ⟨Ne.symm hne, hg⟩) hyg)]
      exact hyg)
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h
  have hne : ∀ i, (0 < (φ (e z)).1 i) ↔ (φ (e z)).1 i ≠ 0 := fun i =>
    ⟨fun h => h.ne', fun h => lt_of_le_of_ne ((φ (e z)).2 i) (Ne.symm h)⟩
  rw [h, hφ _ hz, mem_rest_iff hφ hN hz]
  simp only [mem_singleton_iff, hne]
  cases b <;> simp [Fin.forall_fin_succ, sideCoord, zero_ne_one]

/-- A point of the arc between two discs is inside it exactly when it is off the rest. -/
theorem mem_Ioo_iff_notMem_rest [T2Space N] (hN : IsTopologicalManifold 3 N) {f g : P.Face}
    (hfg : P.colour f ≠ P.colour g) {α : I → N} (hα : IsEmbedding α)
    (hαr : range α = P.face f ∩ P.face g) (t : I) : t ∈ Ioo 0 1 ↔ α t ∉ P.rest := by
  have := P.finite_face
  obtain ⟨φ, hφ, ht⟩ := P.exists_isColourChart (α t)
  have hmem : ∀ u, α u ∈ P.face f ∧ α u ∈ P.face g := fun u =>
    hαr.subset (mem_range_self u)
  have hcol : ∀ b, P.colour f = b ∨ P.colour g = b := by
    revert hfg; cases P.colour f <;> cases P.colour g <;> simp
  have hzero : ∀ u, α u ∈ φ.source → ∀ i ∈ ({0, 1} : Set (Fin 3)), (φ (α u)).1 i = 0 := by
    intro u hu i hi
    obtain ⟨b, rfl⟩ : ∃ b, sideCoord b = i := by
      rcases hi with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    refine (hφ _ hu b).1 (P.mem_colourSet.2 ?_)
    rcases hcol b with h | h
    exacts [⟨f, h, (hmem u).1⟩, ⟨g, h, (hmem u).2⟩]
  have h := mem_interior_iff_coord_pos (S := Icc (0 : ℝ) 1) hα φ (s := {0, 1})
    (P := fun v => v 2) (J := fun c => WithLp.toLp 2 fun i => if i = 2 then c else 0)
    (PiLp.continuous_apply 2 (fun _ => ℝ) 2)
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by split_ifs <;> fun_prop))
    (fun c => by simp)
    (fun c i hi => by rcases hi with rfl | rfl <;> simp)
    (fun v hv => by
      have h0 := hv 0 (by simp)
      have h1 := hv 1 (by simp)
      ext i
      fin_cases i <;> simp_all)
    hzero ht
    (U := (⋃ k ∈ {k | k ≠ f ∧ k ≠ g}, P.face k)ᶜ)
    ((toFinite _).isClosed_biUnion fun k _ => P.isClosed_face k).isOpen_compl
    (fun hm => by
      obtain ⟨k, ⟨hkf, hkg⟩, htk⟩ := mem_iUnion₂.1 hm
      rcases hcol (P.colour k) with h | h
      exacts [hkf (P.face_injective h.symm htk (hmem t).1),
        hkg (P.face_injective h.symm htk (hmem t).2)])
    (fun y ⟨hy, hys⟩ h0 => by
      have hy' : ∀ k, y ∈ P.face k → k = f ∨ k = g := fun k hk => by_contra fun hc =>
        hy (mem_biUnion (show k ∈ {k | k ≠ f ∧ k ≠ g} from not_or.1 hc) hk)
      have hyb : ∀ b, ∃ k, P.colour k = b ∧ y ∈ P.face k := fun b =>
        P.mem_colourSet.1 ((hφ y hys b).2 (h0 _ (by cases b <;> simp [sideCoord])))
      obtain ⟨k, hk, hyk⟩ := hyb (P.colour f)
      obtain ⟨l, hl, hyl⟩ := hyb (P.colour g)
      rw [hαr]
      refine ⟨(hy' k hyk).elim (fun e => e ▸ hyk) fun e => absurd (e ▸ hk).symm hfg,
        (hy' l hyl).elim (fun e => absurd (e ▸ hl) hfg) fun e => e ▸ hyl⟩)
  rw [interior_Icc] at h
  rw [mem_rest_iff hφ hN ht]
  refine (show t ∈ Ioo 0 1 ↔ (t : ℝ) ∈ Ioo (0 : ℝ) 1 from Iff.rfl).trans (h.trans ?_)
  refine ⟨fun h => (h 2 (by decide)).ne', fun h i hi => ?_⟩
  obtain rfl : i = 2 := by fin_cases i <;> simp_all
  exact lt_of_le_of_ne ((φ (α t)).2 2) (Ne.symm h)

variable (P p)

/-- The points of some lifted discs that lie off the other lifted discs and off the rest. -/
def attachSet (T : Set (P.LiftedFace p)) : Set W :=
  {w | p w ∉ P.rest ∧ (mirrorsAt (P.mirrors p) w).Nonempty ∧ mirrorsAt (P.mirrors p) w ⊆ T}

variable {P p}

/-- **Colour charts of the covering space**: the mirrors through a point are told by the side
coordinates, and the rest by the third one. -/
theorem exists_lifted_colourChart (hN : IsTopologicalManifold 3 N) (hp : IsCoveringMap p)
    (w : W) : ∃ (φ : OpenPartialHomeomorph N (EuclideanQuadrant 3))
      (ψ : OpenPartialHomeomorph W (EuclideanQuadrant 3)), P.IsColourChart φ ∧ w ∈ ψ.source ∧
      ∀ y ∈ ψ.source, p y ∈ φ.source ∧ ψ y = φ (p y) ∧
        (∀ b, (∃ u ∈ mirrorsAt (P.mirrors p) y, LiftedFace.colour P u = b) ↔
          (ψ y).1 (sideCoord b) = 0) ∧ (p y ∈ P.rest ↔ (ψ y).1 2 = 0) := by
  obtain ⟨φ, hφ, hwφ⟩ := P.exists_isColourChart (p w)
  obtain ⟨e, hwe, heq⟩ := hp.isLocalHomeomorph w
  refine ⟨φ, e.trans φ, hφ, ⟨hwe, show e w ∈ φ.source from (congrFun heq w) ▸ hwφ⟩,
    fun y hy => ?_⟩
  have hy' : p y ∈ φ.source := (congrFun heq y).symm ▸ hy.2
  have hψ : e.trans φ y = φ (p y) := congrArg φ (congrFun heq y).symm
  refine ⟨hy', hψ, fun b => ?_, hψ ▸ mem_rest_iff hφ hN hy'⟩
  rw [hψ]
  refine Iff.trans ?_ (hφ _ hy' b)
  rw [P.mem_colourSet]
  constructor
  · rintro ⟨u, hu, hub⟩
    exact ⟨u.1.1, hub, u.mem_face hu⟩
  · rintro ⟨f, hf, hyf⟩
    exact ⟨P.liftedFace f y hyf, P.mem_liftedFace hyf, hf⟩

/-- The attaching part lies in the boundary. -/
theorem attachSet_subset_boundary (hp : IsCoveringMap p) (T : Set (P.LiftedFace p)) :
    attachSet P p T ⊆ boundary 3 W := by
  rintro w ⟨-, ⟨u, hu⟩, -⟩
  exact (mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph w).1
    (P.face_subset _ (u.mem_face hu))

/-- **The attaching part is open in the boundary.** -/
theorem exists_isOpen_inter_boundary_eq_attachSet [T2Space N] [T2Space W] (hp : IsCoveringMap p)
    (T : Set (P.LiftedFace p)) : ∃ O, IsOpen O ∧ O ∩ boundary 3 W = attachSet P p T := by
  have hloc : LocallyFinite fun u : ↥Tᶜ => P.mirrors p u.1 :=
    (P.locallyFinite_liftedFace hp).comp_injective Subtype.val_injective
  refine ⟨(p ⁻¹' P.rest)ᶜ ∩ (⋃ u : ↥Tᶜ, P.mirrors p u.1)ᶜ,
    (isClosed_closure.preimage hp.continuous).isOpen_compl.inter
      (hloc.isClosed_iUnion fun u => isClosed_mirrors hp u.1).isOpen_compl, ?_⟩
  refine Subset.antisymm (fun w ⟨⟨hr, hu⟩, hb⟩ => ⟨hr, ?_, fun u hu' => ?_⟩)
    fun w hw => ⟨⟨hw.1, ?_⟩, attachSet_subset_boundary hp T hw⟩
  · by_contra hne
    have hoff : ∀ b, p w ∉ P.colourSet b := fun b hc => by
      obtain ⟨f, -, hf⟩ := P.mem_colourSet.1 hc
      exact hne ⟨P.liftedFace f w hf, P.mem_liftedFace hf⟩
    exact hr (subset_closure ⟨(mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph w).2 hb,
      fun h => h.elim (hoff _) (hoff _)⟩)
  · exact by_contra fun h => hu (mem_iUnion.2 ⟨⟨u, h⟩, hu'⟩)
  · exact fun h => by
      obtain ⟨u, hu⟩ := mem_iUnion.1 h
      exact u.2 (hw.2.2 hu)

/-- A point of a lifted disc is inside it exactly when no other lifted disc is there and it is
off the rest. -/
theorem mirrorsAt_eq_singleton_iff [T2Space N] (hN : IsTopologicalManifold 3 N)
    {u : P.LiftedFace p} {L : closedBall (0 : ℂ) 1 → W} (hLu : range L = u.1.2)
    (he : IsEmbedding (p ∘ L)) (hef : range (p ∘ L) = P.face u.1.1)
    (z : closedBall (0 : ℂ) 1) :
    ‖z.1‖ < 1 ↔ mirrorsAt (P.mirrors p) (L z) ⊆ {u} ∧ p (L z) ∉ P.rest := by
  rw [norm_lt_one_iff hN rfl he hef z]
  refine and_congr_left fun _ => ⟨fun h v hv => ?_, fun h hc => ?_⟩
  · refine by_contra fun hvu => h (P.mem_colourSet.2 ⟨v.1.1, ?_, v.mem_face hv⟩)
    exact Bool.eq_not.2 fun e => hvu (LiftedFace.eq_of_mem_of_colour e hv
      (hLu ▸ mem_range_self z))
  · obtain ⟨f, hf, hzf⟩ := P.mem_colourSet.1 hc
    replace hzf : p (L z) ∈ P.face f := hzf
    have hmem : P.liftedFace f (L z) hzf ∈ mirrorsAt (P.mirrors p) (L z) := P.mem_liftedFace hzf
    have he := congrArg (fun v => v.1.1) (h hmem : P.liftedFace f (L z) hzf = u)
    simp only [liftedFace] at he
    rw [he] at hf
    simp at hf

/-- **One lifted disc is attached along its inside.** -/
theorem nonempty_homeomorph_attachSet_singleton [T2Space N] (hN : IsTopologicalManifold 3 N)
    (hp : IsCoveringMap p) (u : P.LiftedFace p) :
    Nonempty (↥(attachSet P p {u}) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨L, hL, hLu, he, hef⟩ := u.exists_disc hp
  have key := mirrorsAt_eq_singleton_iff hN hLu he hef
  let j : ↥(ball (0 : ℂ) 1) → W := fun z => L ⟨z, ball_subset_closedBall z.2⟩
  have hj : IsEmbedding j := hL.comp (IsEmbedding.inclusion ball_subset_closedBall)
  have hr : range j = attachSet P p {u} := by
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_) fun w ⟨hw, ⟨v, hv⟩, hwT⟩ => ?_
    · obtain ⟨h1, h2⟩ := (key ⟨z, ball_subset_closedBall z.2⟩).1 (mem_ball_zero_iff.1 z.2)
      exact ⟨h2, ⟨u, hLu.subset (mem_range_self _)⟩, h1⟩
    · obtain rfl : v = u := hwT hv
      obtain ⟨z, rfl⟩ := hLu.symm.subset hv
      exact ⟨⟨z, mem_ball_zero_iff.2 ((key z).2 ⟨hwT, hw⟩)⟩, rfl⟩
  exact ⟨((Homeomorph.setCongr hr).symm.trans hj.toHomeomorph.symm).trans
    (Homeomorph.unitBall.symm.trans Complex.orthonormalBasisOneI.repr.toHomeomorph)⟩

/-- The side of one disc of the part attached along two. -/
theorem exists_homeomorph_attachSet_side [T2Space N] (hN : IsTopologicalManifold 3 N)
    (hp : IsCoveringMap p) {u v : P.LiftedFace p} (h : (P.faceGraph p).Adj u v)
    {T : Set (P.LiftedFace p)} (hT : T = {u, v}) :
    ∃ a : ↥{x : ↥(attachSet P p T) | x.1 ∈ u.1.2} ≃ₜ ↥{w : ℂ | 0 ≤ w.im},
      ∀ x, (a x).1.im = 0 ↔ x.1.1 ∈ v.1.2 := by
  subst hT
  obtain ⟨L, hL, hLu, he, hef⟩ := u.exists_disc hp
  have key := mirrorsAt_eq_singleton_iff hN hLu he hef
  obtain ⟨γ, hγ, hγr, hγe, hγf⟩ := LiftedFace.exists_arc hp h
  have hγu : ∀ t, γ t ∈ range L := fun t => hLu.symm.subset (hγr.subset (mem_range_self t)).1
  let τ : I → closedBall (0 : ℂ) 1 := fun t => hL.toHomeomorph.symm ⟨γ t, hγu t⟩
  have hτ : ∀ t, L (τ t) = γ t := fun t =>
    congrArg Subtype.val (hL.toHomeomorph.apply_symm_apply ⟨γ t, hγu t⟩)
  have hτe : IsEmbedding fun t => (τ t).1 :=
    IsEmbedding.subtypeVal.comp (hL.toHomeomorph.symm.isEmbedding.comp
      (hγ.codRestrict _ hγu))
  have hτn : ∀ t, ‖(τ t).1‖ = 1 := fun t =>
    (mem_closedBall_zero_iff.1 (τ t).2).antisymm (not_lt.1 fun hlt => by
      have h1 := ((key (τ t)).1 hlt).1 (show v ∈ mirrorsAt (P.mirrors p) (L (τ t)) from
        (hτ t).symm ▸ (hγr.subset (mem_range_self t)).2)
      exact h.ne (mem_singleton_iff.1 h1).symm)
  set S := ball (0 : ℂ) 1 ∪ (fun t => (τ t).1) '' Ioo 0 1
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_halfPlane_of_arc hτe hτn
  have hSle : S ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ (hz | ⟨t, -, rfl⟩)
    exacts [ball_subset_closedBall hz, (τ t).2]
  have hu' : ∀ z, L z ∈ u.1.2 := fun z => hLu.subset (mem_range_self z)
  have hrest : ∀ t, t ∈ Ioo 0 1 ↔ p (γ t) ∉ P.rest :=
    mem_Ioo_iff_notMem_rest hN h.1 hγe hγf
  have hin : ∀ z : S, L ⟨z, hSle z.2⟩ ∈ attachSet P p {u, v} := by
    rintro ⟨z, hz | ⟨t, ht, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := (key _).1 (show ‖((⟨z, hSle (Or.inl hz)⟩ : closedBall (0 : ℂ) 1)).1‖ < 1
        from mem_ball_zero_iff.1 hz)
      exact ⟨h2, ⟨u, hu' _⟩, h1.trans (by simp)⟩
    · show L (τ t) ∈ _
      refine ⟨by rw [hτ]; exact (hrest t).1 ht, ⟨u, hu' _⟩, fun x hx => ?_⟩
      by_contra hxT
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxT
      have hxv : γ t ∈ v.1.2 := (hγr.subset (mem_range_self t)).2
      rcases (show LiftedFace.colour P x = LiftedFace.colour P u ∨
          LiftedFace.colour P x = LiftedFace.colour P v by
        have hne : LiftedFace.colour P u ≠ LiftedFace.colour P v := h.1
        revert hne
        cases LiftedFace.colour P x <;> cases LiftedFace.colour P u <;>
          cases LiftedFace.colour P v <;> simp) with e | e
      · exact hxT.1 (LiftedFace.eq_of_mem_of_colour e hx (hu' _))
      · exact hxT.2 (LiftedFace.eq_of_mem_of_colour e hx (hτ t ▸ hxv))
  let j : S → ↥{x : ↥(attachSet P p {u, v}) | x.1 ∈ u.1.2} := fun z =>
    ⟨⟨L ⟨z, hSle z.2⟩, hin z⟩, hu' _⟩
  have hjc : Continuous j :=
    ((hL.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _).subtype_mk _
  have hj : IsEmbedding j := IsEmbedding.of_comp hjc
    (continuous_subtype_val.comp continuous_subtype_val)
    (hL.comp (IsEmbedding.inclusion hSle))
  have hjs : Function.Surjective j := by
    rintro ⟨⟨w, hw⟩, hwu⟩
    obtain ⟨z, rfl⟩ := hLu.symm.subset hwu
    have hzS : z.1 ∈ S := by
      by_cases hv : L z ∈ v.1.2
      · obtain ⟨t, ht⟩ := hγr.symm.subset ⟨hwu, hv⟩
        refine Or.inr ⟨t, (hrest t).2 (ht ▸ hw.1), ?_⟩
        exact congrArg Subtype.val (hL.injective ((hτ t).trans ht))
      · refine Or.inl (mem_ball_zero_iff.2 ((key z).2 ⟨fun x hx => ?_, hw.1⟩))
        exact (hw.2.2 hx).resolve_right fun e => hv (mem_singleton_iff.1 e ▸ hx)
    exact ⟨⟨z, hzS⟩, rfl⟩
  let jh := hj.toHomeomorph.trans
    ((Homeomorph.setCongr hjs.range_eq).trans (Homeomorph.Set.univ _))
  refine ⟨jh.symm.trans ψ, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := jh.surjective x
  rw [Homeomorph.trans_apply, jh.symm_apply_apply]
  refine (hψ z).trans ?_
  show _ ↔ L ⟨z, hSle z.2⟩ ∈ v.1.2
  constructor
  · rintro ⟨t, -, htz⟩
    rw [show (⟨z, hSle z.2⟩ : closedBall (0 : ℂ) 1) = τ t from Subtype.ext htz.symm, hτ]
    exact (hγr.subset (mem_range_self t)).2
  · intro hv
    rcases z.2 with hz | hz
    · have h1 := ((key ⟨z, hSle z.2⟩).1 (mem_ball_zero_iff.1 hz)).1 hv
      exact absurd (mem_singleton_iff.1 h1).symm h.ne
    · exact hz

/-- **Two adjacent lifted discs are attached along two open discs joined by an open arc**, a
plane. -/
theorem nonempty_homeomorph_attachSet_pair [T2Space N] [T2Space W]
    (hN : IsTopologicalManifold 3 N) (hp : IsCoveringMap p) {u v : P.LiftedFace p}
    (h : (P.faceGraph p).Adj u v) :
    Nonempty (↥(attachSet P p {u, v}) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨a, ha⟩ := exists_homeomorph_attachSet_side hN hp h rfl
  obtain ⟨b, hb⟩ := exists_homeomorph_attachSet_side hN hp h.symm (pair_comm u v)
  obtain ⟨e⟩ := nonempty_homeomorph_plane_of_halfPlanes
    ((isClosed_mirrors hp u).preimage continuous_subtype_val)
    ((isClosed_mirrors hp v).preimage continuous_subtype_val)
    (eq_univ_iff_forall.2 fun x => by
      obtain ⟨w, hw⟩ := x.2.2.1
      rcases x.2.2.2 hw with rfl | rfl
      exacts [Or.inl hw, Or.inr hw]) a b ha hb
  exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph⟩

end Manifold3.ColourPattern

end
