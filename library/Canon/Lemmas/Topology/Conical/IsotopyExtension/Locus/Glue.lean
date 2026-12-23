/-
Gluing partial families.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Solves

/-!
# Gluing partial families

Partial families which agree on overlaps, and do not bring different points of a fibre together,
glue.  A move and a partial family which agree near the frontier of an open set glue to a move as
soon as they give the set the same image; two isotopies do so if they start at the identity and
agree on the frontier.

## Main results

* `Topology.PartialFamily.exists_glue`: partial families glue.
* `Topology.PartialFamily.exists_isMove_piecewise`: a move changed inside an open set.
* `Topology.PartialFamily.image_eq_of_eqOn_frontier`: isotopies which agree on the frontier of a
  relatively compact open set give it the same images.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology.PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

/-- The map of `E × Y` of a partial family is open on open subsets of its domain. -/
theorem isOpen_image (H : PartialFamily E Y) {U : Set (E × Y.carrier)} (hU : IsOpen U)
    (hUH : U ⊆ H.source) : IsOpen ((fun z => (z.1, H.fn z)) '' U) := by
  rw [image_congr fun z hz => (H.apply_eq (hUH hz)).symm]
  exact H.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU hUH

/-- Partial families which agree on overlaps and are jointly injective on each fibre glue. -/
theorem exists_glue {ι : Type*} (F : ι → PartialFamily E Y) (U : ι → Set (E × Y.carrier))
    (hU : ∀ i, IsOpen (U i)) (hsub : ∀ i, U i ⊆ (F i).source)
    (hagree : ∀ i j, EqOn (F i).fn (F j).fn (U i ∩ U j))
    (hinj : ∀ i j e y y', (e, y) ∈ U i → (e, y') ∈ U j →
      (F i).fn (e, y) = (F j).fn (e, y') → y = y') :
    ∃ G : PartialFamily E Y, G.source = ⋃ i, U i ∧
      G.target = ⋃ i, (fun z => (z.1, (F i).fn z)) '' U i ∧ ∀ i, EqOn G.fn (F i).fn (U i) := by
  classical
  let V : ι → Set (E × Y.carrier) := fun i => (fun z => (z.1, (F i).fn z)) '' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (F i).isOpen_image (hU i) (hsub i)
  have hVsub : ∀ i, V i ⊆ (F i).target := by
    rintro i _ ⟨z, hz, rfl⟩
    exact (F i).mk_fn_mem_target (hsub i hz)
  have hVU : ∀ i, ∀ w ∈ V i, (w.1, (F i).symm.fn w) ∈ U i := by
    rintro i _ ⟨z, hz, rfl⟩
    rwa [(F i).symm_fn_fn (hsub i hz)]
  have hsymm : ∀ i j, EqOn (F i).symm.fn (F j).symm.fn (V i ∩ V j) := fun i j w hw =>
    hinj i j w.1 _ _ (hVU i w hw.1) (hVU j w hw.2) (by
      rw [(F i).fn_symm_fn (hVsub i hw.1), (F j).fn_symm_fn (hVsub j hw.2)])
  let f : E × Y.carrier → E × Y.carrier := fun z =>
    if h : ∃ i, z ∈ U i then (z.1, (F h.choose).fn z) else z
  let g : E × Y.carrier → E × Y.carrier := fun z =>
    if h : ∃ i, z ∈ V i then (z.1, (F h.choose).symm.fn z) else z
  have hf : ∀ i, ∀ z ∈ U i, f z = (z.1, (F i).fn z) := fun i z hz => by
    have h : ∃ i, z ∈ U i := ⟨i, hz⟩
    simp only [f, dif_pos h]
    exact Prod.ext rfl (hagree _ _ ⟨h.choose_spec, hz⟩)
  have hg : ∀ i, ∀ z ∈ V i, g z = (z.1, (F i).symm.fn z) := fun i z hz => by
    have h : ∃ i, z ∈ V i := ⟨i, hz⟩
    simp only [g, dif_pos h]
    exact Prod.ext rfl (hsymm _ _ ⟨h.choose_spec, hz⟩)
  refine ⟨{ toFun := f, invFun := g, source := ⋃ i, U i, target := ⋃ i, V i
            map_source' := fun z hz => ?_, map_target' := fun z hz => ?_
            left_inv' := fun z hz => ?_, right_inv' := fun z hz => ?_
            open_source := isOpen_iUnion hU, open_target := isOpen_iUnion hV
            continuousOn_toFun := ?_, continuousOn_invFun := ?_
            fst_apply' := fun z hz => ?_
            smooth' := .of_local fun z hz => ?_, smooth_symm' := .of_local fun z hz => ?_ },
    rfl, rfl, fun i z hz => (congrArg Prod.snd (hf i z hz) :)⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [hf i z hi]
    exact mem_iUnion.2 ⟨i, z, hi, rfl⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [hg i z hi]
    exact mem_iUnion.2 ⟨i, hVU i z hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [hf i z hi, hg i _ ⟨z, hi, rfl⟩]
    exact Prod.ext rfl ((F i).symm_fn_fn (hsub i hi))
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [hg i z hi, hf i _ (hVU i z hi)]
    exact Prod.ext rfl ((F i).fn_symm_fn (hVsub i hi))
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    refine ((continuous_fst.continuousAt.prodMk ((F i).continuousOn_fn.continuousAt
      ((F i).open_source.mem_nhds (hsub i hi)))).congr ?_).continuousWithinAt
    exact eventually_of_mem ((hU i).mem_nhds hi) fun w hw => (hf i w hw).symm
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    refine ((continuous_fst.continuousAt.prodMk ((F i).symm.continuousOn_fn.continuousAt
      ((F i).symm.open_source.mem_nhds (hVsub i hi)))).congr ?_).continuousWithinAt
    exact eventually_of_mem ((hV i).mem_nhds hi) fun w hw => (hg i w hw).symm
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [hf i z hi]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact ⟨U i, hU i, hi, ((F i).smooth.mono fun w hw => hsub i hw.2).congr
      fun w hw => (congrArg Prod.snd (hf i w hw.2) :)⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact ⟨V i, hV i, hi, ((F i).symm.smooth.mono fun w hw => hVsub i hw.2).congr
      fun w hw => (congrArg Prod.snd (hg i w hw.2) :)⟩

/-- A move changed inside an open set `D` by a partial family which agrees with it on `D ∩ O`,
`O` covering the rest, and gives `D` the same image. -/
theorem exists_isMove_piecewise {G Θ : PartialFamily E Y} (hΘ : Θ.IsMove)
    {D O : Set (E × Y.carrier)} (hD : IsOpen D) (hO : IsOpen O) (hDO : univ ⊆ D ∪ O)
    (hDG : D ⊆ G.source) (hagree : EqOn G.fn Θ.fn (D ∩ O))
    (himg : (fun z => (z.1, G.fn z)) '' D = (fun z => (z.1, Θ.fn z)) '' D) :
    ∃ Ψ : PartialFamily E Y, Ψ.IsMove ∧ EqOn Ψ.fn G.fn D ∧ EqOn Ψ.fn Θ.fn O := by
  have hmix : ∀ e y y', (e, y) ∈ D → (e, y') ∈ O → G.fn (e, y) = Θ.fn (e, y') → y = y' := by
    intro e y y' hy hy' h
    obtain ⟨⟨e'', y''⟩, hy'', heq⟩ :=
      himg.subset ⟨(e, y), hy, rfl⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    simp only at h1 h2
    subst h1
    obtain rfl : y'' = y' :=
      Θ.eq_of_fn_eq (hΘ.mem_source _) (hΘ.mem_source _) (h2.trans h)
    exact G.eq_of_fn_eq (hDG hy) (hDG hy'') (h.trans (hagree ⟨hy'', hy'⟩).symm)
  obtain ⟨Ψ, hs, ht, hf⟩ := exists_glue (fun b : Bool => if b then G else Θ)
    (fun b => if b then D else O) (by rintro (_ | _) <;> assumption)
    (by rintro (_ | _) <;> [exact fun z _ => hΘ.mem_source z; exact hDG])
    (by
      rintro (_ | _) (_ | _) z ⟨h1, h2⟩
      · rfl
      · exact (hagree ⟨h2, h1⟩).symm
      · exact hagree ⟨h1, h2⟩
      · rfl)
    (by
      rintro (_ | _) (_ | _) e y y' h1 h2 h
      · exact Θ.eq_of_fn_eq (hΘ.mem_source _) (hΘ.mem_source _) h
      · exact (hmix e y' y h2 h1 h.symm).symm
      · exact hmix e y y' h1 h2 h
      · exact G.eq_of_fn_eq (hDG h1) (hDG h2) h)
  refine ⟨Ψ, ⟨?_, ?_⟩, hf true, hf false⟩
  · exact eq_univ_of_forall fun z => hs ▸ (hDO (mem_univ z)).elim
      (fun h => mem_iUnion.2 ⟨true, h⟩) fun h => mem_iUnion.2 ⟨false, h⟩
  · refine eq_univ_of_forall fun w => ht ▸ ?_
    have hw : (w.1, Θ.fn (w.1, Θ.symm.fn w)) = w := Prod.ext rfl (hΘ.fn_symm_fn w)
    rcases hDO (mem_univ (w.1, Θ.symm.fn w)) with h | h
    · obtain ⟨v, hv, hvw⟩ := himg.superset ⟨_, h, hw⟩
      exact mem_iUnion.2 ⟨true, v, hv, hvw⟩
    · exact mem_iUnion.2 ⟨false, _, h, hw⟩

/-- Two isotopies which start at the identity and agree on the frontier of a relatively compact
open set give it the same image at every time up to one. -/
theorem image_eq_of_eqOn_frontier {G Θ : PartialFamily (ℝ × E) Y} (hG : G.StartsAtId)
    (hΘ : Θ.StartsAtId) (hΘm : Θ.IsMove) {D : Set (E × Y.carrier)} (hD : IsOpen D)
    (hDc : IsCompact (closure D))
    (hDG : ∀ z ∈ closure D, ∀ τ ∈ Icc (0 : ℝ) 1, ((τ, z.1), z.2) ∈ G.source)
    (hfr : ∀ z ∈ closure D, z ∉ D → ∀ τ ∈ Icc (0 : ℝ) 1,
      G.fn ((τ, z.1), z.2) = Θ.fn ((τ, z.1), z.2))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (fun z : E × Y.carrier => (z.1, G.fn ((τ, z.1), z.2))) '' D =
      (fun z => (z.1, Θ.fn ((τ, z.1), z.2))) '' D := by
  -- a closed and open set of times containing zero
  have key : ∀ p : Icc (0 : ℝ) 1 → Prop, p ⟨0, left_mem_Icc.2 zero_le_one⟩ →
      IsOpen {s | p s} → IsClosed {s | p s} → p ⟨τ, hτ⟩ := fun p h0 ho hc => by
    have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    exact (IsClopen.eq_univ ⟨hc, ho⟩ ⟨_, h0⟩).symm.subset (mem_univ _)
  have hcΘ : Continuous Θ.symm.fn := hΘm.symm.continuous_fn
  have hGc : ∀ z ∈ closure D, ∀ s : Icc (0 : ℝ) 1,
      ContinuousAt G.fn (((s : ℝ), z.1), z.2) := fun z hz s =>
    G.continuousOn_fn.continuousAt (G.open_source.mem_nhds (hDG z hz s s.2))
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    let p : Icc (0 : ℝ) 1 → E × Y.carrier := fun s =>
      (z.1, Θ.symm.fn (((s : ℝ), z.1), G.fn (((s : ℝ), z.1), z.2)))
    have hp : Continuous p := continuous_const.prodMk (hcΘ.comp
      ((continuous_subtype_val.prodMk continuous_const).prodMk
        (continuous_iff_continuousAt.2 fun s => (hGc z (subset_closure hz) s).comp
          (f := fun s : Icc (0 : ℝ) 1 => (((s : ℝ), z.1), z.2)) (by fun_prop))))
    have hΘp : ∀ s : Icc (0 : ℝ) 1,
        Θ.fn (((s : ℝ), z.1), (p s).2) = G.fn (((s : ℝ), z.1), z.2) :=
      fun s => hΘm.fn_symm_fn (((s : ℝ), z.1), G.fn (((s : ℝ), z.1), z.2))
    refine ⟨_, key (fun s => p s ∈ D) ?_ (hD.preimage hp) ?_, Prod.ext rfl (hΘp ⟨τ, hτ⟩)⟩
    · show (z.1, _) ∈ D
      rw [hG z.1 z.2 (hDG z (subset_closure hz) 0 (left_mem_Icc.2 zero_le_one)),
        hΘm.symm_fn_eq_self (z := ((0, z.1), z.2)) (hΘ _ _ (hΘm.mem_source _))]
      exact hz
    · convert isClosed_closure.preimage hp using 1
      refine Set.ext fun s => ⟨fun h => subset_closure h, fun h => ?_⟩
      by_contra h'
      have h2 := (hfr (p s) h h' s s.2).trans (hΘp s)
      have h3 := G.eq_of_fn_eq (hDG (p s) h s s.2) (hDG z (subset_closure hz) s s.2) h2
      exact h' (show (z.1, (p s).2) ∈ D by rw [h3]; exact hz)
  · rintro _ ⟨z, hz, rfl⟩
    let q : Icc (0 : ℝ) 1 → (ℝ × E) × Y.carrier := fun s =>
      (((s : ℝ), z.1), Θ.fn (((s : ℝ), z.1), z.2))
    have hq : Continuous q := (continuous_subtype_val.prodMk continuous_const).prodMk
      (hΘm.continuous_fn.comp (by fun_prop))
    let D' : Set ((ℝ × E) × Y.carrier) := G.source ∩ (fun w => (w.1.2, w.2)) ⁻¹' D
    obtain ⟨v, ⟨-, hv⟩, hvq⟩ :=
      key (fun s => q s ∈ (fun w : (ℝ × E) × Y.carrier => (w.1, G.fn w)) '' D')
      ⟨((0, z.1), z.2), ⟨hDG z (subset_closure hz) 0 (left_mem_Icc.2 zero_le_one), hz⟩, by
        simp only [q]
        rw [hG z.1 z.2 (hDG z (subset_closure hz) 0 (left_mem_Icc.2 zero_le_one)),
          hΘ z.1 z.2 (hΘm.mem_source _)]⟩
      ((G.isOpen_image (U := D') (G.open_source.inter (hD.preimage
          (continuous_fst.snd.prodMk continuous_snd)))
        inter_subset_left).preimage hq)
      (by
        -- the times at which the point is the image of a point of the compact closure
        let K : Set ((ℝ × E) × Y.carrier) :=
          (fun w => ((w.1, w.2.1), w.2.2)) '' (Icc (0 : ℝ) 1 ×ˢ closure D)
        have hK : IsCompact K := (isCompact_Icc.prod hDc).image (by fun_prop)
        have hKs : K ⊆ G.source := by
          rintro _ ⟨w, hw, rfl⟩
          exact hDG w.2 hw.2 w.1 hw.1
        have hKG : IsClosed ((fun w : (ℝ × E) × Y.carrier => (w.1, G.fn w)) '' K) :=
          (hK.image_of_continuousOn
            (continuousOn_fst.prodMk (G.continuousOn_fn.mono hKs))).isClosed
        convert hKG.preimage hq using 1
        refine Set.ext fun s => ⟨?_, ?_⟩
        · rintro ⟨⟨⟨σ, e⟩, y⟩, ⟨-, hy⟩, h⟩
          have hσ : σ = (s : ℝ) := congrArg (fun w => w.1.1) h
          subst hσ
          exact ⟨_, ⟨((s : ℝ), e, y), ⟨s.2, subset_closure hy⟩, rfl⟩, h⟩
        · rintro ⟨_, ⟨⟨σ, e, y⟩, ⟨hσ, hy⟩, rfl⟩, h⟩
          refine ⟨((σ, e), y), ⟨hDG (e, y) hy σ hσ, ?_⟩, h⟩
          by_contra h'
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          simp only [hfr (z.1, y) hy h' s s.2] at h2
          have h3 := Θ.eq_of_fn_eq (hΘm.mem_source _) (hΘm.mem_source _) h2
          exact h' (show (z.1, y) ∈ D by rw [h3]; exact hz))
    obtain ⟨h1, h2⟩ := Prod.mk.inj hvq
    refine ⟨(v.1.2, v.2), hv, Prod.ext (congrArg Prod.snd h1) ?_⟩
    show G.fn ((τ, v.1.2), v.2) = Θ.fn ((τ, z.1), z.2)
    rw [← h2, show τ = v.1.1 from (congrArg Prod.fst h1).symm]

end Topology.PartialFamily
