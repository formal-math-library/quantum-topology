/-
Flows in tubes around a cone-locus.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Glue
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Scale
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Patches
import Canon.Lemmas.Topology.OpenConeScale

/-!
# Flows in tubes around a cone-locus

An isotopy of a tube around part of the cone-locus of a chart which keeps the cone-locus and
stands still over the boundary of that part agrees, on a thinner tube, with a move: on a shell
around the thinner tube it extends, off the cone-locus, by isotopy extension, and the extension
gives the tube the same image.

## Main results

* `Topology.BasicChart.exists_tube_subset`: neighbourhoods of compact parts of a cone-locus
  contain tubes.
* `Topology.BasicChart.exists_move_tube`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

open PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}

omit [NormedSpace ℝ E] in
/-- An open set around a compact part of the cone-locus contains a tube around it. -/
theorem BasicChart.exists_tube_subset (hφ : φ ∈ Y.charts)
    {K : Set (E × EuclideanSpace ℝ (Fin φ.dim))} (hK : IsCompact K) {O : Set (E × Y.carrier)}
    (hO : IsOpen O) (h : ∀ z ∈ K, (z.1, φ.map (z.2, OpenCone.apex)) ∈ O) :
    ∃ r > 0, ∀ z ∈ K, ∀ c, OpenCone.radius c ≤ r → (z.1, φ.map (z.2, c)) ∈ O := by
  have := Y.str.compactSpace_link hφ
  obtain ⟨u, v, -, hv, hKu, h0, huv⟩ := generalized_tube_lemma hK isCompact_singleton
    (hO.preimage (f := fun w : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier =>
      (w.1.1, φ.map (w.1.2, w.2))) (continuous_fst.fst.prodMk
        ((Y.str.isOpenEmbedding_map hφ).continuous.comp
          (continuous_fst.snd.prodMk continuous_snd))))
    (s := K) (t := {(OpenCone.apex : OpenCone φ.link.carrier)})
    (by rintro ⟨z, c⟩ ⟨hz, rfl : c = OpenCone.apex⟩; exact h z hz)
  have hc : IsCompact ({c : OpenCone φ.link.carrier | OpenCone.radius c ≤ 1} \ v) :=
    (OpenCone.isCompact_radius_le 1).diff hv
  obtain ⟨r, hr, hrc⟩ : ∃ r > 0, ∀ c ∈ {c : OpenCone φ.link.carrier | OpenCone.radius c ≤ 1} \ v,
      r < OpenCone.radius c := by
    rcases ({c : OpenCone φ.link.carrier | OpenCone.radius c ≤ 1} \ v).eq_empty_or_nonempty with
      he | hne
    · exact ⟨1, one_pos, fun c hc => by rw [he] at hc; exact hc.elim⟩
    obtain ⟨c₀, hc₀, hmin⟩ := hc.exists_isMinOn hne OpenCone.continuous_radius.continuousOn
    have hpos : 0 < OpenCone.radius c₀ := pos_iff_ne_zero.2 fun h0' =>
      hc₀.2 (OpenCone.radius_eq_zero_iff.1 h0' ▸ h0 rfl)
    exact ⟨OpenCone.radius c₀ / 2, half_pos hpos,
      fun c hc' => (half_lt_self hpos).trans_le (hmin hc')⟩
  refine ⟨min r 1, lt_min hr one_pos, fun z hz c hc' => huv (mk_mem_prod (hKu hz) ?_)⟩
  by_contra hcv
  exact (hrc c ⟨hc'.trans (min_le_right _ _), hcv⟩).not_ge (hc'.trans (min_le_left _ _))

variable [FiniteDimensional ℝ E]

/-- **A move of a tube around part of a cone-locus**: it agrees on a thinner tube with a given
isotopy, run to clamped times, is supported in `W`, fixes `A`, keeps the cone-locus and is
trivial on the fibres on which the isotopy is. -/
theorem BasicChart.exists_move_tube (hφ : φ ∈ Y.charts)
    (hIE : IsotopyExtensionIn Y (φ.map '' {x | x.2 ≠ OpenCone.apex}))
    {G : PartialFamily (ℝ × E) Y} (hG : G.StartsAtId)
    {S : Set (E × EuclideanSpace ℝ (Fin φ.dim))} (hS : IsOpen S) (hSc : IsCompact (closure S))
    {W A : Set (E × Y.carrier)} (hW : IsOpen W) (hA : IsClosed A)
    (hloc : ∀ z ∈ S, ∀ τ ∈ Icc (0 : ℝ) 1, ∃ q,
      G.fn ((τ, z.1), φ.map (z.2, OpenCone.apex)) = φ.map (q, OpenCone.apex) ∧
        (z.1, q) ∈ S ∧ (z.1, φ.map (q, OpenCone.apex)) ∈ W)
    (hdom : ∀ z ∈ closure S, ∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)),
      ∀ τ ∈ Icc (0 : ℝ) 1, ((τ, w.1), φ.map w.2) ∈ G.source ∧
        (w.2.2 ≠ OpenCone.apex →
          G.fn ((τ, w.1), φ.map w.2) ∈ φ.map '' {x | x.2 ≠ OpenCone.apex}))
    (hstill : ∀ z ∈ closure S, z ∉ S ∨ (z.1, φ.map (z.2, OpenCone.apex)) ∈ A →
      ∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)),
        ∀ τ ∈ Icc (0 : ℝ) 1, G.fn ((τ, w.1), φ.map w.2) = φ.map w.2)
    {P : E → Prop}
    (hP : ∀ z ∈ closure S, ∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)),
      P w.1 → ∀ τ ∈ Icc (0 : ℝ) 1, G.fn ((τ, w.1), φ.map w.2) = φ.map w.2) :
    ∃ r > 0, ∃ Φ : PartialFamily (ℝ × E) Y, Φ.IsMove ∧ Φ.StartsAtId ∧
      (∀ z ∈ S, ∀ c, OpenCone.radius c < r → ∀ τ : ℝ,
        ((Real.smoothTransition (Real.smoothTransition τ), z.1), φ.map (z.2, c)) ∈ G.source ∧
          Φ.fn ((τ, z.1), φ.map (z.2, c)) =
            G.fn ((Real.smoothTransition (Real.smoothTransition τ), z.1), φ.map (z.2, c))) ∧
      (∀ (τ : ℝ) v, v ∉ W → Φ.fn ((τ, v.1), v.2) = v.2) ∧
      (∀ (τ : ℝ), ∀ v ∈ A, ∀ᶠ p in 𝓝 ((τ, v.1), v.2), Φ.fn p = p.2) ∧
      (∀ e, P e → Φ.TrivialAt e) ∧
      ∀ p : (ℝ × E) × Y.carrier, p.2 ∉ φ.map '' {x | x.2 ≠ OpenCone.apex} →
        Φ.fn p ∉ φ.map '' {x | x.2 ≠ OpenCone.apex} := by
  have := Y.str.compactSpace_link hφ
  have hemb := Y.str.isOpenEmbedding_map hφ
  set punct : Set Y.carrier := φ.map '' {x | x.2 ≠ OpenCone.apex} with hpunct
  have hpunct' : IsOpen punct := hemb.isOpenMap _ (isOpen_ne.preimage continuous_snd)
  have hmem_punct : ∀ x : φ.Basic, φ.map x ∈ punct ↔ x.2 ≠ OpenCone.apex := fun x =>
    ⟨fun ⟨x', hx', he⟩ => hemb.injective he ▸ hx', fun h => ⟨x, h, rfl⟩⟩
  let ι : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier → E × Y.carrier :=
    fun w => (w.1.1, φ.map (w.1.2, w.2))
  have hι : IsOpenEmbedding ι := isOpenEmbedding_prodMap (E := E) hφ
  have hnhds : ∀ {p : E × Y.carrier → Prop} (z : E × EuclideanSpace ℝ (Fin φ.dim)),
      (∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)), p (w.1, φ.map w.2)) →
        ι (z, OpenCone.apex) ∈ interior {v | p v} := fun {p} z h =>
    mem_interior_iff_mem_nhds.2 <| by
      rw [show ι (z, OpenCone.apex) = Prod.map id φ.map (z.1, (z.2, OpenCone.apex)) from rfl,
        ← ((IsOpenEmbedding.id (X := E)).prodMap hemb).map_nhds_eq (z.1, (z.2, OpenCone.apex))]
      exact h
  -- the open sets in question
  set Odom := interior {v : E × Y.carrier | ∀ τ ∈ Icc (0 : ℝ) 1, ((τ, v.1), v.2) ∈ G.source ∧
    (v.2 ∈ punct → G.fn ((τ, v.1), v.2) ∈ punct)} with hOdom
  set OP := interior {v : E × Y.carrier | P v.1 → ∀ τ ∈ Icc (0 : ℝ) 1,
    G.fn ((τ, v.1), v.2) = v.2}
  set Oid := interior {v : E × Y.carrier | ∀ τ ∈ Icc (0 : ℝ) 1, G.fn ((τ, v.1), v.2) = v.2}
  set L := closure S \ S
  have hLc : IsCompact L := hSc.diff hS
  have hbase : ∀ z ∈ closure S, ι (z, OpenCone.apex) ∈ Odom ∧ ι (z, OpenCone.apex) ∈ OP := by
    refine fun z hz => ⟨hnhds z ((hdom z hz).mono fun w hw τ hτ => ⟨(hw τ hτ).1, fun h => ?_⟩),
      hnhds z (hP z hz)⟩
    exact (hw τ hτ).2 ((hmem_punct _).1 h)
  -- the outer radius
  obtain ⟨ra, hra, hrA⟩ := φ.exists_tube_subset hφ hSc
    ((isOpen_interior.inter isOpen_interior).inter (isOpen_interior.union hA.isOpen_compl)
      : IsOpen (Odom ∩ OP ∩ (Oid ∪ Aᶜ)))
    fun z hz => ⟨hbase z hz, (em (ι (z, OpenCone.apex) ∈ A)).imp
      (fun h => hnhds z (hstill z hz (Or.inr h))) id⟩
  obtain ⟨rl, hrl, hrL⟩ := φ.exists_tube_subset hφ hLc (isOpen_interior : IsOpen Oid)
    fun z hz => hnhds z (hstill z hz.1 (Or.inl hz.2))
  set R := min ra rl
  have hR : 0 < R := lt_min hra hrl
  let tube : Set (E × EuclideanSpace ℝ (Fin φ.dim)) → ℝ≥0 → Set (E × Y.carrier) := fun K r =>
    ι '' (K ×ˢ {c | OpenCone.radius c ≤ r})
  have htube : ∀ {K}, IsCompact K → ∀ r, IsCompact (tube K r) := fun hK r =>
    (hK.prod (OpenCone.isCompact_radius_le r)).image hι.continuous
  -- the tracks which stay inside
  set Wi := W ∩ ι '' (S ×ˢ {c | OpenCone.radius c < R})
  have hWi : IsOpen Wi := hW.inter (hι.isOpenMap _
    (hS.prod (isOpen_Iio.preimage OpenCone.continuous_radius)))
  set Otr := interior {v : E × Y.carrier | ∀ τ ∈ Icc (0 : ℝ) 1,
    ((τ, v.1), v.2) ∈ G.source ∧ (v.1, G.fn ((τ, v.1), v.2)) ∈ Wi}
  have hOtr : ∀ z ∈ S, ι (z, OpenCone.apex) ∈ Otr := by
    intro z hz
    refine mem_interior_iff_mem_nhds.2
      (isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_)
    obtain ⟨q, hq, hqS, hqW⟩ := hloc z hz τ hτ
    have hsrc := ((interior_subset (hbase z (subset_closure hz)).1) τ hτ).1
    have hv : (z.1, G.fn ((τ, z.1), φ.map (z.2, OpenCone.apex))) ∈ Wi := by
      rw [hq]
      exact ⟨hqW, ((z.1, q), OpenCone.apex), ⟨hqS, by simpa using hR⟩, rfl⟩
    have hc : Tendsto (fun p : (E × Y.carrier) × ℝ => ((p.2, p.1.1), p.1.2))
        (𝓝 (ι (z, OpenCone.apex), τ)) (𝓝 ((τ, z.1), φ.map (z.2, OpenCone.apex))) :=
      (by fun_prop : Continuous _).tendsto' _ _ rfl
    have ho := (continuousOn_fst.snd.prodMk G.continuousOn_fn).isOpen_inter_preimage
      G.open_source hWi
    exact hc (ho.mem_nhds ⟨hsrc, hv⟩)
  -- the inner radius
  obtain ⟨rt, hrt, hrT⟩ := φ.exists_tube_subset hφ hSc
    ((isOpen_interior : IsOpen Oid).union (isOpen_interior : IsOpen Otr))
    fun z hz => (em (z ∈ S)).elim (fun h => Or.inr (hOtr z h))
      fun h => Or.inl (hnhds z (hstill z hz (Or.inl h)))
  obtain ⟨r, hr0, hrR⟩ := exists_between (lt_min hR hrt)
  set D := ι '' (S ×ˢ {c | OpenCone.radius c < r})
  have hD : IsOpen D := hι.isOpenMap _ (hS.prod (isOpen_Iio.preimage OpenCone.continuous_radius))
  have hDcl : closure D ⊆ tube (closure S) r :=
    closure_minimal (image_mono (prod_mono subset_closure fun c hc => le_of_lt (mem_ofPred.1 hc)))
      (htube hSc r).isClosed
  have hDc : IsCompact (closure D) := (htube hSc r).of_isClosed_subset isClosed_closure hDcl
  have hinR : tube (closure S) r ⊆ tube (closure S) R := image_mono (prod_mono subset_rfl
    fun c hc => (mem_ofPred.1 hc).trans (hrR.trans_le (min_le_left _ _)).le)
  have hdomR : tube (closure S) R ⊆ Odom ∩ OP ∩ (Oid ∪ Aᶜ) := by
    rintro _ ⟨⟨z, c⟩, ⟨hz, hc⟩, rfl⟩
    exact hrA z hz c (le_trans hc (min_le_left _ _))
  set G₁ := (G.restr ((isOpen_interior : IsOpen OP).preimage
    (f := fun p : (ℝ × E) × Y.carrier => (p.1.2, p.2))
      (continuous_fst.snd.prodMk continuous_snd))).clamp with hG₁def
  have hst : ∀ τ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hG₁s : ∀ v ∈ tube (closure S) R, ∀ τ : ℝ, ((τ, v.1), v.2) ∈ G₁.source := fun v hv τ =>
    ⟨((interior_subset (hdomR hv).1.1) _ (hst τ)).1, (hdomR hv).1.2⟩
  have hG₁fn : ∀ (v : E × Y.carrier) (τ : ℝ), G₁.fn ((τ, v.1), v.2) =
      G.fn ((Real.smoothTransition τ, v.1), v.2) := fun _ _ => rfl
  have hG₁0 : G₁.StartsAtId :=
    StartsAtId.clamp (H := G.restr _) fun e y hy => hG e y hy.1
  have hG₁P : ∀ e, P e → G₁.TrivialAt e := fun e he τ y hy =>
    (interior_subset (mem_preimage.1 hy.2) : _) he _ (hst τ)
  have hG₁id : ∀ v ∈ Oid, ∀ τ : ℝ, G₁.fn ((τ, v.1), v.2) = v.2 := fun v hv τ =>
    interior_subset hv _ (hst τ)
  -- the shell, in two parts
  let shell := ι '' (closure S ×ˢ {c | OpenCone.radius c = r})
  have hshellR : shell ⊆ tube (closure S) r :=
    image_mono (prod_mono subset_rfl fun c hc => le_of_eq (mem_ofPred.1 hc))
  have hshell : IsCompact shell :=
    (hSc.prod ((OpenCone.isCompact_radius_le r).of_isClosed_subset
      (isClosed_eq OpenCone.continuous_radius continuous_const)
      fun c hc => le_of_eq (mem_ofPred.1 hc))).image hι.continuous
  obtain ⟨Kid, Cs, hKid, hCs, hKidO, hCsO, hKC⟩ :=
    hshell.binary_compact_cover (isOpen_interior : IsOpen Oid) (isOpen_interior : IsOpen Otr) (by
      rintro _ ⟨⟨z, c⟩, ⟨hz, hc⟩, rfl⟩
      exact hrT z hz c ((mem_ofPred.1 hc).trans_le (hrR.trans_le (min_le_right _ _)).le))
  set A' := (Kid ∪ tube L R) ∪ (A ∩ tube (closure S) R)
  have hA' : IsCompact A' := (hKid.union (htube hLc R)).union ((htube hSc R).inter_left hA)
  have hA'R : A' ⊆ Oid ∩ tube (closure S) R := by
    rintro v ((hv | hv) | hv)
    · exact ⟨hKidO hv, hinR (hshellR (hKC.superset (Or.inl hv)))⟩
    · obtain ⟨⟨z, c⟩, ⟨hz, hc⟩, rfl⟩ := hv
      exact ⟨hrL z hz c (le_trans hc (min_le_right _ _)), _, ⟨hz.1, hc⟩, rfl⟩
    · exact ⟨(hdomR hv.2).2.resolve_right fun h => h hv.1, hv.2⟩
  have hfix : G₁.FixedNear A' := fun v hv => by
    filter_upwards [(isOpen_interior : IsOpen Oid).mem_nhds (hA'R hv).1,
      ((isOpen_interior.inter isOpen_interior : IsOpen (Odom ∩ OP))).mem_nhds
        (hdomR (hA'R hv).2).1] with w hw hw' τ
    exact ⟨⟨((interior_subset hw'.1) _ (hst τ)).1, hw'.2⟩, hG₁id w hw τ⟩
  set W' := Wi ∩ univ ×ˢ punct
  obtain ⟨Θ, hΘ⟩ := hIE.exists_flows hG₁0 hCs (W := W') (hWi.inter (isOpen_univ.prod hpunct'))
    inter_subset_right hA'.isClosed hfix (by
      intro v hv τ hτ
      have hv' := hKC.superset (Or.inr hv)
      refine ⟨hG₁s v (hinR (hshellR hv')) τ, ?_, trivial, ?_⟩
      · rw [hG₁fn]
        exact (interior_subset (hCsO hv) _ (hst τ)).2
      · obtain ⟨⟨z, c⟩, ⟨-, hc⟩, rfl⟩ := hv'
        show G₁.fn _ ∈ punct
        rw [hG₁fn]
        refine (interior_subset (hdomR (hinR (hshellR (hKC.superset (Or.inr hv))))).1.1 _
          (hst τ)).2 ((hmem_punct _).2 fun h => ?_)
        rw [mem_ofPred, show c = OpenCone.apex from h, OpenCone.radius_apex] at hc
        exact hr0.ne hc)
  have hfr : ∀ v ∈ closure D, v ∉ D → v ∈ Cs ∨ v ∈ A' := by
    intro v hv hv'
    obtain ⟨⟨z, c⟩, ⟨hz, hc⟩, rfl⟩ := hDcl hv
    rcases (mem_ofPred.1 hc).lt_or_eq with hc' | hc'
    · exact Or.inr (Or.inl (Or.inr ⟨(z, c), ⟨⟨hz, fun hzS => hv' ⟨(z, c), ⟨hzS, hc'⟩, rfl⟩⟩,
        (mem_ofPred.1 hc).trans (hrR.trans_le (min_le_left _ _)).le⟩, rfl⟩))
    · exact (hKC.subset ⟨(z, c), ⟨hz, hc'⟩, rfl⟩).elim (fun h => Or.inr (Or.inl (Or.inl h)))
        Or.inl
  have himg := fun {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) =>
    image_eq_of_eqOn_frontier hG₁0 hΘ.startsAtId hΘ.isMove hD hDc
      (fun v hv τ _ => hG₁s v (hinR (hDcl hv)) τ) (fun v hv hv' σ hσ => by
        rcases hfr v hv hv' with h | h
        · exact ((hΘ.exact_near v h).self_of_nhds σ hσ).2.symm
        · exact (hG₁id v (hA'R h).1 σ).trans (hΘ.fixed σ v h).self_of_nhds.symm) hτ
  -- glue over all times
  let π : (ℝ × E) × Y.carrier → E × Y.carrier := fun p => (p.1.2, p.2)
  have hπ : Continuous π := continuous_fst.snd.prodMk continuous_snd
  set O := (π ⁻¹' closure D)ᶜ ∪ interior {p | G₁.clamp.fn p = Θ.clamp.fn p}
  have hO : IsOpen O := (isClosed_closure.preimage hπ).isOpen_compl.union isOpen_interior
  have hDO : (univ : Set ((ℝ × E) × Y.carrier)) ⊆ π ⁻¹' D ∪ O := by
    rintro ⟨⟨τ, e⟩, y⟩ -
    by_cases hp : (e, y) ∈ closure D
    · by_cases hp' : (e, y) ∈ D
      · exact Or.inl hp'
      refine Or.inr (Or.inr (mem_interior_iff_mem_nhds.2 ?_))
      rcases hfr _ hp hp' with h | h
      · filter_upwards [(hπ.tendsto ((τ, e), y)).eventually (hΘ.exact_near _ h)] with p hp
        exact (hp _ (hst p.1.1)).2.symm
      · have hc : Tendsto (fun p : (ℝ × E) × Y.carrier =>
            ((Real.smoothTransition p.1.1, p.1.2), p.2)) (𝓝 ((τ, e), y))
            (𝓝 ((Real.smoothTransition τ, e), y)) :=
          (((Real.smoothTransition.continuous.comp continuous_fst.fst).prodMk
            continuous_fst.snd).prodMk continuous_snd).tendsto' _ _ rfl
        filter_upwards [hc.eventually (hΘ.fixed _ (e, y) h), (hπ.tendsto ((τ, e), y)).eventually
          ((isOpen_interior : IsOpen Oid).mem_nhds (hA'R h).1)] with p hp hp'
        exact (hG₁id _ hp' _).trans hp.symm
    · exact Or.inr (Or.inl hp)
  obtain ⟨Φ, hΦ, hΦD, hΦO⟩ := exists_isMove_piecewise (G := G₁.clamp)
    (hΘ.isMove.pullback _ : Θ.clamp.IsMove) (hD.preimage hπ) hO hDO
    (fun p hp => hG₁s (π p) (hinR (hDcl (subset_closure hp))) _)
    (fun p hp => hp.2.elim (fun h => absurd (subset_closure (show π p ∈ D from hp.1)) h)
      fun h => (interior_subset h :)) (by
      refine Set.ext fun ⟨⟨τ, e⟩, y⟩ => ⟨?_, ?_⟩
      all_goals
        rintro ⟨⟨⟨τ', e'⟩, y'⟩, hp, hpe⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hpe
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      · obtain ⟨⟨e'', y''⟩, hv, hve⟩ := (himg (hst τ')).subset ⟨(e', y'), hp, rfl⟩
        obtain ⟨h3, h4⟩ := Prod.mk.inj hve
        obtain rfl : e'' = e' := h3
        exact ⟨((τ', e''), y''), hv, Prod.ext rfl (h4.trans h2)⟩
      · obtain ⟨⟨e'', y''⟩, hv, hve⟩ := (himg (hst τ')).superset ⟨(e', y'), hp, rfl⟩
        obtain ⟨h3, h4⟩ := Prod.mk.inj hve
        obtain rfl : e'' = e' := h3
        exact ⟨((τ', e''), y''), hv, Prod.ext rfl (h4.trans h2)⟩)
  have hsplit : ∀ p, (π p ∈ D ∧ Φ.fn p = G₁.clamp.fn p) ∨
      (p ∈ O ∧ Φ.fn p = Θ.clamp.fn p) := fun p =>
    (hDO (mem_univ p)).imp (fun h => ⟨h, hΦD h⟩) fun h => ⟨h, hΦO h⟩
  have hD' : D ⊆ tube (closure S) R := subset_closure.trans (hDcl.trans hinR)
  refine ⟨r, hr0, Φ, hΦ, fun e y _ => ?_, fun z hz c hc τ => ?_, fun τ v hv => ?_,
    fun τ v hv => ?_, fun e he τ y _ => ?_, fun p hp => ?_⟩
  · rcases hsplit ((0, e), y) with ⟨h1, h2⟩ | ⟨-, h2⟩
    · rw [h2]
      exact hG₁0.clamp e y (hG₁s (e, y) (hD' h1) _)
    · rw [h2]
      exact hΘ.startsAtId.clamp e y (hΘ.isMove.mem_source _)
  · have hp : ι (z, c) ∈ D := ⟨(z, c), ⟨hz, hc⟩, rfl⟩
    exact ⟨((hG₁s _ (hD' hp) _) : _).1, hΦD (show π ((τ, z.1), φ.map (z.2, c)) ∈ D from hp)⟩
  · rcases hsplit ((τ, v.1), v.2) with ⟨h1, h2⟩ | ⟨-, h2⟩
    · rw [h2]
      obtain ⟨⟨z, c⟩, ⟨hz, hc⟩, hzc⟩ := h1
      have hvz : v = ι (z, c) := hzc.symm
      rcases hrT z (subset_closure hz) c ((mem_ofPred.1 hc).le.trans
        (hrR.trans_le (min_le_right _ _)).le) with h | h
      · exact hvz ▸ hG₁id _ h _
      · obtain ⟨hs, hw, -⟩ := interior_subset h 0 (left_mem_Icc.2 zero_le_one)
        rw [hG _ _ hs] at hw
        exact absurd (hvz ▸ hw) hv
    · rw [h2]
      exact hΘ.eq_self _ v fun h => hv h.1.1
  · by_cases hvR : v ∈ tube (closure S) R
    · have hA'v : v ∈ A' := Or.inr ⟨hv, hvR⟩
      have hc : Tendsto (fun p : (ℝ × E) × Y.carrier =>
          ((Real.smoothTransition p.1.1, p.1.2), p.2)) (𝓝 ((τ, v.1), v.2))
          (𝓝 ((Real.smoothTransition τ, v.1), v.2)) :=
        (((Real.smoothTransition.continuous.comp continuous_fst.fst).prodMk
          continuous_fst.snd).prodMk continuous_snd).tendsto' _ _ rfl
      filter_upwards [hc.eventually (hΘ.fixed _ v hA'v), (hπ.tendsto ((τ, v.1), v.2)).eventually
        ((isOpen_interior : IsOpen Oid).mem_nhds (hA'R hA'v).1)] with p hp hp'
      rcases hsplit p with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2.trans (hG₁id _ hp' _)
      · exact h2.trans hp
    · filter_upwards [(hπ.tendsto ((τ, v.1), v.2)).eventually
        ((htube hSc R).isClosed.isOpen_compl.mem_nhds hvR)] with p hp
      rcases hsplit p with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd (hD' h1) hp
      · refine h2.trans (hΘ.eq_self _ (π p) fun h => hp ?_)
        obtain ⟨⟨z, c⟩, ⟨hz, hc⟩, hzc⟩ := h.1.2
        exact ⟨(z, c), ⟨subset_closure hz, (mem_ofPred.1 hc).le⟩, hzc⟩
  · rcases hsplit ((τ, e), y) with ⟨h1, h2⟩ | ⟨-, h2⟩
    · rw [h2]
      exact (hG₁P e he).clamp τ y (hG₁s (e, y) (hD' h1) _)
    · rw [h2]
      exact hΘ.trivial e (hG₁P e he) _ y (hΘ.isMove.mem_source _)
  · rcases hsplit p with ⟨h1, h2⟩ | ⟨-, h2⟩
    · rw [h2]
      obtain ⟨⟨z, c⟩, ⟨hz, -⟩, hzc⟩ := h1
      obtain ⟨hz1, hz2⟩ := Prod.mk.inj hzc
      have hc0 : c = OpenCone.apex := by
        by_contra hc0
        exact hp (hz2 ▸ (hmem_punct (z.2, c)).2 hc0)
      subst hc0
      obtain ⟨q, hq, -⟩ := hloc z hz _ (hst (Real.smoothTransition p.1.1))
      show G.fn ((Real.smoothTransition (Real.smoothTransition p.1.1), p.1.2), p.2) ∉ punct
      rw [← hz1, ← hz2, hq, hmem_punct]
      exact fun h => h rfl
    · rw [h2]
      intro h
      refine hp ?_
      rwa [clamp_fn, hΘ.eq_self _ (π p) fun hW => hp hW.2.2] at h

end Topology
