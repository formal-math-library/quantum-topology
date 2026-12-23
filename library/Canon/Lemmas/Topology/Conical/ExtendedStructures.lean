/-
Conically smooth structures which extend one on an open part.
-/
import Canon.Lemmas.Topology.Conical.AtlasOfBasics

/-!
# Extensions of conically smooth structures

Let an open part of a stratified space `X` be conically smooth.  Suppose that the points outside it
are in the cone-loci of parametrisations of open parts of `X` by basics, which off the cone-locus
are compatible with the charts of the open part and along it with each other.  Then all these
belong to the atlas of one conically smooth structure of `X`.

## Main definitions

* `Topology.IsChartNear`: a map of a basic is a chart of a given space, near a point.

## Main results

* `Topology.ConicallySmoothStructure.exists_extension`.
-/

open Set Filter

noncomputable section

namespace Topology

variable {Y : ConicallySmoothStratifiedSpace} {M : Type} {ι : Y.carrier → M}
  {K L : StratifiedSpace.{0}} {a : ConicallySmoothStructure K} {b : ConicallySmoothStructure L}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `Y` be a conically smooth part of a space.  The map `φ` of a basic into the space is a chart
of `Y` near the point `z`, up to a conically smooth isomorphism of the basics. -/
def IsChartNear (ι : Y.carrier → M) (a : ConicallySmoothStructure K)
    (φ : E × OpenCone K.carrier → M) (z : E × OpenCone K.carrier) : Prop :=
  ∃ χ ∈ Y.charts, ∃ V g g', IsOpen V ∧ z ∈ V ∧
    conicallySmoothLevel.SmoothOn a χ.str E (EuclideanSpace ℝ (Fin χ.dim)) V g ∧
    conicallySmoothLevel.SmoothOn χ.str a (EuclideanSpace ℝ (Fin χ.dim)) E (g '' V) g' ∧
    ∀ y ∈ V, ι (χ.map (g y)) = φ y ∧ g' (g y) = y

/-- To be a chart near a point does not depend on a conically smooth change of the basic. -/
theorem isChartNear_comp_iff {σ : E × OpenCone K.carrier → F × OpenCone L.carrier}
    (hσ : conicallySmoothLevel.IsSmoothOpenEmbedding a b E F σ) {φ : F × OpenCone L.carrier → M}
    {w : E × OpenCone K.carrier} : IsChartNear ι a (φ ∘ σ) w ↔ IsChartNear ι b φ (σ w) := by
  have : Nonempty (E × OpenCone K.carrier) := ⟨w⟩
  have hi := Function.leftInverse_invFun hσ.1.injective
  constructor
  · rintro ⟨χ, hχ, V, g, g', hV, hw, hg, hg', h⟩
    refine ⟨χ, hχ, σ '' V, g ∘ Function.invFun σ, σ ∘ g', hσ.1.isOpenMap V hV, ⟨w, hw, rfl⟩,
      hg.comp ((hσ.2.2 _ hi).mono (image_subset_range σ V)) ?_,
      (hσ.2.1.comp hg' (mapsTo_univ _ _)).mono ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rwa [hi]
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, congrArg g (hi y).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      simp only [Function.comp_apply, hi y]
      exact ⟨(h y hy).1, congrArg σ (h y hy).2⟩
  · rintro ⟨χ, hχ, V, g, g', hV, hw, hg, hg', h⟩
    refine ⟨χ, hχ, σ ⁻¹' V, g ∘ σ, Function.invFun σ ∘ g', hV.preimage hσ.1.continuous, hw,
      hg.comp (hσ.2.1.mono (subset_univ _)) fun y hy => hy, (hσ.2.2 _ hi).comp (hg'.mono ?_) ?_,
      fun y hy => ⟨(h _ hy).1, ?_⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨σ y, hy, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, (h _ hy).2.symm⟩
    · simp only [Function.comp_apply, (h _ hy).2, hi y]

/-- The chart of a basic off its cone-locus given by a chart of the link is a conically smooth
isomorphism onto its image. -/
theorem ConicallySmoothStructure.isSmoothOpenEmbedding_coneChart (a : ConicallySmoothStructure K)
    {η : BasicChart ConicallySmoothStructure K} (hη : η ∈ a.charts) :
    conicallySmoothLevel.IsSmoothOpenEmbedding η.str a (E × ℝ × EuclideanSpace ℝ (Fin η.dim)) E
      (η.coneChart E) := by
  refine ⟨isOpenEmbedding_coneChart η (a.isOpenEmbedding_map hη) E, smoothOn_coneChart a hη E univ,
    fun h hh => ?_⟩
  have hid := smoothOn_id a E univ
  rw [ConicalLevel.SmoothOn.eq_1] at hid
  refine (hid.2.2.2 η hη h ?_).mono fun y hy => ⟨trivial, hy⟩
  rintro _ ⟨-, y, rfl⟩
  exact congrArg _ (hh y)

/-- A map between two maps of basics into a space is conically smooth near a point if these are
charts of the same part of the space near this point and near its image. -/
theorem IsChartNear.exists_smoothOn (hι : Function.Injective ι) {φ : E × OpenCone K.carrier → M}
    {φ' : F × OpenCone L.carrier → M} {f : E × OpenCone K.carrier → F × OpenCone L.carrier}
    {U : Set (E × OpenCone K.carrier)} (hf : ContinuousOn f U) (he : EqOn (φ' ∘ f) φ U)
    {z : E × OpenCone K.carrier} (hz : z ∈ U) (h : IsChartNear ι a φ z)
    (h' : IsChartNear ι b φ' (f z)) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ conicallySmoothLevel.SmoothOn a b E F (U ∩ W) f := by
  obtain ⟨χ, hχ, V, g, g', hV, hzV, hg, -, h⟩ := h
  obtain ⟨χ', hχ', V', k, k', hV', hzV', -, hk', h'⟩ := h'
  obtain ⟨W, hW, hWf⟩ := continuousOn_iff'.1 hf V' hV'
  have hV'W (y) (hy : y ∈ U ∩ (V ∩ W)) : f y ∈ V' := (hWf.superset ⟨hy.2.2, hy.1⟩).1
  have : Nonempty (EuclideanSpace ℝ (Fin χ'.dim) × OpenCone χ'.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have hχf (y) (hy : y ∈ U ∩ (V ∩ W)) : χ'.map (k (f y)) = χ.map (g y) :=
    hι (((h' _ (hV'W y hy)).1.trans (he hy.1)).trans (h y hy.2.1).1.symm)
  have ht (y) (hy : y ∈ U ∩ (V ∩ W)) : Function.invFun χ'.map (χ.map (g y)) = k (f y) :=
    hχf y hy ▸ Function.leftInverse_invFun (Y.str.isOpenEmbedding_map hχ').injective _
  refine ⟨V ∩ W, hV.inter hW, ⟨hzV, (hWf.subset ⟨hzV', hz⟩).1⟩, ?_⟩
  have h₁ := (smoothOn_transition Y.str hχ hχ' (Function.invFun χ'.map ∘ χ.map)
    (g '' (U ∩ (V ∩ W))) ?_).comp (hg.mono fun y hy => hy.2.1) (mapsTo_image _ _)
  · refine (hk'.comp h₁ fun y hy => ⟨f y, hV'W y hy, (ht y hy).symm⟩).congr fun y hy => ?_
    exact ((congrArg k' (ht y hy)).trans (h' _ (hV'W y hy)).2).symm
  · rintro _ ⟨y, hy, rfl⟩
    exact (congrArg χ'.map (ht y hy)).trans (hχf y hy)

/-- A map between two maps of basics into a space is conically smooth if off the cone-locus they are
charts of a part of the space and along the cone-locus it is `C^k` for every `k`. -/
theorem smoothOn_of_isChartNear (hι : Function.Injective ι) {φ : E × OpenCone K.carrier → M}
    {φ' : F × OpenCone L.carrier → M} {f : E × OpenCone K.carrier → F × OpenCone L.carrier}
    {U : Set (E × OpenCone K.carrier)} (he : EqOn (φ' ∘ f) φ U)
    (hk : ∀ k, ConicallyContDiffAlong k E F U f)
    (hf : ∀ z ∈ U, (f z).2 = OpenCone.apex ↔ z.2 = OpenCone.apex)
    (h : ∀ z ∈ U, z.2 ≠ OpenCone.apex → IsChartNear ι a φ z)
    (h' : ∀ z ∈ U, (f z).2 ≠ OpenCone.apex → IsChartNear ι b φ' (f z)) :
    conicallySmoothLevel.SmoothOn a b E F U f := by
  have hs (z) (hz : z ∈ U) (hz' : z.2 ≠ OpenCone.apex) :=
    (h z hz hz').exists_smoothOn hι (hk 0).continuousOn he hz (h' z hz (mt (hf z hz).1 hz'))
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨(hk 0).continuousOn, fun p _ _ => ⟨univ, isOpen_univ, trivial, fun k =>
    (hk k).mono inter_subset_left⟩, fun η hη => .of_local fun y hy => ?_,
      fun χ hχ k hk' => .of_local fun z hz => ?_⟩
  · obtain ⟨W, hW, hyW, hsW⟩ := hs _ hy (η.snd_coneChart_ne_apex y)
    exact ⟨η.coneChart E ⁻¹' W, hW.preimage (isOpenEmbedding_coneChart η
      (a.isOpenEmbedding_map hη) E).continuous, hyW,
        hsW.comp (smoothOn_coneChart a hη E _) fun y hy => hy⟩
  · obtain ⟨W, hW, hzW, hsW⟩ := hs z hz.1 fun h => by
      obtain ⟨y, hy⟩ := hz.2
      exact χ.snd_coneChart_ne_apex y (hy ▸ (hf z hz.1).2 h)
    rw [ConicalLevel.SmoothOn.eq_1] at hsW
    exact ⟨W, hW, hzW, (hsW.2.2.2 χ hχ k fun y hy => hk' ⟨hy.1.1, hy.2⟩).mono
      fun y hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

/-- **Extension of a conically smooth structure.** Let `Y` be an open part of `X`, and let the
points outside `Y` be in the cone-loci of the parametrisations `ψ b` of open parts of `X` by open
parts of basics.  If these are charts of `Y` off the cone-locus and the changes between them are
`C^k` along the cone-locus for every `k`, then `X` has a conically smooth structure whose atlas
contains the charts of `Y` and the restrictions of the `ψ b` to basics. -/
theorem ConicallySmoothStructure.exists_extension {X : StratifiedSpace.{0}} {r : ℕ∞}
    (hr : X.HasRank r) {Y : ConicallySmoothStratifiedSpace} (hY : Y.rank ≤ r)
    {ι : Y.carrier → X.carrier}
    (hι : IsStratifiedOpenEmbedding Y.toStratifiedSpace.strat X.strat ι)
    {B : Type} {n : B → ℕ} {L : B → ConicallySmoothStratifiedSpace}
    [∀ b, CompactSpace (L b).carrier] (hL : ∀ b, (L b).rank < r)
    {O : ∀ b, Set (EuclideanSpace ℝ (Fin (n b)) × OpenCone (L b).carrier)}
    {ψ : ∀ b, EuclideanSpace ℝ (Fin (n b)) × OpenCone (L b).carrier → X.carrier}
    (hO : ∀ b, IsOpen (O b)) (hψ : ∀ b, IsOpenEmbedding ((O b).domRestrict (ψ b)))
    (hst : ∀ b, ∃ base : C(WithUpper (WithBot (L b).toStratifiedSpace.poset), WithUpper X.poset),
      InjOn base (range (L b).toStratifiedSpace.openConeStrat) ∧
        ∀ z ∈ O b, X.strat (ψ b z) = base ((L b).toStratifiedSpace.openConeStrat z.2))
    (hcov : ∀ x ∉ range ι, ∃ b, x ∈ ψ b '' O b)
    (hloc : ∀ b, ∀ z ∈ O b, ψ b z ∈ range ι ↔ z.2 ≠ OpenCone.apex)
    (hoff : ∀ b, ∀ z ∈ O b, z.2 ≠ OpenCone.apex → IsChartNear ι (L b).str (ψ b) z)
    (hk : ∀ b b' g, (∀ z ∈ O b, ψ b z ∈ ψ b' '' O b' → g z ∈ O b' ∧ ψ b' (g z) = ψ b z) →
      ∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin (n b))) (EuclideanSpace ℝ (Fin (n b')))
        {z ∈ O b | ψ b z ∈ ψ b' '' O b'} g) :
    ∃ a : ConicallySmoothStructure X,
      (∀ χ ∈ Y.charts, (⟨χ.dim, χ.link, χ.str, ι ∘ χ.map⟩ :
        BasicChart ConicallySmoothStructure X) ∈ a.charts) ∧
      ∀ b (m : ℕ) (K : ConicallySmoothStratifiedSpace)
        (σ : EuclideanSpace ℝ (Fin m) × OpenCone K.carrier →
          EuclideanSpace ℝ (Fin (n b)) × OpenCone (L b).carrier), CompactSpace K.carrier →
        K.rank < r → conicallySmoothLevel.IsSmoothOpenEmbedding K.str (L b).str _ _ σ →
        IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat _ K.toStratifiedSpace)
          (StratifiedSpace.basicStrat _ (L b).toStratifiedSpace) σ → range σ ⊆ O b →
        (⟨m, K.toStratifiedSpace, K.str, ψ b ∘ σ⟩ :
          BasicChart ConicallySmoothStructure X) ∈ a.charts := by
  let A : Set (BasicChart ConicallySmoothStructure X) :=
    {φ | (∃ χ ∈ Y.charts, φ = ⟨χ.dim, χ.link, χ.str, ι ∘ χ.map⟩) ∨
      ∃ (b : B) (m : ℕ) (K : ConicallySmoothStratifiedSpace)
        (σ : EuclideanSpace ℝ (Fin m) × OpenCone K.carrier →
          EuclideanSpace ℝ (Fin (n b)) × OpenCone (L b).carrier), CompactSpace K.carrier ∧
        K.rank < r ∧ conicallySmoothLevel.IsSmoothOpenEmbedding K.str (L b).str _ _ σ ∧
        IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat _ K.toStratifiedSpace)
          (StratifiedSpace.basicStrat _ (L b).toStratifiedSpace) σ ∧ range σ ⊆ O b ∧
        φ = ⟨m, K.toStratifiedSpace, K.str, ψ b ∘ σ⟩}
  have hinj (b) : InjOn (ψ b) (O b) := fun z hz z' hz' h =>
    congrArg Subtype.val ((hψ b).injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨z', hz'⟩) h)
  have h₁ (φ) (hφ : φ ∈ A) : CompactSpace φ.link.carrier ∧
      (∃ c : LTSeries X.poset, c.length = φ.str.1) ∧ IsStratifiedOpenEmbedding
        (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map := by
    rcases hφ with ⟨χ, hχ, rfl⟩ | ⟨b, m, K, σ, hK, hKr, hσ, hσs, hσO, rfl⟩
    · exact ⟨Y.str.compactSpace_link hχ, hr.exists_length_eq ((Y.str.rank_lt_of_mem hχ).trans_le hY),
        hι.comp (Y.str.isStratifiedOpenEmbedding_map hχ)⟩
    · have hψσ : IsOpenEmbedding (ψ b ∘ σ) := (hψ b).comp (f := codRestrict σ (O b) fun w =>
        hσO ⟨w, rfl⟩) (.of_comp _ (hO b).isOpenEmbedding_subtypeVal hσ.1)
      obtain ⟨-, F, hF, hFi⟩ := hσs
      obtain ⟨base, hbase, hb⟩ := hst b
      have hFs (w) : (L b).toStratifiedSpace.openConeStrat (σ w).2 =
          F.base (K.toStratifiedSpace.openConeStrat w.2) := hF ▸ F.comm w
      refine ⟨hK, hr.exists_length_eq hKr, hψσ, ⟨⟨ψ b ∘ σ, hψσ.continuous⟩, base.comp F.base, fun w =>
        (hb _ (hσO ⟨w, rfl⟩)).trans (congrArg base (hFs w))⟩, rfl, hbase.comp hFi ?_⟩
      rintro _ ⟨w, rfl⟩
      exact ⟨_, hFs w⟩
  have hnear (φ) (hφ : φ ∈ A) (w) (hw : φ.map w ∈ range ι) : IsChartNear ι φ.str φ.map w := by
    rcases hφ with ⟨χ, hχ, rfl⟩ | ⟨b, m, K, σ, hK, hKr, hσ, hσs, hσO, rfl⟩
    · exact ⟨χ, hχ, univ, id, id, isOpen_univ, trivial, smoothOn_id _ _ _, smoothOn_id _ _ _,
        fun y _ => ⟨rfl, rfl⟩⟩
    · exact (isChartNear_comp_iff hσ).2 (hoff b _ (hσO ⟨w, rfl⟩) ((hloc b _ (hσO ⟨w, rfl⟩)).1 hw))
  have hT (φ) (hφ : φ ∈ A) (φ') (hφ' : φ' ∈ A) (f U) (he : EqOn (φ'.map ∘ f) φ.map U) :
      conicallySmoothLevel.SmoothOn φ.str φ'.str (EuclideanSpace ℝ (Fin φ.dim))
        (EuclideanSpace ℝ (Fin φ'.dim)) U f := by
    refine .of_local fun z hz => ?_
    by_cases hzι : φ.map z ∈ range ι
    · exact (hnear φ hφ z hzι).exists_smoothOn hι.1.injective
        ((h₁ φ' hφ').2.2.1.isInducing.continuousOn_iff.2
          ((h₁ φ hφ).2.2.1.continuous.continuousOn.congr he)) he hz
        (hnear φ' hφ' (f z) (mem_of_eq_of_mem (he hz) hzι))
    rcases hφ with ⟨χ, hχ, rfl⟩ | ⟨b, m, K, σ, hK, hKr, hσ, hσs, hσO, rfl⟩
    · exact absurd ⟨_, rfl⟩ hzι
    rcases hφ' with ⟨χ, hχ, rfl⟩ | ⟨b', m', K', σ', hK', hKr', hσ', hσs', hσO', rfl⟩
    · exact absurd ⟨_, he hz⟩ hzι
    have : Nonempty (EuclideanSpace ℝ (Fin (n b')) × OpenCone (L b').carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have : Nonempty (EuclideanSpace ℝ (Fin m') × OpenCone K'.carrier) := ⟨(0, OpenCone.apex)⟩
    let T := Function.invFunOn (ψ b') (O b') ∘ ψ b
    have hT (z) (_ : z ∈ O b) (hz' : ψ b z ∈ ψ b' '' O b') : T z ∈ O b' ∧ ψ b' (T z) = ψ b z :=
      ⟨Function.invFunOn_mem hz', Function.invFunOn_eq hz'⟩
    have hTs : conicallySmoothLevel.SmoothOn (L b).str (L b').str _ _
        {z ∈ O b | ψ b z ∈ ψ b' '' O b'} T := by
      have hapex (z) (hz : z ∈ {z ∈ O b | ψ b z ∈ ψ b' '' O b'}) :
          (T z).2 = OpenCone.apex ↔ z.2 = OpenCone.apex := by
        obtain ⟨h, h'⟩ := hT z hz.1 hz.2
        exact not_iff_not.1 ((h' ▸ hloc b' _ h).symm.trans (hloc b z hz.1))
      exact smoothOn_of_isChartNear hι.1.injective (fun z hz => (hT z hz.1 hz.2).2) (hk b b' T hT)
        hapex (fun z hz => hoff b z hz.1) fun z hz => hoff b' _ (hT z hz.1 hz.2).1
    have hi := Function.leftInverse_invFun hσ'.1.injective
    have hTσ (w) (hw : w ∈ U) : T (σ w) = σ' (f w) := by
      have hw' : ψ b (σ w) ∈ ψ b' '' O b' := ⟨_, hσO' ⟨f w, rfl⟩, he hw⟩
      exact hinj b' (hT _ (hσO ⟨w, rfl⟩) hw').1 (hσO' ⟨f w, rfl⟩)
        ((hT _ (hσO ⟨w, rfl⟩) hw').2.trans (he hw).symm)
    refine ⟨univ, isOpen_univ, trivial, ?_⟩
    rw [inter_univ]
    refine ((hσ'.2.2 _ hi).comp (hTs.comp (hσ.2.1.mono (subset_univ U)) fun w hw =>
      ⟨hσO ⟨w, rfl⟩, _, hσO' ⟨f w, rfl⟩, he hw⟩) fun w hw => ⟨f w, (hTσ w hw).symm⟩).congr
        fun w hw => ?_
    exact ((congrArg _ (hTσ w hw)).trans (hi _)).symm
  have h₂ (x) (N : Set X.carrier) (hx : x ∈ N) (hN : IsOpen N) :
      ∃ φ ∈ A, x ∈ range φ.map ∧ range φ.map ⊆ N := by
    by_cases hxι : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hxι
      obtain ⟨_, ⟨χ, hχ, rfl⟩, hy, hχN⟩ := Y.str.isConicallySmoothAtlas_charts.2.1.2.1
        |>.exists_subset_of_mem_open (show y ∈ ι ⁻¹' N from hx) (hN.preimage hι.1.continuous)
      refine ⟨_, .inl ⟨χ, hχ, rfl⟩, ?_, ?_⟩
      · obtain ⟨z, rfl⟩ := hy
        exact ⟨z, rfl⟩
      · rintro _ ⟨z, rfl⟩
        exact hχN ⟨z, rfl⟩
    · obtain ⟨b, z, hz, rfl⟩ := hcov x hxι
      have hψb : ContinuousOn (ψ b) (O b) :=
        continuousOn_iff_continuous_domRestrict.2 (hψ b).continuous
      obtain ⟨m, K, a, σ, hK, ha, hσ, hσs, hzσ, hσN⟩ :=
        (L b).str.exists_isSmoothOpenEmbedding_subset (hψb.isOpen_inter_preimage (hO b) hN) ⟨hz, hx⟩
      refine ⟨_, .inr ⟨b, m, ⟨K, a⟩, σ, hK, ha.trans_lt (hL b), hσ, hσs,
        fun w hw => (hσN hw).1, rfl⟩, ?_, ?_⟩
      · obtain ⟨w, rfl⟩ := hzσ
        exact ⟨w, rfl⟩
      · rintro _ ⟨w, rfl⟩
        exact (hσN ⟨w, rfl⟩).2
  choose φ hφ hx using fun x => h₂ x univ trivial isOpen_univ
  have hX : IsCZeroStratified X := by
    refine isCZeroStratified_of_basics φ (fun x => (h₁ _ (hφ x)).1)
      (fun x => (h₁ _ (hφ x)).2.2.1) (fun x => (hx x).1) fun x z z' => ?_
    obtain ⟨-, F, hF, hFi⟩ := (h₁ _ (hφ x)).2.2
    have hst (z) : X.strat ((φ x).map z) = F.base ((φ x).link.openConeStrat z.2) := hF ▸ F.comm z
    rw [hst, hst]
    exact ⟨fun h => hFi (mem_range_self z) (mem_range_self z') h, congrArg F.base⟩
  obtain ⟨a, ha⟩ := exists_subset_charts hr hX h₁
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (forall_mem_image.2 fun φ hφ => (h₁ φ hφ).2.2.1.isOpen_range) fun x N hx hN =>
        let ⟨φ, hφ, h⟩ := h₂ x N hx hN
        ⟨_, mem_image_of_mem _ hφ, h⟩)
    fun φ hφ φ' hφ' f hf => ⟨.of_comp f (h₁ φ' hφ').2.2.1 (hf ▸ (h₁ φ hφ).2.2.1),
      hT φ hφ φ' hφ' f univ fun z _ => congrFun hf z, fun h hh => hT φ' hφ' φ hφ h _ <|
        forall_mem_range.2 fun z => (congrArg φ.map (hh z)).trans (congrFun hf z).symm⟩
  exact ⟨a, fun χ hχ => ha (.inl ⟨χ, hχ, rfl⟩), fun b m K σ hK hKr hσ hσs hσO =>
    ha (.inr ⟨b, m, K, σ, hK, hKr, hσ, hσs, hσO, rfl⟩)⟩

end Topology
