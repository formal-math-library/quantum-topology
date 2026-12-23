/-
Examples of conically smooth stratified spaces.
-/
import Canon.Lemmas.Topology.Conical.Radial
import Canon.Lemmas.Topology.Stratified.OneStratum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Euclidean spaces, finite sets and cones on finite sets

The empty space, the Euclidean spaces and the finite discrete sets with one stratum, and the open
cones on finite sets (the half-line with its end, the line stratified at a point) with conically
smooth structures.

## Main definitions

* `Topology.Conical.emptySpace`, `.euclidean n`, `.finiteSet K`, `.coneFiniteSet K`.
* `Topology.Conical.ballChart`, `.pointChart`, `.coneBallChart`, `.legChart`.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology.Conical

open ConicalLevel OpenPartialHomeomorph

/-! ### The empty space -/

/-- The atlas of the empty space. -/
def emptyAtlas : (upTo 0).Atlas 0 StratifiedSpace.empty :=
  ⟨∅, .of_nat (m := 0) fun n =>
      ⟨fun ⟨c, _⟩ => PEmpty.elim (c.toFun 0), fun h => absurd h (Nat.not_lt_zero n)⟩,
    .empty,
    ⟨⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
        TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
          (by rintro _ ⟨_, h, -⟩; exact h.elim) (fun x => PEmpty.elim x),
        fun _ h => h.elim⟩,
      fun _ _ _ φ _ => φ.str.elim⟩⟩

/-- The empty conically smooth stratified space. -/
def emptySpace : ConicallySmoothStratifiedSpace :=
  ⟨StratifiedSpace.empty, 0, emptyAtlas⟩

/-- The structure of the empty link in rank less than `1`. -/
def emptyLink₁ : (upTo 1).Str StratifiedSpace.empty :=
  .inr emptyAtlas

instance : IsEmpty StratifiedSpace.empty.carrier := inferInstanceAs (IsEmpty PEmpty)
instance : CompactSpace StratifiedSpace.empty.carrier := inferInstanceAs (CompactSpace PEmpty)
instance : Subsingleton (WithBot StratifiedSpace.empty.poset) :=
  inferInstanceAs (Subsingleton (WithBot PEmpty))

/-- A hom from a basic with empty link, which has one stratum. -/
def homOfEmptyLink {X P : Type} [TopologicalSpace X] [PartialOrder P] (t : C(X, WithUpper P))
    (n : ℕ) (f : C(EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier, X))
    (p : WithUpper P) (hf : ∀ x, t (f x) = p) :
    StratifiedHom (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin n)) StratifiedSpace.empty) t :=
  ⟨f, ⟨fun _ => p, continuous_const⟩, hf⟩

theorem isStratifiedOpenEmbedding_of_emptyLink {X P : Type} [TopologicalSpace X] [PartialOrder P]
    {t : C(X, WithUpper P)} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier → X}
    (hf : IsOpenEmbedding f) (p : WithUpper P) (hp : ∀ x, t (f x) = p) :
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin n)) StratifiedSpace.empty) t f :=
  ⟨hf, homOfEmptyLink t n ⟨f, hf.continuous⟩ p hp, rfl, fun a _ b _ _ =>
    show WithUpper.toUpper (WithUpper.ofUpper a) = WithUpper.toUpper (WithUpper.ofUpper b) by
      rw [Subsingleton.elim (WithUpper.ofUpper a) (WithUpper.ofUpper b)]⟩

/-- An open embedding between Euclidean spaces which is smooth with smooth inverse is a conically
smooth isomorphism onto its image. -/
theorem isSmoothOpenEmbedding_emptyLink {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin m) × OpenCone StratifiedSpace.empty.carrier →
      EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier}
    (hg : IsOpenEmbedding g) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hf : ∀ x, (g x).1 = f x.1) (hfd : ContDiff ℝ (⊤ : ℕ∞) f) (hf' : ∀ p, f' (f p) = p)
    (hfd' : ContDiffOn ℝ (⊤ : ℕ∞) f' (range f)) :
    (upTo 1).IsSmoothOpenEmbedding emptyLink₁ emptyLink₁ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) g := by
  rw [← isSmoothOpenEmbedding_toStructure]
  refine ⟨hg, ?_, fun h hh => ?_⟩
  · exact smoothOn_of_contDiffOn _ _ isOpen_univ (hfd.contDiffOn.congr fun p _ => hf (p, _))
  · have hset : {q | (q, OpenCone.apex) ∈ range g} = range f := by
      ext q
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x.1, (hf x).symm.trans (congrArg Prod.fst hx)⟩
      · rintro ⟨p, rfl⟩
        exact ⟨(p, OpenCone.apex), Prod.ext (hf _) (Subsingleton.elim _ _)⟩
    refine smoothOn_of_contDiffOn _ _ hg.isOpen_range ?_
    rw [hset]
    refine hfd'.congr fun q ⟨p, hp⟩ => ?_
    subst hp
    rw [show ((f p, OpenCone.apex) : EuclideanSpace ℝ (Fin n) × _) = g (p, OpenCone.apex) from
      Prod.ext (hf (p, OpenCone.apex)).symm (Subsingleton.elim _ _), hh, hf']

/-! ### Euclidean spaces -/

theorem hasRank_oneStratum (M : Type) [TopologicalSpace M] [T2Space M] [ParacompactSpace M] :
    (StratifiedSpace.oneStratum M).HasRank 1 := .of_nat (m := 1) fun n => by
  refine ⟨fun ⟨c, hc⟩ => hc ▸ LTSeries.length_lt_card (α := PUnit) c, fun h => ?_⟩
  obtain rfl : n = 0 := Nat.lt_one_iff.1 h
  exact ⟨RelSeries.singleton _ PUnit.unit, rfl⟩

/-- The chart of `ℝⁿ` onto the ball `B(c, r)`. -/
def ballChart (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    BasicChart (upTo 1).Str (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin n))) :=
  ⟨n, StratifiedSpace.empty, emptyLink₁, fun x => univBall c r x.1⟩

theorem isOpenEmbedding_univBall_fst {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsOpenEmbedding fun x : EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier =>
      univBall c r x.1 :=
  ((univBall c r).to_isOpenEmbedding (univBall_source c r)).comp
    (Homeomorph.prodUnique _ _).isOpenEmbedding

theorem range_univBall {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    range (univBall c r) = Metric.ball c r := by
  rw [← image_univ, ← univBall_source c r, (univBall c r).image_source_eq_target,
    univBall_target c hr]

/-- A map between balls which commutes with their charts is smooth with smooth inverse. -/
theorem contDiff_univBall_symm_comp {n : ℕ} (c c' : EuclideanSpace ℝ (Fin n)) {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (h : range (univBall c r) ⊆ range (univBall c' r')) :
    ContDiff ℝ (⊤ : ℕ∞) ((univBall c' r').symm ∘ univBall c r) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ((univBall c r).symm ∘ univBall c' r')
        (range ((univBall c' r').symm ∘ univBall c r)) := by
  rw [range_univBall c hr, range_univBall c' hr'] at h
  refine ⟨contDiffOn_univ.1 (contDiffOn_univBall_symm.comp contDiff_univBall.contDiffOn
    fun x _ => h ?_), contDiffOn_univBall_symm.comp contDiff_univBall.contDiffOn ?_⟩
  · exact range_univBall c hr ▸ mem_range_self x
  · rintro _ ⟨x, rfl⟩
    have hx : univBall c r x ∈ Metric.ball c r := range_univBall c hr ▸ mem_range_self x
    rw [Function.comp_apply, (univBall c' r').right_inv (univBall_target c' hr' ▸ h hx)]
    exact hx

/-- A map of basics over two ball charts in a space where they are read through an injection. -/
theorem isSmoothOpenEmbedding_of_univBall {n : ℕ} {c c' : EuclideanSpace ℝ (Fin n)} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r')
    {g : EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier →
      EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier}
    (hg : ∀ x, univBall c' r' (g x).1 = univBall c r x.1) :
    (upTo 1).IsSmoothOpenEmbedding emptyLink₁ emptyLink₁ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) g := by
  have hsub : range (univBall c r) ⊆ range (univBall c' r') := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, hg (p, OpenCone.apex)⟩
  have hf : ∀ x, (g x).1 = ((univBall c' r').symm ∘ univBall c r) x.1 := fun x => by
    rw [Function.comp_apply, ← hg x,
      (univBall c' r').left_inv (univBall_source c' r' ▸ mem_univ _)]
  refine isSmoothOpenEmbedding_emptyLink ?_ _ ((univBall c r).symm ∘ univBall c' r') hf
    (contDiff_univBall_symm_comp c c' hr hr' hsub).1 (fun p => ?_)
    (contDiff_univBall_symm_comp c c' hr hr' hsub).2
  · refine IsOpenEmbedding.of_comp g (isOpenEmbedding_univBall_fst c' r') ?_
    rw [show (fun x : EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier =>
      univBall c' r' x.1) ∘ g = fun x => univBall c r x.1 from funext hg]
    exact isOpenEmbedding_univBall_fst c r
  · rw [Function.comp_apply, ← hf (p, OpenCone.apex), hg,
      (univBall c r).left_inv (univBall_source c r ▸ mem_univ _)]

theorem isPreAtlas_ballCharts (n : ℕ) :
    (upTo 1).IsPreAtlas 1 (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin n)))
      {φ | ∃ c r, 0 < r ∧ φ = ballChart n c r} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨c, r, -, rfl⟩
    exact inferInstanceAs (CompactSpace PEmpty)
  · rintro _ ⟨c, r, -, rfl⟩
    exact (zero_lt_one : (0 : ℕ∞) < 1)
  · rintro _ ⟨c, r, -, rfl⟩
    exact isStratifiedOpenEmbedding_of_emptyLink (isOpenEmbedding_univBall_fst c r)
      (WithUpper.toUpper PUnit.unit) fun _ => rfl
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx hu => ?_
    · rintro _ ⟨_, ⟨c, r, -, rfl⟩, rfl⟩
      exact (isOpenEmbedding_univBall_fst c r).isOpen_range
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hu x hx
      refine ⟨_, mem_image_of_mem _ ⟨x, r, hr, rfl⟩, ⟨(0, OpenCone.apex), ?_⟩, ?_⟩
      · exact univBall_apply_zero x r
      · rintro _ ⟨y, rfl⟩
        exact hsub (range_univBall x hr ▸ mem_range_self y.1)
  · rintro _ ⟨c, r, hr, rfl⟩ _ ⟨c', r', hr', rfl⟩ g hg
    exact isSmoothOpenEmbedding_of_univBall hr hr' (congrFun hg)

theorem exists_euclidean (n : ℕ) :
    ∃ A : (upTo 1).Atlas 1 (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin n))),
      {φ | ∃ c r, 0 < r ∧ φ = ballChart n c r} ⊆ A.charts :=
  exists_atlas_superset (hasRank_oneStratum _) (isCZeroStratified_oneStratum_euclidean n)
    (isPreAtlas_ballCharts n)

/-- `ℝⁿ` with one stratum and a maximal atlas through the ball charts. -/
def euclidean (n : ℕ) : ConicallySmoothStratifiedSpace :=
  ⟨_, 1, (exists_euclidean n).choose⟩

/-! ### Finite sets -/

variable (K : Type) [TopologicalSpace K] [DiscreteTopology K] [Finite K]

/-- A finite discrete set with one stratum, as a stratified space. -/
abbrev finiteStratifiedSpace : StratifiedSpace.{0} := StratifiedSpace.oneStratum K

variable {K}

/-- The chart of a finite set at the point `k`. -/
def pointChart (k : K) : BasicChart (upTo 1).Str (finiteStratifiedSpace K) :=
  ⟨0, StratifiedSpace.empty, emptyLink₁, fun _ => k⟩

theorem isOpenEmbedding_pointChart (k : K) : IsOpenEmbedding (pointChart k).map :=
  .of_continuous_injective_isOpenMap continuous_const
    (fun x y _ => Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
      (Subsingleton.elim (α := OpenCone PEmpty) _ _))
    fun _ _ => isOpen_discrete _

variable (K)

theorem isPreAtlas_pointCharts :
    (upTo 1).IsPreAtlas 1 (finiteStratifiedSpace K) (range pointChart) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact inferInstanceAs (CompactSpace PEmpty)
  · rintro _ ⟨k, rfl⟩
    exact (zero_lt_one : (0 : ℕ∞) < 1)
  · rintro _ ⟨k, rfl⟩
    exact isStratifiedOpenEmbedding_of_emptyLink (isOpenEmbedding_pointChart k)
      (WithUpper.toUpper PUnit.unit) fun _ => rfl
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx _ => ?_
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact isOpen_discrete _
    · exact ⟨_, mem_image_of_mem _ ⟨x, rfl⟩, ⟨(0, OpenCone.apex), rfl⟩,
        by rintro _ ⟨y, rfl⟩; exact hx⟩
  · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ g hg
    refine isSmoothOpenEmbedding_emptyLink ?_ (fun _ => 0) (fun _ => 0)
      (fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _) contDiff_const
      (fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
      contDiffOn_const
    refine IsOpenEmbedding.of_comp g (isOpenEmbedding_pointChart k') ?_
    rw [hg]
    exact isOpenEmbedding_pointChart k

theorem isCZeroStratified_finite : IsCZeroStratified (finiteStratifiedSpace K) := by
  refine .of_openCover (ι := K) (fun _ => StratifiedSpace.oneStratum PUnit.{1})
    (fun k => ⟨⟨fun _ => k, continuous_const⟩,
      ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩, fun _ => rfl⟩)
    (fun _ => RelEmbedding.refl _) (fun _ => isCZeroStratified_oneStratum_point) (fun k => ?_)
    (fun _ _ => rfl) fun x => ⟨x, PUnit.unit, rfl⟩
  exact .of_continuous_injective_isOpenMap continuous_const
    (fun _ _ _ => Subsingleton.elim _ _) fun _ _ => isOpen_discrete _

theorem exists_finiteSet :
    ∃ A : (upTo 1).Atlas 1 (finiteStratifiedSpace K), range pointChart ⊆ A.charts :=
  exists_atlas_superset (hasRank_oneStratum _) (isCZeroStratified_finite K)
    (isPreAtlas_pointCharts K)

/-- A finite discrete set with one stratum and a maximal atlas through its points. -/
def finiteSet : ConicallySmoothStratifiedSpace :=
  ⟨_, 1, (exists_finiteSet K).choose⟩

/-! ### Cones on finite sets -/

variable {K : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]

theorem isEmpty_link {W : Type} {E : Type} [Inhabited E] (f : E × OpenCone W → K)
    (hf : Function.Injective f) : IsEmpty W := by
  refine ⟨fun w => ?_⟩
  suffices Finite ℕ from not_finite ℕ
  refine Finite.of_injective (fun n : ℕ => f (default, OpenCone.mk ((n : ℝ≥0) + 1) w))
    fun a b hab => ?_
  rcases OpenCone.mk_eq_mk_iff.1 (congrArg Prod.snd (hf hab)) with ⟨h, -⟩ | ⟨h, -⟩
  · exact_mod_cast add_right_cancel h
  · exact absurd h (by positivity)

instance : CompactSpace (finiteSet K).toStratifiedSpace.carrier :=
  inferInstanceAs (CompactSpace K)

/-- The structure of a finite set in rank less than `2`. -/
def finiteLink₂ (K : Type) [TopologicalSpace K] [DiscreteTopology K] [Finite K] :
    (upTo 2).Str (finiteStratifiedSpace K) :=
  .inr (exists_finiteSet K).choose

/-- The structure of the empty link in rank less than `2`. -/
def emptyLink₂ : (upTo 2).Str StratifiedSpace.empty :=
  .inl emptyLink₁

theorem isEmpty_link_of_mem {φ : BasicChart ConicallySmoothStructure (finiteStratifiedSpace K)}
    (hφ : φ ∈ (finiteSet K).charts) : IsEmpty φ.link.carrier :=
  haveI : Inhabited (EuclideanSpace ℝ (Fin φ.dim)) := ⟨0⟩
  isEmpty_link φ.map ((finiteSet K).str.isOpenEmbedding_map hφ).injective

/-- The chart of a cone on a finite set onto the points of radius less than `ε`. -/
def coneBallChart (K : Type) [TopologicalSpace K] [DiscreteTopology K] [Finite K] (ε : ℝ) :
    BasicChart (upTo 2).Str (finiteStratifiedSpace K).openCone :=
  ⟨0, finiteStratifiedSpace K, finiteLink₂ K, fun x => shrink ε x.2⟩

/-- The chart of the leg over `k` onto the radii in the exponential of the interval around `c`. -/
def legChart (k : K) (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    BasicChart (upTo 2).Str (finiteStratifiedSpace K).openCone :=
  ⟨1, StratifiedSpace.empty, emptyLink₂,
    fun x => OpenCone.mk (Real.toNNReal (Real.exp (univBall c r x.1 0))) k⟩

theorem isOpenEmbedding_coneBallChart {ε : ℝ} (hε : 0 < ε) :
    IsOpenEmbedding (coneBallChart K ε).map :=
  (isOpenEmbedding_shrink hε).comp (Homeomorph.uniqueProd _ _).isOpenEmbedding

theorem isOpenEmbedding_legChart (k : K) (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    IsOpenEmbedding (legChart k c r).map := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hexp : IsOpenEmbedding fun x : ℝ =>
      (⟨Real.toNNReal (Real.exp x), Real.toNNReal_pos.2 (Real.exp_pos x)⟩ : Ioi (0 : ℝ≥0)) := by
    refine (Homeomorph.mk
      { toFun := fun x : ℝ => (⟨Real.toNNReal (Real.exp x),
          Real.toNNReal_pos.2 (Real.exp_pos x)⟩ : Ioi (0 : ℝ≥0))
        invFun := fun t => Real.log ((t : ℝ≥0) : ℝ)
        left_inv := fun x => by simp [Real.coe_toNNReal _ (Real.exp_pos x).le]
        right_inv := fun t => Subtype.ext <| by
          simp [Real.exp_log (NNReal.coe_pos.2 t.2)] } ?_ ?_).isOpenEmbedding
    · exact ((continuous_real_toNNReal.comp Real.continuous_exp).subtype_mk _)
    · exact (NNReal.continuous_coe.comp continuous_subtype_val).log fun t =>
        (NNReal.coe_pos.2 t.2).ne'
  have hk : IsOpenEmbedding fun t : Ioi (0 : ℝ≥0) => OpenCone.mk (t : ℝ≥0) k :=
    OpenCone.isOpenEmbedding_mk.comp (.of_continuous_injective_isOpenMap
      (continuous_id.prodMk continuous_const) (fun _ _ h => congrArg Prod.fst h)
      fun U hU => by
        convert hU.prod (isOpen_discrete ({k} : Set K)) using 1
        ext ⟨a, b⟩
        constructor
        · rintro ⟨x, hx, h⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨hx, rfl⟩
        · rintro ⟨hx, hb⟩
          exact ⟨a, hx, Prod.ext rfl (Set.mem_singleton_iff.1 hb).symm⟩)
  exact (hk.comp (hexp.comp e.isOpenEmbedding)).comp (isOpenEmbedding_univBall_fst c r)

/-- The change between two charts at the cone point is conically smooth. -/
theorem smoothOn_expand_shrink {ε ε' : ℝ} (hε : 0 < ε) {m : ℕ} :
    conicallySmoothLevel.SmoothOn (finiteSet K).str (finiteSet K).str
      (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
      {x | (OpenCone.radius (shrink ε x.2) : ℝ) < ε'}
      fun x => (x.1, expand ε' (shrink ε x.2)) := by
  let q : ℝ≥0 → ℝ≥0 := fun s =>
    Real.toNNReal (1 / (ε' - ε * (s : ℝ) / (1 + s))) * Real.toNNReal (ε / (1 + s))
  have hq : ContinuousOn q {s : ℝ≥0 | ε * (s : ℝ) / (1 + s) < ε'} := by
    have hfrac : Continuous fun s : ℝ≥0 => ε * (s : ℝ) / (1 + s) :=
      (continuous_const.mul NNReal.continuous_coe).div
        (continuous_const.add NNReal.continuous_coe) fun s => by positivity
    refine ContinuousOn.mul ?_ (continuous_real_toNNReal.comp
      (continuous_const.div (continuous_const.add NNReal.continuous_coe)
        fun s : ℝ≥0 => (show (0 : ℝ) < 1 + s by positivity).ne')).continuousOn
    exact continuous_real_toNNReal.comp_continuousOn (continuousOn_const.div
      (continuousOn_const.sub hfrac.continuousOn) fun s hs => (sub_pos.2 hs).ne')
  have heq : (fun x : EuclideanSpace ℝ (Fin m) × OpenCone K => (x.1, expand ε' (shrink ε x.2))) =
      fun x => (x.1, OpenCone.scale (q (OpenCone.radius x.2)) x.2) := by
    funext x
    refine Prod.ext rfl ?_
    show expand ε' (shrink ε x.2) = _
    rw [expand, radius_shrink hε, shrink, OpenCone.scale_scale]
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin m) × OpenCone K => OpenCone.radius x.2)
      {x | (OpenCone.radius (shrink ε x.2) : ℝ) < ε'} {s | ε * (s : ℝ) / (1 + s) < ε'} :=
    fun x hx => by
      show ε * (OpenCone.radius x.2 : ℝ) / (1 + OpenCone.radius x.2) < ε'
      rw [← radius_shrink hε]
      exact hx
  have hcont : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin m) × OpenCone K => (x.1, expand ε' (shrink ε x.2)))
      {x | (OpenCone.radius (shrink ε x.2) : ℝ) < ε'} := by
    rw [heq]
    exact (along_radial (k := 0) hq hmaps).continuousOn
  -- in a chart off the cone-locus the map shifts the logarithm of the radius
  have hshift : ∀ ψ ∈ (finiteSet K).charts, ∀ y ∈ ψ.coneChart (EuclideanSpace ℝ (Fin m)) ⁻¹'
      {x | (OpenCone.radius (shrink ε x.2) : ℝ) < ε'},
      ((ψ.coneChart (EuclideanSpace ℝ (Fin m)) y).1,
        expand ε' (shrink ε (ψ.coneChart (EuclideanSpace ℝ (Fin m)) y).2)) =
      ψ.coneChart (EuclideanSpace ℝ (Fin m)) ((y.1.1,
        Real.log (ε * Real.exp y.1.2.1 / (1 + Real.exp y.1.2.1) /
          (ε' - ε * Real.exp y.1.2.1 / (1 + Real.exp y.1.2.1))), y.1.2.2), y.2) := by
    intro ψ _ y hy
    have hy' : (OpenCone.radius (shrink ε (ψ.coneChart (EuclideanSpace ℝ (Fin m)) y).2) : ℝ) < ε' :=
      hy
    have hs : (OpenCone.radius (ψ.coneChart (EuclideanSpace ℝ (Fin m)) y).2 : ℝ) =
        Real.exp y.1.2.1 := by simp [BasicChart.coneChart, (Real.exp_pos _).le]
    rw [radius_shrink hε, hs] at hy'
    refine Prod.ext rfl ?_
    simp only [expand]
    rw [radius_shrink hε, hs]
    simp only [shrink]
    rw [hs, OpenCone.scale_scale]
    simp only [BasicChart.coneChart, OpenCone.scale_mk]
    congr 1
    have h1 : 0 < ε' - ε * Real.exp y.1.2.1 / (1 + Real.exp y.1.2.1) := sub_pos.2 hy'
    rw [Real.exp_log (by positivity), ← Real.toNNReal_mul (by positivity),
      ← Real.toNNReal_mul (by positivity)]
    congr 1
    ring
  have hlog : ∀ ψ ∈ (finiteSet K).charts, conicallySmoothLevel.SmoothOn ψ.str ψ.str
      (EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin ψ.dim))
      (EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin ψ.dim))
      (ψ.coneChart (EuclideanSpace ℝ (Fin m)) ⁻¹'
        {x | (OpenCone.radius (shrink ε x.2) : ℝ) < ε'})
      fun y => ((y.1.1, Real.log (ε * Real.exp y.1.2.1 / (1 + Real.exp y.1.2.1) /
          (ε' - ε * Real.exp y.1.2.1 / (1 + Real.exp y.1.2.1))), y.1.2.2), y.2) := by
    intro ψ hψ
    have := isEmpty_link_of_mem hψ
    refine smoothOn_of_contDiffOn _ _ ?_ ?_
    · exact (isOpen_lt (NNReal.continuous_coe.comp
        (OpenCone.continuous_radius.comp ((continuous_shrink ε).comp continuous_snd)))
        continuous_const).preimage
          (isOpenEmbedding_coneChart ψ ((finiteSet K).str.isOpenEmbedding_map hψ) _).continuous
    · have hexp : ∀ p : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin ψ.dim),
          (p, OpenCone.apex) ∈ ψ.coneChart (EuclideanSpace ℝ (Fin m)) ⁻¹'
            {x | (OpenCone.radius (shrink ε x.2) : ℝ) < ε'} →
          0 < ε' - ε * Real.exp p.2.1 / (1 + Real.exp p.2.1) := fun p hp => by
        have hp' : (OpenCone.radius (shrink ε
          (ψ.coneChart (EuclideanSpace ℝ (Fin m)) (p, OpenCone.apex)).2) : ℝ) < ε' := hp
        rw [radius_shrink hε] at hp'
        simpa [BasicChart.coneChart, (Real.exp_pos _).le] using sub_pos.2 hp'
      have hfrac : ContDiff ℝ (⊤ : ℕ∞)
          fun p : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin ψ.dim) =>
            ε * Real.exp p.2.1 / (1 + Real.exp p.2.1) :=
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.fst)).div
          (contDiff_const.add (Real.contDiff_exp.comp contDiff_snd.fst)) fun p => by positivity
      refine contDiffOn_fst.prodMk (ContDiffOn.prodMk ?_ contDiffOn_snd.snd)
      refine ((hfrac.contDiffOn.div (contDiffOn_const.sub hfrac.contDiffOn)
        fun p hp => (hexp p hp).ne').log fun p hp => ?_)
      exact (div_pos (div_pos (mul_pos hε (Real.exp_pos _)) (add_pos one_pos (Real.exp_pos _)))
        (hexp p hp)).ne'
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨hcont, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k => ?_⟩, fun ψ hψ => ?_,
    fun χ hχ h hh => ?_⟩
  · exact ((along_radial hq hmaps).mono inter_subset_left).congr fun x _ => congrFun heq x
  · exact ((smoothOn_coneChart _ hψ _ univ).comp (hlog ψ hψ) (mapsTo_univ _ _)).congr
      fun y hy => hshift ψ hψ y hy
  · have hemb := isOpenEmbedding_coneChart χ ((finiteSet K).str.isOpenEmbedding_map hχ)
      (EuclideanSpace ℝ (Fin m))
    refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      ((hcont.mono inter_subset_left).congr hh)) (fun p hp => ?_) fun ψ hψ => ?_
    · refine χ.apex_notMem_range_coneChart p ?_
      simpa [shrink_apex, expand_apex] using hp.2
    · refine (((smoothOn_coneCoordinates _ hψ hχ _
        (coneCoordinates χ (ψ.coneChart _)) {w | ψ.coneChart _ w ∈ range (χ.coneChart _)}
        fun w hw => eqOn_coneCoordinates χ _ hw).comp
        ((hlog ψ hψ).mono (preimage_mono inter_subset_left)) fun y hy => ?_)).congr
        fun y hy => hemb.injective ?_
      · show ψ.coneChart _ _ ∈ range (χ.coneChart _)
        rw [← hshift ψ hψ y hy.1]
        exact hy.2
      · refine (hh hy).trans ((hshift ψ hψ y hy.1).trans ?_)
        refine (eqOn_coneCoordinates χ (ψ.coneChart _) ?_).symm
        show ψ.coneChart _ _ ∈ range (χ.coneChart _)
        rw [← hshift ψ hψ y hy.1]
        exact hy.2

/-- Two charts at the cone point differ by a conically smooth isomorphism. -/
theorem isSmoothOpenEmbedding_coneBall {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    {g : EuclideanSpace ℝ (Fin 0) × OpenCone K → EuclideanSpace ℝ (Fin 0) × OpenCone K}
    (hg : ∀ x, shrink ε' (g x).2 = shrink ε x.2) :
    (upTo 2).IsSmoothOpenEmbedding (finiteLink₂ K) (finiteLink₂ K) (EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin 0)) g := by
  rw [← isSmoothOpenEmbedding_toStructure]
  have hlt : ∀ x : EuclideanSpace ℝ (Fin 0) × OpenCone K,
      (OpenCone.radius (shrink ε x.2) : ℝ) < ε' := fun x => hg x ▸ radius_shrink_lt hε' _
  have hgeq : g = fun x => (x.1, expand ε' (shrink ε x.2)) := funext fun x =>
    Prod.ext (Subsingleton.elim _ _) (by rw [← hg x, expand_shrink hε'])
  have hemb : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_comp g (isOpenEmbedding_coneBallChart hε') ?_
    show IsOpenEmbedding fun x => shrink ε' (g x).2
    rw [funext hg]
    exact isOpenEmbedding_coneBallChart hε
  refine ⟨hemb, ?_, fun h hh => ?_⟩
  · exact ((smoothOn_expand_shrink hε).mono fun x _ => hlt x).congr fun x _ => congrFun hgeq x
  · refine (((smoothOn_expand_shrink (ε' := ε) hε').mono ?_)).congr ?_
    · rintro _ ⟨x, rfl⟩
      show (OpenCone.radius (shrink ε' (g x).2) : ℝ) < ε
      rw [hg x]
      exact radius_shrink_lt hε _
    · rintro _ ⟨x, rfl⟩
      rw [hh x]
      refine Prod.ext (Subsingleton.elim _ _) ?_
      show x.2 = expand ε (shrink ε' (g x).2)
      rw [hg x]
      exact (expand_shrink hε _).symm

/-- The points of a leg as seen in a chart at the cone point. -/
theorem isSmoothOpenEmbedding_leg_coneBall {k : K} {c : EuclideanSpace ℝ (Fin 1)} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.carrier →
      EuclideanSpace ℝ (Fin 0) × OpenCone K}
    (hg : ∀ x, shrink ε (g x).2 = (legChart k c r).map x) :
    (upTo 2).IsSmoothOpenEmbedding emptyLink₂ (finiteLink₂ K) (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 0)) g := by
  rw [← isSmoothOpenEmbedding_toStructure]
  let e : EuclideanSpace ℝ (Fin 1) → ℝ := fun p => Real.exp (univBall c r p 0)
  have hlt : ∀ p, e p < ε := fun p => by
    have h := radius_shrink_lt hε (g (p, OpenCone.apex)).2
    rw [hg] at h
    simpa [legChart, BasicChart.map, e, (Real.exp_pos _).le] using h
  have hemb : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_comp g (isOpenEmbedding_coneBallChart hε) ?_
    show IsOpenEmbedding fun x => shrink ε (g x).2
    rw [funext hg]
    exact isOpenEmbedding_legChart k c r
  have hg2 : ∀ x, (g x).2 = OpenCone.mk (Real.toNNReal (e x.1 / (ε - e x.1))) k := fun x => by
    have hx : OpenCone.radius ((legChart k c r).map x) = Real.toNNReal (e x.1) := rfl
    rw [← expand_shrink hε (g x).2, hg x]
    show OpenCone.scale (Real.toNNReal (1 / (ε - OpenCone.radius ((legChart k c r).map x))))
      ((legChart k c r).map x) = _
    rw [hx, Real.coe_toNNReal _ (Real.exp_pos _).le]
    simp only [legChart, BasicChart.map, OpenCone.scale_mk]
    have := sub_pos.2 (hlt x.1)
    rw [← Real.toNNReal_mul (by positivity)]
    congr 2
    ring
  let η : BasicChart ConicallySmoothStructure (finiteStratifiedSpace K) :=
    BasicChart.mapStr (fun _ => toStructure 1) (pointChart k)
  have hη : η ∈ (finiteSet K).charts :=
    mem_image_of_mem _ ((exists_finiteSet K).choose_spec ⟨k, rfl⟩)
  haveI : IsEmpty η.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have hexp : ContDiff ℝ (⊤ : ℕ∞) e := by
    refine Real.contDiff_exp.comp ?_
    exact (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
      contDiff_univBall
  refine ⟨hemb, ?_, fun h hh => ?_⟩
  · have h0 := smoothOn_of_contDiffOn (toStructure 2 emptyLink₂) η.str
      (U := univ) (g := fun x : EuclideanSpace ℝ (Fin 1) × OpenCone PEmpty =>
        (((0 : EuclideanSpace ℝ (Fin 0)), Real.log (e x.1 / (ε - e x.1)),
          (0 : EuclideanSpace ℝ (Fin 0))), OpenCone.apex))
      isOpen_univ ?_
    · refine ((smoothOn_coneChart _ hη _ univ).comp h0 (mapsTo_univ _ _)).congr fun x _ => ?_
      refine Prod.ext (Subsingleton.elim _ _) ?_
      have := sub_pos.2 (hlt x.1)
      have := Real.exp_pos (univBall c r x.1 0)
      show (g x).2 = OpenCone.mk (Real.toNNReal (Real.exp (Real.log (e x.1 / (ε - e x.1))))) k
      rw [hg2, Real.exp_log (div_pos (Real.exp_pos _) (sub_pos.2 (hlt x.1)))]
    · refine (contDiff_const.prodMk (ContDiff.prodMk ?_ contDiff_const)).contDiffOn
      refine (hexp.div (contDiff_const.sub hexp) fun p => (sub_pos.2 (hlt p)).ne').log fun p => ?_
      exact (div_pos (Real.exp_pos _) (sub_pos.2 (hlt p))).ne'
  · refine ConicalLevel.SmoothOn.of_source ?_ ?_ fun ψ hψ => ?_
    · exact fun z ⟨x, hx⟩ => by
        have hc := hemb.toIsEmbedding.toHomeomorph.symm.continuous
        have : ContinuousOn h (range g) := by
          refine continuousOn_iff_continuous_domRestrict.2 (hc.congr fun w => ?_)
          obtain ⟨w', hw'⟩ := w.2
          show hemb.toIsEmbedding.toHomeomorph.symm w = h w
          rw [show w = hemb.toIsEmbedding.toHomeomorph w' from Subtype.ext hw'.symm,
            Homeomorph.symm_apply_apply]
          exact (hh w').symm
        exact this z ⟨x, hx⟩
    · rintro p ⟨x, hx⟩
      have := sub_pos.2 (hlt x.1)
      have := Real.exp_pos (univBall c r x.1 0)
      have h2 := congrArg (fun z => OpenCone.radius z.2) hx
      simp only [hg2, OpenCone.radius_mk, OpenCone.radius_apex] at h2
      exact (Real.toNNReal_pos.2 (by positivity)).ne' h2
    · have := isEmpty_link_of_mem hψ
      have hopen : IsOpen (ψ.coneChart (EuclideanSpace ℝ (Fin 0)) ⁻¹' range g) :=
        hemb.isOpen_range.preimage
          (isOpenEmbedding_coneChart ψ ((finiteSet K).str.isOpenEmbedding_map hψ) _).continuous
      refine smoothOn_of_contDiffOn _ _ hopen ?_
      let back : ℝ → EuclideanSpace ℝ (Fin 1) := fun s =>
        (univBall c r).symm (EuclideanSpace.single 0 (Real.log (ε * Real.exp s / (1 + Real.exp s))))
      have hback : ∀ p, (p, OpenCone.apex) ∈ ψ.coneChart (EuclideanSpace ℝ (Fin 0)) ⁻¹' range g →
          EuclideanSpace.single 0 (Real.log (ε * Real.exp p.2.1 / (1 + Real.exp p.2.1))) ∈
            Metric.ball c r ∧
          (h (ψ.coneChart (EuclideanSpace ℝ (Fin 0)) (p, OpenCone.apex))).1 = back p.2.1 := by
        rintro p ⟨x, hx⟩
        have h2 := radius_shrink hε (g x).2
        rw [hg x, hx] at h2
        have hs : EuclideanSpace.single 0 (Real.log (ε * Real.exp p.2.1 / (1 + Real.exp p.2.1))) =
            univBall c r x.1 := by
          ext i
          fin_cases i
          simp only [legChart, BasicChart.map, BasicChart.coneChart, OpenCone.radius_mk,
            Real.coe_toNNReal _ (Real.exp_pos _).le] at h2
          simp [← h2]
        refine ⟨hs ▸ range_univBall c hr ▸ mem_range_self x.1, ?_⟩
        rw [← hx, hh]
        show x.1 = (univBall c r).symm _
        rw [hs, (univBall c r).left_inv (univBall_source c r ▸ mem_univ _)]
      refine ((contDiffOn_univBall_symm (c := c) (r := r)).comp (ContDiff.contDiffOn ?_)
        fun p hp => (hback p hp).1).congr fun p hp => (hback p hp).2
      refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp ?_
      refine contDiff_pi' fun i => ?_
      fin_cases i
      simp only [Fin.isValue, Fin.zero_eta, Pi.single_eq_same]
      refine ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.fst)).div
        (contDiff_const.add (Real.contDiff_exp.comp contDiff_snd.fst))
        fun p => (add_pos one_pos (Real.exp_pos p.2.1)).ne').log
          fun p => (div_pos (mul_pos hε (Real.exp_pos _)) (add_pos one_pos (Real.exp_pos _))).ne'

theorem legChart_eq {k k' : K} {c c' : EuclideanSpace ℝ (Fin 1)} {r r' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.carrier}
    {y : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.carrier}
    (h : (legChart k' c' r').map y = (legChart k c r).map x) :
    univBall c' r' y.1 = univBall c r x.1 := by
  rcases OpenCone.mk_eq_mk_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · ext i
    fin_cases i
    exact Real.exp_injective ((Real.toNNReal_eq_toNNReal_iff (Real.exp_pos _).le
      (Real.exp_pos _).le).1 h1)
  · exact absurd h1 (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'

/-- The charts of a cone on a finite set. -/
def coneCharts (K : Type) [TopologicalSpace K] [DiscreteTopology K] [Finite K] :
    Set (BasicChart (upTo 2).Str (finiteStratifiedSpace K).openCone) :=
  {φ | (∃ ε, 0 < ε ∧ φ = coneBallChart K ε) ∨ ∃ k c r, 0 < r ∧ φ = legChart k c r}

theorem isPreAtlas_coneCharts :
    (upTo 2).IsPreAtlas 2 (finiteStratifiedSpace K).openCone (coneCharts K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨ε, -, rfl⟩ | ⟨k, c, r, -, rfl⟩)
    · exact inferInstanceAs (CompactSpace K)
    · exact inferInstanceAs (CompactSpace PEmpty)
  · rintro _ (⟨ε, -, rfl⟩ | ⟨k, c, r, -, rfl⟩)
    · exact (Nat.cast_lt.2 Nat.one_lt_two : ((1 : ℕ) : ℕ∞) < (2 : ℕ))
    · exact (zero_lt_two : (0 : ℕ∞) < 2)
  · rintro _ (⟨ε, hε, rfl⟩ | ⟨k, c, r, -, rfl⟩)
    · refine ⟨isOpenEmbedding_coneBallChart hε,
        ⟨⟨_, (isOpenEmbedding_coneBallChart hε).continuous⟩, ContinuousMap.id _, fun x => ?_⟩,
        rfl, Function.injective_id.injOn⟩
      have key : ∀ d : OpenCone K, (finiteStratifiedSpace K).openConeStrat (shrink ε d) =
          (finiteStratifiedSpace K).openConeStrat d := fun d => by
        rcases OpenCone.eq_apex_or_eq_mk d with rfl | ⟨t, k, ht, rfl⟩
        · exact congrArg _ (shrink_apex (X := K) ε)
        · show (if Real.toNNReal (ε / (1 + OpenCone.radius (OpenCone.mk t k))) * t = 0 then _ else _) =
            if t = 0 then _ else _
          rw [if_neg (mul_ne_zero (Real.toNNReal_pos.2 (by positivity)).ne' ht.ne'), if_neg ht.ne']
      exact key x.2
    · exact isStratifiedOpenEmbedding_of_emptyLink (isOpenEmbedding_legChart k c r)
        (WithUpper.toUpper ((PUnit.unit : PUnit.{1}) : WithBot PUnit.{1}))
        fun x => if_neg (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx hu => ?_
    · rintro _ ⟨_, ⟨ε, hε, rfl⟩ | ⟨k, c, r, -, rfl⟩, rfl⟩
      · exact (isOpenEmbedding_coneBallChart hε).isOpen_range
      · exact (isOpenEmbedding_legChart k c r).isOpen_range
    · rcases OpenCone.eq_apex_or_eq_mk x with rfl | ⟨t, k, ht, rfl⟩
      · have hle : (𝓝 (0 : ℝ≥0)).comap OpenCone.radius ≤ 𝓝 (OpenCone.apex : OpenCone K) :=
          OpenCone.tendsto_nhds_apex (f := id) tendsto_comap
        obtain ⟨v, hv, hvu⟩ := hle (hu.mem_nhds hx)
        obtain ⟨δ, hδ, hδv⟩ := Metric.mem_nhds_iff.1 hv
        refine ⟨_, mem_image_of_mem _ (Or.inl ⟨δ, hδ, rfl⟩),
          ⟨(0, OpenCone.apex), shrink_apex δ⟩, ?_⟩
        rintro _ ⟨y, rfl⟩
        refine hvu (hδv ?_)
        have := radius_shrink_lt (X := K) hδ y.2
        simpa [Metric.mem_ball, NNReal.dist_eq, coneBallChart, BasicChart.map] using this
      · have hφ : Continuous fun v : EuclideanSpace ℝ (Fin 1) =>
            OpenCone.mk (Real.toNNReal (Real.exp (v 0))) k :=
          OpenCone.continuous_mk.comp ((continuous_real_toNNReal.comp (Real.continuous_exp.comp
            (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous)).prodMk
              continuous_const)
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hu.preimage hφ)
          (EuclideanSpace.single 0 (Real.log t))
          (by
            show OpenCone.mk (Real.toNNReal (Real.exp
              ((EuclideanSpace.single (0 : Fin 1) (Real.log (t : ℝ))) 0))) k ∈ u
            rw [show Real.toNNReal (Real.exp
              ((EuclideanSpace.single (0 : Fin 1) (Real.log (t : ℝ))) 0)) = t by
                simp [Real.exp_log (NNReal.coe_pos.2 ht)]]
            exact hx)
        refine ⟨_, mem_image_of_mem _ (Or.inr ⟨k, EuclideanSpace.single 0 (Real.log t), r, hr, rfl⟩),
          ⟨(0, OpenCone.apex), ?_⟩, ?_⟩
        · show OpenCone.mk (Real.toNNReal (Real.exp
            ((univBall (EuclideanSpace.single 0 (Real.log t)) r) (0 : EuclideanSpace ℝ (Fin 1)) 0))) k =
              OpenCone.mk t k
          rw [univBall_apply_zero, PiLp.single_apply, if_pos rfl,
            Real.exp_log (NNReal.coe_pos.2 ht), Real.toNNReal_coe]
        · rintro _ ⟨y, rfl⟩
          exact hsub (range_univBall _ hr ▸ mem_range_self y.1)
  · rintro _ (⟨ε, hε, rfl⟩ | ⟨k, c, r, hr, rfl⟩) _
      (⟨ε', hε', rfl⟩ | ⟨k', c', r', hr', rfl⟩) g hg
    · exact isSmoothOpenEmbedding_coneBall hε hε' (congrFun hg)
    · exfalso
      have h := congrArg OpenCone.radius
        (congrFun hg ((0 : EuclideanSpace ℝ (Fin 0)), (OpenCone.apex : OpenCone K)))
      simp only [coneBallChart, BasicChart.map, shrink_apex, OpenCone.radius_apex, legChart] at h
      exact (Real.toNNReal_pos.2 (Real.exp_pos _)).ne' h
    · exact isSmoothOpenEmbedding_leg_coneBall hr hε' (congrFun hg)
    · have h : (upTo 1).IsSmoothOpenEmbedding emptyLink₁ emptyLink₁ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1)) g :=
        isSmoothOpenEmbedding_of_univBall hr hr' fun x => legChart_eq (congrFun hg x)
      have h' := (isSmoothOpenEmbedding_toStructure 1 _ _ _ _ g).2 h
      exact (isSmoothOpenEmbedding_toStructure 2 emptyLink₂ emptyLink₂ _ _ g).1 h'

theorem hasRank_openCone_finite : (finiteStratifiedSpace K).openCone.HasRank 2 := .of_nat (m := 2) fun n => by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun h => ?_⟩
  · let _ : Fintype (finiteStratifiedSpace K).openCone.poset :=
      inferInstanceAs (Fintype (Option PUnit.{1}))
    refine hc ▸ (LTSeries.length_lt_card c).trans_eq ?_
    exact (Fintype.card_option (α := PUnit.{1})).trans (by simp)
  · interval_cases n
    · exact ⟨RelSeries.singleton _ (⊥ : WithBot PUnit.{1}), rfl⟩
    · exact ⟨(RelSeries.singleton _ ((PUnit.unit : PUnit.{1}) : WithBot PUnit.{1})).cons
        (⊥ : WithBot PUnit.{1}) (WithBot.bot_lt_coe _), rfl⟩

variable (K)

theorem exists_coneFiniteSet :
    ∃ A : (upTo 2).Atlas 2 (finiteStratifiedSpace K).openCone, coneCharts K ⊆ A.charts :=
  haveI : Finite (WithUpper (finiteStratifiedSpace K).poset) := inferInstanceAs (Finite PUnit)
  exists_atlas_superset hasRank_openCone_finite (.openCone (isCZeroStratified_finite K))
    isPreAtlas_coneCharts

/-- The open cone on a finite set with a maximal atlas through `coneCharts`. -/
def coneFiniteSet : ConicallySmoothStratifiedSpace :=
  ⟨_, 2, (exists_coneFiniteSet K).choose⟩

end Topology.Conical
