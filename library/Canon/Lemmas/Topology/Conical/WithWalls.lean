import Canon.Lemmas.Topology.Conical.Generation.LocallyBasic
import Canon.Lemmas.Topology.Conical.Walls

/-!
# Manifolds with walls are conically smooth stratified spaces

Let `S` be a part of a normed space and `A` a closed subset, the walls.  Suppose that near every
point `S` is smoothly parametrised by a Euclidean space, or by a basic `ℝⁿ × C(s)` over a set `s` of
sides, whose cone-locus is the wall.  Then these parametrisations belong to exactly one conically
smooth structure of `S`, stratified by the walls and their complement.  The smooth isomorphisms of
such spaces are conically smooth.

## Main definitions

* `Topology.StratifiedSpace.withWalls`: the stratified space.
* `Topology.wallCharts`: the smooth parametrisations by basics.

## Main results

* `Topology.existsUnique_wallCharts_subset`: the conically smooth structure.
* `Topology.isConicallySmoothMap_of_contDiffOn`: smooth isomorphisms are conically smooth.
-/

open Set Filter
open scoped NNReal ContDiff

noncomputable section

namespace Topology

open Conical
open OpenCone (height)
open OpenPartialHomeomorph (univBall univBall_source univBall_target)

/-- Two conically smooth structures agree if charts that belong to both cover the space. -/
theorem ConicallySmoothStructure.eq_of_cover {X : StratifiedSpace.{0}}
    {a b : ConicallySmoothStructure X}
    (h : ∀ x, ∃ φ ∈ a.charts, φ ∈ b.charts ∧ x ∈ range φ.map) : a = b := by
  have key {a b : ConicallySmoothStructure X}
      (h : ∀ x, ∃ φ ∈ a.charts, φ ∈ b.charts ∧ x ∈ range φ.map) :
      IsConicallySmoothMap (X := ⟨X, a⟩) (Y := ⟨X, b⟩) id :=
    isConicallySmoothMap_of_cover ⟨.id _, .id _, fun _ => rfl⟩ rfl fun x => by
      obtain ⟨φ, ha, hb, hx⟩ := h x
      exact ⟨φ, ha, φ, hb, hx, id, rfl, smoothOn_id _ _ _⟩
  have hab := key h
  have hba := key (a := b) (b := a) fun x => (h x).imp fun φ hφ => ⟨hφ.2.1, hφ.1, hφ.2.2⟩
  have hout {a b : ConicallySmoothStructure X} (h : IsConicallySmoothMap (X := ⟨X, a⟩)
      (Y := ⟨X, b⟩) id) {τ} (hτ : τ ∈ a.charts) {φ} (hφ : φ ∈ b.charts) k U
      (hk : EqOn (φ.map ∘ k) τ.map U) : conicallySmoothLevel.SmoothOn τ.str φ.str
        (EuclideanSpace ℝ (Fin τ.dim)) (EuclideanSpace ℝ (Fin φ.dim)) U k := by
    have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have hi (z) (hz : z ∈ τ.map ⁻¹' range φ.map) := Function.invFun_eq hz
    refine ((h.smoothOn hτ hφ hi).mono fun x hx => ⟨k x, hk hx⟩).congr fun x hx =>
      (b.isOpenEmbedding_map hφ).injective ((hk hx).trans (hi x ⟨k x, hk hx⟩).symm)
  have hsub {a b : ConicallySmoothStructure X} (h : IsConicallySmoothMap (X := ⟨X, a⟩)
      (Y := ⟨X, b⟩) id) (h' : IsConicallySmoothMap (X := ⟨X, b⟩) (Y := ⟨X, a⟩) id) :
      a.charts ⊆ b.charts := fun τ hτ =>
    b.mem_charts_of_compatible τ (a.compactSpace_link hτ)
      ((a.rank_lt_of_mem hτ).trans_eq (a.2.hasRank.unique b.2.hasRank))
      (a.isStratifiedOpenEmbedding_map hτ) (fun φ hφ => hout h hτ hφ) fun φ hφ => hout h' hφ hτ
  exact charts_injective ((hsub hab hba).antisymm (hsub hba hab))

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {S : Set M} {A : Set S}

/-- A part of a normed space with a closed subset, the walls, as a stratified space.  The walls lie
below their complement. -/
abbrev StratifiedSpace.withWalls (hA : IsClosed A) : StratifiedSpace.{0} :=
  have h : Continuous fun x : S => WithUpperSet.toUpperSet (x ∉ A) :=
    WithUpperSet.continuous_toUpperSet_iff.2 fun x => by
      by_cases hx : x ∈ A
      · exact .of_forall fun _ h => absurd hx h
      · filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy _ using hy
  { carrier := S
    poset := Prop
    strat := ⟨_, WithUpperSet.continuous_toUpper h⟩
    continuous_toUpperSet := h }

omit [NormedSpace ℝ M] in
theorem StratifiedSpace.hasRank_withWalls (hA : IsClosed A) : (withWalls hA).HasRank 2 := by
  refine .of_nat (m := 2) fun n => ⟨fun ⟨c, hc⟩ => ?_, fun h => ?_⟩
  · exact hc ▸ (LTSeries.length_lt_card (α := Prop) c).trans_eq Fintype.card_prop
  interval_cases n
  · exact ⟨RelSeries.singleton _ True, rfl⟩
  · exact ⟨(RelSeries.singleton _ (⊤ : Prop)).cons ⊥ (show (⊥ : Prop) < ⊤ from bot_lt_top), rfl⟩

/-- The parametrisation `ψ` of a part of a normed space by the basic `E × C(s)` is smooth, up to the
cone-locus, and so is its inverse. -/
structure IsSmoothBasic {s : Set ℤˣ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E × OpenCone s → M) : Prop where
  exists_contDiffOn : ∃ u : E × ℝ → M, ContDiffOn ℝ ∞ u (range (Prod.map id (height (s := s)))) ∧
    ∀ x, u (x.1, height x.2) = ψ x
  exists_inverse : ∃ v : M → E × ℝ, ContDiffOn ℝ ∞ v (range ψ) ∧ ∀ x, v (ψ x) = (x.1, height x.2)

/-- The change between two smooth parametrisations is smooth, and so is its inverse. -/
theorem IsSmoothBasic.exists_change {s s' : Set ℤˣ} {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : E × OpenCone s → M}
    {ψ' : F × OpenCone s' → M} (hψ : IsSmoothBasic ψ) (hψ' : IsSmoothBasic ψ')
    {f : E × OpenCone s → F × OpenCone s'} (hf : ∀ x, ψ' (f x) = ψ x) :
    ∃ (u : E × ℝ → F × ℝ) (v : F × ℝ → E × ℝ),
      ContDiffOn ℝ ∞ u (range (Prod.map id (height (s := s)))) ∧
        (∀ x, u (x.1, height x.2) = ((f x).1, height (f x).2)) ∧
          ContDiffOn ℝ ∞ v (range fun x => ((f x).1, height (f x).2)) ∧
            ∀ x, v ((f x).1, height (f x).2) = (x.1, height x.2) := by
  obtain ⟨⟨u, hu, huψ⟩, v, hv, hvψ⟩ := hψ
  obtain ⟨⟨u', hu', huψ'⟩, v', hv', hvψ'⟩ := hψ'
  refine ⟨v' ∘ u, v ∘ u', hv'.comp hu ?_, fun x => ?_, hv.comp (hu'.mono ?_) ?_, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨f x, (hf x).trans (huψ x).symm⟩
  · rw [Function.comp_apply, huψ, ← hf, hvψ']
  · rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, ((huψ' (f x)).trans (hf x)).symm⟩
  · rw [Function.comp_apply, huψ', hf, hvψ]

/-- The charts of a part of a normed space with walls are its smooth parametrisations by basics
whose cone-locus is a wall, and those by Euclidean spaces off the walls. -/
def wallCharts (hA : IsClosed A) :
    Set (BasicChart ConicallySmoothStructure (StratifiedSpace.withWalls hA)) :=
  {φ | ∃ (n : ℕ) (s : Set ℤˣ) (ψ : EuclideanSpace ℝ (Fin n) × OpenCone s → S),
    φ = ⟨n, finiteStratifiedSpace s, (finiteSet s).str, ψ⟩ ∧ IsOpenEmbedding ψ ∧
      IsSmoothBasic (fun x => (ψ x).1) ∧
        ((∀ x, ψ x ∈ A ↔ x.2 = OpenCone.apex) ∨ s = ∅ ∧ ∀ x, ψ x ∉ A)}

variable {hA : IsClosed A}

/-- The changes between these charts are conically smooth. -/
theorem isSmoothOpenEmbedding_of_mem_wallCharts
    {φ φ' : BasicChart ConicallySmoothStructure (StratifiedSpace.withWalls hA)}
    (hφ : φ ∈ wallCharts hA) (hφ' : φ' ∈ wallCharts hA)
    {f : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin φ'.dim) × OpenCone φ'.link.carrier} (hf : φ'.map ∘ f = φ.map) :
    conicallySmoothLevel.IsSmoothOpenEmbedding φ.str φ'.str (EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ'.dim)) f := by
  obtain ⟨m, s, ψ, rfl, hψ, hψs, h⟩ := hφ
  obtain ⟨n, s', ψ', rfl, hψ', hψs', h'⟩ := hφ'
  have hfe : IsOpenEmbedding f := .of_comp _ hψ' (hf ▸ hψ)
  have hfψ (x) : ψ' (f x) = ψ x := congrFun hf x
  obtain ⟨u, v, hu, huf, hv, hvf⟩ := hψs.exists_change hψs' (f := f)
    fun x => congrArg Subtype.val (hfψ x)
  have hs : ContDiff ℝ ∞ fun p => u (p, 0) :=
    hu.comp_contDiff (by fun_prop) fun p => ⟨(p, OpenCone.apex), rfl⟩
  have hsf : (fun p => u (p, 0)) =
      fun p => ((f (p, OpenCone.apex)).1, height (f (p, OpenCone.apex)).2) :=
    funext fun p => huf (p, OpenCone.apex)
  rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
  · exact isSmoothOpenEmbedding_of_sides hfe (fun x => ((h' _).symm.trans
      (by rw [hfψ])).trans (h x)) hu huf hv hvf
  · exact absurd (hfψ _ ▸ (h (0, OpenCone.apex)).2 rfl) (h' _)
  · exact isSmoothOpenEmbedding_off_locus _ hfe (fun x hx => h x (hfψ x ▸ (h' _).2 hx)) (hsf ▸ hs)
      hv.fst fun x => congrArg Prod.fst (hvf x)
  · refine ⟨hfe, smoothOn_of_contDiffOn _ _ isOpen_univ ((hsf ▸ hs).fst.contDiffOn), fun g hg =>
      smoothOn_of_contDiffOn _ _ hfe.isOpen_range ?_⟩
    refine (hv.fst.comp (f := fun p => (p, (0 : ℝ))) (by fun_prop) ?_).congr fun p ⟨x, hx⟩ => ?_
    · rintro p ⟨x, hx⟩
      exact ⟨x, congrArg (Prod.map id height) hx⟩
    · rw [← hx, hg x]
      exact congrArg Prod.fst ((hvf x).symm.trans (congrArg (v ∘ Prod.map id height) hx))

/-- The charts are open embeddings of stratified spaces. -/
theorem isStratifiedOpenEmbedding_of_mem_wallCharts
    {φ : BasicChart ConicallySmoothStructure (StratifiedSpace.withWalls hA)}
    (hφ : φ ∈ wallCharts hA) : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link)
        (StratifiedSpace.withWalls hA).strat φ.map := by
  obtain ⟨n, s, ψ, rfl, hψ, -, h⟩ := hφ
  have hbot (c : OpenCone s) :
      WithUpper.ofUpper ((finiteStratifiedSpace s).openConeStrat c) = ⊥ ↔ c = OpenCone.apex := by
    refine ⟨fun hc => (OpenCone.eq_apex_or_eq_mk c).resolve_right ?_, fun hc => hc ▸ rfl⟩
    rintro ⟨t, k, ht, rfl⟩
    exact WithBot.coe_ne_bot ((congrArg WithUpper.ofUpper
      (StratifiedSpace.openConeStrat_mk _ ht.ne' k)).symm.trans hc)
  let base (p : WithUpper (WithBot PUnit.{1})) : WithUpper Prop :=
    WithUpper.toUpper (WithUpper.ofUpper p = ⊥ → ψ (0, OpenCone.apex) ∉ A)
  have hmono : Monotone base := fun p q hpq hp hq => hp (le_bot_iff.1 (hq ▸ hpq))
  have hcomm (x : EuclideanSpace ℝ (Fin n) × OpenCone s) :
      WithUpper.toUpper (ψ x ∉ A) = base ((finiteStratifiedSpace s).openConeStrat x.2) := by
    refine congrArg WithUpper.toUpper (propext ?_)
    rw [hbot]
    rcases h with h | ⟨-, h⟩ <;> simp [h]
  have : Finite (WithBot PUnit.{1}) := inferInstanceAs (Finite (Option PUnit.{1}))
  refine ⟨hψ, ⟨⟨ψ, hψ.continuous⟩, ⟨base, continuous_of_monotone_of_finite hmono⟩, hcomm⟩, rfl, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have hsub (p q : WithBot PUnit.{1}) (h : p = ⊥ ↔ q = ⊥) : p = q := by
    induction p using WithBot.recBotCoe <;> induction q using WithBot.recBotCoe <;> simp_all
  refine WithUpper.ofUpper.injective (hsub _ _ ((hbot _).trans (.trans ?_ (hbot _).symm)))
  rcases h with h | ⟨rfl, -⟩
  · rw [← h, ← h]
    exact not_iff_not.1 (iff_of_eq (congrArg WithUpper.ofUpper
      ((hcomm x).trans (hxy.trans (hcomm y).symm))))
  · exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- **The smooth parametrisations of a manifold with walls, by basics, belong to exactly one
conically smooth structure** of the space, if they lie in all neighbourhoods of its points. -/
theorem existsUnique_wallCharts_subset
    (h : ∀ x : S, ∀ O ∈ 𝓝 x, ∃ φ ∈ wallCharts hA, x ∈ range φ.map ∧ range φ.map ⊆ O) :
    ∃! a : ConicallySmoothStructure (StratifiedSpace.withWalls hA), wallCharts hA ⊆ a.charts := by
  have hcov (x : S) : ∃ φ ∈ wallCharts hA, x ∈ range φ.map :=
    (h x univ Filter.univ_mem).imp fun φ h => ⟨h.1, h.2.1⟩
  choose φ hφ hx using hcov
  have hc {φ} (hφ : φ ∈ wallCharts hA) :
      CompactSpace φ.link.carrier ∧ ∃ c : LTSeries Prop, c.length = φ.str.1 := by
    obtain ⟨n, s, ψ, rfl, -⟩ := hφ
    exact ⟨inferInstanceAs (CompactSpace s), (StratifiedSpace.hasRank_withWalls hA).exists_length_eq
      (Nat.cast_lt.2 Nat.one_lt_two : ((1 : ℕ) : ℕ∞) < (2 : ℕ))⟩
  have he {φ} (hφ : φ ∈ wallCharts hA) := isStratifiedOpenEmbedding_of_mem_wallCharts hφ
  have hX : IsCZeroStratified (StratifiedSpace.withWalls hA) := by
    refine ConicallySmoothStructure.isCZeroStratified_of_basics φ (fun x => (hc (hφ x)).1)
      (fun x => (he (hφ x)).1) hx fun x z z' => ?_
    obtain ⟨-, F, hF, hFi⟩ := he (hφ x)
    have hst z : (StratifiedSpace.withWalls hA).strat ((φ x).map z) =
      F.base ((φ x).link.openConeStrat z.2) := hF ▸ F.comm z
    rw [hst, hst]
    exact ⟨fun h => hFi (mem_range_self z) (mem_range_self z') h, congrArg F.base⟩
  obtain ⟨a, ha⟩ := exists_subset_charts (StratifiedSpace.hasRank_withWalls hA) hX
    (fun φ hφ => ⟨(hc hφ).1, (hc hφ).2, he hφ⟩)
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (forall_mem_image.2 fun φ hφ => (he hφ).1.isOpen_range) fun x O hx hO =>
        let ⟨φ, hφ, h⟩ := h x O (hO.mem_nhds hx)
        ⟨_, mem_image_of_mem _ hφ, h⟩)
    fun φ hφ φ' hφ' f hf => isSmoothOpenEmbedding_of_mem_wallCharts hφ hφ' hf
  exact ⟨a, ha, fun b hb => ConicallySmoothStructure.eq_of_cover fun x =>
    ⟨φ x, hb (hφ x), ha (hφ x), hx x⟩⟩

/-- A smooth parametrisation is an embedding. -/
theorem IsSmoothBasic.isEmbedding {s : Set ℤˣ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : E × OpenCone s → M} (hψ : IsSmoothBasic ψ) : IsEmbedding ψ := by
  obtain ⟨⟨u, hu, huψ⟩, v, hv, hvψ⟩ := hψ
  have he : IsEmbedding (Prod.map id height : E × OpenCone s → E × ℝ) :=
    .prodMap .id OpenCone.isLinear_height.isClosedEmbedding.isEmbedding
  have hψ : Continuous ψ := (hu.continuousOn.comp_continuous he.continuous
    fun x => mem_range_self x).congr huψ
  have hr : IsEmbedding (rangeFactorization ψ) := .of_comp (g := (range ψ).domRestrict v)
    (hψ.subtype_mk _) hv.continuousOn.domRestrict
      ((funext hvψ : (range ψ).domRestrict v ∘ rangeFactorization ψ = _) ▸ he)
  exact IsEmbedding.subtypeVal.comp hr

/-- A space that near a point is given by the chart `φ`, with the inverse `κ`, has charts in all
neighbourhoods of the point. -/
theorem exists_mem_wallCharts {n : ℕ} {s : Set ℤˣ} {y : S}
    {φ : M → EuclideanSpace ℝ (Fin n) × ℝ} {κ : EuclideanSpace ℝ (Fin n) × ℝ → M}
    (h₀ : (φ y).2 = 0) (hφ : ∀ᶠ z in 𝓝 y.1, ContDiffAt ℝ ∞ φ z)
    (hκ : ∀ᶠ a in 𝓝 (φ y), ContDiffAt ℝ ∞ κ a)
    (hφκ : ∀ᶠ a in 𝓝 (φ y), a.2 ∈ range (height (s := s)) → φ (κ a) = a)
    (hS : ∀ᶠ z in 𝓝 y.1, z ∈ S ↔ (φ z).2 ∈ range (height (s := s)) ∧ κ (φ z) = z)
    (hwall : (∀ᶠ z : S in 𝓝 y, z ∈ A ↔ (φ z).2 = 0) ∨ s = ∅ ∧ ∀ᶠ z : S in 𝓝 y, z ∉ A)
    {O : Set S} (hO : O ∈ 𝓝 y) :
    ∃ χ ∈ wallCharts hA, y ∈ range χ.map ∧ range χ.map ⊆ O := by
  obtain ⟨W, hW, hwall⟩ : ∃ W ∈ 𝓝 y,
      (∀ z ∈ W, z ∈ A ↔ (φ z).2 = 0) ∨ s = ∅ ∧ ∀ z ∈ W, z ∉ A := by
    rcases hwall with h | ⟨h, h'⟩
    exacts [⟨_, h, .inl fun _ => id⟩, ⟨_, h', .inr ⟨h, fun _ => id⟩⟩]
  obtain ⟨N, hN, hNO⟩ := (mem_nhds_subtype _ _ _).1 (inter_mem hO hW)
  obtain ⟨N', hN', hN'o, hyN'⟩ := eventually_nhds_iff.1 (hφ.and (hS.and hN))
  have hy := (hS.self_of_nhds.1 y.2).2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hκ.and (hφκ.and
    (hκ.self_of_nhds.continuousAt.eventually (hy.symm ▸ hN'o.mem_nhds hyN'))))
  -- the parametrisation of a small box
  let β := (univBall (φ y).1 r).prod (univBall (φ y).2 r)
  have hs (a) : a ∈ β.source := by simp [β]
  have ht : β.target = Metric.ball (φ y) r := by
    simp [β, univBall_target _ hr, ball_prod_same]
  have hβ (a) : β a ∈ Metric.ball (φ y) r := ht ▸ β.map_source (hs a)
  have hβ₂ (a) : ∃ t : ℝ, 0 < t ∧ (β a).2 = t • a.2 := by
    refine ⟨r * (√(1 + ‖a.2‖ ^ 2))⁻¹, by positivity, ?_⟩
    simp [β, univBall, hr, h₀, OpenPartialHomeomorph.univUnitBall, mul_assoc]
  have hβr (a) : (β a).2 ∈ range (height (s := s)) ↔ a.2 ∈ range (height (s := s)) := by
    obtain ⟨t, ht, h⟩ := hβ₂ a
    rw [h, OpenCone.mem_range_height_iff, OpenCone.mem_range_height_iff,
      smul_nonneg_iff_nonneg_of_pos_left ht, smul_nonpos_iff_nonpos_of_pos_left ht]
  have hβc : ContDiff ℝ ∞ β :=
    (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
  have hβ'c : ContDiffOn ℝ ∞ β.symm (Metric.ball (φ y) r) := by
    rw [← ball_prod_same]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.prodMap
      OpenPartialHomeomorph.contDiffOn_univBall_symm
  let ψ (x : EuclideanSpace ℝ (Fin n) × OpenCone s) : M := κ (β (x.1, height x.2))
  have hφψ (x) : φ (ψ x) = β (x.1, height x.2) :=
    (hball _ (hβ _)).2.1 ((hβr _).2 (mem_range_self _))
  have hψN (x) : ψ x ∈ N' := (hball _ (hβ _)).2.2
  have hψS (x) : ψ x ∈ S := (hN' _ (hψN x)).2.1.2 ⟨by
    rw [hφψ]; exact (hβr _).2 (mem_range_self _), congrArg κ (hφψ x)⟩
  have hψs : IsSmoothBasic ψ := by
    refine ⟨⟨κ ∘ β, ?_, fun _ => rfl⟩, β.symm ∘ φ, ?_, fun x => ?_⟩
    · exact (ContDiffOn.comp (fun a ha => (hball a ha).1.contDiffWithinAt) hβc.contDiffOn
        fun a _ => hβ a).mono (subset_univ _)
    · refine hβ'c.comp (fun z hz => ?_) ?_
      · obtain ⟨x, rfl⟩ := hz
        exact (hN' _ (hψN x)).1.contDiffWithinAt
      · rintro _ ⟨x, rfl⟩
        exact hφψ x ▸ hβ _
    · rw [Function.comp_apply, hφψ, β.left_inv (hs _)]
  have hrange : range (fun x => (⟨ψ x, hψS x⟩ : S)) =
      {z : S | z.1 ∈ N' ∩ φ ⁻¹' Metric.ball (φ y) r} := by
    refine Subset.antisymm ?_ fun z ⟨hz, hz'⟩ => ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨hψN x, mem_preimage.2 (hφψ x ▸ hβ _)⟩
    · obtain ⟨h₁, h₂⟩ := (hN' _ hz).2.1.1 z.2
      have h₃ : β (β.symm (φ z)) = φ z := β.right_inv (ht ▸ hz')
      obtain ⟨c, hc⟩ := (hβr _).1 (h₃.symm ▸ h₁)
      refine ⟨((β.symm (φ z)).1, c), Subtype.ext ?_⟩
      show κ (β (_, height c)) = z
      rw [hc, h₃, h₂]
  refine ⟨_, ⟨n, s, fun x => ⟨ψ x, hψS x⟩, rfl, ⟨.of_comp (hψs.isEmbedding.continuous.subtype_mk _)
    continuous_subtype_val hψs.isEmbedding, hrange ▸ ?_⟩, hψs, ?_⟩, hrange ▸ ⟨hyN', ?_⟩, ?_⟩
  · exact (ContinuousOn.isOpen_inter_preimage
      (fun z hz => (hN' z hz).1.continuousAt.continuousWithinAt) hN'o Metric.isOpen_ball).preimage
        continuous_subtype_val
  · refine hwall.imp (fun h x => ?_) fun h => ⟨h.1, fun x => h.2 _ (hNO (hN' _ (hψN x)).2.2).2⟩
    obtain ⟨t, ht, h'⟩ := hβ₂ (x.1, height x.2)
    rw [h _ (hNO (hN' _ (hψN x)).2.2).2, hφψ, h', smul_eq_zero_iff_right ht.ne',
      ← OpenCone.isLinear_height.map_apex,
      OpenCone.isLinear_height.isClosedEmbedding.injective.eq_iff]
  · exact Metric.mem_ball_self hr
  · rintro _ ⟨x, rfl⟩
    exact (hNO (hN' _ (hψN x)).2.2).1

/-- A smooth isomorphism of manifolds with walls is conically smooth. -/
theorem isConicallySmoothMap_of_contDiffOn {M' : Type} [NormedAddCommGroup M'] [NormedSpace ℝ M']
    {S' : Set M'} {A' : Set S'} {hA' : IsClosed A'}
    {a : ConicallySmoothStructure (StratifiedSpace.withWalls hA)}
    {a' : ConicallySmoothStructure (StratifiedSpace.withWalls hA')} (ha : wallCharts hA ⊆ a.charts)
    (ha' : wallCharts hA' ⊆ a'.charts) (hcov : ∀ x, ∃ φ ∈ wallCharts hA, x ∈ range φ.map)
    {f : M → M'} {g : M' → M} (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S') (e : S ≃ₜ S')
    (hfe : ∀ x : S, f x = e x) (hge : ∀ x : S', g x = e.symm x) (he : ∀ x, e x ∈ A' ↔ x ∈ A) :
    IsConicallySmoothMap (X := ⟨_, a⟩) (Y := ⟨_, a'⟩) e := by
  refine isConicallySmoothMap_of_cover ⟨⟨e, e.continuous⟩, .id _, fun x =>
    congrArg WithUpper.toUpper (propext (not_congr (he x)))⟩ rfl fun x => ?_
  obtain ⟨φ, hφ, hx⟩ := hcov x
  obtain ⟨n, s, ψ, rfl, hψ, ⟨⟨u, hu, huψ⟩, v, hv, hvψ⟩, h⟩ := id hφ
  refine ⟨_, ha hφ, ⟨n, finiteStratifiedSpace s, (finiteSet s).str, e ∘ ψ⟩, ha' ⟨n, s, e ∘ ψ, rfl,
    e.isOpenEmbedding.comp hψ, ⟨⟨f ∘ u, hf.comp hu ?_, fun x => ?_⟩, v ∘ g, hv.comp (hg.mono ?_) ?_,
      fun x => ?_⟩, by simpa [he] using h⟩, hx, id, rfl, smoothOn_id _ _ _⟩
  · rintro _ ⟨x, rfl⟩
    exact (huψ x).symm ▸ (ψ x).2
  · rw [Function.comp_apply, huψ, hfe, Function.comp_apply]
  · rintro _ ⟨x, rfl⟩
    exact (e (ψ x)).2
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, by simp [hge]⟩
  · rw [Function.comp_apply, Function.comp_apply, hge, e.symm_apply_apply, hvψ]

end Topology
