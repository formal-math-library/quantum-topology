/-
The structure of a stratified subspace.
-/
import Canon.Lemmas.Topology.Conical.MetStrata
import Canon.Lemmas.Topology.Conical.OpenSubspace
import Canon.Lemmas.Topology.Conical.Pruned
import Canon.Lemmas.Topology.Conical.Subspace.Universal

/-!
# The structure of a stratified subspace

A closed stratified subspace of a compact conically smooth stratified space has a conically smooth
structure of its own, by induction on the rank.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

/-- A point off the apex lies in the cone on a subset exactly when it lies over the subset. -/
theorem OpenCone.mk_mem_insert_image2_iff {X : Type} {s : Set X} {t : ℝ≥0} (ht : t ≠ 0) {x : X} :
    mk t x ∈ insert apex (image2 mk univ s) ↔ x ∈ s := by
  constructor
  · rintro (h | ⟨r, -, y, hy, h⟩)
    · exact absurd (mk_eq_apex_iff.1 h) ht
    · rcases mk_eq_mk_iff.1 h with ⟨-, rfl⟩ | ⟨-, h⟩
      · exact hy
      · exact absurd h ht
  · exact fun h => Or.inr ⟨t, mem_univ t, x, h, rfl⟩

/-- The cone on a subset is kept by the scalings. -/
theorem OpenCone.scale_mem_insert_image2_iff {X : Type} {s : Set X} {r : ℝ≥0} (hr : r ≠ 0)
    {c : OpenCone X} :
    scale r c ∈ insert apex (image2 mk univ s) ↔ c ∈ insert apex (image2 mk univ s) := by
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, ht, rfl⟩
  · rw [scale_apex]
  · rw [scale_mk, mk_mem_insert_image2_iff (mul_ne_zero hr ht.ne'),
      mk_mem_insert_image2_iff ht.ne']

open OpenPartialHomeomorph ConicalLevel

/-- A stratified subspace is straight in arbitrarily small charts centred at a given point. -/
theorem IsStratifiedSubspace.exists_chart_subset {Y : ConicallySmoothStratifiedSpace}
    {A : Set Y.carrier} (h : IsStratifiedSubspace Y A) {y : Y.carrier} (hy : y ∈ A)
    {N : Set Y.carrier} (hN : IsOpen N) (hyN : y ∈ N) :
    ∃ ψ ∈ Y.str.charts, ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin ψ.dim)))
      (Z₀ : Set ψ.link.carrier), ψ.map (0, OpenCone.apex) = y ∧ range ψ.map ⊆ N ∧ IsClosed Z₀ ∧
        ψ.map ⁻¹' A = (V : Set (EuclideanSpace ℝ (Fin ψ.dim))) ×ˢ
          insert OpenCone.apex (image2 OpenCone.mk univ Z₀) ∧
        IsStratifiedSubspace ⟨ψ.link, ψ.str⟩ Z₀ := by
  rw [IsStratifiedSubspace] at h
  obtain ⟨ψ, hψ, V, Z₀, hψy, hZ₀, hA, hs⟩ := h y hy
  have := Y.str.compactSpace_link hψ
  obtain ⟨r, ε, hr, hε, hsub⟩ := Conical.exists_ball_shrink_subset (X := ψ.link.carrier)
    (0 : EuclideanSpace ℝ (Fin ψ.dim)) (N := ψ.map ⁻¹' N)
    (((Y.str.isOpenEmbedding_map hψ).continuous.isOpen_preimage _ hN).mem_nhds
      (show ψ.map _ ∈ N from hψy ▸ hyN))
  obtain ⟨hσ, hσs⟩ := ψ.str.isSmoothOpenEmbedding_ball_shrink
    (0 : EuclideanSpace ℝ (Fin ψ.dim)) hr hε
  have hu : ∀ v : EuclideanSpace ℝ (Fin ψ.dim), ∃ a : ℝ, a ≠ 0 ∧
      univBall (0 : EuclideanSpace ℝ (Fin ψ.dim)) r v = a • v := fun v => by
    refine ⟨r * (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹, mul_ne_zero hr.ne' (by positivity), ?_⟩
    simp [univBall, hr, unitBallBall, univUnitBall_apply, mul_smul]
  refine ⟨_, Y.str.comp_mem_charts hψ ψ.dim ψ.str this (Y.str.rank_lt_of_mem hψ) _
    ((Y.str.isStratifiedOpenEmbedding_map hψ).comp hσs) hσ, V, Z₀, ?_, ?_, hZ₀, ?_, hs⟩
  · show ψ.map (univBall 0 r 0, Conical.shrink ε OpenCone.apex) = y
    rw [univBall_apply_zero, Conical.shrink_apex, hψy]
  · rintro _ ⟨z, rfl⟩
    exact hsub z
  · ext ⟨v, c⟩
    obtain ⟨a, ha, hv⟩ := hu v
    show (univBall 0 r v, Conical.shrink ε c) ∈ ψ.map ⁻¹' A ↔ _
    rw [hA, hv]
    exact and_congr (V.smul_mem_iff ha) (OpenCone.scale_mem_insert_image2_iff
      (Real.toNNReal_pos.2 (by positivity)).ne')

/-- An open embedding of a basic whose link meets all its strata is stratified when it keeps the
order of the strata and keeps different strata apart; the target has then a longer chain of
strata than the link. -/
theorem isStratifiedOpenEmbedding_of_surjective {E : Type} [TopologicalSpace E] [Nonempty E]
    {L M : StratifiedSpace.{0}} [Finite L.poset] (hL : Function.Surjective L.strat)
    {m : E × OpenCone L.carrier → M.carrier} (hm : IsOpenEmbedding m)
    (hmono : ∀ z z', L.openConeStrat z.2 ≤ L.openConeStrat z'.2 → M.strat (m z) ≤ M.strat (m z'))
    (hrefl : ∀ z z', M.strat (m z) = M.strat (m z') → L.openConeStrat z.2 = L.openConeStrat z'.2) :
    IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat E L) M.strat m ∧
      ∃ u : WithBot L.poset → M.poset, StrictMono u := by
  choose sec hsec using fun q => (L.surjective_openConeStrat hL q)
  let β : WithUpper (WithBot L.poset) → WithUpper M.poset := fun q =>
    M.strat (m (Classical.arbitrary E, sec q))
  have hβ : Monotone β := fun q q' h => hmono _ _ (by
    show L.openConeStrat (sec q) ≤ L.openConeStrat (sec q')
    rwa [hsec, hsec])
  have hβi : Function.Injective β := fun q q' h => by
    have := hrefl _ _ h
    change L.openConeStrat (sec q) = L.openConeStrat (sec q') at this
    rwa [hsec, hsec] at this
  have : Finite (WithBot L.poset) := inferInstanceAs (Finite (Option L.poset))
  refine ⟨⟨hm, ⟨⟨m, hm.continuous⟩, ⟨β, continuous_of_monotone_of_finite hβ⟩, fun z => ?_⟩, rfl,
    hβi.injOn⟩, fun q => WithUpper.ofUpper (β (WithUpper.toUpper q)), fun q q' h =>
      lt_of_le_of_ne (hβ h.le) fun e => h.ne (hβi e)⟩
  exact le_antisymm (hmono _ _ (hsec _).ge) (hmono _ _ (hsec _).le)

/-- The strata of a stratified subspace are ordered as in the whole space. -/
theorem IsStratifiedInclusion.strat_le_iff {S Y : ConicallySmoothStratifiedSpace}
    {i : S.carrier → Y.carrier} (h : IsStratifiedInclusion S Y i) (s s' : S.carrier) :
    Y.toStratifiedSpace.strat (i s) ≤ Y.toStratifiedSpace.strat (i s') ↔
      S.toStratifiedSpace.strat s ≤ S.toStratifiedSpace.strat s' := by
  rw [IsStratifiedInclusion] at h
  obtain ⟨⟨F, rfl⟩, -, hle, -⟩ := h
  refine ⟨hle s s', fun h => ?_⟩
  rw [F.comm, F.comm]
  exact monotone_of_continuous_withUpper F.base.continuous h

/-- A map that keeps the order of the strata both ways does so on the cones. -/
theorem openConeStrat_map_le_iff {L Z : StratifiedSpace.{0}} {i : L.carrier → Z.carrier}
    (h : ∀ s s', Z.strat (i s) ≤ Z.strat (i s') ↔ L.strat s ≤ L.strat s')
    (c c' : OpenCone L.carrier) :
    Z.openConeStrat (OpenCone.map i c) ≤ Z.openConeStrat (OpenCone.map i c') ↔
      L.openConeStrat c ≤ L.openConeStrat c' := by
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, x, ht, rfl⟩
  · exact iff_of_true (bot_le (α := WithBot Z.poset)) (bot_le (α := WithBot L.poset))
  rcases OpenCone.eq_apex_or_eq_mk c' with rfl | ⟨t', x', ht', rfl⟩
  · rw [OpenCone.map_mk, OpenCone.map_apex, StratifiedSpace.openConeStrat_mk _ ht.ne',
      StratifiedSpace.openConeStrat_mk _ ht.ne', StratifiedSpace.openConeStrat_apex,
      StratifiedSpace.openConeStrat_apex]
    exact iff_of_false
      (fun h => WithBot.coe_ne_bot (le_bot_iff.1 (show (_ : WithBot Z.poset) ≤ ⊥ from h)))
      fun h => WithBot.coe_ne_bot (le_bot_iff.1 (show (_ : WithBot L.poset) ≤ ⊥ from h))
  · rw [OpenCone.map_mk, OpenCone.map_mk, StratifiedSpace.openConeStrat_mk _ ht.ne',
      StratifiedSpace.openConeStrat_mk _ ht.ne', StratifiedSpace.openConeStrat_mk _ ht'.ne',
      StratifiedSpace.openConeStrat_mk _ ht'.ne']
    exact WithBot.coe_le_coe.trans ((h x x').trans WithBot.coe_le_coe.symm)

/-- In the charts `τ` of a space and `ψ` of `Y`, the map `i` between the spaces is the standard
inclusion `l × C(j)` of a basic with compact link, and the basic is the whole preimage of the
image of `i`. -/
structure IsStraightIn {M : StratifiedSpace.{0}} {Y : ConicallySmoothStratifiedSpace}
    (i : M.carrier → Y.carrier) (τ : BasicChart ConicallySmoothStructure M)
    (ψ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace)
    (l : EuclideanSpace ℝ (Fin τ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim))
    (j : τ.link.carrier → ψ.link.carrier) : Prop where
  mem : ψ ∈ Y.str.charts
  compactSpace : CompactSpace τ.link.carrier
  injective : Function.Injective l
  comp_map : i ∘ τ.map = ψ.map ∘ Prod.map l (OpenCone.map j)
  preimage : ψ.map ⁻¹' range i = range (Prod.map l (OpenCone.map j))
  inclusion : IsStratifiedInclusion ⟨τ.link, τ.str⟩ ⟨ψ.link, ψ.str⟩ j

namespace IsStraightIn

variable {M : StratifiedSpace.{0}} {Y : ConicallySmoothStratifiedSpace} {i : M.carrier → Y.carrier}
  {τ τ' : BasicChart ConicallySmoothStructure M}
  {ψ ψ' : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}
  {l : EuclideanSpace ℝ (Fin τ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim)}
  {l' : EuclideanSpace ℝ (Fin τ'.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ'.dim)}
  {j : τ.link.carrier → ψ.link.carrier} {j' : τ'.link.carrier → ψ'.link.carrier}

theorem isClosedEmbedding_link (h : IsStraightIn i τ ψ l j) : IsClosedEmbedding j := by
  have := h.compactSpace
  have hj := h.inclusion
  rw [IsStratifiedInclusion] at hj
  exact hj.2.1.continuous.isClosedEmbedding hj.2.1.injective

theorem isClosedEmbedding (h : IsStraightIn i τ ψ l j) :
    IsClosedEmbedding (Prod.map l (OpenCone.map j)) :=
  (l.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 h.injective)).prodMap
    (OpenCone.isClosedEmbedding_map h.isClosedEmbedding_link)

theorem range_map (h : IsStraightIn i τ ψ l j) (hi : Function.Injective i) :
    range τ.map = i ⁻¹' range ψ.map := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (congrFun h.comp_map z).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ : w ∈ range (Prod.map l (OpenCone.map j)) := h.preimage ▸ ⟨x, hw.symm⟩
    exact ⟨z, hi ((congrFun h.comp_map z).trans hw)⟩

theorem isOpenEmbedding (h : IsStraightIn i τ ψ l j) (hi : IsEmbedding i) :
    IsOpenEmbedding τ.map := by
  have hψ := Y.str.isOpenEmbedding_map h.mem
  have hc : IsEmbedding (i ∘ τ.map) :=
    h.comp_map ▸ hψ.isEmbedding.comp h.isClosedEmbedding.isEmbedding
  refine ⟨.of_comp (hi.continuous_iff.2 hc.continuous) hi.continuous hc, ?_⟩
  rw [h.range_map hi.injective]
  exact hψ.isOpen_range.preimage hi.continuous

theorem strat_le_iff (h : IsStraightIn i τ ψ l j)
    (hle : ∀ x x', Y.toStratifiedSpace.strat (i x) ≤ Y.toStratifiedSpace.strat (i x') ↔
      M.strat x ≤ M.strat x')
    (z z' : EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier) :
    (τ.link.openConeStrat z.2 ≤ τ.link.openConeStrat z'.2 →
        M.strat (τ.map z) ≤ M.strat (τ.map z')) ∧
      (M.strat (τ.map z) = M.strat (τ.map z') →
        τ.link.openConeStrat z.2 = τ.link.openConeStrat z'.2) := by
  have hj := openConeStrat_map_le_iff h.inclusion.strat_le_iff
  obtain ⟨-, F, hF, hinj⟩ := Y.str.isStratifiedOpenEmbedding_map h.mem
  have hstrat : ∀ z, Y.toStratifiedSpace.strat (i (τ.map z)) =
      F.base (ψ.link.openConeStrat (OpenCone.map j z.2)) := fun z => by
    rw [← show F.toContinuousMap (Prod.map l (OpenCone.map j) z) = i (τ.map z) from
      (congrFun hF _).trans (congrFun h.comp_map z).symm]
    exact F.comm _
  refine ⟨fun hz => (hle _ _).1 ?_, fun hz => ?_⟩
  · rw [hstrat, hstrat]
    exact monotone_of_continuous_withUpper F.base.continuous ((hj _ _).2 hz)
  · have hz' : F.base (ψ.link.openConeStrat (OpenCone.map j z.2)) =
        F.base (ψ.link.openConeStrat (OpenCone.map j z'.2)) := by
      rw [← hstrat, ← hstrat]
      exact le_antisymm ((hle _ _).2 hz.le) ((hle _ _).2 hz.ge)
    have := hinj ⟨(0, _), rfl⟩ ⟨(0, _), rfl⟩ hz'
    exact le_antisymm ((hj _ _).1 (le_of_eq this)) ((hj _ _).1 (ge_of_eq this))

/-- A straight chart with a link that meets all its strata is an open embedding of stratified
spaces, and its link has smaller rank. -/
theorem isStratifiedOpenEmbedding (h : IsStraightIn i τ ψ l j) (hi : IsEmbedding i)
    (hle : ∀ x x', Y.toStratifiedSpace.strat (i x) ≤ Y.toStratifiedSpace.strat (i x') ↔
      M.strat x ≤ M.strat x') (hs : Function.Surjective τ.link.strat) :
    IsStratifiedOpenEmbedding
        (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin τ.dim)) τ.link) M.strat τ.map ∧
      ∀ r, M.HasRank r → τ.str.1 < r := by
  have := h.compactSpace
  have : Finite τ.link.poset := by
    have : Finite (WithUpper τ.link.poset) :=
      finite_univ_iff.1 (hs.range_eq ▸ τ.str.finite_range_strat)
    exact this
  obtain ⟨h₁, u, hu⟩ := isStratifiedOpenEmbedding_of_surjective hs (h.isOpenEmbedding hi)
    (fun z z' => (h.strat_le_iff hle z z').1) fun z z' => (h.strat_le_iff hle z z').2
  exact ⟨h₁, fun r hr => τ.str.rank_lt_of_strictMono τ.str.2.hasRank.ne_top hr hu⟩

/-- A map into a straight chart is conically smooth when it is so as a map to `Y`. -/
theorem smoothOn (h : IsStraightIn i τ ψ l j) {X : StratifiedSpace.{0}}
    (a : ConicallySmoothStructure X) [CompactSpace X.carrier] {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {U : Set (G × OpenCone X.carrier)} (hU : IsOpen U)
    {g : G × OpenCone X.carrier → EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier}
    {k : G × OpenCone X.carrier → EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    (hk : conicallySmoothLevel.SmoothOn a ψ.str G (EuclideanSpace ℝ (Fin ψ.dim)) U k)
    (hg : EqOn (i ∘ τ.map ∘ g) (ψ.map ∘ k) U) :
    conicallySmoothLevel.SmoothOn a τ.str G (EuclideanSpace ℝ (Fin τ.dim)) U g := by
  have := h.compactSpace
  refine h.inclusion.smoothOn_of_comp h.injective hU (hk.congr fun z hz => ?_)
  exact (Y.str.isOpenEmbedding_map h.mem).injective
    ((congrFun h.comp_map (g z)).symm.trans (hg hz))

/-- The transition maps of straight charts are conically smooth. -/
theorem smoothOn_transition (h : IsStraightIn i τ ψ l j) (h' : IsStraightIn i τ' ψ' l' j')
    {U : Set (EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier)} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier →
      EuclideanSpace ℝ (Fin τ'.dim) × OpenCone τ'.link.carrier} (hg : EqOn (τ'.map ∘ g) τ.map U) :
    conicallySmoothLevel.SmoothOn τ.str τ'.str (EuclideanSpace ℝ (Fin τ.dim))
      (EuclideanSpace ℝ (Fin τ'.dim)) U g := by
  have := h.compactSpace
  have := Y.str.compactSpace_link h.mem
  have : Nonempty (EuclideanSpace ℝ (Fin ψ'.dim) × OpenCone ψ'.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have hr : ∀ z ∈ U, ψ.map (Prod.map l (OpenCone.map j) z) = i (τ'.map (g z)) := fun z hz =>
    (congrFun h.comp_map z).symm.trans (congrArg i (hg hz).symm)
  have hmem : ∀ z ∈ U, ψ.map (Prod.map l (OpenCone.map j) z) ∈ range ψ'.map := fun z hz =>
    ⟨_, (congrFun h'.comp_map (g z)).symm.trans (hr z hz).symm⟩
  refine h'.smoothOn τ.str hU ((Topology.smoothOn_transition Y.str h.mem h'.mem
    (Function.invFun ψ'.map ∘ ψ.map) (ψ.map ⁻¹' range ψ'.map)
    fun w hw => Function.invFun_eq hw).comp
      (h.inclusion.isConicallySmoothMap.smoothOn_inclusion l U) hmem) fun z hz => ?_
  exact (hr z hz).symm.trans (Function.invFun_eq (hmem z hz)).symm

end IsStraightIn

/-- A linear subspace of a Euclidean space is the image of an injective linear map. -/
theorem exists_injective_range_eq {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ (k : ℕ) (l : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      Function.Injective l ∧ range l = V := by
  let e := (stdOrthonormalBasis ℝ V).repr.symm
  refine ⟨_, V.subtypeL.comp e.toLinearIsometry.toContinuousLinearMap,
    Subtype.val_injective.comp e.injective, ?_⟩
  exact (e.surjective.range_comp _).trans Subtype.range_val

/-- A closed stratified subspace of a compact space has a conically smooth structure on the strata
that it meets. -/
theorem IsStratifiedSubspace.exists_isStratifiedInclusion {Y : ConicallySmoothStratifiedSpace}
    [CompactSpace Y.carrier] {A : Set Y.carrier} (h : IsStratifiedSubspace Y A) (hA : IsClosed A) :
    ∃ (S : ConicallySmoothStratifiedSpace) (i : S.carrier → Y.carrier),
      IsStratifiedInclusion S Y i ∧ range i = A ∧
        Function.Surjective S.toStratifiedSpace.strat := by
  induction hn : Y.str.1 using WellFoundedLT.induction generalizing Y with
  | _ n ih =>
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  let M := (Y.restrictStratified A).metStrata
  let i : M.carrier → Y.carrier := Subtype.val
  have hi : IsEmbedding i := .subtypeVal
  have hri : range i = A := Subtype.range_val
  have hle : ∀ x x' : M.carrier,
      Y.toStratifiedSpace.strat (i x) ≤ Y.toStratifiedSpace.strat (i x') ↔
        M.strat x ≤ M.strat x' := fun _ _ => Iff.rfl
  have : Finite M.poset := ((Y.str.finite_range_strat.image WithUpper.ofUpper).subset (by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, ⟨x.1, rfl⟩, rfl⟩)).to_subtype
  obtain ⟨r, hr⟩ := StratifiedSpace.exists_hasRank M
  -- small straight charts
  have hsmall : ∀ (x : M.carrier) (N : Set M.carrier), IsOpen N → x ∈ N →
      ∃ (τ : BasicChart ConicallySmoothStructure M) (ψ : _) (l : _) (j : _),
        IsStraightIn i τ ψ l j ∧ Function.Surjective τ.link.strat ∧
          τ.map (0, OpenCone.apex) = x ∧ ψ.map (0, OpenCone.apex) = i x ∧ range τ.map ⊆ N := by
    intro x N hN hx
    obtain ⟨N', hN', rfl⟩ := isOpen_induced_iff.1 hN
    obtain ⟨ψ, hψ, V, Z₀, hψx, hψN, hZ₀, hψA, hs⟩ := h.exists_chart_subset x.2 hN' hx
    have := Y.str.compactSpace_link hψ
    obtain ⟨S, j, hj, hjr, hS⟩ := ih ψ.str.1 (hn ▸ Y.str.rank_lt_of_mem hψ)
      (Y := ⟨ψ.link, ψ.str⟩) hs hZ₀ rfl
    obtain ⟨k, l, hl, hlr⟩ := exists_injective_range_eq V
    have hpre : ψ.map ⁻¹' A = range (Prod.map l (OpenCone.map j)) := by
      rw [hψA, range_prodMap, OpenCone.range_map, hlr, hjr]
    have hmem : ∀ z, ψ.map (Prod.map l (OpenCone.map j) z) ∈ A := fun z =>
      (hpre ▸ mem_range_self z : Prod.map l (OpenCone.map j) z ∈ ψ.map ⁻¹' A)
    refine ⟨⟨k, S.toStratifiedSpace, S.str, fun z => ⟨_, hmem z⟩⟩, ψ, l, j,
      ⟨hψ, ?_, hl, rfl, hri.symm ▸ hpre, hj⟩, hS, ?_, hψx, ?_⟩
    · have hj' := hj
      rw [IsStratifiedInclusion] at hj'
      exact IsClosedEmbedding.compactSpace ⟨hj'.2.1, hjr ▸ hZ₀⟩
    · exact Subtype.ext (show ψ.map (l 0, OpenCone.apex) = i x by rw [map_zero, hψx])
    · rintro _ ⟨z, rfl⟩
      exact hψN ⟨_, rfl⟩
  have hrank : ∀ {τ : BasicChart ConicallySmoothStructure M} {ψ l j}, IsStraightIn i τ ψ l j →
      Function.Surjective τ.link.strat → ∃ c, toStructure r c = τ.str := fun h hs =>
    exists_toStructure_eq r _ ((h.isStratifiedOpenEmbedding hi hle hs).2 r hr)
  -- the atlas
  let A₀ : Set (BasicChart (upTo r).Str M) := {τ | Function.Surjective τ.link.strat ∧
    ∃ ψ l j, IsStraightIn i (τ.mapStr fun _ => toStructure r) ψ l j}
  have hA₀ : (upTo r).IsPreAtlas r M A₀ := by
    refine ⟨?_, fun τ _ => rank_lt_upTo r τ.str, ?_,
      TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x N hxN hN => ?_, ?_⟩
    · rintro τ ⟨-, ψ, l, j, h⟩
      exact h.compactSpace
    · rintro τ ⟨hs, ψ, l, j, h⟩
      exact (h.isStratifiedOpenEmbedding hi hle hs).1
    · rintro _ ⟨τ, ⟨hs, ψ, l, j, h⟩, rfl⟩
      exact (h.isOpenEmbedding hi).isOpen_range
    · obtain ⟨⟨k, L, c, m⟩, ψ, l, j, h, hs, hx, -, hsub⟩ := hsmall x N hN hxN
      obtain ⟨c, rfl⟩ : ∃ c' : (upTo r).Str L, toStructure r c' = c := hrank h hs
      exact ⟨_, ⟨⟨k, L, c, m⟩, ⟨hs, ψ, l, j, h⟩, rfl⟩, ⟨_, hx⟩, hsub⟩
    · rintro τ ⟨hs, ψ, l, j, h⟩ τ' ⟨hs', ψ', l', j', h'⟩ g hg
      have hg₀ : IsOpenEmbedding g :=
        .of_comp g (h'.isOpenEmbedding hi) (hg.symm ▸ h.isOpenEmbedding hi)
      refine (isSmoothOpenEmbedding_toStructure r _ _ _ _ g).1 ⟨hg₀,
        h.smoothOn_transition h' isOpen_univ fun z _ => congrFun hg z, fun k hk =>
          h'.smoothOn_transition h hg₀.isOpen_range ?_⟩
      rintro _ ⟨z, rfl⟩
      exact (congrArg τ.map (hk z)).trans (congrFun hg z).symm
  have hC : IsCZeroStratified M := by
    choose τ ψ l j h hs hx _ _ using fun x => hsmall x univ isOpen_univ trivial
    refine ConicallySmoothStructure.isCZeroStratified_of_basics τ (fun x => (h x).compactSpace)
      (fun x => (h x).isOpenEmbedding hi) (fun x => ⟨_, hx x⟩) fun x z z' =>
        ⟨((h x).strat_le_iff hle z z').2, fun e => ?_⟩
    exact le_antisymm (((h x).strat_le_iff hle z z').1 e.le) (((h x).strat_le_iff hle z' z).1 e.ge)
  obtain ⟨B, hB⟩ := exists_atlas_superset hr hC hA₀
  refine ⟨⟨M, r, B⟩, i, ?_, hri, (Y.restrictStratified A).surjective_metStrata⟩
  rw [IsStratifiedInclusion]
  refine ⟨⟨⟨⟨i, hi.continuous⟩, ⟨fun q => WithUpper.toUpper (WithUpper.ofUpper q).1,
    continuous_of_monotone_of_finite fun _ _ h => h⟩, fun _ => rfl⟩, rfl⟩, hi, fun _ _ h => h,
    fun x => ?_⟩
  obtain ⟨⟨k, L, c, m⟩, ψ, l, j, h, hs, hx, hψx, -⟩ := hsmall x univ isOpen_univ trivial
  obtain ⟨c, rfl⟩ : ∃ c' : (upTo r).Str L, toStructure r c' = c := hrank h hs
  exact ⟨_, mem_image_of_mem _ (hB (a := ⟨k, L, c, m⟩) ⟨hs, ψ, l, j, h⟩), ψ, h.mem, l, j, hx, hψx,
    h.injective, h.comp_map, h.preimage, h.inclusion⟩

end Topology
