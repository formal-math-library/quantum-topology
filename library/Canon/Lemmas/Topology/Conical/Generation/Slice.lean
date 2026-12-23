/-
Singular manifolds on the slices of product collars.
-/
import Canon.Topology.Stratified.Conical.Cylinder
import Canon.Lemmas.Topology.Conical.Generation.LocallyBasic
import Canon.Lemmas.Topology.Conical.IdentityChart
import Canon.Lemmas.Topology.Conical.Atlas

/-!
# Slices of product collars

An open embedding `κ : M × H → X` of a product with a vector space into a singular manifold makes
`H` a singular manifold, if maps of basics into `H` whose products with `M` are charts of `X` reach
every point of `H`.  Then the products of `M` with all charts of `H` are charts of `X`.  For the line
`M = ℝ` the map `κ` is an open embedding of the cylinder on `H`.

## Main definitions

* `Topology.Conical.headTail`: the first coordinate and the others of a vector.
* `Topology.ConicallySmoothStratifiedSpace.IsFactorChart`: a map of a basic into the slice whose
  product with the vector space is a chart; `IsSliceChart` is the case of the line.
* `Topology.ConicallySmoothStratifiedSpace.slice`: the singular manifold on the slice.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.mem_charts_slice`,
  `Topology.ConicallySmoothStratifiedSpace.isOpenCylinderEmbedding_slice`.
-/

open Set Filter OpenPartialHomeomorph

noncomputable section

namespace Topology

namespace Conical

/-- The first coordinate and the others of a vector. -/
def headTail (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z 0, WithLp.toLp 2 fun i => z i.succ)
      invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 fun i => p.2 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => PiLp.ext fun i => by cases i using Fin.cases <;> simp
      right_inv := fun p => Prod.ext rfl (PiLp.ext fun i => by simp) }

theorem headTail_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    headTail n z = (z 0, WithLp.toLp 2 fun i => z i.succ) :=
  rfl

end Conical

namespace ConicallySmoothStratifiedSpace

open Conical

variable (X : ConicallySmoothStratifiedSpace) {M H : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [TopologicalSpace H] {d : ℕ} (s : ∀ n, EuclideanSpace ℝ (Fin (n + d)) ≃L[ℝ]
    M × EuclideanSpace ℝ (Fin n)) (κ : M × H → X.carrier)

/-- A map of a basic into `H` is a *factor chart* if its product with `M`, followed by `κ`, is a
chart of `X`, with the linear coordinates `s`. -/
def IsFactorChart (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
    (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → H) : Prop :=
  IsOpenEmbedding σ ∧
    (⟨n + d, L, a, fun z => κ ((s n z.1).1, σ ((s n z.1).2, z.2))⟩ :
      BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts

/-- A map of a basic into `H` is a *slice chart* if its product with the line, followed by `κ`, is
a chart of `X`. -/
abbrev IsSliceChart (κ : ℝ × H → X.carrier) := X.IsFactorChart headTail κ

variable {X s κ} {n m : ℕ} {L L' : StratifiedSpace.{0}} {a : ConicallySmoothStructure L}
  {b : ConicallySmoothStructure L'} {σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → H}

theorem IsFactorChart.compactSpace (h : X.IsFactorChart s κ n L a σ) : CompactSpace L.carrier :=
  X.str.compactSpace_link h.2

theorem IsFactorChart.rank_lt (h : X.IsFactorChart s κ n L a σ) : a.1 < X.str.1 :=
  (X.str.rank_lt_of_mem h.2 :)

/-- A factor chart after an open embedding of a basic is a factor chart. -/
theorem IsFactorChart.precomp (h : X.IsFactorChart s κ n L a σ) (hc : CompactSpace L'.carrier)
    (hr : b.1 < X.str.1)
    {e : EuclideanSpace ℝ (Fin m) × OpenCone L'.carrier →
      EuclideanSpace ℝ (Fin n) × OpenCone L.carrier}
    (he : conicallySmoothLevel.IsSmoothOpenEmbedding b a (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) e)
    (hes : IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin m)) L')
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin n)) L) e) :
    X.IsFactorChart s κ m L' b (σ ∘ e) := by
  refine ⟨h.1.comp he.1, ?_⟩
  let e' := ConicallyContDiffAlong.lift (s m) (s n) e
  let cm := (s m).toHomeomorph
  let cn := (s n).toHomeomorph
  have he'o : IsOpenEmbedding e' := by
    have h1 : IsOpenEmbedding fun x : EuclideanSpace ℝ (Fin (m + d)) × OpenCone L'.carrier =>
        ((cm x.1).1, e ((cm x.1).2, x.2)) :=
      (IsOpenEmbedding.id.prodMap he.1).comp (((cm.prodCongr (Homeomorph.refl _)).trans
        (Homeomorph.prodAssoc _ _ _)).isOpenEmbedding)
    exact (((Homeomorph.prodAssoc _ _ _).symm.trans
      (cn.symm.prodCongr (Homeomorph.refl _))).isOpenEmbedding).comp h1
  have happ : ∀ x, ((s n (e' x).1).1, ((s n (e' x).1).2, (e' x).2)) =
      ((s m x.1).1, e ((s m x.1).2, x.2)) := fun x => by
    simp [e', ConicallyContDiffAlong.lift]
  have he'_smooth : conicallySmoothLevel.IsSmoothOpenEmbedding b a
      (EuclideanSpace ℝ (Fin (m + d))) (EuclideanSpace ℝ (Fin (n + d))) e' := by
    have : Nonempty (EuclideanSpace ℝ (Fin m) × OpenCone L'.carrier) := ⟨(0, OpenCone.apex)⟩
    have hinv := Function.leftInverse_invFun he.1.injective
    refine ⟨he'o, (he.2.1.lift (s m) (s n)).mono fun x _ => mem_univ _,
      fun g hg => ((he.2.2 _ hinv).lift (s n) (s m) |>.mono ?_).congr ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (congrArg Prod.snd (happ x)).symm⟩
    · rintro _ ⟨x, rfl⟩
      rw [hg x]
      have h1 := congrArg Prod.fst (happ x)
      have h2 := congrArg Prod.snd (happ x)
      simp only at h1 h2
      simp [ConicallyContDiffAlong.lift, h1, h2, hinv _]
  have he's : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin (m + d))) L')
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin (n + d))) L) e' := by
    obtain ⟨-, F, hF, hinj⟩ := hes
    refine ⟨he'o, ⟨⟨e', he'o.continuous⟩, F.base, fun x => ?_⟩, rfl, hinj.mono ?_⟩
    · refine Eq.trans ?_ (F.comm ((s m x.1).2, x.2))
      show L.openConeStrat (e' x).2 = L.openConeStrat (F.toContinuousMap _).2
      rw [hF, show (e' x).2 = (e ((s m x.1).2, x.2)).2 from rfl]
    · rintro _ ⟨x, rfl⟩
      exact ⟨((s m x.1).2, x.2), rfl⟩
  have heq : (fun z : EuclideanSpace ℝ (Fin (m + d)) × OpenCone L'.carrier =>
      κ ((s m z.1).1, (σ ∘ e) ((s m z.1).2, z.2))) =
      (fun z => κ ((s n z.1).1, σ ((s n z.1).2, z.2))) ∘ e' := funext fun x => by
    exact (congrArg (fun q => κ (q.1, σ q.2)) (happ x)).symm
  rw [heq]
  exact X.str.comp_mem_charts h.2 (m + d) b hc hr e'
    ((X.str.isStratifiedOpenEmbedding_map h.2).comp he's) he'_smooth

/-- A point of the image of a factor chart lies in the image of a factor chart inside any given
neighbourhood. -/
theorem IsFactorChart.exists_subset (h : X.IsFactorChart s κ n L a σ)
    (z : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier) {N : Set H} (hN : IsOpen N)
    (hz : σ z ∈ N) :
    ∃ (m : ℕ) (L' : StratifiedSpace.{0}) (b : ConicallySmoothStructure L')
      (τ : EuclideanSpace ℝ (Fin m) × OpenCone L'.carrier → H),
      X.IsFactorChart s κ m L' b τ ∧ σ z ∈ range τ ∧ range τ ⊆ N := by
  suffices key : ∀ {n : ℕ} {L : StratifiedSpace.{0}} {a : ConicallySmoothStructure L}
      {σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → H}, X.IsFactorChart s κ n L a σ →
      ∀ p, σ (p, OpenCone.apex) ∈ N → ∃ (m : ℕ) (L' : StratifiedSpace.{0})
        (b : ConicallySmoothStructure L')
        (τ : EuclideanSpace ℝ (Fin m) × OpenCone L'.carrier → H),
        X.IsFactorChart s κ m L' b τ ∧ σ (p, OpenCone.apex) ∈ range τ ∧ range τ ⊆ N by
    obtain ⟨p, c⟩ := z
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, ht, rfl⟩
    · exact key h p hz
    have := h.compactSpace
    obtain ⟨η, hη, v, rfl⟩ := a.exists_locus_chart y
    let e : EuclideanSpace ℝ (Fin (n + (1 + η.dim))) ≃L[ℝ]
        EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin η.dim) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    obtain ⟨he, hes⟩ := a.isSmoothOpenEmbedding_coneChart_comp hη e
    have h' := h.precomp (a.compactSpace_link hη) ((a.rank_lt_of_mem hη).trans h.rank_lt) he hes
    have hval : (p, OpenCone.mk t (η.map (v, OpenCone.apex))) =
        η.coneChart (EuclideanSpace ℝ (Fin n)) (e (e.symm (p, Real.log t, v)), OpenCone.apex) := by
      simp [BasicChart.coneChart, Real.exp_log (NNReal.coe_pos.2 ht)]
    rw [hval] at hz ⊢
    exact key h' _ hz
  intro n L a σ h p hp
  have := h.compactSpace
  obtain ⟨r, ε, hr, hε, hsub⟩ :=
    exists_ball_shrink_subset p ((hN.preimage h.1.continuous).mem_nhds hp)
  obtain ⟨he, hes⟩ := a.isSmoothOpenEmbedding_ball_shrink p hr hε
  refine ⟨_, _, _, _, h.precomp h.compactSpace h.rank_lt he hes, ⟨(0, OpenCone.apex), ?_⟩, ?_⟩
  · simp [univBall_apply_zero, shrink_apex]
  · rintro _ ⟨w, rfl⟩
    exact hsub w

variable (hcov : ∀ h : H, ∃ (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
  (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → H),
    X.IsFactorChart s κ n L a σ ∧ h ∈ range σ)

/-- Along a factor chart the stratum depends on the cone coordinate only. -/
theorem strat_sliceChart_eq (h : X.IsFactorChart s κ n L a σ) :
    ∃ g : WithUpper (WithBot L.poset) → WithUpper X.toStratifiedSpace.poset,
      InjOn g (range L.openConeStrat) ∧ ∀ (t : M) w,
        X.toStratifiedSpace.strat (κ (t, σ w)) = g (L.openConeStrat w.2) := by
  obtain ⟨-, F, hF, hinj⟩ := X.str.isStratifiedOpenEmbedding_map h.2
  refine ⟨F.base, hinj.mono ?_, fun t w => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨(0, c), rfl⟩
  · refine Eq.trans ?_ (F.comm ((s n).symm (t, w.1), w.2))
    rw [hF]
    show _ = X.toStratifiedSpace.strat (κ ((s n ((s n).symm (t, w.1))).1,
      σ ((s n ((s n).symm (t, w.1))).2, w.2)))
    rw [ContinuousLinearEquiv.apply_symm_apply]

include hcov in
theorem strat_slice_eq (t : M) (h : H) :
    X.toStratifiedSpace.strat (κ (t, h)) = X.toStratifiedSpace.strat (κ (0, h)) := by
  obtain ⟨n, L, a, σ, hσ, w, rfl⟩ := hcov h
  obtain ⟨g, -, hg⟩ := strat_sliceChart_eq hσ
  rw [hg, hg]

variable [T2Space H] [ParacompactSpace H] (hκ : IsOpenEmbedding κ)

/-- The slice, with the strata of the points of the collar above it. -/
abbrev sliceStratified : StratifiedSpace.{0} where
  carrier := H
  poset := X.toStratifiedSpace.poset
  strat := X.toStratifiedSpace.strat.comp
    ⟨fun h => κ (0, h), hκ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  continuous_toUpperSet := X.toStratifiedSpace.continuous_toUpperSet.comp
    (hκ.continuous.comp (continuous_const.prodMk continuous_id))

variable (X s κ) in
/-- The factor charts, with the links in the level of the structures of smaller rank. -/
def sliceAtlas (hκ : IsOpenEmbedding κ) :
    Set (BasicChart (ConicalLevel.upTo X.str.1).Str (sliceStratified hκ)) :=
  {φ | X.IsFactorChart s κ φ.dim φ.link (ConicalLevel.toStructure _ φ.str) φ.map}

include hcov in
theorem exists_slice :
    ∃ A : (ConicalLevel.upTo X.str.1).Atlas X.str.1 (sliceStratified hκ),
      sliceAtlas X s κ hκ ⊆ A.charts := by
  refine exists_atlas_superset (X := sliceStratified hκ) X.str.2.hasRank ?_
    ⟨fun φ hφ => IsFactorChart.compactSpace hφ,
      fun φ hφ => ConicalLevel.fst_toStructure _ φ.str ▸ IsFactorChart.rank_lt hφ,
      fun φ hφ => ?_, ?_, fun φ hφ ψ hψ g hg => ?_⟩
  · choose n L a σ hσ hmem using hcov
    refine ConicallySmoothStructure.isCZeroStratified_of_basics (M := sliceStratified hκ)
      (fun h => ⟨n h, L h, a h, σ h⟩) (fun h => (hσ h).compactSpace) (fun h => (hσ h).1) hmem
      fun h w w' => ?_
    obtain ⟨g, hg, hgv⟩ := strat_sliceChart_eq (hσ h)
    show X.toStratifiedSpace.strat (κ (0, _)) = X.toStratifiedSpace.strat (κ (0, _)) ↔ _
    rw [hgv, hgv]
    exact ⟨fun h' => hg (mem_range_self _) (mem_range_self _) h', fun h' => by rw [h']⟩
  · obtain ⟨-, F, hF, hinj⟩ := X.str.isStratifiedOpenEmbedding_map hφ.2
    refine ⟨hφ.1, ⟨⟨φ.map, hφ.1.continuous⟩, F.base, fun x => ?_⟩, rfl, hinj.mono ?_⟩
    · refine Eq.trans ?_ (F.comm ((s φ.dim).symm (0, x.1), x.2))
      show X.toStratifiedSpace.strat (κ (0, φ.map x)) =
        X.toStratifiedSpace.strat (F.toContinuousMap _)
      rw [hF]
      show _ = X.toStratifiedSpace.strat (κ ((s φ.dim ((s φ.dim).symm (0, x.1))).1,
        φ.map ((s φ.dim ((s φ.dim).symm (0, x.1))).2, x.2)))
      rw [ContinuousLinearEquiv.apply_symm_apply]
    · rintro _ ⟨x, rfl⟩
      exact ⟨((s φ.dim).symm (0, x.1), x.2), rfl⟩
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hxu hu => ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hφ.1.isOpen_range
    · obtain ⟨n, L, a, σ, hσ, z, rfl⟩ := hcov x
      obtain ⟨m, L', b, τ, hτ, hx, hsub⟩ := hσ.exists_subset z hu hxu
      obtain ⟨b', rfl⟩ := ConicalLevel.exists_toStructure_eq X.str.1 b hτ.rank_lt
      exact ⟨_, ⟨⟨m, L', b', τ⟩, hτ, rfl⟩, hx, hsub⟩
  · have := IsFactorChart.compactSpace hφ
    have := IsFactorChart.compactSpace hψ
    refine (ConicalLevel.isSmoothOpenEmbedding_toStructure _ _ _ _ _ _).1 ?_
    let G := ConicallyContDiffAlong.lift (s φ.dim) (s ψ.dim) g
    have hG := X.str.transition hφ.2 hψ.2 G (funext fun x => by
      show κ ((s ψ.dim (G x).1).1, ψ.map ((s ψ.dim (G x).1).2, (G x).2)) =
        κ ((s φ.dim x.1).1, φ.map ((s φ.dim x.1).2, x.2))
      simp only [G, ConicallyContDiffAlong.lift, ContinuousLinearEquiv.apply_symm_apply]
      exact congrArg (fun y => κ (_, y)) (congrFun hg _))
    have hgo : IsOpenEmbedding g := IsOpenEmbedding.of_comp g hψ.1 (hg.symm ▸ hφ.1)
    -- the restriction to the slice at `0` of a map of products
    have hin : ∀ (k : ℕ) {M : StratifiedSpace.{0}} [CompactSpace M.carrier]
        (c : ConicallySmoothStructure M), conicallySmoothLevel.SmoothOn c c
          (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin (k + d))) univ
          fun x => ((s k).symm (0, x.1), x.2) := fun k M _ c =>
      smoothOn_base c isOpen_univ ((s k).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id)).contDiffOn (mapsTo_univ _ _)
    have hout : ∀ (k : ℕ) {M : StratifiedSpace.{0}} [CompactSpace M.carrier]
        (c : ConicallySmoothStructure M), conicallySmoothLevel.SmoothOn c c
          (EuclideanSpace ℝ (Fin (k + d))) (EuclideanSpace ℝ (Fin k)) univ
          fun x => ((s k x.1).2, x.2) := fun k M _ c =>
      smoothOn_base c isOpen_univ ((contDiff_snd.comp (s k).contDiff)).contDiffOn
        (mapsTo_univ _ _)
    refine ⟨hgo, (((hout _ _).comp hG.2.1 (mapsTo_univ _ _)).comp (hin _ _)
      (mapsTo_univ _ _)).congr fun x _ => ?_, fun k hk => ?_⟩
    · simp [G, ConicallyContDiffAlong.lift]
    · let G' := ConicallyContDiffAlong.lift (s ψ.dim) (s φ.dim) k
      have hG' := hG.2.2 G' fun x => by
        simp [G, G', ConicallyContDiffAlong.lift, hk _]
      refine ((hout _ _).comp (hG'.comp ((hin _ _).mono (subset_univ _)) ?_)
        (mapsTo_univ _ _)).congr fun x _ => ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨((s φ.dim).symm (0, x.1), x.2), by simp [G, ConicallyContDiffAlong.lift]⟩
      · simp [G', ConicallyContDiffAlong.lift]

/-- The singular manifold on the slice of a collar. -/
def slice : ConicallySmoothStratifiedSpace :=
  ⟨sliceStratified hκ, X.str.1, (exists_slice hcov hκ).choose⟩

/-- The products of `M` with the charts of the slice are charts. -/
theorem mem_charts_slice {η : BasicChart ConicallySmoothStructure (slice hcov hκ).toStratifiedSpace}
    (hη : η ∈ (slice hcov hκ).charts) :
    (⟨η.dim + d, η.link, η.str, fun z => κ ((s η.dim z.1).1, η.map ((s η.dim z.1).2, z.2))⟩ :
      BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts := by
  let S := slice hcov hκ
  have hηe := S.str.isOpenEmbedding_map hη
  let P := fun (τ : BasicChart ConicallySmoothStructure S.toStratifiedSpace) =>
    fun z : EuclideanSpace ℝ (Fin (τ.dim + d)) × OpenCone τ.link.carrier =>
      κ ((s τ.dim z.1).1, τ.map ((s τ.dim z.1).2, z.2))
  have hPe : IsOpenEmbedding (P η) :=
    hκ.comp ((IsOpenEmbedding.id.prodMap hηe).comp
      (((s η.dim).toHomeomorph.prodCongr (Homeomorph.refl _)).trans
        (Homeomorph.prodAssoc _ _ _)).isOpenEmbedding)
  refine X.str.mem_charts_of_local ⟨η.dim + d, η.link, η.str, P η⟩
    (S.str.compactSpace_link hη) (S.str.rank_lt_of_mem hη :) ?_ fun z => ?_
  · obtain ⟨-, F, hF, hinj⟩ := S.str.isStratifiedOpenEmbedding_map hη
    refine ⟨hPe, ⟨⟨P η, hPe.continuous⟩, F.base, fun x => ?_⟩, rfl, hinj.mono ?_⟩
    · refine Eq.trans ?_ (F.comm ((s η.dim x.1).2, x.2))
      show X.toStratifiedSpace.strat (κ _) = X.toStratifiedSpace.strat (κ (0, _))
      rw [hF]
      exact strat_slice_eq hcov _ _
    · rintro _ ⟨x, rfl⟩
      exact ⟨((s η.dim x.1).2, x.2), rfl⟩
  · obtain ⟨n, L, a, σ, hσ, w, hw⟩ := hcov (η.map ((s η.dim z.1).2, z.2))
    obtain ⟨a', rfl⟩ := ConicalLevel.exists_toStructure_eq X.str.1 a hσ.rank_lt
    let β : BasicChart ConicallySmoothStructure S.toStratifiedSpace :=
      ⟨n, L, ConicalLevel.toStructure X.str.1 a', σ⟩
    have hβ : β ∈ S.charts :=
      ⟨⟨n, L, a', σ⟩, (exists_slice hcov hκ).choose_spec hσ, rfl⟩
    have : Nonempty (EuclideanSpace ℝ (Fin β.dim) × OpenCone β.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have : Nonempty (EuclideanSpace ℝ (Fin η.dim) × OpenCone η.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    let W₀ := η.map ⁻¹' range σ
    have h₁ := smoothOn_transition S.str hη hβ (Function.invFun σ ∘ η.map) W₀
      fun y hy => Function.invFun_eq hy
    have h₂ := smoothOn_transition S.str hβ hη (Function.invFun η.map ∘ σ) (σ ⁻¹' range η.map)
      fun y hy => Function.invFun_eq hy
    let W : Set (EuclideanSpace ℝ (Fin (η.dim + d)) × OpenCone η.link.carrier) :=
      {x | ((s η.dim x.1).2, x.2) ∈ W₀}
    have hW : IsOpen W := (hσ.1.isOpen_range.preimage hηe.continuous).preimage
      (((s η.dim).continuous.comp continuous_fst).snd.prodMk continuous_snd)
    refine ⟨_, hσ.2, W,
      ConicallyContDiffAlong.lift (s η.dim) (s n) (Function.invFun σ ∘ η.map),
      ConicallyContDiffAlong.lift (s n) (s η.dim) (Function.invFun η.map ∘ σ),
      hW, ⟨w, hw⟩, h₁.lift _ _, fun x hx => ?_, (h₂.lift _ _).mono fun y hy => ?_, fun y hy => ?_⟩
    · show κ _ = κ _
      simp only [ConicallyContDiffAlong.lift, ContinuousLinearEquiv.apply_symm_apply]
      exact congrArg (fun y => κ (_, y)) (Function.invFun_eq (hx : ∃ y, σ y = _))
    all_goals
      obtain ⟨x, hx, hxy⟩ := hy
      have hxy' := Prod.ext_iff.1 (hκ.injective hxy)
    · exact ⟨_, hxy'.2⟩
    · show κ _ = κ _
      simp only [ConicallyContDiffAlong.lift, ContinuousLinearEquiv.apply_symm_apply]
      exact congrArg (fun y => κ (_, y)) (Function.invFun_eq (⟨_, hxy'.2⟩ : ∃ y, η.map y = _))

/-- A collar is an open embedding of the cylinder on its slice. -/
theorem isOpenCylinderEmbedding_slice {κ : ℝ × H → X.carrier}
    (hcov : ∀ h : H, ∃ (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
      (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → H),
        X.IsSliceChart κ n L a σ ∧ h ∈ range σ) (hκ : IsOpenEmbedding κ) :
    IsOpenCylinderEmbedding (X := slice hcov hκ) (Y := X) κ := by
  refine ⟨hκ, fun η hη => mem_charts_slice hcov hκ hη, fun z z' => ?_⟩
  show _ ↔ X.toStratifiedSpace.strat (κ (0, z.2)) ≤ X.toStratifiedSpace.strat (κ (0, z'.2))
  rw [← strat_slice_eq hcov z.1 z.2, ← strat_slice_eq hcov z'.1 z'.2]
  rfl

end ConicallySmoothStratifiedSpace

end Topology
