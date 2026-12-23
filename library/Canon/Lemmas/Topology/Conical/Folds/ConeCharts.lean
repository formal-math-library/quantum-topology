import Canon.Lemmas.Topology.Conical.Folds.Coverings
import Canon.Lemmas.Topology.Conical.HalfLineMaps
import Canon.Lemmas.Topology.Conical.RadialComposites

/-!
# Conically smooth maps from and to open mapping cylinders

Let a conically smooth structure on the open mapping cylinder of a map to `X₀` contain the charts of
`X₁ × (0, 1)`, and at every point of `X₀` a chart that is smooth on its cone-locus and has a radial
derivative.  Then the height is a conically smooth function to the half-line, and the inclusion of
`X₀` is conically smooth.

## Main definitions

* `Topology.Fold.IsConeChart`: charts at the points of `X₀`.

## Main results

* `Topology.isConicallySmoothOpenEmbedding_of_charts`: open embeddings that keep charts.
* `Topology.Fold.IsConeChart.comp`: composites with embeddings of basics.
* `Topology.Fold.IsSheetChart.isConeChart`: the charts of finite coverings are of this kind.
* `Topology.Fold.isConicallySmoothMap_height`: the height is conically smooth.
* `Topology.Fold.isConicallySmoothMap_closed`: so is the inclusion of `X₀`.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology

open Conical

/-- An open embedding that takes charts around all points to charts is conically smooth, and so is
its inverse. -/
theorem isConicallySmoothOpenEmbedding_of_charts {X Y : ConicallySmoothStratifiedSpace}
    {f : X.carrier → Y.carrier} (hf : IsOpenEmbedding f)
    (F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat)
    (hF : ⇑F.toContinuousMap = f)
    (hle : ∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x')
    (h : ∀ x, ∃ φ ∈ X.charts, x ∈ range φ.map ∧ (⟨φ.dim, φ.link, φ.str, f ∘ φ.map⟩ :
      BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts) :
    IsConicallySmoothOpenEmbedding f := by
  have hid {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts) :
      conicallySmoothLevel.SmoothOn φ.str φ.str (EuclideanSpace ℝ (Fin φ.dim))
        (EuclideanSpace ℝ (Fin φ.dim)) univ id := by
    simpa using smoothOn_transition X.str hφ hφ id _ fun _ _ => rfl
  refine isConicallySmoothOpenEmbedding_of_localInverse ?_ hf hle fun x => ?_
  · refine isConicallySmoothMap_of_cover F hF fun x => ?_
    obtain ⟨φ, hφ, hx, hφ'⟩ := h x
    exact ⟨φ, hφ, _, hφ', hx, id, rfl, hid hφ⟩
  · obtain ⟨φ, hφ, ⟨z, rfl⟩, hφ'⟩ := h x
    exact ⟨φ, hφ, _, hφ', univ, id, isOpen_univ, ⟨z, trivial, rfl⟩, fun _ _ => rfl, hid hφ⟩

/-- A continuous linear map takes radial derivatives to radial derivatives. -/
theorem HasRadialDeriv.clm_comp {Y E M N : Type} [TopologicalSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup N]
    [NormedSpace ℝ N] {U : Set (E × OpenCone Y)} {ψ : E × OpenCone Y → M}
    {A : E → E × OpenCone Y → M} (h : HasRadialDeriv U ψ A) (L : M →L[ℝ] N) :
    HasRadialDeriv U (L ∘ ψ) fun p w => L (A p w) := fun x hx =>
  ((L.continuous.tendsto _).comp (h x hx)).congr fun q => by simp

/-- A smooth parametrisation by a basic is smooth on the cone-locus and has a radial derivative. -/
theorem IsSmoothBasic.exists_hasRadialDeriv {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace M] {n : ℕ} {s : Set ℤˣ} {ψ : EuclideanSpace ℝ (Fin n) × OpenCone s → M}
    (h : IsSmoothBasic ψ) :
    ContDiff ℝ ∞ (fun q => ψ (q, OpenCone.apex)) ∧ ∃ D, HasRadialDeriv univ ψ D := by
  obtain ⟨u, hu, huψ⟩ := h.exists_contDiffOn
  have h₀ : ContDiff ℝ ∞ fun q => ψ (q, OpenCone.apex) := by
    have : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin n) => u (q, 0) :=
      hu.comp_contDiff (by fun_prop) fun p => ⟨(p, OpenCone.apex), rfl⟩
    exact (funext fun q => huψ (q, OpenCone.apex)) ▸ this
  refine ⟨h₀, _, .of_sheets h₀ (G := fun j z => u (z.1, z.2 * ((j.1 : ℤ) : ℝ)))
    (O := fun _ => univ) (fun _ => isOpen_univ) (fun _ _ => trivial) (fun j => ?_)
      fun j q t => (huψ _).symm⟩
  exact hu.comp (by fun_prop) fun z hz => ⟨(z.1, OpenCone.mk ⟨z.2, hz.2⟩ j), rfl⟩

/-- Every point of a manifold with walls lies on the cone-locus of a smooth parametrisation by a
basic.  The cone-locus is in the walls or does not meet them. -/
theorem exists_mem_wallCharts_apex {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {X : Set M}
    {A : Set X} {hA : IsClosed A}
    (hX : ∀ x, ∀ O ∈ 𝓝 x, ∃ φ ∈ wallCharts hA, x ∈ range φ.map ∧ range φ.map ⊆ O) (x : X) :
    ∃ (n : ℕ) (s : Set ℤˣ) (ψ : EuclideanSpace ℝ (Fin n) × OpenCone s → X) (q : _),
      (⟨n, finiteStratifiedSpace s, (finiteSet s).str, ψ⟩ :
        BasicChart ConicallySmoothStructure (StratifiedSpace.withWalls hA)) ∈ wallCharts hA ∧
        IsOpenEmbedding ψ ∧ IsSmoothBasic (fun x => (ψ x).1) ∧ ψ (q, OpenCone.apex) = x ∧
          ∀ q', ψ (q', OpenCone.apex) ∈ A ↔ x ∈ A := by
  by_cases hx : x ∈ A
  · obtain ⟨_, ⟨n, s, ψ, rfl, hψ, hs, h⟩, ⟨⟨q, c⟩, hq⟩, -⟩ := hX x univ univ_mem
    have hq' : ψ (q, c) ∈ A := by rwa [show ψ (q, c) = x from hq]
    have h' := h.resolve_right fun h' => h'.2 (q, c) hq'
    obtain rfl : c = OpenCone.apex := (h' (q, c)).1 hq'
    exact ⟨n, s, ψ, q, ⟨n, s, ψ, rfl, hψ, hs, h⟩, hψ, hs, hq,
      fun q' => iff_of_true ((h' _).2 rfl) hx⟩
  · obtain ⟨_, ⟨n, s, ψ, rfl, hψ, hs, h⟩, ⟨⟨q, c⟩, hq⟩, hr⟩ :=
      hX x Aᶜ (hA.isOpen_compl.mem_nhds hx)
    obtain ⟨rfl, h'⟩ := h.resolve_left fun h' => hr ⟨(q, OpenCone.apex), rfl⟩ ((h' _).2 rfl)
    obtain rfl : c = OpenCone.apex :=
      (OpenCone.eq_apex_or_eq_mk c).resolve_right fun ⟨_, j, _⟩ => j.2.elim
    exact ⟨n, ∅, ψ, q, ⟨n, ∅, ψ, rfl, hψ, hs, h⟩, hψ, hs, hq, fun q' => iff_of_false (h' _) hx⟩

namespace Fold

variable {V V' M T : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {X₀ : Set V'} {X₁ : Set V}

/-- A parametrisation of an open mapping cylinder by an open part `O` of a basic, at the points of
`X₀`: on the cone-locus it is smooth, with a smooth inverse, and in some coordinates that contain
the points of `X₀` and the height it has a radial derivative that takes each value finitely often.
-/
structure IsConeChart {E Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Λ]
    (i₀ : X₀ → M) (i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → M) (O : Set (E × OpenCone Λ))
    (ψ : E × OpenCone Λ → M) : Prop where
  exists_base : ∃ (c : E → V') (v : V' → E), ContDiffOn ℝ ∞ c {u | (u, OpenCone.apex) ∈ O} ∧
    ContDiffOn ℝ ∞ v (c '' {u | (u, OpenCone.apex) ∈ O}) ∧
      ∀ u, (u, OpenCone.apex) ∈ O → v (c u) = u ∧ ∃ h, ψ (u, OpenCone.apex) = i₀ ⟨c u, h⟩
  exists_hasRadialDeriv : ∃ (Φ : M → V' × ℝ × V) (D : E → E × OpenCone Λ → V' × ℝ × V),
    (∀ x, Φ (i₀ x) = (x.1, 0, 0)) ∧ (∀ z, (Φ (i₁ z)).2.1 = z.1.2) ∧
      HasRadialDeriv O (Φ ∘ ψ) D ∧ ∀ u, (u, OpenCone.apex) ∈ O → ∀ m, {w | D u w = m}.Finite

/-- Composites of these parametrisations with conically smooth embeddings of basics. -/
theorem IsConeChart.comp {m n : ℕ} {K L : ConicallySmoothStratifiedSpace} [CompactSpace K.carrier]
    [CompactSpace L.carrier] {i₀ : X₀ → M} {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → M}
    {O : Set (EuclideanSpace ℝ (Fin n) × OpenCone L.carrier)}
    {ψ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → M} (h : IsConeChart i₀ i₁ O ψ)
    {σ : EuclideanSpace ℝ (Fin m) × OpenCone K.carrier →
      EuclideanSpace ℝ (Fin n) × OpenCone L.carrier}
    (hσ : conicallySmoothLevel.IsSmoothOpenEmbedding K.str L.str _ _ σ)
    (hσs : IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat _ K.toStratifiedSpace)
      (StratifiedSpace.basicStrat _ L.toStratifiedSpace) σ) (hO : range σ ⊆ O)
    (hl : ∃ x, (σ x).2 = OpenCone.apex) : IsConeChart i₀ i₁ univ (ψ ∘ σ) := by
  obtain ⟨⟨c, v, hc, hv, hcv⟩, Φ, D, hΦ₀, hΦ₁, hD, hfin⟩ := h
  have ha := hσs.snd_eq_apex_iff hl
  have : Nonempty (EuclideanSpace ℝ (Fin m) × OpenCone K.carrier) := ⟨hl.choose⟩
  have hg := Function.leftInverse_invFun hσ.1.injective
  obtain ⟨h₁, h₂⟩ := contDiffAlong_of_isSmoothOpenEmbedding hσ ha
  have hu (u) : σ (u, OpenCone.apex) = ((σ (u, OpenCone.apex)).1, OpenCone.apex) :=
    Prod.ext rfl ((ha _).2 rfl)
  have hf : ContDiffOn ℝ ∞ (fun u => (σ (u, OpenCone.apex)).1) univ :=
    contDiffOn_infty.2 fun k => (h₁ k).contDiffOn isOpen_univ
  have hf' : ContDiffOn ℝ ∞ (fun u => (Function.invFun σ (u, OpenCone.apex)).1)
      {u | (u, OpenCone.apex) ∈ range σ} :=
    contDiffOn_infty.2 fun k => (h₂ _ hg k).contDiffOn hσ.1.isOpen_range
  refine ⟨⟨fun u => c (σ (u, OpenCone.apex)).1,
    fun y => (Function.invFun σ (v y, OpenCone.apex)).1, hc.comp hf fun u _ => hO ⟨_, hu u⟩,
      hf'.comp (hv.mono ?_) ?_, fun u _ => ?_⟩, Φ, ?_⟩
  · rintro _ ⟨u, -, rfl⟩
    exact ⟨_, hO ⟨_, hu u⟩, rfl⟩
  · rintro _ ⟨u, -, rfl⟩
    refine ⟨(u, OpenCone.apex), ?_⟩
    rw [(hcv _ (hO ⟨_, hu u⟩)).1, ← hu]
  · obtain ⟨h₃, h₄, h₅⟩ := hcv _ (hO ⟨_, hu u⟩)
    refine ⟨?_, h₄, (congrArg ψ (hu u)).trans h₅⟩
    simp only [h₃, ← hu, hg _]
  · obtain ⟨D', hD', hfin'⟩ := hD.comp isOpen_univ (h₁ 1) fun x _ => hO ⟨x, rfl⟩
    exact ⟨D', hΦ₀, hΦ₁, hD', hfin' _ ((h₂ _ hg 1).mono image_univ.le) (fun x _ => hg x) hfin⟩

/-- The charts of an open part over which the map is a finite covering. -/
theorem IsSheetChart.isConeChart [TopologicalSpace T] [FiniteDimensional ℝ V'] {X₀' : Set V'}
    {U A : Set V} {p : V → V'} {i₀ : X₀ → M} {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → M}
    {j₀ : X₀' → T} {j₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → T}
    (h : IsOpenCylinder X₀' X₁ U p j₀ j₁) (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U)
    (hp : ContDiffOn ℝ ∞ p U) {m k : ℕ} {ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → T}
    (hψ : IsSheetChart U A j₀ j₁ ψ) {ι : T → M} (h₀ : ∀ x, ∃ h, ι (j₀ x) = i₀ ⟨x, h⟩)
    (h₁ : ∀ z, ι (j₁ z) = i₁ z) {Φ : M → V' × ℝ × V} (hΦ₀ : ∀ x, Φ (i₀ x) = (x.1, 0, 0))
    (hΦ₁ : ∀ z, Φ (i₁ z) = (p z.1.1, z.1.2, z.1.2 • z.1.1)) : IsConeChart i₀ i₁ univ (ι ∘ ψ) := by
  obtain ⟨a, v, ha, hv, hav⟩ := hψ.exists_base
  obtain ⟨D, hD, hfin⟩ := hψ.exists_hasRadialDeriv h hU hp
    (Φ := fun t => ((Φ (ι t)).1, (Φ (ι t)).2.1)) (fun x => by
      obtain ⟨h', e⟩ := h₀ x
      rw [e, hΦ₀]) fun z => by rw [h₁, hΦ₁]
  let L : V' × ℝ →L[ℝ] V' × ℝ × V :=
    (ContinuousLinearMap.id ℝ V').prodMap (ContinuousLinearMap.inl ℝ ℝ V)
  have hL : Function.Injective L := fun x y h =>
    Prod.ext (congrArg Prod.fst h :) (congrArg (fun z => z.2.1) h :)
  refine ⟨⟨a, v, ha.contDiffOn, hv.mono (image_subset_range _ _), fun u _ => ⟨(hav u).1, ?_⟩⟩,
    fun y => L ((Φ y).1, (Φ y).2.1), fun p w => L (D p w),
      fun x => (congrArg (fun z => L (z.1, z.2.1)) (hΦ₀ x) :),
        fun z => (congrArg (fun z => (L (z.1, z.2.1)).2.1) (hΦ₁ z) :), hD.clm_comp L,
          fun u _ m => ?_⟩
  · obtain ⟨-, h', e⟩ := hav u
    obtain ⟨h'', e'⟩ := h₀ ⟨a u, h'⟩
    exact ⟨h'', (congrArg ι e).trans e'⟩
  · exact ((finite_singleton m).preimage hL.injOn).preimage' fun b _ => hfin u b

variable {S : ConicallySmoothStratifiedSpace} {i₀ : X₀ → S.carrier}
  {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → S.carrier}

/-- **The height of an open mapping cylinder is a conically smooth function** to the half-line. -/
theorem isConicallySmoothMap_height [CompleteSpace V] (hr : range i₀ = (range i₁)ᶜ)
    {W : Set (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))} {hW : IsClosed W}
    (hX₁ : ∀ x, ∀ O ∈ 𝓝 x, ∃ φ ∈ wallCharts hW, x ∈ range φ.map ∧ range φ.map ⊆ O)
    (h₁ : ∀ φ ∈ wallCharts hW, (⟨φ.dim, φ.link, φ.str, i₁ ∘ φ.map⟩ :
      BasicChart ConicallySmoothStructure S.toStratifiedSpace) ∈ S.charts)
    (h₀ : ∀ x, ∃ φ ∈ S.charts, (∃ u, φ.map (u, OpenCone.apex) = i₀ x) ∧
      IsConeChart i₀ i₁ univ φ.map)
    {a : ConicallySmoothStructure (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1)))}
    (ha : (⟨0, finiteStratifiedSpace (Fin 1), (finiteSet (Fin 1)).str, id⟩ :
      BasicChart ConicallySmoothStructure
        (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1)))) ∈ a.charts)
    {τ : S.carrier → ℝ≥0} (hτ₀ : ∀ x, τ (i₀ x) = 0) (hτ₁ : ∀ z, (τ (i₁ z) : ℝ) = z.1.2)
    (F : StratifiedHom S.toStratifiedSpace.strat
      (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1))).strat)
    (hF : ∀ x, F.toContinuousMap x = (0, OpenCone.mk (τ x) 0)) :
    @IsConicallySmoothMap S ⟨_, a⟩ fun x => (0, OpenCone.mk (τ x) 0) := by
  refine isConicallySmoothMap_halfLine ha F hF fun x => ?_
  by_cases hx : x ∈ range i₁
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨n, s, ψ, q, hψ, -, hs, rfl, -⟩ := exists_mem_wallCharts_apex hX₁ z
    obtain ⟨h₂, D, hD⟩ := hs.exists_hasRadialDeriv
    refine ⟨_, h₁ _ hψ, q, univ, fun p w => (D p w).2, rfl, isOpen_univ, trivial, ?_, ?_⟩
    · exact (funext fun z => hτ₁ (ψ z) : (fun z => (τ (i₁ (ψ z)) : ℝ)) = _) ▸
        hD.clm_comp (ContinuousLinearMap.snd ℝ V ℝ)
    · refine ContDiff.contDiffOn ?_
      exact (funext fun q => hτ₁ (ψ (q, OpenCone.apex)) :
        (fun q => (τ (i₁ (ψ (q, _))) : ℝ)) = _) ▸ h₂.snd
  · obtain ⟨x, rfl⟩ := hr.ge hx
    obtain ⟨φ, hφ, ⟨u, hu⟩, ⟨c, v, -, -, hc⟩, Φ, D, hΦ₀, hΦ₁, hD, -⟩ := h₀ x
    have hΦ (y) : (τ y : ℝ) = (Φ y).2.1 := by
      by_cases hy : y ∈ range i₁
      · obtain ⟨z, rfl⟩ := hy
        rw [hτ₁, hΦ₁]
      · obtain ⟨x, rfl⟩ := hr.ge hy
        rw [hτ₀, hΦ₀]
        rfl
    refine ⟨φ, hφ, u, univ, fun p w => (D p w).2.1, hu, isOpen_univ, trivial, ?_,
      contDiffOn_const (c := 0) |>.congr fun q _ => ?_⟩
    · exact (funext fun z => hΦ (φ.map z) : (fun z => (τ (φ.map z) : ℝ)) = _) ▸
        hD.clm_comp ((ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ V' (ℝ × V)))
    · obtain ⟨-, h', e⟩ := hc q trivial
      rw [e, hτ₀]
      rfl

/-- **The target of the map is a conically smooth part** of the open mapping cylinder. -/
theorem isConicallySmoothMap_closed [CompleteSpace V'] (hi : Function.Injective i₀) {W : Set X₀}
    {hW : IsClosed W} {t : ConicallySmoothStructure (StratifiedSpace.withWalls hW)}
    (ht : wallCharts hW ⊆ t.charts)
    (hX₀ : ∀ x, ∀ O ∈ 𝓝 x, ∃ φ ∈ wallCharts hW, x ∈ range φ.map ∧ range φ.map ⊆ O)
    (h₀ : ∀ x, ∃ φ ∈ S.charts, (∃ u, φ.map (u, OpenCone.apex) = i₀ x) ∧
      IsConeChart i₀ i₁ univ φ.map)
    (F : StratifiedHom (StratifiedSpace.withWalls hW).strat S.toStratifiedSpace.strat)
    (hF : ⇑F.toContinuousMap = i₀) : @IsConicallySmoothMap ⟨_, t⟩ S i₀ := by
  refine isConicallySmoothMap_of_locus_cover (X := ⟨_, t⟩) F hF fun x => ?_
  obtain ⟨n, s, ψ, q, hψ, hψe, hs, rfl, hq⟩ := exists_mem_wallCharts_apex hX₀ x
  obtain ⟨φ, hφ, ⟨u, hu⟩, ⟨c, v, -, hv, hcv⟩, Φ, D, hΦ₀, -, hD, hfin⟩ := h₀ (ψ (q, OpenCone.apex))
  have hφe := S.str.isOpenEmbedding_map hφ
  have := S.str.compactSpace_link hφ
  have hic : Continuous (i₀ ∘ ψ) := (hF ▸ F.toContinuousMap.continuous).comp hψe.continuous
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(u, OpenCone.apex)⟩
  let U := (i₀ ∘ ψ) ⁻¹' range φ.map
  let g := Function.invFun φ.map ∘ i₀ ∘ ψ
  have hg (z) (hz : z ∈ U) : φ.map (g z) = i₀ (ψ z) := Function.invFun_eq hz
  have hU : IsOpen U := hφe.isOpen_range.preimage hic
  have hl (q') (hq' : (q', OpenCone.apex) ∈ U) :
      g (q', OpenCone.apex) = ((g (q', OpenCone.apex)).1, OpenCone.apex) := by
    refine Prod.ext rfl ((S.str.isStratifiedOpenEmbedding_map hφ).snd_eq_apex (p := u) ?_)
    have hF' (x) : S.toStratifiedSpace.strat (i₀ x) =
        F.base ((StratifiedSpace.withWalls hW).strat x) := hF ▸ F.comm x
    rw [hg _ hq', hu, hF', hF']
    exact congrArg (fun P => F.base (WithUpper.toUpper P)) (propext (not_congr (hq q')))
  have hcu (q') (hq' : (q', OpenCone.apex) ∈ U) :
      (ψ (q', OpenCone.apex)).1 = c (g (q', OpenCone.apex)).1 := by
    obtain ⟨-, h₃, h₄⟩ := hcv (g (q', OpenCone.apex)).1 trivial
    exact congrArg Subtype.val (hi ((hg _ hq').symm.trans ((congrArg φ.map (hl q' hq')).trans h₄)))
  obtain ⟨h₂, D', hD'⟩ := hs.exists_hasRadialDeriv
  refine ⟨_, ht hψ, φ, hφ, q, U, g, hU, ⟨_, hu⟩, rfl, congrArg Prod.snd (hl q ⟨_, hu⟩), hg,
    .of_hasRadialDeriv hU isOpen_univ (ψ := Φ ∘ i₀ ∘ ψ) (ψ' := Φ ∘ φ.map)
      (A := fun p w => (D' p w, 0)) (fun x _ => ?_) hD (fun p _ => hfin p trivial)
        (hφe.isInducing.continuousOn_iff.2 (hic.continuousOn.congr hg)) (mapsTo_univ _ _)
          (fun z hz => congrArg Φ (hg z hz)) (f := fun q' => v (ψ (q', OpenCone.apex)).1)
            (hv.comp h₂.contDiffOn fun q' hq' => ⟨_, trivial, (hcu q' hq').symm⟩)
              fun q' hq' => ?_⟩
  · refine ((hD'.clm_comp (ContinuousLinearMap.inl ℝ V' (ℝ × V)) x trivial).mono_left
      (nhdsWithin_mono _ (quotientDomain_mono (subset_univ U)))).congr fun q => ?_
    simp only [Function.comp_apply, hΦ₀]
    rfl
  · rw [hcu _ hq', (hcv _ trivial).1]
    exact hl q' hq'

end Fold

end Topology
