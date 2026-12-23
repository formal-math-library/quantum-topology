/-
Isotopies which carry a point along a given class of paths.
-/
import Canon.Lemmas.Manifold.DiscPush
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# Isotopies along paths

Every path of a manifold without boundary is homotopic, with fixed ends, to the track of its first
point under a compactly supported isotopy of orientation-preserving diffeomorphisms.  The path is
cut into pieces in charts; in a chart any two paths with the same ends are homotopic and the track
of a push supported there stays there.  The track of a composite isotopy is homotopic to the two
tracks in a row.

## Main results

* `Manifold.exists_isotopy_track_homotopic`.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

/-- Two paths with the same ends in the image of a convex space under an open embedding are
homotopic. -/
theorem Topology.IsOpenEmbedding.homotopic_of_range_subset {E X : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [TopologicalSpace X]
    {q : E → X} (hq : IsOpenEmbedding q) {x y : X} (γ δ : Path x y) (hγ : range γ ⊆ range q)
    (hδ : range δ ⊆ range q) : γ.Homotopic δ := by
  obtain ⟨u, rfl⟩ := hγ ⟨0, γ.source⟩
  obtain ⟨v, rfl⟩ := hγ ⟨1, γ.target⟩
  have lift : ∀ c : Path (q u) (q v), range c ⊆ range q →
      ∃ c' : Path u v, c = c'.map hq.continuous := fun c hc => by
    choose g hg using fun t => hc (mem_range_self t)
    exact ⟨⟨⟨g, hq.toIsEmbedding.continuous_iff.2
      (by rw [show q ∘ g = c from funext hg]; exact c.continuous)⟩,
      hq.injective (by rw [hg, c.source]), hq.injective (by rw [hg, c.target])⟩,
      Path.ext (funext fun t => (hg t).symm)⟩
  obtain ⟨γ', rfl⟩ := lift γ hγ
  obtain ⟨δ', rfl⟩ := lift δ hδ
  exact (SimplyConnectedSpace.paths_homotopic γ' δ').map ⟨q, hq.continuous⟩

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Orientation 𝓘(ℝ, E) M}

/-- **Isotopies along paths.**  A path is homotopic, with fixed ends, to the track of its first
point under a compactly supported isotopy of orientation-preserving diffeomorphisms. -/
theorem exists_isotopy_track_homotopic (o : Orientation 𝓘(ℝ, E) M) {a b : M} (γ : Path a b) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => (ψ p.1).symm p.2) ∧
      (∀ t, o.Preserves o (ψ t)) ∧ (∀ y, ψ 0 y = y) ∧
      (∃ C, IsCompact C ∧ ∀ t, ∀ y ∉ C, ψ t y = y) ∧
      ∃ δ : Path a b, (∀ t : I, δ t = ψ t a) ∧ δ.Homotopic γ := by
  let P : ∀ y, Path a y → Prop := fun y c => ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => (ψ p.1).symm p.2) ∧
      (∀ t, o.Preserves o (ψ t)) ∧ (∀ y, ψ 0 y = y) ∧
      (∃ C, IsCompact C ∧ ∀ t, ∀ y ∉ C, ψ t y = y) ∧
      ∃ δ : Path a y, (∀ t : I, δ t = ψ t a) ∧ δ.Homotopic c
  have hrefl : P a (Path.refl a) := ⟨fun _ => Diffeomorph.refl _ _ ∞, contMDiff_snd, contMDiff_snd,
    fun _ x => Orientation.preservesAt_id o x, fun _ => rfl,
    ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩, Path.refl a, fun _ => rfl, .refl _⟩
  -- one piece more
  have hstep : ∀ {y z : M} {c : Path a y}, P y c → ∀ (d : Path y z) (q : E → M),
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q → Injective q → range d ⊆ range q →
      P z (c.trans d) := by
    rintro y z c ⟨ψ, a1, a2, a3, a4, ⟨C, hC, hid⟩, δ, hδ, hδc⟩ d q hq hqi hd
    have hqe : IsOpenEmbedding q :=
      .of_continuous_injective_isOpenMap hq.contMDiff.continuous hqi hq.isLocalHomeomorph.isOpenMap
    obtain ⟨Φ, ⟨φ, b1, b2, b3, b4, b5, C', hC', hC'q, hid'⟩, hΦ⟩ :=
      exists_isPush_apply_eq o hqe.isOpen_range (isPreconnected_range hqe.continuous)
        (hd ⟨0, d.source⟩) (hd ⟨1, d.target⟩)
    have hy : ψ 1 a = y := (hδ 1).symm.trans δ.target
    have hin : ∀ t, φ t y ∈ range q := fun t => by
      by_contra hne
      have e : φ t y = y := (φ t).injective (hid' t _ fun h => hne (hC'q h))
      exact hne (by rw [e]; exact hd ⟨0, d.source⟩)
    let H : ℝ × ℝ → M := fun w => φ w.1 (ψ w.2 a)
    have hH : Continuous H := b1.continuous.comp (continuous_fst.prodMk
      (a1.continuous.comp (continuous_snd.prodMk continuous_const)))
    let diag : Path ((0 : ℝ), (0 : ℝ)) (1, 1) :=
      { toFun := fun t => ((t : ℝ), (t : ℝ))
        continuous_toFun := continuous_subtype_val.prodMk continuous_subtype_val
        source' := rfl
        target' := rfl }
    let bot : Path ((0 : ℝ), (0 : ℝ)) (0, 1) :=
      { toFun := fun t => ((0 : ℝ), (t : ℝ))
        continuous_toFun := continuous_const.prodMk continuous_subtype_val
        source' := rfl
        target' := rfl }
    let right : Path ((0 : ℝ), (1 : ℝ)) (1, 1) :=
      { toFun := fun t => ((t : ℝ), (1 : ℝ))
        continuous_toFun := continuous_subtype_val.prodMk continuous_const
        source' := rfl
        target' := rfl }
    have h00 : a = H (0, 0) := by simp [H, a4, b4]
    have h01 : y = H (0, 1) := by simp [H, b4, hy]
    have h11 : z = H (1, 1) := by simp [H, hy, b5, hΦ]
    have hright : ((right.map hH).cast h01 h11).Homotopic d := by
      refine hqe.homotopic_of_range_subset _ _ ?_ hd
      rintro _ ⟨t, rfl⟩
      show φ t (ψ 1 a) ∈ range q
      rw [hy]
      exact hin t
    have hbot : ((bot.map hH).cast h00 h01).Homotopic c := by
      refine (?_ : (bot.map hH).cast h00 h01 = δ) ▸ hδc
      refine Path.ext (funext fun t => ?_)
      show φ 0 (ψ t a) = δ t
      rw [b4, hδ]
    refine ⟨fun t => (ψ t).trans (φ t), b1.comp (contMDiff_fst.prodMk a1),
      a2.comp (contMDiff_fst.prodMk b2), fun t x => ?_, fun x => by simp [a4, b4],
      ⟨C ∪ C', hC.union hC', fun t x hx => ?_⟩, (diag.map hH).cast h00 h11, fun t => rfl, ?_⟩
    · exact (b3 t (ψ t x)).comp (a3 t x) ((φ t).contMDiff.mdifferentiableAt (by simp))
        ((ψ t).contMDiff.mdifferentiableAt (by simp))
    · simp [hid t x fun h => hx (Or.inl h), hid' t x fun h => hx (Or.inr h)]
    · refine Path.Homotopic.trans ?_ (hbot.hcomp hright)
      have h := (SimplyConnectedSpace.paths_homotopic diag (bot.trans right)).map ⟨H, hH⟩
      obtain ⟨F⟩ := h
      exact ⟨(F.cast rfl rfl).pathCast h00 h11 |>.cast rfl (Path.ext (funext fun t => by
        simp [Path.trans_apply]))⟩
  -- the pieces in charts
  choose q hq hqi hq0 using fun x : M => exists_ballChart (E := E) x
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x => γ ⁻¹' range (q x))
    (fun x => ((hq x).isLocalHomeomorph.isOpenMap.isOpen_range).preimage γ.continuous)
    fun s _ => mem_iUnion.2 ⟨γ s, 0, hq0 _⟩
  have hall : ∀ k, P (γ (t k)) ((γ.subpath 0 (t k)).cast γ.source.symm rfl) := by
    intro k
    induction k with
    | zero =>
      have key : ∀ (s : I), s = 0 → P (γ s) ((γ.subpath 0 s).cast γ.source.symm rfl) := by
        rintro _ rfl
        obtain ⟨ψ, a1, a2, a3, a4, a5, δ, hδ, hδc⟩ := hrefl
        refine ⟨ψ, a1, a2, a3, a4, a5, δ.cast rfl γ.source, hδ, ?_⟩
        obtain ⟨F⟩ := hδc
        exact ⟨(F.pathCast rfl γ.source).cast rfl (Path.ext (funext fun s => by simp))⟩
      exact key _ ht0
    | succ k ih =>
      obtain ⟨x, hx⟩ := hcov k
      obtain ⟨ψ, a1, a2, a3, a4, a5, δ, hδ, hδc⟩ := hstep ih (γ.subpath (t k) (t (k + 1))) (q x)
        (hq x) (hqi x) (by
          rw [Path.range_subpath_of_le _ _ _ (htm k.le_succ)]
          exact image_subset_iff.2 hx)
      refine ⟨ψ, a1, a2, a3, a4, a5, δ, hδ, hδc.trans ?_⟩
      obtain ⟨F⟩ : ((γ.subpath 0 (t k)).trans (γ.subpath (t k) (t (k + 1)))).Homotopic
          (γ.subpath 0 (t (k + 1))) := ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩
      exact ⟨(F.pathCast γ.source.symm rfl).cast (Path.ext (funext fun s => by
        simp [Path.trans_apply])) rfl⟩
  have hfin : P (γ (t n)) ((γ.subpath 0 (t n)).cast γ.source.symm rfl) := hall n
  rw [hn n le_rfl] at hfin
  obtain ⟨ψ, a1, a2, a3, a4, a5, δ, hδ, hδc⟩ := hfin
  refine ⟨ψ, a1, a2, a3, a4, a5, δ.cast rfl γ.target.symm, hδ, ?_⟩
  obtain ⟨F⟩ := hδc
  exact ⟨(F.pathCast rfl γ.target.symm).cast rfl (Path.ext (funext fun s => by simp))⟩

end Manifold
