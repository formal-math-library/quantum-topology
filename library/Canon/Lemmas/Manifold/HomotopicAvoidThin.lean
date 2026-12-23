/-
Homotopies of paths pushed off thin sets.
-/
import Canon.Lemmas.FundamentalGroup.CocycleLocalExtension
import Canon.Lemmas.FundamentalGroup.CocycleTransport
import Canon.Lemmas.FundamentalGroup.TransportOfKills
import Canon.Lemmas.Manifold.LoopAvoidThin

/-!
# Homotopies pushed off thin sets

In a manifold of dimension `n` let the complement of a set be covered by countably many smooth
images of open subsets of a space `P`.  If `P` has dimension less than `n - 1` the set meets every
coordinate ball in a path-connected set, and if it is open and `P` has dimension less than `n - 2`
two of its paths which are homotopic in the manifold are homotopic inside it.

## Main results

* `Manifold.exists_isPathConnected_inter_of_thin`: small connected traces;
* `Manifold.homotopic_of_thin`: the homotopy inside the set.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology unitInterval

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {ι : Type*} [Countable ι] {g : ι → P → M} {W : ι → Set P} {D : Set M}

/-- A set with thin complement meets arbitrarily small neighbourhoods in path-connected sets. -/
theorem exists_isPathConnected_inter_of_thin (hdim : Module.finrank ℝ P + 1 < n)
    (hW : ∀ i, IsOpen (W i)) (hg : ∀ i, ContMDiffOn 𝓘(ℝ, P) (𝓡 n) ∞ (g i) (W i))
    (hD : Dᶜ ⊆ ⋃ i, g i '' W i) (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPathConnected (V ∩ D) := by
  obtain ⟨r, hr, hrt, hrU⟩ := exists_chartBall_subset (n := n) hU
  refine ⟨chartBall n x r, (isOpen_chartBall x r).mem_nhds (mem_chartBall_self x hr), hrU, ?_⟩
  obtain ⟨d, hd, hdb⟩ := (dense_of_thin hdim hW hg hD).exists_mem_open
    (isOpen_chartBall (n := n) x r) ⟨x, mem_chartBall_self x hr⟩
  refine ⟨d, ⟨hdb, hd⟩, fun {y} hy => ?_⟩
  obtain ⟨p, hp⟩ := exists_path_chartBall_avoid hdim hW hg hD hrt hdb hy.1 hd hy.2
  exact ⟨p, hp⟩

/-- **Pushing a homotopy off a thin set.**  Two paths inside an open set which are homotopic in
the manifold with fixed ends are homotopic inside the set, if its complement is covered by
countably many smooth images of open subsets of a space of codimension at least three. -/
theorem homotopic_of_thin (hdim : Module.finrank ℝ P + 2 < n) (hW : ∀ i, IsOpen (W i))
    (hg : ∀ i, ContMDiffOn 𝓘(ℝ, P) (𝓡 n) ∞ (g i) (W i)) (hDo : IsOpen D)
    (hD : Dᶜ ⊆ ⋃ i, g i '' W i) {x y : M} {p q : Path x y} (hp : ∀ t, p t ∈ D)
    (hq : ∀ t, q t ∈ D) (h : p.Homotopic q) :
    (p.subtypeMk hp).Homotopic (q.subtypeMk hq) := by
  obtain ⟨τ, -, hτ⟩ := FundamentalGroup.exists_pathTransport_killsLoop
    (MonoidHom.id (FundamentalGroup ↥D (⟨x, by simpa using hp 0⟩ : ↥D)))
  obtain ⟨Ψ, hΨ, hΨe⟩ := τ.isCocycleOn_toCocycle.exists_extension_of_local (O := univ)
    (subset_univ D)
    (fun a _ => by
      obtain ⟨r, hr, hrt, -⟩ := exists_chartBall_subset (n := n) (Filter.univ_mem (f := 𝓝 a))
      exact ⟨_, (isOpen_chartBall (n := n) a r).mem_nhds (mem_chartBall_self a hr), fun l hl =>
        τ.isCocycleOn_toCocycle.eq_one_of_mem_chartBall_thin hdim hW hg hDo hD hrt l hl⟩)
    fun a _ U hU => exists_isPathConnected_inter_of_thin (by omega) hW hg hD a hU
  have hl : ∀ t, (p.trans q.symm) t ∈ D := Path.trans_mem hp (Path.symm_mem hq)
  have h1 : (p.trans q.symm).Homotopic (Path.refl x) := Path.Homotopic.Quotient.eq.1 (by
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.eq.2 h, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.mk_refl])
  have h2 : τ.toFun ((p.trans q.symm).subtypeMk hl) = 1 := by
    rw [← τ.toCocycle_of_forall_mem _ hl, ← hΨe _ hl]
    refine (hΨ.2 _ (Path.refl _) (fun _ => trivial) (fun _ => trivial) ?_).trans
      (hΨ.refl (mem_univ _))
    exact Path.Homotopic.of_forall_eq
      (p' := (p.trans q.symm).map (continuous_id.subtype_mk fun _ => mem_univ _))
      (q' := (Path.refl x).map (continuous_id.subtype_mk fun _ => mem_univ _))
      (fun t => rfl) (fun t => rfl) (h1.map ⟨_, continuous_id.subtype_mk fun _ => mem_univ _⟩)
  have h3 : Path.Homotopic.Quotient.mk ((p.trans q.symm).subtypeMk hl) =
      Path.Homotopic.Quotient.refl _ := hτ _ h2
  rw [Path.subtypeMk_trans p q.symm hp (Path.symm_mem hq) hl, Path.subtypeMk_symm q hq,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h3
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [← Path.Homotopic.Quotient.trans_refl (Path.Homotopic.Quotient.mk (p.subtypeMk hp)),
    ← Path.Homotopic.Quotient.symm_trans (Path.Homotopic.Quotient.mk (q.subtypeMk hq)),
    ← Path.Homotopic.Quotient.trans_assoc, h3, Path.Homotopic.Quotient.refl_trans]

end Manifold

end
