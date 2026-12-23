/-
Paths of the band between two levels have homotopic pushes.
-/
import Canon.Lemmas.FundamentalGroup.UnionKernel
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPush

/-!
# Transport along a band

The strip is simply connected, and the part of it between two levels and the part outside two
nearer levels cover it. So if the pushes of loops of the overlap are null, the push takes paths
of the band between the outer levels with the same ends to homotopic paths: the paths in the
level that the band gives do not depend on the levels through which they run.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.homotopic_push`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {a : ℝ × ℝ → M} {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)}
  {c c' d d' t c₂ d₂ : ℝ} {η : I}

namespace IsBandPushed

variable (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
include hp

/-- The push of a loop of the domain is null, if those of the loops outside `[c₂, d₂]` are. -/
theorem homotopic_push_refl (hg : Continuous (h ∘ a)) (hc₂ : c' < c₂) (hd₂ : d₂ < d')
    (hcollar : ∀ (x : ↥(bandDomain (h ∘ a) c' d')) (l : Path x x),
      (∀ s, (h ∘ a) (l s) < c₂ ∨ d₂ < (h ∘ a) (l s)) →
        (l.map hp.push.continuous).Homotopic (Path.refl _))
    {x : ↥(bandDomain (h ∘ a) c' d')} (l : Path x x)
    (hl : ∀ s, (h ∘ a) (l s) ∈ Ioo c' d') :
    (l.map hp.push.continuous).Homotopic (Path.refl _) := by
  classical
  set Y := LevelOff h γ t
  set X := ↥strip
  set U : Set X := {z | (h ∘ a) z ∈ Ioo c' d'}
  set O : Set X := {z | (h ∘ a) z < c₂ ∨ d₂ < (h ∘ a) z}
  have hgX : Continuous fun z : X => (h ∘ a) z := hg.comp continuous_subtype_val
  have hU : IsOpen U := isOpen_Ioo.preimage hgX
  have hO : IsOpen O :=
    (isOpen_lt hgX continuous_const).union (isOpen_lt continuous_const hgX)
  let inc : C(↥U, ↥(bandDomain (h ∘ a) c' d')) :=
    ⟨fun z => ⟨(z.1 : ℝ × ℝ), z.1.2, Ioo_subset_Icc_self z.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let G : C(↥U, Y) := hp.push.comp inc
  set x₀ : X := ⟨x, x.2.1⟩
  have hxU : x₀ ∈ U := by
    show (h ∘ a) (x : ℝ × ℝ) ∈ Ioo c' d'
    simpa using hl 0
  set y₀ := G ⟨x₀, hxU⟩
  -- the value of a path is its push, closed up by chosen paths from the base point
  let V : ∀ {y y' : Y}, Path.Homotopic.Quotient y y' → FundamentalGroup Y y₀ := fun {y y'} q =>
    if hj : Joined y₀ y ∧ Joined y₀ y' then
      (FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk hj.1.somePath).trans q).trans
        (Path.Homotopic.Quotient.mk hj.2.somePath).symm))⁻¹
    else 1
  have hV : ∀ {y y' y'' : Y} (q : Path.Homotopic.Quotient y y')
      (r : Path.Homotopic.Quotient y' y''), V (q.trans r) = V q * V r := by
    intro y y' y'' q r
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    induction r using Path.Homotopic.Quotient.ind with | mk r =>
    by_cases hy : Joined y₀ y
    · have hy' : Joined y₀ y' := hy.trans ⟨q⟩
      have hy'' : Joined y₀ y'' := hy'.trans ⟨r⟩
      simp only [V]
      rw [dif_pos ⟨hy, hy''⟩, dif_pos ⟨hy, hy'⟩, dif_pos ⟨hy', hy''⟩, ← mul_inv_rev,
        FundamentalGroup.mul_def]
      congr 2
      simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
        (Path.Homotopic.Quotient.symm _)]
    · have hy' : ¬Joined y₀ y' := fun hj => hy (hj.trans ⟨q.symm⟩)
      simp only [V]
      rw [dif_neg fun hj => hy hj.1, dif_neg fun hj => hy hj.1, dif_neg fun hj => hy' hj.1,
        mul_one]
  have hV1 : ∀ {y : Y} (q : Path y y), q.Homotopic (Path.refl y) →
      V (Path.Homotopic.Quotient.mk q) = 1 := fun {y} q hq => by
    rw [Path.Homotopic.Quotient.eq.2 hq, Path.Homotopic.Quotient.mk_refl]
    have h1 := hV (Path.Homotopic.Quotient.refl y) (Path.Homotopic.Quotient.refl y)
    rw [Path.Homotopic.Quotient.refl_trans] at h1
    exact mul_eq_left.1 h1.symm
  let F : ∀ u v : X, Path u v → FundamentalGroup Y y₀ := fun u v p =>
    if hp : ∀ s, p s ∈ U then
      V (Path.Homotopic.Quotient.mk ((p.subtypeMk hp).map G.continuous)) else 1
  have hFv : ∀ {u v : X} (p : Path u v) (hp : ∀ s, p s ∈ U), F u v p =
      V (Path.Homotopic.Quotient.mk ((p.subtypeMk hp).map G.continuous)) :=
    fun p hp => dif_pos hp
  have hF : VanKampen.IsCocycleOn U F := by
    refine ⟨fun {u v w} p q hp hq => ?_, fun {u v} p q hp hq hpq => ?_⟩
    · rw [hFv _ (Path.trans_mem hp hq), hFv p hp, hFv q hq, ← hV,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
      congr 2
      refine Path.ext (funext fun s => congrArg G (Subtype.ext ?_))
      show (p.trans q) s = ((p.subtypeMk hp).trans (q.subtypeMk hq) s : X)
      simp only [Path.trans_apply]
      split_ifs <;> rfl
    · rw [hFv p hp, hFv q hq, Path.Homotopic.Quotient.eq.2 (hpq.map G)]
  set l₀ : Path x₀ x₀ := (l.map continuous_subtype_val).subtypeMk fun s => (l s).2.1
  have hl₀ : ∀ s, l₀ s ∈ U := hl
  have h1 : F x₀ x₀ l₀ = 1 := by
    refine hF.eq_one_of_homotopic_refl_union hU hO (fun {u} p hpm => ?_) l₀ hl₀ ?_
    · rw [hFv p fun s => (hpm s).1]
      refine hV1 _ ?_
      exact hcollar _ ((p.subtypeMk fun s => (hpm s).1).map inc.continuous) fun s => (hpm s).2
    · have hcov : U ∪ O = univ := eq_univ_of_forall fun z => by
        by_cases hz : (h ∘ a) z < c₂ ∨ d₂ < (h ∘ a) z
        · exact Or.inr hz
        · push Not at hz
          exact Or.inl ⟨hc₂.trans_le hz.1, hz.2.trans_lt hd₂⟩
      have : ContractibleSpace ↥strip := by
        have he : strip = Icc (-1 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
          Set.ext fun z => by simp [strip, abs_le]
        rw [he]
        exact ((convex_Icc _ _).prod convex_univ).contractibleSpace
          ((nonempty_Icc.2 (by norm_num)).prod univ_nonempty)
      have hs : SimplyConnectedSpace ↥(U ∪ O) := by
        rw [hcov]
        exact (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace
      exact SimplyConnectedSpace.paths_homotopic _ _
  rw [hFv l₀ hl₀] at h1
  simp only [V] at h1
  rw [dif_pos ⟨Joined.refl y₀, Joined.refl y₀⟩, inv_eq_one] at h1
  have he : (l₀.subtypeMk hl₀).map G.continuous = l.map hp.push.continuous :=
    Path.ext (funext fun s => congrArg hp.push (Subtype.ext rfl))
  rw [he] at h1
  refine Path.Homotopic.Quotient.eq.1 ?_
  set A := Path.Homotopic.Quotient.mk (Joined.refl y₀).somePath
  have h2 := congrArg (fun q => (A.symm.trans q).trans A) (show (A.trans
    (Path.Homotopic.Quotient.mk (l.map hp.push.continuous))).trans A.symm =
      Path.Homotopic.Quotient.refl y₀ from h1)
  simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.symm _)] at h2
  exact h2

/-- **Transport.** Paths between the levels with the same ends have homotopic pushes. -/
theorem homotopic_push (hg : Continuous (h ∘ a)) (hc₂ : c' < c₂) (hd₂ : d₂ < d')
    (hcollar : ∀ (x : ↥(bandDomain (h ∘ a) c' d')) (l : Path x x),
      (∀ s, (h ∘ a) (l s) < c₂ ∨ d₂ < (h ∘ a) (l s)) →
        (l.map hp.push.continuous).Homotopic (Path.refl _))
    {x y : ↥(bandDomain (h ∘ a) c' d')} (p q : Path x y)
    (hpm : ∀ s, (h ∘ a) (p s) ∈ Ioo c' d') (hqm : ∀ s, (h ∘ a) (q s) ∈ Ioo c' d') :
    (p.map hp.push.continuous).Homotopic (q.map hp.push.continuous) := by
  have h1 := hp.homotopic_push_refl hg hc₂ hd₂ hcollar (p.trans q.symm) fun s => by
    rw [Path.trans_apply]
    split_ifs
    exacts [hpm _, hqm _]
  rw [← Path.Homotopic.Quotient.eq, Path.map_trans, ← Path.map_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h1
  have h2 := congrArg (fun r => r.trans (Path.Homotopic.Quotient.mk (q.map hp.push.continuous))) h1
  simp [Path.Homotopic.Quotient.trans_assoc] at h2
  exact Path.Homotopic.Quotient.eq.1 h2

end IsBandPushed

end Manifold3.SeifertIsotopy

end
