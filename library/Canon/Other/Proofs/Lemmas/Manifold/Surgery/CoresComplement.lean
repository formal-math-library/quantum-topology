import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SolidTorusCore
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Canon.Other.Proofs.Lemmas.Topology.SmallLoops

/-!
# Loops off the cores of several solid tori

Let a manifold contain finitely many disjoint solid tori with open interiors, and let `U` be the
complement of their cores. The loops in `U` give all of the fundamental group, and if the manifold
is simply connected a homomorphism of the group of `U` that kills the meridians is trivial.

## Main results

* `Canon.SolidTorusCore.surjective_map_coresCompl`
* `Canon.SolidTorusCore.eq_one_of_meridians`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon.SolidTorusCore

open SolidTorus

variable {X G : Type*} [TopologicalSpace X] [Group G] {ι : Type*} {h : ι → SolidTorus → X}

/-- The complement of the cores. -/
def coresCompl (h : ι → SolidTorus → X) : Set X := (⋃ i, range (h i ∘ core))ᶜ

/-- The complement of the cores is open. -/
theorem isOpen_coresCompl [T2Space X] [Finite ι] (hh : ∀ i, IsClosedEmbedding (h i)) :
    IsOpen (coresCompl h) := by
  rw [coresCompl, compl_iUnion]
  exact isOpen_iInter_of_finite fun i => isOpen_coreCompl (hh i)

variable (hh : ∀ i, IsClosedEmbedding (h i))
  (hdisj : ∀ i j p q, h i p = h j q → i = j)

include hh hdisj in
/-- A point of a torus is off the cores just when it is off its own core. -/
theorem mem_coresCompl_iff (i : ι) (p : SolidTorus) :
    h i p ∈ coresCompl h ↔ (p.2 : ℂ) ≠ 0 := by
  rw [← mem_coreCompl_iff (hh i)]
  refine ⟨fun hp hc => hp (mem_iUnion.2 ⟨i, hc⟩), fun hp hc => ?_⟩
  obtain ⟨j, z, e⟩ := mem_iUnion.1 hc
  obtain rfl := hdisj j i _ _ e
  exact hp ⟨z, e⟩

/-- The meridian circle of one torus, off all the cores. -/
def coresMeridian (i : ι) : C(Circle, coresCompl h) :=
  ⟨fun w => ⟨h i (boundaryMap (1, w)), (mem_coresCompl_iff hh hdisj i _).2 (Circle.coe_ne_zero w)⟩,
    ((hh i).continuous.comp (continuous_boundaryMap.comp (by fun_prop))).subtype_mk _⟩

include hh in
/-- Off the cores every point near a core has small neighbourhoods that are pieces. -/
theorem exists_piece_subset_cores {p : X} (hp : p ∉ coresCompl h) {V : Set X} (hV : V ∈ 𝓝 p) :
    ∃ i a δ, 0 < δ ∧ δ ≤ 1 ∧ p ∈ h i '' piece a δ ∧ h i '' piece a δ ⊆ V := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (not_notMem.1 hp)
  exact ⟨i, exists_piece_subset (hh i) (not_notMem.2 hi) hV⟩

include hh hdisj in
/-- A piece without the cores is path connected. -/
theorem isPathConnected_piece_coresCompl (i : ι) (a : ℝ) {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ 1) :
    IsPathConnected ((↑) ⁻¹' (h i '' piece a δ) : Set (coresCompl h)) := by
  have hc := (isPathConnected_piece_coreCompl (hh i) a h0 hδ).image continuous_subtype_val
  have e : (Subtype.val '' ((↑) ⁻¹' (h i '' piece a δ) : Set (coreCompl (h i)))) =
      h i '' piece a δ ∩ coresCompl h := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩,
        (mem_coresCompl_iff hh hdisj i q).2 ((mem_coreCompl_iff (hh i) q).1 hy)⟩
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      exact ⟨⟨h i q, (mem_coreCompl_iff (hh i) q).2 ((mem_coresCompl_iff hh hdisj i q).1 hx)⟩,
        ⟨q, hq, rfl⟩, rfl⟩
  rw [e] at hc
  have := hc.preimage_coe (U := coresCompl h) inter_subset_right
  simpa [preimage_inter] using this

include hh hdisj in
/-- Loops in a piece without the cores are killed with the meridian of its torus. -/
theorem kills_piece {x₀ : coresCompl h} (ψ : FundamentalGroup (coresCompl h) x₀ →* G) {i : ι}
    (hm : KillsLoopsThrough ψ (coresMeridian hh hdisj i)) {a δ : ℝ} (hδ : δ ≤ 1)
    {b : coresCompl h} (c : Path x₀ b) (l : Path b b) (hl : ∀ t, (l t : X) ∈ h i '' piece a δ) :
    ψ (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) = 1 := by
  choose q hq hqt using hl
  have hne : ∀ t, ((q t).2 : ℂ) ≠ 0 := fun t =>
    (mem_coresCompl_iff hh hdisj i _).1 (by rw [hqt]; exact (l t).2)
  have hqc : Continuous q := (hh i).isInducing.continuous_iff.2 <| by
    rw [show h i ∘ q = fun t => (l t : X) from funext hqt]
    fun_prop
  have hid : IsClosedEmbedding (id : SolidTorus → SolidTorus) := IsClosedEmbedding.id
  let E : C(coreCompl (id : SolidTorus → SolidTorus), coresCompl h) :=
    ⟨fun p => ⟨h i p, (mem_coresCompl_iff hh hdisj i _).2 ((mem_coreCompl_iff hid _).1 p.2)⟩,
      ((hh i).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h01 : q 1 = q 0 := (hh i).injective (by rw [hqt, hqt, l.source, l.target])
  let y : coreCompl (id : SolidTorus → SolidTorus) := ⟨q 0, (mem_coreCompl_iff hid (q 0)).2 (hne 0)⟩
  let L : Path y y :=
    { toFun := fun t => ⟨q t, (mem_coreCompl_iff hid (q t)).2 (hne t)⟩
      continuous_toFun := hqc.subtype_mk _
      source' := rfl
      target' := Subtype.ext h01 }
  have hy : E y = b := Subtype.ext ((hqt 0).trans (congrArg Subtype.val l.source))
  have key := kills_of_meridianCircle hid ψ E hm hδ (c.cast rfl hy) L (a := a)
    fun t => ⟨q t, hq t, rfl⟩
  convert key using 3
  refine congrArg mk (Path.ext (funext fun t => ?_))
  simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
  split_ifs <;> first | rfl | exact Subtype.ext (hqt _).symm

variable [T2Space X] [Finite ι] (hopen : ∀ i, IsOpen (h i '' openPart))
  [PathConnectedSpace (coresCompl h)]

include hh hdisj hopen in
/-- The loops off the cores give all of the fundamental group. -/
theorem surjective_map_coresCompl [LocallyPathConnectedSpace X] (x₀ : coresCompl h) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(coresCompl h, X)) x₀) := by
  let κ := Option (ι × {w : ℝ × ℝ // 0 < w.2 ∧ w.2 ≤ 1})
  let N : κ → Set X := fun k => k.elim (coresCompl h) fun w => h w.1 '' piece w.2.1.1 w.2.1.2
  have hN : ∀ k, IsOpen (N k) := by
    rintro (_ | w)
    exacts [isOpen_coresCompl hh, isOpen_image_piece (hh _) (hopen _) _ w.2.2.2]
  have hcov : ∀ x, ∃ k, x ∈ N k := fun x => by
    by_cases hx : x ∈ coresCompl h
    · exact ⟨none, hx⟩
    · obtain ⟨i, a, δ, h0, hδ, hpW, -⟩ := exists_piece_subset_cores hh hx univ_mem
      exact ⟨some (i, ⟨(a, δ), h0, hδ⟩), hpW⟩
  have hR : IsPathConnected (coresCompl h) := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hdense : Dense (coresCompl h) := fun x => by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    by_cases hx : x ∈ coresCompl h
    · exact ⟨x, mem_of_mem_nhds hV, hx⟩
    · obtain ⟨i, a, δ, h0, hδ, -, hWV⟩ := exists_piece_subset_cores hh hx hV
      obtain ⟨r, hr⟩ := (isPathConnected_piece_coresCompl hh hdisj i a h0 hδ).nonempty
      exact ⟨r, hWV hr, r.2⟩
  intro g
  have hg : g ∈ Subgroup.closure {γ : FundamentalGroup X (x₀ : X) |
      ∃ k a b, IsEdgeLoop (coresCompl h) (N k) a b γ} := by
    rw [closure_edgeLoop_eq_top hN hcov hR hdense x₀.2]; trivial
  refine (Subgroup.closure_le (FundamentalGroup.map _ x₀).range).2 ?_ hg
  rintro γ ⟨k, a, b, hγ⟩
  have ha := hγ.left_mem
  have hb := hγ.right_mem
  obtain ⟨pa, p, pb, hpa, hp, hpb, rfl⟩ := hγ
  obtain ⟨q, hqU, hpq⟩ : ∃ q : Path a b, range q ⊆ coresCompl h ∧ p.Homotopic q := by
    rcases k with _ | w
    · exact ⟨p, hp, .refl _⟩
    · have hJ := ((isPathConnected_piece_coresCompl hh hdisj w.1 w.2.1.1 w.2.2.1 w.2.2.2).image
        continuous_subtype_val).joinedIn a ⟨⟨a, ha.2⟩, ha.1, rfl⟩ b ⟨⟨b, hb.2⟩, hb.1, rfl⟩
      have hsc : IsSimplyConnected (h w.1 '' piece w.2.1.1 w.2.1.2) :=
        show SimplyConnectedSpace (h w.1 '' piece w.2.1.1 w.2.1.2) from
        isSimplyConnected_image_piece (hh _) _ w.2.2.1 w.2.2.2
      refine ⟨hJ.somePath, ?_, IsSimplyConnected.path_homotopic hsc hp ?_⟩
      · rintro _ ⟨t, rfl⟩
        obtain ⟨y, -, e⟩ := hJ.somePath_mem t
        exact e ▸ y.2
      · rintro _ ⟨t, rfl⟩
        obtain ⟨y, hy, e⟩ := hJ.somePath_mem t
        rw [← e]
        exact hy
  set P := (pa.trans q).trans pb
  have hP : ∀ t, P t ∈ coresCompl h := fun t => by
    have : range P ⊆ coresCompl h := by
      rw [Path.trans_range, Path.trans_range]
      exact union_subset (union_subset hpa hqU) hpb
    exact this ⟨t, rfl⟩
  let P' : Path x₀ x₀ :=
    { toFun := fun t => ⟨P t, hP t⟩
      source' := Subtype.ext P.source
      target' := Subtype.ext P.target }
  exact ⟨FundamentalGroup.fromPath (mk P'), congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.2
      (((Path.Homotopic.refl pa).hcomp hpq.symm).hcomp (Path.Homotopic.refl pb)))⟩

include hh hdisj hopen in
/-- In a simply connected manifold a homomorphism of the group off the cores that kills the
meridians is trivial. -/
theorem eq_one_of_meridians (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] {x₀ : coresCompl h}
    (ψ : FundamentalGroup (coresCompl h) x₀ →* G)
    (hm : ∀ i, KillsLoopsThrough ψ (coresMeridian hh hdisj i)) : ψ = 1 := by
  have hU := isOpen_coresCompl hh
  obtain ⟨Ψ, hΨ⟩ := exists_perm_extending ψ hU
    (fun p hp V hV => by
      obtain ⟨i, a, δ, h0, hδ, hpW, hWV⟩ := exists_piece_subset_cores hh hp hV
      exact ⟨_, isOpen_image_piece (hh i) (hopen i) a hδ, hpW, hWV,
        isPathConnected_piece_coresCompl hh hdisj i a h0 hδ⟩)
    fun p => by
      by_cases hp : p ∈ coresCompl h
      · obtain ⟨V, hV, hnull⟩ := exists_nhds_loops_nullhomotopic E hU ⟨p, hp⟩
        refine ⟨Subtype.val '' V, hU.isOpenMap_subtype_val.image_mem_nhds hV, fun a c l hl => ?_⟩
        have hl' := Path.Homotopic.Quotient.eq.2 (hnull a l fun t => by
          obtain ⟨y, hy, e⟩ := hl t
          rwa [← Subtype.val_injective e])
        rw [show mk ((c.trans l).trans c.symm) = Path.Homotopic.Quotient.refl _ by
          simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hl']]
        exact map_one ψ
      · obtain ⟨i, a, δ, -, hδ, hpW, -⟩ := exists_piece_subset_cores hh hp univ_mem
        exact ⟨_, (isOpen_image_piece (hh i) (hopen i) a hδ).mem_nhds hpW, fun b c l hl =>
          kills_piece hh hdisj ψ (hm i) hδ c l hl⟩
  refine MonoidHom.ext fun g => ?_
  have hg := hΨ g
  rw [Subsingleton.elim (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(coresCompl h, X)) x₀ g) 1, map_one] at hg
  simpa using congrArg (fun e : Equiv.Perm G => e 1) hg.symm

end Canon.SolidTorusCore

end
