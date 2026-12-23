/-
The band ends of a flat disc are two discs.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# The two sheets over a flat disc

The weights on the band ends are taken to the flat surface two to one, and one to one near each
point, as two cells of one tetrahedron have no common point.  So they cover it twice, and over a
disc they are two discs.

## Main definitions and results

* `LowDimensionalTopology.Tower.endWeights`: the weights on nested faces on the band ends.
* `LowDimensionalTopology.Tower.nonempty_sum_homeomorph_of_two_to_one`: two to one covers of simply
  connected spaces.
* `LowDimensionalTopology.Tower.nonempty_endWeights_homeomorph`: the band ends over a disc.
-/

open Set Metric Topology Filter NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A two to one map that is one to one near each point covers a simply connected space by two
copies of it.** -/
theorem nonempty_sum_homeomorph_of_two_to_one {X D : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace D] [T2Space D] [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace D] {π : X → D} (hπ : Continuous π)
    (htwo : ∀ z, (π ⁻¹' {z}).ncard = 2) (hinj : ∀ y, ∃ U ∈ 𝓝 y, InjOn π U) :
    Nonempty (D ⊕ D ≃ₜ X) := by
  have hopen : IsOpenMap π := by
    intro O hO
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.1 (htwo (π y))
    obtain ⟨y', hne, hy'⟩ : ∃ y', y' ≠ y ∧ π ⁻¹' {π y} = {y, y'} := by
      have hmem : y ∈ ({a, b} : Set X) := he.subset rfl
      rcases hmem with rfl | rfl
      exacts [⟨b, hab.symm, he⟩, ⟨a, hab, he.trans (Set.pair_comm _ _)⟩]
    obtain ⟨U, hU, hUinj⟩ := hinj y
    obtain ⟨U', hU', hU'inj⟩ := hinj y'
    obtain ⟨A, A', hA, hA', hyA, hyA', hdisj⟩ := t2_separation hne.symm
    set P := interior U ∩ O ∩ A with hP
    set P' := interior U' ∩ A' with hP'
    have hclosed : IsClosed (π '' (P ∪ P')ᶜ) := ((((isOpen_interior.inter hO).inter hA).union
      (isOpen_interior.inter hA')).isClosed_compl.isCompact.image hπ).isClosed
    refine Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds ?_) ?_
    · rintro ⟨w, hw, hwz⟩
      rcases (hy'.subset (show w ∈ π ⁻¹' {π y} from hwz)) with rfl | rfl
      · exact hw (Or.inl ⟨⟨mem_interior_iff_mem_nhds.2 hU, hy⟩, hyA⟩)
      · exact hw (Or.inr ⟨mem_interior_iff_mem_nhds.2 hU', hyA'⟩)
    · intro z hz
      obtain ⟨p, p', hpp, hpe⟩ := Set.ncard_eq_two.1 (htwo z)
      have hp : π p = z := hpe.superset (Or.inl rfl)
      have hp' : π p' = z := hpe.superset (Or.inr rfl)
      have hin : ∀ w, π w = z → w ∈ P ∪ P' := fun w hw =>
        by_contra fun g => hz ⟨w, g, hw⟩
      rcases hin p hp with g | g
      · exact ⟨p, g.1.2, hp⟩
      rcases hin p' hp' with g' | g'
      · exact ⟨p', g'.1.2, hp'⟩
      exact absurd (hU'inj (interior_subset g.1) (interior_subset g'.1) (hp.trans hp'.symm)) hpp
  have hloc : IsLocalHomeomorph π := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun y => ?_
    obtain ⟨U, hU, hUinj⟩ := hinj y
    exact ⟨interior U, interior_mem_nhds.2 hU, IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hπ.comp continuous_subtype_val) (Set.injOn_iff_injective.1 (hUinj.mono interior_subset))
      (hopen.comp isOpen_interior.isOpenMap_subtype_val)⟩
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.2
    (IsCoveringMapOn.of_isLocalHomeomorphOn hπ hloc.isLocalHomeomorphOn)
  obtain ⟨z₀⟩ : Nonempty D := PathConnectedSpace.nonempty
  obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.1 (htwo z₀)
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id D) z₀ a
    (he.superset (Or.inl rfl) :)
  obtain ⟨s', ⟨hs'₀, hs'⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id D) z₀ b
    (he.superset (Or.inr rfl) :)
  have hsz : ∀ z, π (s z) = z := fun z => congrFun hs z
  have hs'z : ∀ z, π (s' z) = z := fun z => congrFun hs' z
  have hne : ∀ z, s z ≠ s' z := fun z hz => hab (by
    obtain ⟨F, -, hF⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id D) z (s z) (hsz z)
    rw [← hs₀, ← hs'₀, hF s ⟨rfl, hs⟩, hF s' ⟨hz.symm, hs'⟩])
  have hall : ∀ w, w = s (π w) ∨ w = s' (π w) := fun w => by
    obtain ⟨p, q, hpq, hpe⟩ := Set.ncard_eq_two.1 (htwo (π w))
    have h₁ : s (π w) ∈ ({p, q} : Set X) := hpe.subset (hsz _)
    have h₂ : s' (π w) ∈ ({p, q} : Set X) := hpe.subset (hs'z _)
    have h₃ : w ∈ ({p, q} : Set X) := hpe.subset rfl
    have := hne (π w)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂ h₃
    grind
  have hbij : Function.Bijective (Sum.elim s s' : D ⊕ D → X) := by
    refine ⟨?_, fun w => (hall w).elim (fun g => ⟨.inl _, g.symm⟩) fun g => ⟨.inr _, g.symm⟩⟩
    rintro (z | z) (z' | z') g <;> simp only [Sum.elim_inl, Sum.elim_inr] at g
    · rw [← hsz z, g, hsz]
    · obtain rfl : z = z' := by rw [← hsz z, g, hs'z]
      exact absurd g (hne z)
    · obtain rfl : z = z' := by rw [← hs'z z, g, hsz]
      exact absurd g.symm (hne z)
    · rw [← hs'z z, g, hs'z]
  have : CompactSpace D :=
    (show Function.Surjective π from fun z => ⟨s z, hsz z⟩).compactSpace hπ
  exact ⟨(show Continuous (Sum.elim s s' : D ⊕ D → X) from
    continuous_sumElim.2 ⟨s.continuous, s'.continuous⟩).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ hbij)⟩

variable {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}

/-- The faces of the cells. -/
abbrev CutFace (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : Type :=
  {C : Finset (Fin N → ℝ) //
    ∃ c, IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1) c C}

instance [Finite τ] : Finite (CutFace V x) := by
  classical
  refine ((Set.finite_range fun a : Σ c : Σ t, Position x t, Finset (Fin 4 ⊕ PositionSide c.2) =>
    Retriangulate.faceSet positionSides positionPoint
      (fun a : Σ t, Position x t => placeMap V a.1) a.1 a.2).subset ?_).to_subtype
  rintro C ⟨c, S, -, rfl⟩
  exact ⟨⟨c, S⟩, rfl⟩

/-- The weights on nested faces on the band ends. -/
def endWeights [Fintype (CutFace V x)] : Set (CutFace V x → ℝ) :=
  {y | y ∈ cutWeights V x Subtype.val ∧
    ∀ a, y a ≠ 0 → centreOf a.1 ∈ placedBand V x {r | |r| ≤ 1 / 4}}

/-- Two cells of a tetrahedron have no common point. -/
theorem position_eq_of_mem_cutBody {t : τ} {p q : Position x t} {y : Fin 4 → ℝ}
    (hp : y ∈ cutBody (positionCuts p)) (hq : y ∈ cutBody (positionCuts q)) : p = q := by
  suffices ∀ p q : Position x t, y ∈ cutBody (positionCuts p) → y ∈ cutBody (positionCuts q) →
      ∀ k, (q k : ℕ) ≤ p k from
    funext fun k => Fin.ext (le_antisymm (this q p hq hp k) (this p q hp hq k))
  intro p q hp hq k
  by_contra g
  rw [not_le] at g
  have h₁ := hp.2 (.inr ⟨(k, false), Nat.lt_of_lt_of_le g (Nat.le_of_lt_succ (q k).isLt)⟩)
  have h₂ := hq.2 (.inr ⟨(k, true), show 0 < (q k : ℕ) by omega⟩)
  rw [cutForm_positionCuts p _ hp.1, if_neg Bool.false_ne_true] at h₁
  rw [cutForm_positionCuts q _ hq.1, if_pos rfl] at h₂
  have : ((p k : ℕ) : ℝ) + 1 ≤ (q k : ℕ) := by exact_mod_cast g
  simp only at h₁ h₂
  linarith

variable [Fintype (CutFace V x)] (h : IsLabelledNumbers V x)
include h

/-- The weights on band ends are those taken into the flat surface. -/
theorem mem_endWeights_iff {y : CutFace V x → ℝ} :
    y ∈ endWeights (V := V) (x := x) ↔ y ∈ cutWeights V x Subtype.val ∧
      collapseMap h (Subtype.val : CutFace V x → _) y ∈ placedBand V x {0} := by
  classical
  refine and_congr_right fun hy => ?_
  rw [collapseMap_mem_disc_iff_forall h hy]
  refine forall₂_congr fun a ha => ?_
  have hmem : Pi.single a (1 : ℝ) ∈ cutWeights V x (Subtype.val : CutFace V x → _) := by
    refine ⟨single_mem_stdSimplex ℝ a, fun b hb => ?_, fun b c hb hc => ?_⟩
    · obtain rfl : b = a := by_contra fun g => hb (Pi.single_eq_of_ne g _)
      exact hy.2.1 b ha
    · obtain rfl : b = a := by_contra fun g => hb (Pi.single_eq_of_ne g _)
      obtain rfl : c = b := by_contra fun g => hc (Pi.single_eq_of_ne g _)
      exact Or.inl subset_rfl
  rw [collapseMap_mem_disc_iff h hmem]
  refine iff_of_eq (congrArg (· ∈ _) ?_)
  simp [chainPoint, Pi.single_apply]

/-- **The band ends over a disc are two discs.** -/
theorem nonempty_endWeights_homeomorph [Finite τ]
    (e : placedBand V x {0} ≃ₜ closedBall (0 : ℂ) 1) :
    Nonempty (closedBall (0 : ℂ) 1 ⊕ closedBall (0 : ℂ) 1 ≃ₜ
      endWeights (V := V) (x := x)) := by
  classical
  set f : CutFace V x → Finset (Fin N → ℝ) := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hfull : ∀ c C, IsFaceOf positionSides positionPoint
      (fun p : Σ t, Position x t => placeMap V p.1) c C → ∃ a, f a = C :=
    fun c C hC => ⟨⟨C, c, hC⟩, rfl⟩
  have hcont : Continuous (collapseMap h f) := LinearMap.continuous_of_finiteDimensional _
  have hband : IsCompact (placedBand V x {0}) := by
    have : CompactSpace (placedBand V x {0}) := e.symm.compactSpace
    exact isCompact_iff_compactSpace.2 this
  have : CompactSpace (endWeights (V := V) (x := x)) := by
    refine isCompact_iff_compactSpace.1 ?_
    rw [show endWeights (V := V) (x := x) =
        cutWeights V x f ∩ collapseMap h f ⁻¹' placedBand V x {0} from
      Set.ext fun y => mem_endWeights_iff h]
    exact (isCompact_chainSpace f).inter_right (hband.isClosed.preimage hcont)
  let π : endWeights (V := V) (x := x) → closedBall (0 : ℂ) 1 := fun y =>
    e ⟨collapseMap h f y, ((mem_endWeights_iff h).1 y.2).2⟩
  have hπ : Continuous π :=
    e.continuous.comp ((hcont.comp continuous_subtype_val).subtype_mk _)
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    haveI := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  refine nonempty_sum_homeomorph_of_two_to_one hπ (fun z => ?_) fun y => ?_
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
      ← ncard_collapseMap_preimage h hf hfull (e.symm z).2]
    congr 1
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.2.1, ?_⟩
      have := congrArg e.symm (show π v = z from hv)
      rw [e.symm_apply_apply] at this
      exact congrArg Subtype.val this
    · rintro ⟨hw, hwz⟩
      have hwe : w ∈ endWeights (V := V) (x := x) := (mem_endWeights_iff h).2
        ⟨hw, (show collapseMap h f w = _ from hwz) ▸ (e.symm z).2⟩
      refine ⟨⟨w, hwe⟩, ?_, rfl⟩
      show π ⟨w, hwe⟩ = z
      exact (congrArg e (Subtype.ext
        (show collapseMap h f w = (e.symm z : Fin N → ℝ) from hwz))).trans
        (e.apply_symm_apply z)
  -- off the cells that miss the point, cells of one tetrahedron over an image are one
  let K : (Σ t, Position x t) → Set (Fin N → ℝ) := fun c =>
    cell positionForm (fun _ => sumOne) (fun a : Σ t, Position x t => placeMap V a.1) c
  have hK : ∀ c, IsClosed (K c) := fun c => ((h.isCellFamily.model c).compact.image
    (LinearMap.continuous_of_finiteDimensional _)).isClosed
  have hpoint : Continuous fun w : endWeights (V := V) (x := x) => chainPoint f w.1 :=
    continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_subtype_val).smul continuous_const
  refine ⟨⋂ c ∈ {c | chainPoint f y.1 ∉ K c}, (fun w => chainPoint f w.1) ⁻¹' (K c)ᶜ,
    (Filter.biInter_mem (Set.toFinite _)).2 fun c hc =>
      ((hK c).isOpen_compl.preimage hpoint).mem_nhds hc, fun y₁ hy₁ y₂ hy₂ hyy => ?_⟩
  have heq : collapseMap h f y₁.1 = collapseMap h f y₂.1 :=
    congrArg Subtype.val (e.injective hyy)
  obtain ⟨u, w, hw, hwe⟩ := mem_iUnion.1 (collapseMap_mem h y₁.2.1)
  obtain ⟨p₁, l₁, hl₁, a₁, b₁⟩ := exists_position_collapse h hf hfull y₁.2.1 hwe.symm
  obtain ⟨p₂, l₂, hl₂, a₂, b₂⟩ :=
    exists_position_collapse h hf hfull y₂.2.1 (heq.symm.trans hwe.symm)
  have hmem : ∀ (y' : endWeights (V := V) (x := x)) (p : Position x u)
      (l : Finset (Fin 4 ⊕ PositionSide p) → ℝ),
      y' ∈ ⋂ c ∈ {c | chainPoint f y.1 ∉ K c}, (fun w => chainPoint f w.1) ⁻¹' (K c)ᶜ →
      l ∈ flags (positionSides ⟨u, p⟩) →
      chainPoint f y'.1 =
        placeMap V u (flagPoint (positionSides ⟨u, p⟩) (positionPoint ⟨u, p⟩) l) →
      chainPoint f y.1 ∈ K ⟨u, p⟩ := fun y' p l hy' hl he' => by_contra fun g =>
    (Set.mem_iInter₂.1 hy' ⟨u, p⟩ g) ⟨_, (flagPoint_mem_cutBody h ⟨u, p⟩ hl).2, he'.symm⟩
  obtain ⟨v₁, hv₁, hv₁e⟩ := hmem y₁ p₁ l₁ hy₁ hl₁ a₁
  obtain ⟨v₂, hv₂, hv₂e⟩ := hmem y₂ p₂ l₂ hy₂ hl₂ a₂
  obtain rfl : v₁ = v₂ := placeMap_injective h.label_injective u (hv₁e.trans hv₂e.symm)
  obtain rfl : p₁ = p₂ := position_eq_of_mem_cutBody hv₁ hv₂
  exact Subtype.ext
    (eq_of_flagPoint_middle h hf y₁.2.1 y₂.2.1 hl₁ hl₂ a₁ a₂ (b₁.symm.trans b₂))

end LowDimensionalTopology.Tower
