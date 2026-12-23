/-
Whitney disks in the symmetric square of two planes, between copies of two subsets of the plane.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.Supplements.HeegaardFloer.TwoPlanes
import Canon.Lemmas.Supplements.HeegaardFloer.TwoPlanes.PlaneClasses

/-!
# Whitney disks in the symmetric square of two planes

An unordered pair of a point of the first plane and one of the second is a pair of complex numbers.
A Whitney disk between the tori of the copies of two subsets of the plane is a pair of Whitney disks
of the plane.
-/

noncomputable section

open Set Metric HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff

namespace Supplements.TwoPlanes

/-- The copies of a subset of the plane in the two planes. -/
def copies (A : Set ℂ) : Fin 2 → Set (ℂ ⊕ ℂ) := ![Sum.inl '' A, Sum.inr '' A]

variable {A B : Set ℂ}

theorem continuous_place : Continuous place := contMDiff_place.continuous

theorem place_injective : Function.Injective place := fun p p' h => by
  rw [← coord_place p, h, coord_place]

/-- The torus of the copies of a set consists of the pairs of its points. -/
theorem torus_copies : torus (copies A) = place '' {p | ∀ k, p k ∈ A} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨v, hv, hv'⟩ := hp 0
    obtain ⟨w, hw, hw'⟩ := hp 1
    refine ⟨![v, w], fun k => ?_, ?_⟩
    · fin_cases k
      exacts [hv, hw]
    · refine congrArg mk (funext fun k => ?_)
      fin_cases k
      exacts [hv', hw']
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, fun k => ?_, rfl⟩
    fin_cases k
    exacts [⟨_, hp 0, rfl⟩, ⟨_, hp 1, rfl⟩]

theorem place_mem_torus {p : Fin 2 → ℂ} : place p ∈ torus (copies A) ↔ ∀ k, p k ∈ A := by
  rw [torus_copies, place_injective.mem_set_image]
  rfl

/-- The disk of the pairs of the values of two disks of the plane. -/
def pairDisk (w : Fin 2 → C(closedBall (0 : ℂ) 1, ℂ)) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ℂ ⊕ ℂ) 2) :=
  ⟨fun z => place fun k => w k z, continuous_place.comp (by fun_prop)⟩

theorem isWhitneyDisk_pairDisk {x y : Fin 2 → ℂ} {w : Fin 2 → C(closedBall (0 : ℂ) 1, ℂ)} :
    IsWhitneyDisk (torus (copies A)) (torus (copies B)) (place x) (place y) (pairDisk w) ↔
      ∀ k, IsWhitneyDisk A B (x k) (y k) (w k) := by
  simp only [IsWhitneyDisk, pairDisk, ContinuousMap.coe_mk, place_injective.eq_iff,
    place_mem_torus, funext_iff, forall_and]
  refine and_congr ⟨fun h k z hz => h z hz k, fun h z hz k => h k z hz⟩ (and_congr
    ⟨fun h k z hz => h z hz k, fun h z hz k => h k z hz⟩ (and_congr
    ⟨fun h k z hz hr => h z hz hr k, fun h z hz hr k => h k z hz hr⟩
    ⟨fun h k z hz hr => h z hz hr k, fun h z hz hr k => h k z hz hr⟩))

/-- Every Whitney disk is such a disk of pairs. -/
theorem exists_eq_pairDisk {x y : Fin 2 → ℂ}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ℂ ⊕ ℂ) 2)}
    (hU : IsWhitneyDisk (torus (copies A)) (torus (copies B)) (place x) (place y) U) :
    ∃ w, U = pairDisk w := by
  have hmem : ∀ z, U z ∈ range place := by
    have hc : IsClopen (U ⁻¹' range place) := isClopen_range_place.preimage U.continuous
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    have h := hc.eq_univ ⟨⟨-Complex.I, by simp⟩, x, (hU.1 _ rfl).symm⟩
    exact fun z => (h ▸ mem_univ z : z ∈ U ⁻¹' range place)
  refine ⟨fun k => ⟨fun z => coord (U z) k, (continuous_apply k).comp
    (contMDiffOn_coord.continuousOn.comp_continuous U.continuous hmem)⟩, ?_⟩
  ext1 z
  obtain ⟨p, hp⟩ := hmem z
  change U z = place fun k => coord (U z) k
  rw [← hp, coord_place]

/-- Between the real axes and the punctured circles any two Whitney disks are in one class. -/
theorem subsingleton_whitneyClass (x y : Fin 2 → ℂ) :
    Subsingleton (WhitneyClass (torus (copies line)) (torus (copies arc)) (place x) (place y)) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨⟨U, hU⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨⟨V, hV⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨w, rfl⟩ := exists_eq_pairDisk hU
  obtain ⟨w', rfl⟩ := exists_eq_pairDisk hV
  have h := fun k => homotopicWith_of_isWhitneyDisk (isWhitneyDisk_pairDisk.1 hU k)
    (isWhitneyDisk_pairDisk.1 hV k)
  let H := fun k => (h k).some
  refine Quot.sound ⟨{
    toFun := fun p => place fun k => H k p
    continuous_toFun := continuous_place.comp (continuous_pi fun k => (H k).continuous)
    map_zero_left := fun z => congrArg place (funext fun k => (H k).map_zero_left z)
    map_one_left := fun z => congrArg place (funext fun k => (H k).map_one_left z)
    prop' := fun t => ?_ }⟩
  exact (isWhitneyDisk_pairDisk (w := fun k => ⟨fun z => H k (t, z), by fun_prop⟩)).2
    fun k => (H k).prop' t

/-! ### The two points of a pair -/

/-- The charts of the two planes. -/
def charts : Fin 2 → OpenPartialHomeomorph (ℂ ⊕ ℂ) ℂ :=
  ![chartAt ℂ (Sum.inl 0), chartAt ℂ (Sum.inr 0)]

/-- The point of each plane with the given coordinate. -/
def tuple (p : Fin 2 → ℂ) : Fin 2 → ℂ ⊕ ℂ := ![Sum.inl (p 0), Sum.inr (p 1)]

theorem chartAt_inl (a : ℂ) : chartAt ℂ (Sum.inl a : ℂ ⊕ ℂ) = chartAt ℂ (Sum.inl 0) := by
  rw [ChartedSpace.sum_chartAt_inl, ChartedSpace.sum_chartAt_inl, chartAt_self_eq, chartAt_self_eq]

theorem chartAt_inr (a : ℂ) : chartAt ℂ (Sum.inr a : ℂ ⊕ ℂ) = chartAt ℂ (Sum.inr 0) := by
  rw [ChartedSpace.sum_chartAt_inr, ChartedSpace.sum_chartAt_inr, chartAt_self_eq, chartAt_self_eq]

theorem chartAt_tuple (p : Fin 2 → ℂ) (k : Fin 2) : chartAt ℂ (tuple p k) = charts k := by
  fin_cases k
  exacts [chartAt_inl _, chartAt_inr _]

theorem charts_tuple (p : Fin 2 → ℂ) (k : Fin 2) : charts k (tuple p k) = p k := by
  fin_cases k
  · exact (sum_chartAt_inl_apply (H := ℂ) (M := ℂ) (M' := ℂ)).trans rfl
  · exact (sum_chartAt_inr_apply (H := ℂ) (M := ℂ) (M' := ℂ)).trans rfl

theorem tuple_mem_source (p : Fin 2 → ℂ) (k : Fin 2) : tuple p k ∈ (charts k).source := by
  rw [← chartAt_tuple p k]
  exact mem_chart_source ℂ _

theorem charts_mem_maximalAtlas (k : Fin 2) :
    charts k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ℂ ⊕ ℂ) := by
  rw [← chartAt_tuple 0 k]
  exact IsManifold.chart_mem_maximalAtlas _

theorem tuple_injective_apply (p : Fin 2 → ℂ) : Function.Injective (tuple p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [tuple]

variable {w : Fin 2 → C(closedBall (0 : ℂ) 1, ℂ)}

/-- The values of two disks of the plane. -/
def values (w : Fin 2 → C(closedBall (0 : ℂ) 1, ℂ)) (z : ℂ) : Fin 2 → ℂ :=
  fun k => diskExtension (w k) z

theorem diskExtension_pairDisk (z : ℂ) :
    diskExtension (pairDisk w) z = mk (tuple (values w z)) := by
  have h : ∀ z' : closedBall (0 : ℂ) 1, (∀ k, diskExtension (w k) z = w k z') →
      pairDisk w z' = SymmetricProductSpace.mk (tuple (values w z)) := fun z' h => by
    rw [show values w z = fun k => w k z' from funext h]
    rfl
  rw [diskExtension]
  split_ifs with hz
  exacts [h _ fun k => dif_pos hz, h _ fun k => dif_neg hz]

end Supplements.TwoPlanes
