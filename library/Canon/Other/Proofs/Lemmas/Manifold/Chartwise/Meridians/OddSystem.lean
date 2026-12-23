import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.CircleClass
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.CutSystem
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.CutValues

/-!
# A cut system of slice circles has one circle of each edge, an odd multiple of its meridian

Modulo two the cores of a cut system are independent, and each is a multiple of the meridian of
its edge: so the multiples are odd and the edges of the circles are all different.

## Main results

* `Canon.GraphThickening.SliceCircles.map_eq_zpow_exponent`
* `Canon.GraphThickening.SliceCircles.exists_oddSystem`
-/

noncomputable section

open Set Function Topology
open scoped Manifold unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

namespace GraphThickening

variable {X : Type} [TopologicalSpace X] {T : GraphThickening X} {S : ClosedOrientedManifold 2}
  {p : C(S.carrier, T.shell)} {E : Finset (Fin T.edgeCount)}

namespace SliceCircles

variable (C : SliceCircles p E)

/-- The power of the meridian that a slice circle is, seen from one of its sides. -/
def exponent (c : Fin C.count) (s : Bool) : ℤ :=
  (C.exists_exponent c s).choose

/-- A side meridian's class in the shell is an end class. -/
theorem isEndClass_of_isLoopClass {e : Fin T.edgeCount × Bool} {x : T.shell}
    {z : FundamentalGroup T.shell x}
    (h : IsLoopClass z ((T.sideMeridian E e).map (setInclusion (B := T.shell) sdiff_subset))) :
    T.IsEndClass z e :=
  ⟨fun s => (meridian_side_mem_cutShell (E := (E : Set (Fin T.edgeCount))) e.2 s).1, h⟩

/-- A homomorphism of the group of the shell to a commutative group of exponent two takes on a
slice circle the power of its value on the meridian. -/
theorem map_eq_zpow_exponent {A : Type*} [CommGroup A] (hA : ∀ a : A, a * a = 1)
    [PathConnectedSpace T.shell] {x : S.carrier} (ψ : FundamentalGroup T.shell (p x) →* A)
    (c : Fin C.count) (s : Bool) {u : ℝ} {a : FundamentalGroup S.carrier x}
    (ha : IsLoopClass a (cls (bandEdge (C.isAnnularBand c) u))) {b : Bool}
    {z : FundamentalGroup T.shell (p x)} (hz : T.IsEndClass z ((C.label c).1, b)) :
    ψ (FundamentalGroup.map p x a) = ψ z ^ C.exponent c s := by
  have h := (C.exists_exponent c s).choose_spec.2 x a (ha.bandEdge_height _ _)
  obtain ⟨z', hz'⟩ := exists_isLoopClass (p x)
    ((T.sideMeridian E ((C.label c).1, s)).map (setInclusion (B := T.shell) sdiff_subset))
  rw [h.hom_eq hA (hz'.zpow (C.exponent c s)) ψ, map_zpow,
    (hz.isLoopClass_middle (layer_subset_shell subset_rfl)).hom_eq hA
      ((isEndClass_of_isLoopClass hz').isLoopClass_middle (layer_subset_shell subset_rfl)) ψ]

variable [ConnectedSpace S.carrier]

/-- In some cut system of slice circles the edges are all different and all exponents odd. -/
theorem exists_oddSystem
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (hp : ∀ x, Bijective (FundamentalGroup.map p x)) {n : ℕ} (hn : n + 1 = 2 * E.card) :
    ∃ u : Fin E.card → Fin C.count, Injective u ∧
      IsConnected (coreCompl fun k => C.band (u k)) ∧ Bijective (fun k => C.label (u k)) ∧
      ∀ k s, Odd (C.exponent (u k) s) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_shell hmodel.1)
  obtain ⟨hS, u, hu, hc⟩ := C.exists_cutSystem hmodel.1 hp (homTwoCard_le hmodel p hp)
  refine ⟨u, hu, hc, ?_⟩
  let A := Multiplicative (ZMod 2)
  have hA : ∀ a : A, a * a = 1 := by decide
  let x : S.carrier := Classical.arbitrary _
  let f : FundamentalGroup S.carrier x ≃* FundamentalGroup T.shell (p x) :=
    MulEquiv.ofBijective _ (hp x)
  choose a ha using fun k => exists_isLoopClass x (cls (bandEdge (C.isAnnularBand (u k)) 0))
  choose z hz using fun i : E => exists_isLoopClass (p x)
    ((T.sideMeridian E ((i : Fin T.edgeCount), true)).map
      (setInclusion (B := T.shell) sdiff_subset))
  have hval : ∀ (ψ : FundamentalGroup S.carrier x →* A) k s,
      ψ (a k) = ψ (f.symm (z (C.label (u k)))) ^ C.exponent (u k) s := fun ψ k s => by
    have h := C.map_eq_zpow_exponent hA (ψ.comp f.symm.toMonoidHom) (u k) s (ha k)
      (isEndClass_of_isLoopClass (hz (C.label (u k))))
    exact (congrArg ψ (f.symm_apply_apply (a k))).symm.trans h
  choose ψ hψ using fun k₀ => exists_homTwo_coreValues (e := fun k => C.band (u k))
    (fun k => C.isAnnularBand _) (fun k l h => C.disjoint (hu.ne h)) hc hS hn x k₀
  have hψ' : ∀ k₀ k, ψ k₀ (a k) = if k = k₀ then Multiplicative.ofAdd 1 else 1 := fun k₀ k =>
    hψ k₀ k (a k) (ha k)
  have hodd : ∀ k s, Odd (C.exponent (u k) s) := fun k s => by
    by_contra h
    obtain ⟨m, hm⟩ := Int.not_odd_iff_even.1 h
    have := hval (ψ k) k s
    rw [hψ', if_pos rfl, hm, zpow_add, hA] at this
    exact absurd this (by decide)
  refine ⟨(Fintype.bijective_iff_injective_and_card _).2 ⟨fun k l h => ?_, by simp⟩, hodd⟩
  by_contra hkl
  have h1 := hval (ψ k) k true
  have h2 := hval (ψ k) l true
  simp only at h
  rw [hψ', if_pos rfl, h] at h1
  rw [hψ', if_neg (Ne.symm hkl)] at h2
  obtain ⟨m, hm⟩ := hodd l true
  rw [hm, zpow_add, zpow_one, two_mul, zpow_add, hA, one_mul] at h2
  rw [← h2, one_zpow] at h1
  exact absurd h1 (by decide)

end SliceCircles

end GraphThickening

end Canon
