/-
Sets on which currents vanish.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentExtension
import Canon.Lemmas.SeibergWitten.MovingPath.SlowForm

/-!
# Currents vanish where they vanish locally

A functional on two-forms on `ℝ × Y` vanishes on a set if it vanishes near each point of this set:
we write the forms as finite sums of forms with small supports.

## Main results

* `SeibergWitten.MovingPath.PathForm.IsTest.exists_eq_sum`: test forms with small supports.
* `SeibergWitten.MovingPath.vanishesOn_of_forall`
-/

open FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {w : ℝ → Y → Fin 3 → ℝ} {T : PathForm Y →ₗ[ℝ] ℝ} {U V : Set (ℝ × Y)}

/-- A functional vanishes on smaller sets, too. -/
theorem VanishesOn.mono (h : VanishesOn w T V) (hU : U ⊆ V) : VanishesOn w T U :=
  fun θ hθ hs => h θ hθ (hs.trans hU)

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- Test forms are sums of test forms with small supports. -/
theorem PathForm.IsTest.exists_eq_sum {θ : PathForm Y} (hθ : θ.IsTest)
    {V : ℝ × Y → Set (ℝ × Y)} (hV : ∀ p ∈ θ.closedSupport, V p ∈ 𝓝 p) :
    ∃ (t : Finset (ℝ × Y)) (χ : t → ℝ → Y → ℝ), (∀ p ∈ t, p ∈ θ.closedSupport) ∧
      θ = ∑ p, PathForm.cutOff (χ p) θ ∧ ∀ p, IsSmoothFunctionFamily (χ p) ∧
        (PathForm.cutOff (χ p) θ).closedSupport ⊆ θ.closedSupport ∩ V p := by
  have hK := hθ.isCompact_closedSupport
  obtain ⟨t, htθ, ht⟩ := hK.elim_nhds_subcover (fun p => interior (V p))
    fun p hp => interior_mem_nhds.2 (hV p hp)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ).prod (𝓡 3)) hK.isClosed
    (fun p : t => interior (V p)) (fun _ => isOpen_interior)
    (ht.trans (iUnion₂_subset fun p hp => subset_iUnion_of_subset ⟨p, hp⟩ subset_rfl))
  refine ⟨t, fun p s y => χ p (s, y), htθ, ?_, fun p => ⟨(χ p).contMDiff, ?_⟩⟩
  · have h2 (s : ℝ) (y : Y) : (s, y) ∈ θ.closedSupport → ∑ p, χ p (s, y) = 1 := fun hp =>
      (finsum_eq_sum_of_fintype _).symm.trans (χ.sum_eq_one hp)
    refine Prod.ext ?_ ?_ <;> ext s y k <;> by_cases hp : (s, y) ∈ θ.closedSupport
    · simp [Prod.fst_sum, Finset.sum_apply, PathForm.cutOff, ← Finset.sum_mul, h2 s y hp,
        -Finset.univ_eq_attach]
    · simp [Prod.fst_sum, Finset.sum_apply, PathForm.cutOff,
        (PathForm.eq_zero_of_notMem_closedSupport hp).1]
    · simp [Prod.snd_sum, Finset.sum_apply, PathForm.cutOff, ← Finset.sum_mul, h2 s y hp,
        -Finset.univ_eq_attach]
    · simp [Prod.snd_sum, Finset.sum_apply, PathForm.cutOff,
        (PathForm.eq_zero_of_notMem_closedSupport hp).2]
  · have h2 : (PathForm.cutOff (fun s y => χ p (s, y)) θ).closedSupport =
        tsupport fun q : ℝ × Y => χ p q • (θ.1 q.1 q.2, θ.2 q.1 q.2) := rfl
    rw [h2]
    exact subset_inter (tsupport_smul_subset_right _ _)
      ((tsupport_smul_subset_left _ _).trans ((hχ p).trans interior_subset))

/-- **Functionals vanish where they vanish locally.** -/
theorem vanishesOn_of_forall (h : ∀ p ∈ U, ∃ V ∈ 𝓝 p, VanishesOn w T (U ∩ V)) :
    VanishesOn w T U := by
  intro θ hθ hs ⟨c, hc, h0⟩
  choose! V hV hVT using h
  obtain ⟨t, χ, ht, h1, hχ⟩ := hθ.exists_eq_sum fun p hp => hV p (hs hp)
  rw [h1, map_sum]
  exact Finset.sum_eq_zero fun p _ => hVT p (hs (ht p p.2)) _ (hθ.cutOff (hχ p).1)
    ((hχ p).2.trans (inter_subset_inter_left _ hs)) ⟨c, hc, fun s y hy => by
      simp [PathForm.cutOff, h0 s y hy]⟩

/-- A functional that vanishes on two open sets, off a set `Z`, vanishes on their union off `Z`. -/
theorem VanishesOn.union {Z : Set (ℝ × Y)} (h : VanishesOn w T (U \ Z))
    (h' : VanishesOn w T (V \ Z)) (hU : IsOpen U) (hV : IsOpen V) :
    VanishesOn w T ((U ∪ V) \ Z) :=
  vanishesOn_of_forall fun _ hp => hp.1.elim
    (fun h1 => ⟨U, hU.mem_nhds h1, h.mono fun _ hq => ⟨hq.2, hq.1.2⟩⟩)
    fun h1 => ⟨V, hV.mem_nhds h1, h'.mono fun _ hq => ⟨hq.2, hq.1.2⟩⟩

end SeibergWitten.MovingPath
