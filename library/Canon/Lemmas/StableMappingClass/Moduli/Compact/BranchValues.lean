/-
Branch values of covers of bounded degree along an ultrafilter of smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.ClusterBody
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Branch values along an ultrafilter

Along an ultrafilter of smooth stable curves of genus `g` with `n` marked points there are
covers of the plane of one degree, and one number of points of the plane, moving with the curve,
off which they are coverings and among which the values at the marks have fixed labels.

## Main results

* `StableMappingClass.Moduli.exists_branch_values`.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {f : X → ℂ}

/-- A function whose increment has finite order is not locally constant. -/
theorem not_eventually_eq_of_order_ne_top {x : X}
    (h : RiemannSurface.order (fun y => f y - f x) x ≠ ⊤) : ¬∀ᶠ y in 𝓝 x, f y = f x := by
  intro hc
  refine h (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds ?_))
  have hs := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
  rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hs
  filter_upwards [hs.eventually hc] with w hw
  exact sub_eq_zero.2 hw

/-- **Branch values along an ultrafilter.**  An ultrafilter of smooth stable curves is one on the
smooth curves, with covers `f` of one degree `d` with simple poles at `P`, and `m` moving points
`z` off which they are coverings with `d` sheets, such that the value at the mark `i` is the
point `lab i`. -/
theorem exists_branch_values {g n : ℕ} (l : Ultrafilter (StableNodalCurve g n))
    (hl : ∀ᶠ D : StableNodalCurve g n in l, D.nodes = 0) :
    ∃ (l' : Ultrafilter {D : StableNodalCurve g n // D.nodes = 0}),
      l'.map Subtype.val = l ∧
      ∃ (d m : ℕ) (lab : Fin n → Fin m) (z : Fin m → {D : StableNodalCurve g n // D.nodes = 0} → ℂ)
        (f : ∀ a : {D : StableNodalCurve g n // D.nodes = 0}, a.1.carrier → ℂ)
        (P : ∀ a : {D : StableNodalCurve g n // D.nodes = 0}, Finset a.1.carrier),
        1 < m ∧ (Pairwise fun i j => ∀ᶠ a in l', z i a ≠ z j a) ∧
        IsBranchedFamily Subtype.val f P z d ∧
        ∀ᶠ a in l', ∀ i, f a (a.1.mark i) = z (lab i) a := by
  classical
  choose P Q f hf hP hmark hQP hcrit hreg hQ using fun a : {D : StableNodalCurve g n // D.nodes = 0}
    => exists_bounded_cover a.1 a.2
  set d := 2 * g + n + 3
  set m := 2 * d + 2 * g + n + 2 with hm
  -- `m` points holding all values at critical points and at marks
  have hval : ∀ a, ∃ S : Finset ℂ,
      (Q a).image (f a) ∪ Finset.univ.image (fun i => f a (a.1.mark i)) ⊆ S ∧ S.card = m := by
    refine fun a => Infinite.exists_superset_card_eq _ m ?_
    refine (Finset.card_union_le _ _).trans (le_trans (add_le_add Finset.card_image_le
      Finset.card_image_le) ?_)
    have h := hQ a
    rw [hP a] at h
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  choose S hS hScard using hval
  let e : ∀ a, Fin m ≃ S a := fun a => (Finset.equivFinOfCardEq (hScard a)).symm
  let z : Fin m → {D : StableNodalCurve g n // D.nodes = 0} → ℂ := fun i a => e a i
  have hz : ∀ a, ∀ w ∈ S a, ∃ i, z i a = w := fun a w hw =>
    ⟨(e a).symm ⟨w, hw⟩, by simp [z]⟩
  choose L hL using fun a i => hz a (f a (a.1.mark i)) (hS a (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)))
  have hrange : range (Subtype.val : {D : StableNodalCurve g n // D.nodes = 0} → _) ∈ l := by
    rwa [Subtype.range_coe_subtype]
  set l' := Ultrafilter.comap l Subtype.val_injective hrange
  have hl' : l'.map Subtype.val = l := Ultrafilter.coe_injective (by
    rw [Ultrafilter.coe_map, Ultrafilter.coe_comap]
    exact map_comap_of_mem hrange)
  obtain ⟨lab, hlab⟩ : ∃ lab, ∀ᶠ a in l', L a = lab := by
    obtain ⟨lab, hlab⟩ := Ultrafilter.eq_pure_of_finite (l'.map L)
    refine ⟨lab, Ultrafilter.mem_map.1 (show {x | x = lab} ∈ l'.map L from ?_)⟩
    rw [hlab]
    exact Ultrafilter.mem_pure.2 rfl
  have hneg : ∀ a, ∀ p ∈ P a, RiemannSurface.order (f a) p < 0 := fun a p hp => by
    rw [(hf a).order_pole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hsub : ∀ a, f a '' (Q a : Set _) ⊆ range fun i => z i a := by
    rintro a _ ⟨x, hx, rfl⟩
    exact hz a _ (hS a (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
  have hcov := fun a => @isCoveringMapOn_of_simple_poles _ _ _ _ (f a) a.1.compactSpace (P a) (Q a)
    (hf a).mdifferentiableAt (hf a).order_pole (hreg a) (offFinset (P a)) rfl
  refine ⟨l', hl', d, m, lab, z, f, P, by omega,
    fun i j hij => Eventually.of_forall fun a h => hij ((e a).injective (Subtype.ext h)), ?_, ?_⟩
  · exact
      { nodes_eq := fun a => a.2
        nonempty := fun a => Finset.card_pos.1 (by rw [hP a]; omega)
        pos := by omega
        mdifferentiableAt := fun a => (hf a).mdifferentiableAt
        order_neg := hneg
        not_const := fun a x hx => not_eventually_eq_of_order_ne_top
          (ne_top_of_le_ne_top WithTop.coe_ne_top ((hf a).order_le x hx))
        regular := fun a x hx hxz => isLocalDiffeomorphAt_of_order_sub_eq_one
          (eventually_of_mem ((P a).finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
            fun y hy => (hf a).mdifferentiableAt y hy)
          (hreg a x hx fun h => hxz (hsub a (mem_image_of_mem _ h)))
        covering := fun a => (hcov a).2.1.mono (compl_subset_compl.2 (hsub a))
        card := fun a w hw => ((hcov a).2.2 w fun h => hw (hsub a h)).trans (by rw [hP a])
        mark_notMem := fun a i => (hmark a i).1 }
  · filter_upwards [hlab] with a ha i
    rw [← ha, hL]

end StableMappingClass.Moduli
