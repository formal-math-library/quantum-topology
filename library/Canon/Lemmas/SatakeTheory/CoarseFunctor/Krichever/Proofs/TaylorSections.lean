import Canon.Lemmas.CategoryTheory.Triangulated.TensorCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RestrictedSections

/-!
# Sections over infinitesimal neighbourhoods of a point

Let `P` be a complex of quasi-coherent sheaves whose fibre at a point is the coproduct of copies of
the ground field along vectors `δ j`.  On spaces that map to the point its sections are finite sums
of multiples of the `δ j`, so they are determined by their images under maps `v f` that send `δ j`
to the `j`-th coefficient of a power series.

## Main results

* `SatakeTheory.CoarseFunctor.eq_of_comp_pull_eq`: sections with the same images are equal.
* `SatakeTheory.CoarseFunctor.exists_taylorSection`: sections as sums of powers times the `δ j`.
-/

universe u

open CategoryTheory Limits Opposite DerivedGeometry DerivedGeometry.Prestack InfinityCat Simplicial
  SSet

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {P L : StableHomotopy (isStableCategory_qcoh Z)} {z : point k ⟶ Z}
  {δ : ℕ → (unitObject (point k) ⟶ (hoPull z).obj P)}
  (hδ : ∀ Q, Function.Bijective fun (g : (hoPull z).obj P ⟶ Q) j => δ j ≫ g)

include hδ

/-- Sections of a pullback from the point are determined by finitely many coordinates at a time. -/
theorem eq_of_comp_pull_eq {e : unitObject (point k) ⟶ (hoPull z).obj L} [IsIso e] {V : Prestack k}
    {v₀ : (dgPoints V : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v₀)
    {a b : unitObject V ⟶ (hoPull (toPoint V ≫ z)).obj P}
    (h : ∀ n i : ℕ, ∃ v : P ⟶ L, (∀ j < n, δ j ≫ (hoPull z).map v = if j = i then e else 0) ∧
      a ≫ (hoPull (toPoint V ≫ z)).map v = b ≫ (hoPull (toPoint V ≫ z)).map v) : a = b := by
  let T := hoPull (toPoint V)
  have : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) T :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _)
      (preservesSmallColimits_underlyingPullback_field _) _
  let i := hoPullComp (rfl : toPoint V ≫ z = toPoint V ≫ z)
  have hδ' (Q) : Function.Bijective fun (g : (hoPull z).obj P ⟶ Q) (j : ULift.{u} ℕ) =>
      δ j.down ≫ g :=
    (Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl _)).bijective.comp (hδ Q)
  have h1 : (a - b) ≫ i.inv.app P = 0 := by
    refine Triangulated.eq_zero_of_finite_coordinates (T := T) (factorsFiniteSums_unitObject hv).2
      hδ' fun F j hj => ?_
    obtain ⟨n, hn⟩ : ∃ n, ∀ l ∈ F, l.down < n :=
      ⟨F.sup ULift.down + 1, fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := ULift.down) hl)⟩
    obtain ⟨v, hv, hab⟩ := h n j.down
    refine ⟨_, (hoPull z).map v, fun l hl hlj => ?_, ?_, ?_⟩
    · rw [hv _ (hn l hl), if_neg fun h => hlj (ULift.down_injective h)]
    · rw [hv _ (hn j hj), if_pos rfl]
      infer_instance
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (i.inv.naturality v).symm).trans ?_)
      rw [← Category.assoc, Preadditive.sub_comp, hab, sub_self, zero_comp]
  rwa [Preadditive.IsIso.comp_right_eq_zero, sub_eq_zero] at h1

/-- **The Taylor expansion of a section** `a` over `U` whose images are functions `κ f` times a
generator: up to an invertible function on `U` it is the sum of the `τ ^ j • δ j` on all spaces over
the point where the `κ f` are the values at `τ` of the power series. -/
theorem exists_taylorSection {R : Type*} {v : R → (P ⟶ L)} {o : R} {θ : unitObject Z ⟶ L}
    [IsIso (pullSection z θ)] {σ : R → PowerSeries k}
    (hδv : ∀ f j, δ j ≫ (hoPull z).map (v f) = (σ f).coeff j • δ 0 ≫ (hoPull z).map (v o))
    (h0 : δ 0 ≫ (hoPull z).map (v o) ≠ 0)
    (hσ : ∀ n i, ∃ f, ∀ j < n, (σ f).coeff j = if j = i then 1 else 0) {U : Prestack k} {d : U ⟶ Z}
    [IsIso (pullSection d θ)] {a : unitObject U ⟶ (hoPull d).obj P} {κ : R → End (unitObject U)}
    {u : unitObject U ⟶ (hoPull d).obj L} [IsIso u]
    (hκ : ∀ f, a ≫ (hoPull d).map (v f) = κ f ≫ u) :
    ∃ γ : unitObject U ⟶ unitObject U, IsIso γ ∧ ∀ {V : Prestack k}
      {v₀ : (dgPoints V : SSet.{u + 1}) _⦋0⦌} (_ : IsStronglyInitial v₀) {g : V ⟶ U}
      (hg : g ≫ d = toPoint V ≫ z) (τ : End (unitObject V)) (N : ℕ),
      (∀ f, pullFunction g (κ f) = ∑ j ∈ Finset.range N, (σ f).coeff j • τ ^ j) →
        restrictSection hg (γ ≫ a) =
          ∑ j ∈ Finset.range N, (τ ^ j) ≫ restrictSection (g := toPoint V) rfl (δ j) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_unitObject
    ((δ 0 ≫ (hoPull z).map (v o)) ≫ inv (pullSection z θ))
  have hc' : δ 0 ≫ (hoPull z).map (v o) = c • pullSection z θ := by
    rw [IsIso.comp_inv_eq] at hc
    rw [hc, Linear.smul_comp, Category.id_comp]
  have hc0 : c ≠ 0 := fun h => h0 (by rw [hc', h, zero_smul])
  have hi {X : Prestack k} {K : StableHomotopy (isStableCategory_qcoh X)} {s : unitObject X ⟶ K}
      (hs : IsIso s) : IsIso (c • s) :=
    ⟨c⁻¹ • inv s, by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc0],
      by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc0]⟩
  have := hi (s := pullSection z θ) inferInstance
  have := hi (s := pullSection d θ) inferInstance
  refine ⟨(c • pullSection d θ) ≫ inv u, inferInstance,
    fun {V v₀} hv g hg τ N h => ?_⟩
  refine eq_of_comp_pull_eq hδ (e := c • pullSection z θ) hv fun n i => ?_
  obtain ⟨f, hf⟩ := hσ n i
  refine ⟨v f, fun j hj => ?_, ?_⟩
  · rw [hδv, hf j hj, hc', ite_smul, one_smul, zero_smul]
  · have h1 : (((c • pullSection d θ) ≫ inv u) ≫ a) ≫ (hoPull d).map (v f) =
        κ f ≫ (c • pullSection d θ) := by
      rw [Category.assoc, hκ, ← Category.assoc, comp_comm_unitObject _ (κ f), Category.assoc,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← restrictSection_comp, h1, restrictSection_function_comp, h, restrictSection_smul,
      restrictSection_pullSection]
    refine (Preadditive.sum_comp _ _ _).trans
      ((Finset.sum_congr rfl fun j _ => ?_).trans (Preadditive.sum_comp _ _ _).symm)
    rw [Category.assoc, ← restrictSection_comp, hδv, hc', restrictSection_smul,
      restrictSection_smul, restrictSection_pullSection, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, Linear.comp_smul]

end SatakeTheory.CoarseFunctor

end
