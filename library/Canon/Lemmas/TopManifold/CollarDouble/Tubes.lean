/-
The punctured neighbourhoods of a lifted subset of the double that carry the homology of its
complement.
-/
import Canon.Lemmas.SingularHomology.CarriedNear
import Canon.Lemmas.FoxMilnor.Ball.DoubleComplement
import Canon.Lemmas.TopManifold.CollarDouble.Slice

/-!
# Meridians of a lifted subset of the double

Let `Y` and `D` be subsets of a space `X`, and let `Σ` be the lift of `D` to the double of `X`
along `Y` with a collar: two copies of `D` joined by a cylinder on `D ∩ Y`.  In the application
`X` is a homology ball, `Y` its boundary and `D` a slice disc, so that `Σ` is a flat sphere and
`D ∩ Y` a knot in `Y`.

The homology of a complement is *carried near a point* when every punctured neighbourhood of the
point maps onto it (`SingularHomology.IsCarriedNear`); for a flat submanifold of codimension two
this says that its meridians at the point generate.  This file shows that if the homology of the
complement of `D` in `X` is carried near one point of `D`, then

* the complement of `D` in `Y` carries the homology of the complement of `D` in `X`
  (`TopManifold.CollarDouble.surjective_homology_complInclusion`);
* the first homology of the complement of `Σ` in the double is carried near every point of `Σ`
  (`TopManifold.CollarDouble.isCarriedNear_compl_lift`);
* the first homology of the complement of `D` in `Y` is carried near every point of `D ∩ Y`
  (`TopManifold.CollarDouble.isCarriedNear_compl_preimage_val`).

The proofs propagate the property along the connected set `Σ`
(`SingularHomology.isCarriedNear_of_isPreconnected`), from the top copy of `D` to the equator,
and pass from a band around the equator to the equator itself, onto which the band deforms.
-/

open Set Topology CategoryTheory AlgebraicTopology SingularHomology

namespace TopManifold

namespace CollarDouble

variable {X : Type} [TopologicalSpace X] (Y D : Set X)

section Top

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R)

/-- The inclusion of `X` as the top of the double carries the complement of `D` into the part of
the complement of the lift of `D` above a level `c < 1`. -/
theorem mapsTo_top_compl {c : ℝ} (hc : c < 1) :
    Set.MapsTo (⟨top Y, continuous_top Y⟩ : C(X, ↥(collarDouble Y))) Dᶜ (above Y c \ lift Y D) :=
  fun x hx => ⟨top_mem_above Y hc x, hx⟩

/-- **The top copy carries the homology of the upper part of the complement of the lift**: the
inclusion of the complement of `D` in `X` into the part of the complement of the lift above a
level `c` in `[-1, 1)` is surjective on homology, since that part deformation retracts onto the
top copy. -/
theorem surjective_subspaceHomologyMap_top {c : ℝ} (hc : -1 ≤ c) (hc' : c < 1) (n : ℕ) :
    Function.Surjective (subspaceHomologyMap M (⟨top Y, continuous_top Y⟩ : C(X, ↥(collarDouble Y)))
      (mapsTo_top_compl Y D hc') n) := by
  let ρ : C(↥(above Y c \ lift Y D), ↥Dᶜ) :=
    ⟨fun z => ⟨z.1.1.1, z.2.2⟩,
      Continuous.subtype_mk ((continuous_fst_val Y).comp continuous_subtype_val) _⟩
  refine surjective_homology_of_homotopic M
    (restrictPair (⟨top Y, continuous_top Y⟩ : C(X, ↥(collarDouble Y)))
      (mapsTo_top_compl Y D hc')) ρ ⟨?_⟩ n
  exact
    { toFun := fun p => ⟨⟨(p.2.1.1.1, 1 - (p.1 : ℝ) * (1 - p.2.1.1.2)),
          (slide_mem p.2.1.2 (lt_of_le_of_lt hc p.2.2.1) p.1.2.1 p.1.2.2).1⟩,
        lt_of_lt_of_le p.2.2.1
          (slide_mem p.2.1.2 (lt_of_le_of_lt hc p.2.2.1) p.1.2.1 p.1.2.2).2, p.2.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
        · exact (continuous_fst_val Y).comp (continuous_subtype_val.comp continuous_snd)
        · exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_const.sub
              ((continuous_snd_val Y).comp (continuous_subtype_val.comp continuous_snd))))
      map_zero_left := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl
        (show 1 - ((0 : unitInterval) : ℝ) * (1 - z.1.1.2) = 1 by simp)))
      map_one_left := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl
        (show 1 - ((1 : unitInterval) : ℝ) * (1 - z.1.1.2) = z.1.1.2 by simp))) }

variable {Y D M}

/-- **A carried point of `D` gives a carried point of the lift.**  If the homology of the
complement of `D` in `X` is carried near a point `x` of `X`, then the homology of the part of the
complement of the lift above a level `c` in `[-1, 1)` is carried near the point `(x, 1)` of the
double. -/
theorem isCarriedNear_top {n : ℕ} {x : X} (h : IsCarriedNear M n D Dᶜ x) {c : ℝ} (hc : -1 ≤ c)
    (hc' : c < 1) : IsCarriedNear M n (lift Y D) (above Y c \ lift Y D) (top Y x) :=
  h.map (⟨top Y, continuous_top Y⟩ : C(X, ↥(collarDouble Y)))
    ⟨univ, Filter.univ_mem, fun _ hy => hy.2⟩ (fun _ hy => hy) (mapsTo_top_compl Y D hc')
    (surjective_subspaceHomologyMap_top Y D M hc hc' n)

end Top

section Connected

variable {Y}

/-- The part of the lift of a connected set above a level `c` in `[-1, 1)` is connected: it
consists of the top copy of the set and of segments of the cylinder that end on it. -/
theorem isPreconnected_lift_inter_above {D : Set X} (hD : IsPreconnected D) {c : ℝ}
    (hc : -1 ≤ c) (hc' : c < 1) : IsPreconnected (lift Y D ∩ above Y c) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · have : lift Y (∅ : Set X) ∩ above Y c = ∅ :=
      eq_empty_of_forall_notMem fun z hz => hz.1
    rw [this]
    exact isPreconnected_empty
  have htop : IsPreconnected (top Y '' D) := hD.image _ (continuous_top Y).continuousOn
  have htopsub : top Y '' D ⊆ lift Y D ∩ above Y c := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, top_mem_above Y hc' x⟩
  refine isPreconnected_of_forall (top Y k₀) fun z hz => ?_
  obtain ⟨⟨x, s⟩, hxs⟩ := z
  have hxD : x ∈ D := hz.1
  have hcs : c < s := hz.2
  rcases hxs with h | ⟨hxY, hs⟩
  · -- a point of the top copy
    have hs1 : s = 1 := by
      rcases (abs_eq zero_le_one).1 h with h1 | h1
      · exact h1
      · have h1' : s = -1 := h1
        exact absurd hcs (by rw [h1']; exact not_lt.2 hc)
    exact ⟨top Y '' D, htopsub, mem_image_of_mem _ hk₀,
      ⟨x, hxD, Subtype.ext (Prod.ext rfl hs1.symm)⟩, htop⟩
  · -- a point of the cylinder: the segment above it ends on the top copy
    have hs' := abs_le.1 hs
    let g : ℝ → ↥(collarDouble Y) := fun τ =>
      ⟨(x, max (-1) (min τ 1)), Or.inr ⟨hxY,
        abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩⟩
    have hg : Continuous g := Continuous.subtype_mk
      (continuous_const.prodMk (continuous_const.max (continuous_id.min continuous_const))) _
    have hgval : ∀ τ ∈ Icc s 1, (g τ).1.2 = τ := fun τ hτ => by
      show max (-1) (min τ 1) = τ
      rw [min_eq_left hτ.2, max_eq_right (by linarith [hτ.1])]
    have hseg : IsPreconnected (g '' Icc s 1) := isPreconnected_Icc.image _ hg.continuousOn
    have hg1 : g 1 = top Y x := Subtype.ext (Prod.ext rfl (hgval 1 ⟨hs'.2, le_rfl⟩))
    refine ⟨top Y '' D ∪ g '' Icc s 1, union_subset htopsub ?_,
      Or.inl (mem_image_of_mem _ hk₀),
      Or.inr ⟨s, ⟨le_rfl, hs'.2⟩, Subtype.ext (Prod.ext rfl (hgval s ⟨le_rfl, hs'.2⟩))⟩, ?_⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      refine ⟨hxD, ?_⟩
      show c < (g τ).1.2
      rw [hgval τ hτ]
      exact lt_of_lt_of_le hcs hτ.1
    · exact IsPreconnected.union (top Y x) (mem_image_of_mem _ hxD) ⟨1, ⟨hs'.2, le_rfl⟩, hg1⟩
        htop hseg

end Connected

section Propagation

variable {Y D} {R : Type} [CommRing R] {M : ModuleCat.{0} R}

/-- **Every point of the upper part of the lift is carried, if one point of `D` is.**  Let `D`
be connected with flat charts for its lift, and suppose that the homology of the complement of
`D` in `X` is carried near one point of `D`.  Then the homology of the part of the complement of
the lift above a level `c` in `[-1, 1)` is carried near every point of the lift above that
level. -/
theorem isCarriedNear_above {n : ℕ} {x₀ : X} (hx₀ : x₀ ∈ D) (h : IsCarriedNear M n D Dᶜ x₀)
    (hD : IsPreconnected D) {m k : ℕ}
    (hflat : ∀ z ∈ lift Y D, HasFlatChartAt m k (lift Y D) z) {c : ℝ} (hc : -1 ≤ c)
    (hc' : c < 1) {z : ↥(collarDouble Y)} (hz : z ∈ lift Y D ∩ above Y c) :
    IsCarriedNear M n (lift Y D) (above Y c \ lift Y D) z :=
  isCarriedNear_of_isPreconnected (isPreconnected_lift_inter_above hD hc hc') (isOpen_above Y c)
    subset_rfl (fun z hz => hflat z hz.1) ⟨hx₀, top_mem_above Y hc' x₀⟩
    (isCarriedNear_top h hc hc') hz

/-- **The complement of `D` in `Y` carries the homology of the complement of `D` in `X`.**  Let
`D` be connected, meeting `Y`, with flat charts for its lift, and suppose that the homology of
the complement of `D` in `X` is carried near one point of `D`.  Then the inclusion of the
complement of `D` in `Y` into the complement of `D` in `X` is surjective on homology: the
homology is carried near an equator point of the lift, hence by the band around the equator,
which deforms onto the equator. -/
theorem surjective_homology_complInclusion {n : ℕ} {x₀ : X} (hx₀ : x₀ ∈ D)
    (h : IsCarriedNear M n D Dᶜ x₀) (hD : IsPreconnected D) {m k : ℕ}
    (hflat : ∀ z ∈ lift Y D, HasFlatChartAt m k (lift Y D) z) {y : ↥Y} (hy : (y : X) ∈ D) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map
      (TopCat.ofHom (complInclusion Y D))).hom := by
  have hc : (-1 : ℝ) ≤ -(1 / 2) := by norm_num
  have hc' : (-(1 / 2) : ℝ) < 1 := by norm_num
  have ha0 : (-(1 / 2) : ℝ) < 0 := by norm_num
  have hb0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (1 / 2 : ℝ) ≤ 1 := by norm_num
  -- the band over the complement of `D` in `Y` carries the homology of the upper part
  have hT : thicken Y (Subtype.val ⁻¹' D : Set ↥Y)ᶜ (-(1 / 2)) (1 / 2) ⊆
      above Y (-(1 / 2)) \ lift Y D :=
    fun z hz => ⟨hz.1, thicken_subset_compl_lift (Y := Y) subset_rfl _ _ hz⟩
  have h1 : Function.Surjective (subspaceHomologyIncl M hT n) :=
    isCarriedNear_above hx₀ h hD hflat hc hc' (z := equator Y y) ⟨hy, ha0⟩
      (thicken Y (Subtype.val ⁻¹' D : Set ↥Y)ᶜ (-(1 / 2)) (1 / 2))
      ⟨thicken Y univ (-(1 / 2)) (1 / 2),
        thicken_mem_nhds (Y := Y) hc ha0 hb0 hb Filter.univ_mem,
        fun z hz => ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.2⟩⟩ hT
  -- the upper part retracts onto the top copy
  let ρ : C(↥(above Y (-(1 / 2)) \ lift Y D), ↥Dᶜ) :=
    ⟨fun z => ⟨z.1.1.1, z.2.2⟩,
      Continuous.subtype_mk ((continuous_fst_val Y).comp continuous_subtype_val) _⟩
  have hρ : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map
      (TopCat.ofHom ρ)).hom := by
    have e : (ρ.comp (restrictPair (⟨top Y, continuous_top Y⟩ : C(X, ↥(collarDouble Y)))
        (mapsTo_top_compl Y D hc'))).Homotopic (ContinuousMap.id ↥Dᶜ) :=
      ContinuousMap.Homotopic.refl _
    exact surjective_homology_of_homotopic M ρ _ e n
  have e : TopCat.ofHom (complInclusion Y D) =
      TopCat.ofHom (equatorThicken Y (Subtype.val ⁻¹' D : Set ↥Y)ᶜ ha0 hb0) ≫
        subspaceInclusion hT ≫ TopCat.ofHom ρ := rfl
  rw [e]
  exact surjective_homology_comp M _ _ n
    (surjective_homology_equator_thicken Y M _ ha0 hb0 n)
    (surjective_homology_comp M _ _ n h1 hρ)

end Propagation

section Lift

variable {Y D} [PathConnectedSpace ↥Dᶜ] [PathConnectedSpace ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ]
  (hD : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of ↥Dᶜ) ≃+ ℤ))
  (hC : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) ≃+ ℤ))
  (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (complInclusion Y D))).hom)

include hD hC hsurj

/-- **The meridians of the lift generate the first homology of its complement.**  Suppose that
the complements of `D` in `X` and in `Y` are path connected with infinite cyclic first integral
homology, the second carrying the first homology of the first, that the lift of `D` to the
double is connected with flat charts, and that the first integral homology of the complement of
`D` in `X` is carried near one point of `D`.  Then the first integral homology of the complement
of the lift is carried near every point of the lift. -/
theorem isCarriedNear_compl_lift {x₀ : X} (hx₀ : x₀ ∈ D)
    (h : IsCarriedNear (ModuleCat.of ℤ ℤ) 1 D Dᶜ x₀) (hconn : IsPreconnected (lift Y D))
    {m k : ℕ} (hflat : ∀ z ∈ lift Y D, HasFlatChartAt m k (lift Y D) z)
    {z : ↥(collarDouble Y)} (hz : z ∈ lift Y D) :
    IsCarriedNear (ModuleCat.of ℤ ℤ) 1 (lift Y D) (lift Y D)ᶜ z := by
  have htop : IsCarriedNear (ModuleCat.of ℤ ℤ) 1 (lift Y D) (lift Y D)ᶜ (top Y x₀) := by
    rintro A ⟨N, hN, hNA⟩ hA
    have hV : Dᶜ ∩ top Y ⁻¹' A ⊆ Dᶜ := inter_subset_left
    exact surjective_homology_of_top_mem Y D hD hC hsurj hV
      (h (Dᶜ ∩ top Y ⁻¹' A) ⟨top Y ⁻¹' N, (continuous_top Y).continuousAt hN,
        fun x hx => ⟨hx.2, hNA ⟨hx.1, hx.2⟩⟩⟩ hV) hA fun x hx => hx.2
  have hconn' : IsPreconnected (lift Y D ∩ univ) := by rwa [inter_univ]
  exact isCarriedNear_of_isPreconnected hconn' isOpen_univ (fun z hz => hz.2)
    (fun z hz => hflat z hz.1) (z₀ := top Y x₀) ⟨hx₀, mem_univ _⟩ htop ⟨hz, mem_univ _⟩

/-- **The meridians of `D ∩ Y` in `Y` generate the first homology of its complement in `Y`.**
Under the hypotheses of `TopManifold.CollarDouble.isCarriedNear_compl_lift`, the first integral
homology of the complement of `D` in `Y` is carried near every point of `Y` on `D`: a punctured
neighbourhood of the point in `Y`, thickened in the band around the equator, carries the first
homology of the complement of the lift and deforms onto its slice at the equator, and the
equator carries the first homology of the complement of the lift faithfully. -/
theorem isCarriedNear_compl_preimage_val {x₀ : X} (hx₀ : x₀ ∈ D)
    (h : IsCarriedNear (ModuleCat.of ℤ ℤ) 1 D Dᶜ x₀) (hconn : IsPreconnected (lift Y D))
    {m k : ℕ} (hflat : ∀ z ∈ lift Y D, HasFlatChartAt m k (lift Y D) z)
    {y : ↥Y} (hy : y ∈ (Subtype.val ⁻¹' D : Set ↥Y)) :
    IsCarriedNear (ModuleCat.of ℤ ℤ) 1 (Subtype.val ⁻¹' D : Set ↥Y)
      (Subtype.val ⁻¹' D : Set ↥Y)ᶜ y := by
  have hc : (-1 : ℝ) ≤ -(1 / 2) := by norm_num
  have ha0 : (-(1 / 2) : ℝ) < 0 := by norm_num
  have hb0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rintro A ⟨N, hN, hNA⟩ hA
  have hT : thicken Y A (-(1 / 2)) (1 / 2) ⊆ (lift Y D)ᶜ :=
    thicken_subset_compl_lift (Y := Y) hA _ _
  have h1 : Function.Surjective (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hT 1) :=
    isCarriedNear_compl_lift hD hC hsurj hx₀ h hconn hflat (z := equator Y y) hy
      (thicken Y A (-(1 / 2)) (1 / 2))
      ⟨thicken Y N (-(1 / 2)) (1 / 2), thicken_mem_nhds (Y := Y) hc ha0 hb0 hb hN,
        fun z hz => ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hNA ⟨hz.1.2.2.2, hz.2⟩⟩⟩ hT
  rw [subspaceHomologyIncl_eq]
  exact surjective_homology_of_comp_eq (ModuleCat.of ℤ ℤ) (subspaceInclusion hA)
    (TopCat.ofHom (equatorThicken Y A ha0 hb0)) (subspaceInclusion hT)
    (TopCat.ofHom (⟨equatorCompl Y D, continuous_equatorCompl Y D⟩ :
      C(↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ, ↥(lift Y D)ᶜ))) rfl 1
    (surjective_homology_equator_thicken Y (ModuleCat.of ℤ ℤ) A ha0 hb0 1) h1
    (bijective_homology_equatorCompl Y D hD hC hsurj).1

end Lift

end CollarDouble

end TopManifold
