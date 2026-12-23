/-
Charts of the lifted cusp components of a level of a tower.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.CuspChart
import Canon.Lemmas.Covering.ProdMap
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape
import Mathlib.Analysis.Convex.Contractible

/-!
# Charts of lifted cusp components

A lifted component of the cusp part of a level that a nontrivial homeomorphism over the base keeps
lies over a torus or over an annulus, as the lifts of a disc are discs that none keeps.  So it is a
plane on which what keeps it acts by all integral translations, or a strip between two lines, where
it meets the sides and the rest of the boundary, on which it acts by integral translations along
them.

## Main results

* `Manifold3.Hyperbolisation.IsTowerShape.exists_annulus_chart`: the strip over an annulus.
* `Manifold3.Hyperbolisation.IsTowerShape.exists_cusp_chart`: the plane or the strip.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology TopManifold Canon
open scoped Pointwise Real

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A C L P : Set E}

private theorem exp_eq_iff {a b : ℝ} :
    Circle.exp (2 * π * a) = Circle.exp (2 * π * b) ↔ ∃ n : ℤ, b = a + n := by
  rw [Circle.exp_eq_exp]
  exact ⟨fun ⟨n, h⟩ => ⟨-n, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linarith)⟩,
    fun ⟨n, h⟩ => ⟨-n, by rw [h]; push_cast; ring⟩⟩

private theorem isCoveringMap_expTurn : IsCoveringMap fun a : ℝ => Circle.exp (2 * π * a) :=
  Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ (2 * π) Real.two_pi_pos.ne')

omit [NormedSpace ℝ E] in
/-- A component of the cusp part is one of its preimage in the level. -/
theorem exists_component_homeomorph (hA : C ⊆ A) {a : A} (ha : (a : E) ∈ C) :
    connectedComponentIn (Subtype.val ⁻¹' C) a = Subtype.val ⁻¹' connectedComponentIn C (a : E) ∧
      ∃ eT : connectedComponentIn C (a : E) ≃ₜ
          (Subtype.val ⁻¹' connectedComponentIn C (a : E) : Set A),
        ∀ z, ((eT z : A) : E) = z := by
  have hZA : connectedComponentIn C (a : E) ⊆ A := (connectedComponentIn_subset _ _).trans hA
  refine ⟨?_,
    { toFun := fun z => ⟨⟨z, hZA z.2⟩, z.2⟩
      invFun := fun b => ⟨b.1.1, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩
  refine Subset.antisymm (fun b hb => ?_) ?_
  · exact (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
      ).subset_connectedComponentIn
        ⟨a, mem_connectedComponentIn (F := Subtype.val ⁻¹' C) ha, rfl⟩
        (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨b, hb, rfl⟩
  · refine IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn ha)
      (preimage_mono (connectedComponentIn_subset _ _))
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hZA]
    exact isPreconnected_connectedComponentIn

private theorem simplyConnectedSpace_band {I : Set ℝ} (hI : Convex ℝ I) (hne : I.Nonempty) :
    SimplyConnectedSpace ↥((univ : Set ℝ) ×ˢ I) ∧
      LocallyPathConnectedSpace ↥((univ : Set ℝ) ×ˢ I) := by
  have hc : Convex ℝ ((univ : Set ℝ) ×ˢ I) := convex_univ.prod hI
  have := hc.contractibleSpace (univ_nonempty.prod hne)
  exact ⟨inferInstance, hc.locallyPathConnectedSpace⟩

/-- **The strip over an annulus**: what keeps it translates it along itself, by all integers, and
it lies over the annulus by turning the first coordinate round. -/
theorem IsTowerShape.exists_annulus_chart (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
    {W : Type} [TopologicalSpace W] {p : W → A} (hp : IsUniversalCover p) {w : W}
    (hw : (p w : E) ∈ C) (e : Circle × Icc (-1 : ℝ) 1 ≃ₜ connectedComponentIn C (p w : E)) :
    ∃ (ψ : ↥((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ≃ₜ
          connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w)
      (τ : MulAction.stabilizer (deckTransformations p)
        (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w) → ℤ × ℤ),
      Injective τ ∧ (∀ a b, τ (a * b) = τ a + τ b) ∧ (∀ c, (τ c).2 = 0) ∧
      (∀ n : ℤ, ∃ c, τ c = (n, 0)) ∧
      (∀ c, ∀ x y : ↥((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1),
        (y : ℝ × ℝ) = x + (((τ c).1 : ℝ), ((τ c).2 : ℝ)) → (ψ y : W) = c.1 • (ψ x : W)) ∧
      ∀ x, (p (ψ x) : E) = e (Circle.exp (2 * π * x.1.1), ⟨x.1.2, x.2.2⟩) := by
  have := h.isManifold.locallyPathConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  obtain ⟨hT, eT, heT⟩ := exists_component_homeomorph (h.cusp_subset.trans (setBoundary_subset A)) hw
  let T : Set A := Subtype.val ⁻¹' connectedComponentIn C (p w : E)
  obtain ⟨_, _⟩ := simplyConnectedSpace_band (convex_Icc (-1 : ℝ) 1) (nonempty_Icc.2 (by norm_num))
  let r : ↥((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) → T := fun x =>
    eT (e (Circle.exp (2 * π * x.1.1), ⟨x.1.2, x.2.2⟩))
  let j : ↥((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ≃ₜ ℝ × Icc (-1 : ℝ) 1 :=
    (Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ ℝ).prodCongr (Homeomorph.refl _))
  have hr : IsCoveringMap r := (((isCoveringMap_expTurn.prodMap IsCoveringMap.id
    ).homeomorph_comp (e.trans eT)).comp_homeomorph j :)
  have hsurj : Surjective r := fun a => by
    obtain ⟨⟨u, v⟩, huv⟩ := (e.trans eT).surjective a
    exact ⟨⟨(Complex.arg u / (2 * π), v.1), mem_univ _, v.2⟩, by
      simp only [r, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
      exact huv⟩
  obtain ⟨ψ, τ, hψ, hinj, hadd, hτ, hsurjτ, hequiv⟩ := hp.exists_periodic_chart hs.injective
    hw hT hr hsurj (AddMonoidHom.snd ℤ ℤ).ker (fun n hn x hx => ⟨mem_univ _, by
      have h0 : n.2 = 0 := AddMonoidHom.mem_ker.1 hn
      simpa [h0] using hx.2⟩) fun x y => by
      simp only [r, eT.injective.eq_iff, e.injective.eq_iff, Prod.ext_iff, exp_eq_iff,
        Subtype.ext_iff, AddMonoidHom.mem_ker, AddMonoidHom.coe_snd, Prod.fst_add, Prod.snd_add,
        Prod.exists]
      exact ⟨fun ⟨⟨a, ha⟩, hb⟩ => ⟨a, 0, rfl, ha, by simp [hb]⟩,
        fun ⟨a, b, hb0, ha, hb⟩ => ⟨⟨a, ha⟩, by subst hb0; simp [hb]⟩⟩
  exact ⟨ψ, τ, hinj, hadd, fun c => AddMonoidHom.mem_ker.1 (hτ c),
    fun n => hsurjτ (n, 0) (AddMonoidHom.mem_ker.2 rfl), hequiv,
    fun x => by rw [hψ x]; exact heT _⟩

/-- **The chart of a kept lifted cusp component**: a plane with all integral translations, or a
strip with integral translations along it, whose edges are what it has of the sides and of the
closure of the boundary outside the cusp part. -/
theorem IsTowerShape.exists_cusp_chart (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
    {W : Type} [TopologicalSpace W] {p : W → A} (hp : IsUniversalCover p)
    {g : deckTransformations p} (hg : g ≠ 1) {w : W} (hw : (p w : E) ∈ C)
    (hQ : g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w =
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w) :
    ∃ I : Set ℝ, (I = univ ∨ I = Icc (-1) 1) ∧
      ∃ (ψ : ↥((univ : Set ℝ) ×ˢ I) ≃ₜ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w)
        (τ : MulAction.stabilizer (deckTransformations p)
          (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w) → ℤ × ℤ),
        Injective τ ∧ (∀ a b, τ (a * b) = τ a + τ b) ∧ (I = univ → Surjective τ) ∧
        (I ≠ univ → ∀ c, (τ c).2 = 0) ∧
        (∀ c, ∀ x y : ↥((univ : Set ℝ) ×ˢ I), (y : ℝ × ℝ) = x + (((τ c).1 : ℝ), ((τ c).2 : ℝ)) →
          (ψ y : W) = c.1 • (ψ x : W)) ∧
        ∀ x, ((p (ψ x) : E) ∈ L ↔ x.1.2 ∈ frontier I) ∧
          ((p (ψ x) : E) ∈ outerBoundary A C ↔ x.1.2 ∈ frontier I) := by
  have := h.isManifold.locallyPathConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  set Z := connectedComponentIn C (p w : E)
  obtain ⟨hT, eT, heT⟩ :=
    exists_component_homeomorph (h.cusp_subset.trans (setBoundary_subset A)) hw
  let T : Set A := Subtype.val ⁻¹' Z
  rcases hs.cusp_cases _ hw with ⟨hdis, ⟨e⟩⟩ | ⟨e, he⟩ | ⟨e, -⟩
  · -- a torus: all translations
    obtain ⟨_, _⟩ := simplyConnectedSpace_band (I := univ) convex_univ univ_nonempty
    let r : ↥((univ : Set ℝ) ×ˢ (univ : Set ℝ)) → T := fun x =>
      eT (e (Circle.exp (2 * π * x.1.1), Circle.exp (2 * π * x.1.2)))
    have hr : IsCoveringMap r := (((isCoveringMap_expTurn.prodMap isCoveringMap_expTurn
      ).homeomorph_comp (e.trans eT)).comp_homeomorph ((Homeomorph.setCongr univ_prod_univ).trans
        (Homeomorph.Set.univ (ℝ × ℝ))) :)
    have hsurj : Surjective r := fun a => by
      obtain ⟨⟨u, v⟩, huv⟩ := (e.trans eT).surjective a
      exact ⟨⟨(Complex.arg u / (2 * π), Complex.arg v / (2 * π)), mem_univ _, mem_univ _⟩, by
        simp only [r, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
        exact huv⟩
    obtain ⟨ψ, τ, hψ, hinjτ, hadd, -, hsurjτ, hequiv⟩ := hp.exists_periodic_chart hs.injective
      hw hT hr hsurj ⊤ (fun n _ x _ => ⟨mem_univ _, mem_univ _⟩) fun x y => by
        simp only [r, eT.injective.eq_iff, e.injective.eq_iff, Prod.ext_iff, exp_eq_iff, AddSubgroup.mem_top,
          true_and, Prod.fst_add, Prod.snd_add, Prod.exists]
        exact ⟨fun ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha, hb⟩,
          fun ⟨a, b, ha, hb⟩ => ⟨⟨a, ha⟩, b, hb⟩⟩
    refine ⟨univ, .inl rfl, ψ, τ, hinjτ, hadd, fun _ n => hsurjτ n trivial,
      fun hne => absurd rfl hne, hequiv, fun x => ?_⟩
    have hx : (p (ψ x) : E) ∈ Z := by rw [hψ]; exact (r x).2
    simp only [frontier_univ, mem_empty_iff_false, iff_false]
    exact ⟨fun hL => disjoint_left.1 hdis hx (.inl hL),
      fun hO => disjoint_left.1 hdis hx (.inr hO)⟩
  · -- an annulus: translations along it
    obtain ⟨ψ, τ, hinjτ, hadd, hτ, -, hequiv, hψ⟩ := hs.exists_annulus_chart h hp hw e
    refine ⟨Icc (-1) 1, .inr rfl, ψ, τ, hinjτ, hadd,
      fun hI => absurd (hI.ge (mem_univ (2 : ℝ))) (by norm_num),
      fun _ c => hτ c, hequiv, fun x => ?_⟩
    have hfr : x.1.2 ∈ frontier (Icc (-1 : ℝ) 1) ↔ |x.1.2| = 1 := by
      rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1), abs_eq zero_le_one, mem_insert_iff,
        mem_singleton_iff, or_comm]
    rw [hψ, hfr]
    exact he _
  · -- a rectangle is kept by nothing
    have := (convex_Icc (-1 : ℝ) 1).contractibleSpace (nonempty_Icc.2 (by norm_num))
    have := (convex_Icc (-1 : ℝ) 1).locallyPathConnectedSpace
    exact absurd (hp.eq_one_of_injective_chart hs.injective hw hT
      (IsCoveringMap.id.homeomorph_comp (e.trans eT)) (e.trans eT).surjective
      (e.trans eT).injective hQ) hg

end Manifold3.Hyperbolisation

end
