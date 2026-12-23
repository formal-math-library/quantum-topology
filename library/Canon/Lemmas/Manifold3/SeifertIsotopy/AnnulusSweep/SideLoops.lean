/-
Loops of a level that are null on one of its sides.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Setting
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow
import Canon.Lemmas.Surface.StandardGroup

/-!
# Null loops on the sides of a level of genus two

The group of a surface of genus two is not free of rank two, so some loop of a level with such
sides is null above and not in the level. The sides of a height are those of its negative. The
rim of an essential disc below a level, off a set on the level, gives such a loop on a slightly
higher level, null below it off the set.

## Main results

* `Manifold3.SeifertIsotopy.GenusTwoSides.exists_null_hi`
* `Manifold3.SeifertIsotopy.GenusTwoSides.neg`
* `Manifold3.SeifertIsotopy.exists_null_below_higher`

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Function Topology Surface FundamentalGroup

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The group of a closed surface of genus two is not free of rank two. -/
theorem isEmpty_mulEquiv_freeGroup_two {S : Type*} [TopologicalSpace S] (hS : IsOfType S 2 0 0)
    (x : S) : IsEmpty (FundamentalGroup S x ≃* FreeGroup (Fin 2)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨f⟩ : Nonempty (S ≃ₜ standard 2) := by
    obtain ⟨D, P, -, -, -, hP, ⟨g⟩⟩ := hS
    obtain rfl := Finset.card_eq_zero.1 hP
    exact ⟨g.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))⟩
  obtain ⟨u⟩ := nonempty_fundamentalGroup_standard_mulEquiv 2 (f x)
  let e' : PresentedGroup {surfaceRelator 2} ≃* FreeGroup (Fin 2) :=
    u.symm.trans ((MulEquiv.ofBijective (FundamentalGroup.map (f : C(S, standard 2)) x)
      (map_homeomorph_bijective f x)).symm.trans e)
  have hrel : ∀ φ : Fin 2 ⊕ Fin 2 → Multiplicative (ZMod 2),
      ∀ r ∈ ({surfaceRelator 2} : Set _), FreeGroup.lift φ r = 1 := by
    rintro φ r rfl
    simp [surfaceRelator, List.ofFn_succ, mul_comm]
  have hinj : Injective fun φ : Fin 2 ⊕ Fin 2 → Multiplicative (ZMod 2) =>
      fun j => ((PresentedGroup.toGroup (hrel φ)).comp e'.symm.toMonoidHom) (.of j) := by
    intro φ ψ h
    have h' := FreeGroup.ext_hom _ _ (congrFun h)
    funext j
    have := DFunLike.congr_fun h' (e' (PresentedGroup.of j))
    simpa using this
  have := Fintype.card_le_of_injective _ hinj
  simp at this

variable {M : Type} [TopologicalSpace M]

/-- A loop is null in a set where its class is. -/
theorem isNullIn_of_class_eq_one {S T : Set M} (hST : S ⊆ T) (γ : C(Circle, S)) {x : S}
    {g : FundamentalGroup S x} (hg : RepresentsLoop g γ)
    (h1 : FundamentalGroup.map (ContinuousMap.inclusion hST) x g = 1) : IsNullIn T γ := by
  intro ρ hρ
  obtain rfl : ρ = (ContinuousMap.inclusion hST).comp γ :=
    ContinuousMap.ext fun ζ => Subtype.ext (hρ ζ)
  exact (hg.map _).eq_one_iff_nullhomotopic.1 h1

/-- **Some loop is null above and not in the level.** -/
theorem GenusTwoSides.exists_null_hi {h : M → ℝ} {t : ℝ} (hG : GenusTwoSides h t) :
    ∃ m : C(Circle, {x | h x = t}), ¬m.Nullhomotopic ∧ IsNullIn {x | t ≤ h x} m := by
  have : ConnectedSpace {x | h x = t} := hG.isOfType.connectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty {x | h x = t})
  set ι := ContinuousMap.inclusion (fun y (hy : h y = t) => hy.ge :
    ({y | h y = t} : Set M) ⊆ {y | t ≤ h y})
  obtain ⟨g, hg1, hgι⟩ : ∃ g, g ≠ 1 ∧ FundamentalGroup.map ι x g = 1 := by
    by_contra! hno
    obtain ⟨e⟩ := hG.free_hi (ι x)
    exact (isEmpty_mulEquiv_freeGroup_two hG.isOfType x).false
      ((MulEquiv.ofBijective _ ⟨(injective_iff_map_eq_one _).2 fun g hg =>
        by_contra fun h1 => hno g h1 hg, hG.surjective_hi x⟩).trans e)
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
  obtain ⟨m, hm⟩ := exists_circleMap p
  have hrep : RepresentsLoop g m := by
    have := representsLoop_fromPath p m hm
    rwa [hp] at this
  exact ⟨m, fun hn => hg1 (hrep.eq_one_iff_nullhomotopic.2 hn),
    isNullIn_of_class_eq_one _ m hrep hgι⟩

/-- Surjectivity of an inclusion of groups only depends on the sets. -/
theorem surjective_map_inclusion_congr {S S' T T' : Set M} (hS : S = S') (hT : T = T')
    {h : S ⊆ T} (h' : S' ⊆ T')
    (hs : ∀ x, Surjective (FundamentalGroup.map (ContinuousMap.inclusion h) x)) :
    ∀ x, Surjective (FundamentalGroup.map (ContinuousMap.inclusion h') x) := by
  subst hS hT
  exact hs

/-- The sides of the negative height. -/
theorem GenusTwoSides.neg {h : M → ℝ} {t : ℝ} (hG : GenusTwoSides h t) :
    GenusTwoSides (fun x => -h x) (-t) := by
  have e : {x | -h x = -t} = {x | h x = t} := Set.ext fun x => neg_inj
  have elo : {x | -h x ≤ -t} = {x | t ≤ h x} := Set.ext fun x => by simp
  have ehi : {x | -t ≤ -h x} = {x | h x ≤ t} := Set.ext fun x => by simp
  refine ⟨?_, surjective_map_inclusion_congr e.symm elo.symm _ hG.surjective_hi,
    surjective_map_inclusion_congr e.symm ehi.symm _ hG.surjective_lo, ?_, ?_⟩
  · rw [show {x | -h x = -t} = {x | h x = t} from e]
    exact hG.isOfType
  · rw [show {x | -h x ≤ -t} = {x | t ≤ h x} from elo]
    exact hG.free_hi
  · rw [show {x | -t ≤ -h x} = {x | h x ≤ t} from ehi]
    exact hG.free_lo

/-- **The rim of a disc below, seen slightly higher.** -/
theorem exists_null_below_higher {h : M → ℝ} {Θ : ℝ → M → M} {s δ : ℝ}
    (hΘ : Thin.IsBandFlow h Θ s δ) {D : Set M} (hD : IsEssentialDiscRel (h ⁻¹' {s}) D)
    (hDs : D ⊆ h ⁻¹' Iic s) {K : Set M} (hKs : ∀ x ∈ K, h x = s) (hDK : Disjoint D K) {u : ℝ}
    (hu : u ∈ Icc s (s + δ)) :
    ∃ d : C(Circle, {x | h x = u}), ¬d.Nullhomotopic ∧
      IsNullIn (Kᶜ ∩ {x | h x ≤ u}) d := by
  obtain ⟨⟨f, hf, hfD, hfs⟩, hcurve⟩ := hD
  have hδ := hΘ.pos
  set c := boundaryLoop f hf.continuous hfs
  have hcn : ¬c.Nullhomotopic := fun hn =>
    hcurve ⟨c, isEmbedding_boundaryLoop hf hfs, by rw [range_boundaryLoop, hfD], hn⟩
  have hfK : ∀ z, f z ∈ Kᶜ := fun z hz => hDK.le_bot ⟨hfD ▸ mem_range_self z, hz⟩
  have hh : ∀ r ∈ Icc (0 : ℝ) (u - s), ∀ ζ, h (Θ r (c ζ)) = s + r := fun r hr ζ => by
    have hc : h (c ζ) = s := (c ζ).2
    rw [hΘ.height _ _ (by rw [hc, sub_self, abs_zero]; exact hδ.le)
      (by rw [hc, add_sub_cancel_left, abs_of_nonneg hr.1]; linarith [hr.2, hu.2]), hc]
  have hdu : ∀ ζ, Θ (u - s) (c ζ) ∈ {x | h x = u} := fun ζ => by
    show h _ = u
    rw [hh _ (right_mem_Icc.2 (by linarith [hu.1])) ζ]
    ring
  let d : C(Circle, {x | h x = u}) := ⟨fun ζ => ⟨Θ (u - s) (c ζ), hdu ζ⟩,
    (hΘ.continuous.comp
      (continuous_const.prodMk (continuous_subtype_val.comp c.continuous))).subtype_mk hdu⟩
  refine ⟨d, fun hn => hcn ?_, fun ρ hρ => ?_⟩
  · have hback : ∀ x : {x | h x = u}, h (Θ (s - u) x) = s := fun x => by
      have hx : h x = u := x.2
      rw [hΘ.height _ _ (by rw [hx, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2])
        (by rw [hx, show u + (s - u) - s = 0 by ring, abs_zero]; exact hδ.le), hx]
      ring
    let b : C({x | h x = u}, h ⁻¹' {s}) := ⟨fun x => ⟨Θ (s - u) x, hback x⟩,
      (hΘ.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
    convert hn.comp_right b using 1
    refine ContinuousMap.ext fun ζ => Subtype.ext ?_
    show (c ζ : M) = Θ (s - u) (Θ (u - s) (c ζ))
    rw [← hΘ.map_add, show s - u + (u - s) = 0 by ring, hΘ.map_zero]
  · let ρ₀ : C(Circle, ↥(Kᶜ ∩ {x | h x ≤ u})) := ⟨fun ζ => ⟨c ζ, hfK _,
      le_trans (le_of_eq (c ζ).2) hu.1⟩, by fun_prop⟩
    have h₀ : ρ₀.Nullhomotopic :=
      (Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨⟨fun z => ⟨f z, hfK z,
        le_trans (show h (f z) ≤ s from hDs (hfD ▸ mem_range_self z)) hu.1⟩,
        hf.continuous.subtype_mk _⟩, fun ζ => rfl⟩
    obtain ⟨y, hy⟩ := h₀
    refine ⟨y, ContinuousMap.Homotopic.trans ?_ hy⟩
    have hr : ∀ x : unitInterval × Circle, (x.1 : ℝ) * (u - s) ∈ Icc 0 (u - s) := fun x =>
      ⟨mul_nonneg x.1.2.1 (by linarith [hu.1]),
        mul_le_of_le_one_left (by linarith [hu.1]) x.1.2.2⟩
    have hT : ∀ x : unitInterval × Circle,
        Θ ((x.1 : ℝ) * (u - s)) (c x.2) ∈ Kᶜ ∩ {y | h y ≤ u} := fun x => by
      refine ⟨fun hK' => ?_, ?_⟩
      · have h0 : (x.1 : ℝ) * (u - s) = 0 := by linarith [hh _ (hr x) x.2, hKs _ hK']
        rw [h0, hΘ.map_zero] at hK'
        exact hfK _ hK'
      · show h (Θ _ _) ≤ u
        rw [hh _ (hr x)]
        linarith [(hr x).2]
    let H : C(unitInterval × Circle, ↥(Kᶜ ∩ {y | h y ≤ u})) :=
      ⟨fun x => ⟨Θ ((x.1 : ℝ) * (u - s)) (c x.2), hT x⟩, (hΘ.continuous.comp
        ((by fun_prop : Continuous fun x : unitInterval × Circle => (x.1 : ℝ) * (u - s)).prodMk
          (continuous_subtype_val.comp (c.continuous.comp continuous_snd)))).subtype_mk hT⟩
    refine ContinuousMap.Homotopic.symm ⟨⟨H, fun ζ => Subtype.ext ?_, fun ζ => Subtype.ext ?_⟩⟩
    · show Θ ((0 : unitInterval) * (u - s)) _ = _
      simp [hΘ.map_zero, ρ₀]
    · show Θ ((1 : unitInterval) * (u - s)) _ = (ρ ζ : M)
      rw [hρ]
      simp [d]

end Manifold3.SeifertIsotopy

end
