/-
Level coordinates on the image of a cylinder whose collars are given.
-/
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Skein.FiniteGeneration.TruncCutCylinder

/-!
# Level coordinates on the image of a cylinder

Let `i` be an injective map from the cylinder `[0, 1] × M` over a closed one-manifold `M` into a
surface `F`, a local diffeomorphism at the interior points, which near the two ends is given by
two maps `β`, `β' : ℝ × M → F`: the incoming collar `(t, x) ↦ i (t / (1 + 2 t), x)` is
`(t, x) ↦ β (t, x)` and the outgoing collar `(t, x) ↦ i (1 - t / (1 + 2 t), x)` is
`(t, x) ↦ β' (-t, x)`, for small `t ≥ 0`.  Think of `β` and `β'` as bicollars of two level
circles of a function on `F`, at the levels `a < b`, and of the image of `i` as the annulus
between them.

Then the image of `i` has coordinates `κ : ℝ × M → F` in which the first coordinate runs over
`[a, b]`, and which near the two ends are the given bicollars, shifted to their levels:
`κ (a + s, x) = β (s, x)` and `κ (b + s, x) = β' (s, x)` for small `|s|`.  In particular `κ`
extends beyond the image of `i` on both sides, and two such coordinates on consecutive annuli
agree near the level circle between them, which is what is needed to concatenate them.

## Main result

* `BordismB.exists_levelCoord_of_collars`: the coordinates `κ`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace BordismB

variable {M : ClosedOrientedManifold 1} {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The translation by `-a` of the first factor of `ℝ × X` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sub_prod {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] (a : ℝ) (p : ℝ × X) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun q : ℝ × X => (q.1 - a, q.2)) p :=
  isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 1) (N := X) isRealCoord_real
    (U := univ) (V := univ) isOpen_univ isOpen_univ (φ := fun t => t - a) (ψ := fun t => t + a)
    (contDiff_id.sub contDiff_const).contDiffOn (contDiff_id.add contDiff_const).contDiffOn
    (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩) (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩)
    (fun t _ _ => sub_add_cancel t a) (fun t _ _ => add_sub_cancel_right t a) (mem_univ _)

/-- **Level coordinates on the image of a cylinder.**  Let `i` be an injective map from the
cylinder over a closed one-manifold `M` to a surface `F`, a local diffeomorphism at the interior
points, whose collars are given near the ends by maps `β`, `β' : ℝ × M → F` which are local
diffeomorphisms where `|s| < δ`: the incoming collar is `(t, x) ↦ β (t, x)` and the outgoing
collar is `(t, x) ↦ β' (-t, x)`, for `t < ε`.  Then for `a < b` there are a map
`κ : ℝ × M → F` and `η > 0` such that `κ` is a local diffeomorphism where `a - η < s < b + η`,
is injective on `[a, b] × M` with the same image as `i`, and is `β` and `β'` shifted to the
levels `a` and `b` near them: `κ (a + s, x) = β (s, x)` and `κ (b + s, x) = β' (s, x)` for
`|s| < η`. -/
theorem exists_levelCoord_of_collars {a b : ℝ} (hab : a < b) {i : (cylinder M).carrier → F}
    (hinj : Function.Injective i)
    (hloc : ∀ w ∈ (𝓡∂ 2).interior (cylinder M).carrier,
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ i w)
    {β β' : ℝ × M.carrier → F} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hβ : ∀ p : ℝ × M.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ β p)
    (hβ' : ∀ p : ℝ × M.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ β' p)
    (hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      i ((cylinder M).inCollar p) = β (p.1.1 0, p.2))
    (hout : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      i ((cylinder M).outCollar p) = β' (-(p.1.1 0), p.2)) :
    ∃ (κ : ℝ × M.carrier → F) (η : ℝ), 0 < η ∧ η ≤ δ ∧ η ≤ b - a ∧
      (∀ p : ℝ × M.carrier, a - η < p.1 → p.1 < b + η →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ κ p) ∧
      InjOn κ {p | a ≤ p.1 ∧ p.1 ≤ b} ∧ κ '' {p | a ≤ p.1 ∧ p.1 ≤ b} = range i ∧
      (∀ (s : ℝ) (x : M.carrier), |s| < η → κ (a + s, x) = β (s, x)) ∧
      ∀ (s : ℝ) (x : M.carrier), |s| < η → κ (b + s, x) = β' (s, x) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨Λ, hΛ, ⟨η₁, hη₁, hΛa⟩, η₂, hη₂, hΛb⟩ := exists_levelReparam hab
  have hΛa0 : Λ a = 0 := by
    have h := hΛa 0 le_rfl hη₁
    rwa [add_zero, collarProfile_zero] at h
  have hΛb1 : Λ b = 1 := by
    have h := hΛb 0 le_rfl hη₂
    rwa [sub_zero, collarProfile_zero, sub_zero] at h
  -- the coordinates: the two bicollars outside the levels, the cylinder between them
  let κ : ℝ × M.carrier → F := fun p =>
    if p.1 ≤ a then β (p.1 - a, p.2)
    else if b ≤ p.1 then β' (p.1 - b, p.2)
    else i (cylinderBand M (Λ p.1, p.2))
  have hκ₁ : ∀ p : ℝ × M.carrier, p.1 ≤ a → κ p = β (p.1 - a, p.2) := fun p hp => if_pos hp
  have hκ₂ : ∀ p : ℝ × M.carrier, b ≤ p.1 → κ p = β' (p.1 - b, p.2) := fun p hp => by
    have hpa : ¬ p.1 ≤ a := not_le.2 (hab.trans_le hp)
    simp only [κ, if_neg hpa, if_pos hp]
  have hκ₃ : ∀ p : ℝ × M.carrier, a < p.1 → p.1 < b →
      κ p = i (cylinderBand M (Λ p.1, p.2)) := fun p hp hp' => by
    simp only [κ, if_neg (not_le.2 hp), if_neg (not_le.2 hp')]
  -- the width of the windows around the two levels
  obtain ⟨η, hη, hηδ, hηε, hη1, hη2, hηab⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ ε ∧ η ≤ η₁ ∧
      η ≤ η₂ ∧ η ≤ b - a :=
    ⟨min (min δ ε) (min (min η₁ η₂) (b - a)),
      lt_min (lt_min hδ hε) (lt_min (lt_min hη₁ hη₂) (sub_pos.2 hab)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the cylinder near its two ends, through the bicollars
  have hband₁ : ∀ (s : ℝ) (x : M.carrier), 0 ≤ s → s < η →
      i (cylinderBand M (Λ (a + s), x)) = β (s, x) := by
    intro s x hs0 hs
    have h1 : halfLineCoord (halfLineMk s) = s := halfLineCoord_mk_of_nonneg hs0
    have h2 := hin (halfLineMk s, x) (show halfLineCoord (halfLineMk s) < ε by
      rw [h1]
      exact hs.trans_le hηε)
    rw [inCollar_eq_cylinderBand] at h2
    rw [hΛa s hs0 (hs.trans_le hη1)]
    change i (cylinderBand M (collarProfile (halfLineCoord (halfLineMk s)), x)) =
      β (halfLineCoord (halfLineMk s), x) at h2
    rwa [h1] at h2
  have hband₂ : ∀ (s : ℝ) (x : M.carrier), 0 ≤ s → s < η →
      i (cylinderBand M (Λ (b - s), x)) = β' (-s, x) := by
    intro s x hs0 hs
    have h1 : halfLineCoord (halfLineMk s) = s := halfLineCoord_mk_of_nonneg hs0
    have h2 := hout (halfLineMk s, x) (show halfLineCoord (halfLineMk s) < ε by
      rw [h1]
      exact hs.trans_le hηε)
    rw [outCollar_eq_cylinderBand] at h2
    rw [hΛb s hs0 (hs.trans_le hη2)]
    change i (cylinderBand M (1 - collarProfile (halfLineCoord (halfLineMk s)), x)) =
      β' (-halfLineCoord (halfLineMk s), x) at h2
    rwa [h1] at h2
  -- on the closed slab the coordinates are the cylinder
  have hslab : ∀ p : ℝ × M.carrier, a ≤ p.1 → p.1 ≤ b →
      κ p = i (cylinderBand M (Λ p.1, p.2)) := by
    intro p hp hp'
    rcases hp.lt_or_eq with hlt | heq
    · rcases hp'.lt_or_eq with hlt' | heq'
      · exact hκ₃ p hlt hlt'
      · rw [hκ₂ p heq'.ge]
        have h := hband₂ 0 p.2 le_rfl hη
        rw [sub_zero, neg_zero] at h
        rw [heq', sub_self, h]
    · rw [hκ₁ p heq.symm.le]
      have h := hband₁ 0 p.2 le_rfl hη
      rw [add_zero] at h
      rw [← heq, sub_self, h]
  -- the two windows
  have hwin₁ : ∀ (s : ℝ) (x : M.carrier), |s| < η → κ (a + s, x) = β (s, x) := by
    intro s x hs
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hκ₁ (a + s, x) (by show a + s ≤ a; linarith)]
      show β (a + s - a, x) = β (s, x)
      rw [add_sub_cancel_left]
    · rw [hκ₃ (a + s, x) (by show a < a + s; linarith) (by show a + s < b; linarith)]
      exact hband₁ s x hs0.le hs2
  have hwin₂ : ∀ (s : ℝ) (x : M.carrier), |s| < η → κ (b + s, x) = β' (s, x) := by
    intro s x hs
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [hκ₂ (b + s, x) (by show b ≤ b + s; linarith)]
      show β' (b + s - b, x) = β' (s, x)
      rw [add_sub_cancel_left]
    · rw [hκ₃ (b + s, x) (by show a < b + s; linarith) (by show b + s < b; linarith)]
      have h := hband₂ (-s) x (by linarith) (by linarith)
      rw [sub_neg_eq_add, neg_neg] at h
      exact h
  -- the band of the cylinder, on the closed slab
  have hlevel : ∀ p : ℝ × M.carrier, a ≤ p.1 → p.1 ≤ b → Λ p.1 ∈ Icc (0 : ℝ) 1 := fun p hp hp' =>
    ⟨hΛa0 ▸ hΛ.monotone hp, hΛb1 ▸ hΛ.monotone hp'⟩
  refine ⟨κ, η, hη, hηδ, hηab, fun p hp hp' => ?_, ?_, ?_, hwin₁, hwin₂⟩
  · -- local diffeomorphism
    by_cases h1 : |p.1 - a| < η
    · -- the window around the lower level
      have hev : (fun q : ℝ × M.carrier => β (q.1 - a, q.2)) =ᶠ[𝓝 p] κ := by
        have hopen : IsOpen {q : ℝ × M.carrier | |q.1 - a| < η} :=
          isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
        filter_upwards [hopen.mem_nhds h1] with q hq
        have h := hwin₁ (q.1 - a) q.2 hq
        rw [add_sub_cancel] at h
        exact h.symm
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ hev
      exact (isLocalDiffeomorphAt_sub_prod a p).comp (𝓡∂ 2) F
        (hβ (p.1 - a, p.2) (h1.trans_le hηδ))
    · by_cases h2 : |p.1 - b| < η
      · -- the window around the upper level
        have hev : (fun q : ℝ × M.carrier => β' (q.1 - b, q.2)) =ᶠ[𝓝 p] κ := by
          have hopen : IsOpen {q : ℝ × M.carrier | |q.1 - b| < η} :=
            isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
          filter_upwards [hopen.mem_nhds h2] with q hq
          have h := hwin₂ (q.1 - b) q.2 hq
          rw [add_sub_cancel] at h
          exact h.symm
        refine isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ hev
        exact (isLocalDiffeomorphAt_sub_prod b p).comp (𝓡∂ 2) F
          (hβ' (p.1 - b, p.2) (h2.trans_le hηδ))
      · -- strictly between the levels
        rw [abs_lt, not_and_or, not_lt, not_lt] at h1 h2
        have hpa : a < p.1 := by
          rcases h1 with h | h <;> linarith
        have hpb : p.1 < b := by
          rcases h2 with h | h <;> linarith
        have hev : (fun q : ℝ × M.carrier => i (cylinderBand M (Λ q.1, q.2))) =ᶠ[𝓝 p] κ := by
          have hopen : IsOpen {q : ℝ × M.carrier | a < q.1 ∧ q.1 < b} :=
            (isOpen_lt continuous_const continuous_fst).inter
              (isOpen_lt continuous_fst continuous_const)
          filter_upwards [hopen.mem_nhds ⟨hpa, hpb⟩] with q hq
          exact (hκ₃ q hq.1 hq.2).symm
        refine isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ hev
        have hΛp : Λ p.1 ∈ Ioo (0 : ℝ) 1 := ⟨hΛa0 ▸ hΛ hpa, hΛb1 ▸ hΛ hpb⟩
        have hA : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
            (fun q : ℝ × M.carrier => (Λ q.1, q.2)) p :=
          isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 1) (N := M.carrier)
            isRealCoord_real (U := univ) (V := univ) isOpen_univ isOpen_univ (φ := Λ)
            (ψ := Λ.symm) (contMDiff_iff_contDiff.1 Λ.contMDiff).contDiffOn
            (contMDiff_iff_contDiff.1 Λ.symm.contMDiff).contDiffOn
            (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩) (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩)
            (fun t _ _ => Λ.symm_apply_apply t) (fun t _ _ => Λ.apply_symm_apply t) (mem_univ _)
        have hB : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ (cylinderBand M)
            (Λ p.1, p.2) :=
          (isBand_cylinderBand M).isLocalDiffeomorphAt (Λ p.1, p.2) hΛp
        have hint : cylinderBand M (Λ p.1, p.2) ∈ (𝓡∂ 2).interior (cylinder M).carrier :=
          (hB.isInteriorPoint_iff hn).1 BoundarylessManifold.isInteriorPoint
        exact (hA.comp (𝓡∂ 2) _ hB).comp (𝓡∂ 2) F (hloc _ hint)
  · -- injectivity on the closed slab
    rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ hpq
    rw [hslab p hp hp', hslab q hq hq'] at hpq
    have h1 := hinj hpq
    have h2 := congrArg (cylinderLevel M) h1
    rw [cylinderLevel_cylinderBand (hlevel p hp hp'),
      cylinderLevel_cylinderBand (hlevel q hq hq')] at h2
    have h3 : p.2 = q.2 := by
      have h := congrArg (fun z => (cylinderDiffeomorph M z).2) h1
      simpa only [cylinderBand, Diffeomorph.apply_symm_apply] using h
    exact Prod.ext (hΛ.injective h2) h3
  · -- the image of the closed slab
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
      exact ⟨_, (hslab p hp hp').symm⟩
    · rintro _ ⟨z, rfl⟩
      have hz := levelReparam_symm_mem_Icc hΛ hΛa0 hΛb1 ⟨cylinderLevel M z, cylinderLevel_mem z⟩
      refine ⟨(Λ.symm (cylinderLevel M z), (cylinderDiffeomorph M z).2), ⟨hz.1, hz.2⟩, ?_⟩
      rw [hslab _ hz.1 hz.2]
      show i (cylinderBand M (Λ (Λ.symm (cylinderLevel M z)), (cylinderDiffeomorph M z).2)) = i z
      rw [Λ.apply_symm_apply, cylinderBand_cylinderLevel]

end BordismB
