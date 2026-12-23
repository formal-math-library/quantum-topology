import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Rationality

/-!
# Rationality of the preliminary and of the framed integral

The preliminary integral of a Morse link is the renormalised one times powers of the integral of
the hump, so it is rational. The inverse of the integral of the hump, the deframing and the
exponentials of half a framing number times `Θ` are rational, so the framed integral is.

## Main results

* `Canon.Kontsevich.isKontsevichIntegral_mem_span`: rationality of the preliminary integral.
* `Canon.SpatialFramedLink.isFramedKontsevichIntegral_mem_span`: rationality of the framed one.
-/

noncomputable section

open Set

namespace Canon

namespace FiniteType

attribute [local instance 2000] instBEqOfDecidableEq

variable {R : Type*} [CommRing R] [Algebra ℚ R] {X : Skeleton} {i j n : ℕ}

theorem ChordWord.classOf_mem_span {α : Type*} [DecidableEq α] [Fintype α]
    (w : X.Component → List α) :
    classOf R n w ∈ Submodule.span ℚ (range (FramedChordSpace.ofDiagram R)) := by
  rw [classOf]
  split_ifs
  · exact Submodule.subset_span ⟨_, rfl⟩
  · exact zero_mem _

/-- The deframing of a rational combination of diagrams is rational. -/
theorem ChordSpace.deframeOnComponents_mem_span {x : ChordSpace R X n}
    (hx : x ∈ Submodule.span ℚ (range (ofDiagram R))) :
    deframeOnComponents x ∈ Submodule.span ℚ (range (FramedChordSpace.ofDiagram R)) := by
  refine (Submodule.span_le (p := (Submodule.span ℚ _).comap
    ((deframeOnComponents : ChordSpace R X n →ₗ[R] _).restrictScalars ℚ))).2 ?_ hx
  rintro _ ⟨D, rfl⟩
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  show deframeOnComponents (ofDiagram R (.mk w)) ∈
    Submodule.span ℚ (range (FramedChordSpace.ofDiagram R (X := X) (n := n)))
  rw [deframeOnComponents_ofDiagram]
  show ∑ J, ChordWord.shrinkTerm R n J w.word ∈ _
  refine sum_mem fun J _ => ?_
  rw [ChordWord.shrinkTerm]
  split_ifs
  · rcases neg_one_pow_eq_or R J.card with h | h <;> rw [h]
    · rw [one_smul]
      exact ChordWord.classOf_mem_span _
    · rw [neg_one_smul]
      exact neg_mem (ChordWord.classOf_mem_span _)
  · exact zero_mem _

/-- The connected sum of rational combinations of framed diagrams is one. -/
theorem FramedChordSpace.connectSumAt_mem_span (c : X.Component) (hn : i + j = n)
    {x : FramedChordSpace R X i} (hx : x ∈ Submodule.span ℚ (range (ofDiagram R)))
    {y : FramedChordSpace R Skeleton.circle j}
    (hy : y ∈ Submodule.span ℚ (range (ofDiagram R))) :
    connectSumAt c hn x y ∈ Submodule.span ℚ (range (ofDiagram R)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, rfl⟩ := hx
      obtain ⟨E, rfl⟩ := hy
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
      rw [connectSumAt_mk]
      exact ChordWord.classOf_mem_span _
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul q u _ hu => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ q hu
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply]; exact add_mem hu hv
  | smul q u _ hu =>
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply]
    exact Submodule.smul_mem _ q hu

/-- The action of a rational series keeps rational series rational. -/
theorem CircleChordSeries.connectSumAt_mem_span (c : X.Component) {z : CircleChordSeries R}
    (hz : ∀ l, component R l z ∈ Submodule.span ℚ (range (FramedChordSpace.ofDiagram R)))
    {Y : ∀ m, FramedChordSpace R X m}
    (hY : ∀ m, Y m ∈ Submodule.span ℚ (range (FramedChordSpace.ofDiagram R))) (m : ℕ) :
    connectSumAt c z Y m ∈ Submodule.span ℚ (range (FramedChordSpace.ofDiagram R)) :=
  sum_mem fun _ _ => FramedChordSpace.connectSumAt_mem_span _ _ (hY _) (hz _)

/-- The framing factor is rational. -/
theorem component_framingFactor_mem_span (w : ℤ) (m : ℕ) :
    CircleChordSeries.component ℂ m (framingFactor w) ∈
      Submodule.span ℚ (range (FramedChordSpace.ofDiagram ℂ)) := by
  rw [component_framingFactor, show (((w : ℂ) / 2) ^ m / m.factorial) =
    algebraMap ℚ ℂ (((w : ℚ) / 2) ^ m / m.factorial) by simp [map_div₀, map_pow],
    algebraMap_smul]
  refine Submodule.smul_mem _ _ ?_
  suffices ∀ k l, CircleChordSeries.component ℂ l (thetaSeries ^ k) ∈
      Submodule.span ℚ (range (FramedChordSpace.ofDiagram ℂ)) from this m m
  intro k
  induction k with
  | zero =>
    intro l
    rw [pow_zero, CircleChordSeries.component, LinearMap.comp_apply,
      GradedCompletion.component_one]
    split_ifs with h
    · subst h
      refine (DirectSum.component.lof_self ℂ (M := FramedChordSpace ℂ Skeleton.circle) 0 _).symm ▸
        Submodule.subset_span ⟨(ChordDiagram.empty _).closeUp, ?_⟩
      exact (FramedChordSpace.closeUpEquiv_ofDiagram _).symm
    · rw [map_zero]
      exact zero_mem _
  | succ k ih =>
    intro l
    rw [pow_succ, CircleChordSeries.component_mul']
    refine sum_mem fun p _ => FramedChordSpace.connectSumAt_mem_span _ _ (ih _) ?_
    rw [thetaSeries, CircleChordSeries.component_mk]
    obtain ⟨⟨a, b⟩, hab⟩ := p
    show Pi.single (M := fun n => FramedChordSpace ℂ Skeleton.circle n) 1
      (FramedChordSpace.ofDiagram ℂ ChordDiagram.theta) b ∈ _
    rcases eq_or_ne b 1 with rfl | hb
    · rw [Pi.single_eq_same]
      exact Submodule.subset_span ⟨_, rfl⟩
    · rw [Pi.single_eq_of_ne hb]
      exact zero_mem _

end FiniteType

open FiniteType

namespace Kontsevich

open UnframedCircleSeries (mk component)

/-- The integral of the hump, as a series, is rational. -/
theorem component_hump_mem_span {H : ∀ m, ChordSpace ℂ Skeleton.circle m}
    (hH : hump.IsKontsevichIntegral H) (l : ℕ) :
    component ℂ l (mk H) ∈ Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) := by
  rw [UnframedCircleSeries.component_mk]
  exact hump_mem_span hH l

/-- The preliminary integral of a Morse link is rational. -/
theorem isKontsevichIntegral_mem_span {L : Link}
    {Z : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m}
    (hZ : L.IsKontsevichIntegral Z) (m : ℕ) :
    Z m ∈ Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) := by
  obtain ⟨Zt, Z', H, hZ', hH, hcorr⟩ := Link.exists_isRenormalizedKontsevichIntegral hZ.1
  have hZt := isRenormalizedKontsevichIntegral_mem_span hZ.1 ⟨Z', H, hZ', hH, hcorr⟩
  rw [L.isKontsevichIntegral_unique hZ hZ', ← hcorr, Link.humpCorrection]
  induction List.finRange L.numComponents generalizing m with
  | nil => exact hZt m
  | cons i l ih =>
    exact UnframedCircleSeries.connectSumAt_mem_span _
      (fun l => UnframedCircleSeries.component_pow_mem_span
        (fun a _ => component_hump_mem_span hH a) _ l le_rfl) ih m

/-- The inverse of the integral of the hump is rational. -/
theorem component_nu_mem_span {H : ∀ m, ChordSpace ℂ Skeleton.circle m}
    (hH : hump.IsKontsevichIntegral H) {ν : UnframedCircleSeries ℂ} (hν : ν * mk H = 1) (l : ℕ) :
    component ℂ l ν ∈ Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) := by
  refine UnframedCircleSeries.mem_span_of_connectSumAt (X := Skeleton.circle) (.inl 0)
    (Link.mk_zero_of_isKontsevichIntegral hH) (component_hump_mem_span hH)
    (Y := fun l => component ℂ l ν) (fun j => ?_) l
  rw [UnframedCircleSeries.connectSumAt_circle, show mk (fun l => component ℂ l ν) = ν from
    UnframedCircleSeries.ext fun _ => UnframedCircleSeries.component_mk _ _, hν]
  exact UnframedCircleSeries.component_one_mem_span j

end Kontsevich

namespace SpatialFramedLink

variable {F : SpatialFramedLink}
  {J : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m}

/-- Every part of the framed integral is rational. -/
theorem isFramedKontsevichIntegral_mem_span (hJ : F.IsFramedKontsevichIntegral J) (m : ℕ) :
    J m ∈ Submodule.span ℚ (range (FramedChordSpace.ofDiagram ℂ)) := by
  obtain ⟨Z, H, ν, hZ, hH, hν, rfl⟩ := hJ
  have hmax : ∀ k, F.toLink.maximaCorrection ν Z k ∈
      Submodule.span ℚ (range (ChordSpace.ofDiagram ℂ)) := by
    rw [Link.maximaCorrection]
    induction List.finRange F.toLink.numComponents with
    | nil => exact Kontsevich.isKontsevichIntegral_mem_span hZ
    | cons i l ih =>
      exact UnframedCircleSeries.connectSumAt_mem_span _
        (fun l => UnframedCircleSeries.component_pow_mem_span
          (fun a _ => Kontsevich.component_nu_mem_span hH hν a) _ l le_rfl) ih
  rw [actOnComponents]
  induction List.finRange F.numComponents generalizing m with
  | nil => exact ChordSpace.deframeOnComponents_mem_span (hmax m)
  | cons i l ih =>
    exact CircleChordSeries.connectSumAt_mem_span _
      (component_framingFactor_mem_span _) ih m

end SpatialFramedLink

end Canon
