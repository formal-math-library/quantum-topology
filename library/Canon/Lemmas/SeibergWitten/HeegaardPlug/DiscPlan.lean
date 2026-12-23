/-
Holomorphic discs of a Heegaard diagram with their edges in the collars of the curves.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.BadPoints
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiagramCorner
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OneLevel

/-!
# Plans from holomorphic discs

Near an edge of a holomorphic disc each of its tuples has one point in the collar of each curve. We
show that the disc with the coordinates of these points is what is needed for a moving field that
follows the disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isDiscPlan`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w : ℝ}
  {F : PlugField o ι a b c thin T L} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℝ}

omit [ChartedSpace ℂ S] in
/-- A tuple that contains as many different points as it has entries. -/
private theorem nodup_and_mem_points_iff {X : SymmetricProductSpace S g} {p : Fin g → S}
    (hp : Function.Injective p) (h : ∀ i, p i ∈ points X) :
    (points X).Nodup ∧ ∀ x, x ∈ points X ↔ ∃ i, x = p i := by
  obtain ⟨q, rfl⟩ := mk_surjective X
  choose σ hσ using fun i => mem_points_mk.1 (h i)
  have h1 : Function.Bijective σ := Finite.injective_iff_bijective.1 fun i j hij =>
    hp (by rw [← hσ i, ← hσ j, hij])
  refine ⟨nodup_points_mk.2 fun i j hij => ?_, fun x => mem_points_mk.trans ⟨?_, ?_⟩⟩
  · obtain ⟨i, rfl⟩ := h1.2 i
    obtain ⟨j, rfl⟩ := h1.2 j
    rw [hσ, hσ] at hij
    rw [hp hij]
  · rintro ⟨k, rfl⟩
    obtain ⟨i, rfl⟩ := h1.2 k
    exact ⟨i, hσ i⟩
  · rintro ⟨i, rfl⟩
    exact ⟨σ i, hσ i⟩

variable [RiemannSurface S] [Nonempty S] {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- **Holomorphic discs are plans**: near the edges of a disc its points are given by the edges in
the collars. -/
theorem exists_isDiscPlan (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hc : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1) {κ ℓ₀ : ℝ} (hκ : 0 < κ) (hℓ₀ : 0 < ℓ₀)
    {C : ℕ → ℝ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    (hf : ∀ j, IsEdge (zeroSign j) κ ℓ₀ C (ν j) (f j)) (hfu : ∀ j s, ∀ r ∈ Ico 0 ℓ₀,
      P j (f j (s, r)) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s))) :
    ∃ K₀ ℓ₁ : ℝ, 0 < ℓ₁ ∧ ∀ K ≥ K₀, ∀ ℓ ∈ Ioc 0 ℓ₁,
      (∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ, ∀ p,
        p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
          ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r))) ∧
      ∀ {d l a₀ a₁ b₁ : ℝ} {H : Handle w d}, 2 < d → H.HasLongRay l a₀ a₁ b₁ →
        IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im))
          fun j z => f j (z.im, z.re) := by
  have ha := hD.isCurveFamily_lower
  have hb := hD.isCurveFamily_upper
  -- the collars of one family are disjoint
  obtain ⟨δ', ⟨hda, hdb⟩, hδ'⟩ := (((eventually_pairwise_disjoint_collar
    (fun i => (hP (.inl i)).1) hw hδ (fun i => isCompact_range (ha.continuous i)) ha.disjoint).and
      (eventually_pairwise_disjoint_collar (fun i => (hP (.inr i)).1) hw hδ
        (fun i => isCompact_range (hb.continuous i)) hb.disjoint)).and (Ioo_mem_nhdsGT hδ)).exists
  have hC : 0 < |C 1| + 1 := by positivity
  refine ⟨|C 1| + 1, min (min ℓ₀ 1) (min δ (δ' / (2 * (|C 1| + 1)))), ?_, fun K hK ℓ hℓ => ?_⟩
  · have := hδ'.1
    positivity
  obtain ⟨⟨hℓ1, hℓ2⟩, hℓ3, hℓ4⟩ : (ℓ ≤ ℓ₀ ∧ ℓ ≤ 1) ∧ ℓ ≤ δ ∧ ℓ ≤ δ' / (2 * (|C 1| + 1)) := by
    simpa using hℓ.2
  rw [le_div_iff₀ (by positivity)] at hℓ4
  have him (j : Fin g ⊕ Fin g) (s r : ℝ) (hr : r ∈ Ico 0 ℓ) :
      |(f j (s, r)).im| ≤ K * r ∧ |(f j (s, r)).im| ≤ δ' / 2 := by
    have h1 := (hf j).abs_im_le hκ s (r := r) ⟨by linarith [hr.1], hr.2.trans_le hℓ1⟩
    rw [abs_of_nonneg hr.1] at h1
    constructor <;> nlinarith [hr.1, hr.2]
  have hpts (j : Fin g ⊕ Fin g) (s r : ℝ) (hr : r ∈ Ico 0 ℓ) :
      (points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s))).Nodup ∧
        ∀ p, p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
          ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r)) := by
    have h1 (i : Fin g ⊕ Fin g) : P i (f i (s, r)) ∈ P i '' {z | |z.im| < δ'} :=
      mem_image_of_mem _ ((him i s r hr).2.trans_lt (half_lt_self hδ'.1))
    have h2 (i : Fin g ⊕ Fin g) := hfu i s r ⟨hr.1, hr.2.trans_le hℓ1⟩
    rcases j with k | k
    · have h3 := nodup_and_mem_points_iff (p := fun i => P (.inl i) (f (.inl i) (s, r)))
        (X := stripForm u (1 / 2 + zeroSign (.inl k) * (1 / 2 - r), s)) (fun i j hij =>
          by_contra fun h => disjoint_left.1 (hda h) (h1 (.inl i)) (by
            beta_reduce at hij
            exact hij ▸ h1 (.inl j))) fun i => h2 (.inl i)
      refine ⟨h3.1, fun p => (h3.2 p).trans ⟨fun ⟨i, hi⟩ => ⟨.inl i, rfl, hi⟩, ?_⟩⟩
      rintro ⟨i | i, h, hi⟩
      · exact ⟨i, hi⟩
      · norm_num [zeroSign] at h
    · have h3 := nodup_and_mem_points_iff (p := fun i => P (.inr i) (f (.inr i) (s, r)))
        (X := stripForm u (1 / 2 + zeroSign (.inr k) * (1 / 2 - r), s)) (fun i j hij =>
          by_contra fun h => disjoint_left.1 (hdb h) (h1 (.inr i)) (by
            beta_reduce at hij
            exact hij ▸ h1 (.inr j))) fun i => h2 (.inr i)
      refine ⟨h3.1, fun p => (h3.2 p).trans ⟨fun ⟨i, hi⟩ => ⟨.inr i, rfl, hi⟩, ?_⟩⟩
      rintro ⟨i | i, h, hi⟩
      · norm_num [zeroSign] at h
      · exact ⟨i, hi⟩
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  -- the limits
  have hxy {T : Set (SymmetricProductSpace S g)}
      (hT : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 → u z ∈ T) :
      x ∈ T ∧ y ∈ T :=
    ⟨hu.1 ⟨-I, by simp⟩ rfl ▸ hT _ (by simp) (by simp),
      hu.2.1 ⟨I, by simp⟩ rfl ▸ hT _ (by simp) (by simp)⟩
  obtain ⟨hxT, hyT⟩ := hxy (T := torus (range ∘ a) ∩ torus (range ∘ b))
    fun z hz hz' => ⟨hu.2.2.1 z hz hz'.ge, hu.2.2.2 z hz hz'.le⟩
  have hlim {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
      (points x).Nodup ∧ c.symm 0 ∉ points x := by
    obtain ⟨p, hp, hpa, rfl⟩ := hD.exists_mk_eq hx
    refine ⟨nodup_points_mk.2 hp, fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_points_mk.1 h
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hpa k).1
    exact disjoint_left.1 (hD.disjoint_lower i) (hk ▸ hi) (mem_image_of_mem _ (by simp))
  refine ⟨fun j s r hr => (hpts j s r hr).2, fun {d l a₀ a₁ b₁ H} hd hH => ?_⟩
  exact {
    toHasLongRay := hH
    circumference_pos := hw
    two_lt := hd
    mem_Ioc := hε
    isProductAt := hF
    one_le_bound := by linarith [abs_nonneg (C 1)]
    exponent_pos := hκ
    edge_mem_Ioc := ⟨hℓ.1, hℓ2⟩
    edge_le := hℓ3
    collar := fun j z hz => ⟨(hP j).1.contMDiffOn.contMDiffAt (hO.mem_nhds hz),
      (hP j).1.injective_mfderiv z hz, (hP j).2.2 z hz⟩
    isSqueeze := fun j => (hP j).2.1
    linearIndependent := fun i j x y h => hD.linearIndependent hδ (hP (.inl i)).1 (hP (.inr j)).1 h
    contDiffOn := fun j => (hf j).contDiffOn.comp (imCLM.contDiff.prodMk reCLM.contDiff).contDiffOn
      fun z hz => ⟨mem_univ _, (neg_neg_of_pos hℓ₀).trans hz.1, hz.2.trans_le hℓ1⟩
    norm_le := fun j z hz => by
      obtain ⟨h1, h2⟩ := him j z.im z.re ⟨hz.1.le, hz.2⟩
      have h3 := ((hf j).contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        (x := (z.im, z.re)) ⟨mem_univ _, (neg_neg_of_pos hℓ₀).trans hz.1, hz.2.trans_le hℓ1⟩))
      have h4 : fderiv ℝ (fun z : ℂ => f j (z.im, z.re)) z =
          (fderiv ℝ (f j) (z.im, z.re)).comp (imCLM.prod reCLM) :=
        ((h3.differentiableAt (by simp)).hasFDerivAt.comp z (imCLM.prod reCLM).hasFDerivAt).fderiv
      have h5 : ‖imCLM.prod reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun v => (one_mul ‖v‖).symm ▸ max_le (abs_im_le_norm v) (abs_re_le_norm v)
      have h6 := (hf j).norm_iteratedFDeriv_le 0 z.im z.re
        ⟨(neg_neg_of_pos hℓ₀).trans hz.1, hz.2.trans_le hℓ1⟩
      rw [zero_add, norm_iteratedFDeriv_one] at h6
      refine ⟨h2.trans (by linarith [hδ'.2]), h1, ?_⟩
      rw [h4]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        h5).trans (h6.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)))
      linarith [le_abs_self (C 1)]
    mem_points_iff := fun j z hz x => ((hpts j z.im z.re ⟨hz.1.le, hz.2⟩).2 x).trans
      (exists_congr fun i => and_congr_right fun _ => eq_comm)
    nodup := fun j z hz => (hpts j z.im z.re ⟨hz.1.le, hz.2⟩).1
    contMDiffAt := fun ζ hζ => contMDiffAt_stripForm hJ hζ
    isCleanAt := hc
    finite := by
      obtain ⟨Z, hZ, -, h1⟩ := exists_finite_forall_nodup ha hb hu hJ (z := c.symm 0) fun i hi => by
        have h1 : c.symm 0 ∈ c.symm '' closedBall 0 2 := mem_image_of_mem _ (by simp)
        exact hi.elim (fun h => disjoint_left.1 (hD.disjoint_lower i) h h1)
          fun h => disjoint_left.1 (hD.disjoint_upper i) h h1
      refine (hZ.preimage (f := fun ζ : ℂ => (ζ.re, ζ.im)) fun ζ _ ξ _ h => Complex.ext
        (congrArg Prod.fst h) (congrArg Prod.snd h)).subset fun ζ hζ => ?_
      exact not_not.1 fun h => hζ.2 (h1 ζ hζ.1 h)
    exists_limit := by
      rintro ς (rfl | rfl)
      · refine ⟨y, (hlim hyT).1, (hlim hyT).2, fun U hU => ?_⟩
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hu hU
        exact ⟨R, fun ζ hζ h => hR ⟨⟨hζ.1.le, hζ.2.le⟩, by simpa using h.le⟩⟩
      · refine ⟨x, (hlim hxT).1, (hlim hxT).2, fun U hU => ?_⟩
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu hU
        exact ⟨R, fun ζ hζ h => by
          simpa using hR (x := (ζ.re, -ζ.im)) ⟨⟨hζ.1.le, hζ.2.le⟩, by simpa using h.le⟩⟩ }

end SeibergWitten.HeegaardPlug
