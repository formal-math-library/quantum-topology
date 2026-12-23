import Canon.Lemmas.Skein.SLnCut.VertexAngles
import Canon.Lemmas.Skein.SLnCut.VertexPath

/-!
# All vertices of a window become standard

Each vertex of the levels of a window follows a path to standard position.  Standard vertices stay
standard under small shifts.

## Main results

* `Skein.SLnCut.IsSweepWindow.exists_isStandardVertices`: the steps.
* `Skein.SLnCut.IsSweepWindow.eventually_isStandardVertices`: small shifts keep standard vertices.
-/

open scoped Manifold ContDiff Topology
open Set Filter Relation

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ} [FiniteDimensional ℝ E] [T2Space S]
  {o : Manifold.Orientation I S} {A : Set S}
  {ech : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : Coords → S × ℝ} {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)} {T : Set (ℝ × ℝ)}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {d d' : ℝ}

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] [T2Space S] in
/-- The sign of an end squares to `1`. -/
theorem endSign_mul_self (b : Bool) : endSign b * endSign b = 1 := by
  cases b <;> norm_num [endSign, endTime]

variable (hw : IsSweepWindow o A ech ψ χ U K)
include hw

/-- **One vertex becomes standard**, by steps which change nothing at the other ends. -/
theorem IsSweepWindow.exists_standard_at (hT : T.Finite) (hgood : IsSweepGood n A ψ χ K T c e)
    (x : Fin nE × Bool) {q₀ : Coords} (hq₀ : q₀ ∈ U) (hx : (endFrame e x).proj = ψ q₀) :
    ∃ c' e', ReflTransGen (SweepStep n A ψ χ K T) (c, e) (c', e') ∧
      IsSweepGood n A ψ χ K T c' e' ∧ IsVertexChange ψ q₀ e e' ∧ ∀ y ∈ endsAt e (ψ q₀),
        IsNearlyVertical (fibreCoord ψ (endFrame e' y).proj (endFrame e' y).2) ∧
        IsForward (outCoord ψ e' y) ∧ ∀ z ∈ endsAt e (ψ q₀), z ≠ y →
          IsAscending (outCoord ψ e' y) (outCoord ψ e' z) := by
  set Y := endsAt e (ψ q₀)
  have hxY : x ∈ Y := hx
  -- a rotation as a path
  have hrot : ∀ {i j : Fin 3}, i ≠ j → ∀ (α : ℝ) (c₁ : Fin nC → ℝ → _)
      (e₁ : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (F : Coords) (v : Fin nE × Bool → Coords), IsSweepGood n A ψ χ K T c₁ e₁ →
      endsAt e₁ (ψ q₀) = Y → HasConfig ψ q₀ e₁ (F, v) →
      ∃ c₂ e₂, ReflTransGen (SweepStep n A ψ χ K T) (c₁, e₁) (c₂, e₂) ∧
        IsSweepGood n A ψ χ K T c₂ e₂ ∧ IsVertexChange ψ q₀ e₁ e₂ ∧
        HasConfig ψ q₀ e₂ (planeRotation i j α F, fun y => planeRotation i j α (v y)) := by
    intro i j hij α c₁ e₁ F v hg hY hcf
    have hx₁ : (endFrame e₁ x).proj = ψ q₀ := hY.ge hxY
    have hc₀ : IsVertexConfig Y F v := by
      have h := hw.isVertexConfig hg.1 hx₁
      rw [hY, (hcf x hx₁).1] at h
      exact h.congr fun y hy => (hcf y (hY.ge hy)).2
    have h := hw.exists_sweepSteps_path hT hq₀ hg
      (p := fun u => (planeRotation i j (u * α) F, fun y => planeRotation i j (u * α) (v y)))
      (((continuous_planeRotation i j F).comp (continuous_id.mul continuous_const)).prodMk
        (continuous_pi fun y => (continuous_planeRotation i j (v y)).comp
          (continuous_id.mul continuous_const))).continuousOn
      (fun u _ => hY ▸ hc₀.map (planeRotation i j (u * α)) (injective_planeRotation hij _))
      (by simpa only [zero_mul, planeRotation_zero] using hcf)
    simpa only [one_mul] using h
  set F₀ := fibreCoord ψ (endFrame e x).proj (endFrame e x).2
  have hcf₀ : HasConfig ψ q₀ e (F₀, endCoord ψ e) := fun y hy => by
    rw [(hw.eq_of_mem_endsAt hgood.1 hx hy).2]
    exact ⟨rfl, rfl⟩
  obtain ⟨c₁, e₁, hr₁, hg₁, hch₁, hcf₁⟩ :=
    hrot (by decide : (0 : Fin 3) ≠ 1) (-Complex.arg ⟨F₀ 0, F₀ 1⟩) c e F₀ _ hgood rfl hcf₀
  set F₁ := planeRotation 0 1 (-Complex.arg ⟨F₀ 0, F₀ 1⟩) F₀
  obtain ⟨c₂, e₂, hr₂, hg₂, hch₂, hcf₂⟩ := hrot (by decide : (2 : Fin 3) ≠ 0)
    (-Complex.arg ⟨F₁ 2, F₁ 0⟩) c₁ e₁ F₁ _ hg₁ (hch₁.endsAt_eq _) hcf₁
  have hY₂ : endsAt e₂ (ψ q₀) = Y := (hch₁.trans hch₂).endsAt_eq _
  have hx₂ : (endFrame e₂ x).proj = ψ q₀ := hY₂.ge hxY
  set F₂ := planeRotation 2 0 (-Complex.arg ⟨F₁ 2, F₁ 0⟩) F₁
  have hconf₂ : IsVertexConfig Y F₂ (endCoord ψ e₂) := by
    have h := hw.isVertexConfig hg₂.1 hx₂
    rwa [hY₂, (hcf₂ x hx₂).1] at h
  obtain ⟨h20, h22⟩ := planeRotation_arg (by decide : (2 : Fin 3) ≠ 0) F₁
  set a := ‖(⟨F₁ 2, F₁ 0⟩ : ℂ)‖
  have hF₂ : F₂ = a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext k
    fin_cases k
    · simpa using h20
    · show planeRotation 2 0 _ F₁ 1 = _
      rw [planeRotation_apply]
      simpa using (planeRotation_arg (by decide : (0 : Fin 3) ≠ 1) F₀).1
    · simpa using h22
  have ha : 0 < a := lt_of_le_of_ne (norm_nonneg _) fun h0 => (hconf₂ x hxY).1.ne_zero 1 (by
    show F₂ = 0
    rw [hF₂, ← h0, zero_smul])
  rw [hF₂] at hconf₂
  have hs : ∀ y ∈ Y, endSign y.2 = endSign x.2 := fun y hy => by
    rw [(hw.eq_of_mem_endsAt hgood.1 hx hy).1]
  set σ := endSign x.2
  have hσ : σ * σ = 1 := endSign_mul_self x.2
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  obtain ⟨p, hp, hp0, hpc, hpf, hpa⟩ := (hconf₂.smul hσ0).exists_path_standard ha
  have hcont : Continuous fun u : ℝ =>
      (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), fun y => σ • p u y) :=
    continuous_const.prodMk (continuous_pi fun y =>
      ((continuous_apply y).comp hp).const_smul σ)
  obtain ⟨c₃, e₃, hr₃, hg₃, hch₃, hcf₃⟩ := hw.exists_sweepSteps_path hT hq₀ hg₂
    (p := fun u => (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), fun y => σ • p u y))
    hcont.continuousOn
    (fun u hu => by rw [hY₂]; exact (hpc u hu).smul hσ0)
    (fun y hy => ⟨(hcf₂ y hy).1.trans hF₂, by
      show endCoord ψ e₂ y = σ • p 0 y
      rw [hp0 y (hY₂ ▸ hy), smul_smul, hσ, one_smul]⟩)
  have hY₃ : endsAt e₃ (ψ q₀) = Y := (hch₃.endsAt_eq _).trans hY₂
  have hout : ∀ y ∈ Y, outCoord ψ e₃ y = p 1 y := fun y hy => by
    rw [outCoord, (hcf₃ y (hY₃.ge hy)).2, hs y hy]
    show σ • σ • p 1 y = p 1 y
    rw [smul_smul, hσ, one_smul]
  refine ⟨c₃, e₃, (hr₁.trans hr₂).trans hr₃, hg₃, (hch₁.trans hch₂).trans hch₃,
    fun y hy => ⟨?_, ?_, fun z hz hzy => ?_⟩⟩
  · rw [(hcf₃ y (hY₃.ge hy)).1]
    simp [IsNearlyVertical, ha]
  · rw [hout y hy]
    exact hpf y hy
  · rw [hout y hy, hout z hz]
    exact hpa y hy z hz hzy

/-- **All vertices become standard.**  By steps all vertices at the levels become standard. -/
theorem IsSweepWindow.exists_isStandardVertices (hT : T.Finite)
    (hgood : IsSweepGood n A ψ χ K T c e) (d : ℝ) :
    ∃ c' e', ReflTransGen (SweepStep n A ψ χ K T) (c, e) (c', e') ∧
      IsSweepGood n A ψ χ K T c' e' ∧ IsStandardVertices ψ U d e' := by
  classical
  suffices key : ∀ Z : Finset (Fin nE × Bool), (∀ y ∈ Z, (endFrame e y).proj ∈ ψ '' U) →
      ∃ c' e', ReflTransGen (SweepStep n A ψ χ K T) (c, e) (c', e') ∧
        IsSweepGood n A ψ χ K T c' e' ∧ (∀ y, (endFrame e' y).proj = (endFrame e y).proj) ∧
        ∀ y ∈ Z, IsNearlyVertical (fibreCoord ψ (endFrame e' y).proj (endFrame e' y).2) ∧
          IsForward (outCoord ψ e' y) ∧ ∀ z, (endFrame e' z).proj = (endFrame e' y).proj →
            z ≠ y → IsAscending (outCoord ψ e' y) (outCoord ψ e' z) by
    obtain ⟨c', e', hr, hg, hsame, h⟩ := key (Finset.univ.filter fun y =>
      (endFrame e y).proj ∈ ψ '' U) fun y hy => (Finset.mem_filter.1 hy).2
    have hmem : ∀ y, InLevels ψ U d (endFrame e' y).proj →
        y ∈ Finset.univ.filter fun y => (endFrame e y).proj ∈ ψ '' U := fun y hy =>
      Finset.mem_filter.2 ⟨Finset.mem_univ y, hsame y ▸ hy.1⟩
    exact ⟨c', e', hr, hg, fun y hy => (h y (hmem y hy)).1, fun y hy => (h y (hmem y hy)).2.1,
      fun y z hy => (h y (hmem y hy)).2.2 z⟩
  intro Z hZ
  induction Z using Finset.induction_on with
  | empty => exact ⟨c, e, .refl, hgood, fun _ => rfl, by simp⟩
  | insert x Z _ ih =>
    obtain ⟨c₁, e₁, hr₁, hg₁, hsame, hZ₁⟩ := ih fun y hy => hZ y (Finset.mem_insert_of_mem hy)
    obtain ⟨q₀, hq₀, hqx⟩ := hZ x (Finset.mem_insert_self x Z)
    have hx₁ : (endFrame e₁ x).proj = ψ q₀ := (hsame x).trans hqx.symm
    obtain ⟨c₂, e₂, hr₂, hg₂, hch, hY⟩ := hw.exists_standard_at hT hg₁ x hq₀ hx₁
    refine ⟨c₂, e₂, hr₁.trans hr₂, hg₂, fun y => (hch.proj y).trans (hsame y), fun y hy => ?_⟩
    by_cases hyY : y ∈ endsAt e₁ (ψ q₀)
    · obtain ⟨h1, h2, h3⟩ := hY y hyY
      refine ⟨h1, h2, fun z hz => h3 z ?_⟩
      rw [hch.proj, hch.proj] at hz
      exact Eq.trans hz hyY
    · have hyZ : y ∈ Z := by
        rcases Finset.mem_insert.1 hy with rfl | h
        exacts [absurd hx₁ hyY, h]
      obtain ⟨h1, h2, h3⟩ := hZ₁ y hyZ
      have hout : ∀ z ∉ endsAt e₁ (ψ q₀), outCoord ψ e₂ z = outCoord ψ e₁ z := fun z hz => by
        rw [outCoord, outCoord, hch.velocity z hz]
      refine ⟨by rw [hch.frame y hyY]; exact h1, by rw [hout y hyY]; exact h2, fun z hz hzy => ?_⟩
      rw [hch.proj, hch.proj] at hz
      rw [hout y hyY, hout z fun h => hyY (Eq.trans hz.symm h)]
      exact h3 z hz hzy

/-- **Small shifts keep standard vertices** and are steps. -/
theorem IsSweepWindow.eventually_isStandardVertices
    (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source) (hT : T.Finite)
    (hTd : ∀ a ∈ T, ∃ Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x)
    (hgood : IsSweepGood n A ψ χ K T c e) (hd : d' < d)
    (hmargin : ∀ q ∈ tsupport χ, ψ q ∈ K → |q 0| ≤ d → q ∈ U) {G : Coords → Coords}
    (hG : ContDiff ℝ ∞ G) (hstd : IsStandardVertices ψ U d e) :
    ∀ᶠ v in 𝓝 (0 : ℝ), SweepStep n A ψ χ K T (c, e)
        (moved (sweepShift ψ χ G v) c, moved (sweepShift ψ χ G v) e) ∧
      IsStandardVertices ψ U d' (moved (sweepShift ψ χ G v) e) ∧
      ∀ p ∈ K, InLevels ψ U d' (sweepShift ψ χ G v p) → InLevels ψ U d p ∧
        fibreInv ψ (sweepShift ψ χ G v p) = fibreInv ψ p + v • G (fibreInv ψ p) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hb : ∀ y : Fin nE × Bool, endTime y.2 ∈ Icc (0 : ℝ) 1 := fun y => by
    cases y.2 <;> simp [endTime]
  set L : Fin nE × Bool → Coords →L[ℝ] Coords := fun y =>
    fderiv ℝ G (fibreInv ψ (endFrame e y).proj)
  set F : Fin nE × Bool → Coords := fun y => fibreCoord ψ (endFrame e y).proj (endFrame e y).2
  set O : Fin nE × Bool → Coords := outCoord ψ e
  have hc : ∀ w : Coords, ∀ y, Continuous fun v : ℝ => w + v • L y w := fun w y =>
    continuous_const.add (continuous_id.smul continuous_const)
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ y, InLevels ψ U d (endFrame e y).proj →
      IsNearlyVertical (F y + v • L y (F y)) ∧ IsForward (O y + v • L y (O y)) ∧
      ∀ z, (endFrame e z).proj = (endFrame e y).proj → z ≠ y →
        IsAscending (O y + v • L y (O y)) (O z + v • L z (O z)) := by
    refine eventually_all.2 fun y => eventually_imp_distrib_left.2 fun hy => ?_
    refine ((hc _ y).continuousAt.eventually (isOpen_setOf_isNearlyVertical.mem_nhds ?_)).and
      (((hc _ y).continuousAt.eventually (isOpen_setOf_isForward.mem_nhds ?_)).and
        (eventually_all.2 fun z => eventually_imp_distrib_left.2 fun hz =>
          eventually_imp_distrib_left.2 fun hzy =>
          ((hc _ y).prodMk (hc _ z)).continuousAt.eventually
            (isOpen_setOf_isAscending.mem_nhds (x := (_, _)) ?_)))
    · simpa [F] using hstd.framing y hy
    · simpa [O] using hstd.forward y hy
    · simpa [O] using hstd.ascending y z hy hz hzy
  filter_upwards [hw.eventually_sweepStep hchart hT hTd hgood hG,
    hw.eventually_inLevels hG hd hmargin, hw.eventually_exists_diffeomorph hG, hF]
    with v hstep hlev hdiff hv
  obtain ⟨Φ, hΦ, -⟩ := hdiff
  have hin : ∀ y, InLevels ψ U d' (endFrame (moved (sweepShift ψ χ G v) e) y).proj →
      InLevels ψ U d (endFrame e y).proj := fun y hy =>
    (hlev (endFrame e y).proj (interior_subset (hgood.2.1
      (mem_fst_webFrames_iff.2 (.inr ⟨y.1, endTime y.2, hb y, rfl⟩)))) hy).1
  have hout : ∀ y, InLevels ψ U d (endFrame e y).proj →
      outCoord ψ (moved (sweepShift ψ χ G v) e) y = O y + v • L y (O y) := fun y hy => by
    have h : endCoord ψ (moved (sweepShift ψ χ G v) e) y =
        endCoord ψ e y + v • L y (endCoord ψ e y) :=
      hw.curveCoord_moved hG v (hgood.1.2.1 y.1).1 hud (hb y) hy.1
    simp only [O, outCoord, h, smul_add, map_smul, smul_comm (endSign y.2) v]
  refine ⟨hstep, ⟨fun y hy => ?_, fun y hy => ?_, fun y z hy hz hzy => ?_⟩, hlev⟩
  · have h := hw.fibreCoord_moved hG v e y.1 (endTime y.2) (hin y hy).1
    exact (congrArg IsNearlyVertical h).mpr (hv y (hin y hy)).1
  · rw [hout y (hin y hy)]
    exact (hv y (hin y hy)).2.1
  · have hz' : (endFrame e z).proj = (endFrame e y).proj := Φ.injective (by
      show Φ (endFrame e z).proj = Φ (endFrame e y).proj
      rw [hΦ]
      exact hz)
    rw [hout y (hin y hy), hout z (hz' ▸ hin y hy)]
    exact (hv y (hin y hy)).2.2 z hz' hzy

end Skein.SLnCut
