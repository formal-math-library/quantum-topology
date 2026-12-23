/-
The orbifold atlas of the moduli space from charts that lift families of smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The atlas of the moduli space

Suppose that at every stable curve there is a chart with the automorphism groups as stabilisers in
whose domain ball families of smooth curves centre in every nonempty open set and which lifts
every ball family holomorphically through every preimage of its centre.  Then these charts are an
orbifold atlas, weighted by the orders of the automorphism groups, in which every local universal
family lifts holomorphically into the chart at its centre.

## Main results

* `OrbifoldChart.exists_injOn`: a chart map is injective on an open subset of every open set.
* `isCompatible_of_lift`, `exists_isOrbifoldAtlas_of`, `exists_isOrbifoldAtlas`.
* `IsOrbifoldAtlas.exists_lift`: the lifts of local universal families.
-/

open Set Filter Topology Metric Function

noncomputable section

namespace StableMappingClass.Moduli

universe u

variable {d : ℕ} {X : Type u} [TopologicalSpace X]

/-- A chart map is injective on a nonempty open subset of every nonempty open set: off the fixed
spaces of the elements acting nontrivially. -/
theorem OrbifoldChart.exists_injOn (c : OrbifoldChart d X) {U : Set (Fin d → ℂ)}
    (hU : U ⊆ c.source) (hUo : IsOpen U) (hne : U.Nonempty) :
    ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧ InjOn c.toFun W := by
  classical
  have := Fintype.ofFinite c.G
  -- a point which is moved by every element acting nontrivially
  obtain ⟨F, hF⟩ : ∃ F : c.G → Submodule ℂ (Fin d → ℂ),
      F = fun γ => LinearMap.ker ((c.act γ).toLinearEquiv.toLinearMap - LinearMap.id) := ⟨_, rfl⟩
  have hmemF : ∀ γ v, v ∈ F γ ↔ c.act γ v = v := fun γ v => by
    simp [hF, sub_eq_zero]
  obtain ⟨v₀, hv₀U, hv₀⟩ : ∃ v₀ ∈ U, ∀ γ, c.act γ v₀ = v₀ → ∀ v, c.act γ v = v := by
    have hdense : Dense (⋂ γ, {v : Fin d → ℂ | v ∈ F γ → F γ = ⊤}) := by
      refine dense_iInter_of_isOpen (fun γ => ?_) fun γ => ?_
      · by_cases h : F γ = ⊤
        · simp [h]
        · simp only [h, imp_false]
          exact ((F γ).closed_of_finiteDimensional).isOpen_compl
      · by_cases h : F γ = ⊤
        · simp [h]
        · simp only [h, imp_false]
          refine interior_eq_empty_iff_dense_compl.1 (eq_empty_iff_forall_notMem.2 fun v hv => h ?_)
          exact (F γ).eq_top_of_nonempty_interior' ⟨v, hv⟩
    obtain ⟨v₀, hv₀⟩ := hdense.inter_open_nonempty U hUo hne
    exact ⟨v₀, hv₀.1, fun γ hγ v => (hmemF γ v).1
      ((mem_iInter.1 hv₀.2 γ ((hmemF γ v₀).2 hγ)).symm ▸ Submodule.mem_top)⟩
  -- near it the others move every point away
  have hev : ∀ γ, ∀ᶠ p in 𝓝 (v₀, v₀), c.act γ p.1 = p.2 → ∀ v, c.act γ v = v := fun γ => by
    by_cases h : c.act γ v₀ = v₀
    · exact Eventually.of_forall fun p _ => hv₀ γ h
    · have hne' : ∀ᶠ p : (Fin d → ℂ) × (Fin d → ℂ) in 𝓝 (v₀, v₀), c.act γ p.1 ≠ p.2 := by
        refine (isOpen_ne_fun ?_ continuous_snd).eventually_mem (show c.act γ v₀ ≠ v₀ from h)
        exact (c.act γ).continuous.comp continuous_fst
      exact hne'.mono fun p hp h' => absurd h' hp
  obtain ⟨N₁, hN₁, N₂, hN₂, hN⟩ := mem_nhds_prod_iff.1 (eventually_all.2 hev)
  obtain ⟨W, hW, hWo, hv₀W⟩ := _root_.mem_nhds_iff.1 (inter_mem hN₁ hN₂)
  refine ⟨W ∩ U, inter_subset_right, hWo.inter hUo, ⟨v₀, hv₀W, hv₀U⟩, fun v hv w hw hvw => ?_⟩
  obtain ⟨γ, hγ⟩ := (c.eq_iff v (hU hv.2) w (hU hw.2)).1 hvw
  exact (hN (mk_mem_prod (hW hv.1).1 (hW hw.1).2) γ hγ v).symm.trans hγ

variable {g n : ℕ}

/-- Every ball family of smooth curves lifts holomorphically into the chart through every preimage
of its centre. -/
def LiftsFamilies (c : OrbifoldChart d (StableNodalCurve.Moduli g n)) : Prop :=
  ∀ B : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n, StableNodalCurve.IsBallFamily d B →
    ∀ v ∈ c.source, c.toFun v = StableNodalCurve.Moduli.mk (B ⟨0, mem_ball_self one_pos⟩) →
      ∃ ρ > (0 : ℝ), ∃ ψ : (Fin d → ℂ) → Fin d → ℂ, DifferentiableOn ℂ ψ (ball 0 ρ) ∧
        MapsTo ψ (ball 0 ρ) c.source ∧ ψ 0 = v ∧
        ∀ b (hb : b ∈ ball (0 : Fin d → ℂ) 1), b ∈ ball (0 : Fin d → ℂ) ρ →
          c.toFun (ψ b) = StableNodalCurve.Moduli.mk (B ⟨b, hb⟩)

/-- Ball families of smooth curves centre in every nonempty open subset of the domain. -/
def HasFamilies (c : OrbifoldChart d (StableNodalCurve.Moduli g n)) : Prop :=
  ∀ V ⊆ c.source, IsOpen V → V.Nonempty → ∃ v₀, ∃ r > (0 : ℝ), ball v₀ r ⊆ V ∧
    ∃ B : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n, StableNodalCurve.IsBallFamily d B ∧
      ∀ b, StableNodalCurve.Moduli.mk (B b) = c.toFun (v₀ + (r : ℂ) • (b : Fin d → ℂ))

/-- In suitable coordinates on the domain the curves with nodes lie on finitely many hyperplanes
through the origin. -/
def HasNodalHyperplanes (c : OrbifoldChart d (StableNodalCurve.Moduli g n)) : Prop :=
  ∃ (e : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)) (L : Finset ((Fin d → ℂ) →L[ℂ] ℂ)),
    c.source ⊆ e.source ∧ (∀ l ∈ L, l ≠ 0) ∧
      ∀ v ∈ c.source, (∀ l ∈ L, l (e v) ≠ 0) → ∀ C,
        StableNodalCurve.Moduli.mk C = c.toFun v → C.nodes = 0

/-- A chart with families and a chart which lifts them are compatible. -/
theorem isCompatible_of_lift {c c' : OrbifoldChart d (StableNodalCurve.Moduli g n)}
    (hc : HasFamilies c) (hc' : LiftsFamilies c') : c.IsCompatible c' := by
  intro U hU hUo hne hmaps
  obtain ⟨W, hWU, hWo, hWne, hinj⟩ := c.exists_injOn hU hUo hne
  obtain ⟨v₀, r, hr, hball, B, hB, hBeq⟩ := hc W (hWU.trans hU) hWo hWne
  obtain ⟨v, hv, hv'⟩ := hmaps (hWU (hball (mem_ball_self hr)))
  obtain ⟨ρ, hρ, ψ, hψd, hψm, -, hψ⟩ := hc' B hB v hv (by rw [hBeq, hv']; simp)
  set δ := min (r * ρ) r
  have hδ : 0 < δ := lt_min (mul_pos hr hρ) hr
  obtain ⟨A, hA⟩ : ∃ A : (Fin d → ℂ) → Fin d → ℂ, A = fun w => (r : ℂ)⁻¹ • (w - v₀) := ⟨_, rfl⟩
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hAball : ∀ w ∈ ball v₀ δ, A w ∈ ball (0 : Fin d → ℂ) ρ ∧ A w ∈ ball (0 : Fin d → ℂ) 1 ∧
      v₀ + (r : ℂ) • A w = w := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    have hn : ‖A w‖ = ‖w - v₀‖ / r := by
      simp [hA, norm_smul, abs_of_pos hr, div_eq_inv_mul]
    refine ⟨?_, ?_, by simp [hA, smul_inv_smul₀ hr']⟩
    · rw [mem_ball_zero_iff, hn, div_lt_iff₀ hr, mul_comm]
      exact hw.trans_le (min_le_left _ _)
    · rw [mem_ball_zero_iff, hn, div_lt_one hr]
      exact hw.trans_le (min_le_right _ _)
  have hsub : ball v₀ δ ⊆ W := (ball_subset_ball (min_le_right _ _)).trans hball
  refine ⟨ball v₀ δ, hsub.trans hWU, isOpen_ball, nonempty_ball.2 hδ, ψ ∘ A, ?_, ?_, ?_, ?_⟩
  · exact hψd.comp (hA ▸ ((differentiable_id.sub_const v₀).fun_const_smul _).differentiableOn)
      fun w hw => (hAball w hw).1
  · intro w hw w' hw' h
    refine hinj (hsub hw) (hsub hw') ?_
    have e : ∀ w ∈ ball v₀ δ, c.toFun w = c'.toFun (ψ (A w)) := fun w hw => by
      obtain ⟨h₁, h₂, h₃⟩ := hAball w hw
      rw [hψ _ h₂ h₁, hBeq]
      exact congrArg c.toFun h₃.symm
    rw [e w hw, e w' hw']
    exact congrArg c'.toFun h
  · exact fun w hw => hψm (hAball w hw).1
  · intro w hw
    obtain ⟨h₁, h₂, h₃⟩ := hAball w hw
    simp only [comp_apply]
    rw [hψ _ h₂ h₁, hBeq]
    exact congrArg c.toFun h₃

/-- **An atlas of charts with a further property**: if every stable curve has a chart with the
automorphism groups as stabilisers which has and lifts families and has the property `P`, then
such charts form an atlas. -/
theorem exists_isOrbifoldAtlas_of {P : OrbifoldChart d (StableNodalCurve.Moduli g n) → Prop}
    (h : ∀ C : StableNodalCurve g n, ∃ c : OrbifoldChart d (StableNodalCurve.Moduli g n),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      HasFamilies c ∧ LiftsFamilies c ∧ P c) :
    ∃ (weight : StableNodalCurve.Moduli g n → ℕ)
      (chart : StableNodalCurve.Moduli g n → OrbifoldChart d (StableNodalCurve.Moduli g n)),
      IsOrbifoldAtlas weight chart ∧
      (∀ C, C.nodes = 0 → weight (StableNodalCurve.Moduli.mk C) = C.automorphismCount) ∧
      ∀ x, LiftsFamilies (chart x) ∧ P (chart x) := by
  choose rep hrep using exists_mk_eq (g := g) (n := n)
  choose c hc using h
  refine ⟨fun x => Nat.card (automorphisms (rep x)), fun x => c (rep x),
    ⟨fun x => by rw [(hc _).1, hrep], fun x v hv => (hc _).2.1 v hv _ (hrep _),
      fun x y => isCompatible_of_lift (hc _).2.2.1 (hc _).2.2.2.1⟩, fun C hC => ?_,
    fun x => (hc _).2.2.2⟩
  rw [automorphismCount_eq_card hC]
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 (hrep (StableNodalCurve.Moduli.mk C))
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv.permCongr fun σ => ⟨?_, ?_⟩)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, he.symm.trans (ha.trans he), rfl⟩
  · rintro ⟨a, ha, hσ⟩
    refine ⟨_, he.trans (ha.trans he.symm), ?_⟩
    ext x
    simp [biholTrans, biholSymm, hσ, Equiv.permCongr_apply]

/-- In an atlas of charts which lift families the local universal families lift holomorphically
into the charts at their centres. -/
theorem IsOrbifoldAtlas.exists_lift {weight : StableNodalCurve.Moduli g n → ℕ}
    {chart : StableNodalCurve.Moduli g n → OrbifoldChart d (StableNodalCurve.Moduli g n)}
    (h : IsOrbifoldAtlas weight chart) (hlift : ∀ x, LiftsFamilies (chart x))
    (φ : ball (0 : Fin d → ℂ) 1 → StableNodalCurve.Moduli g n)
    (B : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n)
    (hφ : StableNodalCurve.IsLocalFamily (g := g) (n := n) d φ B) :
    ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → Fin d → ℂ) (hU : U ⊆ ball 0 1), IsOpen U ∧
      0 ∈ U ∧ DifferentiableOn ℂ ψ U ∧
      MapsTo ψ U (chart (φ ⟨0, mem_ball_self one_pos⟩)).source ∧
      ∀ b (hb : b ∈ U), (chart (φ ⟨0, mem_ball_self one_pos⟩)).toFun (ψ b) = φ ⟨b, hU hb⟩ := by
  obtain ⟨-, hφ, hB⟩ := hφ
  set x := φ ⟨0, mem_ball_self one_pos⟩ with hx
  obtain ⟨ρ, hρ, ψ, hψd, hψm, -, hψ⟩ := hlift x B hB 0 (chart x).zero_mem
    (by rw [h.apply_zero, hx, hφ])
  refine ⟨ball 0 (min ρ 1), ψ, ball_subset_ball (min_le_right _ _), isOpen_ball,
    mem_ball_self (lt_min hρ one_pos), hψd.mono (ball_subset_ball (min_le_left _ _)),
    fun b hb => hψm (ball_subset_ball (min_le_left _ _) hb), fun b hb => ?_⟩
  rw [hψ b (ball_subset_ball (min_le_right _ _) hb) (ball_subset_ball (min_le_left _ _) hb), hφ]

/-- **The atlas of the moduli space.** -/
theorem exists_isOrbifoldAtlas
    (h : ∀ C : StableNodalCurve g n, ∃ c : OrbifoldChart d (StableNodalCurve.Moduli g n),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      HasFamilies c ∧ LiftsFamilies c) :
    ∃ (weight : StableNodalCurve.Moduli g n → ℕ)
      (chart : StableNodalCurve.Moduli g n → OrbifoldChart d (StableNodalCurve.Moduli g n)),
      IsOrbifoldAtlas weight chart ∧
      (∀ C, C.nodes = 0 → weight (StableNodalCurve.Moduli.mk C) = C.automorphismCount) ∧
      ∀ φ B, StableNodalCurve.IsLocalFamily (g := g) (n := n) d φ B →
        ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → Fin d → ℂ) (hU : U ⊆ ball 0 1), IsOpen U ∧
          0 ∈ U ∧ DifferentiableOn ℂ ψ U ∧
          MapsTo ψ U (chart (φ ⟨0, mem_ball_self one_pos⟩)).source ∧
          ∀ b (hb : b ∈ U), (chart (φ ⟨0, mem_ball_self one_pos⟩)).toFun (ψ b) =
            φ ⟨b, hU hb⟩ := by
  obtain ⟨weight, chart, hatlas, hweight, hlift⟩ := exists_isOrbifoldAtlas_of (P := fun _ => True)
    fun C => (h C).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, trivial⟩
  exact ⟨weight, chart, hatlas, hweight, hatlas.exists_lift fun x => (hlift x).1⟩

end StableMappingClass.Moduli
