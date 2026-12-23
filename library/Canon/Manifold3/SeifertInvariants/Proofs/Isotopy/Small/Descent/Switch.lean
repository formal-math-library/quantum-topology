/-
The switch of the bottom: a band circle with fewer crossings becomes a bottom circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BankTurn
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.AmbientCurves
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.BandHomotopy
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Position

/-!
# The switch

Given blocks with the bottom at the core of a part, with a bottom circle homotopic to a band line
of the part, any circle of the level that is homotopic to a band line is carried from that one by
an isotopy of the level, since two band lines are homotopic. The isotopy extends to the manifold,
so the circle bounds a bottom disc of framed blocks with the same cores.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_framed_of_loopHomotopic`: a circle homotopic to a
  bottom circle is one.
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_framed_of_bandLine`: the switch, given the model.
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_step_of_bandLine`: it lowers the crossings.
-/

open Set Function Topology Surface Complex
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {L A A' D F : Set M}

/-- A closed curve that is homotopic to a constant gives a null homotopic map of the circle. -/
theorem nullhomotopic_of_loopHomotopic {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {x : X}
    (c : C(Circle, X)) (hc : ∀ t, c (Circle.exp (2 * Real.pi * t)) = γ t)
    (h : LoopHomotopic γ fun _ => x) : c.Nullhomotopic := by
  obtain ⟨G, hG, hG0, hG1, hGp⟩ := h
  let P : C(unitInterval × ℝ, unitInterval × Circle) :=
    ⟨fun p => (p.1, Circle.exp p.2), by fun_prop⟩
  have hq : IsQuotientMap P :=
    (IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).isQuotientMap
      (continuous_id.prodMap Circle.exp.continuous)
      (surjective_id.prodMap Circle.exp_surjective)
  let F : C(unitInterval × ℝ, X) :=
    ⟨fun p => G ((p.1 : ℝ), p.2 / (2 * Real.pi)), hG.comp (by fun_prop)⟩
  have hfac : FactorsThrough F P := by
    rintro ⟨s, a⟩ ⟨s', b⟩ h
    simp only [P, ContinuousMap.coe_mk, Prod.mk.injEq, Circle.exp_eq_exp] at h
    obtain ⟨rfl, j, rfl⟩ := h
    have hP : Periodic (fun t => G ((s : ℝ), t)) 1 := hGp _
    show G (_, _) = G (_, _)
    rw [show (b + j * (2 * Real.pi)) / (2 * Real.pi) = b / (2 * Real.pi) + j * 1 by field_simp]
    exact hP.int_mul j _
  refine ⟨x, ⟨⟨hq.lift F hfac, fun z => ?_, fun z => ?_⟩⟩⟩ <;>
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z <;>
    refine (DFunLike.congr_fun (hq.lift_comp F hfac) (_, a)).trans ?_
  · show G (_, _) = _
    rw [Set.Icc.coe_zero, hG0, ← hc]
    congr 2
    field_simp
  · show G (_, _) = _
    rw [Set.Icc.coe_one, hG1]
    rfl

variable [T2Space M] [CompactSpace M]

namespace LevelBlocks

/-- A simple circle of the level homotopic to a framed bottom circle bounds the bottom disc of
framed discs of the same blocks. -/
theorem exists_framed_of_loopHomotopic (X' : LevelBlocks o L A A') (hL : ∃ g, IsOfType L g 0 0)
    {D₀ F₀ : Set M} (hfr : X'.IsFramed D₀ F₀) {γ₀ γ : ℝ → L} (hγ₀c : Continuous γ₀)
    (hγ₀p : Periodic γ₀ 1) (hγ₀i : ∀ s t, γ₀ s = γ₀ t → ∃ j : ℤ, t = s + j)
    (hD₀ : D₀ ∩ L = range fun t => (γ₀ t : M)) (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ j : ℤ, t = s + j) (hhom : LoopHomotopic γ γ₀) :
    ∃ D' F' : Set M, X'.IsFramed D' F' ∧ D' ∩ L ⊆ Subtype.val '' range γ := by
  obtain ⟨gen, hgen⟩ := hL
  have hhomL : LoopHomotopic γ₀ γ := hhom.symm
  -- the circle of a disc is not null homotopic
  have hnull : ∀ x, ¬LoopHomotopic γ₀ fun _ => x := fun x hx => by
    refine hfr.1.1.1.2 ?_
    have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
        Circle.exp.continuous Circle.exp_surjective
    let f : C(ℝ, L) := ⟨fun a => γ₀ (a / (2 * Real.pi)), hγ₀c.comp (by fun_prop)⟩
    have hfac : FactorsThrough f Circle.exp := fun a b h => by
      obtain ⟨j, rfl⟩ := Circle.exp_eq_exp.1 h
      show γ₀ _ = γ₀ _
      rw [show (b + j * (2 * Real.pi)) / (2 * Real.pi) = b / (2 * Real.pi) + j * 1 by field_simp]
      exact hγ₀p.int_mul j _
    have hc : ∀ t, hq.lift f hfac (Circle.exp (2 * Real.pi * t)) = γ₀ t := fun t =>
      (DFunLike.congr_fun (hq.lift_comp f hfac) _).trans (congrArg γ₀ (by field_simp))
    refine ⟨hq.lift f hfac, ((hq.lift f hfac).continuous.isClosedEmbedding ?_).isEmbedding, ?_,
      nullhomotopic_of_loopHomotopic _ hc hx⟩
    · intro z w h
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      obtain ⟨b, rfl⟩ := Circle.exp_surjective w
      have ha := DFunLike.congr_fun (hq.lift_comp f hfac) a
      have hb := DFunLike.congr_fun (hq.lift_comp f hfac) b
      obtain ⟨j, hj⟩ := hγ₀i (a / (2 * Real.pi)) (b / (2 * Real.pi))
        (ha.symm.trans (h.trans hb))
      refine (Circle.exp_eq_exp.2 ⟨j, ?_⟩).symm
      field_simp at hj
      linarith
    · ext y
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨a, rfl⟩ := Circle.exp_surjective z
        refine (hD₀.ge ⟨a / (2 * Real.pi), ?_⟩).1
        exact congrArg Subtype.val (DFunLike.congr_fun (hq.lift_comp f hfac) a).symm
      · intro hy
        obtain ⟨t, ht⟩ := hD₀.le (⟨hy, y.2⟩ : (y : M) ∈ D₀ ∩ L)
        exact ⟨_, (hc t).trans (Subtype.ext ht)⟩
  -- the isotopy of the level, extended
  obtain ⟨H, hHc, hH0, hH1⟩ := Surface.exists_family_of_loopHomotopic hgen
    hγ₀c hγ₀p hγ₀i hγ hγp hinj hnull hhomL
  obtain ⟨k, -, hkH, hkL, -, -, hkF⟩ := X'.exists_move H hHc hH0
  refine ⟨k '' D₀, k '' F₀, hkF _ _ hfr, ?_⟩
  -- the new bottom circle is the given one
  rintro _ ⟨⟨x, hxD, rfl⟩, hxL⟩
  have hxL' : x ∈ L := by
    rw [← hkL] at hxL
    exact k.injective.mem_set_image.1 hxL
  obtain ⟨t, ht⟩ := hD₀.le ⟨hxD, hxL'⟩
  obtain ⟨s, hs⟩ := hH1.le ⟨γ₀ t, ⟨t, rfl⟩, rfl⟩
  refine ⟨γ s, mem_range_self s, ?_⟩
  exact ((congrArg Subtype.val hs).trans (hkH (γ₀ t)).symm).trans (congrArg k ht)

/-- **The switch.** Suppose other blocks with the same cores have a framed bottom disc on a line
of a frame of `X` homotopic off the spots to a band line. Then a circle of the level homotopic to a
band line bounds the bottom disc of such blocks. -/
theorem exists_framed_of_bandLine {E E' : Set M} (X : LevelBlocks o L A A')
    (hL : ∃ g, IsOfType L g 0 0) (Φ : LevelFrame L A A' D F X.α X.β) {i : Fin 3} (hi : i ≠ 0)
    {d : ℤ}
    (hmodel : ∃ (X' : LevelBlocks o L A A') (D₀ F₀ : Set M) (g₀ g₂ : ℝ → ℂ),
      X'.IsReady E E' ∧ X'.CoresIn X ∧ X'.IsFramed D₀ F₀ ∧
        (∀ s t, ∀ m n : ℤ, g₀ t = g₀ s + (m + n * I) → ∃ j : ℤ, t = s + j) ∧
        IsPeriodicHomotopy spots (X.β 0 + X.α 0 * I) g₀ g₂ ∧
        IsBandLine i d (X.β 0 + X.α 0 * I) g₂ ∧ D₀ ∩ L = range (Φ.chart ∘ g₀))
    {γ : ℝ → L} (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ j : ℤ, t = s + j) {g₁ : ℝ → ℂ}
    (hg₁ : IsBandLine i d (X.β 0 + X.α 0 * I) g₁) {γ₁ : ℝ → L}
    (hγ₁ : ∀ t, (γ₁ t : M) = Φ.chart (g₁ t)) (hhom : LoopHomotopic γ γ₁) :
    ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
      X'.IsFramed D' F' ∧ D' ∩ L ⊆ Subtype.val '' range γ := by
  obtain ⟨X', D₀, F₀, g₀, g₂, hX', hcores, hfr, hsimple, hh₀, hg₂, hD₀⟩ := hmodel
  set v : ℂ := X.β 0 + X.α 0 * I with hv
  have hcop : IsCoprime (X.β 0) (X.α 0) := (X.blocks.isCoprime 0).symm
  have hmono := spots_subset_barriers hi d
  have hoff₂ : ∀ t, g₂ t ∉ spots := fun t h => hg₂.notMem t (hmono h)
  obtain ⟨G₀, hG₀c, hG₀0, -, hG₀p, hG₀S⟩ := id hh₀
  have hoff₀ : ∀ t, g₀ t ∉ spots := fun t => hG₀0 t ▸ hG₀S 0 t
  have hper₀ : ∀ t, g₀ (t + 1) = g₀ t + (X.β 0 + X.α 0 * I) := fun t => by
    rw [← hG₀0, ← hG₀0, hG₀p]
  have hg₀c : Continuous g₀ := (hG₀c.comp (Continuous.prodMk_right 0)).congr hG₀0
  -- in the level
  let γ₀ : ℝ → L := fun t => ⟨Φ.chart (g₀ t), (Φ.chart_mem (hoff₀ t)).1⟩
  have hγ₀c : Continuous γ₀ := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y =>
    (Φ.continuousAt_chart (hoff₀ y)).comp hg₀c.continuousAt) _
  have hγ₀i : ∀ s t, γ₀ s = γ₀ t → ∃ j : ℤ, t = s + j := fun s t h => by
    obtain ⟨a, b, hab⟩ :=
      (Φ.chart_eq_iff _ (hoff₀ s) _ (hoff₀ t)).1 (congrArg Subtype.val h)
    exact hsimple s t a b hab
  have hγ₀p : Periodic γ₀ 1 := fun t => Subtype.ext (by
    show Φ.chart (g₀ (t + 1)) = Φ.chart (g₀ t)
    rw [hper₀, Φ.chart_add_lattice (hoff₀ t)])
  -- the circle is homotopic to the one of the model, as two band lines are
  obtain ⟨m, n, G, hGc, hG0, hG1, hGp, hGS⟩ := hg₁.exists_homotopy hi hcop hg₂
  let γ₂ : ℝ → L := fun t => ⟨Φ.chart (g₂ t), (Φ.chart_mem (hoff₂ t)).1⟩
  have hγ₁₂ : LoopHomotopic γ₁ γ₂ := Φ.loopHomotopic_chart
    ⟨G, hGc, hG0, hG1, hGp, fun s t h => hGS s t (hmono h)⟩ hγ₁ fun t => by
      rw [Φ.chart_add_lattice (hoff₂ t)]
  have hγ₂₀ : LoopHomotopic γ₂ γ₀ :=
    Φ.loopHomotopic_chart hh₀.symm (fun _ => rfl) fun _ => rfl
  obtain ⟨D', F', h', hsub⟩ := X'.exists_framed_of_loopHomotopic hL hfr hγ₀c hγ₀p hγ₀i hD₀ hγ hγp
    hinj ((hhom.trans hγ₁₂).trans hγ₂₀)
  exact ⟨X', D', F', hX', hcores, h', hsub⟩

/-- **The switch.** Suppose other blocks with the same cores have a framed bottom disc on a line
of a frame of `X` homotopic off the spots to a band line. Then a circle of the level homotopic to a
band line with fewer crossings with `E` lowers the number. -/
theorem exists_step_of_bandLine {E E' : Set M} (X : LevelBlocks o L A A')
    (hL : ∃ g, IsOfType L g 0 0) (Φ : LevelFrame L A A' D F X.α X.β) {i : Fin 3} (hi : i ≠ 0)
    {d : ℤ}
    (hmodel : ∃ (X' : LevelBlocks o L A A') (D₀ F₀ : Set M) (g₀ g₂ : ℝ → ℂ),
      X'.IsReady E E' ∧ X'.CoresIn X ∧ X'.IsFramed D₀ F₀ ∧
        (∀ s t, ∀ m n : ℤ, g₀ t = g₀ s + (m + n * I) → ∃ j : ℤ, t = s + j) ∧
        IsPeriodicHomotopy spots (X.β 0 + X.α 0 * I) g₀ g₂ ∧
        IsBandLine i d (X.β 0 + X.α 0 * I) g₂ ∧ D₀ ∩ L = range (Φ.chart ∘ g₀))
    {γ : ℝ → L} (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ j : ℤ, t = s + j) {g₁ : ℝ → ℂ}
    (hg₁ : IsBandLine i d (X.β 0 + X.α 0 * I) g₁) {γ₁ : ℝ → L}
    (hγ₁ : ∀ t, (γ₁ t : M) = Φ.chart (g₁ t)) (hhom : LoopHomotopic γ γ₁)
    (hlt : (Subtype.val '' range γ ∩ E).encard < (D ∩ E ∩ L).encard) :
    ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
      X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard := by
  obtain ⟨X', D', F', hX', hcores, hfr, hsub⟩ :=
    X.exists_framed_of_bandLine hL Φ hi hmodel hγ hγp hinj hg₁ hγ₁ hhom
  exact ⟨X', D', F', hX', hcores, hfr, (encard_le_encard
    (s := D' ∩ E ∩ L) (t := Subtype.val '' range γ ∩ E) fun y hy =>
    ⟨hsub ⟨hy.1.1, hy.2⟩, hy.1.2⟩).trans_lt hlt⟩

end LevelBlocks

end Manifold3.SeifertIsotopy

end
