import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FramingReparam
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalTimes
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.UpperTimePath
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.WideGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CellAdjoints

/-!
# Every cell of framed bordisms is joined to a normal cell

A vertex on a wide grid is pulled back along squeezes of its times, direction by direction and at
last in the free directions. This makes the family the same at related times. Its framing is then
made the same by moving each point inside its class, and the intervals shrink to the bands.

## Main results

* `Canon.Bordism.exists_isNormalCell`: every vertex at `cell j n` is joined to a normal cell.
-/

open CategoryTheory Opposite Set Simplicial Filter
open scoped ContDiff Topology
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

namespace Canon.Bordism

variable {n : ℕ}

section Squeeze

variable {m₀ : ℕ} {k : Fin n → ℕ} {c : SimplexCategory}
  {σ : StructuredFamily (framingStructure n) m₀ k c} {q : ℝ} {m : Fin n} {a b : ℝ → ℝ}
  {C : Set ℝ}

/-- Squeezing is a change of the times from `m` on along which a family on a wide grid pulls back,
when the weights vanish off a closed set over which the family surjects onto those times. -/
theorem isUpperTimeChange_squeezeTime (hI : σ.family.intervals.IsWide q) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hw : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ a x + b x ≤ 1) (hC : IsClosed C)
    (hzero : ∀ x ∉ C, a x = 0 ∧ b x = 0) (U : C(TopologicalSimplex c.len, unitInterval))
    (hsurj : ∀ p ∈ timePullback (fun x ↦ squeezeTime m a b (U x.2) x.1) σ.family.intervals
      σ.family.total, p.1.2 m ∈ C → SurjectsOntoTimesFrom (verticalTangent σ.family.total
        (timePoint (fun x ↦ squeezeTime m a b (U x.2) x.1) p)) m) :
    IsUpperTimeChange (fun x ↦ squeezeTime m a b (U x.2) x.1) m σ.family.intervals
      σ.family.intervals σ.family.total where
  smooth := IsSmoothAlongFibres.of_contDiff_param (contDiff_squeezeTime ha hb)
    (continuous_subtype_val.comp U.continuous) univ
  mapsTo x hx := by
    rw [hI.mem_box_iff] at hx ⊢
    exact squeezeTime_mem_Ioo (U x.2).2 (hw _).1 (hw _).2.1 (hw _).2.2 hx
  apply_of_lt _ j hj := squeezeTime_of_lt hj
  congr x y hxy h j hj := by
    rw [hxy]
    exact squeezeTime_congr h hj
  surjects_or_translation p hp := by
    by_cases hm : p.1.2 m ∈ C
    · exact Or.inl (hsurj p hp hm)
    have hout : ∀ᶠ x in 𝓝 (timeParam p), x.1 m ∉ C :=
      (((continuous_apply m).comp continuous_fst).continuousAt (x := timeParam p)).eventually
        (hC.isOpen_compl.mem_nhds hm)
    refine Or.inr (hout.mono fun x hx ↦ ?_)
    have h : (fun e ↦ squeezeTime m a b (U x.2) e) =ᶠ[𝓝 x.1] id :=
      (((continuous_apply m).continuousAt (x := x.1)).eventually
        (hC.isOpen_compl.mem_nhds hx)).mono fun e he ↦
          squeezeTime_of_weights_zero (hzero _ he).1 (hzero _ he).2
    exact h.fderiv_eq.trans fderiv_id
  submersive p hp i j hij := by
    have hfam := σ.family.isBordismFamily_total.submersive _ hp.2 i j
    rcases lt_or_ge i m with hi | hi
    · refine hfam ?_
      show squeezeTime m a b (U p.2) p.1.2 i ∈ _
      rwa [squeezeTime_of_lt hi]
    · by_cases hm : p.1.2 m ∈ C
      · intro w
        obtain ⟨e, he, hew⟩ := hsurj p hp hm w
        exact ⟨e, he, fun j hj ↦ hew j (hi.trans hj)⟩
      · refine hfam ?_
        show squeezeTime m a b (U p.2) p.1.2 i ∈ _
        rwa [squeezeTime_of_weights_zero (hzero _ hm).1 (hzero _ hm).2]

end Squeeze

variable {v : MultiSimplex n}

/-- A vertex on a wide grid is joined to its pullback along a squeeze at full strength. -/
theorem exists_squeezeTime {q : ℝ} {m : Fin n} {a b : ℝ → ℝ} {C : Set ℝ}
    (σ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌)
    (hI : σ.family.intervals.IsWide q) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hw : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ a x + b x ≤ 1) (hC : IsClosed C)
    (hzero : ∀ x ∉ C, a x = 0 ∧ b x = 0)
    (hsurj : ∀ (x : ℕ → ℝ) (t : Fin n → ℝ) (u : ℝ), (∀ i, t i ∈ Ioo (0 : ℝ) 1) → t m ∈ C →
      u ∈ Icc (0 : ℝ) 1 → ((x, squeezeTime m a b u t), default) ∈ σ.family.total →
        SurjectsOntoTimesFrom (verticalTangent σ.family.total
          ((x, squeezeTime m a b u t), default)) m) :
    ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌,
      SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) τ = SSet.π₀.mk σ ∧
      τ.family.intervals = σ.family.intervals ∧
      ∀ (x : ℕ → ℝ) (t : Fin n → ℝ) s, ((x, t), s) ∈ τ.family.total ↔
        (∀ i, t i ∈ Ioo (0 : ℝ) 1) ∧ ((x, squeezeTime m a b 1 t), s) ∈ σ.family.total := by
  have hI₁ : σ.constPath.family.intervals.IsWide q := fun i s ↦ by
    simp only [StructuredFamily.intervals_constPath_lo, StructuredFamily.intervals_constPath_hi]
    exact hI i default
  let F : (Fin n → ℝ) × TopologicalSimplex (⦋1⦌ : SimplexCategory).len → Fin n → ℝ :=
    fun x ↦ squeezeTime m a b (edgeTime x.2) x.1
  have h : IsUpperTimeChange F m σ.constPath.family.intervals σ.constPath.family.intervals
      σ.constPath.family.total := by
    refine isUpperTimeChange_squeezeTime hI₁ ha hb hw hC hzero edgeTime fun p hp hm ↦ ?_
    have hmem := StructuredFamily.mem_total_constPath.1 hp.2
    show SurjectsOntoTimesFrom (verticalTangent σ.constPath.family.total
      ((p.1.1, F (timeParam p)), p.2)) m
    rw [(StructuredFamily.sameMember_reindex σ (SimplexCategory.σ 0) p.2).1.verticalTangent_total,
      Subsingleton.elim (TopologicalSimplex.map _ p.2) default]
    exact hsurj p.1.1 p.1.2 _ (hI₁.mem_box_iff.1 hp.1) hm (edgeTime p.2).2 hmem
  let f₀ : (Fin n → ℝ) × TopologicalSimplex (⦋0⦌ : SimplexCategory).len → Fin n → ℝ :=
    fun x ↦ squeezeTime m a b ((0 : unitInterval) : ℝ) x.1
  have h₀ : IsUpperTimeChange f₀ m σ.family.intervals σ.family.intervals σ.family.total := by
    refine isUpperTimeChange_squeezeTime hI ha hb hw hC hzero (.const _ 0) fun p hp hm ↦ ?_
    have e : timePoint (fun x ↦ squeezeTime m a b ((0 : unitInterval) : ℝ) x.1) p =
        ((p.1.1, squeezeTime m a b 0 p.1.2), default) := Prod.ext rfl (Subsingleton.elim _ _)
    change SurjectsOntoTimesFrom (verticalTangent σ.family.total
      (timePoint (fun x ↦ squeezeTime m a b ((0 : unitInterval) : ℝ) x.1) p)) m
    rw [e]
    exact hsurj p.1.1 p.1.2 0 (hI.mem_box_iff.1 hp.1) hm ⟨le_rfl, zero_le_one⟩ (e ▸ hp.2)
  let η := σ.constPath.upperPullback F m σ.constPath.family.intervals h
  have hgrid : ∀ d : Fin 2, σ.family.intervals =
      σ.constPath.family.intervals.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ d) := fun d ↦ by
    funext i
    ext t s
    · exact (congrArg _ (Subsingleton.elim _ _))
    · exact (congrArg _ (Subsingleton.elim _ _))
  have hstart : η.endAt 1 = σ := by
    refine (σ.upperPullback_face F m _ h 1 (hgrid 1) (fun t s ↦ ?_) h₀).trans
      (StructuredFamily.upperPullback_eq_self h₀ rfl fun x ↦ ?_)
    · show squeezeTime m a b _ t = squeezeTime m a b _ t
      rw [edgeTime_δ_one]
    · show squeezeTime m a b _ x.1 = x.1
      rw [Set.Icc.coe_zero, squeezeTime_zero]
  refine ⟨η.endAt 0, (π₀_mk_endAt η).symm.trans (congrArg _ hstart), ?_, fun x t s ↦ ?_⟩
  · exact (hgrid 0).symm
  · refine ((StructuredFamily.sameMember_reindex η _ s).1.mem_total_iff (x, t)).trans ?_
    rw [StructuredFamily.total_upperPullback]
    refine and_congr hI₁.mem_box_iff (StructuredFamily.mem_total_constPath.trans ?_)
    show ((x, squeezeTime m a b (edgeTime (TopologicalSimplex.map (SimplexCategory.δ 0) s)) t),
      default) ∈ _ ↔ _
    rw [edgeTime_δ_zero, Set.Icc.coe_one, Subsingleton.elim default s]

/-- A framed family is the same at times related by `R`. -/
def IsTimeInvariant {m₀ : ℕ} {k : Fin n → ℕ} {c : SimplexCategory}
    (R : (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (σ : StructuredFamily (framingStructure n) m₀ k c) : Prop :=
  ∀ (x : ℕ → ℝ) s t u, R t u → ((x, t), s) ∈ σ.family.total → ((x, u), s) ∈ σ.family.total

/-- With bands of width `q` in a family on a wide grid, the family surjects onto the later times
over a band. -/
theorem surjectsOntoTimesFrom_of_isWide {k : Fin n → ℕ} {c : SimplexCategory} {m₀ : ℕ} {q : ℝ}
    {σ : StructuredFamily (framingStructure n) m₀ k c} (hI : σ.family.intervals.IsWide q)
    {p : Point n c.len} (hp : p ∈ σ.family.total) {i : Fin n}
    (h : p.1.2 i ≤ q ∨ 1 - q ≤ p.1.2 i) :
    SurjectsOntoTimesFrom (verticalTangent σ.family.total p) i := by
  have hbox := hI.mem_box_iff.1 (σ.family.isBordismFamily_total.mem_box p hp) i
  obtain ⟨j, hj⟩ := hI.exists_mem_Icc hbox h
  exact σ.family.isBordismFamily_total.submersive p hp i j hj

/-- By squeezes in the directions below `m` a vertex is joined to one which is the same at times
related at the step `m`. -/
theorem exists_isTimeInvariant_step {p q : ℝ} (hp : 1 / 8 ≤ p) (hpq : p < q) (hq : q ≤ 1 / 2)
    (σ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌)
    (hI : σ.family.intervals.IsWide q) (m : ℕ) (hm : m ≤ n) :
    ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌,
      SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) τ = SSet.π₀.mk σ ∧
      τ.family.intervals.IsWide q ∧ IsTimeInvariant (StepRel p m n) τ := by
  induction m with
  | zero => exact ⟨σ, rfl, hI, fun x s t u h ht ↦ h.eq_of_zero le_rfl ▸ ht⟩
  | succ m ih =>
    obtain ⟨τ, hτ, hIτ, hinv⟩ := ih (Nat.le_of_succ_le hm)
    let i : Fin n := ⟨m, hm⟩
    have hw := bandWeight_spec hpq hq
    obtain ⟨τ', h', hI', hmem⟩ := exists_squeezeTime (m := i) (a := bandWeight p q)
      (b := fun x ↦ bandWeight p q (1 - x)) (C := {x | x ≤ q ∨ 1 - q ≤ x}) τ hIτ
      (contDiff_bandWeight p q)
      ((contDiff_bandWeight p q).comp (contDiff_const.sub contDiff_id))
      (fun x ↦ ⟨(hw x).1, (hw x).2.1, (hw x).2.2.1⟩)
      ((isClosed_le continuous_id continuous_const).union
        (isClosed_le continuous_const continuous_id))
      (fun x hx ↦ ⟨not_not.1 fun h ↦ hx (Or.inl ((hw x).2.2.2.1 h).1.le),
        not_not.1 fun h ↦ hx (Or.inr ((hw x).2.2.2.2 h).1.le)⟩)
      fun x t u ht hC hu hx ↦ surjectsOntoTimesFrom_of_isWide hIτ hx <| by
        show squeezeTime i (bandWeight p q) (fun x ↦ bandWeight p q (1 - x)) u t i ≤ q ∨
          1 - q ≤ squeezeTime i (bandWeight p q) (fun x ↦ bandWeight p q (1 - x)) u t i
        by_cases h : bandWeight p q (t i) = 0 ∧ bandWeight p q (1 - t i) = 0
        · rw [squeezeTime_of_weights_zero h.1 h.2]
          exact hC
        · exact (sameBand_squeezeTime (by linarith) hu (hw _).1 (hw _).2.1 (hw _).2.2.1
            (fun h ↦ ⟨((hw _).2.2.2.1 h).1.le, ((hw _).2.2.2.1 h).2⟩)
            (fun h ↦ ((hw _).2.2.2.2 h).1.le) (not_and_or.1 h)).imp (·.2) (·.2)
    refine ⟨τ', h'.trans hτ, hI' ▸ hIτ, fun x s t u hR ht ↦ ?_⟩
    obtain ⟨-, ht'⟩ := (hmem x t s).1 ht
    exact (hmem x u s).2 ⟨fun j ↦ (hR.1 j).2,
      hinv x s _ _ (hR.squeezeTime_band (m := i) le_rfl hpq hq) ht'⟩

/-- With the free directions collapsed at last, a vertex is joined to one which is the same at
times related at level `L`. -/
theorem exists_isTimeInvariant {p q : ℝ} (hp : 1 / 8 ≤ p) (hpq : p < q) (hq : q ≤ 1 / 2) (L : ℕ)
    (hL : ∀ i : Fin n, L ≤ (i : ℕ) → (v i).len = 0)
    (σ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌)
    (hI : σ.family.intervals.IsWide q) :
    ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌,
      SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) τ = SSet.π₀.mk σ ∧
      τ.family.intervals.IsWide q ∧ IsTimeInvariant (StepRel p L L) τ := by
  rcases lt_or_ge L n with hLn | hnL
  · obtain ⟨τ, hτ, hIτ, hinv⟩ := exists_isTimeInvariant_step hp hpq hq σ hI L hLn.le
    let i : Fin n := ⟨L, hLn⟩
    obtain ⟨τ', h', hI', hmem⟩ := exists_squeezeTime (m := i) (a := 1) (b := 0) (C := univ) τ hIτ
      contDiff_const contDiff_const (fun _ ↦ by simp) isClosed_univ
      (fun x hx ↦ (hx trivial).elim) fun x t u ht _ hu hx ↦
        τ.family.isBordismFamily_total.submersive _ hx i 0
          (hIτ.mem_Icc_of_eq_zero (hL i le_rfl)
            (squeezeTime_mem_Ioo hu (by simp) (by simp) (by simp) ht i))
    refine ⟨τ', h'.trans hτ, hI' ▸ hIτ, fun x s t u hR ht ↦ ?_⟩
    obtain ⟨-, ht'⟩ := (hmem x t s).1 ht
    exact (hmem x u s).2 ⟨fun j ↦ (hR.1 j).2,
      hinv x s _ _ (StepRel.squeezeTime_collapse (L := i) hR) ht'⟩
  · obtain ⟨τ, hτ, hIτ, hinv⟩ := exists_isTimeInvariant_step hp hpq hq σ hI n le_rfl
    exact ⟨τ, hτ, hIτ, fun x s t u hR ht ↦ hinv x s t u (hR.of_le hnL) ht⟩

/-- The vectors of the framing are the same at times related by `R`. -/
def IsVecInvariant {m₀ : ℕ} {k : Fin n → ℕ} {c : SimplexCategory}
    (R : (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (σ : StructuredFamily (framingStructure n) m₀ k c) : Prop :=
  ∀ p p' : σ.family.total, p.1.1.1 = p'.1.1.1 → p.1.2 = p'.1.2 → R p.1.1.2 p'.1.1.2 →
    (σ.str : Framing σ.family.total).vec p = (σ.str : Framing σ.family.total).vec p'

/-- A family which is the same at related times has the same tangent spaces at times related more
closely. -/
theorem IsTimeInvariant.verticalTangent_eq {k : Fin n → ℕ} {c : SimplexCategory} {m₀ : ℕ}
    {σ : StructuredFamily (framingStructure n) m₀ k c} {r p : ℝ} {L : ℕ}
    (h : IsTimeInvariant (StepRel p L L) σ) (hrp : r < p) {x : ℕ → ℝ}
    {s : TopologicalSimplex c.len} {t u : Fin n → ℝ} (hR : StepRel r L L t u) :
    verticalTangent σ.family.total ((x, t), s) = verticalTangent σ.family.total ((x, u), s) := by
  have hev : ∀ᶠ w : Ambient n in 𝓝 0, StepRel p L L (t + w.2) (u + w.2) :=
    (continuous_snd.continuousAt (x := (0 : Ambient n))).eventually (hR.eventually_add hrp)
  refine (verticalTangent_eq_of_eventually_translate (p := ((x, t), s))
    ((0, u - t) : Ambient n) (hev.mono fun w hw ↦ ?_)).trans ?_
  · have e : (x, t) + ((0, u - t) : Ambient n) + w = (x + w.1, u + w.2) :=
      Prod.ext (by simp) (by simp)
    rw [e]
    exact ⟨h (x + w.1) s _ _ hw, h (x + w.1) s _ _ hw.symm⟩
  · congr 1
    exact Prod.ext (Prod.ext (by simp) (by simp)) rfl

/-- Moving each point inside its class by a squeeze improves the invariance of the framing by a
step. -/
theorem exists_isVecInvariant_squeezeTime {p r : ℝ} (hrp : r < p) {L : ℕ} {m : Fin n}
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (σ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌) {q : ℝ}
    (hI : σ.family.intervals.IsWide q) (hσ : IsTimeInvariant (StepRel p L L) σ)
    (hself : ∀ t u, (∀ i, t i ∈ Ioo (0 : ℝ) 1) → u ∈ Icc (0 : ℝ) 1 →
      StepRel r L L t (squeezeTime m a b u t))
    {R R' : (Fin n → ℝ) → (Fin n → ℝ) → Prop}
    (hRR : ∀ t u, R' t u → R (squeezeTime m a b 1 t) (squeezeTime m a b 1 u))
    (hv : IsVecInvariant R σ) :
    ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌,
      SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) τ = SSet.π₀.mk σ ∧
      τ.family = σ.family ∧ IsVecInvariant R' τ := by
  let g : C(unitInterval × (Fin n → ℝ), Fin n → ℝ) :=
    ⟨fun x ↦ squeezeTime m a b x.1 x.2, (contDiff_squeezeTime (m := m) ha hb).continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))⟩
  have hR : ∀ (u : unitInterval) (P : Point n 0), P ∈ σ.family.total →
      StepRel r L L P.1.2 (g (u, P.1.2)) := fun u P hP ↦
    hself _ _ (hI.mem_box_iff.1 (σ.family.isBordismFamily_total.mem_box P hP)) u.2
  obtain ⟨τ, hτ, hfam, hvec⟩ := σ.exists_vec_eq_vec_comp g
    (fun t ↦ squeezeTime_zero)
    (fun u P hP ↦ hσ P.1.1 P.2 P.1.2 _ ((hR u P hP).mono hrp.le) hP)
    fun u P hP ↦ (hσ.verticalTangent_eq hrp (hR u P hP)).symm
  refine ⟨τ, hτ, hfam, fun P P' hx hs ht ↦ ?_⟩
  have hP : P.1 ∈ σ.family.total := hfam ▸ P.2
  have hP' : P'.1 ∈ σ.family.total := hfam ▸ P'.2
  rw [hvec P (hσ P.1.1.1 P.1.2 P.1.1.2 _ ((hR 1 P.1 hP).mono hrp.le) hP),
    hvec P' (hσ P'.1.1.1 P'.1.2 P'.1.1.2 _ ((hR 1 P'.1 hP').mono hrp.le) hP')]
  exact hv _ _ hx hs (hRR _ _ ht)

/-- The framing of a time invariant vertex moves to one which is the same at related times. -/
theorem exists_isVecInvariant {p q r : ℝ} (hr : 1 / 3 < r) (hrp : r < p) (hp : p ≤ 1 / 2) (L : ℕ)
    (σ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌)
    (hI : σ.family.intervals.IsWide q) (hσ : IsTimeInvariant (StepRel p L L) σ) :
    ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌,
      SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) τ = SSet.π₀.mk σ ∧
      τ.family = σ.family ∧ IsVecInvariant (StepRel (1 / 3) L L) τ := by
  have hstep : ∀ m : ℕ, m ≤ n → m ≤ L →
      ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌,
        SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) τ = SSet.π₀.mk σ ∧
        τ.family = σ.family ∧ IsVecInvariant (StepRel (1 / 3) m n) τ := by
    intro m hmn hmL
    induction m with
    | zero =>
      exact ⟨σ, rfl, rfl, fun P P' hx hs ht ↦
        congrArg _ (Subtype.ext (Prod.ext (Prod.ext hx (ht.eq_of_zero le_rfl)) hs))⟩
    | succ m ih =>
      obtain ⟨τ, hτ, hfam, hv⟩ := ih (Nat.le_of_succ_le hmn) (Nat.le_of_succ_le hmL)
      let i : Fin n := ⟨m, hmn⟩
      obtain ⟨τ', h', hfam', hv'⟩ := exists_isVecInvariant_squeezeTime hrp (L := L) (m := i)
        (contDiff_bandWeight (1 / 3) r)
        ((contDiff_bandWeight (1 / 3) r).comp (contDiff_const.sub contDiff_id)) τ
        (hfam ▸ hI) (fun x s t u h ht ↦ by rw [hfam] at ht ⊢; exact hσ x s t u h ht)
        (fun t u ht hu ↦ stepRel_squeezeTime_self hr (by linarith) (by linarith) hmL hu ht)
        (R' := StepRel (1 / 3) (m + 1) n)
        (fun t u h ↦ h.squeezeTime_band (m := i) le_rfl hr (by linarith)) hv
      exact ⟨τ', h'.trans hτ, hfam'.trans hfam, hv'⟩
  rcases lt_or_ge L n with hLn | hnL
  · obtain ⟨τ, hτ, hfam, hv⟩ := hstep L hLn.le le_rfl
    let i : Fin n := ⟨L, hLn⟩
    obtain ⟨τ', h', hfam', hv'⟩ := exists_isVecInvariant_squeezeTime hrp (L := L) (m := i)
      (a := 1) (b := 0) contDiff_const contDiff_const τ (hfam ▸ hI)
      (fun x s t u h ht ↦ by rw [hfam] at ht ⊢; exact hσ x s t u h ht)
      (fun t u ht hu ↦ stepRel_collapse_self (L := i) hu ht)
      (R' := StepRel (1 / 3) L L) (fun t u h ↦ StepRel.squeezeTime_collapse (L := i) h) hv
    exact ⟨τ', h'.trans hτ, hfam'.trans hfam, hv'⟩
  · obtain ⟨τ, hτ, hfam, hv⟩ := hstep n le_rfl hnL
    exact ⟨τ, hτ, hfam, fun P P' hx hs ht ↦ hv P P' hx hs (ht.of_le hnL)⟩

/-- A vertex with at most two intervals in each direction and one in those from `L` on is joined
to a normal cell at level `L`. -/
theorem exists_isNormalCell_of_len {L : ℕ} (hv : ∀ i, (v i).len ≤ 1)
    (hL : ∀ i : Fin n, L ≤ (i : ℕ) → (v i).len = 0)
    (σ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌) :
    ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌,
      IsNormalCell L τ ∧
      SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) τ = SSet.π₀.mk σ := by
  obtain ⟨σ₁, h₁, q, hq, hq', hI⟩ := exists_isWide hv σ
  obtain ⟨p, hp, hpq⟩ := exists_between hq
  obtain ⟨r, hr, hrp⟩ := exists_between hp
  obtain ⟨σ₂, h₂, hI₂, hinv⟩ := exists_isTimeInvariant (p := p) (by linarith) hpq hq' L hL σ₁ hI
  obtain ⟨σ₃, h₃, hfam, hvec⟩ := exists_isVecInvariant hr hrp (hpq.le.trans hq') L σ₂ hI₂ hinv
  obtain ⟨σ₄, h₄, hgrid, htot, hvec₄⟩ := exists_intervals_eq_bandGrid (q := q) (by linarith) hv
    σ₃ (hfam ▸ hI₂)
  refine ⟨σ₄, ⟨hgrid, fun x s t u h ht ↦ ?_, fun P P' hx hs h ↦ ?_⟩,
    (((h₄.trans h₃).trans h₂).trans h₁)⟩
  · rw [htot, hfam] at ht ⊢
    exact hinv x s t u (h.stepRel.mono hp.le) ht
  · rw [hvec₄ P, hvec₄ P']
    exact hvec _ _ hx hs h.stepRel

/-- Every cell of framed bordisms is joined by a path to a normal cell. -/
theorem exists_isNormalCell (j n : ℕ)
    (c : (((PBordFr n).level 1).obj (op (MultiSimplex.cell j n))) _⦋0⦌) :
    ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (MultiSimplex.cell j n i).len) ⦋0⦌,
      IsNormalCell j τ ∧
      SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op (MultiSimplex.cell j n))) τ =
        SSet.π₀.mk c :=
  exists_isNormalCell_of_len (fun i ↦ by rw [MultiSimplex.cell_len]; split_ifs <;> omega)
    (fun i hi ↦ by rw [MultiSimplex.cell_len]; exact if_neg (not_lt.2 hi)) c

end Canon.Bordism
