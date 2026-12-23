/-
The differential on a space of residual fields with test coordinates.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Forms
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFieldSquare
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualProbe
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleResidualDifferential
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal

/-!
# The differential on residual fields and test coordinates

The differential of a space of residual fields, extended by sending the variable of a test form
to that of its derivative, shares out the differential of every residual field.  Its square is
zero, and on the state it anticommutes with the BV Laplacian: the entries of the matrix acting on
the two sides cancel and the test coordinates paired with live ones are dead.

## Main definitions

* `QuantisationTheory.BVBFV.testsDifferential`: the linear field.

## Main results

* `QuantisationTheory.BVBFV.carriesDifferentialSum_testsDifferential`
* `QuantisationTheory.BVBFV.squaresToZero_testsDifferential`
* `QuantisationTheory.BVBFV.residualLaplacian_testsDifferential_eq_neg`
* `QuantisationTheory.BVBFV.residualLaplacian_testsDifferential_feynmanState`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} (inA : T → Bool) (hp : ∀ t, p t ≤ n)
  (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ) {ι : Type}

/-- A variable of the space as one of the enlarged space. -/
def includeResidual : (W.gaugeData.variables ι).Point → ((withTests W inA hp β).variables ι).Point
  | ⟨Sum.inl (b, j, r), v⟩ => ⟨Sum.inl (b, j, Sum.inl r), v⟩
  | ⟨Sum.inr c, v⟩ => ⟨Sum.inr c, v⟩

/-- The differential of the space, and the one sending the variable of a test form to that of its
derivative with the sign of the parameter. -/
def testsDifferential (ι : Type) :
    GradedMap ((withTests W inA hp β).variables ι) ((withTests W inA hp β).variables ι) (-1) where
  components
    | Sum.inl (b, j, Sum.inl s) =>
        ((residualDifferential W ι).components (Sum.inl (b, j, s))).flatMap fun
          | ⟨Sum.inl (b', j', r), f⟩ => [⟨Sum.inl (b', j', Sum.inl r), f⟩]
          | ⟨Sum.inr _, _⟩ => []
    | Sum.inl (b, j, Sum.inr (t, false)) =>
        if b = !inA t then [⟨Sum.inl (b, j, Sum.inr (t, true)),
          show ℝ →ₗ[ℝ] ℝ from (((((withTests W inA hp β).variables ι).degree
            (Sum.inl (b, j, Sum.inr (t, false)))).negOnePow : ℤ) : ℝ) • LinearMap.id⟩]
        else []
    | _ => []
  degree_eq i e he := by
    rcases i with ⟨b, j, s | ⟨t, _ | _⟩⟩ | i
    · obtain ⟨⟨⟨b', j', r⟩ | c, f⟩, hc, he⟩ := List.mem_flatMap.1 he
      · obtain rfl := List.mem_singleton.1 he
        exact (residualDifferential W ι).degree_eq _ _ hc
      · exact absurd he List.not_mem_nil
    · simp only at he
      split at he
      next hb =>
        obtain rfl := List.mem_singleton.1 he
        have := hp t
        subst hb
        show (if (!inA t) = true then 1 - (probeDegree n p inA (t, true) : ℤ)
            else (probeDegree n p inA (t, true) : ℤ) - 2) =
          (if (!inA t) = true then 1 - (probeDegree n p inA (t, false) : ℤ)
            else (probeDegree n p inA (t, false) : ℤ) - 2) + -1
        cases h : inA t <;> simp [probeDegree, h] <;> omega
      next => exact absurd he List.not_mem_nil
    · exact absurd he List.not_mem_nil
    · exact absurd he List.not_mem_nil

/-- The variable of a test coordinate on its live side has the degree of its form. -/
theorem variableFormDegree_withTests (j : ι) (te : T × Bool) :
    variableFormDegree (withTests W inA hp β)
      (Sum.inl (!inA te.1, j, Sum.inr te) : CompositeIndex ι (withTests W inA hp β).Res) =
        p te.1 + te.2.toNat := by
  have := hp te.1
  have := te.2.toNat_le
  cases h : inA te.1 <;>
    simp only [variableFormDegree, withTests, probeDegree, Sum.elim_inr, h, cond_true, cond_false,
      Bool.not_true, Bool.not_false]
  omega

/-- The images of a coordinate of the space are those in the space. -/
theorem apply_testsDifferential_inl (b : Bool) (j : ι) (s : W.Res) (v : ℝ) :
    (testsDifferential W inA hp β ι).apply ⟨Sum.inl (b, j, Sum.inl s), v⟩ =
      ((residualDifferential W ι).apply ⟨Sum.inl (b, j, s), v⟩).map
        (includeResidual W inA hp β) := by
  cases b <;>
    simp only [GradedMap.apply, testsDifferential, residualDifferential, List.flatMap_map,
      List.map_map, ← List.map_eq_flatMap] <;> rfl

/-- The form of a variable of the space is kept. -/
theorem residualForm_includeResidual (z : (W.gaugeData.variables ι).Point) (x : P.M) :
    residualForm (G := withTests W inA hp β) (l := [includeResidual W inA hp β z]) 0 x =
      residualForm (G := W.gaugeData) (l := [z]) 0 x := by
  obtain ⟨⟨_ | _, j, r⟩ | c, v⟩ := z <;> rfl

/-- It only moves residual coordinates. -/
theorem isResidualField_testsDifferential :
    IsResidualField (testsDifferential W inA hp β ι) := by
  intro i e he
  rcases i with ⟨b, j, s | ⟨t, _ | _⟩⟩ | i
  · obtain ⟨⟨⟨b', j', r⟩ | c, f⟩, -, he⟩ := List.mem_flatMap.1 he
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨rfl, rfl⟩
    · exact absurd he List.not_mem_nil
  · simp only [testsDifferential] at he
    split at he
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨rfl, rfl⟩
    · exact absurd he List.not_mem_nil
  · exact absurd he List.not_mem_nil
  · exact absurd he List.not_mem_nil

variable {inA} {hp} {β}

/-- The form of a variable of a test coordinate on its live side. -/
theorem residualForm_withTests_live {l : List ((withTests W inA hp β).variables ι).Point}
    {a : Fin l.length} {j : ι} {te : T × Bool} {v : ℝ}
    (hl : l.get a = ⟨Sum.inl (!inA te.1, j, Sum.inr te), v⟩) (x : P.M) :
    residualForm (G := withTests W inA hp β) a x = ⟨p te.1 + te.2.toNat, v •
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (p te.1 + te.2.toNat)]→L[ℝ] ℝ from
        probeForm β te x)⟩ := by
  unfold residualForm
  rw [hl]
  cases h : inA te.1
  · exact congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
      (⟨f.1, v • f.2⟩ : HomForm _)) (probeChi_apply (inA := inA) (β := β) h x)
  · exact congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
      (⟨f.1, v • f.2⟩ : HomForm _)) (probeChiDual_apply (inA := inA) (hp := hp) (β := β) h x)

omit [Fintype T] in
/-- A closed residual field shares out its differential among no variables. -/
theorem carriesDifferentialSum_nil {G : GaugeData n P.M P.N} {l : List (G.variables ι).Point}
    (a : Fin l.length) (h : CompositeIndex.block? (l.get a).1 = none →
      Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) = 0) :
    CarriesDifferentialSum a ([] : List (G.variables ι).Point) := by
  refine ⟨fun _ => rfl, fun hb => ⟨fun z hz => absurd hz List.not_mem_nil, fun x v => ?_⟩⟩
  rw [List.map_nil, List.sum_nil, congrFun (h hb) x]
  exact (mul_zero _).symm

/-- **The images of every variable share out the differential of its field.** -/
theorem carriesDifferentialSum_testsDifferential
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    (l : List ((withTests W inA hp β).variables ι).Point) (a : Fin l.length) :
    CarriesDifferentialSum a ((testsDifferential W inA hp β ι).apply (l.get a)) := by
  obtain ⟨x₀, hl⟩ : ∃ x₀, l.get a = x₀ := ⟨_, rfl⟩
  rcases x₀ with ⟨⟨b, j, s | ⟨t, e⟩⟩ | c, v⟩
  swap
  · have hb : CompositeIndex.block? (l.get a).1 = none := by rw [hl]; rfl
    by_cases hbA : b = !inA t
    · subst hbA
      have hdeg : variableFormDegree (withTests W inA hp β) (l.get a).1 = p t + e.toNat := by
        rw [hl]
        exact variableFormDegree_withTests W inA hp β j (t, e)
      have hform := residualForm_withTests_live W (te := (t, e)) hl
      cases e
      · have hd := sigma_extDeriv_residualFieldForm hb hdeg
          (fun x => (show ℝ from v) • probeForm β (t, false) x) hform
        refine ⟨fun h => absurd hb h, fun _ => ⟨fun z hz => ?_, fun x w => ?_⟩⟩
        · rw [hl] at hz
          simp only [GradedMap.apply, testsDifferential, if_true, List.map_cons, List.map_nil,
            List.mem_singleton] at hz
          subst hz
          refine ⟨⟨!inA t, j, Sum.inr (t, false), Sum.inr (t, true), by rw [hl], rfl⟩,
            (variableFormDegree_withTests W inA hp β j (t, true)).trans
              (congrArg (· + 1) hdeg).symm, ?_⟩
          rw [hl]
          exact (testsDifferential W inA hp β ι).degree_eq
            (Sum.inl (!inA t, j, Sum.inr (t, false))) _
            (by simp only [testsDifferential, if_true]; exact List.mem_singleton.2 rfl)
        · rw [← wedgeValue_singleton_apply _ w]
          revert w
          suffices key : ∀ (q : ℕ) (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
              (((testsDifferential W inA hp β ι).apply (l.get a)).map fun z =>
                wedgeValue [residualForm (G := withTests W inA hp β) (l := [z]) 0 x] u).sum =
              (((((withTests W inA hp β).variables ι).degree (l.get a).1).negOnePow : ℤ) : ℝ) *
                wedgeValue [(⟨variableFormDegree (withTests W inA hp β) (l.get a).1 + 1,
                  (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin
                      (variableFormDegree (withTests W inA hp β) (l.get a).1 + 1)]→L[ℝ] ℝ from
                    Manifold.extDeriv (𝓡∂ (n + 1))
                      (residualFieldForm (G := withTests W inA hp β) a) x)⟩ :
                  HomForm (EuclideanSpace ℝ (Fin (n + 1))))] u from fun w => key _ w
          intro q u
          have he : Manifold.extDeriv (𝓡∂ (n + 1))
              (fun y => (show ℝ from v) • probeForm β (t, false) y) =
                (show ℝ from v) • Manifold.extDeriv (𝓡∂ (n + 1)) (β t) :=
            Manifold.extDeriv_smul (show ℝ from v) (β t)
          rw [hd x, hl, he]
          simp only [GradedMap.apply, testsDifferential, if_true, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          rw [residualForm_withTests_live W (te := (t, true)) (a := 0) (j := j) rfl x]
          refine (wedgeValue_smul (V := EuclideanSpace ℝ (Fin (n + 1))) [] [] (q := p t + 1) _ _
            u).trans (Eq.symm ?_)
          refine (congrArg (_ * ·) (wedgeValue_smul (V := EuclideanSpace ℝ (Fin (n + 1))) [] []
            (q := p t + 1) _ _ u)).trans ?_
          simp only [List.nil_append]
          exact (mul_assoc _ _ _).symm
      · rw [show (testsDifferential W inA hp β ι).apply (l.get a) = [] by rw [hl]; rfl]
        refine carriesDifferentialSum_nil a fun _ => extDeriv_residualFieldForm_eq_zero hb hdeg
          (fun x => (show ℝ from v) • probeForm β (t, true) x) hform
          ((Manifold.extDeriv_smul (show ℝ from v) _).trans ?_)
        rw [extDeriv_probeForm_true hβ t, smul_zero]
    · have happ : (testsDifferential W inA hp β ι).apply (l.get a) = [] := by
        rw [hl]
        cases e
        · simp only [GradedMap.apply, testsDifferential, if_neg hbA, List.map_nil]
        · rfl
      rw [happ]
      refine carriesDifferentialSum_nil a fun _ => ?_
      have h0 : residualFieldForm (G := withTests W inA hp β) a = 0 := funext fun x => by
        refine eq_zero_of_sigma_eq_zero
          (q := (residualForm (G := withTests W inA hp β) a x).1) ?_
        refine (sigma_residualFieldForm hb x).trans (Sigma.ext rfl (heq_of_eq ?_))
        unfold residualForm
        revert hl
        rcases l.get a with ⟨⟨b', j', r'⟩ | s', v'⟩ <;> intro hl <;> cases hl
        obtain rfl : b = inA t := by cases b <;> cases h : inA t <;> simp_all
        cases h : inA t
        · show (show ℝ from v) • probeChiDual inA hp β (t, e) x = 0
          rw [probeChiDual_eq_zero h]
          exact smul_zero _
        · show (show ℝ from v) • probeChi inA β (t, e) x = 0
          rw [probeChi_eq_zero h]
          exact smul_zero _
      rw [h0]
      exact CechDeRham.extDeriv_zero
  swap
  · exact ⟨fun _ => by rw [hl]; rfl,
      fun h => absurd (hl ▸ h) (Option.some_ne_none _)⟩
  have hb : CompositeIndex.block? (l.get a).1 = none := by rw [hl]; rfl
  have happ : (testsDifferential W inA hp β ι).apply (l.get a) =
      ((residualDifferential W ι).apply ⟨Sum.inl (b, j, s), v⟩).map (includeResidual W inA hp β) :=
    (congrArg _ hl).trans (apply_testsDifferential_inl W inA hp β b j s v)
  refine ⟨fun h => absurd hb h, fun _ => ⟨fun z hz => ?_, fun x w => ?_⟩⟩
  · rw [happ] at hz
    obtain ⟨⟨i, u⟩, hu, rfl⟩ := List.mem_map.1 hz
    obtain ⟨⟨r, hr⟩, hf, hD⟩ := shifted_of_mem_residualDifferential W hu
    obtain rfl : i = Sum.inl (b, j, r) := hr
    cases b <;>
      exact ⟨⟨_, j, Sum.inl s, Sum.inl r, by rw [hl], rfl⟩, by rw [hl]; exact hf,
        by rw [hl]; exact hD⟩
  · rw [← wedgeValue_singleton_apply _ w]
    revert w
    suffices key : ∀ (q : ℕ) (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        (((testsDifferential W inA hp β ι).apply (l.get a)).map fun z =>
          wedgeValue [residualForm (G := withTests W inA hp β) (l := [z]) 0 x] u).sum =
        (((((withTests W inA hp β).variables ι).degree (l.get a).1).negOnePow : ℤ) : ℝ) *
          wedgeValue [(⟨variableFormDegree (withTests W inA hp β) (l.get a).1 + 1,
            (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin
                (variableFormDegree (withTests W inA hp β) (l.get a).1 + 1)]→L[ℝ] ℝ from
              Manifold.extDeriv (𝓡∂ (n + 1))
                (residualFieldForm (G := withTests W inA hp β) a) x)⟩ :
            HomForm (EuclideanSpace ℝ (Fin (n + 1))))] u from fun w => key _ w
    intro q u
    rw [happ, List.map_map]
    cases b
    · rw [sigma_extDeriv_residualFieldForm hb (q := n + 1 - W.deg s) (by rw [hl]; rfl)
        (fun y => (show ℝ from v) • (W.chiDual s).1 y)
        (fun y => by unfold residualForm; rw [hl]; rfl) x, hl]
      refine Eq.trans ?_ (sum_wedgeValue_residualDifferential_false W j s v x u)
      exact congrArg List.sum (List.map_congr_left fun z _ =>
        congrArg (fun f => wedgeValue [f] u) (residualForm_includeResidual W inA hp β z x))
    · rw [sigma_extDeriv_residualFieldForm hb (q := W.deg s) (by rw [hl]; rfl)
        (fun y => (show ℝ from v) • (W.chi s).1 y)
        (fun y => by unfold residualForm; rw [hl]; rfl) x, hl]
      refine Eq.trans ?_ (sum_wedgeValue_residualDifferential_true W j s v x u)
      exact congrArg List.sum (List.map_congr_left fun z _ =>
        congrArg (fun f => wedgeValue [f] u) (residualForm_includeResidual W inA hp β z x))

/-- An image of a dead coordinate's partner: the field moves the test coordinate `(t, false)` on
its live side only. -/
theorem exists_of_mem_apply_testsDifferential {b : Bool} {j : ι} {te : T × Bool} {v : ℝ}
    {y : ((withTests W inA hp β).variables ι).Point}
    (hy : y ∈ (testsDifferential W inA hp β ι).apply ⟨Sum.inl (b, j, Sum.inr te), v⟩) :
    te.2 = false ∧ b = !inA te.1 := by
  obtain ⟨t, _ | _⟩ := te
  · refine ⟨rfl, by_contra fun hb => ?_⟩
    simp [GradedMap.apply, testsDifferential, if_neg hb] at hy
  · exact absurd hy List.not_mem_nil

/-- The field sends the test coordinates at most one step. -/
theorem apply_apply_testsDifferential_inr {te : T × Bool} {b : Bool} {j : ι} {v : ℝ}
    {y : ((withTests W inA hp β).variables ι).Point}
    (hy : y ∈ (testsDifferential W inA hp β ι).apply ⟨Sum.inl (b, j, Sum.inr te), v⟩) :
    (testsDifferential W inA hp β ι).apply y = [] := by
  obtain ⟨t, e⟩ := te
  obtain ⟨rfl, rfl⟩ := exists_of_mem_apply_testsDifferential W hy
  simp only [GradedMap.apply, testsDifferential, if_true, List.map_cons, List.map_nil,
    List.mem_singleton] at hy
  subst hy
  rfl

omit [Fintype T] in
/-- A formal functional at a coordinate with a value. -/
theorem apply_residual_cons {G : GaugeData n P.M P.N}
    {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (pre post : List (G.variables ι).Point)
    (b : Bool) (j : ι) (r : G.Res) (v : ℝ) :
    f (pre ++ ⟨Sum.inl (b, j, r), v⟩ :: post) =
      v • f (pre ++ ⟨Sum.inl (b, j, r), (1 : ℝ)⟩ :: post) := by
  refine Eq.trans ?_ (hf.2.1 pre post (Sum.inl (b, j, r)) v (1 : ℝ))
  exact congrArg (fun c : ℝ => f (pre ++ ⟨Sum.inl (b, j, r), c⟩ :: post)) (mul_one v).symm

/-- The signs of neighbouring degrees differ. -/
theorem negOnePow_succ_mul (d : ℤ) :
    ((((d + 1).negOnePow : ℤˣ) : ℤ) : ℝ) * (((d.negOnePow : ℤˣ) : ℤ) : ℝ) = -1 := by
  rcases Int.even_or_odd d with h | h
  · simp [Int.negOnePow_even _ h, Int.negOnePow_odd _ h.add_one]
  · simp [Int.negOnePow_odd _ h, Int.negOnePow_even _ h.add_one]

/-- **The differential of residual fields and test coordinates squares to zero.** -/
theorem squaresToZero_testsDifferential :
    SquaresToZero (testsDifferential W inA hp β ι) StateRing := by
  intro f hf x l
  rcases x with ⟨⟨b, j, s | te⟩ | c, v⟩
  swap
  · refine List.sum_eq_zero fun t ht => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
    rw [apply_apply_testsDifferential_inr W hy, List.map_nil, List.sum_nil]
  swap
  · rfl
  change ℝ at v
  refine (congrArg (fun L => (List.map (fun y => (((testsDifferential W inA hp β ι).apply y).map
    fun z => f (z :: l)).sum) L).sum) (apply_testsDifferential_inl W inA hp β b j s v)).trans ?_
  rw [List.map_map]
  cases b
  · refine (congrArg List.sum (List.map_congr_left (g := fun z =>
      (((residualDifferential W ι).apply z).map fun q =>
        f (includeResidual W inA hp β q :: l)).sum) fun z hz => ?_)).trans ?_
    · obtain ⟨⟨i, u⟩, hu, rfl⟩ : ∃ z', z' ∈ _ ∧ z' = z := ⟨z, hz, rfl⟩
      obtain ⟨⟨r, hr⟩, -⟩ := shifted_of_mem_residualDifferential W hu
      obtain rfl : i = Sum.inl (false, j, r) := hr
      exact (congrArg (fun L => (List.map (fun q => f (q :: l)) L).sum)
        (apply_testsDifferential_inl W inA hp β false j r u)).trans (by rw [List.map_map]; rfl)
    · simp only [GradedMap.apply, residualDifferential, List.map_map, Function.comp_def,
        Finset.sum_map_toList]
      calc _ = ∑ r ∈ Finset.univ.filter (fun r : W.Res => W.deg r + 1 = W.deg s),
            ∑ q ∈ Finset.univ.filter (fun q : W.Res => W.deg q + 1 = W.deg r),
              ((v * (W.differential q r * W.differential r s)) •
                f (⟨Sum.inl (false, j, Sum.inl q), (1 : ℝ)⟩ :: l)) := by
            refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun q hq => ?_
            refine (apply_residual_cons (G := withTests W inA hp β) hf [] l false j (Sum.inl q)
              _).trans ?_
            refine congrArg (· • _) ?_
            have hr' := (Finset.mem_filter.1 hr).2
            have hq' := (Finset.mem_filter.1 hq).2
            have hsign' := negOnePow_succ_mul ((W.deg r : ℤ) - 2)
            rw [show (W.deg r : ℤ) - 2 + 1 = (W.deg s : ℤ) - 2 by omega] at hsign'
            have hpow : (-1 : ℝ) ^ (n + 1 + W.deg r) * (-1) ^ (n + 1 + W.deg q) = -1 := by
              rw [← hq', ← pow_add]
              exact Odd.neg_one_pow ⟨n + 1 + W.deg q, by omega⟩
            show ((((W.deg r : ℤ) - 2).negOnePow : ℤ) : ℝ) *
                ((-1) ^ (n + 1 + W.deg q) * W.differential q r) *
              (((((W.deg s : ℤ) - 2).negOnePow : ℤ) : ℝ) *
                ((-1) ^ (n + 1 + W.deg r) * W.differential r s) * v) = _
            linear_combination (v * W.differential q r * W.differential r s *
              (-1 : ℝ) ^ (n + 1 + W.deg r) * (-1) ^ (n + 1 + W.deg q)) * hsign' -
              (v * W.differential q r * W.differential r s) * hpow
        _ = ∑ r, ∑ q, ((v * (W.differential q r * W.differential r s)) •
                f (⟨Sum.inl (false, j, Sum.inl q), (1 : ℝ)⟩ :: l)) := by
            refine (Finset.sum_congr rfl fun r hr => Finset.sum_filter_of_ne fun q _ hne => ?_).trans
              (Finset.sum_filter_of_ne fun r _ hne => ?_)
            · by_contra h
              exact hne (by simp [W.differential_eq_zero q r (fun e => h e.symm)])
            · by_contra h
              exact hne (Finset.sum_eq_zero fun q _ => by
                simp [W.differential_eq_zero r s (fun e => h e.symm)])
        _ = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun q _ => ?_
            rw [← Finset.sum_smul, ← Finset.mul_sum,
              differential_comp W q s, mul_zero, zero_smul]
  · refine (congrArg List.sum (List.map_congr_left (g := fun z =>
      (((residualDifferential W ι).apply z).map fun q =>
        f (includeResidual W inA hp β q :: l)).sum) fun z hz => ?_)).trans ?_
    · obtain ⟨⟨i, u⟩, hu, rfl⟩ : ∃ z', z' ∈ _ ∧ z' = z := ⟨z, hz, rfl⟩
      obtain ⟨⟨r, hr⟩, -⟩ := shifted_of_mem_residualDifferential W hu
      obtain rfl : i = Sum.inl (true, j, r) := hr
      exact (congrArg (fun L => (List.map (fun q => f (q :: l)) L).sum)
        (apply_testsDifferential_inl W inA hp β true j r u)).trans (by rw [List.map_map]; rfl)
    · simp only [GradedMap.apply, residualDifferential, List.map_map, Function.comp_def,
        Finset.sum_map_toList]
      calc _ = ∑ r ∈ Finset.univ.filter (fun r : W.Res => W.deg r = W.deg s + 1),
            ∑ q ∈ Finset.univ.filter (fun q : W.Res => W.deg q = W.deg r + 1),
              -((v * (W.differential s r * W.differential r q)) •
                f (⟨Sum.inl (true, j, Sum.inl q), (1 : ℝ)⟩ :: l)) := by
            refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun q hq => ?_
            refine (apply_residual_cons (G := withTests W inA hp β) hf [] l true j (Sum.inl q)
              _).trans ?_
            rw [← neg_smul]
            refine congrArg (· • _) ?_
            have hr' := (Finset.mem_filter.1 hr).2
            have hsign' := negOnePow_succ_mul (1 - (W.deg r : ℤ))
            rw [show 1 - (W.deg r : ℤ) + 1 = 1 - (W.deg s : ℤ) by omega] at hsign'
            show (((1 - (W.deg r : ℤ)).negOnePow : ℤ) : ℝ) * W.differential r q *
              ((((1 - (W.deg s : ℤ)).negOnePow : ℤ) : ℝ) * W.differential s r *
                v) = _
            linear_combination (v * W.differential s r * W.differential r q) * hsign'
        _ = ∑ r, ∑ q, -((v * (W.differential s r * W.differential r q)) •
                f (⟨Sum.inl (true, j, Sum.inl q), (1 : ℝ)⟩ :: l)) := by
            refine (Finset.sum_congr rfl fun r hr => Finset.sum_filter_of_ne fun q _ hne => ?_).trans
              (Finset.sum_filter_of_ne fun r _ hne => ?_)
            · by_contra h
              exact hne (by simp [W.differential_eq_zero r q h])
            · by_contra h
              exact hne (Finset.sum_eq_zero fun q _ => by
                simp [W.differential_eq_zero s r h])
        _ = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun q _ => ?_
            rw [Finset.sum_neg_distrib, ← Finset.sum_smul, ← Finset.mul_sum,
              differential_comp W s q, mul_zero, zero_smul, neg_zero]

/-- The images of an `A`-coordinate in a functional. -/
theorem sum_apply_residualPoint_true {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing) (i : ι) (r : W.Res)
    (x : ((withTests W inA hp β).variables ι).Point)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    (((testsDifferential W inA hp β ι).apply
        (residualPoint (withTests W inA hp β) true i (Sum.inl r))).map fun y => f (x :: y :: l)).sum =
      ∑ s, ((((1 - (W.deg r : ℤ)).negOnePow : ℤ) : ℝ) * W.differential r s) •
        f (x :: residualPoint (withTests W inA hp β) true i (Sum.inl s) :: l) := by
  refine (congrArg (fun L => (List.map (fun y => f (x :: y :: l)) L).sum)
    (apply_testsDifferential_inl W inA hp β true i r (1 : ℝ))).trans ?_
  simp only [GradedMap.apply, residualDifferential, List.map_map, Function.comp_def,
    Finset.sum_map_toList]
  refine (Finset.sum_congr rfl fun s _ =>
    (apply_residual_cons (G := withTests W inA hp β) hf [x] l true i (Sum.inl s) _).trans
      (congrArg (· • _) (mul_one (((((1 - (W.deg r : ℤ)).negOnePow : ℤ) : ℝ) *
        W.differential r s))))).trans ?_
  refine Finset.sum_filter_of_ne fun s _ hne => ?_
  by_contra h
  exact hne (by simp [W.differential_eq_zero r s h])

/-- The images of a `B`-coordinate in a functional. -/
theorem sum_apply_residualPoint_false
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing) (i : ι) (s : W.Res)
    (x : ((withTests W inA hp β).variables ι).Point)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    (((testsDifferential W inA hp β ι).apply
        (residualPoint (withTests W inA hp β) false i (Sum.inl s))).map fun y => f (y :: x :: l)).sum =
      ∑ r, ((((((W.deg s : ℤ) - 2).negOnePow : ℤ) : ℝ)) *
          ((-1) ^ (n + 1 + W.deg r) * W.differential r s)) •
        f (residualPoint (withTests W inA hp β) false i (Sum.inl r) :: x :: l) := by
  refine (congrArg (fun L => (List.map (fun y => f (y :: x :: l)) L).sum)
    (apply_testsDifferential_inl W inA hp β false i s (1 : ℝ))).trans ?_
  simp only [GradedMap.apply, residualDifferential, List.map_map, Function.comp_def,
    Finset.sum_map_toList]
  refine (Finset.sum_congr rfl fun r _ =>
    (apply_residual_cons (G := withTests W inA hp β) hf [] (x :: l) false i (Sum.inl r) _).trans
      (congrArg (· • _) (mul_one ((((((W.deg s : ℤ) - 2).negOnePow : ℤ) : ℝ)) *
        ((-1) ^ (n + 1 + W.deg r) * W.differential r s))))).trans ?_
  refine Finset.sum_filter_of_ne fun r _ hne => ?_
  by_contra h
  exact hne (by simp [W.differential_eq_zero r s (Ne.symm h)])

/-- A real number in front is the one in the ring of states. -/
theorem koszulSign_mul_smul (a b : ℤ) (c : ℝ) (x : StateRing) :
    koszulSign StateRing a b * (c • x) =
      ((((a * b).negOnePow : ℤ) : ℝ) * c) • x := by
  rw [koszulSign, Algebra.mul_smul_comm, mul_comm _ c, mul_smul, Int.cast_smul_eq_zsmul,
    zsmul_eq_mul]

/-- **The differential anticommutes with the Laplacian on a functional vanishing at the dead test
coordinates.** -/
theorem residualLaplacian_testsDifferential_eq_neg [Fintype ι]
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing)
    (hdead : ∀ l i (te : T × Bool), (∃ x ∈ l, x.1 = Sum.inl (inA te.1, i, Sum.inr te)) → f l = 0)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    residualLaplacian (withTests W inA hp β) (derivation (testsDifferential W inA hp β ι) f) l =
      -derivation (testsDifferential W inA hp β ι)
        (residualLaplacian (withTests W inA hp β) f) l := by
  refine residualLaplacian_derivation_eq_neg _ l fun i => ?_
  refine (Fintype.sum_sum_type _).trans ?_
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (T × Bool))) fun te _ => ?_, add_zero]
  swap
  · refine mul_eq_zero_of_right _ ?_
    rw [List.sum_eq_zero fun t ht => ?_, List.sum_eq_zero fun t ht => ?_, mul_zero, add_zero]
    all_goals
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      obtain ⟨-, hb⟩ := exists_of_mem_apply_testsDifferential W hy
    · refine hdead _ i te
        ⟨_, List.mem_cons_self, ?_⟩
      rw [show inA te.1 = false by simpa using hb]
      rfl
    · refine hdead _ i te
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rw [show inA te.1 = true by simpa using hb]
      rfl
  set Z := fun r => residualPoint (withTests W inA hp β) false i (Sum.inl r)
  set X := fun r => residualPoint (withTests W inA hp β) true i (Sum.inl r)
  refine (Finset.sum_congr rfl fun r _ => (congrArg (_ * ·) (congrArg₂ (· + ·)
    (sum_apply_residualPoint_false W hf i r (X r) l)
    (congrArg (_ * ·) (sum_apply_residualPoint_true W hf i r (Z r) l)))).trans
      (mul_add _ _ _)).trans ?_
  simp only [Finset.mul_sum, koszulSign_mul_smul, Finset.sum_add_distrib]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ => ?_
  show _ • f (Z r :: X s :: l) + _ • f (Z r :: X s :: l) = 0
  rw [← add_smul]
  refine smul_eq_zero_of_left ?_ _
  by_cases h : W.deg s = W.deg r + 1
  swap
  · simp [W.differential_eq_zero r s h]
  show ((((1 : ℤ) * (1 + (n : ℤ) * (1 - (W.deg s : ℤ)))).negOnePow : ℤ) : ℝ) *
      ((((((W.deg s : ℤ) - 2).negOnePow : ℤ) : ℝ)) *
        ((-1) ^ (n + 1 + W.deg r) * W.differential r s)) +
    ((((1 : ℤ) * (1 + (n : ℤ) * (1 - (W.deg r : ℤ)))).negOnePow : ℤ) : ℝ) *
      (((((-1 : ℤ) * ((W.deg r : ℤ) - 2)).negOnePow : ℤ) : ℝ) *
        ((((1 - (W.deg r : ℤ)).negOnePow : ℤ) : ℝ) * W.differential r s)) = 0
  have hpow : (-1 : ℝ) ^ (n + 1 + W.deg r) =
      (((((n : ℤ) + 1 + W.deg r)).negOnePow : ℤ) : ℝ) := by
    rw [show (n : ℤ) + 1 + W.deg r = ((n + 1 + W.deg r : ℕ) : ℤ) by push_cast; rfl,
      Int.cast_negOnePow_natCast]
  have hflip : (1 : ℤ) * (1 + (n : ℤ) * (1 - (W.deg s : ℤ))) + (((W.deg s : ℤ) - 2) +
      ((n : ℤ) + 1 + W.deg r)) = (1 * (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) +
        ((-1 * ((W.deg r : ℤ) - 2)) + (1 - (W.deg r : ℤ)))) +
          2 * (2 * (W.deg r : ℤ) - 2) + 1 := by
    rw [h]
    push_cast
    ring
  rw [hpow]
  simp only [← mul_assoc, ← add_mul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  rw [hflip, Int.negOnePow_succ, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  push_cast
  ring

/-- **The differential anticommutes with the Laplacian on the state.** -/
theorem residualLaplacian_testsDifferential_feynmanState [Fintype ι]
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t)) (V : Interaction n P.M ι)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    residualLaplacian (withTests W inA hp β) (derivation (testsDifferential W inA hp β ι)
        (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation)) l =
      -derivation (testsDifferential W inA hp β ι) (residualLaplacian (withTests W inA hp β)
        (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation)) l :=
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  residualLaplacian_testsDifferential_eq_neg W
    (feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V))
    (fun _ _ _ h => feynmanState_withTests_dead W V h) l

end QuantisationTheory.BVBFV
