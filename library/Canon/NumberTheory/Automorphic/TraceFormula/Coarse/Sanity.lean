import Canon.NumberTheory.Automorphic.TraceFormula.Coarse

noncomputable section

open MeasureTheory IsDedekindDomain NumberField NumberField.AdeleRing TraceFormula
  AutomorphicRepresentation

namespace CoarseSanity

/-- The one-point quotient `⊤ \ Unit`. -/
abbrev Pt : Type := Quotient (QuotientGroup.rightRel (⊤ : Subgroup Unit))

/-- Its point. -/
def pt : Pt := Quotient.mk _ ()

/-- The adele `(0, 1) ∈ 𝔸_ℚ`. -/
def zeroOne : 𝔸[ℚ] := ((0 : InfiniteAdeleRing ℚ), (1 : FiniteAdeleRing (𝓞 ℚ) ℚ))

/-- `k o true = 1`, `k o false = -1` for `o ≠ 0`, `k 0 false = 0`. -/
def kBool (o : ℕ) (b : Bool) : ℂ := if b then 1 else if o = 0 then 0 else -1

/-- The discrete σ-algebra on `ℤ/2` (written multiplicatively). -/
instance measurableSpaceZMod2 : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤

/-- The two-point quotient `1 \ ℤ/2`. -/
abbrev Two : Type := Quotient (QuotientGroup.rightRel (⊥ : Subgroup (Multiplicative (ZMod 2))))

/-- The nontrivial element of `ℤ/2`. -/
def g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The coset of `1`. -/
def q₀ : Two := Quotient.mk _ 1

/-- The coset of `g₁`. -/
def q₁ : Two := Quotient.mk _ g₁

/-- A function on the two points as an element of `L²(1 \ ℤ/2, count) = ℂ²`. -/
def toL2 (φ : Two → ℂ) : Lp ℂ 2 (Measure.count : Measure Two) :=
  (MemLp.of_discrete (f := φ)).toLp φ

open scoped Classical in
/-- The indicator of `q₀`. -/
def δ₀ : Two → ℂ := fun q => if q = q₀ then 1 else 0

open scoped Classical in
/-- The sign function, `1` at `q₀` and `-1` at `q₁`. -/
def sgn : Two → ℂ := fun q => if q = q₀ then 1 else -1

/-- The first coordinate line `ℂ e₀ ⊆ ℂ²`. -/
abbrev line₀ : Submodule ℂ (Fin 2 → ℂ) := ℂ ∙ Pi.single 0 1

theorem pt_eq (q : Pt) : q = pt := Quotient.inductionOn q fun _ => rfl

theorem measurableSet_pt (s : Set Pt) : MeasurableSet s := by
  rcases Set.eq_empty_or_nonempty s with h | ⟨x, hx⟩
  · rw [h]; exact MeasurableSet.empty
  · have : s = Set.univ := Set.eq_univ_of_forall fun q => by
      rw [pt_eq q]; rw [pt_eq x] at hx; exact hx
    rw [this]; exact MeasurableSet.univ

theorem ae_pt {p : Pt → Prop} : (∀ᵐ x ∂Measure.dirac pt, p x) ↔ p pt :=
  ae_dirac_iff (measurableSet_pt _)

theorem integral_kBool (o : ℕ) :
    ∫ x, kBool o x ∂(Measure.dirac true + Measure.dirac false) = if o = 0 then 1 else 0 := by
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
    integral_dirac]
  by_cases ho : o = 0 <;>
    simp only [kBool, ↓reduceIte, Bool.false_eq_true, ho, add_zero, add_neg_cancel]

theorem cases_zmod2 (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = g₁ := by
  revert g; decide

theorem two_cases (q : Two) : q = q₀ ∨ q = q₁ :=
  Quotient.inductionOn q fun g => (cases_zmod2 g).imp (congrArg _) (congrArg _)

theorem q₀_ne_q₁ : q₀ ≠ q₁ := fun h => by
  have h' := QuotientGroup.rightRel_apply.1 (Quotient.exact h)
  rw [Subgroup.mem_bot] at h'
  revert h'; decide

theorem translate_one (q : Two) : quotientTranslate ⊥ 1 q = q :=
  Quotient.inductionOn q fun g => congrArg (Quotient.mk _) (mul_one g)

theorem translate_q₀ : quotientTranslate ⊥ g₁ q₀ = q₁ :=
  congrArg (Quotient.mk _) (one_mul g₁)

theorem translate_q₁ : quotientTranslate ⊥ g₁ q₁ = q₀ :=
  congrArg (Quotient.mk _) (by decide)

theorem toL2_apply (φ : Two → ℂ) (q : Two) : toL2 φ q = φ q :=
  Measure.ae_count_iff.1 (MemLp.coeFn_toLp _) q

theorem ext_two {f f' : Lp ℂ 2 (Measure.count : Measure Two)} (h : ∀ q, f q = f' q) : f = f' :=
  Lp.ext (Measure.ae_count_iff.2 h)

theorem smul_apply_two (c : ℂ) (f : Lp ℂ 2 (Measure.count : Measure Two)) (q : Two) :
    (c • f) q = c * f q :=
  Measure.ae_count_iff.1 (Lp.coeFn_smul c f) q

theorem add_apply_two (f f' : Lp ℂ 2 (Measure.count : Measure Two)) (q : Two) :
    (f + f') q = f q + f' q :=
  Measure.ae_count_iff.1 (Lp.coeFn_add f f') q

theorem δ₀_q₀ : δ₀ q₀ = 1 := if_pos rfl

theorem δ₀_q₁ : δ₀ q₁ = 0 := if_neg q₀_ne_q₁.symm

theorem sgn_q₀ : sgn q₀ = 1 := if_pos rfl

theorem sgn_q₁ : sgn q₁ = -1 := if_neg q₀_ne_q₁.symm

/-- `1 ∉ 𝔸^∅`: the archimedean component must vanish. -/
theorem one_not_mem_awayFrom_empty : (1 : 𝔸[ℚ]) ∉ awayFrom ℚ ∅ := fun h => by
  have h1 : (1 : InfiniteAdeleRing ℚ) = 0 := (mem_awayFrom.1 h).1
  exact one_ne_zero h1

/-- `(0, 1) ∈ 𝔸^∅`. -/
theorem zeroOne_mem_awayFrom_empty : zeroOne ∈ awayFrom ℚ ∅ :=
  mem_awayFrom.2 ⟨rfl, fun v hv => by simp only [Finset.notMem_empty] at hv⟩

/-- `(0, 1) ∉ 𝔸^{v}`: the component at a finite place of `S` must vanish. -/
theorem zeroOne_not_mem_awayFrom (v : HeightOneSpectrum (𝓞 ℚ)) : zeroOne ∉ awayFrom ℚ {v} :=
  fun h => by
    have h1 : (1 : v.adicCompletion ℚ) = 0 := (mem_awayFrom.1 h).2 v (Finset.mem_singleton_self v)
    exact one_ne_zero h1

/-- `(x_S, x^S) ∈ G(ℚ_S)K^S ↔ x^S ∈ K^S`. -/
theorem mem_prodAwayFrom_iff {G H : Type*} [Group G] [Group H] (K : Subgroup H) (x : G × H) :
    x ∈ Subgroup.prodAwayFrom K ↔ x.2 ∈ K := by
  simp only [Subgroup.prodAwayFrom, Subgroup.mem_prod, Subgroup.mem_top, true_and]

/-- `G(ℚ_S)K^S` is `Subgroup.prod ⊤ K^S` (here `K^S = 1`, `G(ℚ_S) = ℤ/2`). -/
theorem prodAwayFrom_eq_prod_top :
    Subgroup.prodAwayFrom (G := Multiplicative (ZMod 2)) (⊥ : Subgroup (Multiplicative (ZMod 2))) =
      Subgroup.prod ⊤ ⊥ :=
  rfl

/-- A nontrivial `S`-component lies in `G(ℚ_S)K^S`. -/
theorem prodAwayFrom_test :
    (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) ∈
      Subgroup.prodAwayFrom (G := Multiplicative (ZMod 2)) ⊥ :=
  (mem_prodAwayFrom_iff _ _).2 (Subgroup.one_mem _)

/-- `Λ = (φ ↦ φ(1))`, `h(x, y) = x`: `(Λ_1 h)(0, 0) = h(1, 0) = 1`. -/
theorem actFst_test :
    actFst (LinearMap.funLeft ℂ ℂ fun _ : Fin 2 => (1 : Fin 2)) (fun x _ => ((x : ℕ) : ℂ)) 0 0 =
      1 := by
  simp only [actFst, Fin.isValue, LinearMap.funLeft_apply, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
    Nat.cast_one]

/-- `Λ_1` leaves the second variable alone: `h(x, y) = y` gives `(Λ_1 h)(0, 0) = h(1, 0) = 0`. -/
theorem actFst_second :
    actFst (LinearMap.funLeft ℂ ℂ fun _ : Fin 2 => (1 : Fin 2)) (fun _ y => ((y : ℕ) : ℂ)) 0 0 =
      0 := by
  simp only [actFst, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
    LinearMap.funLeft_apply]

/-- `h(x, y) = y`: `(Λ_2 h)(0, 0) = h(0, 1) = 1`. -/
theorem actSnd_test :
    actSnd (LinearMap.funLeft ℂ ℂ fun _ : Fin 2 => (1 : Fin 2)) (fun _ y => ((y : ℕ) : ℂ)) 0 0 =
      1 := by
  simp only [actSnd, Fin.isValue, LinearMap.funLeft_apply, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
    Nat.cast_one]

/-- `Λ_2` leaves the first variable alone: `h(x, y) = x` gives `(Λ_2 h)(0, 0) = h(0, 1) = 0`. -/
theorem actSnd_first :
    actSnd (LinearMap.funLeft ℂ ℂ fun _ : Fin 2 => (1 : Fin 2)) (fun x _ => ((x : ℕ) : ℂ)) 0 0 =
      0 := by
  simp only [actSnd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
    LinearMap.funLeft_apply]

/-- `L²(pt) = ℂ` is irreducible. -/
theorem isIrreducibleSubspace_top :
    IsIrreducibleSubspace (⊤ : Subgroup Unit) (Measure.dirac pt) ⊤ := by
  refine ⟨by rw [Submodule.top_coe]; exact isClosed_univ, ?_,
    fun g f _ => ⟨f, Submodule.mem_top, ?_⟩, fun W' _ _ _ => ?_⟩
  · intro h
    have h1 : Lp.const 2 (Measure.dirac pt) (1 : ℂ) = 0 :=
      (Submodule.eq_bot_iff _).1 h _ Submodule.mem_top
    have h2 := Lp.coeFn_const (μ := Measure.dirac pt) (p := 2) (c := (1 : ℂ))
    rw [h1] at h2
    exact zero_ne_one (ae_pt.1 ((Lp.coeFn_zero ℂ 2 _).symm.trans h2))
  · exact (ae_pt (p := fun x => f x = (⇑f ∘ quotientTranslate ⊤ g) x)).2
      (congrArg f (pt_eq _).symm)
  · by_cases h : W' = ⊥
    · exact Or.inl h
    right
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff W').1 h
    have hfq : f pt ≠ 0 := fun h0 => hf0 (Lp.ext (Filter.EventuallyEq.trans
      (show ⇑f =ᵐ[Measure.dirac pt] (0 : Pt → ℂ) from ae_pt.2 h0) (Lp.coeFn_zero ℂ 2 _).symm))
    refine eq_top_iff.2 fun u _ => ?_
    have key : u = (u pt / f pt) • f := Lp.ext (by
      filter_upwards [Lp.coeFn_smul (u pt / f pt) f] with x hx
      rw [hx, pt_eq x, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hfq])
    rw [key]
    exact W'.smul_mem _ hf

/-- `0` is not irreducible. -/
theorem not_isIrreducibleSubspace_bot :
    ¬ IsIrreducibleSubspace (⊤ : Subgroup Unit) (Measure.dirac pt) ⊥ :=
  fun h => h.2.1 rfl

/-- On the point, `L²_disc = L² = ℂ`. -/
theorem discreteSpectrum_point : discreteSpectrum (⊤ : Subgroup Unit) (Measure.dirac pt) = ⊤ := by
  rw [eq_top_iff, discreteSpectrum]
  exact le_trans (le_iSup₂_of_le (⊤ : Submodule ℂ (Lp ℂ 2 (Measure.dirac pt)))
    isIrreducibleSubspace_top le_rfl) (Submodule.le_topologicalClosure _)

/-- On `1 \ ℤ/2`, a line `ℂ v` (`v ≠ 0`) on which every right translation acts by a scalar is
irreducible. -/
theorem isIrreducibleSubspace_line (v : Lp ℂ 2 (Measure.count : Measure Two)) (hv : v ≠ 0)
    (hst : ∀ g, ∃ c : ℂ, ∀ q, v (quotientTranslate ⊥ g q) = c * v q) :
    IsIrreducibleSubspace ⊥ Measure.count (ℂ ∙ v) := by
  refine ⟨Submodule.closed_of_finiteDimensional _, ?_, fun g f hf => ?_, fun W' hW' _ _ => ?_⟩
  · rwa [Ne, Submodule.span_singleton_eq_bot]
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    obtain ⟨c, hc⟩ := hst g
    refine ⟨(a * c) • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v),
      Measure.ae_count_iff.2 fun q => ?_⟩
    simp only [Function.comp_apply, smul_apply_two, hc, mul_assoc]
  · by_cases h : W' = ⊥
    · exact Or.inl h
    right
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W').1 h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hW' hw)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hw0 (by rw [← hc, zero_smul])
    have hvW : v ∈ W' := by
      have : v = c⁻¹ • w := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [this]
      exact W'.smul_mem _ hw
    exact le_antisymm hW' ((Submodule.span_singleton_le_iff_mem _ _).2 hvW)

/-- The constants line is irreducible on `1 \ ℤ/2`. -/
theorem isIrreducibleSubspace_const :
    IsIrreducibleSubspace ⊥ Measure.count (ℂ ∙ toL2 1) := by
  refine isIrreducibleSubspace_line _ (fun h => ?_) fun _ => ⟨1, fun q => ?_⟩
  · have h1 := toL2_apply 1 q₀
    rw [h] at h1
    exact one_ne_zero (h1.symm.trans (Measure.ae_count_iff.1 (Lp.coeFn_zero ℂ 2 _) q₀))
  · simp only [toL2_apply, Pi.one_apply, one_mul]

/-- The sign line is irreducible on `1 \ ℤ/2`. -/
theorem isIrreducibleSubspace_sgn :
    IsIrreducibleSubspace ⊥ Measure.count (ℂ ∙ toL2 sgn) := by
  refine isIrreducibleSubspace_line _ (fun h => ?_) fun g => ?_
  · have h1 := toL2_apply sgn q₀
    rw [h, sgn_q₀] at h1
    exact one_ne_zero (h1.symm.trans (Measure.ae_count_iff.1 (Lp.coeFn_zero ℂ 2 _) q₀))
  · rcases cases_zmod2 g with rfl | rfl
    · exact ⟨1, fun q => by rw [translate_one, one_mul]⟩
    · refine ⟨-1, fun q => ?_⟩
      rcases two_cases q with rfl | rfl
      · rw [translate_q₀, toL2_apply, toL2_apply, sgn_q₀, sgn_q₁, mul_one]
      · rw [translate_q₁, toL2_apply, toL2_apply, sgn_q₀, sgn_q₁, neg_one_mul, neg_neg]

/-- `L² = ℂ²` is not irreducible on `1 \ ℤ/2`: the constants are a proper stable subspace. -/
theorem not_isIrreducibleSubspace_top_two :
    ¬ IsIrreducibleSubspace ⊥ (Measure.count : Measure Two) ⊤ := by
  intro h
  rcases h.2.2.2 _ le_top isIrreducibleSubspace_const.1 isIrreducibleSubspace_const.2.2.1 with
    h1 | h1
  · exact isIrreducibleSubspace_const.2.1 h1
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h1 ▸ Submodule.mem_top (x := toL2 δ₀))
    have e₀ := congrArg (· q₀) ha
    have e₁ := congrArg (· q₁) ha
    simp only [smul_apply_two, toL2_apply, Pi.one_apply, mul_one, δ₀_q₀, δ₀_q₁] at e₀ e₁
    exact one_ne_zero (e₀.symm.trans e₁)

/-- The line of the indicator of a point is not irreducible on `1 \ ℤ/2`: `g₁` moves it off
the line. -/
theorem not_isIrreducibleSubspace_δ₀ :
    ¬ IsIrreducibleSubspace ⊥ Measure.count (ℂ ∙ toL2 δ₀) := by
  intro h
  obtain ⟨f', hf', he⟩ := h.2.2.1 g₁ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf'
  have e := Measure.ae_count_iff.1 he q₁
  simp only [Function.comp_apply, smul_apply_two, translate_q₁, toL2_apply, δ₀_q₀, δ₀_q₁,
    mul_zero] at e
  exact zero_ne_one e

/-- On `1 \ ℤ/2`, `L²_disc = L² = ℂ²` (the constants and the sign line). -/
theorem discreteSpectrum_two : discreteSpectrum ⊥ (Measure.count : Measure Two) = ⊤ := by
  rw [eq_top_iff, discreteSpectrum]
  refine le_trans (fun f _ => ?_) (Submodule.le_topologicalClosure _)
  have hf : f = ((f q₀ + f q₁) / 2) • toL2 1 + ((f q₀ - f q₁) / 2) • toL2 sgn := by
    refine ext_two fun q => ?_
    rcases two_cases q with rfl | rfl
    · simp only [add_apply_two, smul_apply_two, toL2_apply, Pi.one_apply, sgn_q₀]
      ring
    · simp only [add_apply_two, smul_apply_two, toL2_apply, Pi.one_apply, sgn_q₁]
      ring
  rw [hf]
  exact Submodule.add_mem _
    (le_iSup₂ (f := fun W (_ : IsIrreducibleSubspace ⊥ Measure.count W) => W) _
      isIrreducibleSubspace_const (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    (le_iSup₂ (f := fun W (_ : IsIrreducibleSubspace ⊥ Measure.count W) => W) _
      isIrreducibleSubspace_sgn (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

/-- `{(G, σ)}` is cuspidal. -/
theorem isCuspidalClass_singleton :
    IsCuspidalClass (R := fun _ : Bool => Unit) true {⟨true, ()⟩} :=
  ⟨(), Set.mem_singleton _⟩

/-- `{(M, σ)}`, `M ≠ G`, is not cuspidal. -/
theorem not_isCuspidalClass_levi :
    ¬ IsCuspidalClass (R := fun _ : Bool => Unit) true {⟨false, ()⟩} := by
  rintro ⟨σ, h⟩
  simp only [Set.mem_singleton_iff, Sigma.mk.injEq, Bool.true_eq_false, heq_eq_eq, and_true] at h

/-- The empty class is not cuspidal. -/
theorem not_isCuspidalClass_empty : ¬ IsCuspidalClass (R := fun _ : Bool => Unit) true ∅ := by
  rintro ⟨σ, h⟩
  simp only [Set.mem_empty_iff_false] at h

/-- `π = 0`, `ρ = 1` on `ℂ`: the only intertwiner is `0`. -/
theorem intertwiningSubmodule_zero :
    intertwiningSubmodule (ι := Unit) (fun _ => (0 : Module.End ℂ ℂ)) (fun _ => 1)
      (⊤ : Submodule ℂ ℂ) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun T hT => LinearMap.ext fun v => ?_
  have := (mem_intertwiningSubmodule.1 hT).2 () v
  simp only [LinearMap.zero_apply, map_zero] at this
  exact this.symm

/-- `π = 0` does not occur in `ρ = 1` on `ℂ`: `m = 0`. -/
theorem cuspidalMultiplicity_zero :
    cuspidalMultiplicity (ι := Unit) (fun _ => (0 : Module.End ℂ ℂ)) (fun _ => 1)
      (⊤ : Submodule ℂ ℂ) = 0 := by
  rw [cuspidalMultiplicity, intertwiningSubmodule_zero, rank_bot]

/-- No operators: `m(ℂ, ℂ²) = Module.rank ℂ ℂ²`. -/
theorem cuspidalMultiplicity_empty :
    cuspidalMultiplicity (ι := Empty) (V := ℂ) (M := Fin 2 → ℂ) (fun i => i.elim)
      (fun i => i.elim) ⊤ = Module.rank ℂ (Fin 2 → ℂ) := by
  have h : intertwiningSubmodule (ι := Empty) (V := ℂ) (M := Fin 2 → ℂ) (fun i => i.elim)
      (fun i => i.elim) ⊤ = ⊤ :=
    eq_top_iff.2 fun T _ =>
      mem_intertwiningSubmodule.2 ⟨fun _ => Submodule.mem_top, fun i => i.elim⟩
  rw [cuspidalMultiplicity, h, rank_top, (LinearMap.ringLmapEquivSelf ℂ ℂ (Fin 2 → ℂ)).rank_eq]

/-- The trivial `ℂ` occurs twice in the trivial `ℂ²`. -/
theorem cuspidalMultiplicity_empty_eq_two :
    cuspidalMultiplicity (ι := Empty) (V := ℂ) (M := Fin 2 → ℂ) (fun i => i.elim)
      (fun i => i.elim) ⊤ = 2 := by
  rw [cuspidalMultiplicity_empty]
  exact_mod_cast rank_fin_fun (R := ℂ) 2

/-- No operators, `L` the line `ℂ e₀ ⊆ ℂ²`: `m = 1` (against `2` for `L = ℂ²`). -/
theorem cuspidalMultiplicity_line :
    cuspidalMultiplicity (ι := Empty) (V := ℂ) (M := Fin 2 → ℂ) (fun i => i.elim)
      (fun i => i.elim) line₀ = 1 := by
  let e : intertwiningSubmodule (ι := Empty) (V := ℂ) (M := Fin 2 → ℂ) (fun i => i.elim)
      (fun i => i.elim) line₀ ≃ₗ[ℂ] line₀ :=
    { toFun := fun T => ⟨T.1 1, T.2.1 1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun l => ⟨LinearMap.toSpanSingleton ℂ _ l.1,
        fun v => line₀.smul_mem v l.2, fun i => i.elim⟩
      left_inv := fun T => Subtype.ext (LinearMap.ext_ring (one_smul ℂ (T.1 1)))
      right_inv := fun l => Subtype.ext (one_smul ℂ l.1) }
  rw [cuspidalMultiplicity, e.rank_eq, ← Module.finrank_eq_rank,
    finrank_span_singleton (Pi.single_ne_zero_iff.2 one_ne_zero), Nat.cast_one]

/-- For group representations, `m(π, ρ, ⊤) = dim Hom_G(π, ρ)` with Mathlib's
`Representation.IntertwiningMap`. -/
theorem cuspidalMultiplicity_eq_rank_intertwiningMap {G V M : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup M] [Module ℂ M] (π : Representation ℂ G V)
    (ρ : Representation ℂ G M) :
    cuspidalMultiplicity (fun g => π g) (fun g => ρ g) ⊤ =
      Cardinal.lift.{_, _} (Module.rank ℂ (π.IntertwiningMap ρ)) := by
  let e : intertwiningSubmodule (fun g => π g) (fun g => ρ g) ⊤ ≃ₗ[ℂ] π.IntertwiningMap ρ :=
    { toFun := fun T => ⟨T.1, fun g => LinearMap.ext fun v => T.2.2 g v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨f.toLinearMap, fun _ => Submodule.mem_top, fun g v =>
        Representation.IntertwiningMap.isIntertwining π ρ f g v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [cuspidalMultiplicity, e.rank_eq, Cardinal.lift_id]

/-- `K_{G,G,χ} = K_χ`. -/
theorem relativeKernel_self {ι X : Type*} [DecidableEq ι] (Δ₀ : Finset ι)
    (K : Finset ι → X → X → ℂ) (x y : X) : relativeKernel Δ₀ Δ₀ Δ₀ K x y = K Δ₀ x y := by
  simp only [relativeKernel, Finset.Icc_self, Finset.sum_singleton, sdiff_self, Finset.bot_eq_empty,
    Finset.card_empty, pow_zero, one_mul]

/-- Rank one (`Δ₀ = {α}`): `K_{P₀,G,χ} = K_{G,χ} - K_{P₀,χ}`. -/
theorem relativeKernel_rankOne (K : Finset Unit → Unit → Unit → ℂ) :
    relativeKernel {()} ∅ {()} K () () = K {()} () () - K ∅ () () := by
  have h : Finset.Icc (∅ : Finset Unit) {()} = {∅, {()}} := by
    decide
  rw [relativeKernel, h, Finset.sum_pair (Finset.singleton_ne_empty ()).symm]
  simp only [Finset.sdiff_empty, Finset.card_singleton, Finset.sdiff_self, Finset.card_empty,
    pow_one, pow_zero]
  ring

/-- Two classes over one: `J_o = J_{o₁} + J_{o₂} = 1 + 2`. -/
theorem leviClassDistribution_test :
    leviClassDistribution (fun _ : Fin 2 => ()) (fun _ => Set.toFinite _)
      (fun i (_ : Unit) => ((i : ℕ) : ℂ) + 1) () () = 3 := by
  have h : (Set.toFinite ((fun _ : Fin 2 => ()) ⁻¹' {()})).toFinset = Finset.univ := by
    ext i
    simp only [Set.mem_singleton_iff, Set.preimage_const_of_mem, Set.toFinite_toFinset,
      Set.toFinset_univ, Finset.mem_univ]
  simp only [leviClassDistribution, h, Fin.sum_univ_two]
  norm_num

/-- An empty fibre gives `0`. -/
theorem leviClassDistribution_empty (J : Fin 2 → Unit → ℂ) :
    leviClassDistribution (fun _ : Fin 2 => false) (fun _ => Set.toFinite _) J true () = 0 := by
  have h : (Set.toFinite ((fun _ : Fin 2 => false) ⁻¹' {true})).toFinset = ∅ := by
    ext i
    simp only [Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true,
      Set.preimage_const_of_notMem, Set.Finite.toFinset_ofPred, Finset.filter_false,
      Finset.notMem_empty]
  simp only [leviClassDistribution, h, Finset.sum_empty]

/-- `Σ_o ∫ k_o = 1` for `kBool`, where `∫ Σ_o k_o` would be `0`. -/
theorem coarseGeometricExpansion_test :
    coarseGeometricExpansion (Measure.dirac true + Measure.dirac false) kBool = 1 := by
  simp only [coarseGeometricExpansion, integral_kBool, tsum_ite_eq]

/-- `Σ_χ ∫ k_χ = 1` for `kBool`, where `∫ Σ_χ k_χ` would be `0`. -/
theorem coarseSpectralExpansion_test :
    coarseSpectralExpansion (Measure.dirac true + Measure.dirac false) kBool = 1 := by
  simp only [coarseSpectralExpansion, integral_kBool, tsum_ite_eq]

/-- A non-summable family (`k o ≡ 1`, `o ∈ ℕ`, a probability measure) gives `0` (`∑'`). -/
theorem coarseGeometricExpansion_not_summable :
    coarseGeometricExpansion (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => (1 : ℂ)) = 0 := by
  rw [coarseGeometricExpansion]
  exact tsum_eq_zero_of_not_summable fun h => by
    simp only [integral_const, probReal_univ, one_smul, summable_const_iff] at h
    exact one_ne_zero h

/-- A non-summable family (`k χ ≡ 1`, `χ ∈ ℕ`, a probability measure) gives `0` (`∑'`). -/
theorem coarseSpectralExpansion_not_summable :
    coarseSpectralExpansion (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => (1 : ℂ)) = 0 := by
  rw [coarseSpectralExpansion]
  exact tsum_eq_zero_of_not_summable fun h => by
    simp only [integral_const, probReal_univ, one_smul, summable_const_iff] at h
    exact one_ne_zero h

/-- An empty index gives `0`. -/
theorem coarseGeometricExpansion_empty {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (k : Empty → Y → ℂ) : coarseGeometricExpansion μ k = 0 := by
  rw [coarseGeometricExpansion, tsum_empty]

/-- An empty index gives `0`. -/
theorem coarseSpectralExpansion_empty {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (k : Empty → Y → ℂ) : coarseSpectralExpansion μ k = 0 := by
  rw [coarseSpectralExpansion, tsum_empty]

end CoarseSanity
