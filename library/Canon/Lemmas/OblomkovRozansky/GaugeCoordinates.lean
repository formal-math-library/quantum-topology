/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CoordinateSection
import Canon.Lemmas.OblomkovRozansky.GaugeFactorisation

/-!
# The coordinates of a gauge section

On a gauge section an entry of `X` below the diagonal all whose wider entries vanish, and an entry
of `Y₁ - Y₂` all whose narrower entries vanish, are fixed by the root subgroups and change by
characters of the torus.  They are coordinates, so they kill no cochain but zero, and the cochains
that vanish on their zeros, a smaller gauge section, are their multiples.

## Main results

* `OblomkovRozansky.ker_gaugeRestrict`: the cochains vanishing on the zeros of a coordinate.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky

variable {n : ℕ}

/-- An entry of a conjugate by an element of the Borel subgroup, when the entries outside it
vanish. -/
theorem conj_apply_corner {b : borelSubgroup n} {M : Matrix (Fin n) (Fin n) ℂ} {i j : Fin n}
    (h : ∀ p q, i ≤ p → q ≤ j → ¬(p = i ∧ q = j) → M p q = 0) :
    ((b : GL (Fin n) ℂ).val * M * ((b : GL (Fin n) ℂ)⁻¹).val) i j =
      (b : GL (Fin n) ℂ).val i i * M i j * ((b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val j j := by
  have hb : BlockTriangular (b : GL (Fin n) ℂ).val id := b.2
  have hb' : BlockTriangular (((b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ)).val id := (b⁻¹).2
  rw [Subgroup.coe_inv] at hb' ⊢
  rw [Matrix.mul_apply, Finset.sum_eq_single j (fun q _ hq => ?_) (by simp), Matrix.mul_apply,
    Finset.sum_eq_single i (fun p _ hp => ?_) (by simp)]
  · rcases lt_or_gt_of_ne hp with hp | hp
    · simp [hb hp]
    · simp [h p j hp.le le_rfl fun e => hp.ne' e.1]
  · rcases lt_or_gt_of_ne hq with hq | hq
    · rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases lt_or_ge p i with hp | hp
      · simp [hb hp]
      · simp [h p q hp hq.le fun e => hq.ne e.2]
    · simp [hb' hq]

variable {Su Sx : Finset (Root n 1)} {hu : IsNarrowClosed Su} {hx : IsWideClosed Sx} {a : Root n 1}

/-- The translate of an entry of `X` with vanishing wider entries. -/
theorem lowerEntry_smul (h : ∀ b : Root n 1, b.row ≤ a.row → a.col ≤ b.col → b ≠ a → b ∈ Sx)
    (g : EquivGroup Unit n 1) (z : (gaugeSpace Su Sx hu hx).Point) :
    lowerEntry a ((gaugeData Su Sx hu hx).groupHom g • z.1) =
      ((g.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) * ((g.2.1 0 : GL (Fin n) ℂ).val a.col a.col *
        lowerEntry a z.1 * (((g.2.1 0)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val a.row a.row) := by
  show (((g.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • ((g.2.1 0 : GL (Fin n) ℂ).val * z.1.config.X *
    ((g.2.1 0 : GL (Fin n) ℂ)⁻¹).val)) a.col a.row = _
  rw [Matrix.smul_apply, smul_eq_mul, conj_apply_corner fun p q hp hq hne => ?_]
  · rfl
  have hqp : q < p := lt_of_le_of_lt hq (lt_of_lt_of_le a.row_lt_col hp)
  exact z.2.2.2.2 _ (h ⟨0, q, p, hqp⟩ hq hp fun e =>
    hne ⟨congrArg Root.col e, congrArg Root.row e⟩)

/-- The translate of an entry of `Y₁ - Y₂` with vanishing narrower entries. -/
theorem upperDifference_smul
    (h : ∀ b : Root n 1, a.row ≤ b.row → b.col ≤ a.col → b ≠ a → b ∈ Su)
    (g : EquivGroup Unit n 1) (z : (gaugeSpace Su Sx hu hx).Point) :
    upperDifference a ((gaugeData Su Sx hu hx).groupHom g • z.1) =
      ((g.2.2.1 ^ 2 * g.2.2.2 ^ 2 : ℂˣ) : ℂ) * ((g.2.1 0 : GL (Fin n) ℂ).val a.row a.row *
        upperDifference a z.1 *
          (((g.2.1 0)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val a.col a.col) := by
  show (((g.2.2.1 ^ 2 * g.2.2.2 ^ 2 : ℂˣ) : ℂ) • ((g.2.1 0 : GL (Fin n) ℂ).val * z.1.config.Y 0 *
        ((g.2.1 0 : GL (Fin n) ℂ)⁻¹).val) -
      ((g.2.2.1 ^ 2 * g.2.2.2 ^ 2 : ℂˣ) : ℂ) • ((g.2.1 0 : GL (Fin n) ℂ).val * z.1.config.Y 1 *
        ((g.2.1 0 : GL (Fin n) ℂ)⁻¹).val)) a.row a.col = _
  rw [← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.smul_apply, smul_eq_mul,
    conj_apply_corner fun p q hp hq hne => ?_]
  · rfl
  by_cases hpq : p < q
  · exact z.2.2.2.1 _ (h ⟨0, p, q, hpq⟩ hp hq fun e =>
      hne ⟨congrArg Root.row e, congrArg Root.col e⟩)
  · simp [z.1.config.Y_strict _ p q (not_lt.1 hpq)]

theorem unitRootSubgroup_diag (r : Root n 1) (t : ℂ) (i : Fin n) :
    ((rootSubgroup r t : EquivGroup Unit n 1).2.1 0 : GL (Fin n) ℂ).val i i = 1 := by
  have hne : ¬(r.row = i ∧ r.col = i) := fun e => r.row_lt_col.ne (e.1.trans e.2.symm)
  have hc : r.copy = 0 := Subsingleton.elim _ _
  simp [rootSubgroup, hc, transvection, hne]

theorem unitRootSubgroup_inv_diag (r : Root n 1) (t : ℂ) (i : Fin n) :
    ((((rootSubgroup r t : EquivGroup Unit n 1).2.1 0)⁻¹ : borelSubgroup n) :
      GL (Fin n) ℂ).val i i = 1 := by
  simpa [unitRootSubgroup_diag] using
    borel_diag_mul_inv ((rootSubgroup r t : EquivGroup Unit n 1).2.1 0) i

theorem lowerEntry_mem (a : Root n 1) : lowerEntry a ∈ framedRing n 2 :=
  config_mem_framedRing (X_mem_configRing a.col a.row)

theorem upperDifference_mem (a : Root n 1) : upperDifference a ∈ framedRing n 2 :=
  sub_mem (config_mem_framedRing (Y_mem_configRing 0 a.row a.col))
    (config_mem_framedRing (Y_mem_configRing 1 a.row a.col))

/-- An entry of `X` with vanishing wider entries, as a function fixed by the root subgroups. -/
def lowerCoordinate (h : ∀ b : Root n 1, b.row ≤ a.row → a.col ≤ b.col → b ≠ a → b ∈ Sx) :
    (gaugeSpace Su Sx hu hx).rootInvariants :=
  ⟨fun z => lowerEntry a z.1, ⟨⟨lowerEntry a, lowerEntry_mem a, rfl⟩,
    fun g z => (congrArg (fun b => lowerEntry a (b • z.1))
      (map_one (gaugeData Su Sx hu hx).groupHom)).trans
        (congrArg (lowerEntry a) (one_smul _ z.1))⟩,
    fun r t z => (lowerEntry_smul h _ z).trans (by
      rw [unitRootSubgroup_diag, unitRootSubgroup_inv_diag]
      simp [rootSubgroup])⟩

/-- An entry of `Y₁ - Y₂` with vanishing narrower entries, as a function fixed by the root
subgroups. -/
def upperCoordinate (h : ∀ b : Root n 1, a.row ≤ b.row → b.col ≤ a.col → b ≠ a → b ∈ Su) :
    (gaugeSpace Su Sx hu hx).rootInvariants :=
  ⟨fun z => upperDifference a z.1, ⟨⟨upperDifference a, upperDifference_mem a, rfl⟩,
    fun g z => (congrArg (fun b => upperDifference a (b • z.1))
      (map_one (gaugeData Su Sx hu hx).groupHom)).trans
        (congrArg (upperDifference a) (one_smul _ z.1))⟩,
    fun r t z => (upperDifference_smul h _ z).trans (by
      rw [unitRootSubgroup_diag, unitRootSubgroup_inv_diag]
      simp [rootSubgroup])⟩

/-- The character by which the torus changes an entry of `X` below the diagonal. -/
def lowerWeight (a : Root n 1) : ScaledTorus n 1 →* ℂˣ where
  toFun s := s.2.1 ^ 2 * s.1 0 a.row * (s.1 0 a.col)⁻¹
  map_one' := by simp
  map_mul' s t := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, mul_pow, mul_inv]
    ac_rfl

theorem lowerCoordinate_torus
    (h : ∀ b : Root n 1, b.row ≤ a.row → a.col ≤ b.col → b ≠ a → b ∈ Sx) (s : ScaledTorus n 1)
    (z : (gaugeSpace Su Sx hu hx).Point) :
    lowerEntry a ((gaugeData Su Sx hu hx).groupHom (torusIncl Unit n 1 s)⁻¹ • z.1) =
      (lowerWeight a s : ℂ) * lowerEntry a z.1 := by
  rw [← map_inv, lowerEntry_smul h]
  simp only [torusIncl, strongIncl, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply,
    MonoidHom.coe_mk, OneHom.coe_mk, Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, ← map_inv,
    coe_borelDiag, Matrix.diagonal_apply_eq, inv_inv]
  simp [lowerWeight]
  ring

/-! ### Translations -/

/-- The translate of a framed configuration in `X` and in the `Y` of the first copy. -/
def shiftPoint (E : Matrix (Fin n) (Fin n) ℂ)
    (F : {A : Matrix (Fin n) (Fin n) ℂ // ∀ i j, j ≤ i → A i j = 0}) (z : FramedPoint n 2)
    (t : ℂ) : FramedPoint n 2 :=
  ⟨⟨z.config.X + t • E, z.config.g,
    fun k => z.config.Y k + (![t • F.1, 0] : Fin 2 → Matrix (Fin n) (Fin n) ℂ) k,
    fun k i j hij => by fin_cases k <;> simp [z.config.Y_strict _ i j hij, F.2 i j hij]⟩, z.v⟩

theorem shiftPoint_zero (E : Matrix (Fin n) (Fin n) ℂ)
    (F : {A : Matrix (Fin n) (Fin n) ℂ // ∀ i j, j ≤ i → A i j = 0}) (z : FramedPoint n 2) :
    shiftPoint E F z 0 = z := by
  refine FramedPoint.ext (ConfigPoint.ext ?_ rfl (funext fun k => ?_)) rfl
  · simp [shiftPoint]
  · fin_cases k <;> simp [shiftPoint]

/-- Translations in `X` and in `Y` of a function growing at unit speed. -/
theorem isTranslation_shiftPoint {E : Matrix (Fin n) (Fin n) ℂ}
    {F : {A : Matrix (Fin n) (Fin n) ℂ // ∀ i j, j ≤ i → A i j = 0}} {x : FramedPoint n 2 → ℂ}
    (hx' : x ∈ framedRing n 2) (hadd : ∀ z t, x (shiftPoint E F z t) = x z + t)
    (hk : ∀ z ∈ gaugeSet Su Sx, ∀ t, shiftPoint E F z t ∈ gaugeSet Su Sx) :
    IsTranslation (gaugeSpace Su Sx hu hx).ring (fun z => x z.1)
      fun z t => ⟨shiftPoint E F z.1 t, hk z.1 z.2 t⟩ where
  mem := ⟨x, hx', rfl⟩
  zero z := Subtype.ext (shiftPoint_zero E F z.1)
  add z t := hadd z.1 t
  affine := by
    rintro _ ⟨b, hb, rfl⟩
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨c, hc, rfl⟩ | ⟨i, rfl⟩
      · induction hc using Algebra.adjoin_induction with
        | mem w hw =>
          refine Algebra.subset_adjoin ⟨⟨_, config_mem_framedRing (Algebra.subset_adjoin hw), rfl⟩,
            ?_⟩
          rcases hw with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
          · exact ⟨E p.1 p.2, fun z t => by simp [shiftPoint, SectionData.restriction]⟩
          · exact ⟨0, fun z t => by simp [shiftPoint, SectionData.restriction]⟩
          · exact ⟨0, fun z t => by simp [shiftPoint, SectionData.restriction]⟩
          · refine ⟨(![F.1, 0] : Fin 2 → Matrix (Fin n) (Fin n) ℂ) k i j, fun z t => ?_⟩
            fin_cases k <;> simp [shiftPoint, SectionData.restriction]
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add u w _ _ hu hw => exact add_mem hu hw
        | mul u w _ _ hu hw => exact mul_mem hu hw
      · exact Algebra.subset_adjoin ⟨⟨_, v_mem_framedRing i, rfl⟩, 0,
          fun z t => by simp [shiftPoint, SectionData.restriction]⟩
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add u w _ _ hu hw => exact add_mem hu hw
    | mul u w _ _ hu hw => exact mul_mem hu hw

/-- An entry of `X` below the diagonal is a coordinate of a gauge section on which it is not put
to zero. -/
theorem isTranslation_lowerEntry (ha : a ∉ Sx) :
    ∃ k, IsTranslation (gaugeSpace Su Sx hu hx).ring (fun z => lowerEntry a z.1) k := by
  refine ⟨_, isTranslation_shiftPoint (E := Matrix.single a.col a.row 1)
    (F := ⟨0, fun _ _ _ => rfl⟩) (lowerEntry_mem a)
    (fun z t => by simp [lowerEntry, shiftPoint]) fun z hz t => ?_⟩
  refine ⟨hz.1, hz.2.1, fun b hb => ?_, fun b hb => ?_⟩
  · simpa [upperDifference, shiftPoint] using hz.2.2.1 b hb
  · have hne : ¬(a.col = b.col ∧ a.row = b.row) := fun e =>
      ha (Root.ext' (Subsingleton.elim a.copy b.copy) e.2 e.1 ▸ hb)
    simpa [lowerEntry, shiftPoint, hne] using hz.2.2.2 b hb

/-- An entry of `Y₁ - Y₂` is a coordinate of a gauge section on which it is not put to zero. -/
theorem isTranslation_upperDifference (ha : a ∉ Su) :
    ∃ k, IsTranslation (gaugeSpace Su Sx hu hx).ring (fun z => upperDifference a z.1) k := by
  refine ⟨_, isTranslation_shiftPoint (E := 0)
    (F := ⟨Matrix.single a.row a.col 1, fun i j hij => Matrix.single_apply_of_ne _ _ _ _ _
      fun e => not_lt.2 hij (e.1 ▸ e.2 ▸ a.row_lt_col)⟩) (upperDifference_mem a)
    (fun z t => by simp [upperDifference, shiftPoint]; ring) fun z hz t => ?_⟩
  refine ⟨hz.1, hz.2.1, fun b hb => ?_, fun b hb => ?_⟩
  · have hne : ¬(a.row = b.row ∧ a.col = b.col) := fun e =>
      ha (Root.ext' (Subsingleton.elim a.copy b.copy) e.1 e.2 ▸ hb)
    simpa [upperDifference, shiftPoint, hne] using hz.2.2.1 b hb
  · simpa [lowerEntry, shiftPoint] using hz.2.2.2 b hb

/-! ### Restriction to a smaller section -/

variable {Su' Sx' : Finset (Root n 1)} {hu' : IsNarrowClosed Su'} {hx' : IsWideClosed Sx'}

theorem gaugeSet_anti (h₁ : Su ⊆ Su') (h₂ : Sx ⊆ Sx') : gaugeSet Su' Sx' ⊆ gaugeSet Su Sx :=
  fun _ hz => ⟨hz.1, hz.2.1, fun b hb => hz.2.2.1 b (h₁ hb), fun b hb => hz.2.2.2 b (h₂ hb)⟩

/-- The inclusion of a smaller gauge section. -/
def gaugeIncl (h₁ : Su ⊆ Su') (h₂ : Sx ⊆ Sx') :
    CopyMap (gaugeSpace Su' Sx' hu' hx') (gaugeSpace Su Sx hu hx) where
  toFun z := ⟨z.1, gaugeSet_anti h₁ h₂ z.2⟩
  copies := id
  groupPart := 1
  groupPart_regular a _ := Subalgebra.algebraMap_mem _ (a 1)
  regular := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  map_smul _ _ := rfl

variable (X : MixedFactorization (configurationSpace n 2) (potential n)) {ι : Type}
  (φ : (framedSpace n 2).CoverFamily ι)

/-- The pullback of a family to a gauge section. -/
abbrev gaugeCover (Su Sx : Finset (Root n 1)) (hu : IsNarrowClosed Su) (hx : IsWideClosed Sx) :
    (gaugeSpace Su Sx hu hx).CoverFamily ι :=
  CoverFamily.pull (sectionMap (gaugeData Su Sx hu hx)) φ

/-- The Čech module of a factorisation on a gauge section. -/
abbrev gaugeCech (Su Sx : Finset (Root n 1)) (hu : IsNarrowClosed Su) (hx : IsWideClosed Sx) :=
  (gaugeObj X hu hx).cechModule (gaugeCover φ Su Sx hu hx)

theorem gaugeObj_diff (h₁ : Su ⊆ Su') (h₂ : Sx ⊆ Sx') :
    (gaugeObj X hu' hx').diff =
      fun T z => (gaugeObj X hu hx).diff T ((gaugeIncl h₁ h₂).toFun z) := by
  have e : (gaugeMap Su' Sx' hu' hx').pull X.diff = fun T z =>
      (gaugeMap Su Sx hu hx).pull X.diff T ((gaugeIncl (hu := hu) (hx := hx) h₁ h₂).toFun z) := by
    funext T z
    simp only [Forms.reindex_apply]
    rfl
  exact e

/-- Restriction of the cochains to a smaller gauge section. -/
def gaugeRestrict (h₁ : Su ⊆ Su') (h₂ : Sx ⊆ Sx') :
    (gaugeCech X φ Su Sx hu hx).carrier →ₗ[MvPolynomial ι ℂ]
      (gaugeCech X φ Su' Sx' hu' hx').carrier where
  toFun m := (gaugeIncl h₁ h₂).compForms (gaugeObj X hu hx).rep (gaugeObj X hu' hx').rep m
  map_add' _ _ := rfl
  map_smul' p m := Subtype.ext (funext fun T => funext fun z => by
    show ((gaugeCover φ Su Sx hu hx).eval p : (gaugeSpace Su Sx hu hx).Point → ℂ)
        ((gaugeIncl h₁ h₂).toFun z) • m.1 T ((gaugeIncl h₁ h₂).toFun z) =
      ((gaugeCover φ Su' Sx' hu' hx').eval p : (gaugeSpace Su' Sx' hu' hx').Point → ℂ) z •
        m.1 T ((gaugeIncl h₁ h₂).toFun z)
    rw [CoverFamily.eval_pull, CoverFamily.eval_pull]
    rfl)

theorem differential_gaugeRestrict (h₁ : Su ⊆ Su') (h₂ : Sx ⊆ Sx')
    (m : (gaugeCech X φ Su Sx hu hx).carrier) :
    gaugeRestrict X φ (hu' := hu') (hx' := hx') h₁ h₂
        ((gaugeCech X φ Su Sx hu hx).differential m) =
      (gaugeCech X φ Su' Sx' hu' hx').differential (gaugeRestrict X φ h₁ h₂ m) :=
  Subtype.ext ((gaugeIncl (hu := hu) (hx := hx) h₁ h₂).totalOp_comp rfl (gaugeObj X hu hx)
    (ρ := (gaugeObj X hu' hx').rep) (σ := (gaugeObj X hu' hx').sign)
    (d := (gaugeObj X hu' hx').diff) (gaugeObj X hu' hx').rational (fun _ _ _ => rfl) rfl
    (gaugeObj_diff X h₁ h₂) (m := m.1) m.2.1).symm

theorem action_gaugeRestrict (h₁ : Su ⊆ Su') (h₂ : Sx ⊆ Sx') (x : ScaledTorus n 1 × ℤˣ)
    (m : (gaugeCech X φ Su Sx hu hx).carrier) :
    (gaugeCech X φ Su' Sx' hu' hx').action x (gaugeRestrict X φ h₁ h₂ m) =
      gaugeRestrict X φ h₁ h₂ ((gaugeCech X φ Su Sx hu hx).action x m) := by
  obtain ⟨s, u⟩ := x
  have h := fun M => ((gaugeIncl (hu := hu) (hx := hx) (hu' := hu') (hx' := hx') h₁
    h₂).formsAction_comp rfl
    (ρ := (gaugeObj X hu hx).rep) (ρ' := (gaugeObj X hu' hx').rep) (s := s) (c := 1)
    (fun w => (one_smul ℂ _).symm) M).trans (one_smul ℂ _)
  refine Subtype.ext ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine ((gaugeObj X hu' hx').fixedAction_one_right s _).trans
      ((h m.1).trans (funext fun T => funext fun z => ?_))
    exact congrFun (congrFun ((gaugeObj X hu hx).fixedAction_one_right s m).symm T) _
  · refine ((gaugeObj X hu' hx').fixedAction_neg_one s _).trans
      ((h (Forms.totalSign (gaugeObj X hu hx).sign m.1)).trans
        (funext fun T => funext fun z => ?_))
    exact congrFun (congrFun ((gaugeObj X hu hx).fixedAction_neg_one s m).symm T) _

theorem gaugeRestrict_surjective (h₁ : Su ⊆ Su') (h₂ : Sx ⊆ Sx') :
    Function.Surjective (gaugeRestrict X φ (hu := hu) (hx := hx) (hu' := hu') (hx' := hx')
      h₁ h₂) := by
  intro m
  have h : ∀ T, ∃ f ∈ regularMaps (gaugeSpace Su Sx hu hx).ring X.carrier,
      (fun z => f ((gaugeIncl h₁ h₂).toFun z)) = m.1 T := fun T => by
    refine regularMaps_induction (P := fun g => ∃ f ∈ regularMaps (gaugeSpace Su Sx hu hx).ring
      X.carrier, (fun z => f ((gaugeIncl h₁ h₂).toFun z)) = g) (m.2.1 T) (fun b hb v => ?_) ?_
    · obtain ⟨b, hb, rfl⟩ := hb
      refine ⟨fun z => b z.1 • v, ?_, rfl⟩
      exact smul_vec_mem_regularMaps (R := (gaugeSpace Su Sx hu hx).ring)
        (a := fun z : (gaugeSpace Su Sx hu hx).Point => b z.1)
        (show _ ∈ (gaugeSpace Su Sx hu hx).ring from ⟨b, hb, rfl⟩) v
    · rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
      exact ⟨f + f', add_mem hf hf', rfl⟩
  choose f hf hfm using h
  exact ⟨⟨f, mem_fixedCochains_unit.2 hf⟩, Subtype.ext (funext hfm)⟩

/-- A coordinate of a gauge section kills no cochain. -/
theorem cechScalar_injective (x : (gaugeSpace Su Sx hu hx).rootInvariants)
    (hk : ∃ k, IsTranslation (gaugeSpace Su Sx hu hx).ring
      (x : (gaugeSpace Su Sx hu hx).Point → ℂ) k) :
    Function.Injective ((gaugeObj X hu hx).cechScalar (gaugeCover φ Su Sx hu hx) x) := by
  obtain ⟨k, hk⟩ := hk
  refine (injective_iff_map_eq_zero _).2 fun m hm => Subtype.ext (funext fun T => ?_)
  exact hk.eq_zero_of_smul_eq_zero (m.2.1 T) fun z =>
    congrFun (congrFun (congrArg Subtype.val hm) T) z

/-- The cochains vanishing on the zeros of a coordinate are its multiples. -/
theorem ker_gaugeRestrict (h₁ : Su ⊆ Su') (h₂ : Sx ⊆ Sx')
    (x : (gaugeSpace Su Sx hu hx).rootInvariants)
    (hk : ∃ k, IsTranslation (gaugeSpace Su Sx hu hx).ring
      (x : (gaugeSpace Su Sx hu hx).Point → ℂ) k)
    (hzero : ∀ z : (gaugeSpace Su Sx hu hx).Point,
      (x : (gaugeSpace Su Sx hu hx).Point → ℂ) z = 0 ↔ z.1 ∈ gaugeSet Su' Sx') :
    LinearMap.ker (gaugeRestrict X φ (hu' := hu') (hx' := hx') h₁ h₂) =
      LinearMap.range ((gaugeObj X hu hx).cechScalar (gaugeCover φ Su Sx hu hx) x) := by
  obtain ⟨k, hk⟩ := hk
  refine le_antisymm (fun m hm => ?_) ?_
  · have e : gaugeRestrict X φ (hu' := hu') (hx' := hx') h₁ h₂ m = 0 := hm
    have h : ∀ T, ∃ g ∈ regularMaps (gaugeSpace Su Sx hu hx).ring X.carrier,
        ∀ z, m.1 T z = (x : (gaugeSpace Su Sx hu hx).Point → ℂ) z • g z := fun T =>
      hk.exists_eq_smul (m.2.1 T) fun z hz => congrFun (congrFun (congrArg Subtype.val e) T)
        (⟨z.1, (hzero z).1 hz⟩ : (gaugeSpace Su' Sx' hu' hx').Point)
    choose g hg hgm using h
    exact ⟨⟨g, mem_fixedCochains_unit.2 hg⟩,
      Subtype.ext (funext fun T => funext fun z => (hgm T z).symm)⟩
  · rintro _ ⟨m, rfl⟩
    refine LinearMap.mem_ker.2 (Subtype.ext (funext fun T => funext fun z => ?_))
    show (x : (gaugeSpace Su Sx hu hx).Point → ℂ) _ • _ = _
    exact (congrArg (· • m.1 T ((gaugeIncl h₁ h₂).toFun z)) ((hzero _).2 z.2)).trans
      (zero_smul ℂ (m.1 T ((gaugeIncl h₁ h₂).toFun z)))

end OblomkovRozansky
