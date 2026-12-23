/-
The sign of transport along a family of linear maps, by the orientations of their determinant lines.
-/
import Canon.Lemmas.InstantonFloer.FramingChain
import Canon.Lemmas.Supplements.DeterminantLine.FramingRay

/-!
# Transport of orientations of determinant lines

The determinant lines of the maps of a path form a line bundle: a framing of all maps near a time
trivialises it there.  So the path carries an orientation of the first line to one of the last line.
The sign of transport of two framings compares the orientation that the first one induces on the
first line, carried along the path, with the one that the second framing induces on the last line.

## Main definition

* `Supplements.DeterminantLine.IsContinuousOrientation`: continuous families of orientations.

## Main results

* `Supplements.DeterminantLine.isInducedBy_smul_iff`: the relative sign of two framings is that of
  the orientations which they induce.
* `Supplements.DeterminantLine.transportSign_iff_exists_ray`: the sign of transport is that of the
  orientations at the two ends of a continuous family.
-/

open SingularInstanton Module Set
open FloerAnalysis.Orientation (relSign_trans natCard_orientations)

noncomputable section

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {f g : Border U T}

section

variable {D : U → T} {hD : IsLinearMap ℝ fun u : U0 => D u} {o o' : Ray ℝ (Line hD T0)}

/-- **The relative sign** of two framings is that of the orientations which they induce: if the
first one induces `o`, then the second one induces `o` times the relative sign. -/
theorem isInducedBy_smul_iff (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0)
    (ho : IsInducedBy f o) (σ : ℤˣ) :
    IsInducedBy g (σ • o) ↔ relSign D (U0 : Set U) T0 Q0 f g = σ := by
  have hf' : f.IsFraming D U0 T0 univ := ⟨hf.1, fun _ => trivial, hf.2.2⟩
  have hg' : g.IsFraming D U0 T0 univ := ⟨hg.1, fun _ => trivial, hg.2.2⟩
  obtain ⟨e, he⟩ := exists_equiv_isInducedBy hD T0 (Q0 := univ) (fun _ _ => trivial) trivial hf'
  have hr : Equivalence fun f g : {f : Border U T // f.IsFraming D U0 T0 univ} =>
      relSign D U0 T0 univ f.1 g.1 = 1 :=
    ⟨fun f => relSign_self f.2 U0.zero_mem T0.zero_mem hD.map_zero,
      fun h => (relSign_comm hD).trans h,
      fun {f g k} h h' => by rw [← relSign_trans hD f.2 g.2 k.2, h, h', one_mul]⟩
  have h1 : IsInducedBy g o ↔ relSign D (U0 : Set U) T0 Q0 f g = 1 := by
    rw [FarFloer.Taubes.relSign_eq_univ hf hg, he ⟨g, hg'⟩, ← (he ⟨f, hf'⟩ o).1 ho,
      e.apply_eq_iff_eq, hr.quot_mk_eq_iff, relSign_comm hD]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [one_smul, h1, Units.val_one]
  · have h2 := natCard_orientations hD (Q0 := univ) (fun _ _ => trivial) trivial hf'
    rw [Nat.card_congr e, Nat.card_eq_two_iff' o] at h2
    have e1 : (-1 : ℤˣ) • o = -o := by
      induction o using Module.Ray.ind with
      | h v hv => simp only [smul_rayOfNeZero, Units.smul_def, Units.val_neg, Units.val_one,
          neg_smul, one_smul, neg_rayOfNeZero]
    have hn : IsInducedBy g (-o) ↔ ¬ IsInducedBy g o := by
      rw [he ⟨g, hg'⟩, he ⟨g, hg'⟩]
      exact ⟨fun h h' => Module.Ray.ne_neg_self o (h'.symm.trans h), fun h =>
        h2.unique h (Module.Ray.ne_neg_self o).symm⟩
    rw [e1, hn, h1]
    rcases Int.isUnit_iff.1 (isUnit_relSign hD hf hg) with h | h <;> simp [h]

/-- A framing induces only one orientation. -/
theorem IsInducedBy.unique (hf : f.IsFraming D U0 T0 Q0) (h : IsInducedBy f o)
    (h' : IsInducedBy f o') : o = o' := by
  have hf' : f.IsFraming D U0 T0 univ := ⟨hf.1, fun _ => trivial, hf.2.2⟩
  obtain ⟨e, he⟩ := exists_equiv_isInducedBy hD T0 (Q0 := univ) (fun _ _ => trivial) trivial hf'
  exact ((he ⟨f, hf'⟩ o).1 h).symm.trans ((he ⟨f, hf'⟩ o').1 h')

end

variable {D : ℝ → U → T} {a b : ℝ} {hD : ∀ t ∈ Icc a b, IsLinearMap ℝ fun u : U0 => D t u}
  {o : ∀ t (ht : t ∈ Icc a b), Ray ℝ (Line (hD t ht) T0)}

variable (Q0 o) in
/-- The orientations `o t` of the determinant lines of the maps `D t`, `a ≤ t ≤ b`, *depend
continuously* on `t`: on each part of a subdivision of the interval there is a framing of all the
maps, whose solutions depend continuously on `t`, and which induces all the orientations `o t` or
all their opposites. -/
def IsContinuousOrientation : Prop :=
  ∃ (N : ℕ) (r : Fin (N + 2) → ℝ) (g : Fin (N + 1) → Border U T),
    r 0 = a ∧ r (Fin.last (N + 1)) = b ∧ StrictMono r ∧
      ∀ i : Fin (N + 1), FramesOn D U0 T0 Q0 (r i.castSucc) (r i.succ) (g i) ∧
        ∃ σ : ℤˣ, ∀ t ht, t ∈ Icc (r i.castSucc) (r i.succ) → IsInducedBy (g i) (σ • o t ht)

/-- The orientations of a continuous family, or all their opposites, depend continuously on `t`. -/
theorem IsContinuousOrientation.smul (h : IsContinuousOrientation Q0 o) (τ : ℤˣ) :
    IsContinuousOrientation Q0 fun t ht => τ • o t ht := by
  obtain ⟨N, r, g, h0, h1, hm, hg⟩ := h
  refine ⟨N, r, g, h0, h1, hm, fun i => ⟨(hg i).1, ?_⟩⟩
  obtain ⟨σ, hσ⟩ := (hg i).2
  refine ⟨σ * τ, fun t ht hi => ?_⟩
  rw [smul_smul, mul_assoc, Int.units_mul_self, mul_one]
  exact hσ t ht hi

/-- A chain of framings carries an orientation along. -/
theorem exists_isContinuousOrientation {f₀ f₁ : Border U T} {s : ℤ}
    (h : FramingChain D (U0 : Set U) T0 Q0 a b f₀ f₁ s)
    (hD : ∀ t ∈ Icc a b, IsLinearMap ℝ fun u : U0 => D t u) (h₀ : f₀.IsFraming (D a) U0 T0 Q0)
    (h₁ : f₁.IsFraming (D b) U0 T0 Q0) :
    ∃ o : ∀ t (ht : t ∈ Icc a b), Ray ℝ (Line (hD t ht) T0), IsContinuousOrientation Q0 o ∧
      IsInducedBy f₀ (o a ⟨le_rfl, h.lt.le⟩) ∧
        ∀ σ : ℤˣ, (σ : ℤ) = s → IsInducedBy f₁ (σ • o b ⟨h.lt.le, le_rfl⟩) := by
  induction h with
  | @single a b f₀ f₁ g hab hg =>
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    choose x hx using fun t ht => exists_isInducedBy (hD := hD t ht)
      (⟨(hg.1 t ht).1, fun _ => trivial, (hg.1 t ht).2.2⟩ : g.IsFraming (D t) U0 T0 univ)
    obtain ⟨σ₀, hσ₀⟩ := isUnit_relSign (hD a ha) (hg.1 a ha) h₀
    refine ⟨fun t ht => σ₀ • x t ht, ⟨0, ![a, b], fun _ => g, rfl, rfl, ?_, fun i => ?_⟩, ?_,
      fun σ hσ => ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      exact hab
    · fin_cases i
      exact ⟨hg, σ₀, fun t ht _ => by simpa [smul_smul, Int.units_mul_self] using hx t ht⟩
    · exact (isInducedBy_smul_iff (hg.1 a ha) h₀ (hx a ha) σ₀).2 hσ₀.symm
    · obtain ⟨τ, hτ⟩ := isUnit_relSign (hD b hb) (hg.1 b hb) h₁
      rw [relSign_comm (hD a ha), ← hσ₀, ← hτ, ← Units.val_mul, Units.val_inj] at hσ
      rw [hσ, smul_smul, mul_right_comm, Int.units_mul_self, one_mul]
      exact (isInducedBy_smul_iff (hg.1 b hb) h₁ (hx b hb) τ).2 hτ.symm
  | @cons a b c f₀ f₁ g s hab hg h ih =>
    have hbc := h.lt
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have h₂ : ∀ t ∈ Icc b c, t ∈ Icc a c := fun t ht => ⟨hab.le.trans ht.1, ht.2⟩
    have h₁' : ∀ t ∈ Icc a b, t ∈ Icc a c := fun t ht => ⟨ht.1, ht.2.trans hbc.le⟩
    obtain ⟨o', ⟨N, r, k, h0, h1, hm, hk⟩, hg', hf₁⟩ := ih (fun t ht => hD t (h₂ t ht))
      (hg.1 b hb) h₁
    choose x hx using fun t ht => exists_isInducedBy (hD := hD t (h₁' t ht))
      (⟨(hg.1 t ht).1, fun _ => trivial, (hg.1 t ht).2.2⟩ : g.IsFraming (D t) U0 T0 univ)
    obtain ⟨σ₀, hσ₀⟩ := isUnit_relSign (hD a ⟨le_rfl, (hab.trans hbc).le⟩) (hg.1 a ha) h₀
    let y : ∀ t (ht : t ∈ Icc a c), Ray ℝ (Line (hD t ht) T0) := fun t ht =>
      if h : t ≤ b then x t ⟨ht.1, h⟩ else o' t ⟨(not_le.1 h).le, ht.2⟩
    have hy₁ : ∀ t (ht : t ∈ Icc a b), y t (h₁' t ht) = x t ht := fun t ht => dif_pos ht.2
    have hy₂ : ∀ t (ht : t ∈ Icc b c), y t (h₂ t ht) = o' t ht := fun t ht => by
      rcases ht.1.eq_or_lt with rfl | hlt
      · exact (hy₁ b hb).trans ((hx b hb).unique (hg.1 b hb) hg')
      · exact dif_neg hlt.not_ge
    refine ⟨fun t ht => σ₀ • y t ht, ⟨N + 1, Fin.cons a r, Fin.cons g k, rfl, ?_, ?_, fun i => ?_⟩,
      ?_, fun σ hσ => ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, h1]
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [h0] using hab
      · simpa using hm (Fin.castSucc_lt_succ (i := i))
    · refine Fin.cases ?_ (fun i => ?_) i
      · refine ⟨?_, σ₀, fun t ht ht' => ?_⟩
        · change FramesOn D U0 T0 Q0 a (r 0) g
          rwa [h0]
        · change t ∈ Icc a (r 0) at ht'
          change IsInducedBy g (σ₀ • σ₀ • y t ht)
          rw [h0] at ht'
          rw [smul_smul, Int.units_mul_self, one_smul, hy₁ t ht']
          exact hx t ht'
      · obtain ⟨hf, σ, hσ⟩ := hk i
        refine ⟨hf, σ * σ₀, fun t ht ht' => ?_⟩
        change t ∈ Icc (r i.castSucc) (r i.succ) at ht'
        change IsInducedBy (k i) ((σ * σ₀) • σ₀ • y t ht)
        have htb : t ∈ Icc b c := ⟨h0.ge.trans ((hm.monotone (Fin.zero_le _)).trans ht'.1),
          ht'.2.trans ((hm.monotone (Fin.le_last _)).trans h1.le)⟩
        rw [smul_smul, mul_assoc, Int.units_mul_self, mul_one, hy₂ t htb]
        exact hσ t htb ht'
    · change IsInducedBy f₀ (σ₀ • y a (h₁' a ha))
      rw [hy₁ a ha]
      exact (isInducedBy_smul_iff (hg.1 a ha) h₀ (hx a ha) σ₀).2 hσ₀.symm
    · change IsInducedBy f₁ (σ • σ₀ • y c (h₂ c ⟨hbc.le, le_rfl⟩))
      rw [hy₂ c ⟨hbc.le, le_rfl⟩, smul_smul]
      refine hf₁ _ ?_
      rw [relSign_comm (hD a ⟨le_rfl, (hab.trans hbc).le⟩), ← hσ₀] at hσ
      rw [Units.val_mul, hσ, mul_right_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_mul]

/-- In the product of all pairs of neighbouring signs only the first and the last one remain. -/
private theorem prod_neighbours {N : ℕ} (σ : Fin (N + 1) → ℤˣ) :
    ∏ i : Fin N, (σ i.castSucc * σ i.succ) = σ 0 * σ (Fin.last N) := by
  induction N with
  | zero => simp [Int.units_mul_self]
  | succ N ih =>
    rw [Fin.prod_univ_castSucc]
    have := ih fun i => σ i.castSucc
    simp only [← Fin.succ_castSucc] at this ⊢
    rw [this]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    rw [mul_assoc, ← mul_assoc (σ (Fin.last N).castSucc), Int.units_mul_self, one_mul]

/-- **The sign of transport is that of the orientations of the determinant line.**  Along the path
`D t`, `0 ≤ t ≤ 1`, two framings of its ends differ by the sign `σ` exactly if there are
orientations `o t` of the lines `det (ker (D t)) ⊗ (det (coker (D t)))^*` which depend continuously
on `t`, such that the first framing induces `o 0` and the second one `σ` times `o 1`. -/
theorem transportSign_iff_exists_ray {f₀ f₁ : Border U T} (σ : ℤˣ) :
    TransportSign D U0 T0 Q0 f₀ f₁ σ ↔
      f₀.IsFraming (D 0) U0 T0 Q0 ∧ f₁.IsFraming (D 1) U0 T0 Q0 ∧
        ∃ (hD : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
          (o : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), Ray ℝ (Line (hD t ht) T0)),
          IsContinuousOrientation Q0 o ∧ IsInducedBy f₀ (o 0 (by simp)) ∧
            IsInducedBy f₁ (σ • o 1 (by simp)) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h₀ : f₀.IsFraming (D 0) U0 T0 Q0 := by
      by_contra h'
      exact σ.ne_zero (h.eq_zero_left h')
    have h₁ : f₁.IsFraming (D 1) U0 T0 Q0 := by
      by_contra h'
      exact σ.ne_zero (h.eq_zero_right h')
    have hD : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u := fun t ht =>
      (h.1 t ht).isLinearMap
    obtain ⟨o, ho, ho₀, ho₁⟩ :=
      exists_isContinuousOrientation (transportSign_iff_framingChain.1 h).2 hD h₀ h₁
    exact ⟨h₀, h₁, hD, o, ho, ho₀, ho₁ σ rfl⟩
  · rintro ⟨h₀, h₁, hD, o, ⟨N, r, g, hr₀, hr₁, hm, hg⟩, ho₀, ho₁⟩
    refine transportSign_iff_framingChain.2 ⟨fun t ht => .of_isLinearMap (hD t ht), ?_⟩
    choose hF τ hτ using hg
    have hr (i) : r i ∈ Icc (0 : ℝ) 1 := mem_Icc_of_subdivision hr₀ hr₁ hm i
    have hl (i : Fin (N + 1)) : r i.castSucc ≤ r i.succ := hm.monotone (Fin.castSucc_le_succ i)
    have key {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b c : Border U T} (hb : b.IsFraming (D t) U0 T0 Q0)
        (hc : c.IsFraming (D t) U0 T0 Q0) {ρ π : ℤˣ} (h : IsInducedBy b (ρ • o t ht))
        (h' : IsInducedBy c (π • o t ht)) : relSign (D t) U0 T0 Q0 b c = (ρ * π : ℤˣ) := by
      refine (isInducedBy_smul_iff hb hc h _).1 ?_
      rwa [smul_smul, mul_right_comm, Int.units_mul_self, one_mul]
    have hch := framingChain_of_subdivision (f₀ := f₀) (f₁ := f₁) hm hF
    have e₀ : relSign (D (r 0)) U0 T0 Q0 f₀ (g 0) = τ 0 := by
      rw [hr₀, ← one_mul (τ 0)]
      refine key (t := 0) (by simp) h₀ ((hF 0).1 0 ?_) (by rwa [one_smul]) (hτ 0 0 _ ?_)
      all_goals exact ⟨hr₀.le, hr₀ ▸ hl 0⟩
    have e₁ : relSign (D (r (Fin.last (N + 1)))) U0 T0 Q0 (g (Fin.last N)) f₁ =
        (τ (Fin.last N) * σ : ℤˣ) := by
      rw [hr₁]
      refine key (t := 1) (by simp) ((hF (Fin.last N)).1 1 ?_) h₁ (hτ (Fin.last N) 1 _ ?_) ho₁
      all_goals exact ⟨hr₁ ▸ hl (Fin.last N), hr₁.ge⟩
    have e (i : Fin N) : relSign (D (r i.succ.castSucc)) U0 T0 Q0 (g i.castSucc) (g i.succ) =
        (τ i.castSucc * τ i.succ : ℤˣ) :=
      key (hr _) ((hF i.castSucc).1 _ ⟨hl i.castSucc, le_rfl⟩) ((hF i.succ).1 _ ⟨le_rfl, hl i.succ⟩)
        (hτ i.castSucc _ _ ⟨hl i.castSucc, le_rfl⟩) (hτ i.succ _ _ ⟨le_rfl, hl i.succ⟩)
    simp only [e₀, e₁, e] at hch
    rw [hr₀, hr₁] at hch
    convert hch using 1
    rw [← Units.coe_prod, ← Units.val_mul, ← Units.val_mul, prod_neighbours,
      ← mul_assoc (τ 0), Int.units_mul_self, one_mul, ← mul_assoc, Int.units_mul_self, one_mul]

/-- The sign of transport by orientations of determinant lines, for subspaces given as sets. -/
theorem transportSign_iff_exists_submodule {D : ℝ → U → T} {U0 : Set U} {T0 : Set T}
    {f₀ f₁ : Border U T} (σ : ℤˣ) : TransportSign D U0 T0 Q0 f₀ f₁ σ ↔
      f₀.IsFraming (D 0) U0 T0 Q0 ∧ f₁.IsFraming (D 1) U0 T0 Q0 ∧
        ∃ (E : Submodule ℝ U) (F : Submodule ℝ T)
          (hD : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : E => D t u)
          (o : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), Ray ℝ (Line (hD t ht) F)),
          (E : Set U) = U0 ∧ (F : Set T) = T0 ∧ IsContinuousOrientation Q0 o ∧
            IsInducedBy f₀ (o 0 (by simp)) ∧ IsInducedBy f₁ (σ • o 1 (by simp)) := by
  constructor
  · intro h
    obtain ⟨⟨E, rfl, -⟩, F, rfl⟩ := h.1 0 (by simp)
    obtain ⟨h₀, h₁, hD, o, ho⟩ := (transportSign_iff_exists_ray σ).1 h
    exact ⟨h₀, h₁, E, F, hD, o, rfl, rfl, ho⟩
  · rintro ⟨h₀, h₁, E, F, hD, o, rfl, rfl, ho⟩
    exact (transportSign_iff_exists_ray σ).2 ⟨h₀, h₁, hD, o, ho⟩

end Supplements.DeterminantLine
