/-
Comparisons of cohomological systems that are bijective on germs at points are bijective on germs
at compact sets.
-/
import Canon.Lemmas.MicrolocalSheaf.CohomologicalSystem
import Canon.Lemmas.MicrolocalSheaf.CompactShrink

/-!
# From germs at points to germs at compact sets

For a comparison along `g : X' → X` and a compact `K'` of `X'`, if the germs at each point `x` of a
compact `K` map bijectively to the germs at `K' ∩ g ⁻¹ x`, then the germs at `K` map bijectively to
those at `K' ∩ g ⁻¹ K`. Germs are used through representatives on neighbourhoods.

## Main results

* `TopCat.CohomologicalSystem.Comparison.germBijective_of_isCompact`.
-/

universe v w u u'

open TopologicalSpace Set

noncomputable section

namespace TopCat.CohomologicalSystem.Comparison

variable {X : Type u} {X' : Type u'} [TopologicalSpace X] [TopologicalSpace X']
variable {A : CohomologicalSystem.{w} X} {B : CohomologicalSystem.{v} X'} {g : C(X', X)}
variable (φ : Comparison A B g) (K' : Set X')

/-- A class near `K` vanishes near `K`. -/
def VanishesNear {k : ℤ} {V : Opens X} (a : A.H k V) (K : Set X) : Prop :=
  ∃ (V' : Opens X) (h : V' ≤ V), K ⊆ V' ∧ A.res k h a = 0

/-- A class near `K' ∩ g ⁻¹ K` is, near that set, the image of one near `K`. -/
def LiftsNear {k : ℤ} {W : Opens X'} (b : B.H k W) (K : Set X) : Prop :=
  ∃ (V : Opens X), K ⊆ V ∧ ∃ (a : A.H k V) (W' : Opens X') (h : W' ≤ W)
    (h' : W' ≤ Opens.comap g V), K' ∩ g ⁻¹' K ⊆ W' ∧ B.res k h' (φ.app k V a) = B.res k h b

/-- The germs at `K` inject in degree `k`. -/
def GermInjective (k : ℤ) (K : Set X) : Prop :=
  ∀ (V : Opens X), K ⊆ V → ∀ (a : A.H k V) (W : Opens X') (h : W ≤ Opens.comap g V),
    K' ∩ g ⁻¹' K ⊆ W → B.res k h (φ.app k V a) = 0 → VanishesNear a K

/-- The germs at `K` surject in degree `k`. -/
def GermSurjective (k : ℤ) (K : Set X) : Prop :=
  ∀ (W : Opens X'), K' ∩ g ⁻¹' K ⊆ W → ∀ b : B.H k W, φ.LiftsNear K' b K

variable {φ K'} {i : ℤ} {K₁ K₂ : Set X}

/-- A class is trivial near the union of two compact sets near each of which it is trivial, if the
germs one degree lower behave. -/
theorem vanishesNear_union [T2Space X] (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hs₁ : φ.GermSurjective K' i K₁) (hs₂ : φ.GermSurjective K' i K₂)
    (hi : φ.GermInjective K' i (K₁ ∩ K₂)) {V : Opens X} {a : A.H (i + 1) V} {W : Opens X'}
    (hW : W ≤ Opens.comap g V) (hKW : K' ∩ g ⁻¹' (K₁ ∪ K₂) ⊆ W)
    (hφa : B.res _ hW (φ.app _ V a) = 0) (ha₁ : VanishesNear a K₁) (ha₂ : VanishesNear a K₂) :
    VanishesNear a (K₁ ∪ K₂) := by
  obtain ⟨V₁, hV₁, hKV₁, ha₁⟩ := ha₁
  obtain ⟨V₂, hV₂, hKV₂, ha₂⟩ := ha₂
  obtain ⟨x, hx⟩ := A.exists_δ_eq i V₁ V₂ (A.res _ (sup_le hV₁ hV₂) a)
    (by rw [A.res_res]; exact ha₁) (by rw [A.res_res]; exact ha₂)
  let W₁ := W ⊓ Opens.comap g V₁
  let W₂ := W ⊓ Opens.comap g V₂
  have hW₁₂ : W₁ ⊓ W₂ ≤ Opens.comap g (V₁ ⊓ V₂) :=
    (inf_le_inf inf_le_right inf_le_right).trans (le_of_eq (map_inf (Opens.comap g) V₁ V₂).symm)
  obtain ⟨p, q, hpq⟩ := (B.δ_eq_zero_iff i W₁ W₂ (B.res i hW₁₂ (φ.app i _ x))).1 (by
    have h := congrArg (B.res (i + 1) (sup_le_sup inf_le_right inf_le_right :
      W₁ ⊔ W₂ ≤ Opens.comap g V₁ ⊔ Opens.comap g V₂)) (φ.app_δ i V₁ V₂ x)
    rw [B.δ_res i inf_le_right inf_le_right, B.res_res, B.res_res, hx, φ.app_res, B.res_res] at h
    rw [← h, ← B.res_res _ (sup_le inf_le_left inf_le_left : W₁ ⊔ W₂ ≤ W) hW, hφa, map_zero])
  obtain ⟨A₁, hKA₁, p', W₁', hW₁', hW₁A, hLW₁, hp⟩ := hs₁ W₁
    (fun y hy => ⟨hKW ⟨hy.1, Or.inl hy.2⟩, hKV₁ hy.2⟩) p
  obtain ⟨A₂, hKA₂, q', W₂', hW₂', hW₂A, hLW₂, hq⟩ := hs₂ W₂
    (fun y hy => ⟨hKW ⟨hy.1, Or.inr hy.2⟩, hKV₂ hy.2⟩) q
  let y : A.H i ((V₁ ⊓ A₁) ⊓ (V₂ ⊓ A₂)) := A.res i (inf_le_inf inf_le_left inf_le_left) x -
    (A.res i (inf_le_left.trans inf_le_right) p' - A.res i (inf_le_right.trans inf_le_right) q')
  have hW' : W₁' ⊓ W₂' ≤ Opens.comap g ((V₁ ⊓ A₁) ⊓ (V₂ ⊓ A₂)) := by
    simp only [map_inf]
    exact inf_le_inf (le_inf (hW₁'.trans inf_le_right) hW₁A) (le_inf (hW₂'.trans inf_le_right) hW₂A)
  obtain ⟨V₃, hV₃, hKV₃, hy⟩ := hi ((V₁ ⊓ A₁) ⊓ (V₂ ⊓ A₂))
    (fun z hz => ⟨⟨hKV₁ hz.1, hKA₁ hz.1⟩, ⟨hKV₂ hz.2, hKA₂ hz.2⟩⟩) y (W₁' ⊓ W₂') hW'
    (fun z hz => ⟨hLW₁ ⟨hz.1, hz.2.1⟩, hLW₂ ⟨hz.1, hz.2.2⟩⟩) (by
      have e₁ := congrArg (B.res i (inf_le_left : W₁' ⊓ W₂' ≤ W₁')) hp
      have e₂ := congrArg (B.res i (inf_le_right : W₁' ⊓ W₂' ≤ W₂')) hq
      have e₃ := congrArg (B.res i (inf_le_inf hW₁' hW₂' : W₁' ⊓ W₂' ≤ W₁ ⊓ W₂)) hpq
      simp only [map_sub, B.res_res] at e₁ e₂ e₃
      simp only [y, map_sub, φ.app_res, B.res_res]
      rw [← e₃, e₁, e₂, sub_self])
  obtain ⟨U₁, U₂, hU₁, hU₂, hKU₁, hKU₂, hU⟩ := Opens.exists_le_inf_le_of_isCompact h₁ h₂
    (V₁ := V₁ ⊓ A₁) (V₂ := V₂ ⊓ A₂) (fun z hz => ⟨hKV₁ hz, hKA₁ hz⟩)
    (fun z hz => ⟨hKV₂ hz, hKA₂ hz⟩) hKV₃
  refine ⟨U₁ ⊔ U₂, sup_le ((hU₁.trans inf_le_left).trans hV₁) ((hU₂.trans inf_le_left).trans hV₂),
    Set.union_subset (hKU₁.trans Set.subset_union_left) (hKU₂.trans Set.subset_union_right), ?_⟩
  rw [← A.res_res _ (sup_le_sup (hU₁.trans inf_le_left) (hU₂.trans inf_le_left)) (sup_le hV₁ hV₂),
    ← hx, A.δ_res i (hU₁.trans inf_le_left) (hU₂.trans inf_le_left), A.δ_eq_zero_iff]
  refine ⟨A.res i (hU₁.trans inf_le_right) p', A.res i (hU₂.trans inf_le_right) q', ?_⟩
  have e := congrArg (A.res i hU) hy
  simp only [y, map_sub, map_zero, A.res_res, sub_eq_zero] at e
  simp only [A.res_res]
  exact e.symm

/-- A class lifts near the union of two compact sets near each of which it lifts, if the germs
near their intersection behave. -/
theorem liftsNear_union [T2Space X] [T2Space X'] (hK' : IsCompact K') (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) (hi : φ.GermInjective K' (i + 1) (K₁ ∩ K₂))
    (hs : φ.GermSurjective K' i (K₁ ∩ K₂)) {W : Opens X'} {b : B.H (i + 1) W}
    (hb₁ : φ.LiftsNear K' b K₁) (hb₂ : φ.LiftsNear K' b K₂) : φ.LiftsNear K' b (K₁ ∪ K₂) := by
  obtain ⟨V₁, hKV₁, a₁, W₁, hW₁, hW₁V, hLW₁, ha₁⟩ := hb₁
  obtain ⟨V₂, hKV₂, a₂, W₂, hW₂, hW₂V, hLW₂, ha₂⟩ := hb₂
  obtain ⟨V₃, hV₃, hKV₃, hd⟩ := hi (V₁ ⊓ V₂) (fun z hz => ⟨hKV₁ hz.1, hKV₂ hz.2⟩)
    (A.res _ inf_le_left a₁ - A.res _ inf_le_right a₂) (W₁ ⊓ W₂)
    ((inf_le_inf hW₁V hW₂V).trans (le_of_eq (map_inf (Opens.comap g) V₁ V₂).symm))
    (fun z hz => ⟨hLW₁ ⟨hz.1, hz.2.1⟩, hLW₂ ⟨hz.1, hz.2.2⟩⟩) (by
      have e₁ := congrArg (B.res _ (inf_le_left : W₁ ⊓ W₂ ≤ W₁)) ha₁
      have e₂ := congrArg (B.res _ (inf_le_right : W₁ ⊓ W₂ ≤ W₂)) ha₂
      simp only [B.res_res] at e₁ e₂
      simp only [map_sub, φ.app_res, B.res_res]
      rw [e₁, e₂, sub_self])
  obtain ⟨U₁, U₂, hU₁, hU₂, hKU₁, hKU₂, hU⟩ :=
    Opens.exists_le_inf_le_of_isCompact h₁ h₂ hKV₁ hKV₂ hKV₃
  obtain ⟨a, hal, har⟩ := A.exists_glue _ U₁ U₂ (A.res _ hU₁ a₁) (A.res _ hU₂ a₂) (by
    have e := congrArg (A.res _ hU) hd
    simp only [map_sub, map_zero, A.res_res, sub_eq_zero] at e
    simpa only [A.res_res] using e)
  let Y₁ := W₁ ⊓ Opens.comap g U₁
  let Y₂ := W₂ ⊓ Opens.comap g U₂
  have hY : Y₁ ⊔ Y₂ ≤ Opens.comap g (U₁ ⊔ U₂) :=
    (sup_le_sup inf_le_right inf_le_right).trans (le_of_eq (map_sup (Opens.comap g) U₁ U₂).symm)
  have hYW : Y₁ ⊔ Y₂ ≤ W := sup_le (inf_le_left.trans hW₁) (inf_le_left.trans hW₂)
  obtain ⟨y, hy⟩ := B.exists_δ_eq i Y₁ Y₂
    (B.res _ hY (φ.app _ _ a) - B.res _ hYW b) (by
      have e := congrArg (B.res _ (inf_le_left : Y₁ ≤ W₁)) ha₁
      have e' := congrArg (fun t => B.res (i + 1) (inf_le_right : Y₁ ≤ Opens.comap g U₁)
        (φ.app (i + 1) U₁ t)) hal
      simp only [φ.app_res, B.res_res] at e e'
      simp only [map_sub, B.res_res]
      rw [e', e, sub_self]) (by
      have e := congrArg (B.res _ (inf_le_left : Y₂ ≤ W₂)) ha₂
      have e' := congrArg (fun t => B.res (i + 1) (inf_le_right : Y₂ ≤ Opens.comap g U₂)
        (φ.app (i + 1) U₂ t)) har
      simp only [φ.app_res, B.res_res] at e e'
      simp only [map_sub, B.res_res]
      rw [e', e, sub_self])
  obtain ⟨V₄, hKV₄, x, W₄, hW₄, hW₄V, hLW₄, hx⟩ := hs (Y₁ ⊓ Y₂)
    (fun z hz => ⟨⟨hLW₁ ⟨hz.1, hz.2.1⟩, hKU₁ hz.2.1⟩, ⟨hLW₂ ⟨hz.1, hz.2.2⟩, hKU₂ hz.2.2⟩⟩) y
  obtain ⟨S₁, S₂, hS₁, hS₂, hKS₁, hKS₂, hS⟩ :=
    Opens.exists_le_inf_le_of_isCompact h₁ h₂ hKU₁ hKU₂ hKV₄
  obtain ⟨T₁, T₂, hT₁, hT₂, hLT₁, hLT₂, hT⟩ := Opens.exists_le_inf_le_of_isCompact
    (K₁ := K' ∩ g ⁻¹' K₁) (K₂ := K' ∩ g ⁻¹' K₂) (V₁ := W₁ ⊓ Opens.comap g S₁)
    (V₂ := W₂ ⊓ Opens.comap g S₂) (O := W₄)
    (hK'.inter_right (h₁.isClosed.preimage g.continuous))
    (hK'.inter_right (h₂.isClosed.preimage g.continuous))
    (fun z hz => ⟨hLW₁ hz, hKS₁ hz.2⟩) (fun z hz => ⟨hLW₂ hz, hKS₂ hz.2⟩)
    (fun z hz => hLW₄ ⟨hz.1.1, hz.1.2, hz.2.2⟩)
  have hTY₁ : T₁ ≤ Y₁ := hT₁.trans (inf_le_inf_left _ (OrderHomClass.mono _ hS₁))
  have hTY₂ : T₂ ≤ Y₂ := hT₂.trans (inf_le_inf_left _ (OrderHomClass.mono _ hS₂))
  have hTS : T₁ ⊔ T₂ ≤ Opens.comap g (S₁ ⊔ S₂) :=
    (sup_le_sup (hT₁.trans inf_le_right) (hT₂.trans inf_le_right)).trans
      (le_of_eq (map_sup (Opens.comap g) S₁ S₂).symm)
  refine ⟨S₁ ⊔ S₂, Set.union_subset (hKS₁.trans Set.subset_union_left)
    (hKS₂.trans Set.subset_union_right),
    A.res _ (sup_le_sup hS₁ hS₂) a - A.δ i S₁ S₂ (A.res i hS x), T₁ ⊔ T₂,
    (sup_le_sup hTY₁ hTY₂).trans hYW, hTS, ?_, ?_⟩
  · rintro z ⟨hzK, hz | hz⟩
    exacts [Or.inl (hLT₁ ⟨hzK, hz⟩), Or.inr (hLT₂ ⟨hzK, hz⟩)]
  have e := congrArg (B.res _ (sup_le_sup (hT₁.trans inf_le_right) (hT₂.trans inf_le_right) :
    T₁ ⊔ T₂ ≤ Opens.comap g S₁ ⊔ Opens.comap g S₂)) (φ.app_δ i S₁ S₂ (A.res i hS x))
  rw [B.δ_res i (hT₁.trans inf_le_right) (hT₂.trans inf_le_right), B.res_res] at e
  have ey := congrArg (B.res _ (sup_le_sup hTY₁ hTY₂)) hy
  rw [B.δ_res i hTY₁ hTY₂, map_sub, B.res_res, B.res_res] at ey
  have ex := congrArg (B.res i hT) hx
  simp only [B.res_res] at ex
  simp only [map_sub, φ.app_res, B.res_res]
  rw [e, φ.app_res, B.res_res, B.res_res, ex, ey, sub_sub_cancel]

/-- **Bootstrap.** If the germs of every degree at each point of a compact set map bijectively,
so do the germs at the compact set. -/
theorem germBijective_of_isCompact [T2Space X] [T2Space X'] (hK' : IsCompact K') :
    ∀ (k : ℤ) (K : Set X), IsCompact K →
      (∀ j, ∀ x ∈ K, φ.GermInjective K' j {x} ∧ φ.GermSurjective K' j {x}) →
        φ.GermInjective K' k K ∧ φ.GermSurjective K' k K := by
  suffices ∀ n : ℕ, ∀ k < min A.bottom B.bottom + n, ∀ K : Set X, IsCompact K →
      (∀ j, ∀ x ∈ K, φ.GermInjective K' j {x} ∧ φ.GermSurjective K' j {x}) →
        φ.GermInjective K' k K ∧ φ.GermSurjective K' k K from
    fun k => this (k - min A.bottom B.bottom + 1).toNat k (by omega)
  intro n
  induction n with
  | zero =>
    intro k hk K _ _
    refine ⟨fun V hV a W _ _ _ =>
        ⟨V, le_rfl, hV, by rw [A.eq_zero_below k (by omega) V a, map_zero]⟩,
      fun W hW b => ⟨⊤, by simp, 0, W, le_rfl, by simp, hW, ?_⟩⟩
    rw [B.eq_zero_below k (by omega) W b]
    simp
  | succ n ih =>
    intro k hk K hK hpt
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have ih' := fun L (hL : IsCompact L) (hLK : L ⊆ K) =>
      ih i (by omega) L hL fun j x hx => hpt j x (hLK hx)
    have hinj : ∀ L ⊆ K, IsCompact L → φ.GermInjective K' (i + 1) L := by
      intro L hLK hL V hV a W hW hLW hφ
      choose O hO hxO haO using fun x : L => (hpt (i + 1) x (hLK x.2)).1 V
        (singleton_subset_iff.2 (hV x.2)) a W hW
        (fun y hy => hLW ⟨hy.1, by rw [mem_preimage, hy.2]; exact x.2⟩) hφ
      obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun x : L => (O x : Set X))
        (fun x => (O x).isOpen) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO ⟨x, hx⟩ rfl⟩
      obtain ⟨C, hC, hCO, hLC⟩ := hL.finite_compact_cover t _ (fun x _ => (O x).isOpen) ht
      suffices ∀ s ⊆ t, VanishesNear a (⋃ x ∈ s, C x) by
        rw [hLC]
        exact this t subset_rfl
      intro s hst
      classical
      induction s using Finset.induction with
      | empty => exact ⟨⊥, bot_le, by simp, A.eq_zero_bot _ _⟩
      | insert x s _ ihs =>
        rw [Finset.insert_subset_iff] at hst
        have hxL : C x ⊆ L :=
          (subset_biUnion_of_mem (u := fun z => C z) hst.1).trans hLC.symm.subset
        have hsL : ⋃ z ∈ s, C z ⊆ L :=
          (biUnion_subset_biUnion_left hst.2).trans hLC.symm.subset
        have hsc : IsCompact (⋃ z ∈ s, C z) := s.isCompact_biUnion fun z _ => hC z
        simp only [Finset.set_biUnion_insert]
        exact vanishesNear_union (hC x) hsc (ih' _ (hC x) (hxL.trans hLK)).2
          (ih' _ hsc (hsL.trans hLK)).2
          (ih' _ ((hC x).inter_right hsc.isClosed) (inter_subset_left.trans (hxL.trans hLK))).1
          hW (fun y hy => hLW ⟨hy.1, union_subset hxL hsL hy.2⟩) hφ
          ⟨O x, hO x, hCO x, haO x⟩ (ihs hst.2)
    refine ⟨hinj K subset_rfl hK, fun W hW b => ?_⟩
    choose V hxV a Y hY hYV hLY haY using fun x : K =>
      (hpt (i + 1) x x.2).2 W (fun y hy => hW ⟨hy.1, by rw [mem_preimage, hy.2]; exact x.2⟩) b
    let O : K → Opens X := fun x =>
      V x ⊓ ⟨(g '' (K' \ Y x))ᶜ, ((hK'.diff (Y x).isOpen).image g.continuous).isClosed.isOpen_compl⟩
    have hxO : ∀ x : K, (x : X) ∈ O x := fun x => ⟨hxV x rfl, fun ⟨y, hy, he⟩ =>
      hy.2 (hLY x ⟨hy.1, he⟩)⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => (O x : Set X))
      (fun x => (O x).isOpen) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
    obtain ⟨C, hC, hCO, hKC⟩ := hK.finite_compact_cover t _ (fun x _ => (O x).isOpen) ht
    suffices ∀ s ⊆ t, φ.LiftsNear K' b (⋃ x ∈ s, C x) by
      rw [hKC]
      exact this t subset_rfl
    intro s hst
    classical
    induction s using Finset.induction with
    | empty => exact ⟨⊥, by simp, 0, ⊥, bot_le, bot_le, by simp,
        (B.eq_zero_bot _ _).trans (B.eq_zero_bot _ _).symm⟩
    | insert x s _ ihs =>
      rw [Finset.insert_subset_iff] at hst
      have hxK : C x ⊆ K :=
        (subset_biUnion_of_mem (u := fun z => C z) hst.1).trans hKC.symm.subset
      have hsc : IsCompact (⋃ z ∈ s, C z) := s.isCompact_biUnion fun z _ => hC z
      have hint := inter_subset_left (t := ⋃ z ∈ s, C z) |>.trans hxK
      simp only [Finset.set_biUnion_insert]
      refine liftsNear_union hK' (hC x) hsc (hinj _ hint ((hC x).inter_right hsc.isClosed))
        (ih' _ ((hC x).inter_right hsc.isClosed) hint).2
        ⟨V x, (hCO x).trans (fun z hz => hz.1), a x, Y x, hY x, hYV x, fun y hy => ?_, haY x⟩
        (ihs hst.2)
      by_contra hyY
      exact (hCO x hy.2).2 ⟨y, ⟨hy.1, hyY⟩, rfl⟩

/-- The germs at the image of a compact set map bijectively to the germs at the set, if this
holds over each point of the image. -/
theorem germBijective_image [T2Space X] [T2Space X'] (hK' : IsCompact K')
    (hpt : ∀ j, ∀ x ∈ g '' K', φ.GermInjective K' j {x} ∧ φ.GermSurjective K' j {x}) (k : ℤ) :
    φ.GermInjective K' k (g '' K') ∧ φ.GermSurjective K' k (g '' K') :=
  germBijective_of_isCompact hK' k _ (hK'.image g.continuous) hpt

end TopCat.CohomologicalSystem.Comparison
