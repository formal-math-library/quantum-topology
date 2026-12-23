/-
Cofibred subsets: the boundary of a cube, disjoint unions, and filtrations by attached cells.
-/
import Canon.Lemmas.Topology.CofibredAttach
import Mathlib.Topology.Separation.Hausdorff

/-!
# Cofibred subsets: cubes and filtrations

The boundary of the cube `[0, 1]^n` is cofibred, a family of cofibred subsets is cofibred in the
disjoint union, and the first term of a finite filtration of a compact Hausdorff space is
cofibred when every term is obtained from the one before by attaching a compact space along a
cofibred subset.  This is the point-set input for the cofibred subcomplexes of a space that is
glued from finitely many products of cubes and compact spaces.

## Main results

* `Topology.cofibred_endpoints`: the two end points of the unit interval.
* `Topology.cofibred_cubeBoundary`: the boundary of the cube `[0, 1]^n`.
* `Topology.Cofibred.sigma`: disjoint unions.
* `Topology.cofibred_of_filtration`: filtrations by attached spaces.
-/

open unitInterval Set Topology

namespace Topology

/-- The two end points of the unit interval are a cofibred subset. -/
theorem cofibred_endpoints : Cofibred ({0, 1} : Set I) := by
  have hc := continuous_clampI
  refine ⟨⟨fun s => clampI (4 * min (s : ℝ) (1 - (s : ℝ))), by fun_prop⟩,
    ⟨fun p => clampI (((p.1 : ℝ) - 1 / 2) * (1 + 2 * (p.2 : ℝ)) + 1 / 2), by fun_prop⟩,
    fun s => ?_, ?_, fun s => ?_, fun s t hst => ?_⟩
  · change clampI (((s : ℝ) - 1 / 2) * (1 + 2 * ((0 : I) : ℝ)) + 1 / 2) = s
    have e : ((s : ℝ) - 1 / 2) * (1 + 2 * ((0 : I) : ℝ)) + 1 / 2 = s := by
      simp
    rw [e, clampI_coe]
  · rintro a (rfl | rfl) t
    · refine clampI_of_nonpos ?_
      have := t.2.1
      simp only [Icc.coe_zero]
      linarith
    · refine clampI_of_one_le ?_
      have := t.2.1
      simp only [Icc.coe_one]
      linarith
  · change clampI (4 * min (s : ℝ) (1 - (s : ℝ))) = 0 ↔ s ∈ ({0, 1} : Set I)
    rw [clampI_eq_zero_iff, mem_insert_iff, mem_singleton_iff]
    have h0 := s.2.1
    have h1 := s.2.2
    constructor
    · intro h
      rcases le_total (s : ℝ) (1 - (s : ℝ)) with hs | hs
      · rw [min_eq_left hs] at h
        have e : (s : ℝ) = 0 := le_antisymm (by linarith) h0
        exact Or.inl (Subtype.ext e)
      · rw [min_eq_right hs] at h
        have e : (s : ℝ) = 1 := le_antisymm h1 (by linarith)
        exact Or.inr (Subtype.ext e)
    · rintro (rfl | rfl)
      · simp
      · simp
  · have h0 := s.2.1
    have h1 := s.2.2
    have ht1 := t.2.2
    have hst' : (clampI (4 * min (s : ℝ) (1 - (s : ℝ))) : ℝ) < t := hst
    rw [coe_clampI] at hst'
    have h4 : 4 * min (s : ℝ) (1 - (s : ℝ)) < t := by
      by_contra hcon
      have h5 : (t : ℝ) ≤ min 1 (4 * min (s : ℝ) (1 - (s : ℝ))) := le_min ht1 (not_lt.1 hcon)
      have h6 := le_max_right 0 (min 1 (4 * min (s : ℝ) (1 - (s : ℝ))))
      linarith
    change clampI (((s : ℝ) - 1 / 2) * (1 + 2 * (t : ℝ)) + 1 / 2) ∈ ({0, 1} : Set I)
    rcases le_total (s : ℝ) (1 - (s : ℝ)) with hs | hs
    · rw [min_eq_left hs] at h4
      refine Or.inl (clampI_of_nonpos ?_)
      nlinarith [mul_nonneg (sub_nonneg.2 h4.le) (sub_nonneg.2 hs), mul_nonneg h0 h0]
    · rw [min_eq_right hs] at h4
      refine Or.inr (clampI_of_one_le ?_)
      nlinarith [mul_nonneg (sub_nonneg.2 h4.le) (sub_nonneg.2 hs),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]

/-- The boundary of the cube `[0, 1]^n`, the set of the points with a coordinate `0` or `1`, is
a cofibred subset. -/
theorem cofibred_cubeBoundary (n : ℕ) :
    Cofibred {t : Fin n → I | ∃ i, t i = 0 ∨ t i = 1} := by
  induction n with
  | zero =>
    have e : {t : Fin 0 → I | ∃ i, t i = 0 ∨ t i = 1} = ∅ := by
      ext t
      simp
    rw [e]
    exact cofibred_empty
  | succ n ih =>
    -- split off the first coordinate
    let e : (Fin (n + 1) → I) ≃ₜ I × (Fin n → I) :=
      { toEquiv := (Fin.consEquiv fun _ => I).symm
        continuous_toFun := (continuous_apply 0).prodMk
          (continuous_pi fun i => continuous_apply i.succ)
        continuous_invFun :=
          show Continuous fun p : I × (Fin n → I) => (Fin.cons p.1 p.2 : Fin (n + 1) → I) from
            Continuous.finCons continuous_fst continuous_snd }
    have he : ∀ t : Fin (n + 1) → I, e t = (t 0, fun i => t i.succ) := fun _ => rfl
    have h := (cofibred_endpoints.prod ih).preimage_homeomorph e
    have e' : {t : Fin (n + 1) → I | ∃ i, t i = 0 ∨ t i = 1} =
        e ⁻¹' ((univ : Set I) ×ˢ {t : Fin n → I | ∃ i, t i = 0 ∨ t i = 1} ∪
          ({0, 1} : Set I) ×ˢ (univ : Set (Fin n → I))) := by
      ext t
      rw [mem_preimage, he, mem_ofPred_eq, Fin.exists_fin_succ]
      simp only [mem_union, mem_prod, mem_univ, true_and, and_true, mem_ofPred_eq,
        mem_insert_iff, mem_singleton_iff]
      exact or_comm
    rw [e']
    exact h

/-- **Disjoint unions.**  A family of cofibred subsets `S i` of spaces `D i` is a cofibred
subset of the disjoint union of the spaces. -/
theorem Cofibred.sigma {ι : Type*} {D : ι → Type*} [∀ i, TopologicalSpace (D i)]
    {S : ∀ i, Set (D i)} (hS : ∀ i, Cofibred (S i)) :
    Cofibred {z : Σ i, D i | z.2 ∈ S z.1} := by
  choose u h h0 hfix hu hmem using hS
  refine ⟨⟨fun z => u z.1 z.2, continuous_sigma fun i => (u i).continuous⟩,
    ⟨fun p => ⟨p.1.1, h p.1.1 (p.1.2, p.2)⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have e : (fun p : (Σ i, D i) × I => (⟨p.1.1, h p.1.1 (p.1.2, p.2)⟩ : Σ i, D i)) =
        (Sigma.map id fun i (q : D i × I) => h i q) ∘ Homeomorph.sigmaProdDistrib := rfl
    rw [e]
    exact (Continuous.sigma_map fun i => (h i).continuous).comp
      (Homeomorph.sigmaProdDistrib (X := D) (Y := I)).continuous
  · rintro ⟨i, d⟩
    exact congrArg (Sigma.mk i) (h0 i d)
  · rintro ⟨i, d⟩ hd t
    exact congrArg (Sigma.mk i) (hfix i d hd t)
  · rintro ⟨i, d⟩
    exact hu i d
  · rintro ⟨i, d⟩ t hdt
    exact hmem i d t hdt

/-- **Filtrations by attached spaces.**  Let `B 0 ⊆ B 1 ⊆ …` be closed subsets of a compact
Hausdorff space `H` with `B N = H`, and for every `m` let `π m : D m → H` be a map from a
compact space with a cofibred subset `S m` such that `B (m + 1)` is the union of `B m` and the
image of `π m`, the preimage of `B m` is `S m`, and `π m` is injective outside `S m`.  Then
`B 0` is cofibred in `H`. -/
theorem cofibred_of_filtration {H : Type*} [TopologicalSpace H] [CompactSpace H] [T2Space H]
    (B : ℕ → Set H) (N : ℕ) (hN : B N = univ) (hclosed : ∀ m, IsClosed (B m))
    (hmono : ∀ m, B m ⊆ B (m + 1)) {D : ℕ → Type*} [∀ m, TopologicalSpace (D m)]
    [∀ m, CompactSpace (D m)] (S : ∀ m, Set (D m)) (hS : ∀ m, Cofibred (S m))
    (π : ∀ m, C(D m, H)) (hcover : ∀ m, B (m + 1) = B m ∪ range (π m))
    (hpre : ∀ m d, π m d ∈ B m ↔ d ∈ S m)
    (hinj : ∀ m d d', π m d = π m d' → d = d' ∨ (d ∈ S m ∧ d' ∈ S m)) : Cofibred (B 0) := by
  -- every step of the filtration is an attachment
  have hstep : ∀ m, Cofibred (Subtype.val ⁻¹' B m : Set (B (m + 1))) := fun m => by
    have hπm : ∀ d, π m d ∈ B (m + 1) := fun d => by
      rw [hcover m]
      exact Or.inr (mem_range_self d)
    let π' : C(D m, B (m + 1)) := ⟨fun d => ⟨π m d, hπm d⟩, by fun_prop⟩
    have : CompactSpace (B (m + 1)) := isCompact_iff_compactSpace.1 (hclosed (m + 1)).isCompact
    have : CompactSpace (Subtype.val ⁻¹' B m : Set (B (m + 1))) :=
      isCompact_iff_compactSpace.1 ((hclosed m).preimage continuous_subtype_val).isCompact
    refine Cofibred.of_attach (hS m) π' ?_ (fun d => hpre m d) fun d d' hdd => ?_
    · refine IsQuotientMap.of_surjective_continuous ?_
        (continuous_subtype_val.sumElim π'.continuous)
      rintro ⟨x, hx⟩
      rw [hcover m] at hx
      rcases hx with hx | ⟨d, rfl⟩
      · exact ⟨Sum.inl ⟨⟨x, hmono m hx⟩, hx⟩, rfl⟩
      · exact ⟨Sum.inr d, rfl⟩
    · exact hinj m d d' (congrArg Subtype.val hdd)
  -- descend from `B N`, the whole space
  have key : ∀ k, k ≤ N → Cofibred (B (N - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hN]
      exact cofibred_univ
    | succ k ih =>
      intro hk
      have e : N - k = (N - (k + 1)) + 1 := by omega
      have h1 := ih (by omega)
      rw [e] at h1
      exact h1.trans (hstep _) (hmono _)
  have h := key N le_rfl
  rwa [Nat.sub_self] at h

end Topology
