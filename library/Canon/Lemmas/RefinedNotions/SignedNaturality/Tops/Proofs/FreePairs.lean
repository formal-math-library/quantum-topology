/-
Pairs of families of circles whose homology has no torsion.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.PathChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteAssociativity
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.MoveModels

/-!
# Pairs of families of circles with free homology

With the absolute signs the torsion generators of two families of circles make a complex over the
integers.  Whether its homology has torsion depends neither on the data nor on the path.

## Main definitions

* `RefinedNotions.SignedNaturality.IsFreePair E a c`: the pairs without torsion.

## Main results

* `RefinedNotions.SignedNaturality.hasFreeHomology_iff`: the data and the path.
* `RefinedNotions.SignedNaturality.isFreePair_iff`: one path decides.
-/

open Set Function HeegaardFloer FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Paths

variable {N : ℕ} {D : MultiDiagram N} {Δ Δ' : MultiAnalyticData D} {m : Fin D.k} {i j : Fin N}
  {hij : i ≠ j} {P Q : D.PathOn}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The torsion generators of an admissible pair have the antichains of domains of discs. -/
theorem isDiscSetting_torsionGenerators (hA : (D.pair i j hij).IsAdmissible) :
    IsDiscSetting (D.pair i j hij) .hat (torsionGenerators D m i j) where
  closed := isClassClosed_torsionGenerators m hij
  antichain := FlavourLevels.hasDomainAntichain_of_isAdmissible hA _
  strong h := absurd (show (-1 : ℤ) = 0 from h) (by norm_num)

/-- Free homology for another path. -/
theorem hasFreeHomology_of_isRegularPath (hk : D.k = 1) (hA : (D.pair i j hij).IsAdmissible)
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 i j hij Q)
    (h : (absoluteRule _ _).HasFreeHomology m i j Q) :
    (absoluteRule _ _).HasFreeHomology m i j P := by
  obtain ⟨K, hK⟩ := exists_isRegularJoining hP hQ
  have hS := isDiscSetting_torsionGenerators (m := m) hA
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have hc := hK.differential_stripMap (χ := 1) (m := m) hk hS
  have hσ := isLawful_twist_absoluteRule (1 : ClassCharacter D.Surface D.d) m
  rw [SignRule.twist_one] at hc hσ
  exact isTorsionFree_of_comp (d'' := (absoluteRule _ _).differential m Q _) (g := LinearMap.id)
    (u := 1) (hσ.differential_differential hk hP hS) (fun s => ⟨_, hc s⟩) (fun s => ⟨s, rfl⟩)
    (hK.hasUnitDiagonal_strips 1 hk hS (m := m)).bijective hc (fun s _ => by simp [stripMap]) h

/-- **Free homology depends neither on the data nor on the path.** -/
theorem hasFreeHomology_iff (hk : D.k = 1) (hA : (D.pair i j hij).IsAdmissible)
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ'.IsRegularPath 3 i j hij Q) :
    (absoluteRule _ _).HasFreeHomology m i j P ↔ (absoluteRule _ _).HasFreeHomology m i j Q := by
  obtain ⟨R, hR, hR'⟩ := exists_isRegularPath_common Δ Δ' hij
  exact ⟨fun h => hasFreeHomology_of_isRegularPath hk hA hQ hR'
      (hasFreeHomology_of_isRegularPath hk hA hR hP h),
    fun h => hasFreeHomology_of_isRegularPath hk hA hP hR
      (hasFreeHomology_of_isRegularPath hk hA hR' hQ h)⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Free homology of a face. -/
theorem hasFreeHomology_face_iff {n : ℕ} {e : Fin n → Fin N} (he : Injective e) (hn : 2 ≤ n)
    {a b : Fin n} : (absoluteRule _ _).HasFreeHomology (D := D.face e he hn) m a b P ↔
      (absoluteRule _ _).HasFreeHomology m (e a) (e b) P :=
  Iff.rfl

end Paths

variable {E : PointedDiagram}

/-- The two families form a *free pair*: with the absolute signs the homology of the torsion
generators has no torsion, for all data and all regular paths. -/
def AreFree (E : PointedDiagram) (c : Fin 2 → Fin E.d → Circle → E.Surface) : Prop :=
  ∃ h : AreFamilies E c, ∀ (m : Fin E.k) (Δ : MultiAnalyticData h.multi) (P : h.multi.PathOn),
    Δ.IsRegularPath 3 0 1 (by decide) P →
      (absoluteRule _ _).HasFreeHomology (D := h.multi) m 0 1 P

/-- The families `a` and `c` form a free pair. -/
abbrev IsFreePair (E : PointedDiagram) (a c : Fin E.d → Circle → E.Surface) : Prop :=
  AreFree E ![a, c]

/-- **One path decides** whether two of several families form a free pair. -/
theorem isFreePair_iff {n : ℕ} {c : Fin n → Fin E.d → Circle → E.Surface} (h : AreFamilies E c)
    (hk : E.k = 1) {i j : Fin n} {hij : i ≠ j} (hA : (h.multi.pair i j hij).IsAdmissible)
    (m : Fin E.k) {Δ : MultiAnalyticData h.multi} {P : h.multi.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) :
    IsFreePair E (c i) (c j) ↔ (absoluteRule _ _).HasFreeHomology (D := h.multi) m i j P := by
  have he : Injective ![i, j] := injective_pair_iff_ne.2 hij
  have hc : ![c i, c j] = c ∘ ![i, j] := by
    funext m
    fin_cases m <;> rfl
  have h01 := (isRegularPath_face he le_rfl (a := 0) (b := 1) (by decide)).2 hP
  rw [IsFreePair, hc]
  have key : ∀ (m' : Fin E.k) (Δ' : MultiAnalyticData (h.comp he le_rfl).multi)
      (P' : h.multi.PathOn), Δ'.IsRegularPath 3 0 1 (by decide) P' →
      ((absoluteRule _ _).HasFreeHomology (D := (h.comp he le_rfl).multi) m' 0 1 P' ↔
        (absoluteRule _ _).HasFreeHomology (D := h.multi) m i j P) := by
    intro m' Δ' P' hP'
    have : Subsingleton (Fin E.k) := by
      rw [hk]
      infer_instance
    obtain rfl := Subsingleton.elim m m'
    have e := hasFreeHomology_iff (D := (h.comp he le_rfl).multi) (m := m) (i := 0) (j := 1)
      (Δ' := Δ.face _ he le_rfl) hk hA hP' h01
    exact e.trans (hasFreeHomology_face_iff he le_rfl (D := h.multi) (a := 0) (b := 1))
  constructor
  · rintro ⟨h', hf⟩
    exact hf m _ P h01
  · exact fun hf => ⟨h.comp he le_rfl, fun m' Δ' P' hP' => (key m' Δ' P' hP').2 hf⟩

end RefinedNotions.SignedNaturality
