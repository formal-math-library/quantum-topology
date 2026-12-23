/-
Extending structures of complex lines on a constant field of planes from the boundary hyperplanes.
-/
import Canon.Lemmas.StableMappingClass.Classifying.FaceExtension
import Canon.Lemmas.StableMappingClass.Classifying.PlaneStructures

/-!
# Extending structures of complex lines from the boundary hyperplanes

On the product of a field of planes with an extended simplex, structures of complex lines given on
the boundary hyperplanes that agree with a constant one over a set reaching every part of the base
extend to a structure that is the constant one where a cut-off vanishes: the complex structures
have the orientation of the constant one, so their antilinear parts, and the linear data, extend
linearly, are cut off, and fresh coordinates restore injectivity.

## Main definitions

* `StableMappingClass.Classifying.PlaneField.pullback`
* `StableMappingClass.Classifying.PlaneField.constField`: the product with an extended simplex.

## Main results

* `StableMappingClass.Classifying.PlaneField.exists_isStructure_extension`
-/

open Set Filter Topology Function HigherBord HigherBord.ExtSimplex

noncomputable section

namespace StableMappingClass.Classifying

namespace PlaneField

variable {B Y Y' W : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Y']
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The pullback of a field of planes. -/
@[reducible]
def pullback (P : PlaneField Y W) {h : Y' → Y} (hh : Continuous h) : PlaneField Y' W where
  plane y := P.plane (h y)
  exists_frame y := by
    obtain ⟨U, w₁, w₂, hU, hy, h1, h2, H⟩ := P.exists_frame (h y)
    exact ⟨h ⁻¹' U, w₁ ∘ h, w₂ ∘ h, hU.preimage hh, hy, h1.comp hh.continuousOn fun _ hx => hx,
      h2.comp hh.continuousOn fun _ hx => hx, fun x hx => H (h x) hx⟩

variable {P : PlaneField Y W} {h : Y' → Y} (hh : Continuous h)

/-- The map of total spaces of a pullback is continuous. -/
theorem continuous_pullback_point :
    Continuous fun z : (P.pullback hh).Point => P.point (h z.1.1) ⟨z.1.2, z.2⟩ :=
  (((hh.comp continuous_fst).prodMk continuous_snd).comp continuous_subtype_val).subtype_mk _

/-- Pullback keeps continuous fields of linear maps. -/
theorem IsContinuousHom.pullback {L : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)} (hL : P.IsContinuousHom L) :
    (P.pullback hh).IsContinuousHom fun y => L (h y) :=
  IsFinitary.comp (h := fun z : P.Point => L z.1.1 (P.vector z)) hL (continuous_pullback_point hh)

/-- Pullback keeps continuous fields of endomorphisms. -/
theorem IsContinuousEnd.pullback {A : ∀ y, P.plane y →ₗ[ℝ] P.plane y} (hA : P.IsContinuousEnd A) :
    (P.pullback hh).IsContinuousEnd fun y => A (h y) :=
  Continuous.comp (g := fun z : P.Point => (A z.1.1 (P.vector z) : W)) hA
    (continuous_pullback_point hh)

/-- Pullback keeps structures. -/
theorem IsStructure.pullback {L : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)} (hL : P.IsStructure L) :
    (P.pullback hh).IsStructure fun y => L (h y) :=
  ⟨hL.continuous.pullback hh, fun y => hL.injective (h y), fun y v => hL.complexJ_mem (h y) v⟩

/-- The product of a field with an extended simplex. -/
abbrev constField (P : PlaneField B W) (l : ℕ) : PlaneField (B × ExtSimplex l) W :=
  P.pullback (continuous_fst (X := B) (Y := ExtSimplex l))

variable {P : PlaneField B W} {m l : ℕ}

/-- The map of bases of a map of vertex sets. -/
theorem continuous_prodMap_map (f : Fin (m + 1) → Fin (l + 1)) :
    Continuous fun z : B × ExtSimplex m => (z.1, ExtSimplex.map f z.2) :=
  continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)

/-- The antilinear fields form a class that extends from boundary hyperplanes. -/
theorem isExtensionClass_antilinear (J₀ : ∀ p, P.plane p →ₗ[ℝ] P.plane p) :
    IsExtensionClass (V := fun p => P.plane p →ₗ[ℝ] P.plane p) fun l β =>
      (P.constField l).IsContinuousEnd (fun z => β z.1 z.2) ∧
        ∀ p s v, β p s (J₀ p v) = -J₀ p (β p s v) := by
  refine ⟨fun l => ⟨?_, fun p s v => by simp⟩, fun hg hh => ⟨hg.1.add hh.1, fun p s v => ?_⟩,
    fun {l g g'} hg hh => ⟨?_, fun p s v => ?_⟩,
    fun {l g} i hg => ⟨hg.1.smul ((continuous_apply i).comp (continuous_subtype_val.comp
      continuous_snd)), fun p s v => ?_⟩,
    fun f hg => ⟨hg.1.pullback (continuous_prodMap_map f), fun p s v => hg.2 p _ v⟩⟩
  · show Continuous fun _ : (P.constField l).Point => (0 : W)
    exact continuous_const
  · simp only [LinearMap.add_apply, hg.2, hh.2, map_add, neg_add]
  · have hsub : (fun z : B × ExtSimplex l => g z.1 z.2 - g' z.1 z.2) =
        fun z => g z.1 z.2 + (-1 : ℝ) • g' z.1 z.2 := funext fun z => by
      module
    rw [hsub]
    exact hg.1.add (hh.1.smul continuous_const)
  · simp only [LinearMap.sub_apply, hg.2, hh.2, map_sub]
    abel
  · simp only [LinearMap.smul_apply, hg.2, map_smul, smul_neg]

/-- The continuous fields of linear maps form a class that extends from boundary hyperplanes. -/
theorem isExtensionClass_continuousHom :
    IsExtensionClass (V := fun p => P.plane p →ₗ[ℝ] (ℕ →₀ ℝ)) fun l r =>
      (P.constField l).IsContinuousHom fun z => r z.1 z.2 :=
  ⟨fun _ => IsFinitary.const 0, fun hg hh => IsFinitary.add hg hh,
    fun hg hh => IsFinitary.sub hg hh,
    fun i hg => IsFinitary.smul ((continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))) hg,
    fun f hg => hg.pullback (continuous_prodMap_map f)⟩

/-- A complex structure has orientation one against itself. -/
theorem orientationScalar_self {p : B} {J₀ : P.plane p →ₗ[ℝ] P.plane p}
    (hJ : ∀ v, J₀ (J₀ v) = -v) : orientationScalar J₀ J₀ = 1 := by
  rw [orientationScalar, show J₀ ∘ₗ J₀ = (-1 : ℝ) • LinearMap.id from LinearMap.ext fun v => by
    simp [hJ], map_smul, LinearMap.trace_id, finrank_plane]
  norm_num

/-- A complex structure has no antilinear part against itself. -/
theorem antiPart_self {p : B} {J₀ : P.plane p →ₗ[ℝ] P.plane p}
    (hJ : ∀ v, J₀ (J₀ v) = -v) : antiPart J₀ J₀ = 0 :=
  LinearMap.ext fun v => by simp [antiPart, hJ]

/-- Twisting by zero changes nothing. -/
theorem twist_zero {p : B} (J₀ : P.plane p →ₗ[ℝ] P.plane p) : twist J₀ 0 = J₀ := by
  simp [twist, squareScalar]

variable [T2Space B] [FiniteDimensional ℝ W]

/-- **Structures given on the boundary hyperplanes extend.** -/
theorem exists_isStructure_extension [ParacompactSpace (B × ExtSimplex (l + 1))]
    {L₀ : ∀ p, P.plane p →ₗ[ℝ] (ℕ →₀ ℝ)} (hL₀ : P.IsStructure L₀)
    {L : ∀ z : B × ExtSimplex (l + 1), P.plane z.1 →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hL : ∀ j : Fin (l + 2),
      (P.constField l).IsStructure fun z => L (z.1, ExtSimplex.map j.succAbove z.2))
    {U : Set (B × ExtSimplex (l + 1))} (hU : ∀ z ∈ U, ∀ j, z.2.1 j = 0 → L z = L₀ z.1)
    (hreach : ∀ (s : ExtSimplex (l + 1)) (N : Set B), IsClopen N → (∀ p ∈ N, (p, s) ∉ U) → N = ∅)
    {χ : B × ExtSimplex (l + 1) → ℝ} (hχ : Continuous χ) (hχU : ∀ z ∉ U, χ z = 1) :
    ∃ L' : ∀ z : B × ExtSimplex (l + 1), P.plane z.1 →ₗ[ℝ] (ℕ →₀ ℝ),
      (P.constField (l + 1)).IsStructure L' ∧ (∀ j z, z.2.1 j = 0 → L' z = L z) ∧
        ∀ z, χ z = 0 → L' z = L₀ z.1 := by
  classical
  obtain ⟨J₀, hJ₀c, hJ₀L, hJ₀2⟩ := hL₀.exists_complexStructure
  have hexJ : ∀ j : Fin (l + 2), ∃ J : ∀ z : B × ExtSimplex l, P.plane z.1 →ₗ[ℝ] P.plane z.1,
      (P.constField l).IsContinuousEnd J ∧
      (∀ p s v, L (p, ExtSimplex.map j.succAbove s) (J (p, s) v) =
        complexJ (L (p, ExtSimplex.map j.succAbove s) v)) ∧ ∀ z v, J z (J z v) = -v := fun j =>
    (hL j).exists_complexStructure.imp fun J h => ⟨h.1, fun p s => h.2.1 (p, s), h.2.2⟩
  choose J hJc hJL hJ2 using hexJ
  have hLf : ∀ (j : Fin (l + 2)) p (s : ExtSimplex (l + 1)), s.1 j = 0 →
      L (p, ExtSimplex.map j.succAbove (faceProj j s)) = L (p, s) := fun j p s hs =>
    by rw [map_faceProj j s hs]
  have hinj : ∀ (j : Fin (l + 2)) p s, s.1 j = 0 → Injective (L (p, s)) := fun j p s hs =>
    hLf j p s hs ▸ (hL j).injective (p, faceProj j s)
  -- positivity
  have hpos : ∀ j z, 0 < orientationScalar (J₀ z.1) (J j z) := by
    intro j z
    obtain ⟨p, s⟩ := z
    set q : B → ℝ := fun p => orientationScalar (J₀ p) (J j (p, s))
    have hq : Continuous q :=
      (((IsContinuousEnd.pullback (h := Prod.fst) continuous_fst hJ₀c).comp
        (hJc j)).continuous_trace.neg.div_const 2).comp (continuous_id.prodMk continuous_const)
    have hne : ∀ p, q p ≠ 0 := fun p =>
      (eq_twist_or_eq_neg_twist (hJ₀2 p) (hJ2 j (p, s))).1
    have hclopen : IsClopen {p | q p < 0} := by
      refine ⟨⟨?_⟩, isOpen_lt hq continuous_const⟩
      convert isOpen_lt (continuous_const (y := (0 : ℝ))) hq using 1
      ext p
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
      exact ⟨fun h => h.lt_of_ne (hne p).symm, fun h => h.le⟩
    have hempty : {p | q p < 0} = ∅ := by
      refine hreach (ExtSimplex.map j.succAbove s) _ hclopen fun p' hp' hmem => ?_
      have hLz : L (p', ExtSimplex.map j.succAbove s) = L₀ p' :=
        hU _ hmem j (map_succAbove_val_self j s)
      have hJ' : J j (p', s) = J₀ p' := LinearMap.ext fun v => hL₀.injective p' <| by
        have := hJL j p' s v
        rw [hLz] at this
        exact this.trans (hJ₀L p' v).symm
      have : q p' = 1 := by simp only [q, hJ', orientationScalar_self (hJ₀2 p')]
      simp only [mem_ofPred_eq, this] at hp'
      norm_num at hp'
    rcases lt_or_gt_of_ne (hne p) with h | h
    · exact absurd (hempty.subset (show p ∈ {p | q p < 0} from h)) (notMem_empty p)
    · exact h
  -- the antilinear parts on the faces
  set b : ∀ p, ExtSimplex (l + 1) → P.plane p →ₗ[ℝ] P.plane p := fun p s =>
    if h : ∃ j, s.1 j = 0 then antiPart (J₀ p) (J h.choose (p, faceProj h.choose s)) else 0
    with hb
  have hbj : ∀ j p s, b p (ExtSimplex.map j.succAbove s) = antiPart (J₀ p) (J j (p, s)) := by
    intro j p s
    have h : ∃ i, (ExtSimplex.map j.succAbove s).1 i = 0 := ⟨j, map_succAbove_val_self j s⟩
    simp only [hb, dif_pos h]
    refine congrArg (antiPart (J₀ p)) (LinearMap.ext fun v => hinj j p _
      (map_succAbove_val_self j s) ?_)
    have h1 := hJL h.choose p (faceProj h.choose (ExtSimplex.map j.succAbove s)) v
    rw [hLf _ p _ h.choose_spec] at h1
    exact h1.trans (hJL j p s v).symm
  obtain ⟨β, ⟨hβc, hβa⟩, hβ⟩ := (isExtensionClass_antilinear J₀).exists_eq_on_boundary b
    fun j => ⟨by
      simp only [hbj, antiPart]
      exact ((hJc j).add ((IsContinuousEnd.pullback (h := Prod.fst) continuous_fst hJ₀c).comp
        ((hJc j).comp (IsContinuousEnd.pullback (h := Prod.fst) continuous_fst hJ₀c)))).smul
          continuous_const,
      fun p s v => by simp only [hbj]; exact antiPart_anticomm (hJ₀2 p) _ v⟩
  obtain ⟨r, hrc, hr⟩ := isExtensionClass_continuousHom.exists_eq_on_boundary
    (fun p s => (1 / 2 : ℝ) • L (p, s)) fun j =>
      IsFinitary.smul continuous_const (hL j).continuous
  -- the cut-off
  have hχp : Continuous fun x : (P.constField (l + 1)).Point => χ x.1.1 :=
    hχ.comp (continuous_fst.comp continuous_subtype_val)
  set γ : ∀ z : B × ExtSimplex (l + 1), P.plane z.1 →ₗ[ℝ] P.plane z.1 := fun z =>
    χ z • β z.1 z.2
  set r' : ∀ z : B × ExtSimplex (l + 1), P.plane z.1 →ₗ[ℝ] (ℕ →₀ ℝ) := fun z =>
    (1 / 2 : ℝ) • L₀ z.1 + χ z • (r z.1 z.2 - (1 / 2 : ℝ) • L₀ z.1) with hr'
  have hγc : (P.constField (l + 1)).IsContinuousEnd γ := hβc.smul hχ
  have hγa : ∀ z v, γ z (J₀ z.1 v) = -J₀ z.1 (γ z v) := fun z v => by
    simp only [γ, LinearMap.smul_apply, hβa, map_smul, smul_neg]
  set J' : ∀ z : B × ExtSimplex (l + 1), P.plane z.1 →ₗ[ℝ] P.plane z.1 := fun z =>
    twist (J₀ z.1) (γ z)
  have hJ'c : (P.constField (l + 1)).IsContinuousEnd J' :=
    IsContinuousEnd.twist (IsContinuousEnd.pullback (h := Prod.fst) continuous_fst hJ₀c) hγc
  have hJ'2 : ∀ z v, J' z (J' z v) = -v := fun z v => twist_twist (hJ₀2 z.1) (hγa z) v
  have hL₀c : (P.constField (l + 1)).IsContinuousHom fun z => (1 / 2 : ℝ) • L₀ z.1 :=
    IsFinitary.smul continuous_const (hL₀.continuous.pullback continuous_fst)
  have hr'c : (P.constField (l + 1)).IsContinuousHom r' :=
    IsFinitary.add hL₀c (IsFinitary.smul hχp (IsFinitary.sub hrc hL₀c))
  obtain ⟨hCc, hCJ⟩ := hr'c.complexify hJ'c hJ'2
  have hhalf : ∀ {p : B} (T : P.plane p →ₗ[ℝ] (ℕ →₀ ℝ)) (K : P.plane p →ₗ[ℝ] P.plane p),
      (∀ v, T (K v) = complexJ (T v)) →
      (1 / 2 : ℝ) • T - complexJ ∘ₗ ((1 / 2 : ℝ) • T) ∘ₗ K = T := fun {p} T K h =>
    LinearMap.ext fun v => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, h, map_smul,
        complexJ_complexJ]
      module
  -- the values on the faces and where the cut-off vanishes
  have hface : ∀ j z, z.2.1 j = 0 →
      r' z - complexJ ∘ₗ r' z ∘ₗ J' z = L z := by
    intro j z hz
    obtain ⟨p, s⟩ := z
    have hsp := map_faceProj j s hz
    have hβv : β p s = antiPart (J₀ p) (J j (p, faceProj j s)) := by
      rw [hβ j p s hz, ← hbj, hsp]
    have hrv : r p s = (1 / 2 : ℝ) • L (p, s) := hr j p s hz
    have hLJ : ∀ v, L (p, s) (J j (p, faceProj j s) v) = complexJ (L (p, s) v) := fun v => by
      have := hJL j p (faceProj j s) v
      rwa [hLf j p s hz] at this
    have hγv : γ (p, s) = antiPart (J₀ p) (J j (p, faceProj j s)) ∧
        r' (p, s) = (1 / 2 : ℝ) • L (p, s) := by
      by_cases h1 : χ (p, s) = 1
      · refine ⟨by simp [γ, h1, hβv], ?_⟩
        simp only [hr', h1, hrv, one_smul]
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
        module
      · have hmem : (p, s) ∈ U := by_contra fun h => h1 (hχU _ h)
        have hLz : L (p, s) = L₀ p := hU _ hmem j hz
        have hJ' : J j (p, faceProj j s) = J₀ p := LinearMap.ext fun v => hL₀.injective p <| by
          have := hLJ v
          rw [hLz] at this
          exact this.trans (hJ₀L p v).symm
        refine ⟨by simp [γ, hβv, hJ', antiPart_self (hJ₀2 p)], ?_⟩
        simp only [hr', hrv, hLz]
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
        module
    have hJv : J' (p, s) = J j (p, faceProj j s) := by
      simp only [J', hγv.1]
      exact (eq_twist_or_eq_neg_twist (hJ₀2 p) (hJ2 j (p, faceProj j s))).2
        (hpos j (p, faceProj j s))
    rw [hγv.2, hJv]
    exact hhalf _ _ hLJ
  have hzero : ∀ z, χ z = 0 → r' z - complexJ ∘ₗ r' z ∘ₗ J' z = L₀ z.1 := by
    intro z hz
    have hJv : J' z = J₀ z.1 := by simp [J', γ, hz, twist_zero]
    rw [hJv, show r' z = (1 / 2 : ℝ) • L₀ z.1 by simp [hr', hz]]
    exact hhalf _ _ (hJ₀L z.1)
  have hρ : Continuous fun z : B × ExtSimplex (l + 1) => χ z * ∏ j, z.2.1 j :=
    hχ.mul (continuous_finsetProd _ fun j _ =>
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  obtain ⟨L', hL', -, hL'ρ⟩ := exists_isStructure hJ'c hJ'2 hCc hCJ hρ fun z hz => by
    obtain ⟨v, hv⟩ := exists_ne_zero (P := P.constField (l + 1)) z
    refine ⟨v, ?_⟩
    rcases mul_eq_zero.1 hz with hz | hz
    · rw [hzero z hz]
      exact fun h => hv (hL₀.injective z.1 (h.trans (map_zero _).symm))
    · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hz
      rw [hface j z hj]
      exact fun h => hv (hinj j z.1 z.2 hj (h.trans (map_zero _).symm))
  exact ⟨L', hL',
    fun j z hz => (hL'ρ z (by simp [Finset.prod_eq_zero (Finset.mem_univ j) hz])).trans
      (hface j z hz),
    fun z hz => (hL'ρ z (by simp [hz])).trans (hzero z hz)⟩

end PlaneField

end StableMappingClass.Classifying
