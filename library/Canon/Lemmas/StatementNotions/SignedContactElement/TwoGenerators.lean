/-
The hat homology of two generators without differential.
-/
import Canon.FloerAnalysis.Naturality.IntegralLift
import Canon.HeegaardFloer.ContactClass
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.DegreeParts

/-!
# Two generators without differential

Without differential the hat homology of two generators over a ring `R` is `R²`, and the classes of
the generators are its basis.

## Main results

* `StatementNotions.exists_equiv_prod`: the group and its basis.
* `StatementNotions.isHomogeneousModulo_iff_of_hatClass`: the homogeneous classes.
* `StatementNotions.isModTwoReduction_iff`: the reduction of `ℤ²` modulo two.
-/

open ContactCurves.CobordismReduction FloerAnalysis Function HeegaardFloer PolynomialHomology
  FurtherProofs.OpenBook

noncomputable section

namespace StatementNotions

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R} {x y : G}

/-- Without coefficients there is no differential. -/
theorem levelDifferential_eq_zero (hc : ∀ x y n, c x y n = 0) (u : G × Flavour.hat.levels →₀ R) :
    levelDifferential c Flavour.hat.levels u = 0 :=
  LinearMap.congr_fun (Finsupp.lhom_ext (ψ := 0) fun p r => by simp [levelDifferential, hc]) u

/-- Without differential cycles with equal classes are equal. -/
theorem hatClass_inj (hc : ∀ x y n, c x y n = 0) {v w : G × Flavour.hat.levels →₀ R}
    {hv : levelDifferential c _ v = 0} {hw : levelDifferential c _ w = 0}
    (h : hatClass c v hv = hatClass c w hw) : v = w := by
  have h0 : hatClass c (v - w) (levelDifferential_eq_zero hc _) = 0 := by
    rw [← sub_eq_zero.2 h]
    rfl
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero _).1 h0
  exact sub_eq_zero.1 (hu.symm.trans (levelDifferential_eq_zero hc u))

/-- **Two generators without differential** have the group `R²`, with their classes as basis. -/
theorem exists_equiv_prod (hc : ∀ x y n, c x y n = 0) (hxy : x ≠ y) (hG : ∀ z, z = x ∨ z = y) :
    ∃ e : levelHomology c Flavour.hat.levels ≃+ R × R,
      (∀ v hv, e (hatClass c v hv) = (v (x, ⟨0, rfl⟩), v (y, ⟨0, rfl⟩))) ∧
      (∀ h, IsGeneratorClass x h ↔ e h = (1, 0)) ∧ ∀ h, IsGeneratorClass y h ↔ e h = (0, 1) := by
  classical
  have hd := levelDifferential_eq_zero hc
  let l : Flavour.hat.levels := ⟨0, rfl⟩
  let w : R × R → (G × Flavour.hat.levels →₀ R) := fun a => .single (x, l) a.1 + .single (y, l) a.2
  have hw : ∀ a, w a (x, l) = a.1 ∧ w a (y, l) = a.2 := fun a => by simp [w, hxy, hxy.symm]
  have hwv : ∀ v : G × Flavour.hat.levels →₀ R, w (v (x, l), v (y, l)) = v := fun v =>
    Finsupp.ext fun ⟨z, i, hi⟩ => by
      obtain rfl : i = 0 := hi
      rcases hG z with rfl | rfl
      exacts [(hw _).1, (hw _).2]
  let φ : R × R →+ levelHomology c Flavour.hat.levels :=
    { toFun := fun a => hatClass c (w a) (hd _)
      map_zero' := (hatClass_congr (hw := map_zero _) (by simp [w])).trans rfl
      map_add' := fun a b => (hatClass_congr (w := w a + w b) (hw := hd _) (by
        simp only [w, Prod.fst_add, Prod.snd_add, Finsupp.single_add]; abel)).trans rfl }
  have hφ : Bijective φ := by
    refine ⟨fun a b h => ?_, fun h => ?_⟩
    · have h1 := hatClass_inj hc (hv := hd _) (hw := hd _) h
      exact Prod.ext ((hw a).1.symm.trans ((DFunLike.congr_fun h1 _).trans (hw b).1))
        ((hw a).2.symm.trans ((DFunLike.congr_fun h1 _).trans (hw b).2))
    · obtain ⟨v, hv, rfl⟩ := exists_hatClass_eq h
      exact ⟨_, hatClass_congr (hv := hd _) (hwv v)⟩
  let e := (AddEquiv.ofBijective φ hφ).symm
  have he : ∀ v hv, e (hatClass c v hv) = (v (x, l), v (y, l)) := fun v hv =>
    (AddEquiv.symm_apply_eq _).2 (hatClass_congr (hw := hd _) (hwv v).symm)
  have hcls : ∀ z a, e (hatClass c (.single (z, l) 1) (hd _)) = a → ∀ h,
      IsGeneratorClass z h ↔ e h = a := fun z a ha h =>
    ⟨fun ⟨_, h2⟩ => h2 ▸ ha, fun h2 => ⟨_, e.injective (ha.trans h2.symm)⟩⟩
  exact ⟨e, he, hcls x _ ((he _ _).trans (by simp [l, hxy])),
    hcls y _ ((he _ _).trans (by simp [l, hxy.symm]))⟩

/-- Where the generators have different degrees, the homogeneous classes are those on the axes. -/
theorem isHomogeneousModulo_iff_of_hatClass {M : G → ℤ} {N : ℕ} (hG : ∀ z, z = x ∨ z = y)
    (hxy : ¬ M x ≡ M y [ZMOD (N : ℤ)])
    {e : levelHomology c Flavour.hat.levels ≃+ R × R}
    (he : ∀ v hv, e (hatClass c v hv) = (v (x, ⟨0, rfl⟩), v (y, ⟨0, rfl⟩)))
    (h : levelHomology c Flavour.hat.levels) :
    IsHomogeneousModulo M N h ↔ (e h).1 = 0 ∨ (e h).2 = 0 := by
  constructor
  · rintro ⟨k, v, hv, hk, rfl⟩
    have h1 := he v ((mem_stableCycles (commute_lowerLevel_hat c)).1 hv)
    by_contra! h0
    have h2 := hk (x, ⟨0, rfl⟩) (Finsupp.mem_support_iff.2
      ((congrArg Prod.fst h1).symm.trans_ne h0.1))
    have h3 := hk (y, ⟨0, rfl⟩) (Finsupp.mem_support_iff.2
      ((congrArg Prod.snd h1).symm.trans_ne h0.2))
    exact hxy (by simpa [levelDegree] using h2.trans h3.symm)
  · obtain ⟨v, hv, rfl⟩ := exists_hatClass_eq h
    rw [he]
    have key : ∀ z, (∀ z', z' ≠ z → v (z', ⟨0, rfl⟩) = 0) → IsHomogeneousModulo M N
        (hatClass c v hv) := fun z hz => ⟨M z, v, _, fun ⟨z', i, hi⟩ hp => by
      obtain rfl : i = 0 := hi
      obtain rfl : z' = z := by
        by_contra hne
        exact Finsupp.mem_support_iff.1 hp (hz z' hne)
      simp [levelDegree], rfl⟩
    rintro (h0 | h0)
    · exact key y fun z hz => (hG z).resolve_right hz ▸ h0
    · exact key x fun z hz => (hG z).resolve_left hz ▸ h0

/-- **The reduction modulo two** of the group `ℤ²` of two generators without differential. -/
theorem isModTwoReduction_iff {c : G → G → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2}
    (hc₂ : ∀ x y n, c₂ x y n = 0) {e : levelHomology c Flavour.hat.levels ≃+ ℤ × ℤ}
    {e₂ : levelHomology c₂ Flavour.hat.levels ≃+ ZMod 2 × ZMod 2}
    (he : ∀ v hv, e (hatClass c v hv) = (v (x, ⟨0, rfl⟩), v (y, ⟨0, rfl⟩)))
    (he₂ : ∀ v hv, e₂ (hatClass c₂ v hv) = (v (x, ⟨0, rfl⟩), v (y, ⟨0, rfl⟩)))
    (h : levelHomology c Flavour.hat.levels) (g : levelHomology c₂ Flavour.hat.levels) :
    IsModTwoReduction h g ↔ e₂ g = (e h).map Int.cast Int.cast := by
  have key : ∀ h g, IsModTwoReduction (c := c) (c₂ := c₂) (L := Flavour.hat.levels) h g →
      e₂ g = (e h).map Int.cast Int.cast := by
    rintro _ _ ⟨v, w, rfl, hvw, rfl⟩
    refine (he₂ _ ((mem_stableCycles (commute_lowerLevel_hat c₂)).1 w.2)).trans (Eq.trans ?_
      (congrArg (Prod.map Int.cast Int.cast)
        (he _ ((mem_stableCycles (commute_lowerLevel_hat c)).1 v.2))).symm)
    exact congrArg₂ Prod.mk (DFunLike.congr_fun hvw _) (DFunLike.congr_fun hvw _)
  refine ⟨key h g, fun hg => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_hatClass_eq h
  have h5 : IsModTwoReduction (hatClass c v hv) (hatClass c₂
      (v.mapRange (Int.cast : ℤ → ZMod 2) Int.cast_zero) (levelDifferential_eq_zero hc₂ _)) :=
    ⟨⟨_, _⟩, ⟨_, _⟩, rfl, rfl, rfl⟩
  exact e₂.injective ((key _ _ h5).trans hg.symm) ▸ h5

end StatementNotions
