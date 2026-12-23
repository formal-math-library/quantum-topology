import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Cone
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeSupport

/-!
# Maps into a cone
-/

universe u v

open DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.SemifreeModule

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- **Maps into a cone**: a class that dies in the cone of `f` comes from the source. -/
theorem exists_homComp_mapClass_eq {F : DGModule A} {M N : SemifreeModule A}
    (f : M.toDGModule ⟶ N.toDGModule) {n : ℤ} {u : homHomology F N.toDGModule n}
    (hu : homComp (add_zero n) (mapClass (coneIncl f)) u = 0) :
    ∃ v, homComp (add_zero n) (mapClass f) v = u := by
  induction u using QuotientAddGroup.induction_on with
  | H g =>
  obtain ⟨h, hh, hhd⟩ := (homClass_eq_zero_iff _).1 hu
  let h' : F.carrier →+ (N.basis ⊕ M.basis →₀ A.carrier) := h
  let s : F.carrier →+ (N.basis →₀ A.carrier) := coneTargetPart.comp h'
  let i : F.carrier →+ (M.basis →₀ A.carrier) := coneSourcePart.comp h'
  have hmem {m : ℤ} {x : F.carrier} (hx : x ∈ F.deg m) :
      s x ∈ N.degSubgroup (m + n + 1) ∧ i x ∈ M.degSubgroup (m + n) := by
    have hgx : h' x ∈ (cone f).degSubgroup (m + n + 1) := by
      rw [add_assoc]
      exact hh.1 hx
    obtain ⟨y, hy, v, hv, e⟩ := exists_eq_conePair f hgx
    rw [add_sub_cancel_right] at hv
    refine ⟨?_, ?_⟩
    · show coneTargetPart (h' x) ∈ _
      rwa [e, coneTargetPart_conePair]
    · show coneSourcePart (h' x) ∈ _
      rwa [e, coneSourcePart_conePair]
  have key (x : F.carrier) : extendD A N.differential (s x) + combMap f (i x) -
      ((n + 1).negOnePow : ℤ) • s (F.d x) = g.1 x ∧
        extendD A M.differential (i x) = (n.negOnePow : ℤ) • i (F.d x) := by
    have h1 : (show N.basis ⊕ M.basis →₀ A.carrier from extendD A (cone f).differential (h' x)) -
        ((n + 1).negOnePow : ℤ) • h' (F.d x) = (coneIncl f).toLinearMap (g.1 x) :=
      DFunLike.congr_fun hhd x
    have h2 : (show N.basis ⊕ M.basis →₀ A.carrier from extendD A (cone f).differential (h' x)) -
        ((n + 1).negOnePow : ℤ) • h' (F.d x) =
          conePair (show N.basis →₀ A.carrier from g.1 x) 0 := by
      refine h1.trans ((mapBasis_apply (M := N) (M' := cone f) _ _ _ (g.1 x)).trans ?_)
      rw [conePair, map_zero, add_zero]
      rfl
    rw [← conePair_coneTargetPart_coneSourcePart (h' x), extendD_conePair f] at h2
    have h3 := congrArg coneTargetPart h2
    have h4 := congrArg coneSourcePart h2
    rw [map_sub, map_zsmul, coneTargetPart_conePair, coneTargetPart_conePair] at h3
    rw [map_sub, map_zsmul, coneSourcePart_conePair, coneSourcePart_conePair, Int.negOnePow_succ,
      Units.val_neg, neg_smul, neg_sub_neg, sub_eq_zero] at h4
    exact ⟨h3, h4.symm⟩
  have hi : i ∈ gradedHom F M.toDGModule n := by
    refine ⟨fun {m x} hx => (hmem hx).2, fun {e a} ha x => ?_⟩
    show coneSourcePart (h' (a • x)) = _
    rw [show h' (a • x) = (((n + 1) * e).negOnePow : ℤ) • (a • h' x) from hh.2 ha x,
      map_zsmul, coneSourcePart_smul, Twist.twist_apply ha, smul_assoc, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add, show (n + 1) * e + e = n * e + 2 * e by ring,
      Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
    rfl
  have hs : s ∈ gradedHom F N.toDGModule (n + 1) := by
    refine ⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩
    · rw [← add_assoc]
      exact (hmem hx).1
    show coneTargetPart (h' (a • x)) = _
    rw [show h' (a • x) = (((n + 1) * e).negOnePow : ℤ) • (a • h' x) from hh.2 ha x,
      map_zsmul, coneTargetPart_smul]
    rfl
  have hid : homD F M.toDGModule n i = 0 := AddMonoidHom.ext fun x =>
    sub_eq_zero.2 (key x).2
  refine ⟨homClass ⟨i, hi, hid⟩, ?_⟩
  rw [homComp_homClass]
  refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm
  change g.1 - f.toLinearMap.toAddMonoidHom.comp i ∈ homBoundaries F N.toDGModule n
  refine ⟨s, hs, AddMonoidHom.ext fun x => ?_⟩
  show extendD A N.differential (s x) - ((n + 1).negOnePow : ℤ) • s (F.d x) =
    (show N.basis →₀ A.carrier from g.1 x) - combMap f (i x)
  rw [eq_sub_iff_add_eq]
  refine Eq.trans ?_ (key x).1
  abel

end SatakeTheory.MainEquivalence

end
