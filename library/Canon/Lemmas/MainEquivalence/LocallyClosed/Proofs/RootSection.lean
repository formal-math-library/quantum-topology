import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow

/-!
# Odd crystals on a gerbe of square roots with a section

A section of the gerbe of square roots of a line is a double cover of it: two roots of one line are
isomorphic étale locally, and an automorphism of a root is a sign on clopen parts. So the crystals
on the gerbe that `-1` negates are the crystals on the prestack below.

## Main results

* `MainEquivalence.isDoubleCover_rootSection`: the double cover.
* `MainEquivalence.bijective_map_rootSection`: maps between odd crystals.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsTheory LanglandsStatement SatakeTheory

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Q : ClassicalPrestack k} {L : StackLine Q}

omit [CharZero k] in
/-- An automorphism of a square root over the identity multiplies it by a root of one. -/
theorem exists_root_eq_smul {P : SquareRootPoint L} {a : P ⟶ P} (ha : a.point = 𝟙 P.point) :
    ∃ c : Q.p.obj P.point, c * c = 1 ∧ ∀ x, a.root x = c • x := by
  obtain ⟨f, r, hr, _, hsq⟩ := a
  obtain rfl : f = 𝟙 P.point := ha
  obtain ⟨c, hc⟩ := (Module.Invertible.toModuleEnd_bijective (Q.p.obj P.point) P.root).2
    { toFun := r, map_add' := r.map_add, map_smul' := fun a x => by simpa using hr a x }
  have hr' (x : P.root) : r x = c • x := (LinearMap.congr_fun hc x).symm
  refine ⟨c, eq_of_smul_eq_smul (α := P.root ⊗[Q.p.obj P.point] P.root) fun t => ?_, hr'⟩
  refine (Module.Invertible.bijective_of_surjective P.square_surjective).1 ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, smul_zero]
  | add s t hs ht => rw [smul_add, smul_add, map_add, map_add, hs, ht]
  | tmul x y =>
    have h := hsq x y
    rw [L.map_id, hr', hr', LinearMap.map_smul₂, map_smul, smul_smul] at h
    rw [map_smul, one_smul]
    exact h.symm

/-- **The automorphisms of a square root over the identity are signs** on clopen parts. -/
theorem isSignOnParts_of_point_eq {P : SquareRootPoint L} {a : P ⟶ P}
    (ha : a.point = 𝟙 P.point) :
    IsSignOnParts (gerbeCentre L) (Q := squareRootGerbe L) (y := P) a := by
  obtain ⟨c, hc, hac⟩ := exists_root_eq_smul ha
  let i : Q.p.obj P.point := algebraMap k _ 2⁻¹
  have hi : i * 2 = 1 := by
    rw [show (2 : Q.p.obj P.point) = algebraMap k _ 2 from (map_ofNat _ 2).symm, ← map_mul,
      inv_mul_cancel₀ two_ne_zero, map_one]
  let e : Q.p.obj P.point := i * (1 + c)
  have he : e * e = e := by linear_combination i * i * hc + i * (1 + c) * hi
  refine ⟨e, he, fun {R} φ => ?_⟩
  let R' : SquareRootPoint L := R
  let ψ : P ⟶ R' := φ
  let f := (Q.p.map ψ.point).hom
  have hfi : f i * 2 = 1 := by rw [← map_ofNat f 2, ← map_mul, hi, map_one]
  have hfe : f e = f i * (1 + f c) := by rw [map_mul, map_add, map_one]
  have hp : a.point ≫ ψ.point = ψ.point := by rw [ha, Category.id_comp]
  have hr (x : P.root) : ψ.root (a.root x) = f c • ψ.root x := by rw [hac, ψ.root_smul]
  refine ⟨fun h => SquareRootPoint.Hom.ext hp (AddMonoidHom.ext fun x => (hr x).trans ?_),
    fun h => SquareRootPoint.Hom.ext (hp.trans (Category.comp_id _).symm)
      (AddMonoidHom.ext fun x => (hr x).trans ?_)⟩
  · have h₁ : f e = 1 := h
    rw [show f c = 1 by linear_combination 2 * h₁ - 2 * hfe - (1 + f c) * hfi]
    exact one_smul _ _
  · have h₀ : f e = 0 := h
    rw [show f c = -1 by linear_combination 2 * h₀ - 2 * hfe - (1 + f c) * hfi]
    exact neg_one_smul _ _

/-- **A section of the gerbe of square roots is a double cover.** -/
theorem isDoubleCover_rootSection {σ : Q.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    (η : σ.comp (squareRootGerbeProj L) ⟶ BasedFunctor.id Q.toBasedCategory) :
    IsDoubleCover (gerbeCentre L) (sectionMaps η) := by
  refine isDoubleCover_sectionMaps η (fun _ => rfl) (fun y hy h => ?_)
    (fun _ _ _ ha => isSignOnParts_of_point_eq ha) fun y _ p => ?_
  · let P : SquareRootPoint L := y
    have hP : Nontrivial (Q.p.obj P.point) := hy
    have h2 : (2 : Q.p.obj P.point) ≠ 0 := by
      rw [← map_ofNat (algebraMap k (Q.p.obj P.point)) 2]
      exact (map_ne_zero_iff _ (algebraMap k (Q.p.obj P.point)).injective).2 two_ne_zero
    refine h2 (eq_of_smul_eq_smul (α := P.root) fun x => ?_)
    rw [zero_smul, two_smul]
    exact add_eq_zero_iff_eq_neg.2
      (DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root h) x).symm
  · let P : SquareRootPoint L := y
    obtain ⟨R, μ, n, -, hμ, hp⟩ := LanglandsSpectral.exists_etale_hom_squareRootPoint
      (isUnit_iff_ne_zero.2 (two_ne_zero (α := k))) (P := σ.obj P.point) (Q := P)
      (η.toNatTrans.app P.point) p
    exact ⟨P.point, R, μ, ⟨n⟩, ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hμ).2, hp⟩

/-- **Maps between odd crystals on a gerbe of square roots** are seen on a section. -/
theorem bijective_map_rootSection {σ : Q.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    (η : σ.comp (squareRootGerbeProj L) ⟶ BasedFunctor.id Q.toBasedCategory)
    {M N : HoCrystals (squareRootGerbe L)}
    (hM : negatedCrystals ((squareRootGerbe L).hoCentre (gerbeCentre L)) M)
    (hN : negatedCrystals ((squareRootGerbe L).hoCentre (gerbeCentre L)) N) :
    Function.Bijective ((hoPullback σ).map : (M ⟶ N) → _) :=
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  bijective_map_of_isEquivalence_ι_comp (isEquivalence_negatedCrystals_section
    (gerbeCentre_mul_self L) η (isDoubleCover_rootSection η)) hM hN

end MainEquivalence

end
