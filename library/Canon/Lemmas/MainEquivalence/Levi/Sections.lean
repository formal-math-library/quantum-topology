import Canon.Lemmas.MainEquivalence.Levi.DegreeFiltration
import Canon.Lemmas.MainEquivalence.Levi.PositiveIdeal
import Canon.Lemmas.SatakeTheory.Parabolic.Unipotent

/-!
# Reductions to the Levi subgroup over an affine scheme

Let `P` be the attractor of a one-parameter group that acts on an affine group in characteristic
zero, and `M` the subgroup of fixed points. Every torsor of `P` over an affine scheme has a
reduction to `M`: the torsor of `M` that is its limit at `0`.

## Main results

* `SatakeTheory.Parabolic.IsContraction.exists_homAlong_comp_eq_id`: for a group that is contracted.
* `SatakeTheory.Parabolic.exists_homAlong_comp_eq_id`: for an attractor.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra PositiveGradedBialgebra LanglandsSpectral

namespace LanglandsSpectral.HomAlong

variable {k H H' B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
  {U : AffineTorsor k H' B}

/-- The image of a map of torsors along a map of groups consists of the functions whose coaction
lies in the image of the map of groups. -/
theorem exists_toAlgHom_eq (r : HomAlong π (AlgHom.id k B) T U) {b : U.A} {z : U.A ⊗[k] H}
    (hz : U.coaction.coact b = (π : H →ₐ[k] H').toLinearMap.lTensor U.A z) :
    ∃ a, r.toAlgHom a = b := by
  have := U.isTorsor.faithfullyFlat
  let i : HomAlong (BialgHom.id k H') (AlgHom.id k B) U U :=
    ⟨AlgHom.id k U.A, fun a ↦ (DFunLike.congr_fun Algebra.TensorProduct.map_id _).symm, fun _ ↦ rfl⟩
  let f : T.A →ₗ[B] U.A := r.toBaseAlgHom.toLinearMap
  have hi (w : U.A ⊗[B] T.A) : i.relShearHom (f.lTensor U.A w) =
      (π : H →ₐ[k] H').toLinearMap.lTensor U.A (r.relShearHom w) := by
    induction w with
    | zero => simp
    | add w w' h h' => simp only [map_add, h, h']
    | tmul u t =>
    rw [LinearMap.lTensor_tmul, relShearHom_tmul, relShearHom_tmul, shearHom_apply, shearHom_apply,
      show f t = r.toAlgHom t from rfl, r.coact_apply]
    induction T.coaction.coact t with
    | zero => simp
    | add w w' h h' => simp only [map_add, mul_add, h, h']
    | tmul v x => simp [i]
  obtain ⟨w, rfl⟩ := r.bijective_relShearHom.2 z
  have h1 : f.lTensor U.A w = 1 ⊗ₜ b := i.bijective_relShearHom.1 (by
    rw [hi, ← hz, relShearHom_tmul, shearHom_apply, ← Algebra.TensorProduct.one_def, one_mul]
    exact (LinearMap.rTensor_id_apply _ _ _).symm)
  have h2 : (LinearMap.range f).mkQ b = 0 := by
    have h := congrArg ((LinearMap.range f).mkQ.lTensor U.A) h1
    rw [← LinearMap.lTensor_comp_apply, LinearMap.range_mkQ_comp, LinearMap.lTensor_zero,
      LinearMap.zero_apply, LinearMap.lTensor_tmul] at h
    refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := B) (B := U.A) _ ?_
    rw [map_zero]
    exact h.symm
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2
  exact ⟨a, ha⟩

end LanglandsSpectral.HomAlong

namespace SatakeTheory.Parabolic

variable {k X B : Type u} [Field k] [CharZero k] [AddCommGroup X] [CommRing B] [Algebra k B]
  {l : X →+ ℤ}

namespace IsContraction

variable {K L : Type u} [CommRing K] [HopfAlgebra k K] [CommRing L] [HopfAlgebra k L]
  {T : CharacterAction k K X} {r : L →ₐc[k] K} {i : K →ₐc[k] L} (h : IsContraction T l r i)
  {V : AffineTorsor k L B} {E : AffineTorsor k K B} (p : HomAlong r (AlgHom.id k B) V E)
include h

omit [CharZero k] in
/-- The first step of the filtration consists of the functions on the limit of the torsor. -/
theorem mem_degreeFiltration_zero_iff (a : E.A) :
    a ∈ degreeFiltration T l E 0 ↔ ∃ v, p.toAlgHom v = a := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · have hid : LinearMap.id = (r : L →ₐ[k] K).toLinearMap ∘ₗ (i : K →ₐ[k] L).toLinearMap +
        part T fun x ↦ ((0 : ℕ) : ℤ) < l x := linearMap_ext_grading T fun x b hb ↦ by
      show b = r (i b) + part T (fun x ↦ ((0 : ℕ) : ℤ) < l x) b
      rw [part_of_mem T _ hb]
      split_ifs with hx
      · rw [h.apply_eq_zero_of_pos (by simpa using hx) hb, map_zero, zero_add]
      · rw [add_zero]
        rcases (not_lt.1 hx).lt_or_eq with hx | hx
        · rw [h.eq_zero_of_neg (by simpa using hx) hb, map_zero, map_zero]
        · rw [h.apply_apply_of_eq_zero (by simpa using hx) hb]
    refine p.exists_toAlgHom_eq
      (z := (i : K →ₐ[k] L).toLinearMap.lTensor E.A (E.coaction.coact a)) ?_
    conv_lhs => rw [← LinearMap.lTensor_id_apply E.A K (E.coaction.coact a), hid,
      LinearMap.lTensor_add, LinearMap.add_apply]
    rw [← LinearMap.lTensor_comp_apply]
    exact (congrArg _ (LinearMap.mem_ker.1 ha)).trans (add_zero _)
  · rintro ⟨v, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    rw [LinearMap.comp_apply, p.coact_apply]
    induction V.coaction.coact v with
    | zero => simp
    | add z z' h h' => simp only [map_add, h, h', add_zero]
    | tmul w b => exact (congrArg _ (h.part_apply 0 b)).trans (tmul_zero _ _)

omit [CharZero k] in
/-- The functions on the limit of the torsor are functions on the torsor. -/
theorem injective_toAlgHom : Function.Injective p.toAlgHom := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦
    (injective_iff_map_eq_zero _).1 p.injective_shearHom v ?_
  have h' : p.shearHom v =
      (i : K →ₐ[k] L).toLinearMap.lTensor E.A (E.coaction.coact (p.toAlgHom v)) := by
    rw [p.shearHom_apply, p.coact_apply]
    induction V.coaction.coact v with
    | zero => simp
    | add z z' h h' => simp only [map_add, h, h']
    | tmul w b => simp [h.apply_apply]
  rw [h', hv, map_zero, map_zero]

/-- **Torsors of a group that is contracted have reductions to the fixed points** over an affine
scheme, in characteristic zero. -/
theorem exists_homAlong_comp_eq_id [Algebra.FiniteType k K] :
    ∃ σ : HomAlong i (AlgHom.id k B) E V, σ.toAlgHom.comp p.toAlgHom = AlgHom.id k V.A := by
  obtain ⟨e, φ, he, hcoact⟩ := exists_derivation T l E
  obtain ⟨I, hI, hF⟩ := e.exists_ideal_isCompl (exists_mem_degreeFiltration T l E)
    (fun a ↦ h.eq_zero_of_mem he) fun n a ↦ h.sub_smul_mem he hcoact
  let m := Ideal.Quotient.mkₐ k I
  have hbij : Function.Bijective (m.comp p.toAlgHom) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦
      (injective_iff_map_eq_zero _).1 (h.injective_toAlgHom p) v ?_, fun a ↦ ?_⟩
    · exact Submodule.disjoint_def.1 hF.disjoint _
        ((h.mem_degreeFiltration_zero_iff p _).2 ⟨v, rfl⟩) (Ideal.Quotient.eq_zero_iff_mem.1 hv)
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.1
        (hF.sup_eq_top ▸ Submodule.mem_top : a ∈ degreeFiltration T l E 0 ⊔ I.restrictScalars k)
      obtain ⟨v, rfl⟩ := (h.mem_degreeFiltration_zero_iff p b).1 hb
      exact ⟨v, Ideal.Quotient.eq.2 (by simpa using hy)⟩
  let σ : E.A →ₐ[k] V.A := (AlgEquiv.ofBijective _ hbij).symm.toAlgHom.comp m
  have hσ (v : V.A) : σ (p.toAlgHom v) = v := (AlgEquiv.ofBijective _ hbij).symm_apply_apply v
  have hσe (a : E.A) : σ (e a) = 0 :=
    (congrArg (AlgEquiv.ofBijective _ hbij).symm
      (Ideal.Quotient.eq_zero_iff_mem.2 ((hI _).2 ⟨a, rfl⟩))).trans (map_zero _)
  refine ⟨⟨σ, fun a ↦ ?_, fun b ↦ ?_⟩, AlgHom.ext hσ⟩
  · obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.1
      (hF.sup_eq_top ▸ Submodule.mem_top : a ∈ degreeFiltration T l E 0 ⊔ I.restrictScalars k)
    obtain ⟨v, rfl⟩ := (h.mem_degreeFiltration_zero_iff p b).1 hb
    obtain ⟨y, rfl⟩ := (hI y).1 hy
    have h1 (z : V.A ⊗[k] L) : Algebra.TensorProduct.map σ (i : K →ₐ[k] L)
        (Algebra.TensorProduct.map p.toAlgHom (r : L →ₐ[k] K) z) = z := by
      induction z with
      | zero => simp
      | add z z' h h' => simp only [map_add, h, h']
      | tmul w b => simp [hσ, h.apply_apply]
    have h2 (z : E.A ⊗[k] K) : Algebra.TensorProduct.map σ (i : K →ₐ[k] L)
        (e.toLinearMap.rTensor K z + (euler T l).lTensor E.A z) = 0 := by
      induction z with
      | zero => simp
      | add z z' h h' =>
        rw [(e.toLinearMap.rTensor K).map_add, ((euler T l).lTensor E.A).map_add, add_add_add_comm,
          map_add, h, h', add_zero]
      | tmul w b => simp [hσe, h.apply_euler]
    rw [map_add, map_add, map_add, map_add, hσ, hσe, map_zero, hcoact, p.coact_apply, h1, h2]
  · rw [AlgHom.id_apply, ← hσ (algebraMap B V.A b), p.map_algebraMap, AlgHom.id_apply]

end IsContraction

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (T : CharacterAction k H X)

omit [CharZero k] in
/-- The attractor of a one-parameter group is contracted to the fixed points. -/
theorem isContraction_attractor (l : X →+ ℤ) :
    IsContraction (restrictAction (isStable_attractorIdeal T l)) l (leviHom T l)
      (inclusionHom (attractorIdeal_le_fixedIdeal T l)) where
  eq_zero_of_neg hx _ hb := by
    obtain ⟨a, ha, rfl⟩ := exists_mem_grading _ hb
    exact mk_eq_zero_of_neg T l ha hx
  apply_apply_of_eq_zero hx _ hb := by
    obtain ⟨a, ha, rfl⟩ := exists_mem_grading _ hb
    rw [inclusionHom_mk, leviHom_of_mem T l ha hx]
  apply_eq_zero_of_pos hx _ hb := by
    obtain ⟨a, ha, rfl⟩ := exists_mem_grading _ hb
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, hx.ne', ha⟩)
  apply_apply := inclusionHom_leviHom T l

/-- **Torsors of an attractor have reductions to the Levi subgroup** over an affine scheme: the map
to the torsor of the Levi subgroup that is the limit at `0` has a section. -/
theorem exists_homAlong_comp_eq_id [Algebra.FiniteType k H]
    {V : AffineTorsor k (H ⧸ fixedIdeal T l) B} {E : AffineTorsor k (H ⧸ attractorIdeal T l) B}
    (p : HomAlong (leviHom T l) (AlgHom.id k B) V E) :
    ∃ σ : HomAlong (inclusionHom (attractorIdeal_le_fixedIdeal T l)) (AlgHom.id k B) E V,
      σ.toAlgHom.comp p.toAlgHom = AlgHom.id k V.A :=
  (isContraction_attractor T l).exists_homAlong_comp_eq_id p

end SatakeTheory.Parabolic

end
