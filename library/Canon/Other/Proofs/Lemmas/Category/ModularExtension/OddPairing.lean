import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.Modular.FermionCentralizer
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SuperVector

/-!
# Pairing the odd sectors of two minimal modular extensions

For minimal modular extensions `M` and `M'` of a super-modular category `B` the rows of the two
S-matrices at odd simple objects restrict to vectors on the simple classes of `B` that change sign
under tensoring with the fermion. As the S-matrix of `M` is invertible, some odd simple object of
`M` pairs non-trivially with some odd simple object of `M'`.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u v' u'

/-- A braided functor preserves centralizing pairs. -/
theorem centralizes_obj_of_braided {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] {X Y : C} (h : Centralizes X Y) :
    Centralizes (F.obj X) (F.obj Y) := by
  unfold Centralizes at h ⊢
  have hX := Functor.map_braiding F X Y
  have hY := Functor.map_braiding F Y X
  rw [← cancel_epi (Functor.OplaxMonoidal.δ F X Y), ← cancel_mono (Functor.LaxMonoidal.μ F X Y)]
  have := congrArg F.map h
  rw [F.map_comp, hX, hY, F.map_id] at this
  simpa using this

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B]
  [IsFusionCategory ℂ B]

namespace MinimalModularExtension

variable (M : MinimalModularExtension B)

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [IsFusionCategory ℂ B] in
/-- An object outside the centralizer of the image of a transparent object is outside the image. -/
theorem not_essImage_of_not_centralizes {ψ : B} (hψ : muegerCentre B ψ) {X : M.carrier}
    (hX : ¬ Centralizes X (M.incl.obj ψ)) : ¬ M.incl.essImage X := fun ⟨Z, ⟨e⟩⟩ =>
  hX ((centralizes_obj_of_braided M.incl (muegerCentre_iff.1 hψ Z).symm).of_iso_left e)

/-- The embedding of an extension preserves simplicity. -/
theorem simple_obj_incl (Z : B) [Simple Z] : Simple (M.incl.obj Z) := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
  refine GrothendieckRing.simple_of_finrank_end_eq_one ℂ ?_
  rw [← finrank_endomorphism_simple_eq_one ℂ Z]
  exact (LinearEquiv.ofBijective (M.incl.mapLinearMap ℂ)
    ⟨M.incl.map_injective, M.incl.map_surjective⟩).finrank_eq.symm

/-- A vector on the simple classes of `B` that is orthogonal to the Hopf links with every simple
object of an extension is zero. -/
theorem exists_simple_sum_hopfLinkScalar_ne_zero [Fintype (SimpleClass B)]
    (v : SimpleClass B → ℂ) (hv : v ≠ 0) :
    letI := M.ribbon
    ∃ m : M.carrier, Simple m ∧
      ∑ b, v b * hopfLinkScalar ℂ (M.incl.obj b.rep) m ≠ 0 := by
  let := M.ribbon
  classical
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let := Fintype.ofFinite (SimpleClass M.carrier)
  have := fun b : SimpleClass B => M.simple_obj_incl b.rep
  let φ : SimpleClass B → SimpleClass M.carrier := fun b => SimpleClass.mk (M.incl.obj b.rep)
  have hφ : Function.Injective φ := fun b b' h => by
    obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 h
    rw [← SimpleClass.mk_rep b, ← SimpleClass.mk_rep b']
    exact SimpleClass.mk_eq_mk_iff.2 ⟨M.incl.preimageIso e⟩
  by_contra h
  push Not at h
  refine hv (funext fun b => ?_)
  let w : SimpleClass M.carrier → ℂ := Function.extend φ v 0
  suffices hw : w = 0 by
    have := congrFun hw (φ b)
    simpa [w, hφ.extend_apply] using this
  apply Matrix.vecMul_injective_of_isUnit M.isModular.isUnit_sMatrix
  change Matrix.vecMul w (sMatrix ℂ M.carrier) = Matrix.vecMul 0 _
  rw [Matrix.zero_vecMul]
  funext t
  change ∑ s, w s * sMatrix ℂ M.carrier s t = 0
  rw [← h t.rep inferInstance,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ)) fun s _ hs => by
      rw [show w s = 0 from Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => hs (by simp [← hb]),
        zero_mul], Finset.sum_image hφ.injOn]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨e⟩ := SimpleClass.rep_mk (M.incl.obj b.rep)
  rw [show w (φ b) = v b from hφ.extend_apply _ _ _, sMatrix, Matrix.of_apply,
    hopfLinkScalar_congr e (Iso.refl _)]

/-- An extension with positive dimensions has a simple object not centralizing the image of the
fermion. -/
theorem exists_simple_not_centralizes {ψ : B} (hψ : IsFermion ψ)
    (hpos : letI := M.ribbon; HasPositiveDimensions M.carrier) :
    ∃ X : M.carrier, Simple X ∧ ¬ Centralizes X (M.incl.obj ψ) := by
  let := M.ribbon
  classical
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let := Fintype.ofFinite (SimpleClass M.carrier)
  have := hψ.simple
  have hf := M.isFermion_incl_obj hψ (finrank_endomorphism_simple_eq_one ℂ ψ)
  have := hf.simple
  have := simple_unit ℂ (C := M.carrier)
  by_contra h
  push Not at h
  have hne : SimpleClass.mk (M.incl.obj ψ) ≠ unitClass ℂ M.carrier := fun e =>
    hf.not_nonempty_iso_unit hpos (SimpleClass.mk_eq_mk_iff.1 e)
  apply hne
  apply Matrix.vecMul_injective_of_isUnit M.isModular.isUnit_sMatrix |>.comp
    (fun a b (hab : Pi.single (M := fun _ => ℂ) a 1 = Pi.single b 1) => ?_)
  · change Matrix.vecMul (Pi.single _ 1) _ = Matrix.vecMul (Pi.single _ 1) _
    funext t
    obtain ⟨e⟩ := SimpleClass.rep_mk (M.incl.obj ψ)
    simp only [Matrix.single_one_vecMul, Matrix.row]
    rw [sMatrix_unitClass_left, sMatrix, Matrix.of_apply, hopfLinkScalar_congr e (Iso.refl _),
      hopfLinkScalar_comm, hopfLinkScalar_of_centralizes ℂ (h t.rep inferInstance),
      hf.qdim_eq_one hpos, mul_one]
  · have := congrFun hab a
    by_contra hab'
    simp [hab'] at this

/-- The Hopf links of the images of `Z` and `Z ⊗ ψ` with a simple object differ by the sign with
which that object braids with the fermion. -/
theorem hopfLinkScalar_incl_tensor {ψ : B} (hψ : IsFermion ψ)
    (hpos : letI := M.ribbon; HasPositiveDimensions M.carrier) (Z : B) (X : M.carrier) [Simple X] :
    letI := M.ribbon
    (Centralizes X (M.incl.obj ψ) → hopfLinkScalar ℂ (M.incl.obj (Z ⊗ ψ)) X =
      hopfLinkScalar ℂ (M.incl.obj Z) X) ∧
    (¬ Centralizes X (M.incl.obj ψ) → hopfLinkScalar ℂ (M.incl.obj (Z ⊗ ψ)) X =
      -hopfLinkScalar ℂ (M.incl.obj Z) X) := by
  let := M.ribbon
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := hψ.simple
  have hf := M.isFermion_incl_obj hψ (finrank_endomorphism_simple_eq_one ℂ ψ)
  have := hf.simple
  have h := hopfLinkScalar_mul (k := ℂ) X (M.incl.obj Z) (M.incl.obj ψ)
  rw [hopfLinkScalar_congr (Iso.refl X) (Functor.Monoidal.μIso M.incl Z ψ),
    hopfLinkScalar_comm X (M.incl.obj Z), hopfLinkScalar_comm X (M.incl.obj (Z ⊗ ψ))] at h
  refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> apply mul_left_cancel₀ (qdim_simple_ne_zero (k := ℂ) X)
  · rw [← h, hopfLinkScalar_of_centralizes ℂ hc, hf.qdim_eq_one hpos]
    ring
  · rw [← h, (hf.hopfLinkScalar_eq_or X).resolve_left fun e =>
      hc (hf.centralizes_of_hopfLinkScalar_eq hpos X e)]
    ring

end MinimalModularExtension

/-- Tensoring with a self-inverse object commutes with duality of simple classes. -/
theorem dualClass_mk_tensor [Finite (SimpleClass B)] {ψ : B}
    (hψ : IsFermion ψ) (b : SimpleClass B) (σ : SimpleClass B → SimpleClass B)
    (hσ : ∀ c, Nonempty ((σ c).rep ≅ c.rep ⊗ ψ)) :
    GrothendieckRing.dualClass ℂ (σ b) = σ (GrothendieckRing.dualClass ℂ b) := by
  classical
  obtain ⟨e⟩ := hσ b
  obtain ⟨e'⟩ := hσ (GrothendieckRing.dualClass ℂ b)
  obtain ⟨d⟩ := hψ.tensor_self
  set c := GrothendieckRing.dualClass ℂ b
  let i : (σ b).rep ⊗ (σ c).rep ≅ b.rep ⊗ c.rep :=
    (e ⊗ᵢ (e' ≪≫ β_ c.rep ψ)) ≪≫ α_ b.rep ψ (ψ ⊗ c.rep) ≪≫
      whiskerLeftIso b.rep ((α_ ψ ψ c.rep).symm ≪≫ whiskerRightIso d c.rep ≪≫ λ_ c.rep)
  have h := multiplicity_unitClass (k := ℂ) (σ b) (σ c)
  rw [multiplicity_congr ℂ i, multiplicity_unitClass, if_pos rfl] at h
  by_contra hne
  rw [if_neg hne] at h
  exact one_ne_zero h

namespace MinimalModularExtension

/-- Two extensions with positive dimensions of a category with a transparent fermion have odd
simple objects, one in each, whose restricted Hopf link vectors pair to a non-zero number. -/
theorem exists_odd_pairing_ne_zero [Fintype (SimpleClass B)]
    (M M' : MinimalModularExtension B) {ψ : B} (hψ : IsFermion ψ) (hψc : muegerCentre B ψ)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier) :
    letI := M.ribbon; letI := M'.ribbon
    ∃ (x : M'.carrier) (m : M.carrier), Simple x ∧ Simple m ∧
      ¬ M'.incl.essImage x ∧ ¬ M.incl.essImage m ∧
      ∑ b : SimpleClass B, hopfLinkScalar ℂ (M'.incl.obj b.rep) x *
        hopfLinkScalar ℂ (M.incl.obj (GrothendieckRing.dualClass ℂ b).rep) m ≠ 0 := by
  let := M.ribbon
  let := M'.ribbon
  classical
  have : Finite (SimpleClass M'.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := hψ.simple
  have := hψ.isInvertibleObject
  have := fun c : SimpleClass B => this.simple_tensor_right c.rep
  let σ : SimpleClass B → SimpleClass B := fun c => SimpleClass.mk (c.rep ⊗ ψ)
  have hσ : ∀ c, Nonempty ((σ c).rep ≅ c.rep ⊗ ψ) := fun c => SimpleClass.rep_mk _
  have hσσ : Function.Involutive σ := fun c => by
    obtain ⟨e⟩ := hσ c
    obtain ⟨e'⟩ := hψ.nonempty_tensor_tensor_iso c.rep
    conv_rhs => rw [← SimpleClass.mk_rep c]
    exact SimpleClass.mk_eq_mk_iff.2 ⟨(e ⊗ᵢ Iso.refl ψ) ≪≫ e'⟩
  let D := GrothendieckRing.dualClass ℂ (C := B)
  have hD : Function.Involutive D := GrothendieckRing.dualClass_dualClass ℂ
  obtain ⟨x, hx, hxc⟩ := M'.exists_simple_not_centralizes hψ hM'
  let v : SimpleClass B → ℂ := fun b => hopfLinkScalar ℂ (M'.incl.obj (D b).rep) x
  have hv : v ≠ 0 := fun h => qdim_simple_ne_zero (k := ℂ) x <| by
    have := simple_unit ℂ (C := B)
    obtain ⟨e⟩ := SimpleClass.rep_mk (𝟙_ B)
    have h1 := congrFun h (D (SimpleClass.mk (𝟙_ B)))
    simp only [v, hD _, Pi.zero_apply] at h1
    rwa [hopfLinkScalar_congr (M'.incl.mapIso e ≪≫ (Functor.Monoidal.εIso M'.incl).symm)
      (Iso.refl x), hopfLinkScalar_unit_left] at h1
  obtain ⟨m, hm, hne⟩ := M.exists_simple_sum_hopfLinkScalar_ne_zero v hv
  refine ⟨x, m, hx, hm, M'.not_essImage_of_not_centralizes hψc hxc,
    M.not_essImage_of_not_centralizes hψc fun hc => hne ?_, ?_⟩
  · have hodd : ∀ b, v (σ b) * hopfLinkScalar ℂ (M.incl.obj (σ b).rep) m =
        -(v b * hopfLinkScalar ℂ (M.incl.obj b.rep) m) := fun b => by
      obtain ⟨e⟩ := hσ b
      obtain ⟨e'⟩ := hσ (D b)
      simp only [v]
      rw [hopfLinkScalar_congr (M.incl.mapIso e) (Iso.refl m),
        (M.hopfLinkScalar_incl_tensor hψ hM b.rep m).1 hc,
        show D (σ b) = σ (D b) from dualClass_mk_tensor hψ b σ hσ,
        hopfLinkScalar_congr (M'.incl.mapIso e') (Iso.refl x),
        (M'.hopfLinkScalar_incl_tensor hψ hM' (D b).rep x).2 hxc, neg_mul]
    have h := Equiv.sum_comp hσσ.toPerm fun b => v b * hopfLinkScalar ℂ (M.incl.obj b.rep) m
    simp only [Function.Involutive.coe_toPerm, hodd, Finset.sum_neg_distrib] at h
    linear_combination (-1 / 2 : ℂ) * h
  · rw [← Equiv.sum_comp hD.toPerm]
    simpa only [Function.Involutive.coe_toPerm, GrothendieckRing.dualClass_dualClass, v, D]
      using hne

end MinimalModularExtension

end Canon
