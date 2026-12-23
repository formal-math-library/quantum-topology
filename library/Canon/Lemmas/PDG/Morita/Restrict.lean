import Canon.Lemmas.LinearAlgebra.BasisFiber
import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.Derived.ShiftK0
import Canon.Lemmas.PDG.Morita.Retract
import Canon.Lemmas.PDG.Morita.TensorComm
import Canon.Lemmas.PDG.Morita.Unit

/-!
# The underlying p-complex of a Morita trivial module

The frame is a p-complex (`PDG.MatrixFrame.frameMod`) and evaluation identifies the restriction
of a module to the ground ring with the frame tensored with its equivariant maps
(`PDG.MatrixFrame.frameEval`). So a module with compact underlying p-complex is, up to
quasi-isomorphism, a unital generator tensored with a finite-dimensional p-complex
(`PDG.MatrixFrame.Generator.exists_isQuasiIso_of_isCompact_restrict`).
-/

noncomputable section

open CategoryTheory Module TensorProduct Finset

namespace PDG.MatrixFrame

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (D : MatrixFrame A) (hB : Function.Bijective (algebraMap k B.carrier)) (ι : AlgHom B A)
  (M : Mod A)

/-- The frame as a module over the ground ring. -/
def frameMod : Mod B :=
  letI : _root_.Module B.carrier D.U := _root_.Module.compHom _ (Ground.inverse hB).toRingHom
  haveI : IsScalarTower k B.carrier D.U := ⟨fun c b w => by
    change Ground.inverse hB (c • b) • w = c • Ground.inverse hB b • w
    rw [Algebra.smul_def, map_mul, Ground.inverse_algebraMap, mul_smul]⟩
  { carrier := D.U
    grading := fun n => Submodule.span k (D.basis '' (D.deg ⁻¹' {n}))
    d := D.dU
    isInternal := D.basis.isInternal_span_image_fiber D.deg
    smul_mem := fun _ _ _ _ ha hm =>
      Ground.smul_mem hB (fun n => Submodule.span k (D.basis '' (D.deg ⁻¹' {n}))) ha hm
    map_mem := fun n w hw => by
      refine (Submodule.span_le (p := (Submodule.span k _).comap D.dU)).2 ?_ hw
      rintro _ ⟨l, rfl, rfl⟩
      exact D.dU_mem l
    leibniz := fun b w => by
      obtain ⟨c, rfl⟩ := hB.2 b
      rw [Ground.d_eq_zero hB, zero_smul, zero_add, algebraMap_smul, algebraMap_smul, map_smul]
    pow_eq_zero := D.dU_pow }

/-- Evaluation of equivariant maps. -/
def evalMap : D.U ⊗[k] D.maps M →ₗ[k] M.carrier :=
  TensorProduct.lift (LinearMap.flip (D.maps M).subtype)

omit [Fact p.Prime] [CharP k p] in
/-- Its values. -/
@[simp]
theorem evalMap_tmul (w : D.U) (f : D.maps M) : D.evalMap M (w ⊗ₜ[k] f) = f.1 w := rfl

/-- The inverse of evaluation. -/
def evalInv : M.carrier →ₗ[k] D.U ⊗[k] D.maps M :=
  ∑ l, (TensorProduct.mk k D.U (D.maps M) (D.basis l)).comp (D.toMaps M l)

omit [Fact p.Prime] [CharP k p] in
/-- Evaluation has its inverse on one side. -/
theorem evalMap_evalInv (m : M.carrier) : D.evalMap M (D.evalInv M m) = m := by
  have h := PComplex.evalEquiv_apply D.j D.basis ((PComplex.evalEquiv D.j D.basis).symm m)
  rw [LinearEquiv.apply_symm_apply, D.evalEquiv_symm_apply] at h
  simp only [evalInv, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact h.symm

omit [Fact p.Prime] [CharP k p] in
/-- Evaluation has its inverse on the other side. -/
theorem evalInv_evalMap (t : D.U ⊗[k] D.maps M) : D.evalInv M (D.evalMap M t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w f =>
    have h : ∀ l, D.toMaps M l (f.1 w) = D.basis.repr w l • f := by
      intro l
      conv_lhs => rw [← D.basis.sum_repr w, map_sum, map_sum]
      rw [Finset.sum_eq_single l]
      · rw [map_smul, map_smul, D.toMaps_eval]
      · intro i _ hi
        rw [map_smul, map_smul]
        refine (congrArg _ (Subtype.ext (LinearMap.ext fun v => ?_))).trans (smul_zero _)
        rw [toMaps_apply, f.2 _ (D.basis i) |>.symm]
        simp [hi]
      · simp
    simp only [evalMap_tmul, evalInv, LinearMap.sum_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply, h, ← TensorProduct.smul_tmul]
    rw [← sum_tmul, D.basis.sum_repr]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

omit [Fact p.Prime] [CharP k p] in
/-- Evaluation commutes with the differentials. -/
theorem evalMap_d (t : D.U ⊗[k] D.maps M) :
    D.evalMap M ((TensorProduct.map D.dU LinearMap.id + TensorProduct.map LinearMap.id (D.mapsD M) :
      Module.End k (D.U ⊗[k] D.maps M)) t) = M.d (D.evalMap M t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w f => simp [evalMap_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fact p.Prime] [CharP k p] in
/-- Evaluation has degree zero. -/
theorem evalMap_mem {n : ℤ} {t : D.U ⊗[k] D.maps M}
    (ht : t ∈ Submodule.tensorGrading (fun i => Submodule.span k (D.basis '' (D.deg ⁻¹' {i})))
      (D.mapsGrading M) n) :
    D.evalMap M t ∈ M.grading n := by
  refine Submodule.tensorGrading_induction (p := fun t => D.evalMap M t ∈ M.grading n)
    (by rw [map_zero]; exact zero_mem _) (fun i j hij w hw f hf => ?_)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) ht
  change f.1 w ∈ M.grading n
  refine (Submodule.span_le (p := (M.grading n).comap f.1)).2 ?_ hw
  rintro _ ⟨l, rfl, rfl⟩
  exact hij ▸ (D.mem_mapsGrading M).1 hf l

omit [Fact p.Prime] [CharP k p] in
/-- The inverse of evaluation has degree zero. -/
theorem evalInv_mem {n : ℤ} {m : M.carrier} (hm : m ∈ M.grading n) :
    D.evalInv M m ∈ Submodule.tensorGrading (fun i => Submodule.span k (D.basis '' (D.deg ⁻¹' {i})))
      (D.mapsGrading M) n := by
  simp only [evalInv, LinearMap.sum_apply, LinearMap.comp_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [show n = D.deg l + (n - D.deg l) by ring]
  exact Submodule.tmul_mem_tensorGrading (Submodule.subset_span ⟨l, rfl, rfl⟩ :
    D.basis l ∈ Submodule.span k (D.basis '' (D.deg ⁻¹' {D.deg l}))) (D.toMaps_mem M l hm)

variable [Fact (ι.toNonUnitalAlgHom 1 = 1)]

/-- The restriction of a module to the ground ring is the frame tensored with the equivariant
maps. -/
def frameEval :
    (D.frameMod hB).tensorMod (D.mapsMod hB M) ≅
      M.twistedRestrict ι 0 (IsTwist.zero ι) where
  hom :=
    { toLinearMap := Ground.toLinear hB (M := ((D.frameMod hB).tensorMod (D.mapsMod hB M)).carrier)
        (N := (M.twistedRestrict ι 0 (IsTwist.zero ι)).carrier) (D.evalMap M)
      map_mem := fun _ _ ht => D.evalMap_mem M ht
      map_d := fun t => (D.evalMap_d M t).trans
        (LinearMap.congr_fun (Mod.twistD_zero M) (D.evalMap M t)).symm }
  inv :=
    { toLinearMap := Ground.toLinear hB (M := (M.twistedRestrict ι 0 (IsTwist.zero ι)).carrier)
        (N := ((D.frameMod hB).tensorMod (D.mapsMod hB M)).carrier) (D.evalInv M)
      map_mem := fun _ _ hm => D.evalInv_mem M hm
      map_d := fun (m : M.carrier) => by
        let d : Module.End k (D.U ⊗[k] D.maps M) :=
          TensorProduct.map D.dU LinearMap.id + TensorProduct.map LinearMap.id (D.mapsD M)
        change D.evalInv M (M.twistD 0 m) = d (D.evalInv M m)
        rw [Mod.twistD_zero]
        conv_lhs => rw [← D.evalMap_evalInv M m, ← D.evalMap_d M (D.evalInv M m)]
        exact D.evalInv_evalMap M _ }
  hom_inv_id := Mod.hom_ext fun t => D.evalInv_evalMap M t
  inv_hom_id := Mod.hom_ext fun m => D.evalMap_evalInv M m

namespace Generator

variable {D} (G : Generator D)

include hB in
/-- A module whose underlying p-complex is compact receives a quasi-isomorphism from the
generator tensored with a finite-dimensional p-complex. -/
theorem exists_isQuasiIso_of_isCompact_restrict (hG : G.IsUnital)
    (hcard : (Fintype.card D.ι : k) ≠ 0)
    (h : IsCompact.{u} ((restrictDerived ι).obj (toDerived M))) :
    ∃ W : Mod B, FiniteDimensional k W.carrier ∧
      ∃ g : G.P.tensorMod W ⟶ M, IsQuasiIso g := by
  have : FiniteDimensional k (D.frameMod hB).carrier := D.basis.finiteDimensional_of_finite
  have hdim : (finrank k (D.frameMod hB).carrier : k) ≠ 0 := by
    change (finrank k D.U : k) ≠ 0
    rwa [finrank_eq_card_basis D.basis]
  have hV : IsCompact.{u} (toDerived (D.mapsMod hB M)) :=
    Mod.isCompact_of_derivedTensor hB (D.frameMod hB) hdim
      (h.of_iso (Mod.restrictDerivedIso ι M ≪≫ toDerivedIso (D.frameEval hB ι M).symm))
  have := Ground.isEquivalence_derivedQ hB
  have := hasCoproducts_derivedCategory (A := B)
  let E := (derivedQ B).asEquivalence
  have hV' : IsCompact.{u} ((toHomotopy B).obj (D.mapsMod hB M)) :=
    (hV.map E.symm).of_iso (E.unitIso.app ((toHomotopy B).obj (D.mapsMod hB M))).symm
  obtain ⟨W, r, s, hW, hsr, hrs⟩ :=
    Ground.exists_finite_retract hB (Fact.out : p.Prime).pos _ hV'
  have hs : IsQuasiIso s := by
    rw [← (toHomotopy B).map_id, functor_map_eq_iff] at hrs
    refine ⟨Mod.Hom.base r, r.map_mem, r.map_d,
      IsNullHomotopic.zero.congr fun w =>
        (sub_eq_zero.2 (congrArg (fun f : W ⟶ W => f.toLinearMap w) hsr)).symm,
      (IsNullHomotopic.base hrs).congr fun m => rfl⟩
  exact ⟨W, hW, G.P.tensorFunctor.map s ≫ (G.adjunction hB).counit.app M,
    (G.P.isQuasiIso_tensorFunctor hs).comp (G.isQuasiIso_counit hB hG M)⟩

end Generator

end PDG.MatrixFrame
