import Canon.Algebra.PDG.Tensor
import Canon.Lemmas.NilHecke.BlockStaircase
import Canon.Lemmas.PDG.Morita.Unit

/-!
# Tensor products of frames and generators

Two frames give a frame of the tensor product of the algebras (`PDG.MatrixFrame.tensor`), whose
equivariant maps into an external product are the tensor product of those into the factors
(`PDG.MatrixFrame.tensorMaps`, with inverse `PDG.MatrixFrame.tensorMapsInv`). Generators give the
external product as a generator (`PDG.MatrixFrame.Generator.tensor`), unital if both are
(`PDG.MatrixFrame.Generator.IsUnital.tensor`).
-/

noncomputable section

open Module TensorProduct Finset

namespace PDG.MatrixFrame

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A A' : Alg k p δ}
  (D : MatrixFrame A) (D' : MatrixFrame A')

omit [Fact p.Prime] [CharP k p] in
/-- The rank one map at a pair of basis vectors is the tensor product of those of the factors. -/
theorem smulRight_tensorProduct (l : D.ι) (l' : D'.ι) (w : D.U) (w' : D'.U) :
    ((D.basis.tensorProduct D'.basis).coord (l, l')).smulRight (w ⊗ₜ[k] w') =
      TensorProduct.map ((D.basis.coord l).smulRight w) ((D'.basis.coord l').smulRight w') :=
  TensorProduct.ext' fun v v' => by
    simp [Basis.tensorProduct_repr_tmul_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul, mul_comm]

omit [Fact p.Prime] [CharP k p] in
/-- The endomorphisms of the spaces of two frames map to the tensor product of the algebras. -/
theorem exists_tensorJ :
    ∃ Ψ : Module.End k (D.U ⊗[k] D'.U) →ₐ[k] A.carrier ⊗[k] A'.carrier,
      (∀ φ ψ, Ψ (TensorProduct.map φ ψ) = D.j φ ⊗ₜ D'.j ψ) ∧
      ∀ χ, (TensorProduct.map A.d LinearMap.id + TensorProduct.map LinearMap.id A'.d :
          Module.End k (A.carrier ⊗[k] A'.carrier)) (Ψ χ) =
        Ψ ((TensorProduct.map D.dU LinearMap.id + TensorProduct.map LinearMap.id D'.dU :
            Module.End k (D.U ⊗[k] D'.U)) * χ -
          χ * (TensorProduct.map D.dU LinearMap.id + TensorProduct.map LinearMap.id D'.dU :
            Module.End k (D.U ⊗[k] D'.U))) := by
  have := Module.Finite.of_basis D.basis
  have := Module.Finite.of_basis D'.basis
  obtain ⟨Ψ, h, h'⟩ := PComplex.exists_endTensor_algHom D.j D'.j
  exact ⟨Ψ, h, h' _ _ _ _ D.j_d D'.j_d⟩

/-- The tensor product of two frames. -/
def tensor : MatrixFrame (Alg.tensor A A') where
  U := D.U ⊗[k] D'.U
  ι := D.ι × D'.ι
  basis := D.basis.tensorProduct D'.basis
  deg l := D.deg l.1 + D'.deg l.2
  dU := TensorProduct.map D.dU LinearMap.id + TensorProduct.map LinearMap.id D'.dU
  dU_mem := fun ⟨l, l'⟩ => by
    rw [Basis.tensorProduct_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul]
    refine add_mem ?_ ?_
    · refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span k _).comap
        ((TensorProduct.mk k D.U D'.U).flip (D'.basis l'))) (D.dU_mem l)
      rintro _ ⟨i, hi, rfl⟩
      refine Submodule.subset_span ⟨(i, l'), ?_, Basis.tensorProduct_apply _ _ _ _⟩
      change D.deg i = D.deg l + δ at hi
      change D.deg i + D'.deg l' = D.deg l + D'.deg l' + δ
      omega
    · refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span k _).comap
        (TensorProduct.mk k D.U D'.U (D.basis l))) (D'.dU_mem l')
      rintro _ ⟨i, hi, rfl⟩
      refine Submodule.subset_span ⟨(l, i), ?_, Basis.tensorProduct_apply _ _ _ _⟩
      change D'.deg i = D'.deg l' + δ at hi
      change D.deg l + D'.deg i = D.deg l + D'.deg l' + δ
      omega
  dU_pow := PComplex.tensorDerivation_pow Fact.out (CharP.cast_eq_zero k p) D.dU_pow D'.dU_pow
  j := (exists_tensorJ D D').choose
  j_mem := fun ⟨i, i'⟩ ⟨l, l'⟩ => by
    rw [Basis.tensorProduct_apply, smulRight_tensorProduct]
    have h := Submodule.tmul_mem_tensorGrading (D.j_mem i l) (D'.j_mem i' l')
    rw [← (exists_tensorJ D D').choose_spec.1, ← add_sub_add_comm] at h
    exact h
  j_d := (exists_tensorJ D D').choose_spec.2

/-- The map of a tensor product of endomorphisms. -/
theorem tensor_j_map (φ : Module.End k D.U) (ψ : Module.End k D'.U) :
    (D.tensor D').j (TensorProduct.map φ ψ) = D.j φ ⊗ₜ D'.j ψ :=
  (exists_tensorJ D D').choose_spec.1 φ ψ

/-- The rank of a tensor product of frames is the product of the ranks. -/
theorem card_tensor : Fintype.card (D.tensor D').ι = Fintype.card D.ι * Fintype.card D'.ι :=
  Fintype.card_prod D.ι D'.ι

section Maps

variable (M : Mod A) (M' : Mod A')

/-- The tensor product of equivariant maps is equivariant. -/
theorem map_equivariant (f : D.maps M) (g : D'.maps M') (e : Module.End k (D.U ⊗[k] D'.U))
    (w : D.U ⊗[k] D'.U) :
    TensorProduct.map f.1 g.1 (e w) =
      Mod.boxAction M M' ((D.tensor D').j e) (TensorProduct.map f.1 g.1 w) := by
  have := Module.Finite.of_basis D.basis
  have := Module.Finite.of_basis D'.basis
  obtain ⟨t, rfl⟩ := (homTensorHomEquiv k D.U D'.U D.U D'.U).surjective e
  rw [homTensorHomEquiv_apply]
  induction t using TensorProduct.induction_on with
  | zero =>
    refine ((congrArg (TensorProduct.map f.1 g.1) (LinearMap.zero_apply w)).trans
      (map_zero _)).trans ?_
    exact (LinearMap.congr_fun ((congrArg (Mod.boxAction M M') (map_zero (D.tensor D').j)).trans
      (map_zero _)) _).symm
  | tmul φ ψ =>
    rw [homTensorHomMap_apply]
    refine Eq.trans ?_ (LinearMap.congr_fun (congrArg (Mod.boxAction M M')
      (D.tensor_j_map D' φ ψ)) _).symm
    exact LinearMap.congr_fun (TensorProduct.ext' fun v v' => by
      simp [Mod.boxAction_tmul, show ∀ e w, f.1 (e w) = D.j e • f.1 w from f.2,
        show ∀ e w, g.1 (e w) = D'.j e • g.1 w from g.2] :
      (TensorProduct.map f.1 g.1).comp (TensorProduct.map φ ψ) =
        (Mod.boxAction M M' (D.j φ ⊗ₜ D'.j ψ)).comp (TensorProduct.map f.1 g.1)) w
  | add s t hs ht =>
    refine ((congrArg (TensorProduct.map f.1 g.1) (LinearMap.congr_fun (map_add _ s t) w)).trans
      (map_add _ _ _)).trans ((congrArg₂ (· + ·) hs ht).trans ?_)
    exact (LinearMap.congr_fun ((congrArg (Mod.boxAction M M')
      ((congrArg (D.tensor D').j (map_add _ s t)).trans (map_add _ _ _))).trans
        (map_add _ _ _)) _).symm

/-- Equivariant maps into the factors give one into the external product. -/
def tensorMaps : D.maps M ⊗[k] D'.maps M' →ₗ[k] (D.tensor D').maps (Mod.box M M') :=
  ((homTensorHomMap (RingHom.id k) D.U D'.U M.carrier M'.carrier).comp
    (TensorProduct.map (D.maps M).subtype (D'.maps M').subtype)).codRestrict
      ((D.tensor D').maps (Mod.box M M')) fun x => by
    induction x using TensorProduct.induction_on with
    | zero =>
      exact (congrArg (· ∈ (D.tensor D').maps (Mod.box M M')) (map_zero _)).mpr (zero_mem _)
    | tmul f g => exact fun e w => D.map_equivariant D' M M' f g e w
    | add x y hx hy =>
      exact (congrArg (· ∈ (D.tensor D').maps (Mod.box M M')) (map_add _ x y)).mpr (add_mem hx hy)

/-- Taking the value at a pair of indices splits `tensorMaps`. -/
def tensorMapsInv (l : D.ι) (l' : D'.ι) :
    (D.tensor D').maps (Mod.box M M') →ₗ[k] D.maps M ⊗[k] D'.maps M' where
  toFun g := TensorProduct.map (D.toMaps M l) (D'.toMaps M' l') (g.1 (D.basis l ⊗ₜ[k] D'.basis l'))
  map_add' _ _ := map_add (TensorProduct.map (D.toMaps M l) (D'.toMaps M' l')) _ _
  map_smul' c _ := map_smul (TensorProduct.map (D.toMaps M l) (D'.toMaps M' l')) c _

/-- The splitting is inverse on one side. -/
theorem tensorMapsInv_tensorMaps (l : D.ι) (l' : D'.ι) (x : D.maps M ⊗[k] D'.maps M') :
    D.tensorMapsInv D' M M' l l' (D.tensorMaps D' M M' x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    change TensorProduct.map (D.toMaps M l) (D'.toMaps M' l')
      ((TensorProduct.map f.1 g.1) (D.basis l ⊗ₜ[k] D'.basis l')) = _
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, D.toMaps_eval, D'.toMaps_eval]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The splitting is inverse on the other side. -/
theorem tensorMaps_tensorMapsInv (l : D.ι) (l' : D'.ι) (g : (D.tensor D').maps (Mod.box M M')) :
    D.tensorMaps D' M M' (D.tensorMapsInv D' M M' l l' g) = g := by
  have key : (D.tensorMaps D' M M').comp (TensorProduct.map (D.toMaps M l) (D'.toMaps M' l')) =
      (D.tensor D').toMaps (Mod.box M M') ((l, l') : D.ι × D'.ι) :=
    TensorProduct.ext' fun m m' => Subtype.ext <| TensorProduct.ext' fun w w' => by
      refine Eq.trans ?_ ((LinearMap.congr_fun (congrArg (Mod.boxAction M M')
        ((congrArg (D.tensor D').j (D.smulRight_tensorProduct D' l l' w w')).trans
          (D.tensor_j_map D' _ _))) (m ⊗ₜ[k] m')).symm)
      rfl
  refine (LinearMap.congr_fun key _).trans ?_
  refine Eq.trans ?_ ((D.tensor D').toMaps_eval ((l, l') : D.ι × D'.ι) g)
  exact congrArg (fun v => (D.tensor D').toMaps (Mod.box M M') ((l, l') : D.ι × D'.ι) (g.1 v))
    (Basis.tensorProduct_apply D.basis D'.basis l l').symm

/-- `tensorMaps` has degree zero. -/
theorem tensorMaps_mem {n : ℤ} {x : D.maps M ⊗[k] D'.maps M'}
    (hx : x ∈ Submodule.tensorGrading (D.mapsGrading M) (D'.mapsGrading M') n) :
    D.tensorMaps D' M M' x ∈ (D.tensor D').mapsGrading (Mod.box M M') n := by
  refine Submodule.tensorGrading_induction
    (p := fun x => D.tensorMaps D' M M' x ∈ (D.tensor D').mapsGrading (Mod.box M M') n)
    (by simp) (fun i j hij f hf g hg => ((D.tensor D').mem_mapsGrading _).2 fun ⟨a, a'⟩ => ?_)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hx
  change TensorProduct.map f.1 g.1 ((D.basis.tensorProduct D'.basis) (a, a')) ∈
    Submodule.tensorGrading M.grading M'.grading (D.deg a + D'.deg a' + n)
  rw [Basis.tensorProduct_apply, TensorProduct.map_tmul, ← hij, add_add_add_comm]
  exact Submodule.tmul_mem_tensorGrading ((D.mem_mapsGrading M).1 hf a)
    ((D'.mem_mapsGrading M').1 hg a')

/-- The splitting has degree zero. -/
theorem tensorMapsInv_mem (l : D.ι) (l' : D'.ι) {n : ℤ}
    {g : (D.tensor D').maps (Mod.box M M')}
    (hg : g ∈ (D.tensor D').mapsGrading (Mod.box M M') n) :
    D.tensorMapsInv D' M M' l l' g ∈
      Submodule.tensorGrading (D.mapsGrading M) (D'.mapsGrading M') n := by
  have h := ((D.tensor D').mem_mapsGrading _).1 hg ((l, l') : D.ι × D'.ι)
  change g.1 ((D.basis.tensorProduct D'.basis) (l, l')) ∈
    Submodule.tensorGrading M.grading M'.grading (D.deg l + D'.deg l' + n) at h
  rw [Basis.tensorProduct_apply] at h
  refine Submodule.tensorGrading_induction
    (p := fun x => TensorProduct.map (D.toMaps M l) (D'.toMaps M' l') x ∈
      Submodule.tensorGrading (D.mapsGrading M) (D'.mapsGrading M') n)
    (by simp) (fun i j hij x hx y hy => ?_)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) h
  rw [TensorProduct.map_tmul, show n = (i - D.deg l) + (j - D'.deg l') by omega]
  exact Submodule.tmul_mem_tensorGrading (D.toMaps_mem M l hx) (D'.toMaps_mem M' l' hy)

/-- The differential of the tensor product of the equivariant maps. -/
def tensorMapsD : Module.End k (D.maps M ⊗[k] D'.maps M') :=
  LinearMap.rTensor (D'.maps M') (D.mapsD M) + LinearMap.lTensor (D.maps M) (D'.mapsD M')

/-- `tensorMaps` commutes with the powers of the differentials. -/
theorem tensorMaps_d (i : ℕ) (x : D.maps M ⊗[k] D'.maps M') :
    D.tensorMaps D' M M' ((D.tensorMapsD D' M M' ^ i) x) =
      ((D.tensor D').mapsD (Mod.box M M') ^ i) (D.tensorMaps D' M M' x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    refine congrArg _ ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      refine Subtype.ext (TensorProduct.ext' fun w w' => ?_)
      rw [tensorMapsD, LinearMap.add_apply, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      change (M.d (f.1 w) - f.1 (D.dU w)) ⊗ₜ[k] g.1 w' +
          f.1 w ⊗ₜ[k] (M'.d (g.1 w') - g.1 (D'.dU w')) =
        (TensorProduct.map M.d LinearMap.id + TensorProduct.map LinearMap.id M'.d :
            Module.End k (M.carrier ⊗[k] M'.carrier)) (f.1 w ⊗ₜ[k] g.1 w') -
          TensorProduct.map f.1 g.1 ((TensorProduct.map D.dU LinearMap.id +
            TensorProduct.map LinearMap.id D'.dU : Module.End k (D.U ⊗[k] D'.U)) (w ⊗ₜ[k] w'))
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    | add x y hx hy => simp only [map_add, hx, hy]

end Maps

namespace Generator

variable {D D'} (G : Generator D) (G' : Generator D')

/-- The external product of two generators is a generator of the tensor product of the frames. -/
def tensor : Generator (D.tensor D') where
  P := Mod.box G.P G'.P
  u := TensorProduct.map G.u G'.u
  u_mem := fun ⟨l, l'⟩ => by
    change TensorProduct.map G.u G'.u ((D.basis.tensorProduct D'.basis) (l, l')) ∈
      Submodule.tensorGrading G.P.grading G'.P.grading (D.deg l + D'.deg l')
    rw [Basis.tensorProduct_apply, TensorProduct.map_tmul]
    exact Submodule.tmul_mem_tensorGrading (G.u_mem l) (G'.u_mem l')
  u_d := fun w => LinearMap.congr_fun
    (TensorProduct.ext' fun v v' => by simp [G.u_d, G'.u_d] :
      (TensorProduct.map G.P.d LinearMap.id + TensorProduct.map LinearMap.id G'.P.d :
          Module.End k (G.P.carrier ⊗[k] G'.P.carrier)).comp (TensorProduct.map G.u G'.u) =
        (TensorProduct.map G.u G'.u).comp (TensorProduct.map D.dU LinearMap.id +
          TensorProduct.map LinearMap.id D'.dU)) w
  i₀ := (G.i₀, G'.i₀)
  C := Submodule.span k (Set.image2 (fun c c' => c ⊗ₜ[k] c') G.C G'.C)
  units := G.units.tensor G'.units (D.tensor_j_map D')

/-- The external product of unital generators is unital. -/
theorem IsUnital.tensor {G : Generator D} {G' : Generator D'} (hG : G.IsUnital)
    (hG' : G'.IsUnital) : (G.tensor G').IsUnital := by
  obtain ⟨ε, hε, hεd, hε1, h, hh, hS⟩ := hG
  obtain ⟨ε', hε', hεd', hε1', h', hh', hS'⟩ := hG'
  have hp : p.Prime := Fact.out
  have hpk : (p : k) = 0 := CharP.cast_eq_zero k p
  let Θ := D.tensorMaps D' G.P G'.P
  let Λ := D.tensorMapsInv D' G.P G'.P G.i₀ G'.i₀
  let T := D.tensorMapsD D' G.P G'.P
  let η : D.maps G.P ⊗[k] D'.maps G'.P →ₗ[k] k :=
    (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map ε ε')
  let e : Module.End k (D'.maps G'.P) := ε'.smulRight G'.uMap
  have hu : G'.uMap ∈ D'.mapsGrading G'.P 0 :=
    (D'.mem_mapsGrading _).2 fun l => (add_zero (D'.deg l)).symm ▸ G'.u_mem l
  have hdu : D'.mapsD G'.P G'.uMap = 0 := Subtype.ext <| LinearMap.ext fun w => by
    simp [coe_mapsD, uMap, G'.u_d]
  have he : ∀ i, ∀ g ∈ D'.mapsGrading G'.P i, e g ∈ D'.mapsGrading G'.P i := fun i g hg => by
    rcases eq_or_ne i 0 with rfl | hi
    · exact Submodule.smul_mem _ _ hu
    · simp [e, hε' i hi g hg]
  have hcomm : Commute T (e.lTensor (D.maps G.P)) :=
    TensorProduct.ext' fun f g => by
      simp [T, tensorMapsD, e, hεd', hdu, TensorProduct.tmul_smul]
  let H : Module.End k (D.maps G.P ⊗[k] D'.maps G'.P) :=
    (e.lTensor (D.maps G.P)).comp (h.rTensor (D'.maps G'.P)) + h'.lTensor (D.maps G.P)
  have hH : ∀ x, η x • (G.uMap ⊗ₜ[k] G'.uMap) - x =
      (∑ i ∈ range p, (T ^ (p - 1 - i)).comp (H.comp (T ^ i))) x := by
    have e₁ : ε.smulRight G.uMap - LinearMap.id =
        ∑ i ∈ range p, (D.mapsD G.P ^ (p - 1 - i)).comp (h.comp (D.mapsD G.P ^ i)) :=
      LinearMap.ext hS
    have e₂ : e - LinearMap.id =
        ∑ i ∈ range p, (D'.mapsD G'.P ^ (p - 1 - i)).comp (h'.comp (D'.mapsD G'.P ^ i)) :=
      LinearMap.ext hS'
    refine fun x => Eq.trans ?_ (LinearMap.congr_fun (show
      (e.lTensor (D.maps G.P)).comp ((ε.smulRight G.uMap - LinearMap.id).rTensor (D'.maps G'.P)) +
          (e - LinearMap.id).lTensor (D.maps G.P) =
        ∑ i ∈ range p, (T ^ (p - 1 - i)).comp (H.comp (T ^ i)) by
      rw [e₁, e₂, PComplex.sum_homotopy_tensor_right _ _ (D'.mapsD G'.P) hp hpk,
        PComplex.sum_homotopy_tensor_left _ _ (D.mapsD G.P) hp hpk]
      rw [← Module.End.mul_eq_comp, Finset.mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [H, LinearMap.add_comp, LinearMap.comp_add]
      refine congrArg₂ (· + ·) ?_ rfl
      change e.lTensor _ * (T ^ (p - 1 - i) * (h.rTensor _ * T ^ i)) =
        T ^ (p - 1 - i) * (e.lTensor _ * h.rTensor _ * T ^ i)
      rw [← mul_assoc, ← (hcomm.pow_left _).eq]
      simp only [mul_assoc]) x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      simp only [η, e, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        TensorProduct.lid_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.id_apply, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
        smul_eq_mul, map_sub, map_smul]
      module
    | add x y hx hy =>
      simp only [map_add, add_smul] at hx hy ⊢
      rw [← hx, ← hy]
      abel
  refine ⟨η.comp Λ, fun n hn g hg => ?_, fun g => ?_, ?_, Θ.comp (H.comp Λ), fun i g hg => ?_,
    fun g => ?_⟩
  · refine Submodule.tensorGrading_induction (p := fun x => η x = 0) (map_zero η)
      (fun i j hij f hf g hg => ?_) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c x hx => by rw [map_smul, hx, smul_zero]) (D.tensorMapsInv_mem D' _ _ _ _ hg)
    rcases eq_or_ne i 0 with rfl | hi
    · simp [η, hε' j (by omega) g hg]
    · simp [η, hε i hi f hf]
  · have := D.tensorMaps_d D' G.P G'.P 1 (Λ g)
    rw [pow_one, pow_one] at this
    refine (congrArg (fun y => η (Λ y)) (this.trans (congrArg _
      (D.tensorMaps_tensorMapsInv D' G.P G'.P G.i₀ G'.i₀ g))).symm).trans ?_
    refine (congrArg η (tensorMapsInv_tensorMaps ..)).trans ?_
    generalize Λ g = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [η, tensorMapsD, hεd, hεd']
    | add x y hx hy => simp [map_add, hx, hy]
  · refine (congrArg (fun y => η (Λ y)) (show (G.tensor G').uMap =
      D.tensorMaps D' G.P G'.P (G.uMap ⊗ₜ[k] G'.uMap) from rfl)).trans ?_
    refine (congrArg η (tensorMapsInv_tensorMaps ..)).trans ?_
    simp [η, hε1, hε1']
  · refine D.tensorMaps_mem D' _ _ ?_
    refine Submodule.tensorGrading_induction (p := fun x => H x ∈
        Submodule.tensorGrading (D.mapsGrading G.P) (D'.mapsGrading G'.P)
          (i - ((p : ℤ) - 1) * δ))
      (by simp) (fun a b hab f hf g hg => ?_)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx)
      (D.tensorMapsInv_mem D' _ _ _ _ hg)
    simp only [H, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul]
    refine add_mem ?_ ?_
    · rw [← hab, add_sub_right_comm]
      exact Submodule.tmul_mem_tensorGrading (hh a f hf) (he b g hg)
    · rw [← hab, add_sub_assoc]
      exact Submodule.tmul_mem_tensorGrading hf (hh' b g hg)
  · change η (Λ g) • (G.tensor G').uMap - g = _
    have hT : ∀ (i : ℕ) g, Λ (((D.tensor D').mapsD (Mod.box G.P G'.P) ^ i) g) = (T ^ i) (Λ g) :=
      fun i g => by
        conv_lhs => rw [← D.tensorMaps_tensorMapsInv D' G.P G'.P G.i₀ G'.i₀ g, ← tensorMaps_d]
        exact tensorMapsInv_tensorMaps ..
    refine Eq.trans ?_ (((congrArg Θ (hH (Λ g))).trans
      ((congrArg Θ (LinearMap.sum_apply _ _ _)).trans (map_sum Θ _ _))).trans
      ((sum_congr rfl fun i _ => ?_).trans (LinearMap.sum_apply _ _ _).symm))
    · rw [map_sub, map_smul]
      exact congrArg₂ (· - ·) rfl (D.tensorMaps_tensorMapsInv D' _ _ _ _ g).symm
    · exact (D.tensorMaps_d D' _ _ _ _).trans (congrArg
        (fun y => ((D.tensor D').mapsD (Mod.box G.P G'.P) ^ (p - 1 - i)) (Θ (H y))) (hT i g).symm)

end Generator

end PDG.MatrixFrame
