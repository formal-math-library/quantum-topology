import Canon.Lemmas.Links3.Proofs.QuantumGroup.RMatrixBraiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Path
import Canon.Published3.QuantumGroup.FusionOperator

/-!
# Fusion operators in the proofs and officially

The proofs fuse singular vectors of weight representations of a quantum group: a singular vector of
`L ⊗ U` is the image of a highest weight vector under a morphism.  The official fusion operators
fuse such morphisms between the members of a family of highest weight modules.  The proofs attach a
fusion operator to the target of the composite, the official one belongs to its source, so that the
two differ by the weight of the argument.

## Main definitions and results

* `Published3.Links.FusionOperator.isHighestWeightRep`: the highest weight modules.
* `Published3.Links.FusionOperator.shift`: operators for the targets as operators for the sources.
* `Published3.Links.FusionOperator.isFusion_iff`: the fusion operators of two factors.
* `Published3.Links.FusionOperator.isIteratedFusionOperator_pathMap`: those of several factors.
-/

noncomputable section

open CategoryTheory QuantumGroup Canon.WeightRepresentation Published3.Links.RMatrixBraiding
open scoped TensorProduct

universe u

namespace Published3.Links.FusionOperator

variable {I : Type} {C : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The homomorphisms of modules of the quantum group are the morphisms of weight
representations. -/
theorem isRepHom_iff {V W : Canon.WeightRepresentation C.toOther.weightLattice q}
    {f : V.space →ₗ[k] W.space} :
    Hopf.IsRepHom (action hq V) (action hq W) f ↔ ∃ g : V ⟶ W, g.toLinearMap = f := by
  refine ⟨fun hf => ?_, ?_⟩
  · let := Module.compHom W.space (action hq W).toRingHom
    have : IsScalarTower k (Uq k q (RootDatum.rootLattice C)) W.space :=
      ⟨fun c u v => LinearMap.congr_fun (map_smul (action hq W) c u) v⟩
    refine ⟨⟨f, fun μ v hv => ?_, fun i v => ?_, fun i v => ?_⟩, rfl⟩
    · refine (mem_weightSpace (V := W) hq rfl).1 fun γ => ?_
      exact (LinearMap.congr_fun (hf _) v).symm.trans
        ((congrArg f (action_K hq V γ hv)).trans (map_smul f _ v))
    · have := LinearMap.congr_fun (hf (Uq.E k q (RootDatum.rootLattice C) i)) v
      rwa [LinearMap.comp_apply, LinearMap.comp_apply, action_E, action_E] at this
    · have := LinearMap.congr_fun (hf (Uq.F k q (RootDatum.rootLattice C) i)) v
      rwa [LinearMap.comp_apply, LinearMap.comp_apply, action_F, action_F] at this
  · rintro ⟨g, rfl⟩ a
    exact comp_action hq g a

include hq in
/-- The weight of a singular vector is dominant. -/
theorem isDominant_of_singular {V : Canon.WeightRepresentation C.toOther.weightLattice q}
    {x : I → ℤ} {v : V.space} (hv : v ∈ singular V x) (h0 : v ≠ 0) :
    C.toOther.weightLattice.IsDominant x := by
  have hq' (n : ℕ) (hn : 0 < n) : q ^ n ≠ 1 := hq n hn.ne'
  let := V.toModule hq'
  have := V.isScalarTower hq'
  exact Canon.QuantumGroup.isDominant_of_singular hq' (V := V.space)
    ⟨h0, V.le_weightSpace hq' x (mem_singular.1 hv).1, fun i =>
      (LinearMap.congr_fun (V.actionHom_E hq' i) v).trans ((mem_singular.1 hv).2 i)⟩

/-- The highest weight vector of a simple module, with its functional, is the official one. -/
theorem isHighestWeightRep (hC : C.toOther.IsFiniteType)
    {V : Canon.WeightRepresentation C.toOther.weightLattice q} {l : I → ℤ} {v : V.space}
    {φ : Module.Dual k V.space} (h : IsHighest V l v φ) :
    IsHighestWeightRep (action hq V) v φ where
  exists_apply_eq m := by
    obtain ⟨y, rfl⟩ := h.generated m
    obtain ⟨u, hu⟩ : ∃ u, action hq V u = V.lower y := by
      induction y using Canon.RootDatum.TriangularModel.Pos.induction with
      | algebraMap r => exact ⟨algebraMap k _ r, by simp⟩
      | theta i => exact ⟨Uq.F k q _ i, by rw [action_F, V.lower_theta]⟩
      | mul a b ha hb =>
        obtain ⟨u, hu⟩ := ha
        obtain ⟨w, hw⟩ := hb
        exact ⟨u * w, by rw [map_mul, map_mul, hu, hw]⟩
      | add a b ha hb =>
        obtain ⟨u, hu⟩ := ha
        obtain ⟨w, hw⟩ := hb
        exact ⟨u + w, by rw [map_add, map_add, hu, hw]⟩
    exact ⟨u, by rw [hu]⟩
  E_apply i := by rw [action_E, h.E_eq_zero]
  K_apply μ := ⟨_, action_K hq V μ h.mem⟩
  coeff_self := h.apply_self
  coeff_F i m := by
    have h0 : φ ∘ₗ V.F i = 0 := V.ext_weight fun μ x hx => by
      by_cases hμ : μ - C.toOther.weightLattice.root i = l
      · obtain rfl | h0 := eq_or_ne x 0
        · simp
        · obtain ⟨η, hη, e⟩ := h.weights_below ((Submodule.ne_bot_iff _).2 ⟨x, hx, h0⟩)
          have h1 : η + Finsupp.single i 1 = 0 := hC.rootHom_injective (by
            rw [map_add, map_zero, Canon.RootDatum.rootHom_single, one_smul]
            linear_combination (norm := module) e - hμ)
          have h2 := congrFun (congrArg DFunLike.coe h1) i
          have h3 := hη i
          simp at h2 h3
          omega
      · exact h.apply_of_ne _ hμ _ (V.F_mem i μ x hx)
    rw [action_F]
    exact LinearMap.congr_fun h0 m

/-- A family of operators `J y` gives for every weight `x` the operator that is `J (x - τ)` on the
vectors of weight `τ`. -/
def shift (W : Canon.WeightRepresentation C.toOther.weightLattice q)
    (J : (I → ℤ) → Module.End k W.space) (x : I → ℤ) : Module.End k W.space :=
  W.weightLift fun τ => J (x - τ) ∘ₗ (W.weightSpace τ).subtype

theorem shift_apply {W : Canon.WeightRepresentation C.toOther.weightLattice q}
    (J : (I → ℤ) → Module.End k W.space) (x : I → ℤ) {y : I → ℤ} {w : W.space}
    (hw : w ∈ W.weightSpace (x - y)) : shift W J x w = J y w :=
  (W.weightLift_apply _ hw).trans (by rw [sub_sub_cancel]; rfl)

variable {Λ : Type*} {L : Λ → Canon.WeightRepresentation C.toOther.weightLattice q}
  {wt : Λ → I → ℤ} {v : ∀ a, (L a).space} {φ : ∀ a, Module.Dual k (L a).space}
  (hL : ∀ a, IsHighest (L a) (wt a) (v a) (φ a))
  {U U' : Canon.WeightRepresentation C.toOther.weightLattice q}

include hL in
/-- The leading coefficient of a morphism has the difference of the weights. -/
theorem slice_mem {a b : Λ} (f : L a ⟶ (L b).tensor U) :
    slice U (φ b) (f.toLinearMap (v a)) ∈ U.weightSpace (wt a - wt b) :=
  (hL b).lead_mem (by rw [add_sub_cancel]; exact f.map_mem _ _ (hL a).mem)

include hL in
/-- A morphism without leading coefficient vanishes. -/
theorem eq_zero_of_slice {a b : Λ} (f : L a ⟶ (L b).tensor U)
    (hf : slice U (φ b) (f.toLinearMap (v a)) = 0) : f = 0 := by
  refine (hL a).hom_ext _ f 0 ((hL b).eq_of_lead (fun i => ?_) (fun i => ?_) ?_)
  · exact (f.comm_E i (v a)).symm.trans (by rw [(hL a).E_eq_zero, map_zero])
  · exact map_zero _
  · exact hf.trans (map_zero _).symm

include hL in
/-- The leading coefficient of a composite of two morphisms. -/
theorem slice_eq_of_isFusion {b : Λ} {J : Module.End k (U.space ⊗[k] U'.space)}
    (hJ : IsFusion (L b) U U' (wt b) (φ b) J) {a c : Λ} (f : L a ⟶ (L b).tensor U)
    (g : L c ⟶ (L a).tensor U') :
    (slice U (φ b) ∘ₗ f.toLinearMap).rTensor U'.space (g.toLinearMap (v c)) =
      J (slice U (φ b) (f.toLinearMap (v a)) ⊗ₜ slice U' (φ a) (g.toLinearMap (v c))) := by
  by_cases hU : U.weightSpace (wt a - wt b) = ⊥
  · have h0 : slice U (φ b) (f.toLinearMap (v a)) = 0 := by
      rw [← Submodule.mem_bot k, ← hU]
      exact slice_mem hL f
    rw [h0, TensorProduct.zero_tmul, map_zero, eq_zero_of_slice hL f h0]
    simp
  · refine (hJ (wt a - wt b) (wt c - wt a) (L a) (v a) (φ a) hU ?_ f _ ?_).symm
    · rw [add_sub_cancel]
      exact hL a
    · rw [add_sub_cancel, add_sub_cancel]
      exact map_singular g (mem_singular.2 ⟨(hL c).mem, (hL c).E_eq_zero⟩)

include hL in
/-- **The fusion operators of two factors.**  Let the simple modules `L a` have the highest weights
`wt a`, among them every dominant weight.  Operators `J x` are the fusion operators of the proofs
for the targets `L a`, `x = wt a`, exactly when they give the official ones. -/
theorem isFusion_iff (hC : C.toOther.IsFiniteType)
    (hwt : ∀ x, C.toOther.weightLattice.IsDominant x → ∃ a, wt a = x)
    (J : (I → ℤ) → Module.End k (U.space ⊗[k] U'.space)) :
    (∀ a, IsFusion (L a) U U' (wt a) (φ a) (J (wt a))) ↔
      IsFusionOperator (fun a => action hq (L a)) v φ (action hq U) (action hq U')
        fun a => shift (U.tensor U') J (wt a) := by
  constructor
  · refine fun hJ => ⟨fun a => isHighestWeightRep hq hC (hL a), fun c a b Φ Ψ hΦ hΨ => ?_⟩
    rw [← action_tensor, isRepHom_iff] at hΦ hΨ
    obtain ⟨g, rfl⟩ := hΦ
    obtain ⟨f, rfl⟩ := hΨ
    refine (slice_composite f _).trans ((slice_eq_of_isFusion hL (hJ b) f g).trans ?_)
    refine (shift_apply (W := U.tensor U') J (wt c) (y := wt b) ?_).symm
    rw [← sub_add_sub_cancel' (wt a)]
    exact U.tmul_mem_tensorWeightSpace U' (slice_mem hL f) (slice_mem hL g)
  · intro H b x y L' v' φ' _ h' f s hs
    have hv' : v' ∈ singular L' (wt b + x) := mem_singular.2 ⟨h'.mem, h'.E_eq_zero⟩
    obtain ⟨a, ha⟩ := hwt _ (isDominant_of_singular hq hv' fun e => by
      simpa [e] using h'.apply_self)
    by_cases h0 : s = 0
    · simp [h0]
    obtain ⟨c, hc⟩ := hwt _ (isDominant_of_singular hq hs h0)
    obtain ⟨p, hp⟩ := (hL a).desc L' v' (ha ▸ h'.mem) h'.E_eq_zero
    obtain ⟨r, hr⟩ := h'.desc (L a) (v a) (ha ▸ (hL a).mem) (hL a).E_eq_zero
    have hrp : r ≫ p = 𝟙 L' := h'.hom_ext _ _ _ (by
      rw [comp_toLinearMap, LinearMap.comp_apply, hr, hp]; rfl)
    have hφ : φ a ∘ₗ r.toLinearMap = φ' := by
      refine (h'.eq_smul_apply hC fun z hz w hw => ?_).trans ?_
      · exact (hL a).apply_of_ne z (ha ▸ hz) _ (r.map_mem z w hw)
      · rw [LinearMap.comp_apply, hr, (hL a).apply_self, one_smul]
    have hs' := map_singular (tensorHom r (𝟙 U')) hs
    obtain ⟨g, hg⟩ := (hL c).desc ((L a).tensor U') _ (hc ▸ (mem_singular.1 hs').1)
      (mem_singular.1 hs').2
    have h₁ : slice U (φ b) ((p ≫ f).toLinearMap (v a)) = slice U (φ b) (f.toLinearMap v') := by
      rw [comp_toLinearMap, LinearMap.comp_apply, hp]
    have h₂ : slice U' (φ a) (g.toLinearMap (v c)) = slice U' φ' s := by
      rw [hg, ← hφ]
      exact congrArg (TensorProduct.lid k U'.space) (LinearMap.rTensor_comp_apply ..).symm
    have h₃ : (slice U (φ b) ∘ₗ (p ≫ f).toLinearMap).rTensor U'.space (g.toLinearMap (v c)) =
        (slice U (φ b) ∘ₗ f.toLinearMap).rTensor U'.space s := by
      rw [hg]
      refine (LinearMap.rTensor_comp_apply ..).symm.trans ?_
      rw [LinearMap.comp_assoc, ← comp_toLinearMap, ← Category.assoc, hrp, Category.id_comp]
    have key := H.leadingCoefficient_comp c a b g.toLinearMap (p ≫ f).toLinearMap
      (by rw [← action_tensor, isRepHom_iff]; exact ⟨g, rfl⟩)
      (by rw [← action_tensor, isRepHom_iff]; exact ⟨p ≫ f, rfl⟩)
    rw [← h₁, ← h₂, ← h₃, ← slice_composite (p ≫ f) (g.toLinearMap (v c))]
    refine (shift_apply (W := U.tensor U') J (wt c) (y := wt b) ?_).symm.trans key.symm
    rw [← sub_add_sub_cancel' (wt a)]
    exact U.tmul_mem_tensorWeightSpace U' (slice_mem hL (p ≫ f)) (slice_mem hL g)

variable {Z : Canon.WeightRepresentation C.toOther.weightLattice q}

/-- The official splitting of the last factor of a tensor power is that of the proofs. -/
theorem lastFactorEquiv_eq (V : Type*) [AddCommGroup V] [Module k V] (n : ℕ) :
    Hopf.lastFactorEquiv k V n = Canon.tensorSnoc k V n :=
  LinearEquiv.toLinearMap_injective <| Canon.tensorSnoc_hom_ext fun f w =>
    (Hopf.lastFactorEquiv_tmul f w).trans (Canon.tensorSnoc_tmul f w).symm

/-- The pure tensor of a sequence of vectors splits off its last one. -/
theorem tensorPowerEquiv_symm_tprod (b : ℕ → Z.space) (n : ℕ) :
    (Z.tensorPowerEquiv (n + 1)).symm (PiTensorProduct.tprod k fun i : Fin (n + 1) => b i) =
      (Z.tensorPowerEquiv n).symm (PiTensorProduct.tprod k fun i : Fin n => b i) ⊗ₜ[k] b n := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  change _ = Canon.tensorSnoc k Z.space n
    (Z.tensorPowerEquiv n ((Z.tensorPowerEquiv n).symm _) ⊗ₜ b n)
  rw [LinearEquiv.apply_symm_apply, Canon.tensorSnoc_tmul]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

include hL in
/-- The composite of morphisms along a path of weights and its leading coefficient. -/
theorem exists_hom_pathComposite {n : ℕ} {p : ℕ → Λ}
    {J : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space)}
    (hJ : ∀ m < n, IsFusion (L (p 0)) (Z.tensorPower m) Z (wt (p 0)) (φ (p 0)) (J m))
    {Φ : ∀ i, (L (p (i + 1))).space →ₗ[k] (L (p i)).space ⊗[k] Z.space}
    (hΦ : ∀ i < n, ∃ g : L (p (i + 1)) ⟶ (L (p i)).tensor Z, g.toLinearMap = Φ i) :
    ∀ m ≤ n, ∃ g : L (p m) ⟶ (L (p 0)).tensor (Z.tensorPower m),
      pathComposite (M := fun a => (L a).space) Φ m =
          (Z.tensorPowerEquiv m).toLinearMap.lTensor (L (p 0)).space ∘ₗ g.toLinearMap ∧
        slice (Z.tensorPower m) (φ (p 0)) (g.toLinearMap (v (p m))) =
          pathMap J m ((Z.tensorPowerEquiv m).symm (PiTensorProduct.tprod k fun i : Fin m =>
            slice Z (φ (p i)) (Φ i (v (p (i + 1))))))
  | 0, _ => by
    refine ⟨(rightUnitor (L (p 0))).inv, LinearMap.ext fun x => ?_, ?_⟩
    · change x ⊗ₜ PiTensorProduct.tprod k Fin.elim0 =
        x ⊗ₜ[k] (PiTensorProduct.isEmptyEquiv (Fin 0)).symm (1 : k)
      congr 1
      exact (LinearEquiv.eq_symm_apply _).2 (PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) _)
    · refine (slice_tmul (U := unit _ q) (φ (p 0)) (v (p 0)) (1 : k)).trans ?_
      rw [(hL (p 0)).apply_self]
      exact (one_smul k (1 : k)).trans (PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) _).symm
  | m + 1, hm => by
    obtain ⟨g, hg, hs⟩ := exists_hom_pathComposite hJ hΦ m (by omega)
    obtain ⟨h, hh⟩ := hΦ m (by omega)
    refine ⟨h ≫ tensorHom g (𝟙 Z) ≫ (associator _ _ Z).hom, ?_, ?_⟩
    · rw [pathComposite, hg, ← hh, LinearMap.rTensor_comp, lastFactorEquiv_eq]
      have key : (Canon.tensorSnoc k Z.space m).toLinearMap.lTensor (L (p 0)).space ∘ₗ
          (TensorProduct.assoc k (L (p 0)).space (⨂[k]^m Z.space) Z.space).toLinearMap ∘ₗ
            ((Z.tensorPowerEquiv m).toLinearMap.lTensor (L (p 0)).space).rTensor Z.space =
          (Z.tensorPowerEquiv (m + 1)).toLinearMap.lTensor (L (p 0)).space ∘ₗ
            (TensorProduct.assoc k (L (p 0)).space (Z.tensorPower m).space Z.space).toLinearMap :=
        TensorProduct.ext_threefold fun _ _ _ => rfl
      exact congrArg (fun f => f ∘ₗ g.toLinearMap.rTensor Z.space ∘ₗ h.toLinearMap) key
    · rw [comp_toLinearMap, LinearMap.comp_apply]
      refine (slice_composite g _).trans ((slice_eq_of_isFusion hL (hJ m (by omega)) g h).trans ?_)
      rw [hs, hh]
      exact congrArg (pathMap J (m + 1)) (tensorPowerEquiv_symm_tprod
        (fun i => slice Z (φ (p i)) (Φ i (v (p (i + 1))))) m).symm

/-- The pure tensor of vectors whose weights are the steps of a path. -/
theorem tensorPowerEquiv_symm_tprod_mem {b : ℕ → Z.space} {x : ℕ → I → ℤ} {n : ℕ}
    (hb : ∀ i < n, b i ∈ Z.weightSpace (x (i + 1) - x i)) :
    (Z.tensorPowerEquiv n).symm (PiTensorProduct.tprod k fun i : Fin n => b i) ∈
      (Z.tensorPower n).weightSpace (x n - x 0) := by
  induction n with
  | zero =>
    rw [sub_self]
    exact mem_unit_weightSpace_zero _ q _
  | succ n ih =>
    rw [tensorPowerEquiv_symm_tprod, ← sub_add_sub_cancel' (x n)]
    exact (Z.tensorPower n).tmul_mem_tensorWeightSpace Z (ih fun i hi => hb i (by omega))
      (hb n (by omega))

include hL in
/-- **The fusion operators of several factors.**  The iterated fusion of the proofs, made for the
targets `L a`, gives the official iterated fusion operators. -/
theorem isIteratedFusionOperator_pathMap (hC : C.toOther.IsFiniteType) {n : ℕ}
    {J : (I → ℤ) → ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space)}
    (hJ : ∀ a, ∀ m < n, IsFusion (L a) (Z.tensorPower m) Z (wt a) (φ a) (J (wt a) m)) :
    IsIteratedFusionOperator (fun a => action hq (L a)) v φ (action hq Z) n fun a =>
      (Z.tensorPowerEquiv n).conj (shift (Z.tensorPower n) (fun x => pathMap (J x) n) (wt a)) := by
  refine ⟨fun a => isHighestWeightRep hq hC (hL a), fun p Φ hΦ => ?_⟩
  have hΦ' (i : ℕ) (hi : i < n) :
      ∃ g : L (p (i + 1)) ⟶ (L (p i)).tensor Z, g.toLinearMap = Φ i := by
    rw [← isRepHom_iff hq, action_tensor]
    exact hΦ i hi
  obtain ⟨g, hg, hs⟩ := exists_hom_pathComposite hL (hJ (p 0)) hΦ' n le_rfl
  have hlid : (TensorProduct.lid k (⨂[k]^n Z.space)).toLinearMap ∘ₗ
      (φ (p 0)).rTensor (⨂[k]^n Z.space) ∘ₗ
        (Z.tensorPowerEquiv n).toLinearMap.lTensor (L (p 0)).space =
      (Z.tensorPowerEquiv n).toLinearMap ∘ₗ slice (Z.tensorPower n) (φ (p 0)) :=
    TensorProduct.ext' fun a b => by simp
  rw [hg]
  refine (LinearMap.congr_fun hlid _).trans (congrArg (Z.tensorPowerEquiv n) (hs.trans ?_))
  refine (shift_apply (fun x => pathMap (J x) n) (wt (p n)) (tensorPowerEquiv_symm_tprod_mem
    (b := fun i => slice Z (φ (p i)) (Φ i (v (p (i + 1))))) (x := fun i => wt (p i))
      fun i hi => ?_)).symm
  obtain ⟨h, hh⟩ := hΦ' i hi
  rw [← hh]
  exact slice_mem hL h

end Published3.Links.FusionOperator
