import Canon.Lemmas.PDG.Derived.Triangle
import Canon.Lemmas.PDG.Morita.Derived

/-!
# Tensor products of cones

Tensoring commutes with cones (`PDG.Mod.tensorConeIso`), so the derived tensor functor takes exact
triples to exact triples (`PDG.exists_isExactTriple_derivedTensor`).
-/

noncomputable section

open CategoryTheory TensorProduct

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ} [Fact p.Prime] [CharP k p]

namespace Mod

variable (P : Mod A) {V W : Mod B} (f : V ⟶ W)

/-- The components of a vector of the tensor product with a cone. -/
def tensorConeOut : P.carrier ⊗[k] (W.carrier × (Fin (p - 1) → V.carrier)) →ₗ[A.carrier]
    (P.carrier ⊗[k] W.carrier) × (Fin (p - 1) → P.carrier ⊗[k] V.carrier) :=
  (AlgebraTensorModule.map LinearMap.id (LinearMap.fst k _ _)).prod
    (LinearMap.pi fun i =>
      AlgebraTensorModule.map LinearMap.id ((LinearMap.proj i).comp (LinearMap.snd k _ _)))

/-- The vector of the tensor product with a cone that has given components. -/
def tensorConeIn : (P.carrier ⊗[k] W.carrier) × (Fin (p - 1) → P.carrier ⊗[k] V.carrier)
    →ₗ[A.carrier] P.carrier ⊗[k] (W.carrier × (Fin (p - 1) → V.carrier)) :=
  (AlgebraTensorModule.map LinearMap.id (LinearMap.inl k _ _)).coprod
    (∑ i, (AlgebraTensorModule.map LinearMap.id
      ((LinearMap.inr k W.carrier (Fin (p - 1) → V.carrier)).comp
        (LinearMap.single k (fun _ => V.carrier) i))).comp (LinearMap.proj i))

omit [Fact p.Prime] [CharP k p] in
/-- The components of a pure tensor. -/
theorem tensorConeOut_tmul (x : P.carrier) (y : W.carrier × (Fin (p - 1) → V.carrier)) :
    P.tensorConeOut (x ⊗ₜ[k] y) = (x ⊗ₜ[k] y.1, fun i => x ⊗ₜ[k] y.2 i) := rfl

omit [Fact p.Prime] [CharP k p] in
/-- Taking components is inverted by assembling them. -/
theorem tensorConeIn_out (t : P.carrier ⊗[k] (W.carrier × (Fin (p - 1) → V.carrier))) :
    P.tensorConeIn (P.tensorConeOut t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [tensorConeOut_tmul, tensorConeIn, LinearMap.coprod_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, AlgebraTensorModule.map_tmul, LinearMap.id_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.coe_single]
    rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_add]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.univ_sum_single]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fact p.Prime] [CharP k p] in
/-- Assembling components is inverted by taking them. -/
theorem tensorConeOut_in
    (s : (P.carrier ⊗[k] W.carrier) × (Fin (p - 1) → P.carrier ⊗[k] V.carrier)) :
    P.tensorConeOut (P.tensorConeIn s) = s := by
  have h1 (t : P.carrier ⊗[k] W.carrier) :
      P.tensorConeOut (V := V) (AlgebraTensorModule.map
        (LinearMap.id : P.carrier →ₗ[A.carrier] _)
        (LinearMap.inl k W.carrier (Fin (p - 1) → V.carrier)) t) =
        (t, 0) := by
    induction t using TensorProduct.induction_on with
    | zero => simp [Prod.ext_iff]
    | tmul x w => simp [tensorConeOut_tmul]; rfl
    | add x y hx hy => simp [map_add, hx, hy]
  have h2 (i : Fin (p - 1)) (t : P.carrier ⊗[k] V.carrier) :
      P.tensorConeOut (AlgebraTensorModule.map (LinearMap.id : P.carrier →ₗ[A.carrier] _)
        ((LinearMap.inr k W.carrier (Fin (p - 1) → V.carrier)).comp
          (LinearMap.single k (fun _ => V.carrier) i)) t) = (0, Pi.single i t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp [Prod.ext_iff]
    | tmul x v =>
      simp only [AlgebraTensorModule.map_tmul, tensorConeOut_tmul, LinearMap.id_apply]
      refine Prod.ext (TensorProduct.tmul_zero _ x) (funext fun l => ?_)
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [h]
    | add x y hx hy => simp [map_add, hx, hy, Pi.single_add]
  simp only [tensorConeIn, LinearMap.coprod_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_add, map_sum, h1, h2]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Finset.univ_sum_single]

/-- Taking components commutes with the differentials. -/
theorem tensorConeOut_d (t : P.carrier ⊗[k] (W.carrier × (Fin (p - 1) → V.carrier))) :
    P.tensorConeOut ((TensorProduct.map P.d LinearMap.id +
        TensorProduct.map LinearMap.id (coneDiag V W + coneStep f) :
        Module.End k (P.carrier ⊗[k] (W.carrier × (Fin (p - 1) → V.carrier)))) t) =
      (cone (P.tensorFunctor.map f)).d (P.tensorConeOut t) := by
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul x y =>
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
      tensorConeOut_tmul]
    refine Prod.ext ?_ (funext fun i => ?_)
    · change P.d x ⊗ₜ[k] y.1 + x ⊗ₜ[k] (W.d y.1 + ∑ i : Fin (p - 1),
          if i.val + 1 = p - 1 then f.toLinearMap (y.2 i) else 0) =
        (P.d x ⊗ₜ[k] y.1 + x ⊗ₜ[k] W.d y.1) + ∑ i : Fin (p - 1),
          if i.val + 1 = p - 1 then x ⊗ₜ[k] f.toLinearMap (y.2 i) else 0
      rw [TensorProduct.tmul_add, TensorProduct.tmul_sum, ← add_assoc]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      split_ifs <;> simp
    · change P.d x ⊗ₜ[k] y.2 i + x ⊗ₜ[k] (V.d (y.2 i) +
          if _ : (i : ℕ) = 0 then 0 else y.2 ⟨i - 1, by omega⟩) =
        (P.d x ⊗ₜ[k] y.2 i + x ⊗ₜ[k] V.d (y.2 i)) +
          if _ : (i : ℕ) = 0 then 0 else x ⊗ₜ[k] y.2 ⟨i - 1, by omega⟩
      rw [TensorProduct.tmul_add, ← add_assoc]
      split_ifs <;> simp
  | add x y hx hy =>
    exact (congrArg P.tensorConeOut (map_add _ x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans ((map_add _ _ _).symm.trans
        (congrArg _ (map_add P.tensorConeOut x y).symm))))

omit [Fact p.Prime] [CharP k p] in
/-- Tensoring a shifted degree. -/
theorem tmul_mem_shift {x : P.carrier} {i j : ℤ} {v : V.carrier} (hx : x ∈ P.grading i)
    (hv : v ∈ V.grading j) {n : ℤ} (h : i + j = n) :
    x ⊗ₜ[k] v ∈ Submodule.tensorGrading P.grading V.grading n :=
  h ▸ Submodule.tmul_mem_tensorGrading hx hv

/-- Tensoring commutes with cones. -/
def tensorConeIso : P.tensorMod (cone f) ≅ cone (P.tensorFunctor.map f) where
  hom := ⟨P.tensorConeOut, fun n t ht => by
    refine Submodule.tensorGrading_induction
      (p := fun t : P.carrier ⊗[k] (W.carrier × (Fin (p - 1) → V.carrier)) =>
        P.tensorConeOut t ∈ coneGrading (P.tensorMod V) (P.tensorMod W) n)
      (by rw [map_zero]; exact zero_mem _) (fun i j hij x hx y hy => ?_)
      (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
      (fun c t ht => by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ht) ht
    obtain ⟨h₁, h₂⟩ := Submodule.mem_prod.1 hy
    rw [tensorConeOut_tmul]
    exact Submodule.mem_prod.2 ⟨P.tmul_mem_shift hx h₁ hij, Submodule.mem_pi.2 fun l _ =>
      P.tmul_mem_shift hx (Submodule.mem_pi.1 h₂ l (Set.mem_univ l))
        (by rw [← hij]; ring)⟩, P.tensorConeOut_d f⟩
  inv := ⟨P.tensorConeIn, fun n s hs => by
    obtain ⟨h₁, h₂⟩ := Submodule.mem_prod.1 hs
    change (P.carrier ⊗[k] W.carrier) × (Fin (p - 1) → P.carrier ⊗[k] V.carrier) at s
    change P.tensorConeIn s ∈
      Submodule.tensorGrading P.grading (coneGrading V W) n
    rw [tensorConeIn, LinearMap.coprod_apply, LinearMap.sum_apply]
    refine add_mem ?_ (Submodule.sum_mem _ fun l _ => ?_)
    · refine Submodule.tensorGrading_induction
        (p := fun t => AlgebraTensorModule.map LinearMap.id (LinearMap.inl k W.carrier
          (Fin (p - 1) → V.carrier)) t ∈ Submodule.tensorGrading P.grading (coneGrading V W) n)
        (by simp) (fun i j hij x hx y hy => ?_)
        (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
        (fun c t ht => by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ht) h₁
      exact hij ▸ Submodule.tmul_mem_tensorGrading hx
        (Submodule.mem_prod.2 ⟨hy, Submodule.mem_pi.2 fun _ _ => zero_mem _⟩)
    · rw [LinearMap.comp_apply, LinearMap.proj_apply]
      refine Submodule.tensorGrading_induction
        (p := fun t => AlgebraTensorModule.map LinearMap.id ((LinearMap.inr k W.carrier _).comp
          (LinearMap.single k (fun _ => V.carrier) l)) t ∈
            Submodule.tensorGrading P.grading (coneGrading V W) n)
        (by simp) (fun i j hij x hx y hy => ?_)
        (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
        (fun c t ht => by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ht)
        (Submodule.mem_pi.1 h₂ l (Set.mem_univ l))
      rw [show n = i + (j - ((p : ℤ) - 1 - l) * δ) by rw [← add_sub_assoc, hij]; ring]
      refine Submodule.tmul_mem_tensorGrading hx
        (Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun m _ => ?_⟩)
      rcases eq_or_ne m l with rfl | h
      · simpa using hy
      · simp [h], fun s => by
    change (P.carrier ⊗[k] W.carrier) × (Fin (p - 1) → P.carrier ⊗[k] V.carrier) at s
    obtain ⟨t, rfl⟩ : ∃ t, P.tensorConeOut (V := V) (W := W) t = s :=
      ⟨_, P.tensorConeOut_in s⟩
    refine (congrArg P.tensorConeIn (P.tensorConeOut_d f t).symm).trans ?_
    exact (P.tensorConeIn_out _).trans (congrArg _ (P.tensorConeIn_out t).symm)⟩
  hom_inv_id := Hom.ext (LinearMap.ext (P.tensorConeIn_out (V := V) (W := W)))
  inv_hom_id := Hom.ext (LinearMap.ext (P.tensorConeOut_in (V := V) (W := W)))

end Mod

/-- The derived tensor functor takes exact triples to exact triples. -/
theorem exists_isExactTriple_derivedTensor {X Y Z : DerivedCategory B}
    (h : ∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w') (P : Mod A) :
    ∃ f' g' w', IsExactTriple (X := P.derivedTensor.obj X) (Y := P.derivedTensor.obj Y)
      (Z := P.derivedTensor.obj Z) f' g' w' := by
  obtain ⟨M, N, v, ⟨eX⟩, ⟨eY⟩, ⟨eZ⟩⟩ := exists_iso_of_isExactTriple h
  exact exists_isExactTriple (P.tensorFunctor.map v) (P.derivedTensor.mapIso eX ≪≫ P.derivedTensorIso M)
    (P.derivedTensor.mapIso eY ≪≫ P.derivedTensorIso N)
    (P.derivedTensor.mapIso eZ ≪≫ P.derivedTensorIso _ ≪≫
      (derivedQ A).mapIso ((toHomotopy A).mapIso (P.tensorConeIso v)))

end PDG
