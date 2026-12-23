import Canon.Lemmas.PDG.Morita.Adjunction
import Canon.Lemmas.PDG.Derived.QuasiIso

/-!
# The unit and counit of the Morita adjunction

When the scalars are homotopy equivalent to the equivariant maps from the frame to its generator
(`PDG.MatrixFrame.Generator.IsUnital`) the unit of the adjunction is a quasi-isomorphism
(`PDG.MatrixFrame.Generator.isQuasiIso_unit`); as the functor of equivariant maps reflects
quasi-isomorphisms, so is the counit (`PDG.MatrixFrame.Generator.isQuasiIso_counit`).
-/

noncomputable section

open CategoryTheory Module TensorProduct Finset

namespace PDG.MatrixFrame.Generator

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ} {D : MatrixFrame A}
  (G : Generator D)

/-- The image of the frame as an equivariant map. -/
def uMap : D.maps G.P :=
  ⟨G.u, G.u_equivariant⟩

/-- The scalars are homotopy equivalent to the equivariant maps from the frame to the generator,
by `c ↦ c • u`. -/
def IsUnital : Prop :=
  ∃ ε : D.maps G.P →ₗ[k] k,
    (∀ n ≠ 0, ∀ f ∈ D.mapsGrading G.P n, ε f = 0) ∧ (∀ f, ε (D.mapsD G.P f) = 0) ∧
      ε G.uMap = 1 ∧
      ∃ h : D.maps G.P →ₗ[k] D.maps G.P,
        (∀ i, ∀ f ∈ D.mapsGrading G.P i,
            h f ∈ D.mapsGrading G.P (i - ((p : ℤ) - 1) * δ)) ∧
          ∀ f, ε f • G.uMap - f =
            (∑ i ∈ range p, (D.mapsD G.P ^ (p - 1 - i)).comp (h.comp (D.mapsD G.P ^ i))) f

variable [Fact p.Prime] [CharP k p] (V : Mod B)

/-- An equivariant map into the generator and a vector make one into the tensor product. -/
def tensorMap : D.maps G.P ⊗[k] V.carrier →ₗ[k] D.maps (G.P.tensorMod V) :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun v => ⟨((TensorProduct.mk k G.P.carrier V.carrier).flip v).comp f.1,
            fun e w => by
              change f.1 (e w) ⊗ₜ[k] v = D.j e • (f.1 w ⊗ₜ[k] v)
              rw [TensorProduct.smul_tmul', f.2]⟩
          map_add' := fun v v' => Subtype.ext <| LinearMap.ext fun w =>
            TensorProduct.tmul_add (R := k) (f.1 w) v v'
          map_smul' := fun c v => Subtype.ext <| LinearMap.ext fun w =>
            TensorProduct.tmul_smul (R := k) c (f.1 w) v }
      map_add' := fun f g => LinearMap.ext fun v => Subtype.ext <| LinearMap.ext fun w =>
        TensorProduct.add_tmul (R := k) (f.1 w) (g.1 w) v
      map_smul' := fun c f => LinearMap.ext fun v => Subtype.ext <| LinearMap.ext fun w =>
        (TensorProduct.smul_tmul' (R := k) c (f.1 w) v).symm }

/-- Its values on pure tensors. -/
theorem tensorMap_tmul (f : D.maps G.P) (v : V.carrier) (w : D.U) :
    (G.tensorMap V (f ⊗ₜ[k] v)).1 w = f.1 w ⊗ₜ[k] v := rfl

/-- Taking the value at the generator's index splits `tensorMap`. -/
def tensorInv : D.maps (G.P.tensorMod V) →ₗ[k] D.maps G.P ⊗[k] V.carrier where
  toFun g := (D.toMaps G.P G.i₀).rTensor V.carrier (g.1 (D.basis G.i₀))
  map_add' _ _ := map_add ((D.toMaps G.P G.i₀).rTensor V.carrier) _ _
  map_smul' c _ := map_smul ((D.toMaps G.P G.i₀).rTensor V.carrier) c _

/-- The value of the inverse. -/
theorem tensorInv_apply (g : D.maps (G.P.tensorMod V)) :
    G.tensorInv V g = (D.toMaps G.P G.i₀).rTensor V.carrier (g.1 (D.basis G.i₀)) := rfl

/-- The splitting is the inverse on one side. -/
theorem tensorInv_tensorMap (x : D.maps G.P ⊗[k] V.carrier) :
    G.tensorInv V (G.tensorMap V x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f v =>
    rw [tensorInv_apply, tensorMap_tmul]
    exact congrArg (fun a => a ⊗ₜ[k] v) (D.toMaps_eval G.i₀ f)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The splitting is the inverse on the other side. -/
theorem tensorMap_tensorInv (g : D.maps (G.P.tensorMod V)) :
    G.tensorMap V (G.tensorInv V g) = g := by
  refine Eq.trans (Subtype.ext (LinearMap.ext fun w => ?_)) (D.toMaps_eval G.i₀ g)
  rw [toMaps_apply, tensorInv_apply]
  generalize g.1 (D.basis G.i₀) = t
  change G.P.carrier ⊗[k] V.carrier at t
  induction t using TensorProduct.induction_on with
  | zero => exact (congrArg (fun x => (G.tensorMap V x).1 w) (map_zero _)).trans (smul_zero _).symm
  | tmul x v => exact (TensorProduct.smul_tmul' _ x v).symm
  | add x y hx hy =>
    exact (congrArg (fun z => (G.tensorMap V z).1 w) (map_add _ x y)).trans
      ((congrArg (fun z => z.1 w) (map_add (G.tensorMap V) _ _)).trans
        ((congrArg₂ (· + ·) hx hy).trans (smul_add _ _ _).symm))

/-- The total differential of the tensor product with the maps into the generator. -/
def tensorD : Module.End k (D.maps G.P ⊗[k] V.carrier) :=
  LinearMap.rTensor V.carrier (D.mapsD G.P) + LinearMap.lTensor (D.maps G.P) V.d

/-- `tensorMap` commutes with the differentials. -/
theorem tensorMap_d (i : ℕ) (x : D.maps G.P ⊗[k] V.carrier) :
    G.tensorMap V ((G.tensorD V ^ i) x) =
      (D.mapsD (G.P.tensorMod V) ^ i) (G.tensorMap V x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    refine congrArg _ ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f v =>
      refine Subtype.ext (LinearMap.ext fun w => ?_)
      rw [tensorD, LinearMap.add_apply, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      change (G.P.d (f.1 w) - f.1 (D.dU w)) ⊗ₜ[k] v + f.1 w ⊗ₜ[k] V.d v =
        G.P.d (f.1 w) ⊗ₜ[k] v + f.1 w ⊗ₜ[k] V.d v - f.1 (D.dU w) ⊗ₜ[k] v
      rw [TensorProduct.sub_tmul, sub_add_eq_add_sub]
    | add x y hx hy => simp only [map_add, hx, hy]

omit [Fact p.Prime] [CharP k p] in
/-- Tensoring a map on the left factor shifts degrees as the map does. -/
theorem rTensor_mem {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {𝒜 : ℤ → Submodule k M} {ℬ : ℤ → Submodule k N} {g : M →ₗ[k] N} {t : ℤ}
    (hg : ∀ i, ∀ m ∈ 𝒜 i, g m ∈ ℬ (i + t)) {n : ℤ} {x : M ⊗[k] V.carrier}
    (hx : x ∈ Submodule.tensorGrading 𝒜 V.grading n) :
    g.rTensor V.carrier x ∈ Submodule.tensorGrading ℬ V.grading (n + t) := by
  refine Submodule.tensorGrading_induction
    (p := fun x => g.rTensor V.carrier x ∈ Submodule.tensorGrading ℬ V.grading (n + t))
    (by simp) (fun i j hij v hv w hw => ?_) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hx
  rw [LinearMap.rTensor_tmul, ← hij, add_right_comm]
  exact Submodule.tmul_mem_tensorGrading (hg i v hv) hw

/-- `tensorMap` has degree zero. -/
theorem tensorMap_mem {n : ℤ} {x : D.maps G.P ⊗[k] V.carrier}
    (hx : x ∈ Submodule.tensorGrading (D.mapsGrading G.P) V.grading n) :
    G.tensorMap V x ∈ D.mapsGrading (G.P.tensorMod V) n := by
  refine Submodule.tensorGrading_induction
    (p := fun x => G.tensorMap V x ∈ D.mapsGrading (G.P.tensorMod V) n)
    (by simp) (fun i j hij f hf v hv => (D.mem_mapsGrading _).2 fun l => ?_)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hx
  rw [← hij, ← add_assoc]
  exact Submodule.tmul_mem_tensorGrading ((D.mem_mapsGrading _).1 hf l) hv

/-- The splitting has degree zero. -/
theorem tensorInv_mem {n : ℤ} {g : D.maps (G.P.tensorMod V)}
    (hg : g ∈ D.mapsGrading (G.P.tensorMod V) n) :
    G.tensorInv V g ∈ Submodule.tensorGrading (D.mapsGrading G.P) V.grading n := by
  have := rTensor_mem (g := D.toMaps G.P G.i₀) (ℬ := D.mapsGrading G.P) V
    (t := -D.deg G.i₀) (fun i m hm => sub_eq_add_neg i _ ▸ D.toMaps_mem G.P G.i₀ hm)
    ((D.mem_mapsGrading _).1 hg G.i₀)
  rwa [add_right_comm, add_neg_cancel, zero_add] at this

/-- The splitting commutes with the differentials. -/
theorem tensorInv_d (i : ℕ) (g : D.maps (G.P.tensorMod V)) :
    G.tensorInv V ((D.mapsD (G.P.tensorMod V) ^ i) g) = (G.tensorD V ^ i) (G.tensorInv V g) := by
  conv_lhs => rw [← G.tensorMap_tensorInv V g, ← tensorMap_d, tensorInv_tensorMap]

variable (hB : Function.Bijective (algebraMap k B.carrier))

/-- The unit is `v ↦ tensorMap (u ⊗ v)`. -/
theorem unit_eq_tensorMap (v : V.carrier) :
    (((G.adjunction hB).unit.app V).toLinearMap v : D.maps (G.P.tensorMod V)) =
      G.tensorMap V (G.uMap ⊗ₜ[k] v) :=
  Subtype.ext <| LinearMap.ext fun _ => rfl

/-- When the generator is unital the unit is a quasi-isomorphism. -/
theorem isQuasiIso_unit (hG : G.IsUnital) : IsQuasiIso ((G.adjunction hB).unit.app V) := by
  obtain ⟨ε, hε, hεd, hε1, h, hh, hS⟩ := hG
  have hp : p.Prime := Fact.out
  let r : D.maps (G.P.tensorMod V) →ₗ[k] V.carrier :=
    (TensorProduct.lid k V.carrier).toLinearMap.comp ((ε.rTensor V.carrier).comp (G.tensorInv V))
  have hr (g) : r g = TensorProduct.lid k V.carrier (ε.rTensor V.carrier (G.tensorInv V g)) := rfl
  suffices H : (∀ n, ∀ g ∈ D.mapsGrading (G.P.tensorMod V) n, r g ∈ V.grading n) ∧
      (∀ g, r (D.mapsD (G.P.tensorMod V) g) = V.d (r g)) ∧
      IsNullHomotopic k (M := V) (N := V)
        (fun v => r (G.tensorMap V (G.uMap ⊗ₜ[k] v)) - v) ∧
      IsNullHomotopic k (M := D.mapsMod hB (G.P.tensorMod V))
        (N := D.mapsMod hB (G.P.tensorMod V))
        (fun g : D.maps (G.P.tensorMod V) => G.tensorMap V (G.uMap ⊗ₜ[k] r g) - g) by
    obtain ⟨h1, h2, h3, h4⟩ := H
    exact ⟨r, h1, h2, h3.congr fun v => by rw [← G.unit_eq_tensorMap V hB]; rfl,
      h4.congr fun g => by rw [← G.unit_eq_tensorMap V hB]; rfl⟩
  refine ⟨fun n g hg => ?_, fun g => ?_, ?_, ?_⟩
  · rw [hr]
    refine Submodule.tensorGrading_induction
      (p := fun x => TensorProduct.lid k V.carrier (ε.rTensor V.carrier x) ∈ V.grading n)
      (by simp) (fun i j hij f hf v hv => ?_)
      (fun x y hx hy => by rw [map_add, map_add]; exact add_mem hx hy)
      (fun c x hx => by rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx)
      (G.tensorInv_mem V hg)
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [← hij, zero_add]
      exact Submodule.smul_mem _ _ hv
    · rw [hε i hi f hf, zero_smul]
      exact zero_mem _
  · rw [hr, hr, ← pow_one (D.mapsD (G.P.tensorMod V)), tensorInv_d, pow_one]
    generalize G.tensorInv V g = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f v => simp [tensorD, hεd]
    | add x y hx hy => simp only [map_add, hx, hy]
  · refine IsNullHomotopic.zero.congr fun v => ?_
    rw [hr, tensorInv_tensorMap, LinearMap.rTensor_tmul, hε1,
      TensorProduct.lid_tmul, one_smul, sub_self]
  · refine ⟨(G.tensorMap V).comp ((h.rTensor V.carrier).comp (G.tensorInv V)),
      fun n g hg => ?_, fun g => ?_⟩
    · have := rTensor_mem (g := h) (ℬ := D.mapsGrading G.P) V
        (t := -(((p : ℤ) - 1) * δ)) (fun i f hf => sub_eq_add_neg i _ ▸ hh i f hf)
        (G.tensorInv_mem V hg)
      rw [← sub_eq_add_neg] at this
      exact G.tensorMap_mem V this
    · change D.maps (G.P.tensorMod V) at g
      change G.tensorMap V (G.uMap ⊗ₜ[k] r g) - g =
        ∑ i ∈ range p, (D.mapsD (G.P.tensorMod V) ^ i) (G.tensorMap V (h.rTensor V.carrier
          (G.tensorInv V ((D.mapsD (G.P.tensorMod V) ^ (p - 1 - i)) g))))
      conv_lhs => enter [2]; rw [← G.tensorMap_tensorInv V g]
      simp only [← tensorMap_d, tensorInv_d]
      rw [← map_sum, ← map_sub, hr]
      refine congrArg _ ?_
      generalize G.tensorInv V g = x
      have key := LinearMap.congr_fun (PComplex.sum_homotopy_tensor_right (D.mapsD G.P)
        (D.mapsD G.P) V.d hp (CharP.cast_eq_zero k p) h) x
      conv_rhs at key => rw [LinearMap.sum_apply, ← sum_range_reflect]
      refine Eq.trans ?_ (key.trans (sum_congr rfl fun i hi => ?_))
      · rw [show (∑ i ∈ range p, (D.mapsD G.P ^ (p - 1 - i)).comp (h.comp (D.mapsD G.P ^ i))) =
          ε.smulRight G.uMap - LinearMap.id from LinearMap.ext fun f => (hS f).symm]
        clear key
        rw [LinearMap.rTensor_sub, LinearMap.rTensor_id]
        change _ - x = LinearMap.rTensor V.carrier (ε.smulRight G.uMap) x - x
        congr 1
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul f v => simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      · rw [mem_range] at hi
        simp [tensorD, show p - 1 - (p - 1 - i) = i by omega]

/-- When the generator is unital the counit is a quasi-isomorphism. -/
theorem isQuasiIso_counit (hG : G.IsUnital) (M : Mod A) :
    IsQuasiIso ((G.adjunction hB).counit.app M) := by
  refine D.isQuasiIso_of_mapsFunctor hB ?_
  refine IsQuasiIso.of_comp_left (G.isQuasiIso_unit ((D.mapsFunctor hB).obj M) hB hG) ?_
  rw [(G.adjunction hB).right_triangle_components]
  exact isQuasiIso_id _

end PDG.MatrixFrame.Generator
