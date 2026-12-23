import Canon.Lemmas.PDG.Morita.MapsFunctor
import Canon.Lemmas.PDG.TensorDerivation
import Canon.Lemmas.PDG.TensorFiltration
import Canon.Lemmas.PDG.TensorHomotopy
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tensoring with a p-DG module

For a module `P` over `A`, `V ↦ P ⊗ V` is a functor `PDG.Mod.tensorFunctor` from modules over
any `B` to modules over `A`. It takes maps homotopic over the ground ring to homotopic ones
(`PDG.Mod.isNullHomotopic_lTensor`), so it respects homotopy and quasi-isomorphisms
(`PDG.Mod.homotopic_tensorFunctor`, `PDG.Mod.isQuasiIso_tensorFunctor`).
-/

noncomputable section

open CategoryTheory TensorProduct Finset

namespace PDG.Mod

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ} [Fact p.Prime] [CharP k p]
  (P : Mod A)

/-- The tensor product of a module with the p-complex of another. -/
def tensorMod (V : Mod B) : Mod A where
  carrier := P.carrier ⊗[k] V.carrier
  grading := Submodule.tensorGrading P.grading V.grading
  d := TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id V.d
  isInternal := PComplex.isInternal_tensorGrading P.grading P.isInternal V.isInternal
  smul_mem i j a t ha ht := by
    refine Submodule.tensorGrading_induction
      (p := fun t => a • t ∈ Submodule.tensorGrading P.grading V.grading (i + j)) (by simp)
      (fun x y hxy v hv w hw => ?_) (fun s t hs ht => by rw [smul_add]; exact add_mem hs ht)
      (fun c t ht => by rw [smul_comm]; exact Submodule.smul_mem _ c ht) ht
    rw [TensorProduct.smul_tmul', ← hxy, ← add_assoc]
    exact Submodule.tmul_mem_tensorGrading (P.smul_mem ha hv) hw
  map_mem _ _ ht := PComplex.tensorDifferential_mem P.grading P.map_mem V.map_mem ht
  leibniz a t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m v =>
      simp only [TensorProduct.smul_tmul', LinearMap.add_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, P.leibniz, TensorProduct.add_tmul, smul_add]
      abel
    | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]
      abel
  pow_eq_zero := PComplex.tensorDerivation_pow Fact.out (CharP.cast_eq_zero k p) P.pow_eq_zero
    V.pow_eq_zero

omit [Fact p.Prime] [CharP k p] in
/-- Tensoring a map shifts degrees as the map does. -/
theorem lTensor_mem {V W : Mod B} {g : V.carrier →ₗ[k] W.carrier} {t : ℤ}
    (hg : ∀ i, ∀ v ∈ V.grading i, g v ∈ W.grading (i + t)) {n : ℤ}
    {x : P.carrier ⊗[k] V.carrier}
    (hx : x ∈ Submodule.tensorGrading P.grading V.grading n) :
    g.lTensor P.carrier x ∈ Submodule.tensorGrading P.grading W.grading (n + t) := by
  refine Submodule.tensorGrading_induction
    (p := fun x => g.lTensor P.carrier x ∈ Submodule.tensorGrading P.grading W.grading (n + t))
    (by simp) (fun i j hij v hv w hw => ?_) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hx
  rw [LinearMap.lTensor_tmul, ← hij, add_assoc]
  exact Submodule.tmul_mem_tensorGrading hv (hg j w hw)

omit [Fact p.Prime] [CharP k p] in
/-- Tensoring a map that commutes with the differentials gives one that does. -/
theorem lTensor_d {V W : Mod B} {g : V.carrier →ₗ[k] W.carrier}
    (hg : ∀ v, g (V.d v) = W.d (g v)) (x : P.carrier ⊗[k] V.carrier) :
    g.lTensor P.carrier
        ((TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id V.d :
          Module.End k (P.carrier ⊗[k] V.carrier)) x) =
      (TensorProduct.map P.d LinearMap.id + TensorProduct.map LinearMap.id W.d :
        Module.End k (P.carrier ⊗[k] W.carrier)) (g.lTensor P.carrier x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m v => simp [hg]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Tensoring with `P` as a functor. -/
def tensorFunctor : Mod B ⥤ Mod A where
  obj V := P.tensorMod V
  map g :=
    { toLinearMap := AlgebraTensorModule.map LinearMap.id (Hom.base g)
      map_mem := fun n _ hx => (add_zero n ▸ P.lTensor_mem (g := Hom.base g) (t := 0)
        (fun i v hv => (add_zero i).symm ▸ g.map_mem i v hv) hx :)
      map_d := fun x => P.lTensor_d (g := Hom.base g) g.map_d x }
  map_id _ := Hom.ext (AlgebraTensorModule.map_id (R := k) (A := A.carrier))
  map_comp f g := Hom.ext
    (AlgebraTensorModule.map_comp (R := k) LinearMap.id LinearMap.id (Hom.base g) (Hom.base f))

/-- A map null-homotopic over the ground ring stays null-homotopic over `A` after tensoring. -/
theorem isNullHomotopic_lTensor {V W : Mod B} (g : V.carrier →ₗ[k] W.carrier)
    (hg : IsNullHomotopic k (M := V) (N := W) fun v => g v) :
    IsNullHomotopic A.carrier (M := P.tensorMod V) (N := P.tensorMod W)
      fun t => g.lTensor P.carrier t := by
  obtain ⟨h, hh, hh'⟩ := hg
  refine ⟨AlgebraTensorModule.map LinearMap.id h, fun n t ht => ?_, fun t => ?_⟩
  · rw [sub_eq_add_neg]
    exact P.lTensor_mem (g := h) (fun i v hv => sub_eq_add_neg i _ ▸ hh i v hv) ht
  · have hS : g = ∑ i ∈ range p, (W.d ^ (p - 1 - i)).comp (h.comp (V.d ^ i)) :=
      LinearMap.ext fun v => (hh' v).trans (sum_homotopy_apply h v).symm
    conv_lhs =>
      rw [hS, PComplex.sum_homotopy_tensor_left V.d W.d P.d Fact.out (CharP.cast_eq_zero k p)]
    exact sum_homotopy_apply (M := P.tensorMod V) (N := P.tensorMod W) (h.lTensor P.carrier) t

/-- The functor respects homotopy. -/
theorem homotopic_tensorFunctor {V W : Mod B} {f g : V ⟶ W} (h : homotopic B f g) :
    homotopic A (P.tensorFunctor.map f) (P.tensorFunctor.map g) :=
  (P.isNullHomotopic_lTensor (Hom.base f - Hom.base g)
    (IsNullHomotopic.base h)).congr fun t => by
      rw [LinearMap.lTensor_sub]
      rfl

/-- The functor preserves quasi-isomorphisms. -/
theorem isQuasiIso_tensorFunctor {V W : Mod B} {f : V ⟶ W} (hf : IsQuasiIso f) :
    IsQuasiIso (P.tensorFunctor.map f) := by
  obtain ⟨g, hg, hgd, h₁, h₂⟩ := hf
  refine ⟨g.lTensor P.carrier, fun n t ht => ?_, fun t => ?_, ?_, ?_⟩
  · exact add_zero n ▸ P.lTensor_mem (g := g) (t := 0)
      (fun i v hv => (add_zero i).symm ▸ hg i v hv) ht
  · exact P.lTensor_d hgd t
  · refine ((P.isNullHomotopic_lTensor (g.comp (Hom.base f) - LinearMap.id) h₁).base).congr
      fun t => ?_
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_comp, LinearMap.lTensor_id]
    rfl
  · refine ((P.isNullHomotopic_lTensor ((Hom.base f).comp g - LinearMap.id) h₂).base).congr
      fun t => ?_
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_comp, LinearMap.lTensor_id]
    rfl

end PDG.Mod
