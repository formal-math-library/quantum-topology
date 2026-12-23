import Canon.Algebra.PDG.Tensor
import Canon.Lemmas.PDG.Derived.ConeHomotopy

/-!
# The external tensor product in each variable

Morphisms in both factors give one of the external tensor products (`PDG.Mod.boxMap`), so
`M ↦ M ⊠ N` and `N ↦ M ⊠ N` are functors (`PDG.Mod.boxLeft`, `PDG.Mod.boxRight`). They take
homotopic maps to homotopic ones and quasi-isomorphisms to quasi-isomorphisms
(`PDG.Mod.isQuasiIso_boxLeft`, `PDG.Mod.isQuasiIso_boxRight`).
-/

noncomputable section

open CategoryTheory Finset
open scoped TensorProduct

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

namespace Mod

variable {M M' M'' : Mod A} {N N' N'' : Mod B}

omit [Fact p.Prime] [CharP k p] in
/-- Linear maps of the factors commute with the action on external products. -/
theorem map_boxAction (f : M.carrier →ₗ[A.carrier] M'.carrier)
    (g : N.carrier →ₗ[B.carrier] N'.carrier) (x : A.carrier ⊗[k] B.carrier)
    (t : M.carrier ⊗[k] N.carrier) :
    TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) (boxAction M N x t) =
      boxAction M' N' x (TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) t) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul m n => simp [boxAction_tmul]

/-- Linear maps of the factors give one of the external products. -/
def boxLinear (f : M.carrier →ₗ[A.carrier] M'.carrier) (g : N.carrier →ₗ[B.carrier] N'.carrier) :
    (box M N).carrier →ₗ[(Alg.tensor A B).carrier] (box M' N').carrier where
  toFun := TensorProduct.map (f.restrictScalars k) (g.restrictScalars k)
  map_add' := map_add (TensorProduct.map (f.restrictScalars k) (g.restrictScalars k))
  map_smul' := map_boxAction f g

omit [Fact p.Prime] [CharP k p] in
/-- The tensor product of two maps of degrees `s`, `t` has degree `s + t`. -/
theorem map_mem_tensorGrading {f : M.carrier →ₗ[k] M'.carrier} {g : N.carrier →ₗ[k] N'.carrier}
    {s t : ℤ} (hf : ∀ i, ∀ m ∈ M.grading i, f m ∈ M'.grading (i + s))
    (hg : ∀ i, ∀ n ∈ N.grading i, g n ∈ N'.grading (i + t)) {e : ℤ}
    {x : M.carrier ⊗[k] N.carrier} (hx : x ∈ Submodule.tensorGrading M.grading N.grading e) :
    TensorProduct.map f g x ∈ Submodule.tensorGrading M'.grading N'.grading (e + (s + t)) := by
  refine Submodule.tensorGrading_induction
    (p := fun x => TensorProduct.map f g x ∈
      Submodule.tensorGrading M'.grading N'.grading (e + (s + t)))
    (by simp) (fun i j hij v hv w hw => ?_) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hx
  rw [TensorProduct.map_tmul, ← hij, add_add_add_comm]
  exact Submodule.tmul_mem_tensorGrading (hf i v hv) (hg j w hw)

/-- The tensor product of maps that commute with the differentials commutes with them. -/
theorem map_box_d {f : M.carrier →ₗ[k] M'.carrier} {g : N.carrier →ₗ[k] N'.carrier}
    (hf : ∀ m, f (M.d m) = M'.d (f m)) (hg : ∀ n, g (N.d n) = N'.d (g n))
    (x : M.carrier ⊗[k] N.carrier) :
    TensorProduct.map f g ((box M N).d x) = (box M' N').d (TensorProduct.map f g x) := by
  change TensorProduct.map f g ((TensorProduct.map M.d LinearMap.id +
      TensorProduct.map LinearMap.id N.d : Module.End k (M.carrier ⊗[k] N.carrier)) x) =
    (TensorProduct.map M'.d LinearMap.id + TensorProduct.map LinearMap.id N'.d :
      Module.End k (M'.carrier ⊗[k] N'.carrier)) (TensorProduct.map f g x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => simp [hf, hg]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Morphisms of the factors give one of the external products. -/
def boxMap (f : M ⟶ M') (g : N ⟶ N') : box M N ⟶ box M' N' where
  toLinearMap := boxLinear f.toLinearMap g.toLinearMap
  map_mem e x hx := by
    have h := map_mem_tensorGrading (f := Hom.base f) (g := Hom.base g) (s := 0) (t := 0)
      (fun i m hm => (add_zero i).symm ▸ f.map_mem i m hm)
      (fun i n hn => (add_zero i).symm ▸ g.map_mem i n hn) hx
    rwa [add_zero, add_zero] at h
  map_d x := map_box_d (f := Hom.base f) (g := Hom.base g) f.map_d g.map_d x

/-- The product of identities is the identity. -/
@[simp]
theorem boxMap_id : boxMap (𝟙 M) (𝟙 N) = 𝟙 (box M N) :=
  hom_ext fun x => LinearMap.congr_fun
    (TensorProduct.map_id (R := k) (M := M.carrier) (N := N.carrier)) x

/-- The product of composites is the composite of the products. -/
theorem boxMap_comp (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    boxMap (f ≫ f') (g ≫ g') = boxMap f g ≫ boxMap f' g' :=
  hom_ext fun x => LinearMap.congr_fun
    (TensorProduct.map_comp (Hom.base f') (Hom.base g') (Hom.base f) (Hom.base g)) x

/-- The external product with `N`, as a functor. -/
def boxLeft (N : Mod B) : Mod A ⥤ Mod (Alg.tensor A B) where
  obj M := box M N
  map f := boxMap f (𝟙 N)
  map_id _ := boxMap_id
  map_comp f g := by rw [← boxMap_comp, Category.id_comp]

/-- The external product with `M`, as a functor. -/
def boxRight (M : Mod A) : Mod B ⥤ Mod (Alg.tensor A B) where
  obj N := box M N
  map g := boxMap (𝟙 M) g
  map_id _ := boxMap_id
  map_comp f g := by rw [← boxMap_comp, Category.id_comp]

/-- Tensoring on the right takes homotopy sums to homotopy sums. -/
theorem rTensor_homotopySum (h : M.carrier →ₗ[k] M'.carrier) {f : M.carrier →ₗ[k] M'.carrier}
    (hf : ∀ m, f m = homotopySum h m) (t : M.carrier ⊗[k] N.carrier) :
    f.rTensor N.carrier t =
      homotopySum (M := box M N) (N := box M' N) (h.rTensor N.carrier) t := by
  rw [show f = commD^[p - 1] h from
    LinearMap.ext fun m => (hf m).trans (homotopySum_eq_commD h m)]
  refine Eq.trans ?_ (homotopySum_eq_commD (M := box M N) (N := box M' N)
    (h.rTensor N.carrier) t).symm
  refine LinearMap.congr_fun (Function.Semiconj.iterate_right
    (f := fun g : M.carrier →ₗ[k] M'.carrier => g.rTensor N.carrier) (ga := commD)
    (gb := commD (M := box M N) (N := box M' N)) (fun g => ?_) (p - 1) h) t
  exact TensorProduct.ext' fun m n => by
    change (M'.d (g m) - g (M.d m)) ⊗ₜ[k] n =
      (M'.d (g m) ⊗ₜ[k] n + g m ⊗ₜ[k] N.d n) - (g (M.d m) ⊗ₜ[k] n + g m ⊗ₜ[k] N.d n)
    rw [TensorProduct.sub_tmul]
    abel

/-- Tensoring on the left takes homotopy sums to homotopy sums. -/
theorem lTensor_homotopySum (h : N.carrier →ₗ[k] N'.carrier) {f : N.carrier →ₗ[k] N'.carrier}
    (hf : ∀ n, f n = homotopySum h n) (t : M.carrier ⊗[k] N.carrier) :
    f.lTensor M.carrier t =
      homotopySum (M := box M N) (N := box M N') (h.lTensor M.carrier) t := by
  rw [show f = commD^[p - 1] h from
    LinearMap.ext fun n => (hf n).trans (homotopySum_eq_commD h n)]
  refine Eq.trans ?_ (homotopySum_eq_commD (M := box M N) (N := box M N')
    (h.lTensor M.carrier) t).symm
  refine LinearMap.congr_fun (Function.Semiconj.iterate_right
    (f := fun g : N.carrier →ₗ[k] N'.carrier => g.lTensor M.carrier) (ga := commD)
    (gb := commD (M := box M N) (N := box M N')) (fun g => ?_) (p - 1) h) t
  exact TensorProduct.ext' fun m n => by
    change m ⊗ₜ[k] (N'.d (g n) - g (N.d n)) =
      (M.d m ⊗ₜ[k] g n + m ⊗ₜ[k] N'.d (g n)) - (M.d m ⊗ₜ[k] g n + m ⊗ₜ[k] g (N.d n))
    rw [TensorProduct.tmul_sub]
    abel

/-- A map null-homotopic over the ground ring stays so after tensoring on the right. -/
theorem isNullHomotopic_rTensor_box {f : M.carrier →ₗ[k] M'.carrier}
    (hf : IsNullHomotopic k (M := M) (N := M') f) :
    IsNullHomotopic k (M := box M N) (N := box M' N) fun t => f.rTensor N.carrier t := by
  obtain ⟨h, hh, hh'⟩ := hf
  refine ⟨h.rTensor N.carrier, fun e t ht => ?_, rTensor_homotopySum h hh'⟩
  have := map_mem_tensorGrading (g := LinearMap.id (R := k) (M := N.carrier)) (t := 0)
    (fun i m hm => sub_eq_add_neg i _ ▸ hh i m hm) (fun i n hn => (add_zero i).symm ▸ hn) ht
  rwa [add_zero, ← sub_eq_add_neg] at this

/-- A map null-homotopic over the ground ring stays so after tensoring on the left. -/
theorem isNullHomotopic_lTensor_box {f : N.carrier →ₗ[k] N'.carrier}
    (hf : IsNullHomotopic k (M := N) (N := N') f) :
    IsNullHomotopic k (M := box M N) (N := box M N') fun t => f.lTensor M.carrier t := by
  obtain ⟨h, hh, hh'⟩ := hf
  refine ⟨h.lTensor M.carrier, fun e t ht => ?_, lTensor_homotopySum h hh'⟩
  have := map_mem_tensorGrading (f := LinearMap.id (R := k) (M := M.carrier)) (s := 0)
    (fun i m hm => (add_zero i).symm ▸ hm) (fun i n hn => sub_eq_add_neg i _ ▸ hh i n hn) ht
  rwa [zero_add, ← sub_eq_add_neg] at this

/-- Homotopic morphisms of the left factor give homotopic morphisms of products. -/
theorem homotopic_boxLeft {f g : M ⟶ M'} (h : homotopic A f g) :
    homotopic (Alg.tensor A B) ((boxLeft N).map f) ((boxLeft N).map g) := by
  obtain ⟨a, ha, ha'⟩ := h
  refine ⟨boxLinear a LinearMap.id, fun e t ht => ?_, fun t => ?_⟩
  · have := map_mem_tensorGrading (f := a.restrictScalars k)
      (g := LinearMap.id (R := k) (M := N.carrier)) (t := 0)
      (fun i m hm => sub_eq_add_neg i _ ▸ ha i m hm) (fun i n hn => (add_zero i).symm ▸ hn) ht
    rwa [add_zero, ← sub_eq_add_neg] at this
  · refine Eq.trans ?_ (rTensor_homotopySum (f := Hom.base f - Hom.base g)
      (a.restrictScalars k) ha' t)
    rw [LinearMap.rTensor_sub]
    rfl

/-- Homotopic morphisms of the right factor give homotopic morphisms of products. -/
theorem homotopic_boxRight {f g : N ⟶ N'} (h : homotopic B f g) :
    homotopic (Alg.tensor A B) ((boxRight M).map f) ((boxRight M).map g) := by
  obtain ⟨a, ha, ha'⟩ := h
  refine ⟨boxLinear LinearMap.id a, fun e t ht => ?_, fun t => ?_⟩
  · have := map_mem_tensorGrading (f := LinearMap.id (R := k) (M := M.carrier))
      (g := a.restrictScalars k) (s := 0)
      (fun i m hm => (add_zero i).symm ▸ hm) (fun i n hn => sub_eq_add_neg i _ ▸ ha i n hn) ht
    rwa [zero_add, ← sub_eq_add_neg] at this
  · refine Eq.trans ?_ (lTensor_homotopySum (f := Hom.base f - Hom.base g)
      (a.restrictScalars k) ha' t)
    rw [LinearMap.lTensor_sub]
    rfl

/-- The product with a fixed right factor preserves quasi-isomorphisms. -/
theorem isQuasiIso_boxLeft {f : M ⟶ M'} (hf : IsQuasiIso f) :
    IsQuasiIso ((boxLeft N).map f) := by
  obtain ⟨g, hg, hgd, h₁, h₂⟩ := hf
  refine ⟨g.rTensor N.carrier, fun e t ht => ?_,
    map_box_d (g := LinearMap.id) hgd (fun _ => rfl), ?_, ?_⟩
  · have := map_mem_tensorGrading (g := LinearMap.id (R := k) (M := N.carrier)) (s := 0) (t := 0)
      (fun i m hm => (add_zero i).symm ▸ hg i m hm) (fun i n hn => (add_zero i).symm ▸ hn) ht
    rwa [add_zero, add_zero] at this
  · refine (isNullHomotopic_rTensor_box (N := N) (f := g.comp (Hom.base f) - LinearMap.id) h₁).congr
      fun t => ?_
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_comp, LinearMap.rTensor_id]
    rfl
  · refine (isNullHomotopic_rTensor_box (N := N) (f := (Hom.base f).comp g - LinearMap.id) h₂).congr
      fun t => ?_
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_comp, LinearMap.rTensor_id]
    rfl

/-- The product with a fixed left factor preserves quasi-isomorphisms. -/
theorem isQuasiIso_boxRight {f : N ⟶ N'} (hf : IsQuasiIso f) :
    IsQuasiIso ((boxRight M).map f) := by
  obtain ⟨g, hg, hgd, h₁, h₂⟩ := hf
  refine ⟨g.lTensor M.carrier, fun e t ht => ?_,
    map_box_d (f := LinearMap.id) (fun _ => rfl) hgd, ?_, ?_⟩
  · have := map_mem_tensorGrading (f := LinearMap.id (R := k) (M := M.carrier)) (s := 0) (t := 0)
      (fun i m hm => (add_zero i).symm ▸ hm) (fun i n hn => (add_zero i).symm ▸ hg i n hn) ht
    rwa [add_zero, add_zero] at this
  · refine (isNullHomotopic_lTensor_box (M := M) (f := g.comp (Hom.base f) - LinearMap.id)
      h₁).congr fun t => ?_
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_comp, LinearMap.lTensor_id]
    rfl
  · refine (isNullHomotopic_lTensor_box (M := M) (f := (Hom.base f).comp g - LinearMap.id)
      h₂).congr fun t => ?_
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_comp, LinearMap.lTensor_id]
    rfl

end Mod

end PDG
