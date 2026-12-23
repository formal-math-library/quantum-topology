import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TrivialTorsorMaps
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.TrivialCoaction
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SemilinearLift
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothCoverDescent
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TorsorColumns

/-!
# Modules on torsors with frames at the trivial torsors

Let every torsor of an affine group carry a module over the algebra of its base, functorially and
compatibly with flat base change. Suppose that at the trivial torsors the modules have bases which
maps of trivial torsors move by the coefficients of a representation. Then the modules are the
sections of the bundles of this representation: a torsor becomes trivial over itself, and this
descends.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.tautologicalMap`: a torsor is trivial over itself.
* `SatakeTheory.CoarseFunctor.exists_iso_torsorColumns`: the modules are the sections of the bundles,
  and the bases are the standard ones.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.TrivialTorsors HopfAlgebra WithConv
open SatakeTheory.RankOne.HopfAlgebra.AffineTorsor
open scoped TensorProduct

/-- A map is a base change when a map from the tensor product with its values is bijective. -/
theorem LinearMap.isSemilinearBaseChange_of_tensor {R S M N : Type*} [CommRing R] [CommRing S]
    [inst : Algebra R S] {φ : R →+* S} (hφ : inst = φ.toAlgebra) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] {g : M →ₛₗ[φ] N} {ψ : S ⊗[R] M →+ N} (hψ : Function.Bijective ψ)
    (h : ∀ s m, ψ (s ⊗ₜ m) = s • g m) : g.IsSemilinearBaseChange := by
  subst hφ
  have e : ∀ x, g.tensorLift x = ψ x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero g.tensorLift).trans (map_zero ψ).symm
    | tmul s m => exact (h s m).symm
    | add x y hx hy =>
      exact (map_add g.tensorLift x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add ψ x y).symm)
  exact (isSemilinearBaseChange_iff g).2 ((funext e : ⇑g.tensorLift = ψ) ▸ hψ)

namespace DerivedGeometry.RingModule

/-- A map of modules over an isomorphism of algebras is an isomorphism when it is bijective. -/
theorem isIso_of_bijective {k : Type u} [CommRing k] {M N : RingModule k} (f : M ⟶ N)
    [IsIso f.ring] (hf : Function.Bijective f.map) : IsIso f := by
  let e : M.module ≃+ N.module := AddEquiv.ofBijective f.map hf
  have hr : ∀ r, f.ring.hom ((inv f.ring).hom r) = r := fun r =>
    ConcreteCategory.congr_hom (IsIso.inv_hom_id f.ring) r
  let g : N ⟶ M := ⟨inv f.ring, e.symm.toAddMonoidHom, fun r m => e.injective (by
    refine (e.apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (f.map_smul _ _).symm
    exact congrArg₂ (· • ·) (hr r).symm (e.apply_symm_apply m).symm)⟩
  exact ⟨g, RingModule.Hom.ext (IsIso.hom_inv_id _) (AddMonoidHom.ext e.symm_apply_apply),
    RingModule.Hom.ext (IsIso.inv_hom_id _) (AddMonoidHom.ext e.apply_symm_apply)⟩

end DerivedGeometry.RingModule

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The tautological map from a torsor to the trivial one on it. -/
abbrev tautologicalMap (T : LocallyTrivialTorsor k H) :
    T ⟶ (torsorClassifyingFunctor k H).obj ((ofBase k H).obj (CommAlgCat.of k T.torsor.A)) :=
  T.toTrivial _ (AlgHom.id k T.torsor.A)

/-- Every map of a point comes from the tautological one. -/
theorem tautologicalMap_comp (T : LocallyTrivialTorsor k H) {B : CommAlgCat.{u} k}
    (p : T.torsor.A →ₐ[k] B) :
    tautologicalMap T ≫ (torsorClassifyingFunctor k H).map ((ofBase k H).map (CommAlgCat.ofHom p)) =
      T.toTrivial ((ofBase k H).obj B) p := by
  refine (LocallyTrivialTorsor.toTrivial_comp _ _).trans ?_
  refine congrArg (T.toTrivial ((ofBase k H).obj B)) ?_
  have h : (((ofBase k H).map (CommAlgCat.ofHom p)).elem⁻¹ : Points k H B) = 1 :=
    inv_one (G := Points k H B)
  exact (congrArg (fun g : Points k H B => T.torsor.isAlgebraCoaction.act p
    (g : WithConv (H →ₐ[k] B))) h).trans (T.torsor.isAlgebraCoaction.act_one p)

/-- The inverse of the universal point of the group, as a map of trivial torsors. -/
def universalPointMap (A : CommAlgCat.{u} k) :
    (ofBase k H).obj A ⟶ (ofBase k H).obj (CommAlgCat.of k (A ⊗[k] H)) :=
  ⟨CommAlgCat.ofHom Algebra.TensorProduct.includeLeft,
    (Points.ofAlgHom k H (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H))⁻¹, rfl⟩

/-- The universal point moves the tautological map along the coaction. -/
theorem tautologicalMap_comp_universalPointMap (T : LocallyTrivialTorsor k H) :
    tautologicalMap T ≫ (torsorClassifyingFunctor k H).map
        (universalPointMap (CommAlgCat.of k T.torsor.A)) =
      T.toTrivial ((ofBase k H).obj (CommAlgCat.of k (T.torsor.A ⊗[k] H)))
        T.torsor.isAlgebraCoaction.algHom := by
  refine (LocallyTrivialTorsor.toTrivial_comp _ _).trans
    (congrArg (T.toTrivial ((ofBase k H).obj (CommAlgCat.of k (T.torsor.A ⊗[k] H)))) ?_)
  let r : H →ₐ[k] T.torsor.A ⊗[k] H := Algebra.TensorProduct.includeRight
  have h₁ : (((universalPointMap (CommAlgCat.of k T.torsor.A)).elem)⁻¹ :
      Points k H (T.torsor.A ⊗[k] H)) = Points.ofAlgHom k H r :=
    inv_inv (G := Points k H (T.torsor.A ⊗[k] H)) _
  have h₂ : (Points.ofAlgHom k H r : WithConv (H →ₐ[k] T.torsor.A ⊗[k] H)) = toConv r := rfl
  refine Eq.trans ?_ T.torsor.isAlgebraCoaction.algHom_eq_act.symm
  exact congrArg (T.torsor.isAlgebraCoaction.act
    (Algebra.TensorProduct.includeLeft : T.torsor.A →ₐ[k] T.torsor.A ⊗[k] H))
      ((congrArg Units.val h₁).trans h₂)

/-- The coordinates of a trivial torsor, as a map of trivial torsors. -/
def coordinateMap (a : TrivialTorsors k H) :
    a ⟶ (ofBase k H).obj (CommAlgCat.of k (AffineTorsor.trivial k H a.base).A) :=
  ⟨CommAlgCat.ofHom (AffineTorsor.trivial k H a.base).baseMap,
    (AffineTorsor.homPoint (AffineTorsor.trivialisation k H a.base))⁻¹, rfl⟩

/-- The tautological map of a trivial torsor is that of its coordinates. -/
theorem tautologicalMap_trivial (a : TrivialTorsors k H) :
    tautologicalMap ((torsorClassifyingFunctor k H).obj a) =
      (torsorClassifyingFunctor k H).map (coordinateMap a) := by
  refine LocallyTrivialTorsor.Hom.ext rfl (congrArg AffineTorsor.Hom.toAlgHom
    (AffineTorsor.hom_trivial_ext ?_))
  refine Eq.trans ?_ (classifyingTrivialMap_spec k H (coordinateMap a)).symm
  refine AffineTorsor.homPoint_injective _ (Eq.trans (Units.ext ?_)
    (AffineTorsor.homPoint_translateLeft _ _).symm)
  let A := (AffineTorsor.trivial k H a.base).A
  let U := AffineTorsor.trivial k H A
  let t := AffineTorsor.trivialisation k H a.base
  let q : WithConv (H →ₐ[k] U.A) := AffineTorsor.homPoint (AffineTorsor.trivialisation k H A)
  have h₁ := (AffineTorsor.unit k H).isAlgebraCoaction.act_comp_of_isEquivariant
    (AffineTorsor.trivial k H a.base).isAlgebraCoaction t.isEquivariant U.baseMap q
  have h₂ : (AffineTorsor.unit k H).isAlgebraCoaction.act (U.baseMap.comp t.toAlgHom) q =
      (toConv (U.baseMap.comp t.toAlgHom) * q).ofConv :=
    (congrArg (fun f : H ⊗[k] H →ₐ[k] U.A => f.comp (Bialgebra.comulAlgHom k H))
      (Algebra.TensorProduct.lmul'_comp_map (U.baseMap.comp t.toAlgHom) q.ofConv)).symm
  exact congrArg toConv (h₁.trans h₂)

/-- The sections among the columns, along the functions on the torsor. -/
abbrev columnIncl {n : ℕ} (c : Fin n → Fin n → H) (T : LocallyTrivialTorsor k H) :
    columnSections c T.torsor →ₛₗ[algebraMap T.base T.torsor.A] (Fin n → T.torsor.A) where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := funext fun _ => Algebra.smul_def _ _

/-- The sections give all columns by extension of scalars to the functions on the torsor. -/
theorem isSemilinearBaseChange_columnIncl {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) (T : LocallyTrivialTorsor k H) :
    (columnIncl c T).IsSemilinearBaseChange :=
  LinearMap.isSemilinearBaseChange_of_tensor (toAlgebra_algebraMap (R := T.base)
    (S := T.torsor.A)).symm (ψ := (T.torsor.isTorsor.rowsMap _).toAddMonoidHom)
      (T.torsor.isTorsor.bijective_rowsMap hc.transpose_antipode) fun s v =>
        T.torsor.isTorsor.rowsMap_tmul s v

section Frames

variable {n : ℕ} {c : Fin n → Fin n → H} {M : LocallyTrivialTorsor k H ⥤ RingModule k}
  (α : ∀ T : LocallyTrivialTorsor k H, T.base ≅ (M.obj T).ring)
  (w : ∀ a : TrivialTorsors k H, Fin n → (M.obj ((torsorClassifyingFunctor k H).obj a)).module)

/-- The algebra of a trivial torsor acts on the module there. -/
def trivialScalars (a : TrivialTorsors k H) :
    a.base →ₐ[k] (M.obj ((torsorClassifyingFunctor k H).obj a)).ring :=
  (α ((torsorClassifyingFunctor k H).obj a)).hom.hom

/-- The combinations of vectors of a module at a trivial torsor. -/
def frameSum (a : TrivialTorsors k H) :
    (Fin n → a.base) →+ (M.obj ((torsorClassifyingFunctor k H).obj a)).module :=
  AddMonoidHom.mk' (fun r => ∑ i, trivialScalars α a (r i) • w a i)
    fun r s => by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

/-- The value on coefficients. -/
theorem frameSum_apply (a : TrivialTorsors k H) (r : Fin n → a.base) :
    frameSum α w a r = ∑ i, trivialScalars α a (r i) • w a i :=
  rfl

/-- Combinations are linear over the algebra of the torsor. -/
theorem frameSum_smul (a : TrivialTorsors k H) (r : a.base) (v : Fin n → a.base) :
    frameSum α w a (r • v) = trivialScalars α a r • frameSum α w a v := by
  simp only [frameSum_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, smul_smul]

variable (hα : ∀ {T T' : LocallyTrivialTorsor k H} (f : T ⟶ T'),
    f.base ≫ (α T').hom = (α T).hom ≫ (M.map f).ring)
  (hw : ∀ {a a' : TrivialTorsors k H} (f : a ⟶ a') (i : Fin n),
    (M.map ((torsorClassifyingFunctor k H).map f)).map (w a i) =
      ∑ l, trivialScalars α a' (pointHom f (c l i)) • w a' l)
include hα hw

/-- A map of trivial torsors moves combinations by the matrix of coefficients. -/
theorem map_frameSum {a a' : TrivialTorsors k H} (f : a ⟶ a') (r : Fin n → a.base) :
    (M.map ((torsorClassifyingFunctor k H).map f)).map (frameSum α w a r) =
      frameSum α w a' fun l => ∑ i, f.base.hom (r i) * pointHom f (c l i) := by
  have h : ∀ i, (M.map ((torsorClassifyingFunctor k H).map f)).map
      (trivialScalars α a (r i) • w a i) =
        ∑ l, trivialScalars α a' (f.base.hom (r i) * pointHom f (c l i)) • w a' l := fun i => by
    refine (RingModule.Hom.map_smul _ _ _).trans ?_
    refine (congrArg₂ (· • ·) (ConcreteCategory.congr_hom
      (hα ((torsorClassifyingFunctor k H).map f)) (r i)).symm (hw f i)).trans ?_
    refine Finset.smul_sum.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [smul_smul, map_mul]
    rfl
  rw [frameSum_apply, frameSum_apply, map_sum, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by rw [map_sum, Finset.sum_smul]

omit hα hw in
/-- The coordinates of a section of a module with frames at the trivial torsors: the coefficients
of its value at the tautological trivialisation. -/
def columnOf (hb : ∀ a, Function.Bijective (frameSum α w a)) (T : LocallyTrivialTorsor k H) :
    (M.obj T).module →+ (Fin n → T.torsor.A) :=
  (AddEquiv.ofBijective _ (hb _)).symm.toAddMonoidHom.comp (M.map (tautologicalMap T)).map

variable (hb : ∀ a, Function.Bijective (frameSum α w a))

omit hα hw in
/-- The value at the tautological trivialisation. -/
theorem frameSum_columnOf (T : LocallyTrivialTorsor k H) (m : (M.obj T).module) :
    frameSum α w _ (columnOf α w hb T m) = (M.map (tautologicalMap T)).map m :=
  AddEquiv.apply_symm_apply (AddEquiv.ofBijective _ (hb _)) _

/-- The value at the trivialisation of a point. -/
theorem map_toTrivial (hc : FDComod.IsComatrix (k := k) c) (T : LocallyTrivialTorsor k H)
    {B : CommAlgCat.{u} k} (p : T.torsor.A →ₐ[k] B) (m : (M.obj T).module) :
    (M.map (T.toTrivial ((ofBase k H).obj B) p)).map m =
      frameSum α w ((ofBase k H).obj B) (p ∘ columnOf α w hb T m) := by
  rw [← tautologicalMap_comp T p, M.map_comp]
  refine (congrArg (M.map _).map (frameSum_columnOf α w hb T m).symm).trans ?_
  refine (map_frameSum α w hα hw _ _).trans (congrArg (frameSum α w _) (funext fun l => ?_))
  have h : ∀ i, pointHom ((ofBase k H).map (CommAlgCat.ofHom p)) (c l i) =
      if l = i then 1 else 0 := fun i => by
    refine (congrArg (algebraMap k B) (hc.2 l i)).trans ?_
    split
    exacts [map_one (algebraMap k B), map_zero (algebraMap k B)]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The coordinates are natural in the torsor. -/
theorem columnOf_map (hc : FDComod.IsComatrix (k := k) c) {T T' : LocallyTrivialTorsor k H}
    (f : T ⟶ T') (m : (M.obj T).module) :
    columnOf α w hb T' ((M.map f).map m) = f.map.toAlgHom ∘ columnOf α w hb T m := by
  refine (hb _).1 ((frameSum_columnOf α w hb T' _).trans ?_)
  refine Eq.trans ?_ (map_toTrivial α w hα hw hb hc T (B := CommAlgCat.of k T'.torsor.A)
    f.map.toAlgHom m)
  have h := LocallyTrivialTorsor.comp_toTrivial f
    (a := (ofBase k H).obj (CommAlgCat.of k T'.torsor.A)) (AlgHom.id k T'.torsor.A)
  exact congrArg (fun g => RingModule.Hom.map g m) ((M.map_comp _ _).symm.trans (congrArg M.map h))

/-- The coordinates are equivariant. -/
theorem columnOf_mem (hc : FDComod.IsComatrix (k := k) c) (T : LocallyTrivialTorsor k H)
    (m : (M.obj T).module) : columnOf α w hb T m ∈ columnSections c T.torsor := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun l => ?_
  have h₁ := map_toTrivial α w hα hw hb hc T (B := CommAlgCat.of k (T.torsor.A ⊗[k] H))
    T.torsor.isAlgebraCoaction.algHom m
  have h₂ := map_frameSum α w hα hw (universalPointMap (CommAlgCat.of k T.torsor.A))
    (columnOf α w hb T m)
  rw [frameSum_columnOf] at h₂
  have h₃ := (hb _).1 (h₁.symm.trans ((congrArg (fun g => RingModule.Hom.map g m)
    ((congrArg M.map (tautologicalMap_comp_universalPointMap T)).symm.trans
      (M.map_comp _ _))).trans h₂))
  refine (congrFun h₃ l).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
  rw [mul_one, one_mul]
  rfl

omit hw hb w in
/-- The tautological map on the algebras of the modules. -/
theorem ring_tautologicalMap (T : LocallyTrivialTorsor k H) (r : (M.obj T).ring) :
    (M.map (tautologicalMap T)).ring.hom r =
      trivialScalars α ((ofBase k H).obj (CommAlgCat.of k T.torsor.A))
        (algebraMap T.base T.torsor.A ((α T).inv.hom r)) := by
  have h := ConcreteCategory.congr_hom (hα (tautologicalMap T)) ((α T).inv.hom r)
  exact (congrArg (M.map (tautologicalMap T)).ring.hom
    (ConcreteCategory.congr_hom (α T).inv_hom_id r)).symm.trans h.symm

omit hw in
/-- The coordinates are linear over the algebra of the module. -/
theorem columnOf_smul (T : LocallyTrivialTorsor k H) (r : (M.obj T).ring) (m : (M.obj T).module) :
    columnOf α w hb T (r • m) = (α T).inv.hom r • columnOf α w hb T m := by
  refine (hb _).1 ((frameSum_columnOf α w hb T _).trans ?_)
  refine (RingModule.Hom.map_smul _ _ _).trans ?_
  refine (congrArg₂ (· • ·) (ring_tautologicalMap α hα T r)
    (frameSum_columnOf α w hb T m).symm).trans ?_
  refine (frameSum_smul α w _ _ _).symm.trans (congrArg (frameSum α w _) (funext fun i => ?_))
  exact (Algebra.smul_def (A := T.torsor.A) _ _).symm

/-- The sections of a module with frames, as columns. -/
def toTorsorColumns (hc : FDComod.IsComatrix (k := k) c) (T : LocallyTrivialTorsor k H) :
    M.obj T ⟶ (torsorColumns c).obj T where
  ring := (α T).inv
  map := AddMonoidHom.mk' (fun m => ⟨columnOf α w hb T m, columnOf_mem α w hα hw hb hc T m⟩)
    fun x y => Subtype.ext (map_add (columnOf α w hb T) x y)
  map_smul r m := Subtype.ext (columnOf_smul α w hα hb T r m)

/-- This is bijective. -/
theorem bijective_toTorsorColumns (hc : FDComod.IsComatrix (k := k) c)
    (hM : ∀ {T T' : LocallyTrivialTorsor k H} (f : T ⟶ T'), f.base.hom.toRingHom.Flat →
      (RingModule.Hom.semilinear (M.map f)).IsSemilinearBaseChange)
    (T : LocallyTrivialTorsor k H) :
    Function.Bijective (toTorsorColumns α w hα hw hb hc T).map := by
  let u := (ofBase k H).obj (CommAlgCat.of k T.torsor.A)
  let φ : (M.obj T).ring →+* T.base := (α T).inv.hom.toRingHom
  let ψ : T.base →+* T.torsor.A := algebraMap T.base T.torsor.A
  have hψ : ψ.FaithfullyFlat := by
    rw [RingHom.faithfullyFlat_algebraMap_iff]
    exact T.torsor.isTorsor.faithfullyFlat
  let χ : T.torsor.A →+* (M.obj ((torsorClassifyingFunctor k H).obj u)).ring :=
    (trivialScalars α u).toRingHom
  have hχ : Function.Bijective χ :=
    (CommAlgCat.algEquivOfIso (α ((torsorClassifyingFunctor k H).obj u))).bijective
  let f : (M.obj T).module →ₛₗ[φ] columnSections c T.torsor :=
    RingModule.Hom.semilinear (toTorsorColumns α w hα hw hb hc T)
  let g : (Fin n → T.torsor.A) →ₛₗ[χ] (M.obj ((torsorClassifyingFunctor k H).obj u)).module :=
    { toFun := frameSum α w u
      map_add' := map_add _
      map_smul' := frameSum_smul α w u }
  have t₁ : RingHomCompTriple φ ψ (ψ.comp φ) := ⟨rfl⟩
  have t₂ : RingHomCompTriple (ψ.comp φ) χ (M.map (tautologicalMap T)).ring.hom.toRingHom :=
    ⟨RingHom.ext fun r => (ring_tautologicalMap α hα T r).symm⟩
  have e : g.comp ((columnIncl c T).comp f : (M.obj T).module →ₛₗ[ψ.comp φ] (Fin n → T.torsor.A)) =
      RingModule.Hom.semilinear (M.map (tautologicalMap T)) :=
    LinearMap.ext fun m => frameSum_columnOf α w hb T m
  have h : f.IsSemilinearBaseChange := by
    refine LinearMap.IsSemilinearBaseChange.of_comp_faithfullyFlat (χ := ψ.comp φ) hψ
      (isSemilinearBaseChange_columnIncl hc T) ?_
    refine LinearMap.IsSemilinearBaseChange.of_comp_bijective (g := g) hχ (hb u) ?_
    rw [e]
    exact hM _ hψ.flat
  exact h.bijective (CommAlgCat.algEquivOfIso (α T).symm).bijective

omit hα in
/-- The coordinates of the vectors of the frame are the standard sections. -/
theorem columnOf_frame (a : TrivialTorsors k H) (i : Fin n) :
    columnOf α w hb ((torsorClassifyingFunctor k H).obj a) (w a i) =
      fun l => (AffineTorsor.trivialisation k H a.base).toAlgHom (antipode k (c l i)) := by
  refine (hb _).1 ((frameSum_columnOf α w hb _ _).trans ?_)
  rw [tautologicalMap_trivial]
  exact hw (coordinateMap a) i

include hb in
/-- **Modules on torsors with frames at the trivial torsors are the sections of a bundle.**  The
isomorphism carries the frames to the standard sections. -/
theorem exists_iso_torsorColumns (hc : FDComod.IsComatrix (k := k) c)
    (hM : ∀ {T T' : LocallyTrivialTorsor k H} (f : T ⟶ T'), f.base.hom.toRingHom.Flat →
      (RingModule.Hom.semilinear (M.map f)).IsSemilinearBaseChange) :
    ∃ τ : M ≅ torsorColumns c, (∀ T, (τ.hom.app T).ring = (α T).inv) ∧
      ∀ (a : TrivialTorsors k H) i,
        (show columnSections c (AffineTorsor.trivial k H a.base) from
          (τ.hom.app ((torsorClassifyingFunctor k H).obj a)).map (w a i)).1 =
            fun l => (AffineTorsor.trivialisation k H a.base).toAlgHom (antipode k (c l i)) := by
  have h : ∀ T, IsIso (toTorsorColumns α w hα hw hb hc T) := fun T => by
    have : IsIso (toTorsorColumns α w hα hw hb hc T).ring :=
      inferInstanceAs (IsIso (α T).inv)
    exact RingModule.isIso_of_bijective _ (bijective_toTorsorColumns α w hα hw hb hc hM T)
  refine ⟨NatIso.ofComponents (fun T => @asIso _ _ _ _ (toTorsorColumns α w hα hw hb hc T) (h T))
    fun {T T'} f => RingModule.Hom.ext ?_ (AddMonoidHom.ext fun m =>
      Subtype.ext (columnOf_map α w hα hw hb hc f m)), fun T => rfl,
    fun a i => columnOf_frame α w hw hb a i⟩
  exact (Iso.comp_inv_eq _).2 (Category.assoc _ _ _ |>.trans
    ((congrArg ((α T).inv ≫ ·) (hα f)).trans ((α T).inv_hom_id_assoc _))).symm

end Frames

end SatakeTheory.CoarseFunctor
