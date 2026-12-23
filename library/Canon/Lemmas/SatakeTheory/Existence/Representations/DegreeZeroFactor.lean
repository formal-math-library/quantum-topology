import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.OperatorCategory
import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZero

/-!
# Maps out of representations in degree zero

Let a multilinear map of representations be universal among multilinear maps of vector spaces.
Then every equivariant multilinear map of the representations in degree zero to a complex of
comodules factors through it.

## Main definitions and results

* `SatakeTheory.IsTensorMap F`: a universal multilinear map.
* `SatakeTheory.exists_linear_factor`: the factor.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- A multilinear map is universal. -/
structure IsTensorMap {ι : Type} {V : ι → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    {T : Type u} [AddCommGroup T] [Module k T] (F : _root_.MultilinearMap k V T) : Prop where
  exists_lift {U : Type u} [AddCommGroup U] [Module k U] (g : _root_.MultilinearMap k V U) :
    ∃ L : T →ₗ[k] U, ∀ v, L (F v) = g v
  ext {U : Type u} [AddCommGroup U] [Module k U] {L L' : T →ₗ[k] U}
    (h : ∀ v, L (F v) = L' (F v)) : L = L'

variable {p : ℕ} {V : Fin p → FDComod.{u, u} k H} {S : Finset (Fin p)} {T : FDComod.{u, u} k H}
  {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj} {N : ComoduleComplex k H}

/-- An equivariant multilinear map on vectors of degree zero. -/
def onZero (f : DerivedGeometry.MultilinearMap φ (fun a => (degreeZero (V a)).toDGModule) S
    N.toDGModule) :
    _root_.MultilinearMap k (fun a : {a // a ∈ S} => (V a.1).carrier) N.toComod.carrier :=
  (evalAt (M := fun a => degreeZero (V a)) f fun _ => 0).compLinearMap fun a => toZero (V a.1)

/-- The values on vectors of degree zero. -/
theorem toFun_eq_onZero (f : DerivedGeometry.MultilinearMap φ
    (fun a => (degreeZero (V a)).toDGModule) S N.toDGModule)
    (x : ∀ a, (degreeZero (V a)).toDGModule.Homog) (hx : ∀ a ∈ S, (x a).degree = 0) :
    f.toFun x = onZero f (valuesAt S x) := by
  refine f.congr' fun a ha => ?_
  rw [fillTuple_of_mem _ _ ha]
  exact DGModule.Homog.ext (hx a ha) rfl

/-- The values on vectors of degree zero are cycles. -/
theorem diff_onZero (f : DerivedGeometry.MultilinearMap φ (fun a => (degreeZero (V a)).toDGModule) S
    N.toDGModule) (v : ∀ a : {a // a ∈ S}, (V a.1).carrier) : N.diff (onZero f v) = 0 := by
  classical
  refine (ComoduleComplex.diff_evalAt (fun a => degreeZero (V a)) S f _ _).trans
    (Finset.sum_eq_zero fun a _ => ?_)
  refine (congrArg _ (_root_.MultilinearMap.map_coord_zero _ a ?_)).trans (smul_zero _)
  refine Subtype.ext ?_
  simp [ComoduleComplex.lowerMap]

/-- The coaction on vectors of degree zero. -/
theorem coact_toZero (V : FDComod.{u, u} k H) (v : V.carrier) :
    ((degreeZero V).piece 0).coact (toZero V v) = (toZero V).rTensor H (V.coact v) := by
  refine (degreeZero V).injective_rTensor_subtype 0 ?_
  rw [ComoduleComplex.rTensor_subtype_piece_coact, ← LinearMap.rTensor_comp_apply]
  exact (LinearMap.rTensor_id_apply _ _ _).symm

/-- **An equivariant multilinear map to a complex factors** through the universal one. -/
theorem exists_linear_factor
    {F : _root_.MultilinearMap k (fun a : {a // a ∈ S} => (V a.1).carrier) T.carrier}
    (hF : IsTensorMap F)
    {G : _root_.MultilinearMap k (fun a : {a // a ∈ S} => (V a.1).carrier ⊗[k] H)
      (T.carrier ⊗[k] H)}
    (hG : ∀ v (r : {a // a ∈ S} → H), (G fun a => v a ⊗ₜ[k] r a) = F v ⊗ₜ[k] ∏ a, r a)
    (hT : ∀ v, T.coact (F v) = G fun a => (V a.1).coact (v a))
    (f : DerivedGeometry.MultilinearMap φ (fun a => (degreeZero (V a)).toDGModule) S N.toDGModule)
    (hf : IsEquivariant (M := fun a => degreeZero (V a)) f) :
    ∃ L : T.carrier →ₗ[k] N.toComod.carrier, (∀ t, L t ∈ N.deg 0) ∧ (∀ t, N.diff (L t) = 0) ∧
      (∀ t, N.toComod.coact (L t) = L.rTensor H (T.coact t)) ∧
        ∀ v, L (F v) = onZero f v := by
  have hmem : ∀ v, onZero f v ∈ N.deg 0 := fun v => by
    have h := toFun_fillTuple_mem (M := fun a => degreeZero (V a)) f (fun _ => 0)
      fun a => toZero (V a.1) (v a)
    rwa [Finset.sum_const_zero] at h
  obtain ⟨L, hL⟩ := hF.exists_lift ((onZero f).codRestrict (N.deg 0) hmem)
  have hL' : ∀ v, (L (F v)).1 = onZero f v := fun v => congrArg Subtype.val (hL v)
  refine ⟨(N.deg 0).subtype ∘ₗ L, fun t => (L t).2, fun t => ?_, fun t => ?_, hL'⟩
  · exact LinearMap.congr_fun (hF.ext (L := N.diff ∘ₗ (N.deg 0).subtype ∘ₗ L) (L' := 0)
      fun v => (congrArg N.diff (hL' v)).trans (diff_onZero f v)) t
  · refine LinearMap.congr_fun (hF.ext (L := N.toComod.coact ∘ₗ (N.deg 0).subtype ∘ₗ L)
      (L' := ((N.deg 0).subtype ∘ₗ L).rTensor H ∘ₗ T.coact) fun v => ?_) t
    refine (congrArg N.toComod.coact (hL' v)).trans ((((isEquivariant_iff f).1 hf _ _).trans
      (congrArg _ (funext fun a => coact_toZero (V a.1) (v a)))).trans ?_)
    refine (congrFun (congrArg DFunLike.coe (_root_.MultilinearMap.ext_tmul
      (f := (evalTensor (M := fun a => degreeZero (V a)) f (fun _ => 0) H).compLinearMap
        fun a => (toZero (V a.1)).rTensor H)
      (g := (((N.deg 0).subtype ∘ₗ L).rTensor H).compMultilinearMap G) fun w r => ?_)) _).trans
      (congrArg (((N.deg 0).subtype ∘ₗ L).rTensor H) (hT v)).symm
    refine (evalTensor_tmul (M := fun a => degreeZero (V a)) f (fun _ => 0) H
      (fun a => toZero (V a.1) (w a)) r).trans ?_
    refine Eq.trans ?_ (congrArg (((N.deg 0).subtype ∘ₗ L).rTensor H) (hG w r)).symm
    exact congrArg (· ⊗ₜ[k] _) (hL' w).symm

end SatakeTheory
