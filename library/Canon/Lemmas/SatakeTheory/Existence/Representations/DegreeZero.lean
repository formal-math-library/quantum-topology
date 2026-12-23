import Canon.Comodule.Monoidal
import Canon.DerivedGeometry.Representation.Equivariant

/-!
# Representations as complexes in degree zero

A finite-dimensional comodule is a complex of comodules in degree zero.  A multilinear map from
comodules to the cycles of degree zero of a complex, compatible with the coactions, is an
equivariant map from these complexes.

## Main definitions and results

* `SatakeTheory.degreeZero V`: the complex.
* `SatakeTheory.degreeZeroMap F`: the map of complexes of a multilinear map, with
  `SatakeTheory.isEquivariant_degreeZeroMap`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- The grading of a vector space that is concentrated in degree zero. -/
def zeroGrading (V : Type u) [AddCommGroup V] [Module k V] (n : ℤ) : Submodule k V :=
  if n = 0 then ⊤ else ⊥

theorem eq_zero_of_mem_zeroGrading {V : Type u} [AddCommGroup V] [Module k V] {n : ℤ} (hn : n ≠ 0)
    {v : V} (hv : v ∈ zeroGrading (k := k) V n) : v = 0 := by
  rwa [zeroGrading, if_neg hn, Submodule.mem_bot] at hv

theorem isInternal_zeroGrading (V : Type u) [AddCommGroup V] [Module k V] :
    DirectSum.IsInternal (zeroGrading (k := k) V) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
    (eq_top_iff.2 (le_iSup_of_le 0 (by simp [zeroGrading])))
  by_cases hi : i = 0
  · have : ⨆ (j : ℤ) (_ : j ≠ i), zeroGrading (k := k) V j = ⊥ := by
      simp only [iSup_eq_bot]
      intro j hj
      simp [zeroGrading, show j ≠ 0 from hi ▸ hj]
    rw [this]
    exact disjoint_bot_right
  · simp [zeroGrading, hi]

/-- A representation as a complex in degree zero. -/
abbrev degreeZero (V : FDComod.{u, u} k H) : ComoduleComplex k H where
  toComod := V.toComod
  deg := zeroGrading V.carrier
  isInternal := isInternal_zeroGrading V.carrier
  coact_mem {n v} hv := by
    by_cases hn : n = 0
    · exact LinearMap.rTensor_surjective H (fun w => ⟨⟨w, by simp [zeroGrading, hn]⟩, rfl⟩) _
    · rw [eq_zero_of_mem_zeroGrading hn hv, map_zero]
      exact zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d := Limits.comp_zero

/-- A homogeneous element of degree other than zero vanishes. -/
theorem val_eq_zero {V : FDComod.{u, u} k H} {x : (degreeZero V).toDGModule.Homog}
    (hx : x.degree ≠ 0) : (x.val : V.carrier) = 0 :=
  eq_zero_of_mem_zeroGrading hx x.mem

/-- A vector of a representation, as one of degree zero. -/
def toZero (V : FDComod.{u, u} k H) : V.carrier →ₗ[k] (degreeZero V).deg 0 :=
  LinearMap.codRestrict _ LinearMap.id fun v => by simp [zeroGrading]

variable {p : ℕ} {V : Fin p → FDComod.{u, u} k H} {S : Finset (Fin p)} {N : ComoduleComplex k H}

/-- The elements at the positions of `S` of a tuple of homogeneous elements. -/
def valuesAt (S : Finset (Fin p)) (x : ∀ a, (degreeZero (V a)).toDGModule.Homog)
    (a : {a // a ∈ S}) : (V a.1).carrier :=
  (x a.1).val

theorem valuesAt_slot (x : ∀ a, (degreeZero (V a)).toDGModule.Homog) {a : Fin p} (ha : a ∈ S)
    (y : (degreeZero (V a)).toDGModule.Homog) [DecidableEq {a // a ∈ S}] :
    valuesAt S (DGModule.slot x a y) = Function.update (valuesAt S x) ⟨a, ha⟩ y.val := by
  funext b
  by_cases hb : b = ⟨a, ha⟩
  · subst hb
    rw [Function.update_self, valuesAt, DGModule.slot, Function.update_self]
  · rw [Function.update_of_ne hb, valuesAt, DGModule.slot,
      Function.update_of_ne fun h => hb (Subtype.ext h)]
    rfl

/-- A multilinear map on vectors with values in the cycles of degree zero of a complex, as a map
of complexes. -/
def degreeZeroMap (φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj)
    (F : _root_.MultilinearMap k (fun a : {a // a ∈ S} => (V a.1).carrier) N.toComod.carrier)
    (hF : ∀ v, F v ∈ N.deg 0) (hd : ∀ v, N.diff (F v) = 0) :
    DerivedGeometry.MultilinearMap φ (fun a => (degreeZero (V a)).toDGModule) S N.toDGModule where
  toFun x := F (valuesAt S x)
  mem' x := by
    by_cases h : ∀ a ∈ S, (x a).degree = 0
    · rw [Finset.sum_eq_zero h]
      exact hF _
    · obtain ⟨a, ha, hne⟩ := not_forall₂.1 h
      exact (F.map_coord_zero (m := valuesAt S x) ⟨a, ha⟩ (val_eq_zero hne)).symm ▸ zero_mem _
  congr' h := congrArg F (funext fun a => congrArg DGModule.Homog.val (h a.1 a.2))
  map_add' {a} ha x n u v hu hv := by
    classical
    rw [valuesAt_slot x ha, valuesAt_slot x ha, valuesAt_slot x ha]
    exact F.map_update_add _ _ _ _
  map_smul' {a} ha x e r hr := by
    classical
    rw [valuesAt_slot x ha]
    have hr' : φ.toAlgHom r = r := AlgHom.commutes φ.toAlgHom r
    have h := F.map_update_smul (valuesAt S x) ⟨a, ha⟩ r (valuesAt S x ⟨a, ha⟩)
    rw [Function.update_eq_self] at h
    refine Eq.trans h ?_
    by_cases he : e = 0
    · rw [he, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, hr']
    · rw [eq_zero_of_mem_groundDeg k he hr, map_zero]
      simp
  d_apply' x := by
    classical
    refine (hd _).trans (Finset.sum_eq_zero fun a ha => ?_).symm
    rw [valuesAt_slot x ha]
    exact (congrArg _ (F.map_coord_zero ⟨a, ha⟩ (Function.update_self _ _ _))).trans
      (smul_zero _)

/-- A multilinear map is equivariant if the coaction on its values is its extension applied to the
coactions on the inputs. -/
theorem isEquivariant_degreeZeroMap {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
    {F : _root_.MultilinearMap k (fun a : {a // a ∈ S} => (V a.1).carrier) N.toComod.carrier}
    (hF : ∀ v, F v ∈ N.deg 0) (hd : ∀ v, N.diff (F v) = 0)
    (G : _root_.MultilinearMap k (fun a : {a // a ∈ S} => (V a.1).carrier ⊗[k] H)
      (N.toComod.carrier ⊗[k] H))
    (hG : ∀ v (r : {a // a ∈ S} → H), (G fun a => v a ⊗ₜ[k] r a) = F v ⊗ₜ[k] ∏ a, r a)
    (h : ∀ v, N.toComod.coact (F v) = G fun a => (V a.1).coact (v a)) :
    IsEquivariant (M := fun a => degreeZero (V a)) (degreeZeroMap φ F hF hd) := by
  classical
  intro x E hE
  have hc : (fun a => (V a.1).coact (valuesAt S x a)) =
      fun a => ∑ i, (((E a).2 i).1.1 : (V a.1).carrier) ⊗ₜ[k] ((E a).2 i).2 := funext fun a => by
    refine (hE a).trans ?_
    rw [Expansion.toTensor, map_sum]
    rfl
  refine (h (valuesAt S x)).trans ?_
  rw [hc, G.map_sum, valueOnExpansions]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine (hG _ _).trans (congrArg (· ⊗ₜ[k] _) (congrArg F (funext fun a => ?_)))
  rw [valuesAt, replaceAt_of_mem _ _ a.2]

end SatakeTheory
