/-
Irreducible modules of a quantum group as parts of one sum of modules.
-/
import Canon.Lemmas.Export.Invariant.WeylProduct
import Canon.Lemmas.QuantumGroup.RestrictedBraidingField
import Canon.Lemmas.QuantumInvariant.DiagramValue.TensorPower
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.QuantumInvariant.HighestWeightUnique
import Canon.Lemmas.Tilting.TwistBalanced

/-!
# Sums of irreducible modules

Let the parameter of a quantum group of finite type be no root of unity.  Its irreducible modules of
given highest weights are parts of one module with a basis, the sum of irreducible modules of
different highest weights.

## Main definitions

* `QuantumGroup.RestrictedUq.piObj X`: the product of finitely many modules of type 1.

## Main results

* `QuantumGroup.RestrictedUq.nonempty_iso_of_isHighestWeightSum`: irreducible modules of the same
  highest weight.
* `QuantumGroup.RestrictedUq.exists_isHighestWeightSum_cover`: some irreducible modules as parts of
  one module.
-/

open CategoryTheory QuantumInvariant IsLinkValue QuantumGroup

universe u v

noncomputable section

namespace QuantumGroup.RestrictedUq

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ}

/-- Irreducible modules of the same highest weight are isomorphic. -/
theorem nonempty_iso_of_isHighestWeightSum (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))} {μ : I → ℤ}
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {b : Module.Basis ι k M.V} {c : Module.Basis κ k N.V}
    (hM : IsHighestWeightSum C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) M.ρ b) fun _ => μ)
    (hN : IsHighestWeightSum C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) N.ρ c) fun _ => μ) :
    Nonempty (M ≅ N) := by
  obtain ⟨T, T', hT, hT', h⟩ := exists_intertwiner_of_isHighestWeightSum C s _ hC hq μ _ hM hN
  refine ⟨Hopf.FDRep.isoOfLinearEquiv (Matrix.toLinOfInv b c hT' hT) fun a => ?_⟩
  have ha : a ∈ (ofUq (RootDatum.rootLattice C) k (s ^ C.index)
      (val_qRoot_sub_val_inv_ne_zero hq)).range := by
    refine (adjoin_E_one_F_one_K hq).ge.trans (Algebra.adjoin_le ?_) trivial
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · exact ⟨_, ofUq_E _ _ _ _ i⟩
    · exact ⟨_, ofUq_F _ _ _ _ i⟩
    · exact ⟨_, ofUq_K _ _ _ _ μ⟩
  obtain ⟨u, rfl⟩ := ha
  refine (LinearMap.toMatrix b c).injective ?_
  have e : LinearMap.toMatrix b c (Matrix.toLinOfInv b c hT' hT).toLinearMap = T :=
    LinearMap.toMatrix_toLin _ _ _
  rw [LinearMap.toMatrix_comp b b c, LinearMap.toMatrix_comp b c c, e]
  exact h u

/-- The product of a finite family of modules of type 1. -/
def piObj {J : Type} [Fintype J] [DecidableEq J]
    (X : J → (typeOne C (s ^ C.index)).FullSubcategory) :
    (typeOne C (s ^ C.index)).FullSubcategory :=
  ⟨{ V := ∀ j, (X j).obj.V, ρ := Export.piAction fun j => (X j).obj.ρ },
    Export.isTypeOne_piAction k _ fun j => (X j).property⟩

section Sum

variable {J : Type} [Fintype J] [DecidableEq J]
  (X : J → (typeOne C (s ^ C.index)).FullSubcategory)

/-- A module as a part of a product. -/
def piInclusion (j : J) : X j ⟶ piObj X :=
  ObjectProperty.homMk ⟨LinearMap.single k (fun j => (X j).obj.V) j, fun a =>
    LinearMap.ext fun x => funext fun l => by
      change Pi.single (M := fun j => (X j).obj.V) j ((X j).obj.ρ a x) l =
        (X l).obj.ρ a (Pi.single (M := fun j => (X j).obj.V) j x l)
      rcases eq_or_ne l j with rfl | h
      · rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]⟩

/-- The projection of a product of modules to one of them. -/
def piProjection (j : J) : piObj X ⟶ X j :=
  ObjectProperty.homMk ⟨LinearMap.proj j, fun _ => rfl⟩

/-- The projection of a product to a factor is the identity on this factor. -/
@[reassoc]
theorem piInclusion_piProjection (j : J) : piInclusion X j ≫ piProjection X j = 𝟙 (X j) :=
  ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext fun x =>
    Pi.single_eq_same (M := fun j => (X j).obj.V) j x))

variable {X} {n : J → ℕ} (b : ∀ j, Module.Basis (Fin (n j)) k (X j).obj.V)

/-- Bases of some modules give a basis of their product. -/
def piBasis : Module.Basis (Σ j, Fin (n j)) k (piObj X).obj.V :=
  Pi.basis b

/-- The matrix of an endomorphism of a product that keeps its factors is block diagonal. -/
theorem toMatrix_piBasis (f : ∀ j, (X j).obj.V →ₗ[k] (X j).obj.V)
    {g : (piObj X).obj.V →ₗ[k] (piObj X).obj.V}
    (h : ∀ (v : ∀ j, (X j).obj.V) j, (g v : ∀ j, (X j).obj.V) j = f j (v j)) :
    LinearMap.toMatrix (piBasis b) (piBasis b) g =
      Matrix.blockDiagonal' fun j => LinearMap.toMatrix (b j) (b j) (f j) := by
  ext ⟨l, x⟩ ⟨l', y⟩
  refine (LinearMap.toMatrix_apply _ _ _ _ _).trans ?_
  have e : (piBasis b).repr (g (piBasis b ⟨l', y⟩)) ⟨l, x⟩ =
      (b l).repr (f l (Pi.single (M := fun j => (X j).obj.V) l' (b l' y) l)) x :=
    (Pi.basis_repr b _ _).trans (congrArg (fun v => (b l).repr v x)
      ((h _ l).trans (congrArg (fun v : ∀ j, (X j).obj.V => f l (v l)) (Pi.basis_apply b _))))
  refine e.trans ?_
  rcases eq_or_ne l l' with rfl | hl
  · rw [Pi.single_eq_same, Matrix.blockDiagonal'_apply_eq, LinearMap.toMatrix_apply]
  · rw [Pi.single_eq_of_ne hl, Matrix.blockDiagonal'_apply_ne _ _ _ hl, map_zero, map_zero,
      Finsupp.zero_apply]

/-- The matrix of the projection of a product to one of its factors. -/
theorem toMatrix_piProjection_piInclusion (j : J) :
    LinearMap.toMatrix (piBasis b) (piBasis b) (piProjection X j ≫ piInclusion X j).hom.1 =
      Matrix.diagonal fun a : Σ j, Fin (n j) => if a.1 = j then 1 else 0 := by
  refine (toMatrix_piBasis b (fun l => if l = j then LinearMap.id else 0) fun v l => ?_).trans ?_
  · change Pi.single (M := fun j => (X j).obj.V) j (v j) l = _
    rcases eq_or_ne l j with rfl | hl
    · rw [Pi.single_eq_same, if_pos rfl]
      rfl
    · rw [Pi.single_eq_of_ne hl, if_neg hl]
      rfl
  · rw [← Matrix.blockDiagonal'_diagonal fun l (_ : Fin (n l)) => if l = j then (1 : k) else 0]
    congr 1
    funext l
    split_ifs
    · rw [LinearMap.toMatrix_id, Matrix.diagonal_one]
    · rw [map_zero, Matrix.diagonal_zero]

/-- The matrix module of a product is the sum of the matrix modules of its factors. -/
theorem uqMatrix_piObj (hζ : ∀ i, (((s ^ C.index) ^ C.d i : kˣ) : k) -
    ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) :
    uqMatrix hζ (piObj X).obj.ρ (piBasis b) =
      blockSum fun j => uqMatrix hζ (X j).obj.ρ (b j) :=
  AlgHom.ext fun u => toMatrix_piBasis b
    (fun j => (X j).obj.ρ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ u))
    (g := (piObj X).obj.ρ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ u)) fun _ _ => rfl

end Sum

/-- **Irreducible modules as parts of one sum.**  Irreducible modules of the highest weights `wt i`
are, up to isomorphism, the parts of one module that is a sum of irreducible modules of different
highest weights. -/
theorem exists_isHighestWeightSum_cover (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {m : ℕ}
    (V : Fin m → (typeOne C (s ^ C.index)).FullSubcategory) (wt : Fin m → I → ℤ) {n : Fin m → ℕ}
    [∀ i, NeZero (n i)] (b : ∀ i, Module.Basis (Fin (n i)) k (V i).obj.V)
    (hV : ∀ i, IsHighestWeightSum C s
      (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) (V i).obj.ρ (b i)) fun _ => wt i) :
    ∃ (M : (typeOne C (s ^ C.index)).FullSubcategory) (N : ℕ)
      (B : Module.Basis (Fin N) k M.obj.V) (col : Fin N → I → ℤ)
      (f : ∀ i, V i ⟶ M) (g : ∀ i, M ⟶ V i),
      IsHighestWeightSum C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) M.obj.ρ B) col ∧
        (∀ i, ∃ a, col a = wt i) ∧ (∀ i, f i ≫ g i = 𝟙 (V i)) ∧
          ∀ i, LinearMap.toMatrix B B (g i ≫ f i).hom.1 =
            Matrix.diagonal fun a => if col a = wt i then 1 else 0 := by
  classical
  let r : Fin m → Fin m := fun i => (⟨i, rfl⟩ : ∃ j, wt j = wt i).choose
  have hr : ∀ i, wt (r i) = wt i := fun i => (⟨i, rfl⟩ : ∃ j, wt j = wt i).choose_spec
  have hr' : ∀ i j, wt i = wt j → r i = r j := fun i j h => by
    simp only [r, h]
  let J := Set.range r
  let X : J → (typeOne C (s ^ C.index)).FullSubcategory := fun j => V j
  let φ : ∀ i, V i ≅ X ⟨r i, i, rfl⟩ := fun i =>
    (typeOne C (s ^ C.index)).isoMk (nonempty_iso_of_isHighestWeightSum hC hq (hV i)
      (hr i ▸ hV (r i))).some
  have hJ : Function.Injective fun j : J => wt j := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ h
    exact Subtype.ext (hr' i j ((hr i).symm.trans (h.trans (hr j))))
  let B := piBasis (X := X) fun j => b j
  let e : (Σ j : J, Fin (n j)) ≃ Fin (Fintype.card (Σ j : J, Fin (n j))) := Fintype.equivFin _
  refine ⟨piObj X, _, B.reindex e, (fun a : Σ j : J, Fin (n j) => wt a.1) ∘ e.symm,
    fun i => (φ i).hom ≫ piInclusion X _, fun i => piProjection X _ ≫ (φ i).inv, ?_, fun i => ?_,
    fun i => by rw [Category.assoc, piInclusion_piProjection_assoc, Iso.hom_inv_id], fun i => ?_⟩
  · have h : uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) (piObj X).obj.ρ (B.reindex e) =
        (Matrix.reindexAlgEquiv k k e : _ →ₐ[k] _).comp (blockSum fun j : J =>
          uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) (V j).obj.ρ (b j)) := by
      rw [← uqMatrix_piObj (X := X) (fun j : J => b j)]
      refine AlgHom.ext fun u => ?_
      ext x y
      exact Hopf.FDRep.toMatrix_reindex_apply _ _ _ _ _
    rw [h]
    exact (isHighestWeightSum_blockSum C s _ hJ fun j => hV j).reindex e
  · exact ⟨e ⟨⟨r i, i, rfl⟩, 0⟩, by simp [hr]⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc]
    ext x y
    refine (Hopf.FDRep.toMatrix_reindex_apply _ _ _ _ _).trans ?_
    refine (congrFun (congrFun (toMatrix_piProjection_piInclusion (X := X) (fun j : J => b j) _) _)
      _).trans ?_
    have hi : ∀ a : J, a = ⟨r i, i, rfl⟩ ↔ wt a = wt i := fun a =>
      hJ.eq_iff.symm.trans (iff_of_eq (congrArg (wt a = ·) (hr i)))
    simp only [Matrix.diagonal_apply, e.symm.injective.eq_iff, hi, Function.comp_apply]

end QuantumGroup.RestrictedUq

end
