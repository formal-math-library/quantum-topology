import Canon.WFoam.ChordSKTG

/-!
# Maps of knotted trivalent graphs that commute with the operations

A family of sequences, one for every signed knotted trivalent graph, with values in one module
intertwines the operations in degree `m` when in that degree it turns an operation with one input
into a linear map and one with two inputs into the sum over the splittings of `m` of a bilinear
map. The linear extension to formal combinations then does the same.

## Main results

* `WFoamB.SKTG.Intertwines.extend_unary`, `WFoamB.SKTG.Intertwines.extend_binary`.
* `WFoamB.IsHomomorphicExpansionU.intertwines`: a homomorphic expansion intertwines the
  operations on chord diagrams.
-/

namespace AlgStructure

variable {S : AlgSignature} {O : AlgStructure S} {K : Type*} [CommRing K] {W : Type*}
  [AddCommGroup W] [Module K W]

/-- The linear extension on an operation applied to combinations. -/
theorem extend_opLin (F : ∀ α, O.Obj α → ℕ → W) (β : S.Op)
    (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ K) (m : ℕ) :
    O.extend K F (S.cod β) (O.opLin K β f) m =
      ∑ a ∈ Fintype.piFinset (fun i => (f i).support),
        (∏ i, f i (a i)) • F (S.cod β) (O.op β a) m := by
  refine (Finsupp.linearCombination_apply K (v := fun x => F (S.cod β) x m) _).symm.trans ?_
  simp [opLin, map_sum]

end AlgStructure

namespace WFoamB

namespace SKTG

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-- The operation symbols with two inputs. -/
abbrev Sym₂ : Type :=
  {j : Op₂ × Kind × Kind // Applies j.1 j.2.1 j.2.2}

/-- The family `F` turns the operations into `U` and `B` in degree `m`. -/
structure Intertwines (U : Op₁ × Kind → W →ₗ[K] W) (B : Sym₂ → W →ₗ[K] W →ₗ[K] W)
    (F : ∀ α, sKTG.Obj α → ℕ → W) (m : ℕ) : Prop where
  /-- An operation with one input. -/
  unary : ∀ i a, F (sKTGSig.cod (Sum.inl i)) (sKTG.op (Sum.inl i) a) m =
    U i (F i.2 (a ⟨0, Nat.zero_lt_one⟩) m)
  /-- An operation with two inputs. -/
  binary : ∀ j a, F (sKTGSig.cod (Sum.inr j)) (sKTG.op (Sum.inr j) a) m =
    ∑ t ∈ Finset.antidiagonal m,
      B j (F j.1.2.1 (a ⟨0, Nat.zero_lt_two⟩) t.1) (F j.1.2.2 (a ⟨1, Nat.one_lt_two⟩) t.2)

variable {U : Op₁ × Kind → W →ₗ[K] W} {B : Sym₂ → W →ₗ[K] W →ₗ[K] W}
  {F : ∀ α, sKTG.Obj α → ℕ → W} {m : ℕ}

/-- The linear extension turns an operation with one input into `U`. -/
theorem Intertwines.extend_unary (h : Intertwines U B F m) (i : Op₁ × Kind)
    (f : ∀ l : Fin (sKTGSig.dom (Sum.inl i)).length,
      sKTG.Obj ((sKTGSig.dom (Sum.inl i)).get l) →₀ K) :
    sKTG.extend K F _ (sKTG.opLin K (Sum.inl i) f) m =
      U i (sKTG.extend K F i.2 (f ⟨0, Nat.zero_lt_one⟩) m) := by
  classical
  refine (AlgStructure.extend_opLin F _ f m).trans ?_
  refine Eq.trans ?_ (map_finsuppSum (U i) _ _).symm
  refine Finset.sum_bij' (fun a _ => a ⟨0, Nat.zero_lt_one⟩)
    (fun x _ => fun l => match l with | ⟨0, _⟩ => x) ?_ ?_ ?_ ?_ ?_
  · exact fun a ha => Fintype.mem_piFinset.1 ha _
  · exact fun x hx => Fintype.mem_piFinset.2 fun l => match l with | ⟨0, _⟩ => hx
  · exact fun a _ => funext fun l => match l with | ⟨0, _⟩ => rfl
  · exact fun x _ => rfl
  · intro a _
    exact (congrArg₂ (· • ·) (Finset.prod_singleton _ _) (h.unary i a)).trans
      (map_smul (U i) _ _).symm

/-- The linear extension turns an operation with two inputs into `B`. -/
theorem Intertwines.extend_binary (h : Intertwines U B F m) (j : Sym₂)
    (f : ∀ l : Fin (sKTGSig.dom (Sum.inr j)).length,
      sKTG.Obj ((sKTGSig.dom (Sum.inr j)).get l) →₀ K) :
    sKTG.extend K F _ (sKTG.opLin K (Sum.inr j) f) m = ∑ t ∈ Finset.antidiagonal m,
      B j (sKTG.extend K F j.1.2.1 (f ⟨0, Nat.zero_lt_two⟩) t.1)
        (sKTG.extend K F j.1.2.2 (f ⟨1, Nat.one_lt_two⟩) t.2) := by
  classical
  refine (AlgStructure.extend_opLin F _ f m).trans ?_
  simp only [AlgStructure.extend, Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  refine Eq.trans ?_ Finset.sum_comm
  refine Eq.trans ?_ (Finset.sum_congr rfl fun x _ => Finset.sum_comm)
  refine Eq.trans ?_ (Finset.sum_product_right' _ _ _)
  refine Finset.sum_bij' (fun a _ => (a ⟨0, Nat.zero_lt_two⟩, a ⟨1, Nat.one_lt_two⟩))
    (fun x _ => fun l => match l with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2) ?_ ?_ ?_ ?_ ?_
  · exact fun a ha => Finset.mem_product.2
      ⟨Fintype.mem_piFinset.1 ha _, Fintype.mem_piFinset.1 ha _⟩
  · exact fun x hx => Fintype.mem_piFinset.2 fun l => match l with
      | ⟨0, _⟩ => (Finset.mem_product.1 hx).1
      | ⟨1, _⟩ => (Finset.mem_product.1 hx).2
  · exact fun a _ => funext fun l => match l with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · exact fun x _ => rfl
  · intro a _
    rw [show F (sKTGSig.cod (Sum.inr j)) (sKTG.op (Sum.inr j) a) m = _ from h.binary j a,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => congrArg₂ (· • ·) ?_ rfl
    rw [mul_comm]
    exact Fin.prod_univ_two _

end SKTG

namespace IsHomomorphicExpansionU

variable {K : Type*} [Field K] {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}

/-- A homomorphic expansion intertwines the operations on chord diagrams. -/
theorem intertwines (hZ : IsHomomorphicExpansionU K Z) (m : ℕ) :
    SKTG.Intertwines (fun i => ChordSpace.aux K i.1) (fun j => ChordSpace.bin K j.1.1)
      (fun α x m => (Z α x m).1) m :=
  ⟨fun i a => congrArg Subtype.val (congrFun (hZ.2 (Sum.inl i) a) m),
    fun j a => congrArg Subtype.val (congrFun (hZ.2 (Sum.inr j) a) m)⟩

end IsHomomorphicExpansionU

end WFoamB
