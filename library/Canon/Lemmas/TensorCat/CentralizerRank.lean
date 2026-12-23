/-
The rank of a modular category is bounded by a fusion subcategory and its centralizer.
-/
import Canon.Lemmas.ModularData.CentralizerRank
import Canon.Lemmas.TensorCat.CentralizerJoin
import Canon.Lemmas.TensorCat.CentralizerSum
import Canon.Lemmas.TensorCat.FPdimNat
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.PremodularData
import Canon.Lemmas.TensorCat.RankBound

/-!
# The rank of a modular category, a fusion subcategory and its centralizer

Let `P` be a fusion subcategory of a modular category `C` over an algebraically closed field
`k` of characteristic zero and `Q` its centralizer.

* `TensorCat.IsThickMonoidal.isFusionClosed_out`: the classes of the simple objects of a fusion
  subcategory contain the unit class and are closed under the duality and the fusion rule.
* `TensorCat.IsModular.rank_le_of_centralizer_eq`: the category `C` has at most
  `rank(P) rank(Q) FPdim(P ∩ Q)²` classes of simple objects.  The S-matrix and the dimensions
  of the classes of simple objects of `C` are algebraic numbers
  (`TensorCat.IsRibbon.exists_algebraic_isPremodularData`); read in `ℂ` through an embedding of
  the field of the algebraic elements of `k`, they are, with the fusion multiplicities and the
  Frobenius–Perron dimensions, modular data to which the numerical bound
  `ModularData.card_le_card_mul_card_mul_sq` applies: the classes that centralize `P ∩ Q` are
  those occurring in a product of a class of `P` and a class of `Q`
  (`TensorCat.IsModular.centralizer_inf_out_iff`), and they are detected by the S-matrix
  (`TensorCat.IsPremodular.sum_ribbonScalarDim_mul_sMatrix_eq`).
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Closed

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The classes of the simple objects of a fusion subcategory of a fusion category whose simple
objects have scalar endomorphisms contain the unit class and are closed under the duality and
under the fusion rule. -/
theorem IsThickMonoidal.isFusionClosed_out
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (D : ObjectProperty C) [IsThickMonoidal D] :
    ModularData.IsFusionClosed (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
      (SimpleClass.dual k) (SimpleClass.unit k C) (fun a => D a.out) where
  one_mem := by
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    exact prop_of_iso D e.symm D.prop_unit
  dual_mem x hx := by
    let := IsMultitensor.rigidCategory k C
    obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k x (x.outᘁ)
    exact prop_of_iso D e.symm (prop_rightDual_of_split k D hsplit hx)
  mul_mem x y z hx hy h := prop_out_of_finrank_ne_zero k D hsplit (D.prop_tensor hx hy) z h

end Closed

section AlgClosed

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [IsFusion k C]

/-- Let `P` be a fusion subcategory, closed under duals, of a modular category `C` over an
algebraically closed field of characteristic zero, and `Q` its centralizer.  Then `C` has at
most `rank(P) rank(Q) FPdim(P ∩ Q)²` classes of simple objects. -/
theorem IsModular.rank_le_of_centralizer_eq {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsModular k θ) (P Q : ObjectProperty C) [IsThickMonoidal P] [IsThickMonoidal Q]
    (hP : ∀ X : C, P X → P Xᘁ) (hQ : ∀ X : C, Q X → Q Xᘁ) (hPQ : centralizer P = Q) :
    (rank C : ℝ) ≤ Nat.card {a : SimpleClass C // P a.out} *
      Nat.card {a : SimpleClass C // Q a.out} *
        (∑ᶠ a : {a : SimpleClass C // P a.out ∧ Q a.out}, FPdim a.1.out ^ 2) ^ 2 := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hR : IsRibbon θ := hC.1.2
  have hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)) :=
    fun X hX => IsLocallyFinite.bijective_algebraMap_end k X
  have hsplit' := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hPQi : IsThickMonoidal (P ⊓ Q) := IsThickMonoidal.inf P Q
  have hmem : ∀ D : ObjectProperty C,
      (fun a : SimpleClass C => a ∈ Finset.univ.filter fun a => D a.out) = fun a => D a.out :=
    fun D => funext fun a => by simp
  have hA := IsThickMonoidal.isFusionClosed_out k hsplit' P
  have hB := IsThickMonoidal.isFusionClosed_out k hsplit' Q
  have hK' := IsThickMonoidal.isFusionClosed_out k hsplit' (centralizer (P ⊓ Q))
  rw [← hmem] at hA hB hK'
  -- the numbers of the category are algebraic; read them in `ℂ`
  obtain ⟨d, t, S, hd, -, hS, hdata, hdet⟩ := hR.exists_algebraic_isPremodularData k
  have hK : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) := algebraicClosure.isAlgebraic ℚ k
  let φ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hdata' := hdata.map (φ : algebraicClosure ℚ k →+* ℂ)
  have hdet' : IsUnit (S.map (φ : algebraicClosure ℚ k →+* ℂ)).det := by
    have h1 := (hdet hC).map (φ : algebraicClosure ℚ k →+* ℂ)
    rwa [RingHom.map_det] at h1
  have key := ModularData.card_le_card_mul_card_mul_sq (J := SimpleClass C)
    (M := fun x y z => fusionCoeff k x.out y.out z.out) (dualJ := SimpleClass.dual k)
    (oneJ := SimpleClass.unit k C) (S := S.map (φ : algebraicClosure ℚ k →+* ℂ))
    (dJ := fun x => (φ : algebraicClosure ℚ k →+* ℂ) (d x)) (δ := fun x => FPdim x.out)
    (A := Finset.univ.filter fun a => P a.out) (B := Finset.univ.filter fun a => Q a.out)
    (K := Finset.univ.filter fun a => (P ⊓ Q) a.out)
    (K' := Finset.univ.filter fun a => centralizer (P ⊓ Q) a.out)
    hdet' hdata'.hdual hdata'.hN1 hdata'.hfrob hdata'.hcomm hdata'.hassoc hdata'.hS
    hdata'.hsymm hdata'.hone hdata'.hSdual hdata'.hd hdata'.hddual hdata'.hd1
    (FrobeniusPerron.FPdim_out_mul_out k)
    (fun x => FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero _))
    (FrobeniusPerron.FPdim_dual_out k) hA hB hK'
    (fun z => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl)
    (fun z => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hC.centralizer_inf_out_iff k hsplit P Q hP hPQ z]
      exact ⟨fun ⟨a, b, ha, hb, h⟩ => ⟨a, ha, b, hb, h⟩,
        fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ha, hb, h⟩⟩)
    (fun z => by
      -- Müger's lemma in `k`, read in the subfield of the algebraic elements, then in `ℂ`
      have h1 := hC.1.sum_ribbonScalarDim_mul_sMatrix_eq k hsplit (P ⊓ Q)
        (fun X h => ⟨hP X h.1, hQ X h.2⟩) (Finset.univ.filter fun a => (P ⊓ Q) a.out)
        (fun a => by simp) z
      have h2 : ∑ u ∈ Finset.univ.filter (fun a : SimpleClass C => (P ⊓ Q) a.out),
          d u * S z u = if centralizer (P ⊓ Q) z.out then
            d z * ∑ u ∈ Finset.univ.filter (fun a : SimpleClass C => (P ⊓ Q) a.out), d u ^ 2
          else 0 := by
        apply Subtype.coe_injective
        by_cases hz : centralizer (P ⊓ Q) z.out
        · rw [if_pos hz] at h1 ⊢
          push_cast
          simp only [hd, hS]
          exact h1
        · rw [if_neg hz] at h1 ⊢
          push_cast
          simp only [hd, hS]
          exact h1
      have h3 := congrArg (φ : algebraicClosure ℚ k →+* ℂ) h2
      simp only [Matrix.map_apply]
      by_cases hz : centralizer (P ⊓ Q) z.out
      · rw [if_pos hz] at h3
        rw [if_pos (by simpa using hz)]
        simpa only [map_sum, map_mul, map_pow] using h3
      · rw [if_neg hz] at h3
        rw [if_neg (by simpa using hz)]
        simpa only [map_sum, map_mul, map_zero] using h3)
  have h1 : (rank C : ℝ) = Fintype.card (SimpleClass C) := by
    rw [rank, Nat.card_eq_fintype_card]
  have h2 : ∀ D : ObjectProperty C, Nat.card {a : SimpleClass C // D a.out} =
      (Finset.univ.filter fun a : SimpleClass C => D a.out).card := fun D => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h3 : ∑ᶠ a : {a : SimpleClass C // P a.out ∧ Q a.out}, FPdim a.1.out ^ 2 =
      ∑ u ∈ Finset.univ.filter fun a : SimpleClass C => (P ⊓ Q) a.out, FPdim u.out ^ 2 := by
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype (Finset.univ.filter fun a : SimpleClass C => (P ⊓ Q) a.out)
      (p := fun a => P a.out ∧ Q a.out)
      (fun a => by rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
      (fun a => FPdim a.out ^ 2)).symm
  rw [h1, h2 P, h2 Q, h3]
  exact key

end AlgClosed


end TensorCat
