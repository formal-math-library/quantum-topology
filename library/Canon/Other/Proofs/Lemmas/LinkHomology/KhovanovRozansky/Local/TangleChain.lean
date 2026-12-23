import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerTangle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.StateChain
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedLinkDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairOperators
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations

/-!
# Chains of a tangle inside a marked diagram

The chains of a marked tangle code inside a marked diagram map to those of the diagram: a
resolution and a set of rows go to their images, with the signs of the reorderings. This
intertwines the terms of the differentials at the rows and crossings of the tangle with those at
their images.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

/-! ### Chains on an image of rows -/

section Push

variable {R R' : Type*} [CommRing R] [CommRing R'] {m m' : ℕ}

/-- The chains on the sets of rows sent to those on their images under an embedding. -/
def pushChain (φ : R →+* R') (e : Fin m ↪ Fin m') :
    (Finset (Fin m) → R) →ₛₗ[φ] (Finset (Fin m') → R') where
  toFun v := ∑ S, Pi.single (S.map e) (embeddingSign e S * φ (v S))
  map_add' v w := by
    simp only [Pi.add_apply, map_add, mul_add, Pi.single_add, Finset.sum_add_distrib]
  map_smul' r v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Pi.single_smul', Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    exact congrArg _ (by ring)

variable (φ : R →+* R') (e : Fin m ↪ Fin m')

lemma pushChain_apply_map (v : Finset (Fin m) → R) (S : Finset (Fin m)) :
    pushChain φ e v (S.map e) = embeddingSign e S * φ (v S) := by
  show (∑ T : Finset (Fin m), (Pi.single (T.map e) _ : Finset (Fin m') → R')) (S.map e) = _
  rw [Finset.sum_apply, Finset.sum_eq_single S (fun (T : Finset (Fin m)) _ hT => Pi.single_eq_of_ne
    (fun h => hT (Finset.map_injective _ h).symm) _) (by simp), Pi.single_eq_same]

lemma pushChain_apply_of_forall_ne (v : Finset (Fin m) → R) {T : Finset (Fin m')}
    (hT : ∀ S : Finset (Fin m), S.map e ≠ T) : pushChain φ e v T = 0 := by
  show (∑ S : Finset (Fin m), (Pi.single (S.map e) _ : Finset (Fin m') → R')) T = _
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun (S : Finset (Fin m)) _ => Pi.single_eq_of_ne (hT S).symm _

/-- The operator of a row goes to that of its image. -/
lemma koszulTerm_pushChain {a b : Fin m → R} {a' b' : Fin m' → R'} {i : Fin m}
    (ha : a' (e i) = φ (a i)) (hb : b' (e i) = φ (b i)) (v : Finset (Fin m) → R) :
    koszulTerm a' b' (e i) (pushChain φ e v) = pushChain φ e (koszulTerm a b i v) := by
  funext T
  by_cases h : ∃ S : Finset (Fin m), S.map e = T
  · obtain ⟨S, rfl⟩ := h
    rw [pushChain_apply_map]
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, symmDiff_map_embedding,
      pushChain_apply_map, Finset.mem_map', map_mul, apply_ite φ, map_koszulSign, ha, hb]
    linear_combination ((if i ∈ S then φ (a i) else φ (b i)) * φ (v (symmDiff S {i}))) *
      embeddingSign_symmDiff (R := R') e S i
  · push Not at h
    rw [pushChain_apply_of_forall_ne φ e _ h]
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk]
    rw [pushChain_apply_of_forall_ne φ e _ fun S hS => h (symmDiff S {i}) ?_, mul_zero]
    rw [← symmDiff_map_embedding, hS, symmDiff_assoc, symmDiff_self, symmDiff_bot]

end Push

namespace TangleEmbedding

variable {D : LinkDiagram} {b : ℕ} {T : VirtualTangleDiagram b} {μ : LinkMarking D}
  {ν : Marking T} (ι : TangleEmbedding μ ν) (n : ℕ)

lemma row_pairRow (x : Fin T.numCrossings) (t : Fin 2) :
    ι.row (PairMap.row x t) = PairMap.row (ι.crossing x) t :=
  ι.row_crossing x t

lemma eval_cornerVariable (x : Fin T.numCrossings) (k : Fin 4) :
    μ.cornerVariable (ι.crossing x) k = ι.eval (ν.cornerVariable x k) := by
  show μ.slotVariable _ = ι.eval (ν.slotVariable _)
  rw [show (VirtualTangleDiagram.ofLinkDiagram D).isPositive (ι.crossing x) = T.isPositive x from
    ι.isPositive_crossing x]
  exact ι.slotVariable_crossing x _

variable {s : Finset (Fin D.numCrossings)} {t : Finset (Fin T.numCrossings)}

lemma first_row_eq (h : ∀ x, ι.crossing x ∈ s ↔ x ∈ t) (r : Fin ν.numRows) :
    μ.first n s (ι.row r) = ι.eval (ν.first n t r) := by
  induction r using Fin.addCases with
  | left q =>
    obtain ⟨⟨x, u⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [show Fin.castAdd _ (finProdFinEquiv (x, u)) = PairMap.row x u from rfl, ι.row_pairRow,
      Marking.first_row]
    refine Eq.trans (Marking.first_row μ n s (ι.crossing x) u) ?_
    simp only [ι.eval_cornerVariable]
    split_ifs with hs ht ht
    · fin_cases u <;> simp [wideEdgeFirst, wideEdgeSecond, map_powerSumDiffSum,
          map_powerSumDiffProd]
    · exact absurd ((h x).1 hs) ht
    · exact absurd ((h x).2 ht) hs
    · fin_cases u <;> simp [map_arcPolynomial]
  | right q =>
    rw [ι.row_arc]
    simp only [Marking.first, Fin.append_right, ι.arcs_get_arc]
    exact (map_arcPolynomial ι.eval n _ _).symm

lemma second_row_eq (h : ∀ x, ι.crossing x ∈ s ↔ x ∈ t) (r : Fin ν.numRows) :
    μ.second s (ι.row r) = ι.eval (ν.second t r) := by
  induction r using Fin.addCases with
  | left q =>
    obtain ⟨⟨x, u⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [show Fin.castAdd _ (finProdFinEquiv (x, u)) = PairMap.row x u from rfl, ι.row_pairRow,
      Marking.second_row]
    refine Eq.trans (Marking.second_row μ s (ι.crossing x) u) ?_
    simp only [ι.eval_cornerVariable]
    split_ifs with hs ht ht
    · fin_cases u <;> simp
    · exact absurd ((h x).1 hs) ht
    · exact absurd ((h x).2 ht) hs
    · fin_cases u <;> simp
  | right q =>
    rw [ι.row_arc]
    simp only [Marking.second, Fin.append_right, ι.arcs_get_arc, map_sub]
    rfl

lemma neighbourMap_pushChain (h : ∀ x, ι.crossing x ∈ s ↔ x ∈ t) (x : Fin T.numCrossings)
    (v : Finset (Fin ν.numRows) → ν.Ring) :
    μ.neighbourMap n s (ι.crossing x) (pushChain ι.eval ι.row v) =
      pushChain ι.eval ι.row (ν.neighbourMap n t x v) := by
  refine (PairMap.map_intertwine ι.eval (pushChain ι.eval ι.row)
    (fun a a₁ a' a₁' u u' f => ?_) _ (fun p => ?_) v).symm
  · have key : ∀ (c d : ν.Ring) (w : Fin 2) (g : Finset (Fin ν.numRows) → ν.Ring),
        koszulTerm (fun _ => ι.eval c) (fun _ => ι.eval d) (PairMap.row (ι.crossing x) w)
          (pushChain ι.eval ι.row g) =
            pushChain ι.eval ι.row (koszulTerm (fun _ => c) (fun _ => d) (PairMap.row x w) g) :=
      fun c d w g => ι.row_pairRow x w ▸ koszulTerm_pushChain ι.eval ι.row rfl rfl g
    simp only [twoRowOperator, LinearMap.comp_apply]
    exact (key a a₁ u _).symm.trans (congrArg _ (key a' a₁' u' f).symm)
  · refine Matrix.ext fun i j => ?_
    simp only [ι.eval_cornerVariable]
    split_ifs with hs ht ht
    · fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [chiZero, map_crossCoeff]
    · exact absurd ((h x).1 hs) ht
    · exact absurd ((h x).2 ht) hs
    · fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [chiOne, map_crossCoeff]

/-- The chains of the tangle as chains of the diagram. -/
def extend : ν.StateChain →+ μ.Chain :=
  AddMonoidHom.mk' (fun v => ∑ t, Pi.single (t.map ι.crossing)
      ((embeddingSign ι.crossing t : μ.Ring) • pushChain ι.eval ι.row (v t))) fun v w => by
    simp only [Pi.add_apply, map_add, smul_add, Pi.single_add, Finset.sum_add_distrib]

lemma extend_apply_map (v : ν.StateChain) (t : Finset (Fin T.numCrossings)) :
    ι.extend v (t.map ι.crossing) =
      (embeddingSign ι.crossing t : μ.Ring) • pushChain ι.eval ι.row (v t) := by
  show (∑ t' : Finset (Fin T.numCrossings), (Pi.single (t'.map ι.crossing) _ : μ.Chain))
    (t.map ι.crossing) = _
  rw [Finset.sum_apply, Finset.sum_eq_single t (fun (t' : Finset (Fin T.numCrossings)) _ ht =>
      Pi.single_eq_of_ne
    (fun h => ht (Finset.map_injective _ h).symm) _) (by simp), Pi.single_eq_same]

lemma extend_apply_of_forall_ne (v : ν.StateChain) {s : Finset (Fin D.numCrossings)}
    (hs : ∀ t : Finset (Fin T.numCrossings), t.map ι.crossing ≠ s) : ι.extend v s = 0 := by
  show (∑ t : Finset (Fin T.numCrossings), (Pi.single (t.map ι.crossing) _ : μ.Chain)) s = _
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun (t : Finset (Fin T.numCrossings)) _ =>
      Pi.single_eq_of_ne (hs t).symm _

/-- Multiplication by the polynomials of the tangle. -/
lemma extend_smul (P : ν.Ring) (v : ν.StateChain) :
    ι.extend (P • v) = ι.eval P • ι.extend v := by
  funext s
  by_cases h : ∃ t : Finset (Fin T.numCrossings), t.map ι.crossing = s
  · obtain ⟨t, rfl⟩ := h
    rw [Pi.smul_apply, ι.extend_apply_map, ι.extend_apply_map, Pi.smul_apply, map_smulₛₗ,
      smul_comm]
  · push Not at h
    rw [Pi.smul_apply, ι.extend_apply_of_forall_ne _ h, ι.extend_apply_of_forall_ne _ h, smul_zero]

/-- The term of a differential at a row of the tangle. -/
lemma rowTerm_extend (v : ν.StateChain) (r : Fin ν.numRows) (s : Finset (Fin D.numCrossings)) :
    koszulTerm (μ.first n s) (μ.second s) (ι.row r) (ι.extend v s) =
      ι.extend (fun t => koszulTerm (ν.first n t) (ν.second t) r (v t)) s := by
  by_cases h : ∃ t : Finset (Fin T.numCrossings), t.map ι.crossing = s
  · obtain ⟨t, rfl⟩ := h
    rw [ι.extend_apply_map, ι.extend_apply_map, map_smul,
      koszulTerm_pushChain ι.eval ι.row (ι.first_row_eq n (fun x => Finset.mem_map' _) r)
        (ι.second_row_eq (fun x => Finset.mem_map' _) r)]
  · push Not at h
    rw [ι.extend_apply_of_forall_ne _ h, ι.extend_apply_of_forall_ne _ h, map_zero]

lemma edgeSign_map (t : Finset (Fin T.numCrossings)) (x : Fin T.numCrossings) :
    (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) (t.map ι.crossing) (ι.crossing x) :
        μ.Ring) * embeddingSign ι.crossing (symmDiff t {x}) =
      embeddingSign ι.crossing t * (Marking.edgeSign T t x : μ.Ring) := by
  have h := embeddingSign_symmDiff (R := μ.Ring) ι.crossing t x
  simp only [koszulSign] at h
  simp only [Marking.edgeSign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact h

/-- The term of the cube at a crossing of the tangle. -/
lemma crossingTerm_extend (v : ν.StateChain) (x : Fin T.numCrossings)
    (s : Finset (Fin D.numCrossings)) :
    (if (ι.crossing x ∈ s ↔ D.isPositive (ι.crossing x) = false) then
      Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) s (ι.crossing x) •
        μ.neighbourMap n s (ι.crossing x) (ι.extend v (symmDiff s {ι.crossing x})) else 0) =
      ι.extend (fun t => if Marking.EndsAt T t x then
        Marking.edgeSign T t x • ν.neighbourMap n t x (v (symmDiff t {x})) else 0) s := by
  by_cases h : ∃ t : Finset (Fin T.numCrossings), t.map ι.crossing = s
  · obtain ⟨t, rfl⟩ := h
    have he : (ι.crossing x ∈ t.map ι.crossing ↔ D.isPositive (ι.crossing x) = false) ↔
        Marking.EndsAt T t x :=
      iff_congr (Finset.mem_map' _) (by rw [ι.isPositive_crossing x])
    rw [ι.extend_apply_map, symmDiff_map_embedding, ι.extend_apply_map]
    by_cases hx : Marking.EndsAt T t x
    · rw [if_pos (he.2 hx), if_pos hx, map_smul,
        ι.neighbourMap_pushChain n (fun _ => Finset.mem_map' _), map_zsmul,
        ← Int.cast_smul_eq_zsmul μ.Ring, ← Int.cast_smul_eq_zsmul μ.Ring, smul_smul, smul_smul]
      exact congrArg (· • _) (ι.edgeSign_map t x)
    · rw [if_neg (mt he.1 hx), if_neg hx, map_zero, smul_zero]
  · push Not at h
    rw [ι.extend_apply_of_forall_ne _ h, ι.extend_apply_of_forall_ne (s := symmDiff s _) _
      fun t ht => h (symmDiff t {x}) ((symmDiff_map_embedding _ _ _).symm.trans (by
        rw [ht, symmDiff_symmDiff_cancel_right]))]
    simp

end TangleEmbedding

end Canon.LinkHomology.KhovanovRozansky

end
