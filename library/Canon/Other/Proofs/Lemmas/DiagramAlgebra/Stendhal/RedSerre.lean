import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Projective
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SerrePlain
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Classes
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.OneRedStrand

/-!
# The relation of the last red strand in the Grothendieck group

With `n` the value of the last weight at `i`, the alternating sum of the classes of the projectives
with `a` strands of colour `i` left of the last red strand and `n + 1 - a` right of it, weighted by
q-binomial coefficients, vanishes. It is the Serre relation of the extended datum between the
colour `i` and the red one, pushed into `K₀(T^lam)`.

## Main statements

* `Canon.TensorProductAlgebra.sum_of_projective_red_eq_zero`: that relation, for triples.
* `Canon.TensorProductAlgebra.sum_classOfList_red_eq_zero`: that relation, for lists of strands.
-/

noncomputable section

namespace Canon

universe u v

open scoped TensorProduct

namespace Stendhal

variable {I : Type u}

/-- A block of black strands of one colour as colours. -/
lemma colours_replicate_some (m : ℕ) (i : I) : ∀ n : ℕ,
    colours m (List.replicate n (some i)) = List.replicate n (Sum.inl i)
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, colours, colours_replicate_some m i n]; rfl

/-- A block of black strands has no red strand. -/
lemma redCount_replicate_some (i : I) (n : ℕ) : redCount (List.replicate n (some i)) = 0 := by
  rw [redCount_eq_card, Multiset.coe_countP]
  simp

/-- The colour sequence of a triple with one red strand gives the triple back. -/
lemma Triple.ofRedSeq_toSeq {ν : I →₀ ℕ} (u : Triple ν 1) : Triple.ofRedSeq u.toSeq = u :=
  Triple.ext (map_strandOfColour_colours 0 u.1)

/-- The triple with `a` strands of colour `i` left of one red strand and `n - a` right of it. -/
def Triple.aroundRed (i : I) {n a : ℕ} (h : a ≤ n) : Triple (Finsupp.single i n) 1 where
  val := List.replicate a (some i) ++ none :: List.replicate (n - a) (some i)
  coe_val := by
    rw [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_replicate, Multiset.coe_replicate,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.nsmul_singleton, Multiset.replicate_one, Multiset.add_cons, ← Multiset.replicate_add,
      Nat.add_sub_cancel' h, add_comm, Multiset.singleton_add]

end Stendhal

namespace TensorProductAlgebra

open Stendhal

variable {I : Type u} {k : Type v} [Field k] {D : CartanDatum I}

open scoped Classical in
/-- The classes of the triples around the last red strand satisfy the relation of
`F_i ^ (n + 1)`. -/
theorem sum_of_projective_red_eq_zero
    (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin (ℓ + 1) → I → ℕ) {ν : I →₀ ℕ}
    (w : Triple ν ℓ) (i : I)
    (z : ℕ → Triple (ν + Finsupp.single i (lam (Fin.last ℓ) i + 1)) (ℓ + 1))
    (hz : ∀ a ≤ lam (Fin.last ℓ) i + 1, (z a).1 = w.1 ++ List.replicate a (some i) ++
      none :: List.replicate (lam (Fin.last ℓ) i + 1 - a) (some i)) :
    ∑ a ∈ Finset.range (lam (Fin.last ℓ) i + 1 + 1),
      ((-1 : LaurentPolynomial ℤ) ^ a * qBinom (KLR.qUnit (D.d i)) (lam (Fin.last ℓ) i + 1) a) •
        TensorProductAlgebra.K0.of P lam (projective P lam (z a)) = 0 := by
  let N := lam (Fin.last ℓ) i + 1
  set L : Fin 1 → I → ℕ := fun b => lam (Fin.natAdd ℓ b) with hL
  let lam₀ : Fin ℓ → I → ℕ := fun b => lam (Fin.castAdd 1 b)
  let P' := redParameters P (redValue L)
  let φ : TensorProductAlgebra P lam₀ ν ⊗[k]
      KLR.KLRAlgebra P' (redContent (Finsupp.single i N) 1) →ₙₐ[k]
        TensorProductAlgebra P lam (ν + Finsupp.single i N) :=
    (juxtapose P lam ν (Finsupp.single i N)).comp
      (Algebra.TensorProduct.map (AlgHom.id k _)
        (oneRedMap (Finsupp.single i N) P L)).toNonUnitalAlgHom
  have hφ : ∀ ⦃p q : ℤ⦄ ⦃a⦄ ⦃b⦄, a ∈ degreePiece P lam₀ ν p → b ∈ KLR.degreePiece P' _ q →
      φ (a ⊗ₜ b) ∈ degreePiece P lam (ν + Finsupp.single i N) (p + q) := fun p q a b ha hb =>
    juxtapose_mem_degreePiece P lam ν _ ha (oneRedMap_mem_degreePiece P L hb)
  let s : ℕ → KLR.Seq (redContent (Finsupp.single i N) 1) := fun a =>
    (Triple.aroundRed i (min_le_right a N)).toSeq
  have hs : ∀ a ≤ N, (s a).1 = List.replicate a (Sum.inl i) ++
      Sum.inr 0 :: List.replicate (N - a) (Sum.inl i) := fun a ha => by
    show colours 0 (List.replicate (min a N) (some i) ++ none ::
      List.replicate (N - min a N) (some i)) = _
    rw [min_eq_left ha, colours_append, colours_replicate_some, redCount_replicate_some, colours,
      colours_replicate_some]
  have hval : (redDatum D (redValue L)).a (Sum.inl i) (Sum.inr 0) =
      -((lam (Fin.last ℓ) i : ℕ) : ℤ) := by
    show -((redValue L 0 i : ℕ) : ℤ) = _
    rw [redValue, dif_pos Nat.one_pos, hL]
    rfl
  have h0 := congrArg (fun u => DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
      (fun μ => GradedProjective.K0 (degreePiece P lam μ)) (ν + Finsupp.single i N)
        (GradedProjective.K0.pair φ hφ (GradedProjective.K0.of (projective P lam₀ w)) u))
    (KLR.sum_qBinom_of_seqProj_eq_zero P' Sum.inl_ne_inr hval s hs)
  simp only [map_sum, map_zero, map_smul] at h0
  refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_) h0
  refine congrArg _ ?_
  rw [GradedProjective.K0.pair_of, TensorProductAlgebra.K0.of]
  refine congrArg _ (GradedProjective.K0.of_eq_of_iso
    (GradedProjective.isoOfEquiv (Equiv.punitProd PUnit).symm (fun _ => rfl) ?_))
  have ha' : a ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have key : φ (e P lam₀ w ⊗ₜ KLR.e P' (s a)) = e P lam (z a) := by
    show juxtapose P lam ν _ (e P lam₀ w ⊗ₜ oneRedMap _ P L (KLR.e P' (s a))) = _
    rw [oneRedMap_e, Triple.ofRedSeq_toSeq]
    refine (juxtapose_ofStendhal P lam ν _ (StendhalAlgebra.e P lam₀ w) _).trans (congrArg _ ?_)
    rw [StendhalAlgebra.juxtapose_e]
    refine congrArg _ (Triple.ext ?_)
    show w.1 ++ (List.replicate (min a N) (some i) ++
      none :: List.replicate (N - min a N) (some i)) = _
    rw [hz a ha', min_eq_left ha', List.append_assoc]
  ext p q
  exact key

/-- The same relation for the classes of lists of strands. -/
theorem sum_classOfList_red_eq_zero (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin (ℓ + 1) → I → ℕ)
    (l : List (Option I)) (i : I) :
    ∑ a ∈ Finset.range (lam (Fin.last ℓ) i + 1 + 1),
      ((-1 : LaurentPolynomial ℤ) ^ a *
          qBinom (KLR.qUnit (D.d i)) (lam (Fin.last ℓ) i + 1) a) •
        classOfList P lam (l ++ List.replicate a (some i) ++
          none :: List.replicate (lam (Fin.last ℓ) i + 1 - a) (some i)) = 0 := by
  set N := lam (Fin.last ℓ) i + 1
  have hcount : ∀ a b : ℕ, redCount (l ++ List.replicate a (some i) ++
      none :: List.replicate b (some i)) = redCount l + 1 := fun a b => by
    simp [redCount_append, redCount, redCount_replicate_some]
  by_cases h : redCount l = ℓ
  · obtain ⟨ν, w, rfl⟩ := exists_triple_val.2 h
    let z : ℕ → Triple (ν + Finsupp.single i N) (ℓ + 1) := fun a =>
      w.append (Triple.aroundRed i (min_le_right a N))
    have hz : ∀ a ≤ N, (z a).1 = w.1 ++ List.replicate a (some i) ++
        none :: List.replicate (N - a) (some i) := fun a ha => by
      show w.1 ++ (List.replicate (min a N) (some i) ++
        none :: List.replicate (N - min a N) (some i)) = _
      rw [min_eq_left ha, List.append_assoc]
    refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_)
      (sum_of_projective_red_eq_zero P lam w i z hz)
    rw [← hz a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)), classOfList_val]
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [classOfList_of_redCount_ne P lam (by rw [hcount]; omega), smul_zero]

end TensorProductAlgebra

end Canon

end
