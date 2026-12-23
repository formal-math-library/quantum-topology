/-
The value of a marked graph closed up along a pairing of its legs.
-/
import Canon.Jacobi.LoopPart
import Canon.Lemmas.Jacobi.GaussianParts.OpenClass
import Canon.Lemmas.Jacobi.Triangle
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Glue
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Iso
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Stage

/-!
# Marked graphs closed up along pairings of their legs

A graph with a power series on each half-edge and a pairing of its legs has, in every degree, the
loop part of the open diagrams that result when the legs of the marks are attached and the paired
legs are glued, circles counting zero.

## Main definitions

* `SkeinStructure.LoopExpansion.closedTerm`: the term for given numbers of legs on the edges.
* `SkeinStructure.LoopExpansion.closedValue`: the value in a degree.

## Main results

* `SkeinStructure.LoopExpansion.closedValue_rename`: renaming does not change the value.
* `SkeinStructure.LoopExpansion.closedValue_update_add`: the value is multilinear in the marks.
* `SkeinStructure.LoopExpansion.closedValue_eq_zero_of_dvd`: it vanishes below their orders.
* `SkeinStructure.LoopExpansion.closedValue_glue`: one pair of the pairing may be glued first.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

open Beads

variable (k : Type*) [CommRing k] (ℓ : ℕ) {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
  [DecidableEq L]

/-- The loop part of the graph with `n` legs on the half-edges, its legs glued along `m`. -/
def closedTerm (G : Diagram V L) (m : LegPairs L) (n : HalfEdge V L → ℕ) : OpenSpace k :=
  loopComponent k ℓ (colouredOpenAlgebra.toOpenLinear k (openClass k (fun _ => (0 : Colour 1))
    (Space.contract k 0 (Sum.map m.1 id : L ⊕ Bead n → L ⊕ Bead n)
      (Sum.rec (fun l => congrArg Sum.inl (m.2 l)) fun _ => rfl) ((attachGraph G n).cls k))))

/-- The value of the marked graph closed up along `m`, in the degree `d` of the marks. -/
def closedValue (G : Diagram V L) (m : LegPairs L) (f : HalfEdge V L → PowerSeries k) (d : ℕ) :
    OpenSpace k :=
  ∑ n ∈ (Fintype.piFinset fun _ : HalfEdge V L => Finset.range (d + 1)) with ∑ h, n h = d,
    (∏ h, PowerSeries.coeff (n h) (f h)) • closedTerm k ℓ G m n

variable {k ℓ}

section Rename

variable {W M : Type} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] (f : V ≃ W)
  (g : L ≃ M) (G : Diagram V L) (p : LegPairs L) (p' : LegPairs M)

/-- Renaming vertices and legs does not change a term. -/
theorem closedTerm_rename (hp : ∀ l, p'.1 (g l) = g (p.1 l)) (m : HalfEdge W M → ℕ) :
    closedTerm k ℓ (G.map (isoEquiv f g)) p' m =
      closedTerm k ℓ G p fun h => m (isoEquiv f g h) := by
  set n : HalfEdge V L → ℕ := fun h => m (isoEquiv f g h) with hn
  let : DecidableEq (L ⊕ Bead n) := inferInstance
  let : DecidableEq (M ⊕ Bead m) := inferInstance
  let φ := f.sumCongr (renameBead f g m)
  let ψ := g.sumCongr (renameBead f g m)
  have hgraph : attachGraph (G.map (isoEquiv f g)) m =
      (attachGraph G n).map (renameBeaded f g m) := by
    refine Diagram.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (renameBeaded f g m).surjective y
    exact ((congrArg _ (renameBeaded_apply f g m x)).trans
      ((attachFun_natural _ m (fun h => map_pair_apply _ _ h) x).symm.trans
        (renameBeaded_apply f g m _).symm)).trans
      (map_pair_apply (renameBeaded f g m) (attachGraph G n) x).symm
  have hcls : (attachGraph (G.map (isoEquiv f g)) m).cls k =
      Space.relabelLegs k ψ ((attachGraph G n).cls k) := by
    rw [Space.relabelLegs_cls, hgraph, ← Diagram.cls_relabel ((attachGraph G n).relabelLegs ψ) φ,
      Diagram.relabel, Diagram.relabelLegs, Diagram.map_map]
    congr 2
    ext x
    rcases x with ⟨v, i⟩ | l <;> rfl
  have hcomm : ∀ x : L ⊕ Bead n,
      Sum.map p'.1 id (ψ x) = ψ (Sum.map p.1 id x) := by
    rintro (l | β)
    · exact congrArg Sum.inl (hp l)
    · rfl
  unfold closedTerm
  rw [hcls, Space.contract_relabelLegs k 0 ψ _ _ hcomm]
  refine congrArg (fun y => loopComponent k ℓ (colouredOpenAlgebra.toOpenLinear k y)) ?_
  exact openClass_relabelLegs _ _ _ (fun _ => rfl) _

/-- Renaming vertices and legs does not change the value. -/
theorem closedValue_rename (hp : ∀ l, p'.1 (g l) = g (p.1 l))
    (F : HalfEdge W M → PowerSeries k) (d : ℕ) :
    closedValue k ℓ (G.map (isoEquiv f g)) p' F d =
      closedValue k ℓ G p (fun h => F (isoEquiv f g h)) d := by
  refine (Finset.sum_equiv ((isoEquiv f g).arrowCongr (Equiv.refl ℕ)) (fun n => ?_)
    fun n _ => ?_).symm
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Equiv.arrowCongr_apply,
      Equiv.coe_refl, id_eq, Function.comp_apply, (isoEquiv f g).symm.sum_comp n,
      (isoEquiv f g).symm.forall_congr_left, Equiv.symm_symm, Equiv.symm_apply_apply]
  · rw [closedTerm_rename f g G p p' hp]
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq, Function.comp_apply,
      Equiv.symm_apply_apply]
    exact congrArg (· • _) (Fintype.prod_equiv (isoEquiv f g) _ _ fun h => by
      rw [Equiv.symm_apply_apply])

end Rename

section Marks

variable (G : Diagram V L) (p : LegPairs L) (f : HalfEdge V L → PowerSeries k)
  (h : HalfEdge V L)

/-- The product of the coefficients with one mark changed. -/
theorem prod_coeff_update (n : HalfEdge V L → ℕ) (s : PowerSeries k) :
    ∏ x, PowerSeries.coeff (n x) (Function.update f h s x) =
      PowerSeries.coeff (n h) s *
        ∏ x ∈ Finset.univ.erase h, PowerSeries.coeff (n x) (f x) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ h), Function.update_self]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun x hx => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

/-- The value is additive in each mark. -/
theorem closedValue_update_add (s t : PowerSeries k) (d : ℕ) :
    closedValue k ℓ G p (Function.update f h (s + t)) d =
      closedValue k ℓ G p (Function.update f h s) d +
        closedValue k ℓ G p (Function.update f h t) d := by
  simp only [closedValue, prod_coeff_update, map_add, add_mul, add_smul, Finset.sum_add_distrib]

/-- A scalar in one mark multiplies the value. -/
theorem closedValue_update_smul (c : k) (s : PowerSeries k) (d : ℕ) :
    closedValue k ℓ G p (Function.update f h (c • s)) d =
      c • closedValue k ℓ G p (Function.update f h s) d := by
  simp only [closedValue, prod_coeff_update, map_smul, smul_eq_mul, mul_assoc, Finset.smul_sum,
    smul_smul]

variable {f} in
/-- There is no term below the sum of the orders of the marks. -/
theorem closedValue_eq_zero_of_dvd {o : HalfEdge V L → ℕ}
    (ho : ∀ x, PowerSeries.X ^ o x ∣ f x) {d : ℕ} (hd : d < ∑ x, o x) :
    closedValue k ℓ G p f d = 0 := by
  refine Finset.sum_eq_zero fun n hn => ?_
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt ((Finset.mem_filter.1 hn).2.trans_lt hd)
  rw [Finset.prod_eq_zero (Finset.mem_univ x) (PowerSeries.X_pow_dvd_iff.1 (ho x) _ hx),
    zero_smul]

end Marks


/-- The pairing that consists of the pair of two legs. -/
abbrev onePair (a b : L) : LegPairs L := ⟨Equiv.swap a b, Equiv.swap_apply_self a b⟩

variable {G : Diagram V L} {a b : L}

/-- The glued graph for one pair. -/
abbrev gluePairGraph (G : Diagram V L) (a b : L) :
    Diagram V {l : L // Equiv.swap a b l = l} :=
  G.glue (Equiv.swap a b) (G.glueValid_of_involutive fun l => Equiv.swap_apply_self a b l)

variable (hab : a ≠ b) (hadj : G.pair (Sum.inr a) ≠ Sum.inr b)
  (m₁ : LegPairs {l : L // Equiv.swap a b l = l})

include hab hadj in
/-- One pair may be glued first, for numbers of legs that leave the two sides of it free. -/
theorem closedTerm_glue (n : HalfEdge V L → ℕ) (hna : n (Sum.inr a) = 0)
    (hnb : n (G.pair (Sum.inr b)) = 0) :
    closedTerm k ℓ G (joinPairs (onePair a b) m₁) n =
      closedTerm k ℓ (gluePairGraph G a b) m₁ (glueCount G a b n) := by
  let g := Equiv.ofBijective _ (bijective_backLeg n hab hadj hna)
  set M : L ⊕ Bead n → L ⊕ Bead n := Sum.map (joinPairs (onePair a b) m₁).1 id with hMdef
  have hM : ∀ x, M (M x) = x :=
    Sum.rec (fun l => congrArg Sum.inl ((joinPairs (onePair a b) m₁).2 l)) fun _ => rfl
  let M₁ : {l : L // Equiv.swap a b l = l} ⊕ Bead (glueCount G a b n) → _ := Sum.map m₁.1 id
  let : DecidableEq ({l : L // Equiv.swap a b l = l} ⊕ Bead (glueCount G a b n)) := inferInstance
  have hM₁ : ∀ x, M₁ (M₁ x) = x := Sum.rec (fun l => congrArg Sum.inl (m₁.2 l)) fun _ => rfl
  let M' := fun x => g (M₁ (g.symm x))
  have hM' : ∀ x, M' (M' x) = x := fun x => by simp [M', hM₁]
  have hind : ∀ x, (M' x).1 = M x.1 := fun x => by
    obtain ⟨y, rfl⟩ := g.surjective x
    simp only [M', Equiv.symm_apply_apply]
    rcases y with l | β
    · exact congrArg Sum.inl (joinPairs_of_fixed (onePair a b) m₁ l).symm
    · rfl
  have hsub : ∀ x : L ⊕ Bead n, Equiv.swap (Sum.inl a) (Sum.inl b) x = x ∨
      Equiv.swap (Sum.inl a) (Sum.inl b) x = M x := by
    rintro (l | β)
    · rw [← Sum.inl_injective.map_swap (f := (Sum.inl : L → L ⊕ Bead n))]
      by_cases h : Equiv.swap a b l = l
      · exact Or.inl (congrArg Sum.inl h)
      · exact Or.inr (congrArg Sum.inl (joinPairs_of_ne (onePair a b) m₁ h).symm)
    · exact Or.inl (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
  let e : {x // M' x = x} ≃ {x : L ⊕ Bead n // M x = x} :=
    { toFun := fun x => ⟨x.1.1, by rw [← hind, x.2]⟩
      invFun := fun y => ⟨⟨y.1, (hsub y.1).elim id fun h => h.trans y.2⟩,
        Subtype.ext ((hind _).trans y.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : DecidableEq (L ⊕ Bead n) := inferInstance
  have hfirst : Space.contract k 0 (Equiv.swap (Sum.inl a) (Sum.inl b) : L ⊕ Bead n → L ⊕ Bead n)
        (fun l => Equiv.swap_apply_self _ _ l) ((attachGraph G n).cls k) =
      Space.relabelLegs k g ((attachGraph (gluePairGraph G a b) (glueCount G a b n)).cls k) := by
    rw [← contract_attachGraph n hab hadj hna hnb (k := k), Space.relabelLegs_relabelLegs,
      Equiv.symm_trans_self, Space.relabelLegs_refl]
  unfold closedTerm
  rw [← contract_two_stage (attachGraph G n) hM (fun l => Equiv.swap_apply_self _ _ l) hM' hsub
      hind e (fun _ => rfl), hfirst,
    Space.contract_relabelLegs k 0 g hM₁ hM' (fun y => by simp [M', M₁]),
    Space.relabelLegs_relabelLegs]
  refine congrArg (fun y => loopComponent k ℓ (colouredOpenAlgebra.toOpenLinear k y)) ?_
  exact openClass_relabelLegs _ _ _ (fun _ => rfl) _

include hab hadj in
/-- **One pair may be glued first.** Without marks on the leg `a` and on the other half of the
edge at `b`, the new edge carries the product of the marks of the two edges. -/
theorem closedValue_glue {f : HalfEdge V L → PowerSeries k} (hfa : f (Sum.inr a) = 1)
    (hfb : f (G.pair (Sum.inr b)) = 1) (d : ℕ) :
    closedValue k ℓ G (joinPairs (onePair a b) m₁) f d =
      closedValue k ℓ (gluePairGraph G a b) m₁ (fun h => f (glueIncl (Equiv.swap a b) h) *
        if glueIncl (Equiv.swap a b) h = G.pair (Sum.inr a) then f (Sum.inr b) else 1) d := by
  rw [closedValue, closedValue, ← sum_glueCount hab hadj hfa
    (fun n => closedTerm k ℓ (gluePairGraph G a b) m₁ n) d]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n (Sum.inr a) = 0 ∧ n (G.pair (Sum.inr b)) = 0
  · rw [closedTerm_glue hab hadj m₁ n hn.1 hn.2]
  · obtain ⟨h, hh, hfh⟩ : ∃ h, n h ≠ 0 ∧ f h = 1 :=
      (not_and_or.1 hn).elim (fun h => ⟨_, h, hfa⟩) fun h => ⟨_, h, hfb⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ h) (by rw [hfh, PowerSeries.coeff_one, if_neg hh]),
      zero_smul, zero_smul]

end SkeinStructure.LoopExpansion

end
