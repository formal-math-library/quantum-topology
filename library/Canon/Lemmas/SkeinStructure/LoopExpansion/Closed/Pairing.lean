/-
The sum of the closed values of a marked graph over the pairings of its coloured legs.
-/
import Canon.Lemmas.Jacobi.GaussianParts.PairWeights
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Flip

/-!
# Pairing all coloured legs of a marked graph

The coloured legs of a marked graph are closed up in all perfect pairings, each pair weighted by
the entry of a symmetric matrix at its colours. Following the pair of one leg reduces the number
of legs by two and multiplies the marks along the new edge.

## Main definitions

* `SkeinStructure.LoopExpansion.pairValue`: the weighted sum over the perfect pairings.
* `SkeinStructure.LoopExpansion.gluedMarks`: the marks after gluing one pair.

## Main results

* `SkeinStructure.LoopExpansion.sum_perfect_pairs`: the pairings sorted by the partner of a leg.
* `SkeinStructure.LoopExpansion.pairValue_step`: following one leg.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

variable {V L : Type} [Fintype L] [DecidableEq L]

/-- The perfect pairings sorted by the partner of the leg `a`. -/
theorem sum_perfect_pairs {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (w : Sym2 L → R) (a : L) (F : LegPairs L → N) :
    ∑ m : LegPairs L with ∀ l, m.1 l ≠ l, pairWeight w m.1 • F m =
      ∑ b ∈ Finset.univ.erase a, w s(a, b) •
        ∑ m₁ : LegPairs {l : L // Equiv.swap a b l = l} with ∀ l, m₁.1 l ≠ l,
          pairWeight (fun z => w (Sym2.map Subtype.val z)) m₁.1 •
            F (joinPairs (onePair a b) m₁) := by
  classical
  have hfix : ∀ {b : L}, a ≠ b → ∀ x : {l : L // Equiv.swap a b l = l}, x.1 ≠ a ∧ x.1 ≠ b :=
    fun {b} hab x => ⟨fun e => hab (by simpa [e] using x.2.symm),
      fun e => hab (by simpa [e] using x.2)⟩
  have hjoin : ∀ {b : L}, a ≠ b → ∀ m₁ : LegPairs {l : L // Equiv.swap a b l = l},
      (joinPairs (onePair a b) m₁).1 a = b := fun {b} hab m₁ => by
    rw [joinPairs_of_ne (onePair a b) m₁ (l := a) (by simpa using hab.symm)]
    exact Equiv.swap_apply_left a b
  have hweight : ∀ {b : L}, a ≠ b → ∀ m₁ : LegPairs {l : L // Equiv.swap a b l = l},
      pairWeight w (joinPairs (onePair a b) m₁).1 =
        w s(a, b) * pairWeight (fun z => w (Sym2.map Subtype.val z)) m₁.1 := fun {b} hab m₁ => by
    have hone : movedPairs (onePair a b).1 = {s(a, b)} := by
      ext z
      induction z using Sym2.ind with
      | _ x y =>
        rw [mk_mem_movedPairs_iff, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨h, hxy⟩
          by_cases hxa : x = a
          · exact Or.inl ⟨hxa, by simpa [hxa] using h.symm⟩
          by_cases hxb : x = b
          · exact Or.inr ⟨hxb, by simpa [hxb] using h.symm⟩
          · exact absurd ((Equiv.swap_apply_of_ne_of_ne hxa hxb).symm.trans h) hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨Equiv.swap_apply_left _ _, hab⟩
          · exact ⟨Equiv.swap_apply_right _ _, hab.symm⟩
    rw [pairWeight, movedPairs_joinPairs,
      Finset.prod_union (disjoint_movedPairs_joinPairs _ _),
      Finset.prod_image fun x _ y _ e => Sym2.map.injective Subtype.val_injective e, hone,
      Finset.prod_singleton, pairWeight]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => joinPairs (onePair a x.1) x.2) ?_ ?_ ?_ ?_
  · rintro ⟨b, m₁⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and] at hx ⊢
    intro l
    by_cases h : (onePair a b).1 l = l
    · intro e
      rw [joinPairs_of_fixed (onePair a b) m₁ ⟨l, h⟩] at e
      exact hx.2 ⟨l, h⟩ (Subtype.ext e)
    · rw [joinPairs_of_ne _ _ h]
      exact h
  · rintro ⟨b, m₁⟩ hx ⟨c, n₁⟩ hy e
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true] at hx hy
    simp only at e
    obtain rfl : b = c := by rw [← hjoin hx.1.symm m₁, e, hjoin hy.1.symm n₁]
    refine congrArg (Sigma.mk b) (Subtype.ext (funext fun x => Subtype.ext ?_))
    rw [← joinPairs_of_fixed (onePair a b) m₁ x, e, joinPairs_of_fixed]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hab : a ≠ m.1 a := (hm a).symm
    have hstay : ∀ x : {l : L // Equiv.swap a (m.1 a) l = l},
        Equiv.swap a (m.1 a) (m.1 x.1) = m.1 x.1 := fun x =>
      Equiv.swap_apply_of_ne_of_ne
        (fun e => (hfix hab x).2 ((m.2 x.1).symm.trans (congrArg m.1 e)))
        fun e => (hfix hab x).1 ((m.2 x.1).symm.trans ((congrArg m.1 e).trans (m.2 a)))
    refine ⟨⟨m.1 a, ⟨fun x => ⟨m.1 x.1, hstay x⟩, fun x => Subtype.ext (m.2 x.1)⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter, true_and]
      exact ⟨hab.symm, fun x e => hm x.1 (congrArg Subtype.val e)⟩
    · refine Subtype.ext (funext fun l => ?_)
      by_cases h : (onePair a (m.1 a)).1 l = l
      · exact joinPairs_of_fixed (onePair a (m.1 a)) _ ⟨l, h⟩
      · rw [joinPairs_of_ne _ _ h]
        by_cases hla : l = a
        · rw [hla]
          exact Equiv.swap_apply_left _ _
        by_cases hlb : l = m.1 a
        · rw [hlb, m.2]
          exact Equiv.swap_apply_right _ _
        · exact absurd (Equiv.swap_apply_of_ne_of_ne hla hlb) h
  · rintro ⟨b, m₁⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true] at hx
    rw [hweight hx.1.symm m₁]

variable {k : Type*} [Field k] (ℓ : ℕ) {ι : Type*} (A : Matrix ι ι k) [Fintype V] [DecidableEq V]

/-- The closed values summed over the perfect pairings of the legs, each pair weighted by the
entry of `A` at its colours. -/
def pairValue (G : Diagram V L) (c : L → ι) (f : HalfEdge V L → PowerSeries k) (d : ℕ) :
    OpenSpace k :=
  ∑ m : LegPairs L with ∀ l, m.1 l ≠ l, pairWeight (symEntry A c) m.1 • closedValue k ℓ G m f d

/-- The marks of the graph glued at `a` and `b`: the mark on the new edge is on the half that
was joined to `a`. -/
def gluedMarks (G : Diagram V L) (f : HalfEdge V L → PowerSeries k) (a b : L)
    (h : HalfEdge V {l : L // Equiv.swap a b l = l}) : PowerSeries k :=
  if glueIncl (Equiv.swap a b) h = G.pair (Sum.inr a) then
    f (G.pair (Sum.inr a)) *
      (f (Sum.inr b) * PowerSeries.rescale (-1) (f (G.pair (Sum.inr b))))
  else if glueIncl (Equiv.swap a b) h = G.pair (Sum.inr b) then 1
  else f (glueIncl (Equiv.swap a b) h)

variable {ℓ A} {G : Diagram V L} {c : L → ι} {f : HalfEdge V L → PowerSeries k}

/-- **One pair glued first, with any marks on its edges.** The leg `a` carries no mark. -/
theorem closedValue_glue_marks {a b : L} (hab : a ≠ b) (hadj : G.pair (Sum.inr a) ≠ Sum.inr b)
    (m₁ : LegPairs {l : L // Equiv.swap a b l = l}) (hfa : f (Sum.inr a) = 1) (d : ℕ) :
    closedValue k ℓ G (joinPairs (onePair a b) m₁) f d =
      closedValue k ℓ (gluePairGraph G a b) m₁ (gluedMarks G f a b) d := by
  obtain ⟨hg0, hg1, hg2⟩ := mergeMark_values (Sum.inr b) G f
  have hab' : (Sum.inr a : HalfEdge V L) ≠ Sum.inr b := fun e => hab (Sum.inr_injective e)
  have hapb : (Sum.inr a : HalfEdge V L) ≠ G.pair (Sum.inr b) := fun e =>
    hadj (by rw [e, G.pair_pair])
  have hpab : G.pair (Sum.inr a) ≠ G.pair (Sum.inr b) := fun e => hab' (G.pair_injective e)
  rw [← closedValue_flip (joinPairs (onePair a b) m₁) f (Sum.inr b) d,
    closedValue_glue hab hadj m₁ (by rw [hg2 _ hab' hapb, hfa]) hg1]
  refine congrArg (fun F => closedValue k ℓ _ m₁ F d) (funext fun h => ?_)
  rw [gluedMarks]
  split_ifs with h1 h2
  · rw [h1, hg2 _ hadj hpab, hg0]
  · rw [h2, hg1, one_mul]
  · rw [hg2 _ (Beads.glueIncl_ne hab h).2 h2, mul_one]

/-- **Following one leg.** The leg `a` is on a vertex and carries no mark. -/
theorem pairValue_step [CharZero k] (hA : A.IsSymm) {a : L} {q : V × Fin 3}
    (hq : G.pair (Sum.inr a) = Sum.inl q) (hfa : f (Sum.inr a) = 1) (d : ℕ) :
    pairValue ℓ A G c f d = ∑ b ∈ Finset.univ.erase a, A (c a) (c b) •
      pairValue ℓ A (gluePairGraph G a b) (fun l => c l.1) (gluedMarks G f a b) d := by
  rw [pairValue, sum_perfect_pairs (symEntry A c) a]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hadj : G.pair (Sum.inr a) ≠ Sum.inr b := by rw [hq]; exact Sum.inl_ne_inr
  rw [symEntry_mk hA, pairValue]
  refine congrArg (A (c a) (c b) • ·) (Finset.sum_congr rfl fun m₁ _ => ?_)
  rw [closedValue_glue_marks (Finset.ne_of_mem_erase hb).symm hadj m₁ hfa]
  refine congrArg₂ (fun w x => w • x) ?_ rfl
  exact congrArg (fun w => pairWeight w m₁.1) (funext fun z => Sym2.ind (fun _ _ => rfl) z)

variable {W M : Type} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M]

/-- Renaming vertices and legs does not change the value. -/
theorem pairValue_rename (e : V ≃ W) (g : L ≃ M) (c' : M → ι) (hc : ∀ l, c' (g l) = c l)
    (F : HalfEdge W M → PowerSeries k) (d : ℕ) :
    pairValue ℓ A (G.map (isoEquiv e g)) c' F d =
      pairValue ℓ A G c (fun h => F (isoEquiv e g h)) d := by
  classical
  let φ : LegPairs L ≃ LegPairs M := Equiv.subtypeEquiv (g.arrowCongr g) fun m => by
    simp [g.symm.forall_congr_left]
  have hφ : ∀ (m : LegPairs L) l, (φ m).1 (g l) = g (m.1 l) := fun m l => by simp [φ]
  refine (Finset.sum_equiv φ (fun m => ?_) fun m _ => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine g.forall_congr fun l => ?_
    rw [hφ]
    exact g.injective.ne_iff.symm
  · rw [closedValue_rename e g G m (φ m) (hφ m)]
    refine congrArg (· • _) (pairWeight_congr g _ _ (fun z => ?_) m (φ m) (hφ m)).symm
    induction z using Sym2.ind with
    | _ x y => simp only [Sym2.map_mk, symEntry, Sym2.lift_mk, hc]

/-- The value is additive in each mark. -/
theorem pairValue_update_add (h : HalfEdge V L) (s t : PowerSeries k) (d : ℕ) :
    pairValue ℓ A G c (Function.update f h (s + t)) d =
      pairValue ℓ A G c (Function.update f h s) d +
        pairValue ℓ A G c (Function.update f h t) d := by
  simp only [pairValue, closedValue_update_add, smul_add, Finset.sum_add_distrib]

/-- A scalar in one mark multiplies the value. -/
theorem pairValue_update_smul (h : HalfEdge V L) (r : k) (s : PowerSeries k) (d : ℕ) :
    pairValue ℓ A G c (Function.update f h (r • s)) d =
      r • pairValue ℓ A G c (Function.update f h s) d := by
  simp only [pairValue, closedValue_update_smul, Finset.smul_sum, smul_comm r]

/-- There is no value below the sum of the orders of the marks. -/
theorem pairValue_eq_zero_of_dvd {o : HalfEdge V L → ℕ}
    (ho : ∀ x, PowerSeries.X ^ o x ∣ f x) {d : ℕ} (hd : d < ∑ x, o x) :
    pairValue ℓ A G c f d = 0 :=
  Finset.sum_eq_zero fun m _ => by rw [closedValue_eq_zero_of_dvd G m ho hd, smul_zero]

end SkeinStructure.LoopExpansion

end
