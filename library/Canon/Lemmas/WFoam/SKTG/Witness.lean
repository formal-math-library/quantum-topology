import Canon.Lemmas.WFoam.SKTG.Intertwine

/-!
# Skeleta with a graph on which two families agree

Families that intertwine the operations and agree on a graph of each of their inputs agree on a
graph of the output. So agreement on the generators gives a graph of every skeleton on which the
families agree, by induction on the way the skeleton is generated.

## Main results

* `WFoamB.SKTG.AgreeOn`: some graph of the skeleton has equal values.
* `WFoamB.SKTG.AgreeOn.of_isDiagram`, `WFoamB.SKTG.AgreeOn.unary`, `WFoamB.SKTG.AgreeOn.binary`.
* `WFoamB.SKTG.AgreeOn.eq`: agreement in a degree with one value on each skeleton.
-/

namespace WFoamB

namespace SKTG

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {U : Op₁ × Kind → W →ₗ[K] W} {B : Sym₂ → W →ₗ[K] W →ₗ[K] W}
  {F G : ∀ α, sKTG.Obj α → ℕ → W} {k : ℕ}

/-- The skeleton `s` is a kind with a graph on which `F` and `G` agree in degree `k`. -/
def AgreeOn (F G : ∀ α, sKTG.Obj α → ℕ → W) (k : ℕ) (s : Skeleton) : Prop :=
  ∃ t : sKTGSig.Kind, t.1 = s ∧ ∃ x : sKTG.Obj t, F t x k = G t x k

omit [AddCommGroup W] in
/-- A diagram of the generators on which the families agree. -/
theorem AgreeOn.of_isDiagram {d : Diagram Bool} (hd : IsDiagram d)
    (h : F _ (ofDiagram d hd).2 k = G _ (ofDiagram d hd).2 k) : AgreeOn F G k (skeletonOf d) :=
  ⟨(ofDiagram d hd).1, rfl, _, h⟩

/-- An operation with one input keeps the skeleta with agreement. -/
theorem AgreeOn.unary (hF : Intertwines U B F k) (hG : Intertwines U B G k) (i : Op₁)
    {s : Skeleton} (h : AgreeOn F G k s) : AgreeOn F G k (Skeleton.unary i s) := by
  obtain ⟨t, rfl, x, hx⟩ := h
  refine ⟨sKTGSig.cod (Sum.inl (i, t)), rfl,
    sKTG.op (Sum.inl (i, t)) (fun l => match l with | ⟨0, _⟩ => x), ?_⟩
  exact ((hF.unary (i, t) _).trans (congrArg _ hx)).trans (hG.unary (i, t) _).symm

/-- An operation with two inputs keeps them, when the families agree below the
degree. -/
theorem AgreeOn.binary (hF : Intertwines U B F k) (hG : Intertwines U B G k)
    (hlt : ∀ l < k, ∀ α x, F α x l = G α x l) (j : Op₂)
    {g f : Diagram Unit} (hg : IsGraph g) (hf : IsGraph f) (hj : Fits j g f)
    (h : AgreeOn F G k (Quot.mk _ g)) (h' : AgreeOn F G k (Quot.mk _ f)) :
    AgreeOn F G k (Skeleton.binary j (Quot.mk _ g) (Quot.mk _ f)) := by
  obtain ⟨t, ht, x, hx⟩ := h
  obtain ⟨t', ht', y, hy⟩ := h'
  let i : Sym₂ := ⟨(j, t, t'), g, f, hg, hf, hj, ht.symm, ht'.symm⟩
  refine ⟨sKTGSig.cod (Sum.inr i), congrArg₂ (Skeleton.binary j) ht ht',
    sKTG.op (Sum.inr i) (fun l => match l with | ⟨0, _⟩ => x | ⟨1, _⟩ => y), ?_⟩
  refine ((hF.binary i _).trans (Finset.sum_congr rfl fun p hp => ?_)).trans (hG.binary i _).symm
  have hpk := Finset.mem_antidiagonal.1 hp
  refine congrArg₂ (fun a b => B i a b) ?_ ?_
  · rcases Nat.eq_zero_or_pos p.2 with e | e
    · rw [show p.1 = k by omega]
      exact hx
    · exact hlt p.1 (by omega) _ _
  · rcases Nat.eq_zero_or_pos p.1 with e | e
    · rw [show p.2 = k by omega]
      exact hy
    · exact hlt p.2 (by omega) _ _

omit [AddCommGroup W] in
/-- In a degree in which both families depend only on the skeleton they agree on all graphs of a
skeleton with agreement. -/
theorem AgreeOn.eq (hF : ∀ α (x y : sKTG.Obj α), F α x k = F α y k)
    (hG : ∀ α (x y : sKTG.Obj α), G α x k = G α y k) {α : sKTGSig.Kind}
    (h : AgreeOn F G k α.1) (x : sKTG.Obj α) : F α x k = G α x k := by
  obtain ⟨t, ht, y, hy⟩ := h
  obtain rfl : t = α := Subtype.ext ht
  exact (hF t x y).trans (hy.trans (hG t y x))

end SKTG

end WFoamB
