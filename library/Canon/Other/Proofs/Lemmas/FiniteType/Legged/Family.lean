import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Graft

/-!
# Disjoint unions of finite families of legged graphs

The disjoint union of the classes in a family indexed by `Fin k` is linear in each of them and
commutes with renaming and attaching legs in each of them.
-/

namespace Canon.FiniteType.LeggedGraph

/-- The first member and the others, as all members of a family. -/
def sigmaFinSucc {k : ℕ} (A : Fin (k + 1) → Type) :
    A 0 ⊕ (Σ i : Fin k, A i.succ) ≃ Σ i, A i where
  toFun := Sum.elim (fun a => ⟨0, a⟩) fun x => ⟨x.1.succ, x.2⟩
  invFun x := Fin.cases (motive := fun i => A i → A 0 ⊕ (Σ i : Fin k, A i.succ)) Sum.inl
    (fun i a => .inr ⟨i, a⟩) x.1 x.2
  left_inv := by rintro (a | ⟨i, a⟩) <;> simp
  right_inv := by
    rintro ⟨i, a⟩
    induction i using Fin.cases <;> simp

variable {R : Type} [CommRing R]

variable (R) in
/-- The disjoint union of the classes of a family of legged graphs. -/
noncomputable def familyCls : ∀ {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)],
    (∀ i, LeggedSpace R (A i)) → LeggedSpace R (Σ i, A i)
  | 0, _, _, _ => mapLegsCls R (Equiv.equivOfIsEmpty Empty _) (cls R emptyLegged)
  | _ + 1, A, _, f => mapLegsCls R (sigmaFinSucc A)
      (unionCls R (f 0) (familyCls (fun i => A i.succ) fun i => f i.succ))

/-- The union of a family, by its first member and the others. -/
theorem familyCls_succ {k : ℕ} (A : Fin (k + 1) → Type) [∀ i, Fintype (A i)]
    (f : ∀ i, LeggedSpace R (A i)) : familyCls R A f = mapLegsCls R (sigmaFinSucc A)
      (unionCls R (f 0) (familyCls R (fun i => A i.succ) fun i => f i.succ)) := rfl

/-- Renaming the legs of each member renames those of the union. -/
theorem familyCls_mapLegsCls : ∀ {k : ℕ} (A B : Fin k → Type) [∀ i, Fintype (A i)]
    [∀ i, Fintype (B i)] (e : ∀ i, A i ≃ B i) (f : ∀ i, LeggedSpace R (A i)),
    familyCls R B (fun i => mapLegsCls R (e i) (f i)) =
      mapLegsCls R (Equiv.sigmaCongrRight e) (familyCls R A f)
  | 0, A, B, _, _, e, f => by
    rw [familyCls, familyCls, mapLegsCls_trans]
    congr 2
    exact Equiv.ext fun x => x.elim
  | k + 1, A, B, _, _, e, f => by
    rw [familyCls_succ, familyCls_succ,
      familyCls_mapLegsCls (fun i => A i.succ) (fun i => B i.succ) (fun i => e i.succ)
        fun i => f i.succ,
      unionCls_mapLegsCls, mapLegsCls_trans, mapLegsCls_trans]
    congr 2
    refine Equiv.ext ?_
    rintro (a | ⟨i, a⟩) <;> rfl

/-- The union is linear in each member. -/
theorem familyCls_sub : ∀ {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)]
    (f g h : ∀ i, LeggedSpace R (A i)) (x : Fin k), h x = f x - g x →
      (∀ i, i ≠ x → f i = h i) → (∀ i, i ≠ x → g i = h i) →
      familyCls R A h = familyCls R A f - familyCls R A g
  | 0, _, _, _, _, _, x, _, _, _ => x.elim0
  | k + 1, A, _, f, g, h, x, hx, hf, hg => by
    rw [familyCls_succ, familyCls_succ, familyCls_succ, ← map_sub]
    congr 1
    cases x using Fin.cases with
    | zero =>
      rw [hx, map_sub, LinearMap.sub_apply,
        show (fun i : Fin k => f i.succ) = fun i : Fin k => h i.succ from
          funext fun i => hf i.succ (Fin.succ_ne_zero i),
        show (fun i : Fin k => g i.succ) = fun i : Fin k => h i.succ from
          funext fun i => hg i.succ (Fin.succ_ne_zero i)]
    | succ x =>
      rw [hf 0 (Fin.succ_ne_zero x).symm, hg 0 (Fin.succ_ne_zero x).symm, ← map_sub,
        familyCls_sub (fun i => A i.succ) (fun i => f i.succ) (fun i => g i.succ)
          (fun i => h i.succ) x hx (fun i hi => hf _ ((Fin.succ_injective _).ne hi))
          fun i hi => hg _ ((Fin.succ_injective _).ne hi)]

/-- Attaching at a leg of the second of two disjoint graphs leaves the first. -/
theorem attachCls_union_right {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (b : B) (u : LeggedSpace R A) (v : LeggedSpace R B) :
    attachCls R (.inr b) (unionCls R u v) =
      mapLegsCls R (Equiv.sumAssoc A B (Fin 1)).symm (unionCls R u (attachCls R b v)) := by
  rw [unionCls_comm v u, show (Sum.inr b : A ⊕ B) = Equiv.sumComm B A (.inl b) from rfl,
    attachCls_mapLegs, attachCls_union, mapLegsCls_trans, unionCls_comm (attachCls R b v) u,
    mapLegsCls_trans]
  congr 2
  refine Equiv.ext ?_
  rintro ((b | i) | a) <;> simp [newLast]

/-- Attaching at a leg of one member attaches at that leg of the union. -/
theorem familyCls_attach : ∀ {k : ℕ} (A B : Fin k → Type) [∀ i, Fintype (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (A i)] (f : ∀ i, LeggedSpace R (A i))
    (g : ∀ i, LeggedSpace R (B i)) (x : Fin k) (a : A x) (ε : A x ⊕ Fin 1 ≃ B x)
    (e : ∀ i, i ≠ x → A i ≃ B i) (E : (Σ i, A i) ⊕ Fin 1 ≃ Σ i, B i),
    g x = mapLegsCls R ε (attachCls R a (f x)) →
    (∀ i (h : i ≠ x), g i = mapLegsCls R (e i h) (f i)) →
    (∀ l, E (.inl ⟨x, l⟩) = ⟨x, ε (.inl l)⟩) → (∀ j, E (.inr j) = ⟨x, ε (.inr j)⟩) →
    (∀ i (h : i ≠ x) l, E (.inl ⟨i, l⟩) = ⟨i, e i h l⟩) →
    familyCls R B g = mapLegsCls R E (attachCls R ⟨x, a⟩ (familyCls R A f))
  | 0, _, _, _, _, _, _, _, x, _, _, _, _, _, _, _, _, _ => x.elim0
  | k + 1, A, B, _, _, _, f, g, x, a, ε, e, E, hx, hg, h1, h2, h3 => by
    rw [familyCls_succ, familyCls_succ]
    cases x using Fin.cases with
    | zero =>
      have hrest : (fun i : Fin k => g i.succ) = fun i : Fin k =>
          mapLegsCls R (e i.succ (Fin.succ_ne_zero i)) (f i.succ) :=
        funext fun i => hg i.succ (Fin.succ_ne_zero i)
      rw [hx, hrest, familyCls_mapLegsCls (fun i : Fin k => A i.succ) (fun i : Fin k => B i.succ)
          (fun i => e i.succ (Fin.succ_ne_zero i)) fun i => f i.succ,
        unionCls_mapLegsCls, mapLegsCls_trans,
        show (⟨0, a⟩ : Σ i, A i) = sigmaFinSucc A (.inl a) from rfl, attachCls_mapLegs,
        attachCls_union, mapLegsCls_trans, mapLegsCls_trans]
      congr 2
      refine Equiv.ext ?_
      rintro ((l | j) | ⟨i, l⟩)
      · simpa [newLast, sigmaFinSucc] using (h1 l).symm
      · simpa [newLast, sigmaFinSucc] using (h2 j).symm
      · simpa [newLast, sigmaFinSucc] using (h3 i.succ (Fin.succ_ne_zero i) l).symm
    | succ x =>
      have e0 := (Fin.succ_ne_zero x).symm
      let E' : (Σ i : Fin k, A i.succ) ⊕ Fin 1 → Σ i : Fin k, B i.succ :=
        Sum.elim (fun y => if h : y.1 = x then ⟨x, ε (.inl (h ▸ y.2))⟩
            else ⟨y.1, e y.1.succ ((Fin.succ_injective _).ne h) y.2⟩)
          fun j => ⟨x, ε (.inr j)⟩
      have hE : ∀ y, sigmaFinSucc B (.inr (E' y)) =
          E (y.map (fun z => ⟨z.1.succ, z.2⟩) id) := by
        rintro (⟨i, l⟩ | j)
        · by_cases h : i = x
          · subst h
            simpa [E', sigmaFinSucc] using (h1 l).symm
          · simpa [E', sigmaFinSucc, h] using
              (h3 i.succ ((Fin.succ_injective _).ne h) l).symm
        · simpa [E', sigmaFinSucc] using (h2 j).symm
      have hbij : Function.Bijective E' := by
        refine ⟨fun y y' hy => ?_, fun z => ?_⟩
        · have := (hE y).symm.trans ((congrArg (fun z => sigmaFinSucc B (.inr z)) hy).trans (hE y'))
          refine Function.Injective.sumMap ?_ Function.injective_id (E.injective this)
          rintro ⟨i, l⟩ ⟨i', l'⟩ h
          obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.1 h
          obtain rfl := Fin.succ_injective _ h
          cases h'
          rfl
        · obtain ⟨(⟨i, l⟩ | j), hy⟩ := E.surjective (sigmaFinSucc B (.inr z))
          · cases i using Fin.cases with
            | zero =>
              rw [h3 0 e0 l] at hy
              exact absurd (congrArg Sigma.fst hy) (Fin.succ_ne_zero z.1).symm
            | succ i =>
              exact ⟨.inl ⟨i, l⟩, Sum.inr_injective ((sigmaFinSucc B).injective
                ((hE (.inl ⟨i, l⟩)).trans hy))⟩
          · exact ⟨.inr j, Sum.inr_injective ((sigmaFinSucc B).injective
              ((hE (.inr j)).trans hy))⟩
      rw [hg 0 e0, familyCls_attach (fun i : Fin k => A i.succ) (fun i : Fin k => B i.succ)
          (fun i => f i.succ) (fun i => g i.succ) x a ε
          (fun i h => e i.succ ((Fin.succ_injective _).ne h)) (Equiv.ofBijective E' hbij) hx
          (fun i h => hg i.succ _) (fun l => by simp [E']) (fun j => rfl)
          (fun i h l => by simp [E', h]),
        unionCls_mapLegsCls, mapLegsCls_trans,
        show (⟨x.succ, a⟩ : Σ i, A i) = sigmaFinSucc A (.inr ⟨x, a⟩) from rfl, attachCls_mapLegs,
        attachCls_union_right, mapLegsCls_trans, mapLegsCls_trans]
      congr 2
      refine Equiv.ext ?_
      rintro (l | y | j)
      · simpa [sigmaFinSucc] using (h3 0 e0 l).symm
      · simpa [sigmaFinSucc] using hE (.inl y)
      · simpa using hE (.inr j)

end Canon.FiniteType.LeggedGraph
