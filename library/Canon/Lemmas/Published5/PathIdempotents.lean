/-
Consequences of a system of path idempotents.
-/
import Canon.Lemmas.Published5.HeckeTower
import Mathlib.Combinatorics.Quiver.SingleObj
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Consequences of a system of path idempotents

Let `P` be a system of path idempotents in the tensor powers of `X`, for the paths that begin at the
vertex `o` of a graph.

* `Published5.KazhdanWenzl.PathIdempotents.sum_idem`: the idempotents of all paths with `m` arrows
  add up to `1`.
* `Published5.KazhdanWenzl.PathIdempotents.idem_comp_idem_of_ne`: the idempotents of two different
  paths with `m` arrows are orthogonal.
* `Published5.KazhdanWenzl.PathIdempotents.exists_matrixUnits`: the endomorphisms of `X^{⊗m}` have a
  basis of matrix units, with the idempotents of the paths as its diagonal elements.
* `Published5.KazhdanWenzl.PathIdempotents.finrank_end`: the dimension of the algebra of
  endomorphisms of `X^{⊗m}` is the number of pairs of paths with `m` arrows and the same end.
* `Published5.KazhdanWenzl.PathIdempotents.idem_eq`: a criterion for two systems to be equal.
* `Published5.KazhdanWenzl.nonempty_pathIdempotents_singleObj_iff`: the systems for the graph with
  one vertex and one arrow.
-/

namespace Published5.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep FrobeniusSchur Quiver

universe w v u v₁ u₁

section Paths

variable {V : Type u₁} [Quiver.{v₁} V]

/-- The paths with `m` arrows that begin at the vertex `o`. -/
abbrev PathsOfLength (o : V) (m : ℕ) := {p : Σ x, Path o x // p.2.length = m}

/-- A path with `m + 1` arrows is a path with `m` arrows and a further arrow. -/
def pathsSuccEquiv (o : V) (m : ℕ) :
    PathsOfLength o (m + 1) ≃ Σ p : PathsOfLength o m, Star p.1.1 where
  toFun
    | ⟨⟨_, .cons t e⟩, h⟩ => ⟨⟨⟨_, t⟩, Nat.succ.inj h⟩, ⟨_, e⟩⟩
  invFun p := ⟨⟨p.2.1, p.1.1.2.cons p.2.2⟩, congrArg (· + 1) p.1.2⟩
  left_inv
    | ⟨⟨_, .cons _ _⟩, _⟩ => rfl
  right_inv _ := rfl

/-- If finitely many arrows leave each vertex, then there are finitely many paths with `m` arrows
that begin at `o`. -/
theorem finite_pathsOfLength [∀ x : V, Finite (Star x)] (o : V) (m : ℕ) :
    Finite (PathsOfLength o m) := by
  induction m with
  | zero =>
    have h : ∀ p : PathsOfLength o 0, p = ⟨⟨o, .nil⟩, rfl⟩ := by
      rintro ⟨⟨x, t⟩, h⟩
      cases t with
      | nil => rfl
      | cons t e => exact absurd h (Nat.succ_ne_zero _)
    have : Subsingleton (PathsOfLength o 0) := ⟨fun p p' => (h p).trans (h p').symm⟩
    infer_instance
  | succ m ih => exact Finite.of_equiv _ (pathsSuccEquiv o m).symm

end Paths

namespace PathIdempotents

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C} {V : Type u₁} [Quiver.{v₁} V]
  [∀ x : V, Fintype (Star x)] {o : V}
  (P : PathIdempotents k X o) {m : ℕ}

/-- The idempotents of two different paths with `m` arrows are orthogonal. -/
theorem idem_comp_idem_of_ne {s t : PathsOfLength o m} (h : s ≠ t) :
    P.idem s.1.2 s.2 ≫ P.idem t.1.2 t.2 = 0 := by
  obtain ⟨⟨x, s⟩, hs⟩ := s
  obtain ⟨⟨y, t⟩, ht⟩ := t
  by_cases hxy : x = y
  · subst hxy
    exact P.idem_comp_of_ne (fun h' => h (by subst h'; rfl)) hs ht
  · have h1 := P.idem_comp_comp_of_ne hxy s t hs ht (𝟙 _)
    rwa [Category.id_comp] at h1

/-- **The idempotents of all paths with `m` arrows add up to `1`.** -/
theorem sum_idem : ∀ (m : ℕ) [Fintype (PathsOfLength o m)],
    ∑ p : PathsOfLength o m, P.idem p.1.2 p.2 = 𝟙 (tensorPow X m)
  | 0, _ => by
    have h : ∀ p : PathsOfLength o 0, p = ⟨⟨o, .nil⟩, rfl⟩ := by
      rintro ⟨⟨x, t⟩, h⟩
      cases t with
      | nil => rfl
      | cons t e => exact absurd h (Nat.succ_ne_zero _)
    rw [Finset.sum_eq_single ⟨⟨o, .nil⟩, rfl⟩ (fun p _ hp => absurd (h p) hp)
      fun hp => absurd (Finset.mem_univ _) hp]
    exact P.idem_nil
  | m + 1, _ => by
    have := finite_pathsOfLength o m
    have : Fintype (PathsOfLength o m) := Fintype.ofFinite _
    rw [← Equiv.sum_comp (pathsSuccEquiv o m).symm, Fintype.sum_sigma]
    have h : ∀ p : PathsOfLength o m, ∑ e : Star p.1.1,
        P.idem ((pathsSuccEquiv o m).symm ⟨p, e⟩).1.2 ((pathsSuccEquiv o m).symm ⟨p, e⟩).2 =
          addStrand (P.idem p.1.2 p.2) := fun p => (P.addStrand_idem p.1.2 p.2).symm
    rw [Finset.sum_congr rfl fun p _ => h p, ← addStrand_sum, sum_idem m, addStrand_id]

/-- The idempotents of two paths with the same end are equivalent, by morphisms between their
images. -/
theorem exists_equivalent {s t : PathsOfLength o m} (h : s.1.1 = t.1.1) :
    ∃ a b : tensorPow X m ⟶ tensorPow X m, a ≫ b = P.idem s.1.2 s.2 ∧ b ≫ a = P.idem t.1.2 t.2 ∧
      P.idem s.1.2 s.2 ≫ a = a ∧ b ≫ P.idem s.1.2 s.2 = b := by
  obtain ⟨⟨x, s⟩, hs⟩ := s
  obtain ⟨⟨y, t⟩, ht⟩ := t
  obtain rfl : x = y := h
  obtain ⟨a, b, h1, h2⟩ := P.equivalent s t hs ht
  have h3 := P.idem_comp_self s hs
  have h4 := P.idem_comp_self t ht
  have h5 : P.idem s hs ≫ a = a ≫ P.idem t ht := by rw [← h1, ← h2, Category.assoc]
  dsimp only
  refine ⟨P.idem s hs ≫ a, b ≫ P.idem s hs, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc a, h1, h3, h3]
  · rw [Category.assoc, ← Category.assoc (P.idem s hs), h3, h5, ← Category.assoc, h2, h4]
  · rw [← Category.assoc, h3]
  · rw [Category.assoc, h3]

/-- **Matrix units.** The endomorphisms of `X^{⊗m}` have a basis indexed by the pairs of paths with
`m` arrows and the same end that multiplies like matrix units, and the idempotents of the paths are
its diagonal elements. -/
theorem exists_matrixUnits (m : ℕ) :
    ∃ E : Module.Basis {p : PathsOfLength o m × PathsOfLength o m // p.1.1.1 = p.2.1.1} k
        (tensorPow X m ⟶ tensorPow X m),
      (∀ t : PathsOfLength o m, E ⟨(t, t), rfl⟩ = P.idem t.1.2 t.2) ∧
      (∀ (s t u : PathsOfLength o m) (h : s.1.1 = t.1.1) (h' : t.1.1 = u.1.1),
        E ⟨(s, t), h⟩ ≫ E ⟨(t, u), h'⟩ = E ⟨(s, u), h.trans h'⟩) ∧
      ∀ p q, p.1.2 ≠ q.1.1 → E p ≫ E q = 0 := by
  have := finite_pathsOfLength o m
  have : Fintype (PathsOfLength o m) := Fintype.ofFinite _
  -- a path with each end
  let e : PathsOfLength o m → V := fun t => t.1.1
  let r : PathsOfLength o m → PathsOfLength o m := fun t =>
    Set.rangeSplitting e (Set.rangeFactorization e t)
  have hr : ∀ t, e t = e (r t) := fun t =>
    (Set.apply_rangeSplitting e (Set.rangeFactorization e t)).symm
  have hr' : ∀ {s t}, e s = e t → r s = r t := fun h =>
    congrArg (Set.rangeSplitting e) (Subtype.ext h)
  choose a b h1 h2 h3 h4 using fun t => P.exists_equivalent (hr t)
  let v : {p : PathsOfLength o m × PathsOfLength o m // p.1.1.1 = p.2.1.1} →
    (tensorPow X m ⟶ tensorPow X m) := fun p => a p.1.1 ≫ b p.1.2
  have hv : ∀ (s t u : PathsOfLength o m) (h : s.1.1 = t.1.1) (h' : t.1.1 = u.1.1),
      v ⟨(s, t), h⟩ ≫ v ⟨(t, u), h'⟩ = v ⟨(s, u), h.trans h'⟩ := by
    intro s t u h h'
    change (a s ≫ b t) ≫ a t ≫ b u = a s ≫ b u
    rw [Category.assoc, ← Category.assoc (b t), h2, ← hr' h, ← h2, Category.assoc,
      ← Category.assoc (a s), h1, ← Category.assoc, h3]
  have hv' : ∀ p q, p.1.2 ≠ q.1.1 → v p ≫ v q = 0 := by
    intro p q h
    change (a p.1.1 ≫ b p.1.2) ≫ a q.1.1 ≫ b q.1.2 = 0
    rw [← h4 p.1.2, ← h3 q.1.1]
    simp only [Category.assoc]
    rw [← Category.assoc (P.idem p.1.2.1.2 _), P.idem_comp_idem_of_ne h]
    simp
  have hd : ∀ t : PathsOfLength o m, v ⟨(t, t), rfl⟩ = P.idem t.1.2 t.2 := h1
  have hs : ∀ p, P.idem p.1.1.1.2 p.1.1.2 ≫ v p ≫ P.idem p.1.2.1.2 p.1.2.2 = v p := by
    rintro ⟨⟨s, t⟩, h⟩
    rw [← hd s, ← hd t, hv s t t h rfl, hv s s t rfl h]
  have h0 : ∀ p, v p ≠ 0 := by
    rintro ⟨⟨s, t⟩, h⟩ h5
    refine P.idem_ne_zero s.1.2 s.2 ?_
    rw [← hd s, ← hv s t s h h.symm, h5, Limits.zero_comp]
  have hf : ∀ p (f : tensorPow X m ⟶ tensorPow X m), ∃ c : k,
      P.idem p.1.1.1.2 p.1.1.2 ≫ f ≫ P.idem p.1.2.1.2 p.1.2.2 = c • v p := by
    rintro ⟨⟨s, t⟩, h⟩ f
    obtain ⟨c, hc⟩ := P.exists_eq_smul s.1.2 s.2 (f ≫ v ⟨(t, s), h.symm⟩)
    refine ⟨c, ?_⟩
    have h5 : v ⟨(t, s), h.symm⟩ ≫ P.idem s.1.2 s.2 = v ⟨(t, s), h.symm⟩ := by
      rw [← hd s, hv t s s h.symm rfl]
    rw [Category.assoc, h5] at hc
    dsimp only
    rw [← hd t, ← hv t s t h.symm h, ← Category.assoc f, ← Category.assoc, hc, Linear.smul_comp,
      ← hd s, hv s s t rfl h]
  have hz : ∀ p p', p ≠ p' → P.idem p.1.1.1.2 p.1.1.2 ≫ v p' ≫ P.idem p.1.2.1.2 p.1.2.2 = 0 := by
    intro p p' h
    rw [← hs p']
    by_cases h1 : p.1.1 = p'.1.1
    · have h2 : p'.1.2 ≠ p.1.2 := fun h2 => h (Subtype.ext (Prod.ext h1 h2.symm))
      simp only [Category.assoc, P.idem_comp_idem_of_ne h2, Limits.comp_zero]
    · simp only [Category.assoc]
      rw [← Category.assoc, P.idem_comp_idem_of_ne h1, Limits.zero_comp]
  have hli : LinearIndependent k v := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h1 := congrArg (fun f => P.idem i.1.1.1.2 i.1.1.2 ≫ f ≫ P.idem i.1.2.1.2 i.1.2.2) hg
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
      Limits.zero_comp, Limits.comp_zero] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz i j hj.symm, smul_zero])
      fun h => absurd hi h, hs] at h1
    exact (smul_eq_zero.1 h1).resolve_right (h0 i)
  have hsp : ⊤ ≤ Submodule.span k (Set.range v) := by
    intro f _
    have h1 : f = ∑ s : PathsOfLength o m, ∑ t : PathsOfLength o m,
        P.idem s.1.2 s.2 ≫ f ≫ P.idem t.1.2 t.2 := by
      simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, P.sum_idem, Category.id_comp,
        Category.comp_id]
    rw [h1]
    refine Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun t _ => ?_
    by_cases h : s.1.1 = t.1.1
    · obtain ⟨c, hc⟩ := hf ⟨(s, t), h⟩ f
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [P.idem_comp_comp_of_ne h]
      exact Submodule.zero_mem _
  refine ⟨Module.Basis.mk hli hsp, fun t => ?_, fun s t u h h' => ?_, fun p q h => ?_⟩
  · rw [Module.Basis.mk_apply, hd]
  · simp only [Module.Basis.mk_apply, hv s t u h h']
  · simp only [Module.Basis.mk_apply, hv' p q h]

include P in
/-- **The endomorphism algebras of the tensor powers.** The dimension of the algebra of
endomorphisms of `X^{⊗m}` is the number of pairs of paths with `m` arrows and the same end. -/
theorem finrank_end (m : ℕ) :
    Module.finrank k (tensorPow X m ⟶ tensorPow X m) =
      Nat.card {p : PathsOfLength o m × PathsOfLength o m // p.1.1.1 = p.2.1.1} :=
  Module.finrank_eq_nat_card_basis (P.exists_matrixUnits m).choose

include P in
/-- The endomorphisms of `X^{⊗m}` form a finite-dimensional space. -/
theorem finite_end (m : ℕ) :
    Module.Finite k (tensorPow X m ⟶ tensorPow X m) := by
  have := finite_pathsOfLength o m
  exact Module.Finite.of_basis (P.exists_matrixUnits m).choose

/-- In a graph without multiple arrows two systems of path idempotents are equal if the idempotents
that they give to paths with different ends are orthogonal. -/
theorem idem_eq [∀ x y : V, Subsingleton (x ⟶ y)] {P P' : PathIdempotents k X o}
    (h : ∀ {x y : V} (_ : x ≠ y) (s : Path o x) (t : Path o y) {m : ℕ} (hs : s.length = m)
      (ht : t.length = m), P.idem s hs ≫ P'.idem t ht = 0)
    {x : V} (t : Path o x) (ht : t.length = m) : P.idem t ht = P'.idem t ht := by
  induction t generalizing m with
  | nil =>
    subst ht
    exact P.idem_nil.trans P'.idem_nil.symm
  | @cons y z t e ih =>
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨t.length, ht.symm⟩
    have h0 : ∀ a : Star y, a ≠ ⟨z, e⟩ → a.1 ≠ z := by
      rintro ⟨z', e'⟩ h1 rfl
      exact h1 (by rw [Subsingleton.elim e' e])
    have key : ∀ Q Q' : PathIdempotents k X o, (∀ {x y : V} (_ : x ≠ y) (s : Path o x)
        (t : Path o y) {m : ℕ} (hs : s.length = m) (ht : t.length = m),
          Q.idem s hs ≫ Q'.idem t ht = 0) →
        Q.idem (t.cons e) ht ≫ addStrand (Q'.idem t (Nat.succ.inj ht)) =
            Q.idem (t.cons e) ht ≫ Q'.idem (t.cons e) ht ∧
          addStrand (Q.idem t (Nat.succ.inj ht)) ≫ Q'.idem (t.cons e) ht =
            Q.idem (t.cons e) ht ≫ Q'.idem (t.cons e) ht := by
      intro Q Q' hQ
      constructor
      · rw [Q'.addStrand_idem, Preadditive.comp_sum]
        exact Finset.sum_eq_single ⟨z, e⟩ (fun a _ ha => hQ (h0 a ha).symm _ _ _ _)
          fun h3 => absurd (Finset.mem_univ _) h3
      · rw [Q.addStrand_idem, Preadditive.sum_comp]
        exact Finset.sum_eq_single ⟨z, e⟩ (fun a _ ha => hQ (h0 a ha) _ _ _ _)
          fun h3 => absurd (Finset.mem_univ _) h3
    have hP : ∀ Q : PathIdempotents k X o, ∀ {x y : V} (_ : x ≠ y) (s : Path o x) (t : Path o y)
        {m : ℕ} (hs : s.length = m) (ht : t.length = m), Q.idem s hs ≫ Q.idem t ht = 0 :=
      fun Q x y hxy s t m hs ht => by
        simpa using Q.idem_comp_comp_of_ne hxy s t hs ht (𝟙 _)
    calc P.idem (t.cons e) ht
        = P.idem (t.cons e) ht ≫ addStrand (P'.idem t (Nat.succ.inj ht)) := by
          rw [← ih, (key P P (hP P)).1, P.idem_comp_self]
      _ = addStrand (P.idem t (Nat.succ.inj ht)) ≫ P'.idem (t.cons e) ht := by
          rw [(key P P' h).1, (key P P' h).2]
      _ = P'.idem (t.cons e) ht := by rw [ih, (key P' P' (hP P')).2, P'.idem_comp_self]

end PathIdempotents

section SingleObj

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C}

/-- In the graph with one vertex and one arrow, two paths of the same length are equal. -/
theorem path_singleObj_eq {x : SingleObj Unit} (s t : Path (SingleObj.star Unit) x)
    (h : s.length = t.length) : s = t := by
  induction s with
  | nil =>
    cases t with
    | nil => rfl
    | cons t e => exact absurd h.symm (Nat.succ_ne_zero _)
  | @cons y z s e ih =>
    cases t with
    | nil => exact absurd h (Nat.succ_ne_zero _)
    | @cons y' _ t e' =>
      obtain rfl : y = y' := SingleObj.ext
      rw [ih t (Nat.succ.inj h)]
      rfl

/-- The objects with a system of path idempotents for the graph with one vertex and one arrow are
those all of whose tensor powers are not zero and have only scalar endomorphisms. -/
theorem nonempty_pathIdempotents_singleObj_iff [∀ x : SingleObj Unit, Fintype (Star x)] :
    Nonempty (PathIdempotents k X (SingleObj.star Unit)) ↔ ∀ m, 𝟙 (tensorPow X m) ≠ 0 ∧
      ∀ f : tensorPow X m ⟶ tensorPow X m, ∃ c : k, f = c • 𝟙 (tensorPow X m) := by
  have hs : ∀ (x : SingleObj Unit) (e e' : Star x), e = e' := by
    rintro x ⟨y, e⟩ ⟨y', e'⟩
    obtain rfl : y = y' := SingleObj.ext
    rfl
  constructor
  · rintro ⟨P⟩ m
    have h : ∃ t : Path (SingleObj.star Unit) (SingleObj.star Unit), ∃ ht : t.length = m,
        P.idem t ht = 𝟙 (tensorPow X m) := by
      induction m with
      | zero => exact ⟨.nil, rfl, P.idem_nil⟩
      | succ m ih =>
        obtain ⟨t, ht, h⟩ := ih
        let e : SingleObj.star Unit ⟶ SingleObj.star Unit := ()
        refine ⟨t.cons e, congrArg (· + 1) ht, ?_⟩
        have h1 := P.addStrand_idem t ht
        rw [h, addStrand_id, Finset.sum_eq_single (⟨_, e⟩ : Star (SingleObj.star Unit))
          (fun a _ ha => absurd (hs _ _ _) ha) fun h2 => absurd (Finset.mem_univ _) h2] at h1
        exact h1.symm
    obtain ⟨t, ht, h⟩ := h
    refine ⟨fun h0 => P.idem_ne_zero t ht (h.trans h0), fun f => ?_⟩
    obtain ⟨c, hc⟩ := P.exists_eq_smul t ht f
    exact ⟨c, by simpa [h] using hc⟩
  · intro h
    exact ⟨{
      idem := fun _ m _ => 𝟙 (tensorPow X m)
      idem_nil := rfl
      addStrand_idem := fun {x} _ m _ => addStrand_id.trans (Finset.sum_eq_single
        (f := fun _ : Star x => 𝟙 (tensorPow X (m + 1))) ⟨x, ()⟩
        (fun a _ ha => absurd (hs _ _ _) ha) fun h2 => absurd (Finset.mem_univ _) h2).symm
      idem_comp_self := fun _ _ _ => Category.comp_id _
      idem_ne_zero := fun _ m _ => (h m).1
      idem_comp_of_ne := fun hne _ hs ht => absurd (path_singleObj_eq _ _ (hs.trans ht.symm)) hne
      exists_eq_smul := fun _ m _ f => by simpa using (h m).2 f
      equivalent := fun _ _ _ _ _ => ⟨𝟙 _, 𝟙 _, Category.comp_id _, Category.comp_id _⟩
      idem_comp_comp_of_ne := fun hne => absurd SingleObj.ext hne }⟩

end SingleObj

end Published5.KazhdanWenzl
