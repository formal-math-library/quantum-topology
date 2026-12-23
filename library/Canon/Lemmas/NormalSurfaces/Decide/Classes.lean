/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Computability/Primrec/List.lean
  Copyright (c) 2018 Mario Carneiro. Authors: Mario Carneiro
-/
/-
Vertices, connectedness and signs of a gluing, read from its list of numbers.
-/
import Canon.Lemmas.NormalSurface.Gluing.EdgeSearch
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# Vertices, connectedness and signs from the list of a gluing

The corner `a` of the tetrahedron `t` has the number `4 * t + a`.  Two corners are at one vertex
exactly when the end pairs that stay at them are of one class.  The glued space is connected
exactly when a labelling of the tetrahedra that is unchanged across the faces is constant, and the
signs of the tetrahedra are searched for among the labellings by zeros and ones.  All three tests
are primitive recursive in the list.

## Main definitions and results

* `NormalSurfaces.isSameVertex`, with `NormalSurfaces.isSameVertex_iff`.
* `NormalSurfaces.hasTwoVerticesList`, with `NormalSurfaces.hasTwoVerticesList_iff`.
* `NormalSurfaces.isConnectedList`, with `NormalSurfaces.isConnectedList_iff`.
* `NormalSurfaces.hasSignsList`, with `NormalSurfaces.hasSignsList_iff`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- The corners numbered `i` and `j` are at one vertex. -/
def isSameVertex (c : List ℕ) (i j : ℕ) : Bool :=
  isSameClass c (pairCode (i / 4) (i % 4) (i % 4)) (pairCode (j / 4) (j % 4) (j % 4))

/-- Some corner is at another vertex than the corner numbered zero. -/
def hasTwoVerticesList (c : List ℕ) : Bool :=
  anyBelow (4 * c.headI) fun i => !isSameVertex c 0 i

/-- A labelling of the tetrahedra that is unchanged across every face. -/
def isInvariantLabelling (c s : List ℕ) : Bool :=
  allBelow c.headI fun t => allBelow 4 fun a => s.getD t 0 == s.getD (partnerAt c t a) 0

/-- There is a tetrahedron and the labellings that are unchanged across the faces are constant. -/
def isConnectedList (c : List ℕ) : Bool :=
  decide (0 < c.headI) && (boxList c.headI 1).all fun s =>
    !isInvariantLabelling c s || allBelow c.headI fun t => s.getD t 0 == s.getD 0 0

/-- The parity of the bijection by which the face `a` of the tetrahedron `t` is glued: the number
of its inversions modulo two. -/
def inversionParity (c : List ℕ) (t a : ℕ) : ℕ :=
  (sumBelow 4 fun i => sumBelow 4 fun j =>
    bif decide (i < j) && decide (imageAt c t a j < imageAt c t a i) then 1 else 0) % 2

/-- A labelling by zeros and ones that changes across a face exactly when the bijection is even. -/
def isSignList (c s : List ℕ) : Bool :=
  allBelow c.headI fun t => allBelow 4 fun a =>
    s.getD (partnerAt c t a) 0 % 2 == (s.getD t 0 + (1 + inversionParity c t a)) % 2

/-- Some labelling gives signs to the tetrahedra. -/
def hasSignsList (c : List ℕ) : Bool :=
  (boxList c.headI 1).any fun s => isSignList c s

section Primrec

variable {α : Type*} [Primcodable α]

/-- A search of a list for a member with a property is primitive recursive. -/
theorem primrec_list_any {β : Type*} [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun x => (f x).any (p x) :=
  (Primrec.list_foldr hf (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun x => by
    induction f x with
    | nil => rfl
    | cons a L ih => simp [ih]

/-- A test of all members of a list is primitive recursive. -/
theorem primrec_list_all {β : Type*} [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun x => (f x).all (p x) :=
  (Primrec.list_foldr hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun x => by
    induction f x with
    | nil => rfl
    | cons a L ih => simp [ih]

/-- The test for one vertex is primitive recursive. -/
theorem primrec_isSameVertex {c : α → List ℕ} {i j : α → ℕ} (hc : Primrec c) (hi : Primrec i)
    (hj : Primrec j) : Primrec fun x => isSameVertex (c x) (i x) (j x) := by
  have hcode : ∀ {i : α → ℕ}, Primrec i →
      Primrec fun x => pairCode (i x / 4) (i x % 4) (i x % 4) := fun hi =>
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 16) (Primrec.nat_div.comp hi (Primrec.const 4)))
        (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_mod.comp hi (Primrec.const 4))))
      (Primrec.nat_mod.comp hi (Primrec.const 4))
  exact primrec_isSameClass hc (hcode hi) (hcode hj)

/-- The test for two vertices is primitive recursive. -/
theorem primrec_hasTwoVerticesList : Primrec hasTwoVerticesList :=
  primrec_anyBelow (Primrec.nat_mul.comp (Primrec.const 4) Primrec.list_headI)
    (Primrec.not.comp (primrec_isSameVertex Primrec.fst (Primrec.const 0) Primrec.snd)).to₂

/-- The test for an invariant labelling is primitive recursive. -/
theorem primrec_isInvariantLabelling : Primrec₂ isInvariantLabelling := by
  have hget : ∀ {β : Type} [Primcodable β] {s : β → List ℕ} {i : β → ℕ}, Primrec s → Primrec i →
      Primrec fun x => (s x).getD (i x) 0 := fun hs hi => (Primrec.list_getD 0).comp hs hi
  have ha : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      q.1.1.2.getD q.1.2 0 == q.1.1.2.getD (partnerAt q.1.1.1 q.1.2 q.2) 0 :=
    Primrec.beq.comp
      (hget (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
      (hget (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (primrec_gluingEntry (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst) Primrec.snd (Primrec.const 1)))
  exact (primrec_allBelow (α := List ℕ × List ℕ) (Primrec.list_headI.comp Primrec.fst)
    (primrec_allBelow (α := (List ℕ × List ℕ) × ℕ) (Primrec.const 4) ha.to₂).to₂).to₂

/-- The test for connectedness is primitive recursive. -/
theorem primrec_isConnectedList : Primrec isConnectedList := by
  have hget : ∀ {β : Type} [Primcodable β] {s : β → List ℕ} {i : β → ℕ}, Primrec s → Primrec i →
      Primrec fun x => (s x).getD (i x) 0 := fun hs hi => (Primrec.list_getD 0).comp hs hi
  have hconst : Primrec₂ fun c s : List ℕ =>
      allBelow c.headI fun t => s.getD t 0 == s.getD 0 0 :=
    (primrec_allBelow (α := List ℕ × List ℕ) (Primrec.list_headI.comp Primrec.fst)
      (Primrec.beq.comp (hget (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (hget (Primrec.snd.comp Primrec.fst) (Primrec.const 0))).to₂).to₂
  exact Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) Primrec.list_headI).decide
    (primrec_list_all (primrec_boxList.comp Primrec.list_headI (Primrec.const 1))
      (Primrec.or.comp (Primrec.not.comp primrec_isInvariantLabelling) hconst).to₂)

/-- The parity of the bijection at a face is primitive recursive. -/
theorem primrec_inversionParity {c : α → List ℕ} {t a : α → ℕ} (hc : Primrec c) (ht : Primrec t)
    (ha : Primrec a) : Primrec fun x => inversionParity (c x) (t x) (a x) := by
  have himg : ∀ {u : (α × ℕ) × ℕ → ℕ}, Primrec u →
      Primrec fun q : (α × ℕ) × ℕ => imageAt (c q.1.1) (t q.1.1) (a q.1.1) (u q) := fun hu =>
    primrec_gluingEntry (hc.comp (Primrec.fst.comp Primrec.fst))
      (ht.comp (Primrec.fst.comp Primrec.fst)) (ha.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.const 3) hu)
  have hj : Primrec fun q : (α × ℕ) × ℕ =>
      bif decide (q.1.2 < q.2) && decide (imageAt (c q.1.1) (t q.1.1) (a q.1.1) q.2 <
        imageAt (c q.1.1) (t q.1.1) (a q.1.1) q.1.2) then 1 else 0 :=
    Primrec.cond (Primrec.and.comp
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide
      (Primrec.nat_lt.comp (himg Primrec.snd) (himg (Primrec.snd.comp Primrec.fst))).decide)
      (Primrec.const 1) (Primrec.const 0)
  exact Primrec.nat_mod.comp (primrec_sumBelow (Primrec.const 4)
    (primrec_sumBelow (α := α × ℕ) (Primrec.const 4) hj.to₂).to₂) (Primrec.const 2)

/-- The search for signs is primitive recursive. -/
theorem primrec_hasSignsList : Primrec hasSignsList := by
  have hc : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have htest : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      q.1.1.2.getD (partnerAt q.1.1.1 q.1.2 q.2) 0 % 2 ==
        (q.1.1.2.getD q.1.2 0 + (1 + inversionParity q.1.1.1 q.1.2 q.2)) % 2 :=
    Primrec.beq.comp
      (Primrec.nat_mod.comp ((Primrec.list_getD 0).comp hs
        (primrec_gluingEntry hc ht Primrec.snd (Primrec.const 1))) (Primrec.const 2))
      (Primrec.nat_mod.comp (Primrec.nat_add.comp ((Primrec.list_getD 0).comp hs ht)
        (Primrec.nat_add.comp (Primrec.const 1) (primrec_inversionParity hc ht Primrec.snd)))
        (Primrec.const 2))
  exact primrec_list_any (primrec_boxList.comp Primrec.list_headI (Primrec.const 1))
    (primrec_allBelow (α := List ℕ × List ℕ) (Primrec.list_headI.comp Primrec.fst)
      (primrec_allBelow (α := (List ℕ × List ℕ) × ℕ) (Primrec.const 4) htest.to₂).to₂).to₂

end Primrec

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The classes of the corners from the list are the vertices. -/
theorem isSameVertex_iff (p q : Fin n × Fin 4) :
    isSameVertex g.numberList (4 * p.1.val + p.2.val) (4 * q.1.val + q.2.val) = true ↔
      g.vertex p.1 p.2 = g.vertex q.1 q.2 := by
  have hcode : ∀ r : Fin n × Fin 4, pairCode ((4 * r.1.val + r.2.val) / 4)
      ((4 * r.1.val + r.2.val) % 4) ((4 * r.1.val + r.2.val) % 4) =
      (pairIndex (r.1, r.2, r.2)).val := fun r => by
    simp only [pairIndex, show (4 * r.1.val + r.2.val) / 4 = r.1.val by omega,
      show (4 * r.1.val + r.2.val) % 4 = r.2.val by omega]
  rw [isSameVertex, hcode, hcode, g.isSameClass_iff, codePair_pairIndex, codePair_pairIndex,
    g.vertex_eq_vertex_iff p q]
  rfl

/-- The numbers of the corners. -/
theorem exists_corner_code {i : ℕ} (hi : i < 4 * n) :
    ∃ p : Fin n × Fin 4, 4 * p.1.val + p.2.val = i :=
  ⟨(⟨i / 4, by omega⟩, ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩), Nat.div_add_mod i 4⟩

/-- **The test finds two different vertices.** -/
theorem hasTwoVerticesList_iff :
    hasTwoVerticesList g.numberList = true ↔
      ∃ p q : Fin n × Fin 4, g.vertex p.1 p.2 ≠ g.vertex q.1 q.2 := by
  simp only [hasTwoVerticesList, headI_numberList, anyBelow_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨q, rfl⟩ := exists_corner_code hi
    refine ⟨(⟨0, by omega⟩, 0), q, fun e => ?_⟩
    have := (isSameVertex_iff g (⟨0, by omega⟩, 0) q).2 e
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] at this
    rw [this] at h
    exact Bool.noConfusion h
  · rintro ⟨p, q, hne⟩
    have hn : 0 < n := p.1.pos
    have key : ∀ r : Fin n × Fin 4, isSameVertex g.numberList 0 (4 * r.1.val + r.2.val) = true ↔
        g.vertex ⟨0, hn⟩ 0 = g.vertex r.1 r.2 := fun r => by
      simpa using isSameVertex_iff g (⟨0, hn⟩, 0) r
    by_contra! h
    refine hne (((key p).1 ?_).symm.trans ((key q).1 ?_)) <;>
      exact Bool.eq_true_of_not_eq_false (h _ (by omega))

/-- **The test decides connectedness.** -/
theorem isConnectedList_iff :
    isConnectedList g.numberList = true ↔ ConnectedSpace g.space := by
  simp only [isConnectedList, headI_numberList, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', isInvariantLabelling,
    allBelow_iff_forall_fin, beq_iff_eq, ← Bool.not_eq_true]
  constructor
  · rintro ⟨hn', H⟩
    have hn : 0 < n := of_decide_eq_true hn'
    let t₀ : Fin n := ⟨0, hn⟩
    let piece (t : Fin n) : Set g.space := Set.range fun y => Quot.mk g.Glued ⟨t, y⟩
    have hpiece : ∀ t, IsPreconnected (piece t) := fun t =>
      have : PreconnectedSpace (stdSimplex ℝ (Fin 4)) :=
        Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 4)).isPreconnected
      isPreconnected_range (continuous_quot_mk.comp continuous_sigmaMk)
    let C : Set g.space := connectedComponent (g.vertex t₀ 0)
    have hbase : piece t₀ ⊆ C :=
      (hpiece t₀).subset_connectedComponent ⟨_, rfl⟩
    classical
    let lab (t : Fin n) : ℕ := if piece t ⊆ C then 1 else 0
    have hstep : ∀ (t : Fin n) (a : Fin 4), piece t ⊆ C → piece (g.partner (t, a)).1 ⊆ C := by
      intro t a ht
      obtain ⟨b, hb⟩ := (by decide : ∀ a : Fin 4, ∃ b, a ≠ b) a
      have hv : g.vertex (g.partner (t, a)).1 (g.vertexMap (t, a) b) = g.vertex t b :=
        (Quot.sound ⟨a, by simp [hb], rfl, fun c => by simp [Pi.single_apply]⟩).symm
      have hmem : g.vertex t b ∈ C := ht ⟨_, rfl⟩
      have hin : g.vertex (g.partner (t, a)).1 (g.vertexMap (t, a) b) ∈
          piece (g.partner (t, a)).1 := ⟨_, rfl⟩
      refine ((hpiece _).subset_connectedComponent hin).trans ?_
      rw [hv]
      exact (connectedComponent_eq hmem).symm.subset
    have hlab : ∀ (t : Fin n) (a : Fin 4), lab t = lab (g.partner (t, a)).1 := by
      intro t a
      have hback : piece (g.partner (t, a)).1 ⊆ C → piece t ⊆ C := fun h => by
        simpa [g.partner_partner] using hstep _ (g.partner (t, a)).2 h
      simp only [lab]
      split_ifs with h1 h2 h2
      exacts [rfl, absurd (hstep t a h1) h2, absurd (hback h2) h1, rfl]
    have hget : ∀ t : Fin n, (List.ofFn lab).getD t 0 = lab t := fun t => by simp
    have hall : ∀ t, piece t ⊆ C := by
      intro t
      rcases H (List.ofFn lab) (mem_boxList.2 ⟨by simp, fun v hv => by
        obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hv
        simp only [lab]
        split_ifs <;> omega⟩) with h | h
      · exact absurd (fun u a => by
          rw [g.partnerAt_numberList, hget, hget]; exact hlab u a) h
      · have h1 := h t
        rw [hget, show (List.ofFn lab).getD 0 0 = lab t₀ from hget t₀] at h1
        simpa [lab, hbase] using h1
    refine connectedSpace_iff_connectedComponent.2 ⟨g.vertex t₀ 0, Set.eq_univ_of_forall fun z =>
        ?_⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep z
    exact hall t ⟨y, rfl⟩
  · intro hcon
    obtain ⟨z⟩ := hcon.toNonempty
    obtain ⟨⟨t₁, -⟩, -⟩ := Quot.exists_rep z
    refine ⟨decide_eq_true t₁.pos, fun s _ => ?_⟩
    by_cases hinv : ∀ (t : Fin n) (a : Fin 4),
        s.getD t 0 = s.getD (partnerAt g.numberList t a) 0
    swap
    · exact Or.inl hinv
    refine Or.inr fun t => ?_
    let f : g.space → ℕ := Quot.lift (fun p => s.getD p.1 0) fun p q ⟨a, _, hq, _⟩ => by
      rw [← hq, ← g.partnerAt_numberList]
      exact hinv p.1 a
    have hf : IsLocallyConstant f := by
      refine (IsLocallyConstant.iff_continuous _).2 (continuous_quot_lift _ ?_)
      exact continuous_sigma fun t => (continuous_const : Continuous fun _ => s.getD (t : ℕ) 0)
    exact hf.apply_eq_of_preconnectedSpace (g.vertex t 0) (g.vertex ⟨0, t.pos⟩ 0)

/-- The parity of the inversions gives the sign. -/
theorem inversionParity_eq (t : Fin n) (a : Fin 4) :
    inversionParity g.numberList t a =
      if Equiv.Perm.sign (g.vertexMap (t, a)) = 1 then 0 else 1 := by
  have key : ∀ σ : Equiv.Perm (Fin 4), (∑ i : Fin 4, ∑ j : Fin 4,
      bif decide (i.val < j.val) && decide ((σ j).val < (σ i).val) then 1 else 0) % 2 =
      if Equiv.Perm.sign σ = 1 then 0 else 1 := by decide
  rw [← key, inversionParity, sumBelow_eq_univ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumBelow_eq_univ]
  simp only [g.imageAt_numberList]

/-- **The search decides whether the tetrahedra have signs.** -/
theorem hasSignsList_iff : hasSignsList g.numberList = true ↔ HasSigns g := by
  simp only [hasSignsList, headI_numberList, List.any_eq_true, isSignList,
    allBelow_iff_forall_fin, beq_iff_eq, g.partnerAt_numberList, inversionParity_eq g]
  have key : ∀ u v w : ℕ, (u % 2 = (v + w) % 2) ↔ (u : ZMod 2) = (v : ZMod 2) + (w : ZMod 2) :=
    fun u v w => by rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  constructor
  · rintro ⟨s, -, h⟩
    refine ⟨fun t => (s.getD t 0 : ZMod 2), fun f => ?_⟩
    refine ((key _ _ _).1 (h f.1 f.2)).trans ?_
    split_ifs <;> simp only [Nat.cast_add, Nat.cast_one, add_zero,
      CharTwo.add_self_eq_zero]
  · rintro ⟨μ, hμ⟩
    have hget : ∀ t : Fin n, (List.ofFn fun t => (μ t).val).getD t 0 = (μ t).val := fun t => by
      simp
    refine ⟨List.ofFn fun t => (μ t).val, mem_boxList.2 ⟨by simp, fun v hv => ?_⟩, fun t a => ?_⟩
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hv
      exact Nat.le_of_lt_succ (ZMod.val_lt _)
    · rw [key, hget, hget, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hμ (t, a)]
      split_ifs <;> simp only [Nat.cast_add, Nat.cast_one, add_zero,
        CharTwo.add_self_eq_zero]

end NormalSurfaces
