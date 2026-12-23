import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Connected
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Space
import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Polynomial

/-!
# The universal weight system respects the relations

The sum over labellings of the products of structure constants is unchanged by isomorphisms and
satisfies AS, IHX and STU, as soon as the values of the words of labels along the intervals satisfy
the commutation relation. So it is a linear map on the space of Jacobi diagrams.

## Main definitions

* `Canon.FiniteType.UniversalWeight.wordValue`: the value for any values of words of labels.
* `Canon.FiniteType.UniversalWeight.evalOpenMap`: the value of open diagrams as a linear map.
* `Canon.FiniteType.UniversalWeight.evalPolyMap`: the polynomial value as a linear map.
* `Canon.FiniteType.UniversalWeight.evalIntervalMap`: the value of diagrams on the interval as a
  linear map.
-/

noncomputable section

namespace Canon.FiniteType.UniversalWeight

open JacobiDiagram

variable {R : Type*} [CommRing R] {X Y : Skeleton} {C C' β : Type*} [Fintype β]

/-- A product with the sign of one factor changed. -/
theorem mul_mul_eq_neg {A : Type*} [CommRing A] {a a' b b' : A} (ha : a' = -a) (hb : b' = b)
    (c : A) : a' * b' * c = -(a * b * c) := by
  rw [ha, hb, neg_mul, neg_mul]

/-- Labellings are carried along a bijection of ends that commutes with the edges. -/
def labellingEquiv {D : JacobiDiagram X C} {E : JacobiDiagram Y C'} (F : D.Ends ≃ E.Ends)
    (hF : ∀ a, E.mate (F a) = F (D.mate a)) : Labelling D β ≃ Labelling E β :=
  (F.arrowCongr (Equiv.refl β)).subtypeEquiv fun ℓ => by
    refine ⟨fun h b => ?_, fun h a => ?_⟩
    · obtain ⟨a, rfl⟩ := F.surjective b
      simp [hF, h a]
    · simpa [hF] using h (F a)

omit [Fintype β] in
/-- The carried labelling at the image of an end. -/
theorem labellingEquiv_apply {D : JacobiDiagram X C} {E : JacobiDiagram Y C'} (F : D.Ends ≃ E.Ends)
    (hF : ∀ a, E.mate (F a) = F (D.mate a)) (ℓ : Labelling D β) (a : D.Ends) :
    (labellingEquiv F hF ℓ).1 (F a) = ℓ.1 a := by
  simp [labellingEquiv]

/-- Labellings with a permutation of the ends applied. -/
def rewireLabelling (D : JacobiDiagram X C) (g : Equiv.Perm D.Ends) :
    Labelling D β ≃ Labelling (D.rewire g) β :=
  labellingEquiv (D := D) (E := D.rewire g) g fun a => rewire_mate D g a

/-- The structure constants do not see a rotation of their arguments. -/
theorem constants_rotate (l : Fin 3 → β) (i : Fin 3) :
    (constants R C β).f (l i) (l (i + 1)) (l (i + 2)) = (constants R C β).f (l 0) (l 1) (l 2) := by
  have h : ∀ a b c, (constants R C β).f b c a = (constants R C β).f a b c := fun a b c => by
    rw [(constants R C β).swap_right b a c, (constants R C β).swap_left a b c, neg_neg]
  fin_cases i
  · rfl
  · exact h _ _ _
  · exact (h _ _ _).trans (h _ _ _)

variable {M : Type*} [AddCommGroup M] [Module (Coeff R C β) M]
  (W : (X.Component → List β) → M)

/-- The value of one labelling: the product of structure constants and leg variables times the
value of the words of labels along the skeleton. -/
def labelValue (D : JacobiDiagram X C) (l : D.Ends → β) : M :=
  labelTerm (R := R) D l • W fun x => List.ofFn fun p => l (pointEnd x p)

open scoped Classical in
/-- The sum over labellings of the products of structure constants and leg variables, each times
the value of its words of labels along the skeleton. -/
def wordValue (D : JacobiDiagram X C) : M :=
  ∑ ℓ : Labelling D β, labelValue (R := R) W D ℓ.1

open scoped Classical in
/-- The value after a permutation of the ends, over the labellings before it. -/
theorem wordValue_rewire (D : JacobiDiagram X C) (k : Equiv.Perm D.Ends) :
    wordValue (R := R) W (D.rewire k) =
      ∑ ℓ : Labelling D β, labelValue (R := R) W D fun z => ℓ.1 (k.symm z) := by
  rw [wordValue, ← (rewireLabelling D k).sum_comp]
  rfl

/-- Reversing the cyclic order at a vertex changes the sign. -/
theorem wordValue_flipVertex (D : JacobiDiagram X C) (w : Fin D.numVertices) :
    wordValue (R := R) W (D.flipVertex w) = -wordValue (R := R) W D := by
  classical
  rw [JacobiDiagram.flipVertex, wordValue_rewire, wordValue, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hfix : ∀ r, Equiv.swap (vertexEnd (k := D.numPoints) (l := D.numLegs) w 1) (vertexEnd w 2)
      (.inr r) = .inr r := fun r => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [Equiv.symm_swap, labelValue, labelValue, ← neg_smul]
  simp only [hfix]
  refine congrArg (· • _) ?_
  simp only [labelTerm, hfix]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ w),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ w)]
  refine mul_mul_eq_neg ?_ (Finset.prod_congr rfl fun v hv => ?_) _
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact (constants R C β).swap_right _ _ _
  · have hne : v ≠ w := by simpa using hv
    simp [Equiv.swap_apply_of_ne_of_ne, hne]

open scoped Classical in
/-- The label `x` put on the edge at the end `a`. -/
def relabelEdge (D : JacobiDiagram X C) (a : D.Ends) (x : β) (ℓ : Labelling D β) : Labelling D β :=
  ⟨fun z => if z = a ∨ z = D.mate a then x else ℓ.1 z, fun z => by
    have e1 : D.mate z = a ↔ z = D.mate a :=
      ⟨fun h => h ▸ (D.mate_mate z).symm, fun h => h ▸ D.mate_mate a⟩
    have e2 : D.mate z = D.mate a ↔ z = a := D.mate_involutive.injective.eq_iff
    simp only [e1, e2, ℓ.2, or_comm]⟩

variable [Algebra ℚ R]

open scoped Classical in
/-- A sum over labellings vanishes when it does after summing over the label of one edge. -/
theorem sum_eq_zero_of_sum_relabelEdge (R : Type*) [CommRing R] [Algebra ℚ R]
    [Module (Coeff R C β) M] (D : JacobiDiagram X C) (a : D.Ends)
    (F : Labelling D β → M) (h : ∀ ℓ, ∑ x, F (relabelEdge D a x ℓ) = 0) :
    ∑ ℓ, F ℓ = 0 := by
  rcases isEmpty_or_nonempty (Labelling D β) with hE | ⟨⟨ℓ₀⟩⟩
  · exact Finset.sum_eq_zero fun ℓ _ => hE.elim ℓ
  let e : Equiv.Perm (Labelling D β × β) := Function.Involutive.toPerm
    (fun p => (relabelEdge D a p.2 p.1, p.1.1 a)) fun p => by
      refine Prod.ext (Subtype.ext (funext fun z => ?_)) (by simp [relabelEdge])
      simp only [relabelEdge]
      split_ifs with hz
      · rcases hz with rfl | rfl
        exacts [rfl, (p.1.2 a).symm]
      · rfl
  have key : (Fintype.card β : Coeff R C β) • ∑ ℓ, F ℓ = 0 := by
    calc (Fintype.card β : Coeff R C β) • ∑ ℓ, F ℓ = ∑ p : Labelling D β × β, F p.1 := by
          rw [Fintype.sum_prod_type, Finset.smul_sum]
          simp [Nat.cast_smul_eq_nsmul]
      _ = ∑ p : Labelling D β × β, F (e p).1 := (Equiv.sum_comp e _).symm
      _ = 0 := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun ℓ _ => h ℓ
  have hu : algebraMap ℚ (Coeff R C β) (1 / (Fintype.card β : ℚ)) * (Fintype.card β : Coeff R C β) =
      1 := by
    have : 0 < Fintype.card β := Fintype.card_pos_iff.2 ⟨ℓ₀.1 a⟩
    rw [← map_natCast (algebraMap ℚ (Coeff R C β)), ← map_mul, one_div_mul_cancel (by positivity),
      map_one]
  rw [← one_smul (Coeff R C β) (∑ ℓ, F ℓ), ← hu, ← smul_smul, key, smul_zero]

/-- The IHX relation. -/
theorem wordValue_ihx (D : JacobiDiagram X C) {u : Fin D.numVertices} {i : Fin 3}
    {w : Fin D.numVertices} {j : Fin 3} (huw : u ≠ w)
    (h : D.mate (vertexEnd u i) = vertexEnd w j) :
    wordValue (R := R) W D + wordValue (R := R) W (D.rewire (D.ihxCycle u i w j)) +
      wordValue (R := R) W (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) = 0 := by
  classical
  set g : Equiv.Perm D.Ends := D.ihxCycle u i w j
  let T : (D.Ends → β) → M := labelValue (R := R) W D
  rw [wordValue_rewire, wordValue_rewire, wordValue, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine sum_eq_zero_of_sum_relabelEdge R D (vertexEnd u i) _ fun ℓ => ?_
  have hgfix : ∀ v k, v ≠ u → v ≠ w → g.symm (vertexEnd v k) = vertexEnd v k := fun v k hu hw => by
    rw [Equiv.symm_apply_eq]
    simp [g, ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hu, hw]
  have hgb : ∀ r, g.symm (.inr r) = .inr r := fun r => by
    rw [Equiv.symm_apply_eq]
    simp [g, ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have hne3 : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by decide
  obtain ⟨i1, i2, i12⟩ := hne3 i
  obtain ⟨j1, j2, j12⟩ := hne3 j
  have hu0 : g.symm (vertexEnd u i) = vertexEnd u i := by
    rw [Equiv.symm_apply_eq]
    simp [g, ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, i1.symm, i2.symm, huw]
  have hw0 : g.symm (vertexEnd w j) = vertexEnd w j := by
    rw [Equiv.symm_apply_eq]
    simp [g, ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, j1.symm, huw.symm]
  have hw2 : g.symm (vertexEnd w (j + 2)) = vertexEnd w (j + 2) := by
    rw [Equiv.symm_apply_eq]
    simp [g, ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, j12.symm, huw.symm]
  have hu1 : g.symm (vertexEnd u (i + 1)) = vertexEnd w (j + 1) := by
    rw [Equiv.symm_apply_eq]
    simp [g, ihxCycle, Equiv.Perm.mul_apply]
  have hu2 : g.symm (vertexEnd u (i + 2)) = vertexEnd u (i + 1) := by
    rw [Equiv.symm_apply_eq]
    simp [g, ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, i12, huw]
  have hw1 : g.symm (vertexEnd w (j + 1)) = vertexEnd u (i + 2) := by
    rw [Equiv.symm_apply_eq]
    simp [g, ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, huw.symm]
  set K : Coeff R C β := (∏ v ∈ (Finset.univ.erase u).erase w, (constants R C β).f
      (ℓ.1 (vertexEnd v 0)) (ℓ.1 (vertexEnd v 1)) (ℓ.1 (vertexEnd v 2))) *
    ∏ r, legVar (D.colour r) (ℓ.1 (legEnd r))
  set V : M := W fun x => List.ofFn fun p => ℓ.1 (pointEnd x p)
  have hrel : ∀ x z, z ≠ vertexEnd u i → z ≠ vertexEnd w j →
      (relabelEdge D (vertexEnd u i) x ℓ).1 z = ℓ.1 z := fun x z h1 h2 => by
    simp [relabelEdge, h, h1, h2]
  have hat : ∀ x, (relabelEdge D (vertexEnd u i) x ℓ).1 (vertexEnd u i) = x ∧
      (relabelEdge D (vertexEnd u i) x ℓ).1 (vertexEnd w j) = x := fun x => by
    simp [relabelEdge, h]
  have hT : ∀ x (k : Equiv.Perm D.Ends), (∀ v i, v ≠ u → v ≠ w → k (vertexEnd v i) = vertexEnd v i)
      →
      (∀ r, k (.inr r) = .inr r) → k (vertexEnd u i) = vertexEnd u i →
      k (vertexEnd w j) = vertexEnd w j →
      T (fun z => (relabelEdge D (vertexEnd u i) x ℓ).1 (k z)) =
        (K * ((constants R C β).f x
            ((relabelEdge D (vertexEnd u i) x ℓ).1 (k (vertexEnd u (i + 1))))
            ((relabelEdge D (vertexEnd u i) x ℓ).1 (k (vertexEnd u (i + 2)))) *
          (constants R C β).f x
            ((relabelEdge D (vertexEnd u i) x ℓ).1 (k (vertexEnd w (j + 1))))
            ((relabelEdge D (vertexEnd u i) x ℓ).1 (k (vertexEnd w (j + 2)))))) • V := by
    intro x k hk hkb hku hkw
    refine congrArg₂ (· • ·) ?_ (congrArg W (funext fun y => congrArg List.ofFn
      (funext fun p => ?_)))
    · rw [labelTerm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨huw.symm, Finset.mem_univ w⟩)]
      have e1 := constants_rotate (R := R) (C := C)
        (fun r => (relabelEdge D (vertexEnd u i) x ℓ).1 (k (vertexEnd u r))) i
      have e2 := constants_rotate (R := R) (C := C)
        (fun r => (relabelEdge D (vertexEnd u i) x ℓ).1 (k (vertexEnd w r))) j
      simp only [hku, hkw, (hat x).1, (hat x).2] at e1 e2
      rw [← e1, ← e2]
      have e3 : ∀ v ∈ (Finset.univ.erase u).erase w, ∀ r,
          (relabelEdge D (vertexEnd u i) x ℓ).1 (k (vertexEnd v r)) = ℓ.1 (vertexEnd v r) := by
        intro v hv r
        obtain ⟨hvw, hv'⟩ := Finset.mem_erase.1 hv
        have hvu := Finset.ne_of_mem_erase hv'
        rw [hk v r hvu hvw, hrel _ _ (by simp [hvu]) (by simp [hvw])]
      rw [Finset.prod_congr rfl fun v hv => by rw [e3 v hv 0, e3 v hv 1, e3 v hv 2],
        Finset.prod_congr rfl (g := fun r => legVar (D.colour r) (ℓ.1 (legEnd r)))
          fun r _ => by rw [hkb, hrel _ _ (by simp) (by simp)]]
      simp only [K]
      ring
    · exact (congrArg (relabelEdge D (vertexEnd u i) x ℓ).1 (hkb _)).trans
        (hrel _ _ (by simp) (by simp))
  have hm : ∀ z, (g * g).symm z = g.symm (g.symm z) := fun z => rfl
  have t0 := fun x => hT x 1 (fun _ _ _ _ => rfl) (fun _ => rfl) rfl rfl
  have t1 := fun x => hT x g.symm hgfix hgb hu0 hw0
  have t2 := fun x => hT x (g * g).symm
    (fun v r hu hw => by
      rw [hm, hgfix v r hu hw, hgfix v r hu hw])
    (fun r => by rw [hm, hgb, hgb])
    (by rw [hm, hu0, hu0]) (by rw [hm, hw0, hw0])
  simp only [Equiv.Perm.one_apply, hm, hu1, hu2, hw1, hw2] at t0 t1 t2
  have r1 : ∀ x, (relabelEdge D (vertexEnd u i) x ℓ).1 (vertexEnd u (i + 1)) =
      ℓ.1 (vertexEnd u (i + 1)) := fun x => hrel _ _ (by simp [i1]) (by simp [huw])
  have r2 : ∀ x, (relabelEdge D (vertexEnd u i) x ℓ).1 (vertexEnd u (i + 2)) =
      ℓ.1 (vertexEnd u (i + 2)) := fun x => hrel _ _ (by simp [i2]) (by simp [huw])
  have r3 : ∀ x, (relabelEdge D (vertexEnd u i) x ℓ).1 (vertexEnd w (j + 1)) =
      ℓ.1 (vertexEnd w (j + 1)) := fun x => hrel _ _ (by simp [huw.symm]) (by simp [j1])
  have r4 : ∀ x, (relabelEdge D (vertexEnd u i) x ℓ).1 (vertexEnd w (j + 2)) =
      ℓ.1 (vertexEnd w (j + 2)) := fun x => hrel _ _ (by simp [huw.symm]) (by simp [j2])
  simp only [r1, r2, r3, r4] at t0 t1 t2
  show ∑ x, (T (fun z => (relabelEdge D (vertexEnd u i) x ℓ).1 z) +
    T (fun z => (relabelEdge D (vertexEnd u i) x ℓ).1 (g.symm z)) +
    T fun z => (relabelEdge D (vertexEnd u i) x ℓ).1 (g.symm (g.symm z))) = 0
  rw [Finset.sum_congr rfl fun x _ => congrArg₂ (· + ·) (congrArg₂ (· + ·) (t0 x) (t1 x)) (t2 x)]
  simp only [← add_smul, ← mul_add, ← Finset.sum_smul, ← Finset.mul_sum]
  set A := ℓ.1 (vertexEnd u (i + 1))
  set B := ℓ.1 (vertexEnd u (i + 2))
  set P := ℓ.1 (vertexEnd w (j + 1))
  set E := ℓ.1 (vertexEnd w (j + 2))
  have hrot : ∀ x p q, (constants R C β).f p q x = (constants R C β).f x p q := fun x p q =>
    constants_rotate (R := R) (C := C) ![x, p, q] 1
  have hj := (constants R C β).jacobi A B P E
  simp only [hrot] at hj
  rw [show ∑ x, ((constants R C β).f x A B * (constants R C β).f x P E +
      (constants R C β).f x P A * (constants R C β).f x B E +
      (constants R C β).f x B P * (constants R C β).f x A E) = 0 from
    (Finset.sum_congr rfl fun x _ => add_right_comm _ _ _).trans hj, mul_zero]
  exact zero_smul (Coeff R C β) V

open scoped Classical in
/-- Labellings of a diagram with two merged points are labellings of the diagram and one more
label. -/
def mergeLabelling (D : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < D.numPoints x) : Labelling (D.mergePoints x p hp) β ≃ Labelling D β × β where
  toFun L := ⟨⟨fun a => L.1 (D.mergeEnd x p hp (.inl a)), fun a => by
    have := L.2 (D.mergeEnd x p hp (.inl a))
    rwa [D.mate_mergePoints x p hp] at this⟩, L.1 (D.mergeEnd x p hp (.inr 0))⟩
  invFun q := ⟨fun z => Sum.elim q.1.1 (fun _ => q.2)
      (Fintype.bijInv (D.mergeEnd_bijective x p hp) z), fun z => by
    obtain ⟨e, rfl⟩ := (D.mergeEnd_bijective x p hp).2 z
    simp only [D.mate_mergePoints x p hp,
      Fintype.leftInverse_bijInv (D.mergeEnd_bijective x p hp) _]
    rcases e with e | e
    exacts [q.1.2 e, rfl]⟩
  left_inv L := Subtype.ext (funext fun z => by
    obtain ⟨e, rfl⟩ := (D.mergeEnd_bijective x p hp).2 z
    simp only [Fintype.leftInverse_bijInv (D.mergeEnd_bijective x p hp) _]
    rcases e with e | e
    · rfl
    · fin_cases e
      · rfl
      · have := L.2 (D.mergeEnd x p hp (.inr 0))
        rw [D.mate_mergePoints x p hp] at this
        exact this.symm)
  right_inv q := by
    refine Prod.ext (Subtype.ext (funext fun a => ?_)) ?_ <;>
      simp [Fintype.leftInverse_bijInv (D.mergeEnd_bijective x p hp) _]

omit [Fintype β] [Algebra ℚ R] in
/-- A list around two neighbouring places. -/
theorem take_append_two {n : ℕ} (l : Fin n → β) (p : ℕ) (hp : p + 1 < n) :
    List.ofFn l = (List.ofFn l).take p ++ [l ⟨p, by omega⟩, l ⟨p + 1, hp⟩] ++
      (List.ofFn l).drop (p + 2) := by
  conv_lhs => rw [← List.take_append_drop p (List.ofFn l)]
  rw [List.append_assoc]
  refine congrArg _ ?_
  rw [List.drop_eq_getElem_cons (show p < (List.ofFn l).length by simp; omega),
    List.drop_eq_getElem_cons (show p + 1 < (List.ofFn l).length by simp; omega)]
  simp

omit [Fintype β] [Algebra ℚ R] in
/-- A list with two neighbouring entries replaced by one. -/
theorem ofFn_merge {n n' : ℕ} (hn : n' = n - 1) (l : Fin n → β) (L : Fin n' → β) (p : ℕ)
    (hp : p + 1 < n) (c : β) (hlt : ∀ q (_ : q < p), L ⟨q, by omega⟩ = l ⟨q, by omega⟩)
    (heq : L ⟨p, by omega⟩ = c)
    (hgt : ∀ q (_ : p < q) (h' : q < n'), L ⟨q, h'⟩ = l ⟨q + 1, by omega⟩) :
    List.ofFn L = (List.ofFn l).take p ++ [c] ++ (List.ofFn l).drop (p + 2) := by
  refine List.ext_getElem (by simp; omega) fun q h₁ h₂ => ?_
  have hq : q < n' := by simpa using h₁
  rw [List.getElem_ofFn]
  rcases lt_trichotomy q p with h | rfl | h
  · rw [hlt q h]
    simp [List.getElem_append, h]
    grind
  · rw [heq]
    simp [show min q n = q by omega]
  · rw [hgt q h hq]
    simp [List.getElem_append]
    grind

omit [Fintype β] [Algebra ℚ R] in
/-- A list with two neighbouring entries exchanged. -/
theorem ofFn_swap {n : ℕ} (l L : Fin n → β) (p : ℕ) (hp : p + 1 < n)
    (h1 : L ⟨p, by omega⟩ = l ⟨p + 1, hp⟩) (h2 : L ⟨p + 1, hp⟩ = l ⟨p, by omega⟩)
    (h : ∀ q, q.val ≠ p → q.val ≠ p + 1 → L q = l q) :
    List.ofFn L = (List.ofFn l).take p ++ [l ⟨p + 1, hp⟩, l ⟨p, by omega⟩] ++
      (List.ofFn l).drop (p + 2) := by
  refine List.ext_getElem (by simp; omega) fun q h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  rcases eq_or_ne q p with rfl | hne
  · rw [h1]
    simp [show min q n = q by omega]
  rcases eq_or_ne q (p + 1) with rfl | hne'
  · rw [h2]
    simp [show min p n = p by omega]
  · rw [h _ hne hne']
    simp [List.getElem_append]
    grind

/-- The words of labels satisfy the commutation relation. -/
def IsCommutator (W : (X.Component → List β) → M) : Prop :=
  ∀ (x : X.Component) (ws : X.Component → List β) (l₁ l₂ : List β) (a b : β),
    ∑ c, (constants R C β).f b a c • W (Function.update ws x (l₁ ++ [c] ++ l₂)) =
      W (Function.update ws x (l₁ ++ [a, b] ++ l₂)) - W (Function.update ws x (l₁ ++ [b, a] ++ l₂))

omit [Algebra ℚ R] in
/-- The STU relation. -/
theorem wordValue_stu (hW : IsCommutator (R := R) (C := C) W) (D : JacobiDiagram X C)
    (x : X.Component) (p : ℕ) (hp : p + 1 < D.numPoints x) :
    wordValue (R := R) W (D.mergePoints x p hp) =
      wordValue (R := R) W D - wordValue (R := R) W (D.swapPoints x p hp) := by
  classical
  rw [wordValue, ← (mergeLabelling D x p hp).symm.sum_comp, Fintype.sum_prod_type,
    JacobiDiagram.swapPoints, wordValue_rewire, Equiv.symm_swap, wordValue]
  simp only [labelValue]
  refine ((Finset.sum_congr rfl fun ℓ _ => ?_)).trans (Finset.sum_sub_distrib _ _)
  set a := ℓ.1 (pointEnd x ⟨p, by omega⟩)
  set b := ℓ.1 (pointEnd x ⟨p + 1, hp⟩)
  set l₁ := (List.ofFn fun q => ℓ.1 (pointEnd x q)).take p with hl₁
  set l₂ := (List.ofFn fun q => ℓ.1 (pointEnd x q)).drop (p + 2) with hl₂
  set ws : X.Component → List β := fun y => List.ofFn fun q => ℓ.1 (pointEnd y q) with hws
  have hx : ws x = l₁ ++ [a, b] ++ l₂ := take_append_two _ p hp
  let E := D.mergePoints x p hp
  let L : β → E.Ends → β := fun c => ((mergeLabelling D x p hp).symm (ℓ, c)).1
  have hL : ∀ c z, L c (D.mergeEnd x p hp z) = Sum.elim ℓ.1 (fun _ => c) z := fun c z => by
    show Sum.elim _ _ (Fintype.bijInv _ _) = _
    rw [Fintype.leftInverse_bijInv (D.mergeEnd_bijective x p hp) z]
  have hterm : ∀ c, labelTerm (R := R) E (L c) =
      labelTerm D ℓ.1 * (constants R C β).f b a c := by
    intro c
    have e0 : L c (vertexEnd (Fin.last _) 0) = c :=
      (congrArg (L c) (show vertexEnd (Fin.last _) 0 = D.mergeEnd x p hp (.inr 0) from rfl)).trans
        (hL c _)
    have e1 : L c (vertexEnd (Fin.last _) 1) = b :=
      (congrArg (L c) (show vertexEnd (Fin.last _) 1 =
        D.mergeEnd x p hp (.inl (pointEnd x ⟨p + 1, hp⟩)) by simp [mergeEnd])).trans (hL c _)
    have e2 : L c (vertexEnd (Fin.last _) 2) = a :=
      (congrArg (L c) (show vertexEnd (Fin.last _) 2 =
        D.mergeEnd x p hp (.inl (pointEnd x ⟨p, by omega⟩)) by simp [mergeEnd])).trans (hL c _)
    show (∏ v : Fin (D.numVertices + 1), _) * _ = _
    rw [Fin.prod_univ_castSucc, e0, e1, e2, labelTerm]
    have hv : ∀ (v : Fin D.numVertices) r, L c (vertexEnd v.castSucc r) = ℓ.1 (vertexEnd v r) :=
      fun v r => hL c (.inl (vertexEnd v r))
    rw [Finset.prod_congr rfl fun v _ => by rw [hv v 0, hv v 1, hv v 2],
      show ∏ r, legVar (R := R) (E.colour r) (L c (legEnd r)) =
          ∏ r, legVar (D.colour r) (ℓ.1 (legEnd r)) from
        Finset.prod_congr rfl fun r _ => congrArg (legVar _) (hL c (.inl (legEnd r))),
      show (constants R C β).f c b a = (constants R C β).f b a c from
        (constants_rotate (R := R) (C := C) ![c, b, a] 1).symm]
    exact mul_right_comm _ _ _
  have hword : ∀ c, (fun y => List.ofFn fun q => L c (pointEnd y q)) =
      Function.update ws x (l₁ ++ [c] ++ l₂) := by
    intro c
    funext y
    rcases eq_or_ne y x with rfl | hy
    · rw [Function.update_self]
      have hlen : E.numPoints y = D.numPoints y - 1 := if_pos rfl
      refine ofFn_merge hlen _ _ p hp c (fun q hq => ?_) ?_ fun q hq hq' => ?_
      · refine (congrArg (L c) ?_).trans (hL c (.inl (pointEnd y ⟨q, by omega⟩)))
        simp [mergeEnd, hq.ne, show q ≠ p + 1 by omega, show ¬p + 1 < q by omega]
        rfl
      · refine (congrArg (L c) ?_).trans (hL c (.inr 1))
        simp [mergeEnd]
        rfl
      · refine (congrArg (L c) ?_).trans (hL c (.inl (pointEnd y ⟨q + 1, by omega⟩)))
        simp [mergeEnd, show ¬(q + 1 = p) by omega, hq.ne', show p + 1 < q + 1 by omega]
        rfl
    · rw [Function.update_of_ne hy]
      refine List.ext_getElem (by simp [hws]; exact if_neg hy) fun q h₁ h₂ => ?_
      simp only [hws, List.getElem_ofFn]
      have hq : q < D.numPoints y := by simpa [hws] using h₂
      rw [show (pointEnd y ⟨q, by simpa using h₁⟩ : E.Ends) =
          D.mergeEnd x p hp (.inl (pointEnd y ⟨q, hq⟩)) by simp [mergeEnd, hy]; rfl, hL]
      rfl
  have hswap : (fun y => List.ofFn fun q => ℓ.1 ((Equiv.swap (pointEnd x ⟨p, by omega⟩)
      (pointEnd x ⟨p + 1, hp⟩) : Equiv.Perm D.Ends) (pointEnd y q))) =
        Function.update ws x (l₁ ++ [b, a] ++ l₂) := by
    funext y
    rcases eq_or_ne y x with rfl | hy
    · rw [Function.update_self]
      refine ofFn_swap (fun q => ℓ.1 (pointEnd y q)) _ p hp
        (congrArg ℓ.1 (Equiv.swap_apply_left _ _)) (congrArg ℓ.1 (Equiv.swap_apply_right _ _))
        fun q h h' => congrArg ℓ.1 (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, h])
          (by simp [Fin.ext_iff, h']))
    · rw [Function.update_of_ne hy]
      exact congrArg List.ofFn (funext fun q => by
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [Sigma.ext_iff, hy])
            (by simp [Sigma.ext_iff, hy])])
  have hswapTerm : labelTerm (R := R) D (fun z => ℓ.1 ((Equiv.swap (pointEnd x ⟨p, by omega⟩)
      (pointEnd x ⟨p + 1, hp⟩) : Equiv.Perm D.Ends) z)) = labelTerm D ℓ.1 := by
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ => ?_)
      (Finset.prod_congr rfl fun r _ => congrArg (legVar _) ?_)
    · simp [Equiv.swap_apply_of_ne_of_ne]
    · simp [Equiv.swap_apply_of_ne_of_ne]
  rw [Finset.sum_congr rfl fun c _ => by rw [hterm c, hword c, mul_smul], ← Finset.smul_sum,
    hW x ws l₁ l₂ a b, smul_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [← hx, Function.update_eq_self]
  · exact congrArg₂ (· • ·) hswapTerm.symm (congrArg W hswap.symm)

variable {m : ℕ} (W' : ((Skeleton.strands m).Component → List β) → M)

omit [Algebra ℚ R] in
/-- Isomorphic diagrams on intervals have the same value. -/
theorem wordValue_iso {D D' : JacobiDiagram (Skeleton.strands m) C} (e : D.Iso D') :
    wordValue (R := R) W' D = wordValue (R := R) W' D' := by
  classical
  have hbij : Function.Bijective (relabelEnd e.vertexEquiv e.rotation e.numPoints_eq
      (fun x => e.pointPerm x) e.legEquiv : D.Ends → D'.Ends) :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨relabelEnd_surjective e, by
      simp [e.numPoints_eq, Fintype.card_congr e.vertexEquiv, Fintype.card_congr e.legEquiv]⟩
  let F : D.Ends ≃ D'.Ends := Equiv.ofBijective _ hbij
  have hF : ∀ a, D'.mate (F a) = F (D.mate a) := fun a => (e.mate_comm a).symm
  rw [wordValue, wordValue, ← (labellingEquiv (β := β) F hF).sum_comp]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hL : ∀ a, (labellingEquiv F hF ℓ).1 (F a) = ℓ.1 a := labellingEquiv_apply F hF ℓ
  refine congrArg₂ (· • ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg W' ?_)
  · rw [← e.vertexEquiv.prod_comp]
    refine Finset.prod_congr rfl fun v _ => ?_
    have h : ∀ k, (labellingEquiv F hF ℓ).1 (vertexEnd (e.vertexEquiv v) (k + e.rotation v)) =
        ℓ.1 (vertexEnd v k) := fun k => hL (vertexEnd v k)
    rw [← constants_rotate (R := R) (C := C)
      (fun k => (labellingEquiv F hF ℓ).1 (vertexEnd (e.vertexEquiv v) k)) (e.rotation v)]
    refine (congrArg₂ (fun r s => (constants R C β).f r s _) ?_ ?_).trans (congrArg _ ?_)
    · simpa using (h 0).symm
    · rw [add_comm]; exact (h 1).symm
    · rw [add_comm]; exact (h 2).symm
  · rw [← e.legEquiv.prod_comp]
    exact Finset.prod_congr rfl fun r _ => by
      rw [e.colour_comp]; exact congrArg (legVar _) (hL (legEnd r)).symm
  · funext y
    refine List.ext_getElem (by simp [e.numPoints_eq]) fun q h₁ h₂ => ?_
    simp only [List.getElem_ofFn]
    refine (hL _).symm.trans (congrArg (labellingEquiv F hF ℓ).1 ?_)
    rcases y with y | y
    · exact y.elim0
    · apply endVal_injective
      simp [F, relabelEnd, endVal, e.isRenumbering.2 y]

/-- The value respects the relations between diagrams on intervals. -/
theorem linearCombination_wordValue [Module R M] [IsScalarTower R (Coeff R C β) M]
    (hW : IsCommutator (R := R) (C := C) W')
    (r : JacobiDiagram (Skeleton.strands m) C →₀ R) (hr : r ∈ jacobiRelations R) :
    Finsupp.linearCombination R (wordValue (R := R) W') r = 0 := by
  rcases hr with ((⟨D, D', ⟨i⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, a, w, b, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  · rw [wordValue_iso W' i, sub_self]
  · rw [wordValue_flipVertex, add_neg_cancel]
  · exact wordValue_ihx W' D huw h
  · rw [wordValue_stu W' hW T x p hp]
    abel

end Canon.FiniteType.UniversalWeight

namespace Canon.FiniteType.Weil.MetrisedConstants

variable {R β : Type*} [CommRing R] [Fintype β] (g : MetrisedConstants R β)

/-- Products of generators in reversed order satisfy the commutation relation. -/
theorem sum_smul_reverse_prod (a b : β) (l₁ l₂ : List β) :
    ∑ c, g.f b a c • ((l₁ ++ [c] ++ l₂).reverse.map g.gen).prod =
      ((l₁ ++ [a, b] ++ l₂).reverse.map g.gen).prod -
        ((l₁ ++ [b, a] ++ l₂).reverse.map g.gen).prod := by
  simp only [List.reverse_append, List.reverse_cons, List.nil_append,
    List.map_append, List.map_cons, List.prod_append, List.prod_cons, List.append_assoc,
    List.cons_append]
  rw [← mul_sub, ← mul_assoc (g.gen b), g.gen_mul_gen b a]
  simp [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]

end Canon.FiniteType.Weil.MetrisedConstants

namespace Canon.FiniteType.UniversalWeight

open JacobiDiagram

variable (R : Type*) [CommRing R] [Algebra ℚ R] {C C' : Type*} (β : Type*) [Fintype β]

omit [Algebra ℚ R] in
/-- The value of open diagrams is the value of the empty words. -/
theorem wordValue_one (D : JacobiDiagram (Skeleton.circles 0) C) :
    wordValue (R := R) (C := C)
        (fun _ : (Skeleton.circles 0).Component → List β => (1 : Coeff R C β)) D = evalOpen R β D :=
            by
  simp [wordValue, labelValue, evalOpen]

/-- The value of open diagrams as a linear map. -/
def evalOpenMap : OpenJacobiSpace R C →ₗ[R] Coeff R C β :=
  JacobiModule.lift (fun D => evalOpen R β D.1) fun r hr => by
    refine (Finsupp.linearCombination_mapDomain
      (v' := fun D => evalOpen R β D) R Subtype.val r).symm.trans ?_
    rw [← funext (wordValue_one R β (C := C))]
    exact linearCombination_wordValue (m := 0) _
      (fun x => x.elim (fun i => i.elim0) fun i => i.elim0) _ hr

/-- It is the value on a diagram. -/
@[simp]
theorem evalOpenMap_mk (D : JacobiDiagram (Skeleton.circles 0) C) (h : D.HasNoClosedComponent) :
    evalOpenMap R β (JacobiModule.mk D h) = evalOpen R β D :=
  JacobiModule.lift_mk _ _ D h

/-- Legs of a colour sent to `none` turned into variables, as a map of rings. -/
def spreadLegs (e : C → Option C') : Coeff R C β →ₐ[R] MvPolynomial β (Coeff R C' β) :=
  liftCoeff ((constants R C' β).map MvPolynomial.C) fun c => legPoly R (e c)

omit [Algebra ℚ R] in
/-- Spreading the legs gives the polynomial value. -/
theorem spreadLegs_evalOpen {X : Skeleton} (e : C → Option C') (D : JacobiDiagram X C) :
    spreadLegs R β e (evalOpen R β D) = evalPoly R β e D := by
  classical
  simp only [evalOpen, evalPoly, map_sum, labelTerm, polyTerm, vertexTerm, map_mul, map_prod,
    spreadLegs, liftCoeff_f, liftCoeff_legVar]
  rfl

/-- The polynomial value as a linear map. -/
def evalPolyMap (e : C → Option C') :
    OpenJacobiSpace R C →ₗ[R] MvPolynomial β (Coeff R C' β) :=
  (spreadLegs R β e).toLinearMap ∘ₗ evalOpenMap R β

/-- It is the polynomial value on a diagram. -/
@[simp]
theorem evalPolyMap_mk (e : C → Option C') (D : JacobiDiagram (Skeleton.circles 0) C)
    (h : D.HasNoClosedComponent) :
    evalPolyMap R β e (JacobiModule.mk D h) = evalPoly R β e D := by
  simp [evalPolyMap, spreadLegs_evalOpen]

omit [Algebra ℚ R] in
/-- The value on the interval is the value of the products of generators, read from the right. -/
theorem wordValue_reverse_prod (D : JacobiDiagram Skeleton.interval C) :
    wordValue (R := R) (fun ws : Skeleton.interval.Component → List β =>
      ((ws (.inr 0)).reverse.map (constants R C β).gen).prod) D = evalInterval R β D := by
  classical
  simp only [wordValue, labelValue, evalInterval, List.map_reverse, List.map_ofFn,
    Function.comp_def]

/-- The value of diagrams on the interval as a linear map. -/
def evalIntervalMap : StarredSpace R Skeleton.interval C →ₗ[R] (constants R C β).Env :=
  JacobiModule.lift (fun D => evalInterval R β D.1) fun r hr => by
    refine (Finsupp.linearCombination_mapDomain
      (v' := fun D => evalInterval R β D) R Subtype.val r).symm.trans ?_
    rw [← funext (wordValue_reverse_prod R β (C := C))]
    refine linearCombination_wordValue (m := 1) _ (fun x ws l₁ l₂ a b => ?_) _ hr
    obtain rfl : x = .inr 0 := by
      rcases x with i | i
      exacts [i.elim0, congrArg Sum.inr (Subsingleton.elim i 0)]
    simp only [Function.update_self]
    exact (constants R C β).sum_smul_reverse_prod a b l₁ l₂

/-- It is the value on a diagram on the interval. -/
@[simp]
theorem evalIntervalMap_mk (D : JacobiDiagram Skeleton.interval C) (h : D.HasNoClosedComponent) :
    evalIntervalMap R β (JacobiModule.mk D h) = evalInterval R β D :=
  JacobiModule.lift_mk _ _ D h

end Canon.FiniteType.UniversalWeight
