/-
The element of a Ptolemy assignment lies in the extended Bloch group and ignores the logarithms.
-/
import Canon.Ptolemy.BlochElement
import Canon.Lemmas.ExtendedBloch.Chi
import Mathlib.Data.ZMod.Basic

/-!
# The cycle lemma for the elements of Ptolemy assignments

A function of the three values on the edges of a face, whose four values on an inner tetrahedron
of points cancel, has signed sum zero over all faces of all subsimplices of an ordered gluing: the
faces inside a tetrahedron cancel by this condition and the others in pairs. As `w₀ ∧ w₁` of a
flattening is such a sum over its faces, the element of a Ptolemy assignment lies in the extended
Bloch group, and as the change of the flattening under a change of logarithms is another one, the
element does not depend on them.

## Main results

* `Ptolemy.sum_faceTerm_eq_zero`: the cycle lemma.
* `Ptolemy.sum_simplexElement_mem_blochGroup`: the element lies in the extended Bloch group.
* `Ptolemy.sum_simplexElement_eq_of_isLogarithm`: it does not depend on the logarithms.
-/

noncomputable section

open scoped Real

universe u v w

namespace Ptolemy

variable {τ : Type u} {n : ℕ} {G : Type v} {H : Type w}

/-- The value of `x` at the middle of the edge `ij` of the subsimplex `α`, and zero for `i = j`. -/
def edgeValue [Zero G] (x : Index n → G) (α : SubsimplexIndex n) (i j : Fin 4) : G :=
  if h : i ≠ j then x (α.point i j h) else 0

/-- The value of `F` on the three edges of the face opposite `a` of the subsimplex `α`, in the
order of the vertices. -/
def faceTerm [Zero G] (F : G → G → G → H) (x : Index n → G) (α : SubsimplexIndex n)
    (a : Fin 4) : H :=
  F (edgeValue x α (a.succAbove 0) (a.succAbove 1)) (edgeValue x α (a.succAbove 0) (a.succAbove 2))
    (edgeValue x α (a.succAbove 1) (a.succAbove 2))

/-- The tuples of sum `n - 3`, which index the inner tetrahedra of points. -/
abbrev InnerIndex (n : ℕ) : Type :=
  {β : Fin 4 → Fin n // ∑ i, (β i : ℕ) + 3 = n}

/-- The point `β + 1 - e_d` of an inner tetrahedron. -/
def InnerIndex.point (β : InnerIndex n) (d : Fin 4) : Index n :=
  ⟨fun k => (β.1 k : ℕ) + (if k = d then 0 else 1), by
    have h := β.2
    refine ⟨?_, fun k => ?_⟩
    · rw [Finset.sum_add_distrib]
      have : ∑ k : Fin 4, (if k = d then 0 else 1 : ℕ) = 3 := by fin_cases d <;> rfl
      omega
    · have : (β.1 k : ℕ) ≤ ∑ l, (β.1 l : ℕ) :=
        Finset.single_le_sum (f := fun l => (β.1 l : ℕ)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
      change (β.1 k : ℕ) + (if k = d then 0 else 1) ≠ n
      split_ifs <;> omega⟩

/-- The subsimplices not in the face opposite `a` are the `β + e_a`. -/
def InnerIndex.equiv (a : Fin 4) : InnerIndex n ≃ {α : SubsimplexIndex n // (α.1 a : ℕ) ≠ 0} where
  toFun β := ⟨⟨fun k => ⟨(β.1 k : ℕ) + if k = a then 1 else 0, by
      have h := β.2
      have : (β.1 k : ℕ) ≤ ∑ l, (β.1 l : ℕ) :=
        Finset.single_le_sum (f := fun l => (β.1 l : ℕ)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
      split_ifs <;> omega⟩, by
      have h := β.2
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      omega⟩, by simp⟩
  invFun α := ⟨fun k => ⟨(α.1.1 k : ℕ) - if k = a then 1 else 0, by omega⟩, by
      have h := α.1.2
      have ha := α.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h ⊢
      rw [Finset.sum_congr rfl (g := fun k => (α.1.1 k : ℕ)) fun k hk => by
        simp [Finset.ne_of_mem_erase hk]]
      simp only [if_true]
      omega⟩
  left_inv β := Subtype.ext (funext fun k => Fin.ext (Nat.add_sub_cancel _ _))
  right_inv α := Subtype.ext (Subtype.ext (funext fun k => Fin.ext (by
    have := α.2
    dsimp only
    split_ifs with h
    · subst h
      omega
    · omega)))

/-- An edge of the face opposite `a` of `β + e_a` is a point of the inner tetrahedron. -/
theorem edgeValue_equiv [Zero G] (x : Index n → G) (β : InnerIndex n) {a i j d : Fin 4}
    (hai : a ≠ i) (haj : a ≠ j) (hij : i ≠ j) (had : a ≠ d) (hid : i ≠ d) (hjd : j ≠ d) :
    edgeValue x (InnerIndex.equiv a β).1 i j = x (β.point d) := by
  rw [edgeValue, dif_pos hij]
  refine congrArg x (Subtype.ext (funext fun k => ?_))
  have hk : ∀ a i j d k : Fin 4, a ≠ i → a ≠ j → i ≠ j → a ≠ d → i ≠ d → j ≠ d →
      k = a ∨ k = i ∨ k = j ∨ k = d := by decide
  rcases hk a i j d k hai haj hij had hid hjd with rfl | rfl | rfl | rfl <;>
    simp [SubsimplexIndex.point, InnerIndex.point, InnerIndex.equiv, hai, hai.symm, haj, haj.symm,
      hij, hij.symm, had, had.symm, hid, hid.symm, hjd, hjd.symm]

variable [AddCommGroup G] [AddCommGroup H]

/-- Inside a tetrahedron the faces cancel. -/
theorem sum_inner_faceTerm (F : G → G → G → H)
    (hF : ∀ a b c d, F d c b - F d c a + F d b a - F c b a = 0) (x : Index n → G) :
    ∑ a : Fin 4, ∑ α : {α : SubsimplexIndex n // (α.1 a : ℕ) ≠ 0},
      (-1 : ℤ) ^ (a : ℕ) • faceTerm F x α.1 a = 0 := by
  simp only [fun a : Fin 4 => (InnerIndex.equiv (n := n) a).sum_comp
    (fun α => (-1 : ℤ) ^ (a : ℕ) • faceTerm F x α.1 a) |>.symm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [Fin.sum_univ_four]
  simp only [faceTerm, show (0 : Fin 4).succAbove 0 = 1 from rfl,
    show (0 : Fin 4).succAbove 1 = 2 from rfl, show (0 : Fin 4).succAbove 2 = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]
  rw [edgeValue_equiv x β (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    edgeValue_equiv x β (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
  rw [← hF (x (β.point 0)) (x (β.point 1)) (x (β.point 2)) (x (β.point 3))]
  norm_num
  abel

variable (g : TetrahedralGluing τ)

/-- The numbers are equal at identified points. -/
def IsMatched (x : τ → Index n → G) : Prop :=
  ∀ (f : τ × Fin 4) (p q : Index n), p.1 f.2 = 0 →
    (∀ k, q.1 (g.vertexMap f k) = p.1 k) → x f.1 p = x (g.partner f).1 q

/-- An ordered pairing keeps the order of the three vertices of a face. -/
theorem vertexMap_succAbove (hord : g.IsOrdered) (f : τ × Fin 4) (i : Fin 3) :
    g.vertexMap f (f.2.succAbove i) = (g.partner f).2.succAbove i := by
  have key : ∀ b x y z : Fin 4, x < y ∧ y < z ∧ x ≠ b ∧ y ≠ b ∧ z ≠ b →
      x = b.succAbove (0 : Fin 3) ∧ y = b.succAbove (1 : Fin 3) ∧ z = b.succAbove (2 : Fin 3) := by
    decide
  have hne : ∀ j : Fin 3, g.vertexMap f (f.2.succAbove j) ≠ (g.partner f).2 := fun j h =>
    Fin.succAbove_ne f.2 j ((g.vertexMap f).injective (h.trans (g.vertexMap_self f).symm))
  have hlt : ∀ j k : Fin 3, j < k →
      g.vertexMap f (f.2.succAbove j) < g.vertexMap f (f.2.succAbove k) := fun j k h =>
    hord f _ _ (Fin.succAbove_ne f.2 j) (Fin.succAbove_ne f.2 k)
      (Fin.strictMono_succAbove f.2 h)
  obtain ⟨h0, h1, h2⟩ :=
    key _ _ _ _ ⟨hlt 0 1 (by decide), hlt 1 2 (by decide), hne 0, hne 1, hne 2⟩
  fin_cases i
  exacts [h0, h1, h2]

/-- The subsimplex that a face pairing identifies with a subsimplex on the paired face. -/
def pairedIndex (f : τ × Fin 4) (α : SubsimplexIndex n) : SubsimplexIndex n :=
  ⟨fun k => α.1 ((g.vertexMap f).symm k), by
    rw [Equiv.sum_comp (g.vertexMap f).symm fun k => (α.1 k : ℕ)]
    exact α.2⟩

omit [AddCommGroup H] in
/-- Identified faces of subsimplices have the same value. -/
theorem faceTerm_partner (hord : g.IsOrdered) (F : G → G → G → H) {x : τ → Index n → G}
    (hx : IsMatched g x) (f : τ × Fin 4) (α : SubsimplexIndex n) (hα : (α.1 f.2 : ℕ) = 0) :
    faceTerm F (x f.1) α f.2 = faceTerm F (x (g.partner f).1) (pairedIndex g f α) (g.partner f).2 := by
  have he : ∀ i j : Fin 3, i ≠ j → edgeValue (x f.1) α (f.2.succAbove i) (f.2.succAbove j) =
      edgeValue (x (g.partner f).1) (pairedIndex g f α) ((g.partner f).2.succAbove i)
        ((g.partner f).2.succAbove j) := fun i j hij => by
    rw [edgeValue, edgeValue, dif_pos (fun h => hij (Fin.succAbove_right_injective h)),
      dif_pos (fun h => hij (Fin.succAbove_right_injective h))]
    refine hx f _ _ ?_ fun k => ?_
    · simp [SubsimplexIndex.point, hα, (Fin.succAbove_ne f.2 _).symm]
    · simp [SubsimplexIndex.point, pairedIndex, ← vertexMap_succAbove g hord]
  rw [faceTerm, faceTerm, he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide)]

variable [Fintype τ] (ε : τ → ℤ)

/-- **The cycle lemma.** The signed sum over all faces of all subsimplices vanishes. -/
theorem sum_faceTerm_eq_zero (hord : g.IsOrdered)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (F : G → G → G → H) (hF : ∀ a b c d, F d c b - F d c a + F d b a - F c b a = 0)
    {x : τ → Index n → G} (hx : IsMatched g x) :
    ∑ t, ε t • ∑ α : SubsimplexIndex n, ∑ a : Fin 4,
      (-1 : ℤ) ^ (a : ℕ) • faceTerm F (x t) α a = 0 := by
  classical
  have hinner : ∀ t, ∑ α : SubsimplexIndex n, ∑ a : Fin 4,
      (-1 : ℤ) ^ (a : ℕ) • faceTerm F (x t) α a =
      ∑ a : Fin 4, ∑ α ∈ Finset.univ.filter (fun α : SubsimplexIndex n => (α.1 a : ℕ) = 0),
        (-1 : ℤ) ^ (a : ℕ) • faceTerm F (x t) α a := fun t => by
    rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← sum_inner_faceTerm F hF (x t)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : SubsimplexIndex n => (α.1 a : ℕ) = 0), add_sub_cancel_left]
    exact (Finset.sum_subtype _ (fun α => by simp) _)
  simp only [hinner, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type' (fun (t : τ) (a : Fin 4) =>
      ∑ α ∈ Finset.univ.filter (fun α : SubsimplexIndex n => (α.1 a : ℕ) = 0),
        (ε t * (-1) ^ (a : ℕ)) • faceTerm F (x t) α a),
    ← Finset.sum_finset_product'
      ((Finset.univ : Finset ((τ × Fin 4) × SubsimplexIndex n)).filter
        fun s => (s.2.1 s.1.2 : ℕ) = 0) Finset.univ
      (fun f : τ × Fin 4 => Finset.univ.filter fun α : SubsimplexIndex n => (α.1 f.2 : ℕ) = 0)
      (by simp)]
  refine Finset.sum_involution (fun s _ => (g.partner s.1, pairedIndex g s.1 s.2)) ?_ ?_ ?_ ?_
  · intro s hs
    rw [← faceTerm_partner g hord F hx s.1 s.2 (Finset.mem_filter.1 hs).2, ← add_smul, hsign,
      add_neg_cancel, zero_smul]
  · exact fun s _ _ h => g.partner_ne s.1 (congrArg Prod.fst h)
  · intro s hs
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← g.vertexMap_self]
    simpa [pairedIndex] using (Finset.mem_filter.1 hs).2
  · intro s _
    refine Prod.ext (g.partner_partner _) (Subtype.ext (funext fun k => ?_))
    simp [pairedIndex, g.vertexMap_partner, Equiv.Perm.inv_def]

/-- The first entry `x₀₃ + x₁₂ - x₀₂ - x₁₃` of the flattening of a subsimplex. -/
def flatFst (x : Index n → G) (α : SubsimplexIndex n) : G :=
  x (α.point 0 3 (by decide)) + x (α.point 1 2 (by decide)) -
    x (α.point 0 2 (by decide)) - x (α.point 1 3 (by decide))

/-- The second entry `x₀₁ + x₂₃ - x₀₂ - x₁₃` of the flattening of a subsimplex. -/
def flatSnd (x : Index n → G) (α : SubsimplexIndex n) : G :=
  x (α.point 0 1 (by decide)) + x (α.point 2 3 (by decide)) -
    x (α.point 0 2 (by decide)) - x (α.point 1 3 (by decide))

/-- The sum over the faces of a subsimplex, in terms of its six edges. -/
theorem sum_faceTerm (F : G → G → G → H) (x : Index n → G) (α : SubsimplexIndex n) :
    ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • faceTerm F x α a =
      F (x (α.point 1 2 (by decide))) (x (α.point 1 3 (by decide))) (x (α.point 2 3 (by decide))) -
      F (x (α.point 0 2 (by decide))) (x (α.point 0 3 (by decide))) (x (α.point 2 3 (by decide))) +
      F (x (α.point 0 1 (by decide))) (x (α.point 0 3 (by decide))) (x (α.point 1 3 (by decide))) -
      F (x (α.point 0 1 (by decide))) (x (α.point 0 2 (by decide)))
        (x (α.point 1 2 (by decide))) := by
  simp only [Fin.sum_univ_four, faceTerm, edgeValue]
  norm_num [show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl, show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl,
    show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl, show (1 : Fin 4).succAbove 0 = 0 from rfl]
  abel

/-- An alternating biadditive pairing of the two entries of the flattenings has signed sum zero. -/
theorem sum_pairing_flat_eq_zero (hord : g.IsOrdered)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (B : G →+ G →+ H) (hB : ∀ a, B a a = 0) {x : τ → Index n → G} (hx : IsMatched g x) :
    ∑ t, ε t • ∑ α : SubsimplexIndex n, B (flatFst (x t) α) (flatSnd (x t) α) = 0 := by
  have hswap : ∀ a b, B b a = -B a b := fun a b => by
    have h := hB (a + b)
    simp only [map_add, AddMonoidHom.add_apply, hB, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [← sum_faceTerm_eq_zero g ε hord hsign (fun u v w => -B u v + B u w - B v w)
    (fun a b c d => by rw [hswap a d, hswap a c, hswap a b, hswap b d, hswap b c, hswap c d]; abel)
    hx]
  refine Finset.sum_congr rfl fun t _ => congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
  rw [sum_faceTerm]
  simp only [flatFst, flatSnd]
  generalize x t (α.point 0 1 (by decide)) = a
  generalize x t (α.point 0 2 (by decide)) = b
  generalize x t (α.point 0 3 (by decide)) = c
  generalize x t (α.point 1 2 (by decide)) = d
  generalize x t (α.point 1 3 (by decide)) = e
  generalize x t (α.point 2 3 (by decide)) = f
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, hB]
  rw [hswap a c, hswap a d, hswap a b, hswap a e, hswap b c, hswap b e, hswap b d]
  abel

/-- Modulo two the products of the entries of the flattenings have signed sum zero. -/
theorem sum_flat_mul_flat_eq_zero (hord : g.IsOrdered)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : τ → Index n → ZMod 2} (hx : IsMatched g x) :
    ∑ t, ε t • ∑ α : SubsimplexIndex n, flatFst (x t) α * flatSnd (x t) α = 0 := by
  rw [← sum_faceTerm_eq_zero g ε hord hsign (fun u v w => v + u * v + u * w + v * w) (by decide) hx]
  refine Finset.sum_congr rfl fun t _ => congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
  have key : ∀ a b c d e f : ZMod 2, (c + d - b - e) * (a + f - b - e) =
      (e + d * e + d * f + e * f) - (c + b * c + b * f + c * f) +
        (c + a * c + a * e + c * e) - (b + a * b + a * d + b * d) := by decide
  rw [sum_faceTerm]
  exact key _ _ _ _ _ _

variable {c ℓ ℓ' : τ → Index n → ℂ}

/-- **The element of a Ptolemy assignment lies in the extended Bloch group.** -/
theorem sum_simplexElement_mem_blochGroup (hord : g.IsOrdered)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ) :
    ∑ t, ε t • simplexElement g hc hℓ t ∈ ExtendedBloch.blochGroup := by
  rw [ExtendedBloch.blochGroup, AddMonoidHom.mem_ker]
  refine Subtype.ext ?_
  let B : ℂ →+ ℂ →+ ExteriorAlgebra ℤ ℂ :=
    AddMonoidHom.mul.compl₂ (ExteriorAlgebra.ι ℤ (M := ℂ)).toAddMonoidHom |>.comp
      (ExteriorAlgebra.ι ℤ (M := ℂ)).toAddMonoidHom
  have h := sum_pairing_flat_eq_zero g ε hord hsign B (fun a => ExteriorAlgebra.ι_sq_zero a)
    (x := ℓ) hℓ.2
  rw [Submodule.coe_zero, ← h]
  simp only [simplexElement, map_sum, map_zsmul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  refine Finset.sum_congr rfl fun t _ => congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
  have hnu : ∀ w : ExtendedBloch.Cover,
      (ExtendedBloch.nu (ExtendedBloch.PreBlochGroup.mk (Finsupp.single w 1)) :
        ExteriorAlgebra ℤ ℂ) = ExteriorAlgebra.ι ℤ w.1.1 * ExteriorAlgebra.ι ℤ w.1.2 := fun w => by
    change ((Finsupp.liftAddHom (fun v : ExtendedBloch.Cover =>
      zmultiplesHom (⋀[ℤ]^2 ℂ) (exteriorPower.ιMulti ℤ 2 ![v.1.1, v.1.2]))
        (Finsupp.single w 1) : ⋀[ℤ]^2 ℂ) : ExteriorAlgebra ℤ ℂ) = _
    simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  rw [hnu]
  rfl

/-- **The element of a Ptolemy assignment does not depend on the logarithms.** -/
theorem sum_simplexElement_eq_of_isLogarithm (hord : g.IsOrdered)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ) (hℓ' : IsLogarithm g c ℓ') :
    ∑ t, ε t • simplexElement g hc hℓ t = ∑ t, ε t • simplexElement g hc hℓ' t := by
  obtain ⟨χ, hχ₀, hχ⟩ := ExtendedBloch.exists_chi
  have hP : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  choose m hm using fun t p =>
    Complex.exp_eq_exp_iff_exists_int.1 ((hℓ'.1 t p).trans (hℓ.1 t p).symm)
  have hmatch : IsMatched g m := fun f p q hp hq => by
    have h := hℓ'.2 f p q hp hq
    rw [hm, hm, hℓ.2 f p q hp hq, add_right_inj] at h
    exact_mod_cast mul_right_cancel₀ hP h
  -- the bilinear part
  let B : ℂ × ℤ →+ ℂ × ℤ →+ ℂ :=
    AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => (v.2 : ℂ) * u.1 - u.2 * v.1)
        fun v v' => by simp; ring)
      fun u u' => AddMonoidHom.ext fun v => by simp; ring
  have hlin := sum_pairing_flat_eq_zero g ε hord hsign B (fun u => sub_self _)
    (x := fun t p => (ℓ t p, m t p))
    (fun f p q hp hq => Prod.ext (hℓ.2 f p q hp hq) (hmatch f p q hp hq))
  -- the quadratic part
  have hquad := sum_flat_mul_flat_eq_zero g ε hord hsign (x := fun t p => (m t p : ZMod 2))
    fun f p q hp hq => congrArg Int.cast (hmatch f p q hp hq)
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ ∑ t, ε t • ∑ α : SubsimplexIndex n,
      flatFst (m t) α * flatSnd (m t) α := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (Eq.trans ?_ hquad)
    simp [flatFst, flatSnd]
  have hdiff : ∀ t α, ExtendedBloch.PreBlochGroup.mk
        (Finsupp.single (flattening g hc hℓ' t α) 1) -
      ExtendedBloch.PreBlochGroup.mk (Finsupp.single (flattening g hc hℓ t α) 1) =
      χ (B (flatFst (fun p => (ℓ t p, m t p)) α) (flatSnd (fun p => (ℓ t p, m t p)) α) +
        2 * π * Complex.I * ((flatFst (m t) α * flatSnd (m t) α : ℤ) : ℂ)) := fun t α => by
    rw [hχ (flattening g hc hℓ t α) (flattening g hc hℓ' t α) (flatFst (m t) α)
      (flatSnd (m t) α) (by simp [flattening, flatFst, hm]; ring)
      (by simp [flattening, flatSnd, hm]; ring)]
    congr 1
    simp [B, flattening, flatFst, flatSnd]
    ring
  rw [eq_comm, ← sub_eq_zero]
  simp only [simplexElement]
  rw [← Finset.sum_sub_distrib]
  simp only [← zsmul_sub, ← Finset.sum_sub_distrib, hdiff]
  rw [← map_zero χ]
  simp only [← map_sum, ← map_zsmul]
  rw [show ∑ t, ε t • ∑ α : SubsimplexIndex n,
      (B (flatFst (fun p => (ℓ t p, m t p)) α) (flatSnd (fun p => (ℓ t p, m t p)) α) +
        2 * π * Complex.I * ((flatFst (m t) α * flatSnd (m t) α : ℤ) : ℂ)) =
      k • (4 * π * Complex.I : ℂ) from ?_, map_zsmul, hχ₀, smul_zero, map_zero]
  simp only [Finset.sum_add_distrib, smul_add]
  rw [hlin, zero_add, show k • (4 * π * Complex.I : ℂ) = 2 * π * Complex.I * ((2 * k : ℤ) : ℂ) by
    push_cast
    rw [zsmul_eq_mul]
    ring, ← hk]
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun α _ => by ring

end Ptolemy

end
