import Canon.Lemmas.QuantumTeichmuller.FlipEquiv
import Canon.Lemmas.FareySet.FlipUnique

/-!
# Balanced weights of an ideal triangulation on the Farey set

A weight on the edges of an ideal triangulation is *balanced* when the weights of the three sides
of every face add up to an even number. For a triangulation on a Farey set the faces are read on
the lifted triangulation: three cusps in counterclockwise order whose three pairs are lifts of
edges. This file defines the lattice of balanced weights and shows that the lattice maps of the
re-indexings and of the diagonal exchanges carry the balanced weights of one triangulation to
those of the other; these are the lattice data of Hiatt's coordinate changes between the square
root algebras.

## Main definitions

* `FareySet.IdealTriangulation.balancedExponents`: the lattice of balanced weights.
* `FareySet.IdealTriangulation.balancedForm`: the edge form restricted to the balanced weights.
* `FareySet.IdealTriangulation.flipDirection`: twice the basis weight of an edge.
* `FareySet.IdealTriangulation.IsFlip.flipShift`: the half of the edge form against the basis
  weight of an edge in which a diagonal exchange is possible.
* `FareySet.IdealTriangulation.IsFlip.balancedFlipMap`,
  `FareySet.IdealTriangulation.balancedReindexMap`: the lattice maps of a diagonal exchange and
  of a re-indexing, on balanced weights.

## Main results

* `FareySet.IdealTriangulation.IsFlip.flipMap_mem_balancedExponents`: the lattice map of a
  diagonal exchange preserves balanced weights.
* `FareySet.IdealTriangulation.IsFlip.even_edgeForm_single`: on balanced weights the edge form
  against the basis weight of an edge that can be exchanged is even.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

section Lattice

/-- The *balanced* weights of an ideal triangulation on a Farey set: the integer weights on the
edges such that, for every face of the lifted triangulation, with vertices `v`, `x`, `y` in
counterclockwise order, the weights of the three sides add up to an even number. -/
def balancedExponents (T : IdealTriangulation G p cusp ι) : AddSubgroup (ι → ℤ) where
  carrier := {k | ∀ (v x y : C) (a b c : ι), sbtw v x y → T.label s(v, x) = some a →
    T.label s(x, y) = some b → T.label s(y, v) = some c → Even (k a + k b + k c)}
  add_mem' := fun {k l} hk hl v x y a b c hs ha hb hc => by
    refine (iff_of_eq (congrArg Even ?_)).mpr ((hk v x y a b c hs ha hb hc).add
      (hl v x y a b c hs ha hb hc))
    simp only [Pi.add_apply]
    abel
  zero_mem' := fun v x y a b c _ _ _ _ => by
    simp only [Pi.zero_apply, add_zero]
    exact Even.zero
  neg_mem' := fun {k} hk v x y a b c hs ha hb hc => by
    refine (iff_of_eq (congrArg Even ?_)).mpr (hk v x y a b c hs ha hb hc).neg
    simp only [Pi.neg_apply]
    abel

variable (T : IdealTriangulation G p cusp ι)

/-- Twice a weight is balanced. -/
theorem two_nsmul_mem_balancedExponents (k : ι → ℤ) : 2 • k ∈ T.balancedExponents := by
  intro v x y a b c _ _ _ _
  refine ⟨k a + k b + k c, ?_⟩
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The lattice map of a re-indexing carries the balanced weights of the re-indexed
triangulation to the balanced weights of the triangulation. -/
theorem reindexMap_mem_balancedExponents (α : Equiv.Perm ι) {k : ι → ℤ}
    (hk : k ∈ (T.reindex α).balancedExponents) : reindexMap α k ∈ T.balancedExponents := by
  intro v x y a b c hs ha hb hc
  have h : ∀ (s : Sym2 C) (j : ι), T.label s = some j →
      (T.reindex α).label s = some (α.symm j) := by
    intro s j hj
    change (T.label s).map α.symm = _
    rw [hj, Option.map_some]
  simp only [reindexMap_apply]
  exact hk v x y _ _ _ hs (h _ _ ha) (h _ _ hb) (h _ _ hc)

section Form

variable [Fintype ι]

/-- The edge form restricted to the lattice of balanced weights. -/
noncomputable abbrev balancedForm : T.balancedExponents →+ T.balancedExponents →+ ℤ :=
  (T.edgeForm.compl₂ T.balancedExponents.subtype).comp T.balancedExponents.subtype

/-- The restricted form is the edge form of the underlying weights. -/
theorem balancedForm_apply (x y : T.balancedExponents) :
    T.balancedForm x y = T.edgeForm (x : ι → ℤ) (y : ι → ℤ) :=
  rfl

/-- The lattice of balanced weights has unique sums, being a subgroup of a lattice of integer
weights. -/
instance instUniqueSumsBalancedExponents : UniqueSums T.balancedExponents :=
  UniqueSums.of_injective_addHom
    (T.balancedExponents.subtype : T.balancedExponents →ₙ+ (ι → ℤ))
    Subtype.val_injective inferInstance

end Form

variable [DecidableEq ι]

/-- Twice the basis weight of an edge, as a balanced weight: the exponent of the square of the
generator of the edge. -/
def flipDirection (i : ι) : T.balancedExponents :=
  ⟨2 • Pi.single i 1, T.two_nsmul_mem_balancedExponents _⟩

/-- The underlying weight of `flipDirection` is twice the basis weight of the edge. -/
theorem coe_flipDirection (i : ι) :
    (T.flipDirection i : ι → ℤ) = 2 • Pi.single i 1 :=
  rfl

/-- The value of a balanced weight at an edge, as an additive map. -/
def balancedHeight (i : ι) : T.balancedExponents →+ ℤ :=
  (Pi.evalAddMonoidHom (fun _ : ι => ℤ) i).comp T.balancedExponents.subtype

/-- Twice the basis weight of an edge has the positive value `2` at that edge. -/
theorem balancedHeight_flipDirection_pos (i : ι) :
    0 < T.balancedHeight i (T.flipDirection i) := by
  have h : T.balancedHeight i (T.flipDirection i) = 2 := by
    change (2 • Pi.single i (1 : ℤ) : ι → ℤ) i = 2
    rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  rw [h]
  exact two_pos

/-- The lattice map of a re-indexing, from the balanced weights of a triangulation `T'` equal to
the re-indexing of `T` by the permutation `α` to the balanced weights of `T`. -/
def balancedReindexMap (T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) : T'.balancedExponents →+ T.balancedExponents :=
  ((reindexMap α).comp T'.balancedExponents.subtype).codRestrict T.balancedExponents
    fun k => T.reindexMap_mem_balancedExponents α (h ▸ k.2)

omit [DecidableEq ι] in
/-- The underlying weight of the image under the lattice map of a re-indexing. -/
theorem coe_balancedReindexMap (T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) (k : T'.balancedExponents) :
    (T.balancedReindexMap T' α h k : ι → ℤ) = reindexMap α (k : ι → ℤ) :=
  rfl

end Lattice

section Flip

variable [IsFareyAction G C] [Fintype ι] [DecidableEq ι] {T T' : IdealTriangulation G p cusp ι}
  {i : ι}

/-- The new weight of the diagonal of a square under the lattice map of the diagonal exchange,
read on the square: the sum of the weights of the two sides that follow the diagonal
counterclockwise at its ends, minus the weight of the diagonal. -/
theorem IsLiftedSquare.flipMap_apply_self {v₁ v₂ v₃ v₄ : C} {a c : ι}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (ha : T.label s(v₁, v₂) = some a) (hc : T.label s(v₃, v₄) = some c) (x : ι → ℤ) :
    T.flipMap i x i = x a + x c - x i := by
  rw [T.flipMap_apply_self]
  simp only [hq.cornerCount_left hi ha hc]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The edge form against the basis weight of the diagonal of a square, read on the square. -/
theorem IsLiftedSquare.edgeForm_single_diag {v₁ v₂ v₃ v₄ : C} {a b c d : ι}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (ha : T.label s(v₁, v₂) = some a) (hb : T.label s(v₂, v₃) = some b)
    (hc : T.label s(v₃, v₄) = some c) (hd : T.label s(v₄, v₁) = some d) (x : ι → ℤ) :
    T.edgeForm x (Pi.single i 1) = x b + x d - x a - x c := by
  rw [T.edgeForm_single_right]
  simp only [adjacency, hq.cornerCount_left hi ha hc, hq.cornerCount_right hi hb hd]
  push_cast
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **The lattice map of a diagonal exchange preserves balanced weights.** -/
theorem IsFlip.flipMap_mem_balancedExponents (hf : T.IsFlip T' i) {x : ι → ℤ}
    (hx : x ∈ T'.balancedExponents) : T.flipMap i x ∈ T.balancedExponents := by
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, hq', hi, hi', ⟨ha, hb, hc, hd⟩, ⟨ha', hb', hc', hd'⟩⟩ :=
    hf.exists_square
  obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hi
  have hai : a ≠ i := by rintro rfl; exact n1 ha
  have hbi : b ≠ i := by rintro rfl; exact n2 hb
  have hci : c ≠ i := by rintro rfl; exact n3 hc
  have hdi : d ≠ i := by rintro rfl; exact n4 hd
  have hMi := hq.flipMap_apply_self hi ha hc x
  have f1 : Even (x a + x b + x i) := hx v₁ v₂ v₃ a b i hq.1 ha' hb' hi'
  have f2 : Even (x c + x d + x i) := by
    have hi'' : T'.label s(v₁, v₃) = some i := by rw [Sym2.eq_swap]; exact hi'
    exact hx v₃ v₄ v₁ c d i hq.2.1 hc' hd' hi''
  have key : ∀ (p q r : C) (β γ : ι), sbtw p q r → T.label s(p, q) = some i →
      T.label s(q, r) = some β → T.label s(r, p) = some γ →
      Even (T.flipMap i x i + T.flipMap i x β + T.flipMap i x γ) := by
    intro p q r β γ hs h1 h2 h3
    obtain ⟨g, hg⟩ := hq.exists_smul_face hi hs h1 (T.isEdge_of_label_eq_some h2)
      (T.isEdge_of_label_eq_some h3)
    rcases hg with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · have hβ : β = d := by
        have h := T.label_smul_mk g v₄ v₁
        rw [g2, g3, h2, hd] at h
        exact Option.some.inj h
      have hγ : γ = a := by
        have h := T.label_smul_mk g v₁ v₂
        rw [g3, g1, h3, ha] at h
        exact Option.some.inj h
      subst hβ hγ
      rw [hMi, T.flipMap_apply_of_ne hdi, T.flipMap_apply_of_ne hai]
      rw [Int.even_iff] at f2 ⊢
      omega
    · have hβ : β = b := by
        have h := T.label_smul_mk g v₂ v₃
        rw [g2, g3, h2, hb] at h
        exact Option.some.inj h
      have hγ : γ = c := by
        have h := T.label_smul_mk g v₃ v₄
        rw [g3, g1, h3, hc] at h
        exact Option.some.inj h
      subst hβ hγ
      rw [hMi, T.flipMap_apply_of_ne hbi, T.flipMap_apply_of_ne hci]
      rw [Int.even_iff] at f1 ⊢
      omega
  intro v y z α β γ hs hα hβ hγ
  by_cases h1 : α = i
  · subst h1
    exact key v y z β γ hs hα hβ hγ
  by_cases h2 : β = i
  · subst h2
    have h := key y z v γ α hs.cyclic_left hβ hγ hα
    rw [Int.even_iff] at h ⊢
    omega
  by_cases h3 : γ = i
  · subst h3
    have h := key z v y α β hs.cyclic_right hγ hα hβ
    rw [Int.even_iff] at h ⊢
    omega
  · rw [T.flipMap_apply_of_ne h1, T.flipMap_apply_of_ne h2, T.flipMap_apply_of_ne h3]
    exact hx v y z α β γ hs ((hf.2 _ α h1).mp hα) ((hf.2 _ β h2).mp hβ) ((hf.2 _ γ h3).mp hγ)

/-- On a balanced weight the edge form against the basis weight of an edge in which a diagonal
exchange is possible is even. -/
theorem IsFlip.even_edgeForm_single (hf : T.IsFlip T' i) {x : ι → ℤ}
    (hx : x ∈ T.balancedExponents) : Even (T.edgeForm x (Pi.single i 1)) := by
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, ⟨ha, hb, hc, hd⟩, -⟩ := hf.exists_square
  obtain ⟨f1, f2⟩ := hq.sbtw_faces
  have hi' : T.label s(v₄, v₂) = some i := by rw [Sym2.eq_swap]; exact hi
  have e1 := hx v₂ v₃ v₄ b c i f1 hb hc hi'
  have e2 := hx v₄ v₁ v₂ d a i f2 hd ha hi
  rw [hq.edgeForm_single_diag hi ha hb hc hd]
  rw [Int.even_iff] at e1 e2 ⊢
  omega

/-- The half of the edge form against the basis weight of an edge in which a diagonal exchange
is possible, as an additive map on the balanced weights. -/
noncomputable def IsFlip.flipShift (hf : T.IsFlip T' i) : T.balancedExponents →+ ℤ :=
  AddMonoidHom.mk' (fun x => T.edgeForm (x : ι → ℤ) (Pi.single i 1) / 2) fun x y => by
    rw [AddSubgroup.coe_add, map_add, AddMonoidHom.add_apply]
    exact Int.add_ediv_of_dvd_left (even_iff_two_dvd.mp (hf.even_edgeForm_single x.2))

/-- Twice the half is the edge form against the basis weight of the edge. -/
theorem IsFlip.two_mul_flipShift (hf : T.IsFlip T' i) (x : T.balancedExponents) :
    2 * hf.flipShift x = T.edgeForm (x : ι → ℤ) (Pi.single i 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (hf.even_edgeForm_single x.2))

/-- The restricted edge form against twice the basis weight of the edge is four times the
half. -/
theorem IsFlip.balancedForm_flipDirection (hf : T.IsFlip T' i) (x : T.balancedExponents) :
    T.balancedForm x (T.flipDirection i) = 4 * hf.flipShift x := by
  rw [balancedForm_apply, coe_flipDirection, map_nsmul, nsmul_eq_mul, ← hf.two_mul_flipShift]
  push_cast
  ring

/-- The lattice map of a diagonal exchange, from the balanced weights of the second
triangulation to the balanced weights of the first. -/
noncomputable def IsFlip.balancedFlipMap (hf : T.IsFlip T' i) :
    T'.balancedExponents →+ T.balancedExponents :=
  ((T.flipMap i).comp T'.balancedExponents.subtype).codRestrict T.balancedExponents
    fun x => hf.flipMap_mem_balancedExponents x.2

/-- The underlying weight of the image under the lattice map of a diagonal exchange. -/
theorem IsFlip.coe_balancedFlipMap (hf : T.IsFlip T' i) (x : T'.balancedExponents) :
    (hf.balancedFlipMap x : ι → ℤ) = T.flipMap i (x : ι → ℤ) :=
  rfl

end Flip

end IdealTriangulation

end FareySet
