/-
The normaliser of the unitriangular matrices acts on decorations from the right.
-/
import Canon.Lemmas.Ptolemy.GenericTuple
import Canon.Ptolemy.LiftedVertex

/-!
# The right action of the normaliser on decorations

A decoration is determined by its cosets at one lift of each vertex. Multiplying all cosets on the
right by elements of the normaliser of `N`, one for each vertex of the gluing, gives a decoration of
the same representation. If the representation takes, at every vertex, some loop that fixes it to a
regular unipotent matrix, every decoration of it arises in this way.

Route: a matrix that conjugates a regular element of `N` into `N` is upper triangular.

## Main results

* `Supplements.VertexCosets.mem_normalizer_iff`: the normaliser consists of the upper triangular
  matrices.
* `Supplements.VertexCosets.exists_mulAction`: the action.
-/

noncomputable section

open Matrix Ptolemy

universe u v

namespace Supplements.VertexCosets

section Matrices

variable {n : ℕ}

/-- A matrix of `N` is regular if no entry next to the diagonal is zero. -/
def IsRegularUnipotent (a : SpecialLinearGroup (Fin n) ℂ) : Prop :=
  a ∈ unipotentSubgroup n ∧ ∀ i j : Fin n, (i : ℕ) + 1 = j → a i j ≠ 0

lemma apply_of_mem {a : SpecialLinearGroup (Fin n) ℂ} (ha : a ∈ unipotentSubgroup n) {r k : Fin n}
    (h : k ≤ r) : a r k = if r = k then 1 else 0 :=
  ((mem_unipotentSubgroup_iff a).1 ha k k.2 r h).trans (if_congr Fin.ext_iff.symm rfl rfl)

/-- A matrix that conjugates a regular element of `N` into `N` is upper triangular. -/
lemma blockTriangular_of_conj {a b : SpecialLinearGroup (Fin n) ℂ} (ha : IsRegularUnipotent a)
    (hb : b⁻¹ * a * b ∈ unipotentSubgroup n) : b.1.BlockTriangular id := by
  have e : a.1 * b.1 = b.1 * (b⁻¹ * a * b).1 :=
    congrArg Subtype.val (show a * b = b * (b⁻¹ * a * b) by group)
  suffices h : ∀ j k : Fin n, j < k → b.1 k j = 0 from fun k j hjk => h j k hjk
  intro j
  induction j using WellFoundedLT.induction with | ind j ih => ?_
  by_contra! hne
  obtain ⟨k, ⟨hjk, hk⟩, hmax⟩ := (Set.toFinite {k | j < k ∧ b.1 k j ≠ 0}).exists_maximal hne
  have hmax' : ∀ l, k < l → b.1 l j = 0 := fun l hl => by_contra fun h =>
    absurd (hmax ⟨hjk.trans hl, h⟩ hl.le) hl.not_ge
  let i : Fin n := ⟨k - 1, by omega⟩
  have hik : (i : ℕ) + 1 = k := Nat.sub_add_cancel (by omega)
  have hij : j ≤ i := Fin.le_def.2 (by omega)
  have hne' : i ≠ k := fun h => by omega
  have h1 : (a.1 * b.1) i j = b.1 i j + a.1 i k * b.1 k j := by
    rw [Matrix.mul_apply, Fintype.sum_eq_add i k hne' fun l hl => ?_]
    · rw [show a.1 i i = 1 from (apply_of_mem ha.1 le_rfl).trans (if_pos rfl), one_mul]
    · rcases lt_or_gt_of_ne hl.1 with h | h
      · rw [show a.1 i l = 0 from (apply_of_mem ha.1 h.le).trans (if_neg h.ne'), zero_mul]
      · rw [hmax' l (lt_of_le_of_ne (Fin.le_def.2 (by omega)) hl.2.symm), mul_zero]
  have h2 : (b.1 * (b⁻¹ * a * b).1) i j = b.1 i j := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single j fun l hl => ?_]
    · rw [show (b⁻¹ * a * b).1 j j = 1 from (apply_of_mem hb le_rfl).trans (if_pos rfl), mul_one]
    · rcases lt_or_gt_of_ne hl with h | h
      · rw [ih l h i (h.trans_le hij), zero_mul]
      · rw [show (b⁻¹ * a * b).1 l j = 0 from (apply_of_mem hb h.le).trans (if_neg h.ne'),
          mul_zero]
  rw [e, h2] at h1
  exact mul_ne_zero (ha.2 i k hik) hk (left_eq_add.1 h1)

/-- The matrix with ones on the diagonal and next to it. -/
def regularUnipotent (n : ℕ) : SpecialLinearGroup (Fin n) ℂ :=
  ⟨of fun i j => if i = j ∨ (i : ℕ) + 1 = j then 1 else 0, by
    rw [det_of_isUpperTriangular]
    · simp
    · intro i j (hij : j < i)
      exact if_neg fun h => h.elim hij.ne' fun h => by omega⟩

lemma isRegularUnipotent : IsRegularUnipotent (regularUnipotent n) :=
  ⟨(mem_unipotentSubgroup_iff _).2 fun j hj r hr => if_congr
    ⟨fun h => h.elim (congrArg Fin.val) fun h => absurd (show (r : ℕ) + 1 = j from h) (by omega),
      fun h => .inl (Fin.ext h)⟩ rfl rfl,
    fun _ _ h => (if_pos (.inr h)).trans_ne one_ne_zero⟩

/-- The normaliser of `N` consists of the upper triangular matrices. -/
theorem mem_normalizer_iff {a : SpecialLinearGroup (Fin n) ℂ} :
    a ∈ Subgroup.normalizer (unipotentSubgroup n : Set (SpecialLinearGroup (Fin n) ℂ)) ↔
      a.1.BlockTriangular id := by
  let B := SpecialLinearGroup.blockTriangularSubgroup (R := ℂ) (id : Fin n → Fin n)
  have key : ∀ b ∈ B, ∀ u ∈ unipotentSubgroup n, b * u * b⁻¹ ∈ unipotentSubgroup n := by
    rintro b hb _ ⟨w, hw, rfl⟩
    let b' : B := ⟨b, hb⟩
    exact ⟨b' * w * b'⁻¹, (SpecialLinearGroup.diagonalHom (R := ℂ) (id : Fin n → Fin n)
      Function.injective_id).normal_ker.conj_mem w hw b', rfl⟩
  constructor
  · intro h
    exact blockTriangular_of_conj isRegularUnipotent
      ((Subgroup.mem_normalizer_iff''.1 h _).1 isRegularUnipotent.1)
  · intro h
    refine Subgroup.mem_normalizer_iff.2 fun u => ⟨key a h u, fun hu => ?_⟩
    have := key _ (B.inv_mem h) _ hu
    rwa [show a⁻¹ * (a * u * a⁻¹) * a⁻¹⁻¹ = u by group] at this

end Matrices

section Decorations

variable {Y : Type u} [TopologicalSpace Y] {τ : Type v} {g : TetrahedralGluing τ}
  {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} {n : ℕ} {d d' : DecoratedRepresentation g ι y₀ n}

lemma vertexCoset_smul (d : DecoratedRepresentation g ι y₀ n) (p : FundamentalGroup Y y₀)
    (v : LiftedVertex g ι y₀) : d.vertexCoset (p • v) = d.rep p • d.vertexCoset v := by
  obtain ⟨t, ξ, i⟩ := v
  exact d.coset_equivariant p t ξ i

/-- A decoration is determined by its cosets at one lift of each vertex. -/
theorem eq_of_vertexCoset_eq (hρ : d.rep = d'.rep) {S : Set (LiftedVertex g ι y₀)}
    (hS : ∀ v, ∃ p : FundamentalGroup Y y₀, p • v ∈ S)
    (h : ∀ v ∈ S, d.vertexCoset v = d'.vertexCoset v) : d = d' := by
  have h' : ∀ v, d.vertexCoset v = d'.vertexCoset v := fun v => by
    obtain ⟨p, hp⟩ := hS v
    have := h _ hp
    rw [vertexCoset_smul, vertexCoset_smul, hρ] at this
    exact smul_left_cancel _ this
  obtain ⟨ρ, c, _, _⟩ := d
  obtain ⟨ρ', c', _, _⟩ := d'
  obtain rfl : ρ = ρ' := hρ
  obtain rfl : c = c' := funext fun t => funext fun ξ => funext fun i => h' (.mk t ξ i)
  rfl

/-- The group `N_G(N)`, to act from the right. -/
abbrev RightNormalizer (n : ℕ) : Subgroup (SpecialLinearGroup (Fin n) ℂ)ᵐᵒᵖ :=
  (Subgroup.normalizer (unipotentSubgroup n : Set (SpecialLinearGroup (Fin n) ℂ))).op

lemma smul_smul_coset (x : RightNormalizer n) (a : SpecialLinearGroup (Fin n) ℂ)
    (q : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) : x • a • q = a • x • q := by
  induction q using QuotientGroup.induction_on with | _ b => ?_
  exact congrArg QuotientGroup.mk (mul_assoc a b x.1.unop)

variable (g ι y₀) in
/-- The vertices of the gluing, as the orbits of the lifted ones. -/
abbrev VertexOrbit : Type _ :=
  MulAction.orbitRel.Quotient (FundamentalGroup Y y₀) (LiftedVertex g ι y₀)

lemma mk_smul (p : FundamentalGroup Y y₀) (v : LiftedVertex g ι y₀) :
    (Quotient.mk'' (p • v) : VertexOrbit g ι y₀) = Quotient.mk'' v :=
  Quotient.sound (show _ ∈ MulAction.orbit _ _ from ⟨p, rfl⟩)

lemma exists_smul_out (v : LiftedVertex g ι y₀) :
    ∃ p : FundamentalGroup Y y₀, p • (Quotient.mk'' v : VertexOrbit g ι y₀).out = v := by
  obtain ⟨p, hp⟩ : (Quotient.mk'' v : VertexOrbit g ι y₀).out ∈
      MulAction.orbit (FundamentalGroup Y y₀) v :=
    MulAction.orbitRel_apply.1 (Quotient.mk_out' (s₁ := MulAction.orbitRel _ _) v)
  exact ⟨p⁻¹, inv_smul_eq_iff.2 hp.symm⟩

/-- The decoration with all cosets multiplied on the right by elements of the normaliser, one for
each vertex of the gluing. -/
def scale (x : VertexOrbit g ι y₀ → RightNormalizer n) (d : DecoratedRepresentation g ι y₀ n) :
    DecoratedRepresentation g ι y₀ n where
  rep := d.rep
  coset t ξ i := x (Quotient.mk'' (.mk t ξ i)) • d.coset t ξ i
  coset_crossing f ξ i hi := by
    rw [d.coset_crossing f ξ i hi]
    exact congrArg (fun v : LiftedVertex g ι y₀ => x (Quotient.mk'' v) • d.coset f.1 ξ i)
      (Quot.sound ⟨f.2, hi, rfl⟩).symm
  coset_equivariant p t ξ i := by
    rw [d.coset_equivariant, smul_smul_coset]
    exact congrArg (fun o => d.rep p • x o • d.coset t ξ i) (mk_smul p (.mk t ξ i))

lemma vertexCoset_scale (x : VertexOrbit g ι y₀ → RightNormalizer n) (v : LiftedVertex g ι y₀) :
    (scale x d).vertexCoset v = x (Quotient.mk'' v) • d.vertexCoset v := by
  obtain ⟨t, ξ, i⟩ := v
  rfl

lemma smul_coset_eq_iff (x : RightNormalizer n)
    (q : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    x • q = q ↔ x.1.unop ∈ unipotentSubgroup n := by
  induction q using QuotientGroup.induction_on with | _ b => ?_
  show ((b * x.1.unop : SpecialLinearGroup (Fin n) ℂ) :
    SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = b ↔ _
  rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]

/-- Two decorations of one representation differ at a vertex by an element of the normaliser, if a
loop that fixes the vertex goes to a regular unipotent matrix. -/
lemma exists_smul_vertexCoset (hρ : d.rep = d'.rep) {v : LiftedVertex g ι y₀}
    {p : FundamentalGroup Y y₀} (hp : p • v = v) {b : SpecialLinearGroup (Fin n) ℂ}
    (hb : IsRegularUnipotent (b⁻¹ * d.rep p * b)) :
    ∃ x : RightNormalizer n, x • d.vertexCoset v = d'.vertexCoset v := by
  have key : ∀ (e : DecoratedRepresentation g ι y₀ n) (a : SpecialLinearGroup (Fin n) ℂ),
      e.rep = d.rep → a = e.vertexCoset v → b⁻¹ * a ∈ Subgroup.normalizer
        (unipotentSubgroup n : Set (SpecialLinearGroup (Fin n) ℂ)) := fun e a he ha => by
    refine mem_normalizer_iff.2 (blockTriangular_of_conj hb ?_)
    have h := vertexCoset_smul e p v
    rw [hp, ← ha, he] at h
    have := QuotientGroup.eq.1 h
    rwa [show (b⁻¹ * a)⁻¹ * (b⁻¹ * d.rep p * b) * (b⁻¹ * a) = a⁻¹ * (d.rep p * a) by group]
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (d.vertexCoset v)
  obtain ⟨a', ha'⟩ := QuotientGroup.mk_surjective (d'.vertexCoset v)
  refine ⟨⟨.op ((b⁻¹ * a)⁻¹ * (b⁻¹ * a')), Subgroup.mem_op.2
    (mul_mem (inv_mem (key d a rfl ha)) (key d' a' hρ.symm ha'))⟩, ?_⟩
  rw [← ha, ← ha']
  exact congrArg QuotientGroup.mk (show a * ((b⁻¹ * a)⁻¹ * (b⁻¹ * a')) = a' by group)

/-- **The right action of the normaliser.**  The families of elements of the normaliser of `N`, one
for each vertex of the gluing, act from the right on the decorations of a representation. Those in
`N` act trivially and no others fix a decoration. If at every vertex a loop that fixes it goes to a
regular unipotent matrix, the action is transitive. -/
theorem exists_mulAction :
    ∃ _ : MulAction (VertexOrbit g ι y₀ → RightNormalizer n) (DecoratedRepresentation g ι y₀ n),
      (∀ (x : VertexOrbit g ι y₀ → RightNormalizer n) (d : DecoratedRepresentation g ι y₀ n),
        (x • d).rep = d.rep ∧
          ∀ v, (x • d).vertexCoset v = x (Quotient.mk'' v) • d.vertexCoset v) ∧
      (∀ (x : VertexOrbit g ι y₀ → RightNormalizer n) (d : DecoratedRepresentation g ι y₀ n),
        x • d = d ↔ ∀ o, (x o).1.unop ∈ unipotentSubgroup n) ∧
      ∀ d d' : DecoratedRepresentation g ι y₀ n, d.rep = d'.rep →
        (∀ v : LiftedVertex g ι y₀, ∃ p : FundamentalGroup Y y₀, p • v = v ∧
          ∃ b, IsRegularUnipotent (b⁻¹ * d.rep p * b)) →
        ∃ x : VertexOrbit g ι y₀ → RightNormalizer n, x • d = d' := by
  have ext : ∀ {d d' : DecoratedRepresentation g ι y₀ n}, d.rep = d'.rep →
      (∀ v, d.vertexCoset v = d'.vertexCoset v) → d = d' := fun hρ h =>
    eq_of_vertexCoset_eq hρ (S := Set.univ) (fun _ => ⟨1, trivial⟩) fun v _ => h v
  refine ⟨{
    smul := scale
    one_smul := fun d => ext rfl fun v => (vertexCoset_scale _ v).trans (one_smul _ _)
    mul_smul := fun x y d => ext rfl fun v => by
      refine (vertexCoset_scale _ v).trans ((mul_smul _ _ _).trans ?_)
      exact ((vertexCoset_scale x v).trans (congrArg _ (vertexCoset_scale y v))).symm },
    fun x d => ⟨rfl, vertexCoset_scale x⟩, fun x d => ⟨fun h o => ?_, fun h => ?_⟩,
    fun d d' hρ hreg => ?_⟩
  · induction o using Quotient.inductionOn' with | h v => ?_
    exact (smul_coset_eq_iff _ _).1
      ((vertexCoset_scale x v).symm.trans (congrArg (fun d => d.vertexCoset v) h))
  · exact ext rfl fun v => (vertexCoset_scale x v).trans ((smul_coset_eq_iff _ _).2 (h _))
  · have : ∀ o : VertexOrbit g ι y₀, ∃ x : RightNormalizer n,
        x • d.vertexCoset o.out = d'.vertexCoset o.out := fun o =>
      let ⟨_, hp, _, hb⟩ := hreg o.out
      exists_smul_vertexCoset hρ hp hb
    choose x hx using this
    refine ⟨x, eq_of_vertexCoset_eq hρ (S := Set.range fun o : VertexOrbit g ι y₀ => o.out)
      (fun v => ?_) ?_⟩
    · obtain ⟨p, hp⟩ := exists_smul_out v
      exact ⟨p⁻¹, _, eq_inv_smul_iff.2 hp⟩
    · rintro _ ⟨o, rfl⟩
      refine (vertexCoset_scale x _).trans ?_
      rw [Quotient.out_eq' o]
      exact hx o

end Decorations

end Supplements.VertexCosets

end
