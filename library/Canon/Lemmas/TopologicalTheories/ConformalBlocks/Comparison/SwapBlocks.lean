/-
Seminormal blocks and the diagonal changes of basis between two families of them.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Seminormal blocks

An invertible two-by-two operator with a quadratic relation which moves the diagonal eigenvalues
of one Jucys–Murphy element to those of the next has its diagonal entries and the product of the
other two fixed by the eigenvalues.  Two families of such blocks along the squares of a graded
graph, whose entries satisfy the relation of the hexagon on every cube, differ by one nonzero
scalar for each edge: the two representations on paths differ by a diagonal change of basis.

## Main results

* `FarTopology.ConformalBlocks.swapBlock_diag`: the diagonal entries of a block.
* `FarTopology.ConformalBlocks.swapBlock_offDiag`: the product of the other entries.
* `FarTopology.ConformalBlocks.swapBlock_offDiag_ne_zero`: when it is not zero.
* `FarTopology.ConformalBlocks.cube_of_braid`: the hexagon from the braid relation.
* `FarTopology.ConformalBlocks.exists_edgeScalars`: the diagonal change of basis.
-/

namespace FarTopology.ConformalBlocks

variable {k : Type*} [Field k] {G : Matrix (Fin 2) (Fin 2) k} {a b x y : k}

/-- **The diagonal of a block.**  If `(G - a) (G - b) = 0` and `G diag(x, y) G` is
`-a b diag(y, x)`, the diagonal entries of `G` are fixed by `a`, `b`, `x` and `y`. -/
theorem swapBlock_diag (hq : (G - a • 1) * (G - b • 1) = 0)
    (hL : G * !![x, 0; 0, y] * G = (-(a * b)) • !![y, 0; 0, x]) (ha : a * b ≠ 0) :
    (x - y) * G 0 0 = -((a + b) * y) ∧ (x - y) * G 1 1 = (a + b) * x := by
  -- the inverse of `G` is `((a + b) - G) / (a b)`
  have hinv : G * ((a + b) • 1 - G) = (a * b) • 1 := by
    have h : (G - a • 1) * (G - b • 1) = (a * b) • 1 - G * ((a + b) • 1 - G) := by
      simp only [sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        add_smul, smul_sub, smul_smul]
      module
    rw [h, sub_eq_zero] at hq
    exact hq.symm
  have h := congrArg (fun X => X * ((a + b) • 1 - G)) hL
  simp only [mul_assoc, hinv, mul_smul_comm, mul_one, smul_mul_assoc] at h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h00 h11
  constructor <;> refine mul_left_cancel₀ ha ?_
  · linear_combination h00
  · linear_combination -h11

/-- **The rest of a block.**  The product of the entries off the diagonal is fixed by the
quadratic relation and one entry on it. -/
theorem swapBlock_offDiag (hq : (G - a • 1) * (G - b • 1) = 0) :
    G 0 1 * G 1 0 = (a + b) * G 0 0 - a * b - G 0 0 * G 0 0 := by
  have h := congrFun (congrFun hq 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h
  linear_combination h

/-- The entries off the diagonal vanish only if the eigenvalues stand in one of two ratios. -/
theorem swapBlock_offDiag_ne_zero (hq : (G - a • 1) * (G - b • 1) = 0)
    (hL : G * !![x, 0; 0, y] * G = (-(a * b)) • !![y, 0; 0, x]) (ha : a * b ≠ 0)
    (h₁ : a * x + b * y ≠ 0) (h₂ : a * y + b * x ≠ 0) : G 0 1 * G 1 0 ≠ 0 := fun h => by
  obtain ⟨h00, -⟩ := swapBlock_diag hq hL ha
  refine mul_ne_zero h₁ h₂ ?_
  linear_combination -((x - y) ^ 2) * ((swapBlock_offDiag hq).symm.trans h) +
    ((a + b) * (x - y) - (x - y) * G 0 0 + (a + b) * y) * h00

/-- The square over two sides of a cube from the other five faces and the hexagon. -/
theorem square_of_cube {g₁ g₂ g₃ g₄ g₅ g₆ h₁ h₂ h₃ h₄ h₅ h₆ σb σd σa bA dA dB aB bC aC Aν Bν Cν : k}
    (hg : h₁ * h₃ ≠ 0) (hσd : σd ≠ 0) (hdA : dA ≠ 0) (hσa : σa ≠ 0) (haB : aB ≠ 0)
    (e₁ : h₁ * (σd * dA) = g₁ * (σb * bA)) (e₃ : h₃ * (σa * aB) = g₃ * (σd * dB))
    (e₄ : h₄ * (bC * Cν) = g₄ * (bA * Aν)) (e₅ : h₅ * (σa * aC) = g₅ * (σb * bC))
    (e₆ : h₆ * (aB * Bν) = g₆ * (aC * Cν)) (k₀ : g₁ * g₂ * g₃ = g₄ * g₅ * g₆)
    (k₁ : h₁ * h₂ * h₃ = h₄ * h₅ * h₆) : h₂ * (dB * Bν) = g₂ * (dA * Aν) := by
  refine mul_left_cancel₀ (mul_ne_zero hg
    (mul_ne_zero (mul_ne_zero hσd hdA) (mul_ne_zero hσa haB))) ?_
  linear_combination (σd * dA * σa * aB * dB * Bν) * k₁ + σa * σd * dA * dB * h₄ * h₅ * e₆ +
    σd * dA * dB * g₆ * h₄ * Cν * e₅ + σd * dA * dB * g₆ * g₅ * σb * e₄ -
    σb * bA * σd * dB * dA * Aν * k₀ - g₂ * dA * Aν * h₃ * σa * aB * e₁ -
    g₂ * dA * Aν * g₁ * σb * bA * e₃

variable {I : ℕ → Type*} (edge : ∀ m, I m → I (m + 1) → Prop)
  (g g' : ∀ m, I m → I (m + 1) → I (m + 1) → I (m + 1 + 1) → k)

/-- **The hexagon.**  If the operators of two neighbouring steps on the paths from `σ` to `ν`
satisfy the braid relation, their blocks satisfy the relation of the cube over `σ` and `ν` whose
sides `x`, `z` meet only in `y` below `xy`, `yz` and only in `xz` above. -/
theorem cube_of_braid {m : ℕ} [Fintype (I (m + 1))] [Fintype (I (m + 1 + 1))]
    [DecidableEq (I (m + 1))] [DecidableEq (I (m + 1 + 1))]
    (σ : I m) (ν : I (m + 1 + 1 + 1))
    [DecidablePred fun p : I (m + 1) × I (m + 1 + 1) =>
      edge m σ p.1 ∧ edge (m + 1) p.1 p.2 ∧ edge (m + 1 + 1) p.2 ν]
    (G₁ G₂ : Matrix {p : I (m + 1) × I (m + 1 + 1) //
        edge m σ p.1 ∧ edge (m + 1) p.1 p.2 ∧ edge (m + 1 + 1) p.2 ν}
      {p : I (m + 1) × I (m + 1 + 1) //
        edge m σ p.1 ∧ edge (m + 1) p.1 p.2 ∧ edge (m + 1 + 1) p.2 ν} k)
    (h₁ : ∀ p q, G₁ p q = if p.1.2 = q.1.2 then g m σ p.1.1 q.1.1 p.1.2 else 0)
    (h₂ : ∀ p q, G₂ p q = if p.1.1 = q.1.1 then g (m + 1) p.1.1 p.1.2 q.1.2 ν else 0)
    (hbraid : G₁ * G₂ * G₁ = G₂ * G₁ * G₂) {x y z : I (m + 1)} {xy yz xz : I (m + 1 + 1)}
    (hx : edge m σ x) (hy : edge m σ y) (hz : edge m σ z) (hxxy : edge _ x xy)
    (hyxy : edge _ y xy) (hyyz : edge _ y yz) (hzyz : edge _ z yz) (hxxz : edge _ x xz)
    (hzxz : edge _ z xz) (hxy : edge _ xy ν) (hyz : edge _ yz ν) (hxz : edge _ xz ν)
    (hbelow : ∀ u, edge _ u xy → edge _ u yz → u = y)
    (habove : ∀ v, edge _ x v → edge _ z v → edge _ v ν → v = xz) :
    g m σ x y xy * g (m + 1) y xy yz ν * g m σ y z yz =
      g (m + 1) x xy xz ν * g m σ x z xz * g (m + 1) z xz yz ν := by
  classical
  let P : {p : I (m + 1) × I (m + 1 + 1) //
      edge m σ p.1 ∧ edge (m + 1) p.1 p.2 ∧ edge (m + 1 + 1) p.2 ν} := ⟨(x, xy), hx, hxxy, hxy⟩
  let R : {p : I (m + 1) × I (m + 1 + 1) //
      edge m σ p.1 ∧ edge (m + 1) p.1 p.2 ∧ edge (m + 1 + 1) p.2 ν} := ⟨(z, yz), hz, hzyz, hyz⟩
  -- one path through two steps below, one above
  have hl : (G₁ * G₂ * G₁) P R =
      g m σ x y xy * g (m + 1) y xy yz ν * g m σ y z yz := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(y, yz), hy, hyyz, hyz⟩, Matrix.mul_apply,
      Finset.sum_eq_single ⟨(y, xy), hy, hyxy, hxy⟩]
    · simp [h₁, h₂, P, R]
    · rintro ⟨⟨u, v⟩, hp⟩ - hne
      rcases eq_or_ne xy v with rfl | hv
      · rw [h₂, if_neg, mul_zero]
        exact fun hq => hne (Subtype.ext (Prod.ext hq rfl))
      · rw [h₁, if_neg hv, zero_mul]
    · exact fun hni => absurd (Finset.mem_univ _) hni
    · rintro ⟨⟨u, v⟩, hu0, hu, hu1⟩ - hne
      rcases eq_or_ne v yz with rfl | hv
      · refine mul_eq_zero_of_left ?_ _
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun q _ => ?_
        obtain ⟨⟨u', v'⟩, -, hu', -⟩ := q
        rcases eq_or_ne xy v' with rfl | hv'
        · rw [h₂, if_neg, mul_zero]
          intro hq
          have hq' : u' = u := hq
          exact hne (Subtype.ext (Prod.ext
            (hq'.symm.trans (hbelow u' hu' (hq'.symm ▸ hu))) rfl))
        · rw [h₁, if_neg hv', zero_mul]
      · rw [h₁ _ R, if_neg hv, mul_zero]
    · exact fun hni => absurd (Finset.mem_univ _) hni
  have hr : (G₂ * G₁ * G₂) P R =
      g (m + 1) x xy xz ν * g m σ x z xz * g (m + 1) z xz yz ν := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(z, xz), hz, hzxz, hxz⟩, Matrix.mul_apply,
      Finset.sum_eq_single ⟨(x, xz), hx, hxxz, hxz⟩]
    · simp [h₁, h₂, P, R]
    · rintro ⟨⟨u, v⟩, hp⟩ - hne
      rcases eq_or_ne x u with rfl | hu'
      · rw [h₁, if_neg, mul_zero]
        exact fun hq => hne (Subtype.ext (Prod.ext rfl hq))
      · rw [h₂, if_neg hu', zero_mul]
    · exact fun hni => absurd (Finset.mem_univ _) hni
    · rintro ⟨⟨u, v⟩, hu0, hu, hu1⟩ - hne
      rcases eq_or_ne u z with rfl | hu'
      · refine mul_eq_zero_of_left ?_ _
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun q _ => ?_
        obtain ⟨⟨u', v'⟩, -, hv, -⟩ := q
        rcases eq_or_ne x u' with rfl | hu''
        · rw [h₁, if_neg, mul_zero]
          intro hq
          have hq' : v' = v := hq
          exact hne (Subtype.ext (Prod.ext rfl
            (hq'.symm.trans (habove v' hv (hq'.symm ▸ hu) (hq'.symm ▸ hu1)))))
        · rw [h₂, if_neg hu'', zero_mul]
      · rw [h₂ _ R, if_neg hu', mul_zero]
    · exact fun hni => absurd (Finset.mem_univ _) hni
  rw [← hl, hbraid, hr]

/-- **Two families of seminormal blocks differ by a diagonal change of basis.**  The entries
`g m ρ μ μ' ν` belong to the paths through `μ` and `μ'` from `ρ` to `ν`.  If both families have
the same diagonal entries and products off the diagonal, which do not vanish, two predecessors
have one common predecessor, three have a cube, and both satisfy the relation of the hexagon on
cubes, then some nonzero scalars of the edges carry one family to the other. -/
theorem exists_edgeScalars [Subsingleton (I 1)]
    (hmeet : ∀ m (μ μ' : I (m + 1)) (ν : I (m + 1 + 1)), edge (m + 1) μ ν →
      edge (m + 1) μ' ν → μ ≠ μ' → ∃! ρ, edge m ρ μ ∧ edge m ρ μ')
    (hcubes : ∀ m (A B C : I (m + 1 + 1)) (ν : I (m + 1 + 1 + 1)) (a b d : I (m + 1)),
      edge _ A ν → edge _ B ν → edge _ C ν → A ≠ B → A ≠ C → B ≠ C →
      edge _ b A → edge _ d A → edge _ a B → edge _ d B → edge _ a C → edge _ b C →
      b ≠ d ∧ a ≠ d ∧ a ≠ b ∧ ∃ σ, edge m σ a ∧ edge m σ b ∧ edge m σ d)
    (hdiag : ∀ m ρ μ ν, edge m ρ μ → edge (m + 1) μ ν → g' m ρ μ μ ν = g m ρ μ μ ν)
    (hprod : ∀ m ρ μ μ' ν, edge m ρ μ → edge m ρ μ' → edge (m + 1) μ ν → edge (m + 1) μ' ν →
      μ ≠ μ' → g' m ρ μ μ' ν * g' m ρ μ' μ ν = g m ρ μ μ' ν * g m ρ μ' μ ν ∧
        g m ρ μ μ' ν * g m ρ μ' μ ν ≠ 0)
    (hcube : ∀ h ∈ ({g, g'} : Set (∀ m, I m → I (m + 1) → I (m + 1) → I (m + 1 + 1) → k)),
      ∀ m σ (x y z : I (m + 1)) (xy yz xz : I (m + 1 + 1)) ν, edge m σ x → edge m σ y →
      edge m σ z → edge _ x xy → edge _ y xy → edge _ y yz → edge _ z yz → edge _ x xz →
      edge _ z xz → edge _ xy ν → edge _ yz ν → edge _ xz ν → x ≠ y → y ≠ z → x ≠ z →
      xy ≠ yz → xy ≠ xz → yz ≠ xz →
      h m σ x y xy * h (m + 1) y xy yz ν * h m σ y z yz =
        h (m + 1) x xy xz ν * h m σ x z xz * h (m + 1) z xz yz ν) :
    ∃ c : ∀ m, I m → I (m + 1) → k, (∀ m μ ν, c m μ ν ≠ 0) ∧
      ∀ m ρ μ μ' ν, edge m ρ μ → edge m ρ μ' → edge (m + 1) μ ν → edge (m + 1) μ' ν →
        g' m ρ μ μ' ν * (c m ρ μ' * c (m + 1) μ' ν) =
          g m ρ μ μ' ν * (c m ρ μ * c (m + 1) μ ν) := by
  classical
  -- the scalars of one level from those of the last, by one predecessor of each vertex
  let base : ∀ m (ν : I (m + 1 + 1)), (∃ μ, edge (m + 1) μ ν) → I (m + 1) :=
    fun m ν h => h.choose
  have hbase : ∀ m ν h, edge (m + 1) (base m ν h) ν := fun m ν h => h.choose_spec
  have hne : ∀ m ρ μ μ' ν, edge m ρ μ → edge m ρ μ' → edge (m + 1) μ ν → edge (m + 1) μ' ν →
      μ ≠ μ' → g m ρ μ μ' ν ≠ 0 ∧ g' m ρ μ μ' ν ≠ 0 := fun m ρ μ μ' ν h1 h2 h3 h4 h5 => by
    obtain ⟨hp, hp0⟩ := hprod m ρ μ μ' ν h1 h2 h3 h4 h5
    exact ⟨left_ne_zero_of_mul hp0, left_ne_zero_of_mul (hp ▸ hp0)⟩
  have hstep : ∀ m (cm : {c : I m → I (m + 1) → k // ∀ μ ν, c μ ν ≠ 0}),
      ∃ cn : {c : I (m + 1) → I (m + 1 + 1) → k // ∀ μ ν, c μ ν ≠ 0},
        ∀ μ ν (h : edge (m + 1) μ ν), μ ≠ base m ν ⟨μ, h⟩ →
          ∀ ρ, edge m ρ μ → edge m ρ (base m ν ⟨μ, h⟩) →
            g' m ρ μ (base m ν ⟨μ, h⟩) ν *
                (cm.1 ρ (base m ν ⟨μ, h⟩) * cn.1 (base m ν ⟨μ, h⟩) ν) =
              g m ρ μ (base m ν ⟨μ, h⟩) ν * (cm.1 ρ μ * cn.1 μ ν) := by
    intro m cm
    let val : I (m + 1) → I (m + 1 + 1) → k := fun μ ν =>
      if h : ∃ h : edge (m + 1) μ ν, μ ≠ base m ν ⟨μ, h⟩ then
        let ρ := (hmeet m μ _ ν h.1 (hbase m ν ⟨μ, h.1⟩) h.2).choose
        g' m ρ μ (base m ν ⟨μ, h.1⟩) ν * cm.1 ρ (base m ν ⟨μ, h.1⟩) /
          (g m ρ μ (base m ν ⟨μ, h.1⟩) ν * cm.1 ρ μ)
      else 1
    refine ⟨⟨val, fun μ ν => ?_⟩, fun μ ν h hμ ρ h1 h2 => ?_⟩
    · simp only [val]
      split_ifs with h
      · obtain ⟨hρ1, hρ2⟩ := (hmeet m μ _ ν h.1 (hbase m ν ⟨μ, h.1⟩) h.2).choose_spec.1
        obtain ⟨hg, hg'⟩ := hne m _ _ _ _ hρ1 hρ2 h.1 (hbase m ν ⟨μ, h.1⟩) h.2
        exact div_ne_zero (mul_ne_zero hg' (cm.2 _ _)) (mul_ne_zero hg (cm.2 _ _))
      · exact one_ne_zero
    · have hρ : (hmeet m μ _ ν h (hbase m ν ⟨μ, h⟩) hμ).choose = ρ :=
        ((hmeet m μ _ ν h (hbase m ν ⟨μ, h⟩) hμ).choose_spec.2 ρ ⟨h1, h2⟩).symm
      have hb : val (base m ν ⟨μ, h⟩) ν = 1 :=
        dif_neg fun ⟨h', hh⟩ => hh rfl
      have hv : val μ ν = g' m ρ μ (base m ν ⟨μ, h⟩) ν * cm.1 ρ (base m ν ⟨μ, h⟩) /
          (g m ρ μ (base m ν ⟨μ, h⟩) ν * cm.1 ρ μ) := by
        simp only [val, dif_pos (⟨h, hμ⟩ : ∃ h : edge (m + 1) μ ν, μ ≠ base m ν ⟨μ, h⟩), hρ]
      simp only [hb, hv, mul_one]
      rw [← mul_assoc (g m ρ μ _ ν),
        mul_div_cancel₀ _ (mul_ne_zero (hne m ρ μ _ ν h1 h2 h (hbase m ν ⟨μ, h⟩) hμ).1 (cm.2 _ _))]
  choose next hnext using hstep
  let seq : ∀ m, {c : I m → I (m + 1) → k // ∀ μ ν, c μ ν ≠ 0} :=
    fun m => Nat.rec ⟨fun _ _ => 1, fun _ _ => one_ne_zero⟩ next m
  have hseq : ∀ m, seq (m + 1) = next m (seq m) := fun m => rfl
  refine ⟨fun m => (seq m).1, fun m => (seq m).2, fun m => ?_⟩
  induction m with
  | zero =>
    intro ρ μ μ' ν h1 _ h3 _
    obtain rfl := Subsingleton.elim μ μ'
    rw [hdiag 0 ρ μ ν h1 h3]
  | succ m ih =>
    -- a square at the chosen predecessor holds by the choice
    have hsym : ∀ ρ μ μ' ν, edge (m + 1) ρ μ → edge (m + 1) ρ μ' → edge _ μ ν → edge _ μ' ν →
        μ ≠ μ' →
        g' (m + 1) ρ μ μ' ν * ((seq (m + 1)).1 ρ μ' * (seq (m + 1 + 1)).1 μ' ν) =
          g (m + 1) ρ μ μ' ν * ((seq (m + 1)).1 ρ μ * (seq (m + 1 + 1)).1 μ ν) →
        g' (m + 1) ρ μ' μ ν * ((seq (m + 1)).1 ρ μ * (seq (m + 1 + 1)).1 μ ν) =
          g (m + 1) ρ μ' μ ν * ((seq (m + 1)).1 ρ μ' * (seq (m + 1 + 1)).1 μ' ν) :=
      fun ρ μ μ' ν h1 h2 h3 h4 h5 hs => by
        refine mul_left_cancel₀ (hne (m + 1) ρ μ μ' ν h1 h2 h3 h4 h5).1 ?_
        linear_combination ((seq (m + 1)).1 ρ μ' * (seq (m + 1 + 1)).1 μ' ν) *
          (hprod (m + 1) ρ μ μ' ν h1 h2 h3 h4 h5).1 - g' (m + 1) ρ μ' μ ν * hs
    intro d A B ν hdA hdB hA hB
    rcases eq_or_ne A B with rfl | hAB
    · rw [hdiag (m + 1) d A ν hdA hA]
    obtain ⟨C, hCA⟩ : ∃ C, base (m + 1) ν ⟨A, hA⟩ = C := ⟨_, rfl⟩
    have hCB : base (m + 1) ν ⟨B, hB⟩ = C := hCA
    have hC : edge _ C ν := hCA ▸ hbase (m + 1) ν ⟨A, hA⟩
    have hn : ∀ μ (hμ : edge _ μ ν) ρ, μ ≠ C → edge _ ρ μ → edge _ ρ C →
        g' (m + 1) ρ μ C ν * ((seq (m + 1)).1 ρ C * (seq (m + 1 + 1)).1 C ν) =
          g (m + 1) ρ μ C ν * ((seq (m + 1)).1 ρ μ * (seq (m + 1 + 1)).1 μ ν) :=
      fun μ hμ ρ h5 h1 h2 => by
        have hCμ : base (m + 1) ν ⟨μ, hμ⟩ = C := hCA
        have := hnext (m + 1) (seq (m + 1)) μ ν hμ
        rw [hCμ] at this
        exact this h5 ρ h1 h2
    rcases eq_or_ne B C with hBC | hBC
    · subst hBC
      exact hn A hA d hAB hdA hdB
    rcases eq_or_ne A C with hAC | hAC
    · subst hAC
      exact hsym d B _ ν hdB hdA hB hA hAB.symm (hn B hB d hAB.symm hdB hdA)
    obtain ⟨b, ⟨hbA, hbC⟩, -⟩ := hmeet (m + 1) A C ν hA hC hAC
    obtain ⟨a, ⟨haB, haC⟩, -⟩ := hmeet (m + 1) B C ν hB hC hBC
    obtain ⟨hbd, had, hab, σ, hσa, hσb, hσd⟩ :=
      hcubes m A B C ν a b d hA hB hC hAB hAC hBC hbA hdA haB hdB haC hbC
    have e1 := ih σ b d A hσb hσd hbA hdA
    have e3 := ih σ d a B hσd hσa hdB haB
    have e5 := ih σ b a C hσb hσa hbC haC
    have e4 := hn A hA b hAC hbA hbC
    have e6 := hsym a B C ν haB haC hB hC hBC
      (hn B hB a hBC haB haC)
    have k0 := hcube g (Set.mem_insert _ _) m σ b d a A B C ν hσb hσd hσa hbA hdA hdB haB hbC
      haC hA hB hC hbd had.symm hab.symm hAB hAC hBC
    have k1 := hcube g' (Set.mem_insert_of_mem _ rfl) m σ b d a A B C ν hσb hσd hσa hbA hdA hdB
      haB hbC haC hA hB hC hbd had.symm hab.symm hAB hAC hBC
    exact square_of_cube
      (mul_ne_zero (hne m σ b d A hσb hσd hbA hdA hbd).2
        (hne m σ d a B hσd hσa hdB haB had.symm).2)
      ((seq m).2 σ d) ((seq (m + 1)).2 d A) ((seq m).2 σ a) ((seq (m + 1)).2 a B)
      e1 e3 e4 e5 e6 k0 k1

end FarTopology.ConformalBlocks
