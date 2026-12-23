/-
The open cell of a Schubert orbit as a unipotent group acting simply transitively.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration

/-!
# A group acting simply transitively on the open cell of an orbit

Let `N` be a positively graded unipotent group and let an algebra `R` be the sum of a subalgebra
`S` and a complementary part `M` closed under products, as `A((t))` is of `A⟦t⟧` and `t⁻¹ A[t⁻¹]`.
Every point of `N` in `R` is uniquely a product of a point with coordinates in `M` and one with
values in `S`. Conjugated by `t^μ`, for `μ` dominant, this says that the subgroup `U` of the
points `u` of `N(S)` such that `t^(-μ) u t^μ` has coordinates in `M` acts simply transitively on
the classes of `N(S) t^μ` modulo `N(S)`. It is an affine space in the coordinates, functorially
in `A`, so it serves as the group of
`Canon.Lemmas.SatakeCategory.EquivariantConnection` on the open cell, and neither a quotient nor
the stabiliser is needed.

## Main definitions

* `PositiveGradedBialgebra.Generators.polar`: the points with coordinates in `M`.
* `PositiveGradedBialgebra.Generators.cell`: the subgroup `U`.

## Main results

* `PositiveGradedBialgebra.Generators.mem_range_pointsMap_iff`: values in a subalgebra are read
  off from the coordinates.
* `PositiveGradedBialgebra.Generators.exists_polar_mul`,
  `PositiveGradedBialgebra.Generators.polar_inf_range_eq_bot`: the factorisation and its
  uniqueness.
* `PositiveGradedBialgebra.Generators.existsUnique_cell`: simple transitivity.
* `PositiveGradedBialgebra.Generators.mem_cell_iff`: the coordinates of the cell.
-/

noncomputable section

open scoped TensorProduct

universe w v u'

namespace PositiveGradedBialgebra.Generators

variable {k : Type*} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
  [GradedAlgebra 𝒜] {R : Type u'} [CommRing R] [Algebra k R]
  {I : Type*} (G : Generators (k := k) 𝒜 I) {S : Subalgebra k R} {M : Submodule k R}

open HopfAlgebra

omit [DecidableEq X] [GradedAlgebra 𝒜] in
/-- On a point with coordinates in a part closed under products, every function of non-zero
degree takes its value there. -/
theorem pointHom_mem (hA : IsPositiveGrading deg 𝒜) (hM : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M)
    {g : Points k H R} (hg : ∀ i, G.coord g i ∈ M) {x : X} (hx : x ≠ 0) {a : H} (ha : a ∈ 𝒜 x) :
    pointHom g a ∈ M := by
  classical
  let N : X → Submodule k R := fun y => if y = 0 then 1 ⊔ M else M
  have hle : ∀ y, N y ≤ 1 ⊔ M := fun y => by
    simp only [N]; split_ifs <;> simp
  have hmul1 : ∀ a ∈ 1 ⊔ M, ∀ b ∈ M, a * b ∈ M := by
    intro a ha b hb
    obtain ⟨c, hc, m, hm, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hc
    rw [add_mul, ← Algebra.smul_def]
    exact M.add_mem (M.smul_mem c hb) (hM m hm b hb)
  have hN : ∀ y z, ∀ a ∈ N y, ∀ b ∈ N z, a * b ∈ N (y + z) := by
    intro y z a ha b hb
    have hM' : M ≤ N (y + z) := by
      simp only [N]; split_ifs <;> simp
    by_cases hy : y = 0
    · by_cases hz : z = 0
      · subst hy hz
        simp only [N, add_zero, if_true] at ha hb ⊢
        obtain ⟨c, hc, m, hm, rfl⟩ := Submodule.mem_sup.1 hb
        obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hc
        rw [mul_add, mul_comm, ← Algebra.smul_def]
        exact add_mem (Submodule.smul_mem _ c ha) (Submodule.mem_sup_right (hmul1 a ha m hm))
      · simp only [N, if_neg hz] at hb
        exact hM' (hmul1 a (hle y ha) b hb)
    · simp only [N, if_neg hy] at ha
      exact hM' (mul_comm b a ▸ hmul1 b (hle z hb) a ha)
  have key := G.induction hA (fun y => (N y).comap (pointHom g).toLinearMap)
    (by simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_one, N, if_true]
        exact Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩))
    (fun i => by
      simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, N, if_neg (G.degree_ne_zero i)]
      exact hg i)
    (fun y z b hb c hc => by
      simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply] at hb hc ⊢
      rw [map_mul]
      exact hN y z _ hb _ hc) x ha
  simpa [N, hx] using key

omit [DecidableEq X] [GradedAlgebra 𝒜] in
/-- The points with coordinates in `M` are closed under products. -/
theorem coord_mul_mem (hA : IsPositiveGrading deg 𝒜) (hM : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M)
    {g g' : Points k H R} (hg : ∀ i, G.coord g i ∈ M) (hg' : ∀ i, G.coord g' i ∈ M) (i : I) :
    G.coord (g * g') i ∈ M := by
  rw [coord, pointHom_mul]
  have hspan := hA.comul_mem _ _ (G.elem_mem i)
  generalize Coalgebra.comul (R := k) (G.elem i) = s at hspan ⊢
  induction hspan using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨y, z, hyz, a, ha, b, hb, rfl⟩ := hs
    rw [Algebra.TensorProduct.lift_tmul]
    by_cases hy : y = 0
    · subst hy
      rw [zero_add] at hyz
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (hA.zero_le ha)
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact M.smul_mem c (G.pointHom_mem hA hM hg' (hyz ▸ G.degree_ne_zero i) hb)
    by_cases hz : z = 0
    · subst hz
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (hA.zero_le hb)
      rw [AlgHom.commutes, mul_comm, ← Algebra.smul_def]
      exact M.smul_mem c (G.pointHom_mem hA hM hg hy ha)
    exact hM _ (G.pointHom_mem hA hM hg hy ha) _ (G.pointHom_mem hA hM hg' hz hb)
  | zero => rw [map_zero]; exact M.zero_mem
  | add s t _ _ hs ht => rw [map_add]; exact M.add_mem hs ht
  | smul c s _ hs => rw [map_smul]; exact M.smul_mem c hs

/-- Factorisations of a group, moved by an automorphism under which the second factor is
stable, give representatives of that factor modulo its translate. -/
private theorem existsUnique_mem_inf_comap {P : Type*} [Group P] {A B : Subgroup P}
    (hex : ∀ g, ∃ m s, m ∈ A ∧ s ∈ B ∧ m * s = g) (hdisj : A ⊓ B = ⊥) {f : P →* P}
    (f' : P →* P) (hinv : ∀ a, f (f' a) = a) (hinv' : ∀ a, f' (f a) = a)
    (hB : ∀ s ∈ B, f' s ∈ B) {g : P} (hg : g ∈ B) :
    ∃! u, u ∈ B ⊓ A.comap f ∧ f (u⁻¹ * g) ∈ B := by
  obtain ⟨m, s, hm, hs, h⟩ := hex (f g)
  have hu : f' m ∈ B := by
    rw [eq_mul_inv_of_mul_eq (show f' m * f' s = g by rw [← map_mul, h, hinv'])]
    exact mul_mem hg (inv_mem (hB s hs))
  have hsol : f ((f' m)⁻¹ * g) = s := by rw [map_mul, map_inv, hinv, ← h, inv_mul_cancel_left]
  refine ⟨f' m, ⟨Subgroup.mem_inf.2 ⟨hu, Subgroup.mem_comap.2 ((hinv m).symm ▸ hm)⟩, hsol ▸ hs⟩,
    fun v ⟨hv, hv'⟩ => ?_⟩
  have hd : m⁻¹ * f v ∈ A ⊓ B := by
    refine Subgroup.mem_inf.2
      ⟨mul_mem (inv_mem hm) (Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hv).2), ?_⟩
    rw [show m⁻¹ * f v = s * (f (v⁻¹ * g))⁻¹ by
      rw [map_mul, map_inv, mul_inv_rev, inv_inv, ← h, mul_inv_rev]
      simp [mul_assoc]]
    exact mul_mem hs (inv_mem hv')
  rw [hdisj, Subgroup.mem_bot, inv_mul_eq_one] at hd
  rw [hd, hinv']

variable [CharZero k]

/-- A point has values in a subalgebra exactly when its coordinates lie there. -/
theorem mem_range_pointsMap_iff (hA : IsPositiveGrading deg 𝒜) {g : Points k H R} :
    g ∈ (pointsMap k H S.val).range ↔ ∀ i, G.coord g i ∈ S := by
  refine ⟨fun ⟨g', hg'⟩ i => hg' ▸ (G.coord g' i).2, fun h => ⟨(G.pointsEquiv hA).symm
    fun i => ⟨G.coord g i, h i⟩, G.ext_coord hA fun i => ?_⟩⟩
  rw [G.coord_pointsMap, congrFun (G.coord_pointsEquiv_symm hA _) i]
  rfl

variable [Finite I]

/-- Every point is the product of a point with coordinates in `M` and one with values in `S`. -/
theorem exists_polar_mul (hA : IsPositiveGrading deg 𝒜) (hMS : IsCompl S.toSubmodule M)
    (hM : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) (g : Points k H R) :
    ∃ m s, (∀ i, G.coord m i ∈ M) ∧ s ∈ (pointsMap k H S.val).range ∧ m * s = g := by
  classical
  have hsplit : ∀ r : R, ∃ a ∈ M, r - a ∈ S := fun r => by
    obtain ⟨s, hs, a, ha, h⟩ := Submodule.mem_sup.1
      (hMS.codisjoint.eq_top ▸ Submodule.mem_top : r ∈ S.toSubmodule ⊔ M)
    exact ⟨a, ha, by rw [← h, add_sub_cancel_right]; exact hs⟩
  have key : ∀ n : ℕ, ∃ m s, (∀ i, G.coord m i ∈ M) ∧ s ∈ (pointsMap k H S.val).range ∧
      G.Agree (deg := deg) ((n : ℤ) + 1) (m * s) g := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, 1, fun i => by rw [G.coord_one hA]; exact M.zero_mem, one_mem _, ?_⟩
      rw [G.agree_iff_inv_mul_mem hA, G.level_eq_top hA (by simp)]
      trivial
    | succ n ih =>
      obtain ⟨m, s, hm, hs, h⟩ := ih
      set e := m⁻¹ * g * s⁻¹
      have he : e ∈ G.level hA ((n : ℤ) + 1) := by
        have := (G.level_normal (R := R) hA ((n : ℤ) + 1)).conj_mem _
          ((G.agree_iff_inv_mul_mem hA).1 h) s
        rwa [show s * ((m * s)⁻¹ * g) * s⁻¹ = e by simp [e, mul_assoc]] at this
      choose a ha hae using fun i => hsplit (G.coord e i)
      let cm : I → R := fun i => if deg (G.degree i) = (n : ℤ) + 1 then a i else 0
      let cs : I → R := fun i =>
        if deg (G.degree i) = (n : ℤ) + 1 then G.coord e i - a i else 0
      let p := (G.pointsEquiv hA).symm cm
      let q := (G.pointsEquiv hA).symm cs
      have hp : ∀ i, G.coord p i = cm i := congrFun (G.coord_pointsEquiv_symm hA cm)
      have hq : ∀ i, G.coord q i = cs i := congrFun (G.coord_pointsEquiv_symm hA cs)
      have hpl : p ∈ G.level hA ((n : ℤ) + 1) :=
        (G.mem_level_iff hA).2 fun i hi => by rw [hp]; exact if_neg hi.ne
      have hag : G.Agree (deg := deg) ((n : ℤ) + 1 + 1) (p * q) e := by
        intro i hi
        rw [G.coord_mul_left hA hpl q (by omega), hp, hq]
        by_cases hd : deg (G.degree i) = (n : ℤ) + 1
        · simp [cm, cs, hd]
        · simp only [cm, cs, if_neg hd, add_zero]
          exact ((G.mem_level_iff hA).1 he i (by omega)).symm
      refine ⟨m * p, q * s, G.coord_mul_mem hA hM hm fun i => ?_, mul_mem ?_ hs, ?_⟩
      · rw [hp]
        simp only [cm]
        split_ifs
        exacts [ha i, M.zero_mem]
      · refine (G.mem_range_pointsMap_iff hA).2 fun i => ?_
        rw [hq]
        simp only [cs]
        split_ifs
        exacts [hae i, S.zero_mem]
      · have := G.agree_mul hA (g := m) (g' := m) (fun _ _ => rfl)
          (G.agree_mul hA hag (h := s) (h' := s) fun _ _ => rfl)
        push_cast
        simpa [e, mul_assoc] using this
  have := Fintype.ofFinite I
  obtain ⟨m, s, hm, hs, h⟩ := key (Finset.univ.sup fun i => (deg (G.degree i)).toNat)
  refine ⟨m, s, hm, hs, G.ext_coord hA fun i => h i ?_⟩
  have := Finset.le_sup (f := fun i => (deg (G.degree i)).toNat) (Finset.mem_univ i)
  omega

/-- The points with coordinates in a complement of `S` closed under products. -/
def polar (hA : IsPositiveGrading deg 𝒜) (hMS : IsCompl S.toSubmodule M)
    (hM : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) : Subgroup (Points k H R) where
  carrier := {g | ∀ i, G.coord g i ∈ M}
  one_mem' i := by rw [G.coord_one hA]; exact M.zero_mem
  mul_mem' ha hb := G.coord_mul_mem hA hM ha hb
  inv_mem' {g} hg := by
    obtain ⟨m, s, hm, hs, h⟩ := G.exists_polar_mul hA hMS hM g⁻¹
    have hgm : g * m = s⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_assoc, h, mul_inv_cancel])
    have h1 : g * m = 1 := G.ext_coord hA fun i => by
      rw [G.coord_one hA]
      exact (Submodule.disjoint_def.1 hMS.disjoint) _
        ((G.mem_range_pointsMap_iff hA).1 (hgm ▸ inv_mem hs) i) (G.coord_mul_mem hA hM hg hm i)
    rwa [inv_eq_of_mul_eq_one_right h1]

theorem mem_polar {hA : IsPositiveGrading deg 𝒜} {hMS : IsCompl S.toSubmodule M}
    {hM : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M} {g : Points k H R} :
    g ∈ G.polar hA hMS hM ↔ ∀ i, G.coord g i ∈ M :=
  Iff.rfl

/-- The factorisation is unique. -/
theorem polar_inf_range_eq_bot (hA : IsPositiveGrading deg 𝒜) (hMS : IsCompl S.toSubmodule M)
    (hM : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) :
    G.polar hA hMS hM ⊓ (pointsMap k H S.val).range = ⊥ :=
  eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2 <| G.ext_coord hA fun i => by
    rw [G.coord_one hA]
    exact (Submodule.disjoint_def.1 hMS.disjoint) _ ((G.mem_range_pointsMap_iff hA).1 hg.2 i)
      (hg.1 i)

section Cell

variable (hA : IsPositiveGrading deg 𝒜) (hMS : IsCompl S.toSubmodule M)
  (hM : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) (t : Multiplicative X →* Rˣ)

/-- The points of `N(S)` that conjugation by `t⁻¹` makes polar. -/
def cell : Subgroup (Points k H R) :=
  (pointsMap k H S.val).range ⊓
    (G.polar hA hMS hM).comap (G.scale hA ((Units.coeHom R).comp t⁻¹))

/-- The cell is cut out coordinate by coordinate: in the coordinate of degree `x` it is
`S ∩ t x • M`. -/
theorem mem_cell_iff {u : Points k H R} : u ∈ G.cell hA hMS hM t ↔
    ∀ i, G.coord u i ∈ S ∧ ↑(t (Multiplicative.ofAdd (G.degree i)))⁻¹ * G.coord u i ∈ M := by
  simp [cell, mem_polar, G.mem_range_pointsMap_iff hA, forall_and]

/-- If `t` is dominant, that is, has values in `S` in positive degrees, then the cell meets every
class of `N(S)` modulo the stabiliser `N(S) ∩ t N(S) t⁻¹` exactly once. -/
theorem existsUnique_cell (ht : ∀ x, 0 < deg x → (t (Multiplicative.ofAdd x) : R) ∈ S)
    {g : Points k H R} (hg : g ∈ (pointsMap k H S.val).range) :
    ∃! u, u ∈ G.cell hA hMS hM t ∧
      G.scale hA ((Units.coeHom R).comp t⁻¹) (u⁻¹ * g) ∈ (pointsMap k H S.val).range := by
  refine existsUnique_mem_inf_comap (G.exists_polar_mul hA hMS hM)
    (G.polar_inf_range_eq_bot hA hMS hM) (G.scale hA ((Units.coeHom R).comp t))
    (fun a => G.ext_coord hA fun i => by simp)
    (fun a => G.ext_coord hA fun i => by simp) (fun a ha => ?_) hg
  refine (G.mem_range_pointsMap_iff hA).2 fun i => ?_
  rw [G.coord_scale]
  by_cases h0 : G.elem i = 0
  · simp [coord, h0]
  · exact mul_mem (ht _ (hA.deg_pos (G.degree_ne_zero i) (G.elem_mem i) h0))
      ((G.mem_range_pointsMap_iff hA).1 ha i)

end Cell

end PositiveGradedBialgebra.Generators
