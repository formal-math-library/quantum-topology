import Canon.Lemmas.PDG.Derived.TwistedSum

/-!
# The bar resolution

Every p-DG module over a p-DG algebra over a field is the target of a surjective quasi-isomorphism
from a module with property (P) (`PDG.Mod.exists_hasPropertyP_isQuasiIso`).
-/

noncomputable section

open CategoryTheory Finset DirectSum

namespace PDG

universe u

/-- Formal combinations of cells: `nil` is zero and `cons a t m n j s` is `a ∂ʲ c + s`, where `c` is
the cell of degree `n` over `m` that is attached along `t`. -/
inductive CellSum (R M : Type u) (q : ℕ) : Type u
  | nil : CellSum R M q
  | cons (a : R) (t : CellSum R M q) (m : M) (n : ℤ) (j : Fin q) (s : CellSum R M q) :
    CellSum R M q

/-- The number of layers of cells on which a combination of cells is built. -/
def CellSum.depth {R M : Type u} {q : ℕ} : CellSum R M q → ℕ
  | nil => 0
  | cons _ t _ _ _ s => max (t.depth + 1) s.depth

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} (M : Mod A)

namespace BarResolution

/-- The generators: the iterated differentials `∂ʲ c`, `j + 1 < p`, of the cells. -/
abbrev Gen : Type u :=
  CellSum A.carrier M.carrier (p - 1) × M.carrier × ℤ × Fin (p - 1)

/-- The degree of a generator. -/
def deg (c : Gen M) : ℤ :=
  c.2.2.1 + (c.2.2.2 : ℕ) * δ

/-- The free module on the generators. -/
abbrev Free : Mod A :=
  Mod.shiftSum A (deg M)

variable {M} in
/-- A cell of degree `n` over `m` may be attached along an element with value `E.1`, differential
`E.2.1` and image `E.2.2` in `M`. -/
def IsAttachable (E : (Free M).carrier × (Free M).carrier × M.carrier) (m : M.carrier) (n : ℤ) :
    Prop :=
  m ∈ M.grading n ∧ E.1 ∈ (Free M).grading (n + ((p : ℤ) - 1) * δ) ∧ E.2.1 = 0 ∧
    E.2.2 = (M.d ^ (p - 1)) m

variable {M} in
open scoped Classical in
/-- The differential of a generator, if `E` are the value, differential and image of the element
along which its cell is attached. -/
def genD (c : Gen M) (E : (Free M).carrier × (Free M).carrier × M.carrier) : (Free M).carrier :=
  if h : (c.2.2.2 : ℕ) + 1 < p - 1 then Mod.gen (c.1, c.2.1, c.2.2.1, ⟨c.2.2.2 + 1, h⟩)
  else if IsAttachable E c.2.1 c.2.2.1 then E.1 else 0

variable {M} in
open scoped Classical in
/-- The image of a generator in `M`. -/
def genπ (c : Gen M) (E : (Free M).carrier × (Free M).carrier × M.carrier) : M.carrier :=
  if IsAttachable E c.2.1 c.2.2.1 then (M.d ^ (c.2.2.2 : ℕ)) c.2.1 else 0

/-- The value, the differential and the image in `M` of a combination of cells. -/
def eval : CellSum A.carrier M.carrier (p - 1) → (Free M).carrier × (Free M).carrier × M.carrier
  | .nil => 0
  | .cons a t m n j s =>
    (a • Mod.gen (t, m, n, j),
      A.d a • Mod.gen (t, m, n, j) + a • genD (t, m, n, j) (eval t),
      a • genπ (t, m, n, j) (eval t)) + eval s

/-- The differentials of the generators. -/
def θ (c : Gen M) : (Free M).carrier :=
  genD c (eval M c.1)

/-- The linear map to `M`. -/
def π₀ : (Free M).carrier →ₗ[A.carrier] M.carrier :=
  Mod.genDesc (deg M) fun c => genπ c (eval M c.1)

variable {M}

/-- The differential of a combination of cells. -/
theorem twistedD_eval (t : CellSum A.carrier M.carrier (p - 1)) :
    Mod.twistedD (deg M) (θ M) (eval M t).1 = (eval M t).2.1 := by
  induction t with
  | nil => exact map_zero _
  | cons a t m n j s _ ih =>
    change Mod.twistedD (deg M) (θ M) (a • Mod.gen (t, m, n, j) + (eval M s).1) =
      A.d a • Mod.gen (t, m, n, j) + a • genD (t, m, n, j) (eval M t) + (eval M s).2.1
    rw [map_add, ih, Mod.twistedD_smul, Mod.twistedD_gen]
    rfl

/-- The image in `M` of a combination of cells. -/
theorem π₀_eval (t : CellSum A.carrier M.carrier (p - 1)) : π₀ M (eval M t).1 = (eval M t).2.2 := by
  induction t with
  | nil => exact map_zero _
  | cons a t m n j s _ ih =>
    change π₀ M (a • Mod.gen (t, m, n, j) + (eval M s).1) =
      a • genπ (t, m, n, j) (eval M t) + (eval M s).2.2
    rw [map_add, ih, map_smul, π₀, Mod.genDesc_gen]

/-- Every element is a combination of cells. -/
theorem exists_eval (x : (Free M).carrier) : ∃ t, (eval M t).1 = x := by
  have hadd : ∀ t x, (∃ s, (eval M s).1 = x) → ∃ s, (eval M s).1 = (eval M t).1 + x := by
    intro t x hx
    induction t with
    | nil => exact hx.imp fun s hs => hs.trans (zero_add x).symm
    | cons a t m n j s _ ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨.cons a t m n j u, ?_⟩
      change a • Mod.gen (t, m, n, j) + (eval M u).1 = a • Mod.gen (t, m, n, j) + (eval M s).1 + x
      rw [hu, add_assoc]
  have hsmul : ∀ (a : A.carrier) t, ∃ s, (eval M s).1 = a • (eval M t).1 := fun a t => by
    induction t with
    | nil => exact ⟨.nil, (smul_zero a).symm⟩
    | cons b t m n j s _ ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨.cons (a * b) t m n j u, ?_⟩
      change (a * b) • Mod.gen (t, m, n, j) + (eval M u).1 =
        a • (b • Mod.gen (t, m, n, j) + (eval M s).1)
      rw [hu, smul_add, mul_smul]
  have hx : x ∈ Submodule.span A.carrier (Set.range (Mod.gen (A := A) (s := deg M))) :=
    Mod.span_range_gen.ge trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨t, m, n, j⟩, rfl⟩ := hx
    exact ⟨.cons 1 t m n j .nil, (add_zero _).trans (one_smul _ _)⟩
  | zero => exact ⟨.nil, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨t, rfl⟩ := hx
    exact hadd t y hy
  | smul a x _ hx =>
    obtain ⟨t, rfl⟩ := hx
    exact hsmul a t

/-- The differential of a generator has the right degree. -/
theorem θ_mem (c : Gen M) : θ M c ∈ (Free M).grading (deg M c + δ) := by
  rw [θ, genD]
  split_ifs with h hc
  · have := Mod.gen_mem (A := A) (s := deg M) (c.1, c.2.1, c.2.2.1, ⟨c.2.2.2 + 1, h⟩)
    rwa [show deg M (c.1, c.2.1, c.2.2.1, ⟨c.2.2.2 + 1, h⟩) = deg M c + δ by
      simp only [deg]
      push_cast
      ring] at this
  · rw [show deg M c + δ = c.2.2.1 + ((p : ℤ) - 1) * δ by
      rw [deg, show (p : ℤ) - 1 = (c.2.2.2 : ℕ) + 1 by have := c.2.2.2.isLt; omega]
      ring]
    exact hc.2.1
  · exact zero_mem _

open scoped Classical in
/-- The last differential of a cell is the element along which it is attached. -/
theorem twistedD_pow_gen (t : CellSum A.carrier M.carrier (p - 1)) (m : M.carrier) (n : ℤ) (i : ℕ)
    (j : Fin (p - 1)) (h : (j : ℕ) + i + 2 = p) :
    (Mod.twistedD (deg M) (θ M) ^ (i + 1)) (Mod.gen (t, m, n, j)) =
      if IsAttachable (eval M t) m n then (eval M t).1 else 0 := by
  induction i generalizing j with
  | zero =>
    rw [zero_add, pow_one, Mod.twistedD_gen, θ, genD, dif_neg (by simp only; omega)]
  | succ i ih =>
    have hj : (j : ℕ) + 1 < p - 1 := by omega
    rw [pow_succ, Module.End.mul_apply, Mod.twistedD_gen, θ, genD, dif_pos (by exact hj)]
    exact ih ⟨j + 1, hj⟩ (by simp only; omega)

/-- The twisted differential is `p`-nilpotent on the generators. -/
theorem twistedD_pow_gen_eq_zero (c : Gen M) :
    (Mod.twistedD (deg M) (θ M) ^ p) (Mod.gen c) = 0 := by
  obtain ⟨t, m, n, j⟩ := c
  have hj := j.isLt
  have h : (Mod.twistedD (deg M) (θ M) ^ (p - 2 - j + 1 + 1)) (Mod.gen (t, m, n, j)) = 0 := by
    rw [pow_succ', Module.End.mul_apply, twistedD_pow_gen t m n _ j (by omega)]
    split_ifs with hc
    · rw [twistedD_eval, hc.2.2.1]
    · exact map_zero _
  have hp : Mod.twistedD (deg M) (θ M) ^ p =
      Mod.twistedD (deg M) (θ M) ^ (j : ℕ) * Mod.twistedD (deg M) (θ M) ^ (p - 2 - j + 1 + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp, Module.End.mul_apply, h, map_zero]

/-- The rank of a generator. -/
def rank (c : Gen M) : ℕ :=
  c.1.depth * p + (p - 1 - c.2.2.2)

/-- A combination of cells involves generators of lower rank than the cells attached along it. -/
theorem eval_mem_rankSpan (t : CellSum A.carrier M.carrier (p - 1)) :
    (eval M t).1 ∈ Mod.rankSpan (deg M) rank (t.depth * p) := by
  induction t with
  | nil => exact zero_mem _
  | cons a t m n j s _ ih =>
    refine add_mem (Submodule.smul_mem _ a (Mod.gen_mem_rankSpan _ ?_))
      (Mod.rankSpan_mono _ (Nat.mul_le_mul_right p (le_max_right _ _)) ih)
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right p (le_max_left _ _))
    have hj := j.isLt
    rw [add_one_mul]
    exact Nat.add_lt_add_left (show p - 1 - (j : ℕ) < p by omega) _

/-- The differential of a generator involves generators of lower rank. -/
theorem θ_mem_rankSpan (c : Gen M) : θ M c ∈ Mod.rankSpan (deg M) rank (rank c) := by
  rw [θ, genD]
  split_ifs with h hc
  · exact Mod.gen_mem_rankSpan _ (by simp only [rank]; omega)
  · exact Mod.rankSpan_mono _ (Nat.le_add_right _ _) (eval_mem_rankSpan c.1)
  · exact zero_mem _

/-- The image of a generator in `M`. -/
theorem π₀_gen (c : Gen M) : π₀ M (Mod.gen c) = genπ c (eval M c.1) :=
  Mod.genDesc_gen _ c

/-- The map to `M` commutes with the differentials on the generators. -/
theorem π₀_θ (c : Gen M) : π₀ M (θ M c) = M.d (genπ c (eval M c.1)) := by
  rw [θ, genD]
  split_ifs with h hc
  · rw [π₀_gen, genπ, genπ]
    split_ifs with hc
    · rw [pow_succ', Module.End.mul_apply]
    · exact (map_zero _).symm
  · rw [π₀_eval, hc.2.2.2, genπ, if_pos hc, ← Module.End.mul_apply, ← pow_succ',
      show (c.2.2.2 : ℕ) + 1 = p - 1 by have := c.2.2.2.isLt; omega]
  · rw [genπ, if_neg hc, map_zero, map_zero]

variable [Fact p.Prime] [CharP k p]

variable (M) in
/-- The resolution of `M`: the free module on the generators with the differential `θ`. -/
abbrev res : Mod A :=
  Mod.twistedSum (deg M) (θ M) θ_mem twistedD_pow_gen_eq_zero

/-- The resolution has property (P). -/
theorem hasPropertyP_res : (res M).HasPropertyP :=
  Mod.hasPropertyP_twistedSum _ _ _ θ_mem_rankSpan

variable (M) in
/-- The projection of the resolution to `M`. -/
def π : res M ⟶ M where
  toLinearMap := π₀ M
  map_mem e x hx := by
    refine Mod.genDesc_mem_zero (fun c => ?_) hx
    rw [genπ]
    split_ifs with hc
    · exact M.pow_mem _ hc.1
    · exact zero_mem _
  map_d x := by
    refine (sub_eq_zero.1 (LinearMap.congr_fun (Mod.gen_ext (X := M)
      (f := Mod.commA (M := res M) (N := M) (π₀ M)) (g := 0) fun c => ?_) x)).symm
    change M.d (π₀ M (Mod.gen c)) - π₀ M (Mod.twistedD (deg M) (θ M) (Mod.gen c)) = 0
    rw [Mod.twistedD_gen, π₀_gen, π₀_θ, sub_self]

/-- A homogeneous cycle in the kernel of the projection is a `(p - 1)`-st boundary there. -/
theorem exists_pow_eq {n : ℤ} {z : (res M).carrier} (hz : z ∈ (res M).grading n)
    (hdz : (res M).d z = 0) (hπz : (π M).toLinearMap z = 0) :
    ∃ y, (π M).toLinearMap y = 0 ∧ ((res M).d ^ (p - 1)) y = z := by
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ := exists_eval z
  let n' := n - ((p : ℤ) - 1) * δ
  have hc : IsAttachable (eval M t) 0 n' := by
    refine ⟨zero_mem _, ?_, (twistedD_eval t).symm.trans hdz, ?_⟩
    · rwa [sub_add_cancel]
    · exact (π₀_eval t).symm.trans (hπz.trans (map_zero _).symm)
  refine ⟨Mod.gen (t, 0, n', ⟨0, by omega⟩), ?_, ?_⟩
  · exact (π₀_gen _).trans ((if_pos hc).trans (map_zero _))
  · have h := twistedD_pow_gen t 0 n' (p - 2) ⟨0, by omega⟩ (by simp only; omega)
    rwa [if_pos hc, show p - 2 + 1 = p - 1 by omega] at h

/-- The kernel of the projection is contractible over the field. -/
theorem isNullHomotopic_ker :
    IsNullHomotopic k (M := Mod.ker (π M)) (N := Mod.ker (π M)) fun x => x :=
  isNullHomotopic_id_of_exact fun z hz => by
    classical
    let K := Mod.ker (π M)
    let _ := K.isInternal.chooseDecomposition
    have h : ∀ i, ∃ y : K.carrier, (K.d ^ (p - 1)) y = (decompose K.grading z i : K.carrier) := by
      intro i
      obtain ⟨y, hy, hyz⟩ := exists_pow_eq (decompose K.grading z i).2
        (congrArg Subtype.val (PComplex.decompose_mem_ker K.grading K.map_mem hz i))
        (decompose K.grading z i).1.2
      exact ⟨⟨y, hy⟩, Subtype.ext (((Mod.kerι (π M)).map_pow _ _).trans hyz)⟩
    choose y hy using h
    refine ⟨∑ i ∈ (decompose K.grading z).support, y i, ?_⟩
    simp only [map_sum, K, hy]
    exact sum_support_decompose K.grading z

/-- An element over which a cell is attached is in the image of the projection. -/
theorem exists_π_eq {t : CellSum A.carrier M.carrier (p - 1)} {m : M.carrier} {n : ℤ}
    (hc : IsAttachable (eval M t) m n) : ∃ x ∈ (res M).grading n, (π M).toLinearMap x = m := by
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let c : Gen M := (t, m, n, ⟨0, by omega⟩)
  have h := Mod.gen_mem (A := A) (s := deg M) c
  rw [show deg M c = n by simp [deg, c]] at h
  exact ⟨Mod.gen c, h, (π₀_gen c).trans (if_pos hc)⟩

/-- The projection is surjective. -/
theorem surjective_π : Function.Surjective (π M).toLinearMap := by
  have hp := (Fact.out : p.Prime).two_le
  have h1 : ∀ n, ∀ m ∈ M.grading n, (M.d ^ (p - 1)) m = 0 →
      ∃ x ∈ (res M).grading n, (π M).toLinearMap x = m := fun n m hm h =>
    exists_π_eq (t := .nil) ⟨hm, zero_mem _, rfl, h.symm⟩
  have h2 : ∀ n, ∀ m ∈ M.grading n, ∃ x, (π M).toLinearMap x = m := fun n m hm => by
    have hm' : (M.d ^ (p - 1)) m ∈ M.grading (n + ((p : ℤ) - 1) * δ) := by
      have := M.pow_mem (p - 1) hm
      rwa [show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega] at this
    obtain ⟨c, hc, hcm⟩ := h1 _ _ hm' (by
      rw [← Module.End.mul_apply, ← pow_add]
      exact PComplex.pow_apply_eq_zero M.pow_eq_zero (by omega) m)
    obtain ⟨b, hb, hbc⟩ := exists_d_eq_of_isNullHomotopic_id isNullHomotopic_ker
      (z := (⟨(res M).d c, by
        rw [LinearMap.mem_ker, (π M).map_d, hcm, ← Module.End.mul_apply, ← pow_succ']
        exact PComplex.pow_apply_eq_zero M.pow_eq_zero (by omega) m⟩ :
          LinearMap.ker (π M).toLinearMap))
      ((res M).map_mem _ _ hc) (Subtype.ext <| ((Mod.kerι (π M)).map_pow _ _).trans <| by
        change ((res M).d ^ (p - 1)) ((res M).d c) = 0
        rw [← Module.End.mul_apply, ← pow_succ]
        exact PComplex.pow_apply_eq_zero (res M).pow_eq_zero (by omega) c)
    obtain ⟨t, ht⟩ := exists_eval (c - b.1)
    refine (exists_π_eq (t := t) (m := m) (n := n) ⟨hm, ?_, ?_, ?_⟩).imp fun x hx => hx.2
    · rw [ht]
      exact sub_mem hc hb
    · rw [← twistedD_eval, ht, map_sub]
      exact sub_eq_zero.2 (congrArg Subtype.val hbc).symm
    · rw [← π₀_eval, ht]
      refine (map_sub (π M).toLinearMap _ _).trans ?_
      rw [hcm, show (π M).toLinearMap b.1 = 0 from b.2, sub_zero]
  have h3 : ⨆ n, M.grading n ≤ LinearMap.range (Mod.Hom.base (π M)) := iSup_le h2
  exact fun m => h3 (M.isInternal.submodule_iSup_eq_top ▸ trivial)

end BarResolution

/-- **Bar resolution.** Over a field every p-DG module is the target of a surjective
quasi-isomorphism from a module with property (P). -/
theorem Mod.exists_hasPropertyP_isQuasiIso [Fact p.Prime] [CharP k p] :
    ∃ (P : Mod A) (π : P ⟶ M), P.HasPropertyP ∧ Function.Surjective π.toLinearMap ∧
      IsQuasiIso π := by
  obtain ⟨r, σ, hr, hσ, hrι, hvσ, hsum⟩ := exists_graded_splitting
    (kerι_injective (BarResolution.π M)) BarResolution.surjective_π
    fun y => (exists_kerι_eq_iff _ y).symm
  exact ⟨_, BarResolution.π M, BarResolution.hasPropertyP_res, BarResolution.surjective_π,
    isQuasiIso_splitEpi hr hσ hrι hvσ hsum BarResolution.isNullHomotopic_ker⟩

end PDG
