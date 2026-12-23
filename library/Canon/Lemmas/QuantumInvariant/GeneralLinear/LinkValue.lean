/-
The link invariants of the quantum group of `gl_N`.
-/
import Canon.Lemmas.LMOV.Cable.LinkWord
import Canon.Lemmas.QuantumInvariant.ColourTrace
import Canon.Lemmas.QuantumInvariant.GeneralLinear.Existence
import Canon.Lemmas.QuantumInvariant.GeneralLinear.LabelledWord
import Canon.Lemmas.QuantumInvariant.GeneralLinear.SimpleModule
import Canon.Lemmas.QuantumInvariant.LinkValueExists

/-!
# The link invariants of `U_q(gl_N)`

The Reshetikhin–Turaev invariant for `U_q(gl_N)` of a framed link whose components are coloured by
simple modules is the state sum on a braid word whose closure is the link.  It is the invariant for
`U_q(sl_N)` times the power of `q ^ (1 / N)` given by the linking matrix and the sums of the
exponents of the highest weights.

## Main definitions

* `QuantumInvariant.IsGlLinkValue`.

## Main results

* `QuantumInvariant.isGlLinkValue_iff`: the comparison with `U_q(sl_N)`.
* `QuantumInvariant.existsUnique_isGlLinkValue`: a framed link with dominant colours has exactly one
  value.
-/

open scoped Kronecker Manifold

namespace QuantumInvariant

open QuantumGroup Checks.GlRestriction IsLinkValue

variable {K : Type*} [Field K]

/-- The state sum of the closure of a braid word, the strand that starts in the slot `j` carrying
the module `ρ (lab j)` of `U_q(gl_N)`: the trace over the tensor product of these modules of the
braidings along the word followed by `K_{-2ρ}`.  The matrix `R` is the braiding of the direct sum of
the modules. -/
noncomputable def glStateSum {N k m : ℕ} {q : Kˣ} {d : Fin k → ℕ}
    (ρ : ∀ c, Uq K q (glLattice N) →ₐ[K] Matrix (Fin (d c)) (Fin (d c)) K)
    (R : Matrix ((Σ c, Fin (d c)) × Σ c, Fin (d c)) ((Σ c, Fin (d c)) × Σ c, Fin (d c)) K)
    (w : List (Fin (m - 1) × Bool)) (lab : Fin m → Fin k) : K :=
  ∑ f : Fin m → Σ c, Fin (d c), if ∀ j, (f j).1 = lab j then
    (powOp (blockSum ρ (Uq.K K q (glLattice N) fun j => 2 * j + 1 - N)) * wordOp R w :
      Matrix (Fin m → Σ c, Fin (d c)) (Fin m → Σ c, Fin (d c)) K) f f
  else 0

/-- The element `y` is a value of the Reshetikhin–Turaev invariant for `U_q(gl_N)` of the framed
link `L` in the 3-sphere, the component `c` coloured by the simple module of highest weight `l c`:
the state sum on a braid word whose closure is `L`. -/
def IsGlLinkValue {N k : ℕ} (q : Kˣ)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (l : Fin k → Fin N → ℤ) (y : K) : Prop :=
  ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)) (e : Fin k → ReshetikhinTuraev.Component w)
    (lab : Fin m → Fin k) (d : Fin k → ℕ)
    (ρ : ∀ c, Uq K q (glLattice N) →ₐ[K] Matrix (Fin (d c)) (Fin (d c)) K)
    (R : Matrix ((Σ c, Fin (d c)) × Σ c, Fin (d c)) ((Σ c, Fin (d c)) × Σ c, Fin (d c)) K),
    Braid.IsFramedClosure w L e ∧ (∀ j, e (lab j) = ReshetikhinTuraev.Component.mk w j) ∧
      (∀ c, IsGlHighestWeightModule q (l c) (glModule (ρ c))) ∧ IsGlBraiding (blockSum ρ) R ∧
        y = glStateSum ρ R w lab

variable {n : ℕ} {s : Kˣ}

/-- The element `K_{-2ρ}` of `U_q(sl_N)` in `U_q(gl_N)`. -/
theorem slRestrict_K_neg_twoRho {β : Type*} [Fintype β] [DecidableEq β]
    (σ : Uq K (s ^ (CartanDatum.typeA n).index) (glLattice (n + 1)) →ₐ[K] Matrix β β K) :
    slRestrict s σ (Uq.K K _ _ (-(CartanDatum.typeA n).twoRho)) =
      σ (Uq.K K _ (glLattice (n + 1)) fun j => 2 * j + 1 - (n + 1 : ℕ)) := by
  refine congrArg σ ((Uq.mapLattice_K ..).trans (congrArg _ ?_))
  funext j
  have h := CartanDatum.form_twoRho_typeAWeight_single (n := n) j
  have hroot : ∀ i : Fin n, (glLattice (n + 1)).root i j =
      CartanDatum.typeAWeight n (Pi.single j 1) i := fun i => by
    change (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (n + 1) → ℤ) j = _
    simp only [CartanDatum.typeAWeight_apply, Pi.sub_apply, Pi.single_apply, eq_comm]
  have hd : ∀ i, ((CartanDatum.typeA n).d i : ℤ) = 1 := fun i => by
    simp [CartanDatum.typeA, CartanDatum.ofSymm]
  have hsum : (Finsupp.liftAddHom fun i => zmultiplesHom (Fin (n + 1) → ℤ)
      ((glLattice (n + 1)).root i)) (-(CartanDatum.typeA n).twoRho) j =
      -(CartanDatum.typeA n).form (⇑(CartanDatum.typeA n).twoRho)
        (CartanDatum.typeAWeight n (Pi.single j 1)) := by
    rw [map_neg, Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ fun i => map_zero _,
      CartanDatum.form, Pi.neg_apply, Finset.sum_apply]
    simp [hroot, hd]
  refine hsum.trans ?_
  rw [h]
  push_cast
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {col : ι → Fin n → ℤ}
  {ρS : Uq K (s ^ (CartanDatum.typeA n).index) (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[K]
    Matrix ι ι K}
  {k m : ℕ} {d : Fin k → ℕ} {l : Fin k → Fin (n + 1) → ℤ}
  {ρ : ∀ c, Uq K (s ^ (CartanDatum.typeA n).index) (glLattice (n + 1)) →ₐ[K]
    Matrix (Fin (d c)) (Fin (d c)) K}
  {R : Matrix ((Σ c, Fin (d c)) × Σ c, Fin (d c)) ((Σ c, Fin (d c)) × Σ c, Fin (d c)) K}

/-- **The state sums of `gl_N` and `sl_N`** of a closed braid. -/
theorem glStateSum_eq (h2 : (2 : K) ≠ 0)
    (hq : ∀ m : ℕ, 0 < m → (s ^ (CartanDatum.typeA n).index) ^ m ≠ 1)
    (h : ∀ c, IsGlHighestWeightModule _ (l c) (glModule (ρ c))) (hR : IsGlBraiding (blockSum ρ) R)
    (hS : IsHighestWeightSum (CartanDatum.typeA n) s ρS col) (hcol : ∀ c, ∃ a, col a = diff (l c))
    {w₀ : List (Fin n)} (hw₀ : (CartanDatum.typeA n).IsLongestWord w₀)
    (w : List (Fin (m - 1) × Bool)) (lab : Fin m → Fin k)
    (hlab : ∀ j, lab (Braid.strandPerm w j) = lab j) :
    glStateSum ρ R w lab =
      ((s ^ Braid.weightedExponent (fun a b => (∑ j, l a j) * ∑ j, l b j) w lab : Kˣ) : K) *
        (colourProj col (fun j => diff (l (lab j))) *
          (powOp (ρS (Uq.K K _ _ (-(CartanDatum.typeA n).twoRho))) *
            wordOp (braiding (CartanDatum.typeA n) s ρS ρS w₀) w)).trace := by
  have hq' : ∀ m : ℕ, m ≠ 0 → (s ^ (CartanDatum.typeA n).index) ^ m ≠ 1 := fun m hm =>
    hq m (Nat.pos_of_ne_zero hm)
  obtain ⟨T, U, hT, hU, hUT, hUT', hTU⟩ := exists_summandIntertwiners h2 hq hS h hcol
  obtain ⟨hexch, hdet⟩ := braiding_exchange_and_isUnit (CartanDatum.typeA n) s ρS hq' hS w₀ hw₀
  obtain ⟨R', hR', hRdet, hrel⟩ := exists_isGlBraiding hq h hT hU hUT hUT' hTU
    (isBraiding_braiding (CartanDatum.typeA n) s hq' ρS col hS w₀ hw₀) hexch hdet
  obtain rfl : R = R' := hR.unique (isHighestGenerated_blockSum h) hR'
  set G : Matrix (Σ c, Fin (d c)) (Σ c, Fin (d c)) K :=
    blockSum ρ (Uq.K K _ (glLattice (n + 1)) fun j => 2 * j + 1 - (n + 1 : ℕ)) with hG
  set G₀ := ρS (Uq.K K _ _ (-(CartanDatum.typeA n).twoRho)) with hG₀
  have hGT : ∀ c, G * T c = T c * G₀ := fun c => by
    rw [hG, ← slRestrict_K_neg_twoRho, ← hT]
  let T' : Matrix (Fin m → Σ c, Fin (d c)) (Fin m → ι) K := slotPow (T ∘ lab)
  let U' : Matrix (Fin m → ι) (Fin m → Σ c, Fin (d c)) K := slotPow (U ∘ lab)
  -- the projection to the states of the labels
  have hproj : T' * U' = Matrix.diagonal fun f => if ∀ j, (f j).1 = lab j then 1 else 0 := by
    have h1 : (fun j => (T ∘ lab) j * (U ∘ lab) j) = fun j =>
        Matrix.diagonal fun a : Σ c, Fin (d c) => if a.1 = lab j then 1 else 0 := funext fun j =>
      (hTU (lab j)).trans (submatrix_one_mul_submatrix_one_eq_diagonal (col := Sigma.fst)
        (mk_injective (lab j)) mem_range_sigmaMk)
    rw [slotPow_mul_slotPow, h1, slotPow_diagonal]
    congr 1
    funext f
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    simp
  have hcolproj : U' * T' = colourProj col fun j => diff (l (lab j)) := by
    rw [slotPow_mul_slotPow, show (fun j => (U ∘ lab) j * (T ∘ lab) j) = fun j =>
      Matrix.diagonal fun a => if col a = diff (l (lab j)) then 1 else 0 from
        funext fun j => hUT (lab j), slotPow_diagonal, colourProj]
    congr 1
    funext f
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    simp [funext_iff]
  have hperm : lab ∘ ⇑(Braid.strandPerm w)⁻¹ = lab := funext fun j => by
    rw [Function.comp_apply, ← hlab, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hGT' : (powOp G : Matrix (Fin m → Σ c, Fin (d c)) (Fin m → Σ c, Fin (d c)) K) * T' =
      T' * (powOp G₀ : Matrix (Fin m → ι) (Fin m → ι) K) := by
    refine (slotPow_mul_slotPow (fun _ => G) (T ∘ lab)).trans
      (Eq.trans ?_ (slotPow_mul_slotPow (T ∘ lab) fun _ => G₀).symm)
    exact congrArg slotPow (funext fun j => hGT (lab j))
  have hword := wordOp_mul_slotPow T hRdet hdet s
    (fun a b => (∑ j, l a j) * ∑ j, l b j) hrel w lab
  rw [hperm] at hword
  change wordOp R w * T' = _ • (T' * _) at hword
  have h1 : glStateSum ρ R w lab = (T' * U' * (powOp G * wordOp R w)).trace := by
    rw [hproj]
    unfold Matrix.trace glStateSum
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, ite_mul, one_mul, zero_mul]
  rw [h1, Matrix.mul_assoc T', Matrix.trace_mul_comm T', Matrix.mul_assoc U', Matrix.mul_assoc,
    hword, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← hcolproj,
    ← Matrix.mul_assoc (powOp G), hGT', Matrix.mul_assoc T', Matrix.mul_assoc U']

/-- The weighted exponent sum of a word whose closure is a framed link. -/
theorem weightedExponent_mul_eq_sum_linkingMatrix {w : List (Fin (m - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {e : Fin k → ReshetikhinTuraev.Component w} (hfc : Braid.IsFramedClosure w L e)
    {lab : Fin m → Fin k} (hlab : ∀ j, e (lab j) = ReshetikhinTuraev.Component.mk w j)
    (g : Fin k → ℤ) :
    Braid.weightedExponent (fun a b => g a * g b) w lab =
      ∑ i, ∑ j, L.toLink.linkingMatrix L.framing i j * g i * g j := by
  set E := Equiv.ofBijective e hfc.bijective with hE
  have h1 : lab = E.symm ∘ ReshetikhinTuraev.Component.mk w := funext fun j => by
    rw [Function.comp_apply, ← hlab j]
    exact (E.symm_apply_apply (lab j)).symm
  rw [h1, LMOV.Cable.weightedExponent_mul_eq_sum g w, ← E.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : L.toLink.linkingMatrix L.framing i j =
    ReshetikhinTuraev.linkingMatrix w (E i) (E j) := hfc.linkingMatrix_apply i j
  rw [E.symm_apply_apply, E.symm_apply_apply, h2]
  ring

open Classical in
/-- The state sum of a framed closure for `gl_N`, through the one for `sl_N`. -/
theorem glStateSum_eq_braidValue (h2 : (2 : K) ≠ 0)
    (hq : ∀ m : ℕ, 0 < m → (s ^ (CartanDatum.typeA n).index) ^ m ≠ 1)
    (h : ∀ c, IsGlHighestWeightModule _ (l c) (glModule (ρ c))) (hR : IsGlBraiding (blockSum ρ) R)
    (hS : IsHighestWeightSum (CartanDatum.typeA n) s ρS col) (hcol : ∀ c, ∃ a, col a = diff (l c))
    {w₀ : List (Fin n)} (hw₀ : (CartanDatum.typeA n).IsLongestWord w₀)
    {w : List (Fin (m - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {e : Fin k → ReshetikhinTuraev.Component w} (hfc : Braid.IsFramedClosure w L e)
    {lab : Fin m → Fin k} (hlab : ∀ j, e (lab j) = ReshetikhinTuraev.Component.mk w j) :
    glStateSum ρ R w lab =
      ((s ^ (∑ i, ∑ j, L.toLink.linkingMatrix L.framing i j * (∑ a, l i a) * ∑ a, l j a) :
        Kˣ) : K) * braidValue (CartanDatum.typeA n) s ρS col
          (braiding (CartanDatum.typeA n) s ρS ρS w₀) w fun c μ =>
            if ∃ i, e i = c ∧ diff (l i) = μ then 1 else 0 := by
  have hq' : ∀ m : ℕ, m ≠ 0 → (s ^ (CartanDatum.typeA n).index) ^ m ≠ 1 := fun m hm =>
    hq m (Nat.pos_of_ne_zero hm)
  obtain ⟨hexch, -⟩ := braiding_exchange_and_isUnit (CartanDatum.typeA n) s ρS hq' hS w₀ hw₀
  have hG : ∀ a b, ρS (Uq.K K _ _ (-(CartanDatum.typeA n).twoRho)) a b ≠ 0 → col a = col b :=
    fun a b h => by_contra fun hab => h (hS.1 _ a b hab)
  set E := Equiv.ofBijective e hfc.bijective
  have hE : ∀ j, E.symm (ReshetikhinTuraev.Component.mk w j) = lab j := fun j => by
    rw [← hlab j]
    exact E.symm_apply_apply (lab j)
  have hω : (fun (c : ReshetikhinTuraev.Component w) (μ : Fin n → ℤ) =>
      if ∃ i, e i = c ∧ diff (l i) = μ then (1 : K) else 0) =
      fun c μ => if diff (l (E.symm c)) = μ then 1 else 0 := by
    funext c μ
    refine if_congr ⟨?_, fun h => ⟨_, E.apply_symm_apply c, h⟩⟩ rfl rfl
    rintro ⟨i, rfl, hi⟩
    rwa [show E.symm (e i) = i from E.symm_apply_apply i]
  rw [glStateSum_eq h2 hq h hR hS hcol hw₀ w lab fun j => hfc.bijective.injective (by
      rw [hlab, hlab, ReshetikhinTuraev.Component.mk_strandPerm]),
    weightedExponent_mul_eq_sum_linkingMatrix hfc hlab fun c => ∑ a, l c a, hω]
  have hv := braidValue_eq_trace_colourProj (CartanDatum.typeA n) s ρS hG hexch w
    fun c => diff (l (E.symm c))
  rw [show (fun c => diff (l (E.symm c))) ∘ ReshetikhinTuraev.Component.mk w =
    fun j => diff (l (lab j)) from funext fun j => by rw [Function.comp_apply, hE]] at hv
  rw [← hv]
  congr!

/-- **The link invariants of `U_q(gl_N)`** are those of `U_q(sl_N)` times the power of `q ^ (1 / N)`
given by the linking matrix. -/
theorem isGlLinkValue_iff (h2 : (2 : K) ≠ 0) (hs : ¬ IsOfFinOrder s)
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {y : K} :
    IsGlLinkValue (s ^ (n + 1)) L l y ↔
      ∃ x, IsLinkValue (CartanDatum.typeA n) s L (fun c => diff (l c)) x ∧
        y = ((s ^ (∑ i, ∑ j, L.toLink.linkingMatrix L.framing i j * (∑ a, l i a) * ∑ a, l j a) :
          Kˣ) : K) * x := by
  have hC := CartanDatum.isFiniteType_typeA n
  have hsi : s ^ (n + 1) = s ^ (CartanDatum.typeA n).index := by
    rw [CartanDatum.index_typeA]
    norm_cast
  have hq' := pow_index_pow_ne_one (CartanDatum.typeA n) s hC hs
  have hq : ∀ m : ℕ, 0 < m → (s ^ (CartanDatum.typeA n).index) ^ m ≠ 1 := fun m hm => hq' m hm.ne'
  rw [hsi]
  constructor
  · rintro ⟨m, w, e, lab, d, ρ, R, hfc, hlab, hρ, hR, rfl⟩
    obtain ⟨N, ρS, col, hS, hcol⟩ := exists_isHighestWeightSum_of_isDominant (CartanDatum.typeA n) s
      hC hq' (fun c => diff (l c)) fun c =>
        (Checks.GlRestriction.exists_linearEquiv_simpleModule h2 hq (hρ c)).1
    obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
    exact ⟨_, ⟨hs, m, w, e, hfc, N, ρS, col, hS, hcol, w₀, hw₀, rfl⟩,
      glStateSum_eq_braidValue h2 hq hρ hR hS hcol hw₀ hfc hlab⟩
  · rintro ⟨x, ⟨-, m, w, e, hfc, N, ρS, col, hS, hcol, w₀, hw₀, rfl⟩, rfl⟩
    have hdom : ∀ c i, 0 ≤ diff (l c) i := fun c i => by
      obtain ⟨a, ha⟩ := hcol c
      have := hS.nonneg hq' a i
      rwa [ha] at this
    choose d ρ hρ using fun c => exists_isGlHighestWeightModule hq (hdom c)
    obtain ⟨T, U, hT, hU, hUT, hUT', hTU⟩ := exists_summandIntertwiners h2 hq hS hρ hcol
    obtain ⟨hexch, hdet⟩ := braiding_exchange_and_isUnit (CartanDatum.typeA n) s ρS hq' hS w₀ hw₀
    obtain ⟨R, hR, -⟩ := exists_isGlBraiding hq hρ hT hU hUT hUT' hTU
      (isBraiding_braiding (CartanDatum.typeA n) s hq' ρS col hS w₀ hw₀) hexch hdet
    have hlab : ∀ j, e ((Equiv.ofBijective e hfc.bijective).symm
        (ReshetikhinTuraev.Component.mk w j)) = ReshetikhinTuraev.Component.mk w j := fun j =>
      (Equiv.ofBijective e hfc.bijective).apply_symm_apply _
    exact ⟨m, w, e, _, d, ρ, R, hfc, hlab, hρ, hR,
      (glStateSum_eq_braidValue h2 hq hρ hR hS hcol hw₀ hfc hlab).symm⟩

/-- **A framed link coloured by simple modules of `U_q(gl_N)` has exactly one value.** -/
theorem existsUnique_isGlLinkValue (h2 : (2 : K) ≠ 0) (hs : ¬ IsOfFinOrder s)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (hl : ∀ c, Antitone (l c)) : ∃! y, IsGlLinkValue (s ^ (n + 1)) L l y := by
  obtain ⟨x, hx, hu⟩ := existsUnique_isLinkValue (CartanDatum.typeA n) s
    (CartanDatum.isFiniteType_typeA n) hs L (fun c => diff (l c)) fun c i =>
      sub_nonneg.2 (hl c (Fin.le_def.2 (Nat.le_succ _)))
  refine ⟨_, (isGlLinkValue_iff h2 hs).2 ⟨x, hx, rfl⟩, fun y hy => ?_⟩
  obtain ⟨x', hx', rfl⟩ := (isGlLinkValue_iff h2 hs).1 hy
  rw [hu x' hx']

end QuantumInvariant
