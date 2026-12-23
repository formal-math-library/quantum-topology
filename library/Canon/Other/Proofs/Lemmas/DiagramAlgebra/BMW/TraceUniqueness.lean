import Canon.Other.Proofs.DiagramAlgebra.BMWTrace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.BMW.Relations

/-!
# The tower of BMW algebras and the uniqueness of its Markov trace

With one more strand the algebra is spanned by the smaller algebra `B`, by `B g B` and by
`B e B`, `g` and `e` being the new crossing and cup-cap. Hence the values of a Markov trace on
`n + 1` strands fix those on `n + 2` strands, and there is at most one Markov trace.
-/

noncomputable section

namespace Canon

universe u

variable {R : Type u} [CommRing R] {p : BMWParameters R}

namespace BMWAlgebra

/-- A property of elements that holds of scalars and generators and is kept by sums and products
holds of the whole algebra. -/
theorem induction_generators {n : ℕ} {P : BMWAlgebra p n → Prop}
    (algebraMap_mem : ∀ r, P (algebraMap R _ r)) (gen : ∀ x, P (of p x))
    (mul : ∀ x y, P x → P y → P (x * y)) (add : ∀ x y, P x → P y → P (x + y))
    (x : BMWAlgebra p n) : P x := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
  induction x using FreeAlgebra.induction R (BMWGenerator n) with
  | grade0 r => simpa using algebraMap_mem r
  | grade1 x => exact gen x
  | mul x y hx hy => simpa using mul _ _ hx hy
  | add x y hx hy => simpa using add _ _ hx hy

theorem incl_gNat {n i : ℕ} (h : i < n - 1) :
    incl p n (gNat p n i : BMWAlgebra p n) = gNat p (n + 1) i := by
  rw [gNat_of_lt h, gNat_of_lt (show i < n + 1 - 1 by omega)]
  simp [incl, g, liftGenerator]

theorem incl_eNat {n i : ℕ} (h : i < n - 1) : incl p n (eNat p n i) = eNat p (n + 1) i := by
  rw [eNat_of_lt h, eNat_of_lt (show i < n + 1 - 1 by omega)]
  simp [incl, e, liftGenerator]

/-- The elements `a` and `a X b`, with `a` and `b` from the algebra on one strand fewer and `X` the
last crossing or cup-cap, span this submodule. -/
def towerSpan (p : BMWParameters R) (N : ℕ) : Submodule R (BMWAlgebra p (N + 1 + 1)) :=
  Submodule.span R
    (Set.range (incl p (N + 1)) ∪
      {x | ∃ a b, x = incl p (N + 1) a * gNat p (N + 1 + 1) N * incl p (N + 1) b} ∪
      {x | ∃ a b, x = incl p (N + 1) a * eNat p (N + 1 + 1) N * incl p (N + 1) b})

variable {N : ℕ}

theorem incl_mem_towerSpan (a : BMWAlgebra p (N + 1)) : incl p (N + 1) a ∈ towerSpan p N :=
  Submodule.subset_span (.inl (.inl ⟨a, rfl⟩))

theorem incl_g_incl_mem_towerSpan (a b : BMWAlgebra p (N + 1)) :
    incl p (N + 1) a * gNat p (N + 1 + 1) N * incl p (N + 1) b ∈ towerSpan p N :=
  Submodule.subset_span (.inl (.inr ⟨a, b, rfl⟩))

theorem incl_e_incl_mem_towerSpan (a b : BMWAlgebra p (N + 1)) :
    incl p (N + 1) a * eNat p (N + 1 + 1) N * incl p (N + 1) b ∈ towerSpan p N :=
  Submodule.subset_span (.inr ⟨a, b, rfl⟩)

theorem incl_mul_mem_towerSpan (c : BMWAlgebra p (N + 1)) {s : BMWAlgebra p (N + 1 + 1)}
    (hs : s ∈ towerSpan p N) : incl p (N + 1) c * s ∈ towerSpan p N := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (⟨a, rfl⟩ | ⟨a, b, rfl⟩) | ⟨a, b, rfl⟩
    · rw [← map_mul]; exact incl_mem_towerSpan _
    · simpa only [map_mul, mul_assoc] using incl_g_incl_mem_towerSpan (c * a) b
    · simpa only [map_mul, mul_assoc] using incl_e_incl_mem_towerSpan (c * a) b
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem mul_incl_mem_towerSpan (c : BMWAlgebra p (N + 1)) {s : BMWAlgebra p (N + 1 + 1)}
    (hs : s ∈ towerSpan p N) : s * incl p (N + 1) c ∈ towerSpan p N := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (⟨a, rfl⟩ | ⟨a, b, rfl⟩) | ⟨a, b, rfl⟩
    · rw [← map_mul]; exact incl_mem_towerSpan _
    · simpa only [map_mul, mul_assoc] using incl_g_incl_mem_towerSpan a (b * c)
    · simpa only [map_mul, mul_assoc] using incl_e_incl_mem_towerSpan a (b * c)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- The new crossing or the new cup-cap. -/
abbrev newGenerator (p : BMWParameters R) (N : ℕ) : Bool → BMWAlgebra p (N + 1 + 1) :=
  fun b => if b then gNat p (N + 1 + 1) N else eNat p (N + 1 + 1) N

theorem incl_newGenerator_incl_mem_towerSpan (a b : BMWAlgebra p (N + 1)) (X : Bool) :
    incl p (N + 1) a * newGenerator p N X * incl p (N + 1) b ∈ towerSpan p N := by
  cases X
  · exact incl_e_incl_mem_towerSpan a b
  · exact incl_g_incl_mem_towerSpan a b

theorem one_mem_towerSpan : (1 : BMWAlgebra p (N + 1 + 1)) ∈ towerSpan p N := by
  simpa using incl_mem_towerSpan (p := p) (N := N) 1

theorem newGenerator_mem_towerSpan (X : Bool) : newGenerator p N X ∈ towerSpan p N := by
  simpa using incl_newGenerator_incl_mem_towerSpan (p := p) (N := N) 1 1 X

theorem newGenerator_mul_mem_towerSpan (X Y : Bool) :
    newGenerator p N X * newGenerator p N Y ∈ towerSpan p N := by
  have hN : N < N + 1 + 1 - 1 := by omega
  have hE : eNat p (N + 1 + 1) N ∈ towerSpan p N := newGenerator_mem_towerSpan false
  have hG : (gNat p (N + 1 + 1) N : BMWAlgebra p _) ∈ towerSpan p N :=
    newGenerator_mem_towerSpan true
  cases X <;> cases Y <;> simp only [newGenerator, Bool.false_eq_true, if_false, if_true]
  · rw [eNat_of_lt hN, e_mul_self]
    exact Submodule.smul_mem _ _ (eNat_of_lt (p := p) hN ▸ hE)
  · rw [eNat_of_lt hN, gNat_of_lt hN, e_mul_g]
    exact Submodule.smul_mem _ _ (eNat_of_lt (p := p) hN ▸ hE)
  · rw [gNat_mul_eNat hN]
    exact Submodule.smul_mem _ _ hE
  · rw [gNat_sq hN]
    exact sub_mem (add_mem (Submodule.smul_mem _ _ hG) (Submodule.smul_mem _ _ hE))
      one_mem_towerSpan

/-- A new generator, one of the generators before it and a new generator. -/
theorem newGenerator_mul_newGenerator_mul_mem_towerSpan {M : ℕ} (X Y Z : Bool) :
    newGenerator p (M + 1) X * incl p (M + 1 + 1) (newGenerator p M Y) * newGenerator p (M + 1) Z ∈
      towerSpan p (M + 1) := by
  have hi : M < M + 1 + 1 + 1 - 1 := by omega
  have hj : M + 1 < M + 1 + 1 + 1 - 1 := by omega
  have h : M + 1 = M + 1 ∨ M + 1 + 1 = M := .inl rfl
  have h' : M + 1 + 1 = M ∨ M + 1 = M + 1 := .inr rfl
  have hg := incl_gNat (p := p) (n := M + 1 + 1) (i := M) (by omega)
  have he := incl_eNat (p := p) (n := M + 1 + 1) (i := M) (by omega)
  have hginv : incl p (M + 1 + 1) (↑(gNat p (M + 1 + 1) M)⁻¹ : BMWAlgebra p _) =
      (↑(gNat p (M + 1 + 1 + 1) M)⁻¹ : BMWAlgebra p _) :=
    (Units.inv_eq_of_mul_eq_one_right (by rw [← hg, ← map_mul, Units.mul_inv, map_one])).symm
  have E₁ := incl_e_incl_mem_towerSpan (p := p) (N := M + 1)
  cases Y <;> cases X <;> cases Z <;>
    simp only [newGenerator, Bool.false_eq_true, if_false, if_true, hg, he]
  · rw [eNat_mul_eNat_mul_eNat h' hj hi]
    exact newGenerator_mem_towerSpan false
  · rw [eNat_mul_eNat_mul_gNat h' hj hi, ← hginv]
    simpa using E₁ 1 (↑(gNat p (M + 1 + 1) M)⁻¹)
  · rw [gNat_mul_eNat_mul_eNat h hi hj, ← hginv]
    simpa using E₁ (↑(gNat p (M + 1 + 1) M)⁻¹) 1
  · rw [gNat_mul_eNat_neighbour h hi hj, mul_assoc, eNat_mul_eNat_mul_gNat h' hj hi, ← hginv,
      ← mul_assoc]
    exact E₁ _ _
  · rw [eNat_mul_gNat_mul_eNat h' hj hi]
    exact Submodule.smul_mem _ _ (newGenerator_mem_towerSpan false)
  · rw [eNat_mul_gNat_mul_gNat h' hj hi, ← he]
    simpa using E₁ 1 (eNat p (M + 1 + 1) M)
  · rw [gNat_mul_gNat_mul_eNat h' hj hi, ← he]
    simpa using E₁ (eNat p (M + 1 + 1) M) 1
  · rw [← gNat_braid rfl hj, ← hg]
    exact incl_g_incl_mem_towerSpan _ _

theorem commute_newGenerator_incl_incl {M : ℕ} (X : Bool) (c : BMWAlgebra p (M + 1)) :
    Commute (newGenerator p (M + 1) X) (incl p (M + 1 + 1) (incl p (M + 1) c)) := by
  induction c using induction_generators with
  | algebraMap_mem r =>
    simp only [AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | mul x y hx hy => simp only [map_mul]; exact hx.mul_right hy
  | add x y hx hy => simp only [map_add]; exact hx.add_right hy
  | gen x =>
    obtain ⟨i, hx⟩ | ⟨i, hx⟩ | ⟨i, hx⟩ : (∃ i, x = .g i) ∨ (∃ i, x = .gInv i) ∨ ∃ i, x = .e i := by
      cases x <;> simp
    all_goals
      subst hx
      have hi : (i : ℕ) < M + 1 - 1 := i.isLt
      have hfar : M + 1 + 2 ≤ (i : ℕ) ∨ (i : ℕ) + 2 ≤ M + 1 := by omega
      have hG : Commute (newGenerator p (M + 1) X)
          (incl p (M + 1 + 1) (incl p (M + 1) (gNat p (M + 1) i : BMWAlgebra p (M + 1)))) := by
        rw [incl_gNat hi, incl_gNat (by omega)]
        cases X <;> simp only [newGenerator, Bool.false_eq_true, if_false, if_true]
        · exact (gNat_commute_eNat hfar.symm).symm
        · exact gNat_commute hfar
      have hE : Commute (newGenerator p (M + 1) X)
          (incl p (M + 1 + 1) (incl p (M + 1) (eNat p (M + 1) i))) := by
        rw [incl_eNat hi, incl_eNat (by omega)]
        cases X <;> simp only [newGenerator, Bool.false_eq_true, if_false, if_true]
        · exact eNat_commute hfar
        · exact gNat_commute_eNat hfar
    · rwa [show of p (.g i) = (gNat p (M + 1) i : BMWAlgebra p (M + 1)) by rw [gNat_fin]; rfl]
    · rw [show of p (.gInv i) = (↑(gNat p (M + 1) i)⁻¹ : BMWAlgebra p (M + 1)) by
        rw [gNat_fin]; rfl, gInv_eq hi]
      simp only [map_sub, map_smul, map_add, map_one]
      exact (((Commute.one_right _).add_right hE).smul_right p.z).sub_right hG
    · rwa [show of p (.e i) = eNat p (M + 1) i by rw [eNat_of_lt hi]; rfl]

/-- On one strand the algebra consists of the scalars. -/
theorem exists_eq_algebraMap (a : BMWAlgebra p (0 + 1)) : ∃ r, a = algebraMap R _ r := by
  refine induction_generators (P := fun a => ∃ r, a = algebraMap R _ r) (fun r => ⟨r, rfl⟩)
    (fun x => ?_) ?_ ?_ a
  · cases x <;> rename_i i <;> exact absurd i.isLt (by omega)
  · rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r * s, (map_mul _ _ _).symm⟩
  · rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, (map_add _ _ _).symm⟩

/-- With one more strand the algebra is spanned by `B`, `B g B` and `B e B`. -/
theorem mem_towerSpan : ∀ (N : ℕ) (x : BMWAlgebra p (N + 1 + 1)), x ∈ towerSpan p N
  | N, x => by
    have key : ∀ (X Y : Bool) (a : BMWAlgebra p (N + 1)),
        newGenerator p N X * incl p (N + 1) a * newGenerator p N Y ∈ towerSpan p N := by
      intro X Y a
      cases N with
      | zero =>
        obtain ⟨r, rfl⟩ := exists_eq_algebraMap a
        rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc]
        exact Submodule.smul_mem _ r (newGenerator_mul_mem_towerSpan X Y)
      | succ M =>
        have hc := fun c => commute_newGenerator_incl_incl (p := p) (M := M) X c
        have hc' := fun c => commute_newGenerator_incl_incl (p := p) (M := M) Y c
        induction mem_towerSpan M a using Submodule.span_induction with
        | mem x hx =>
          rcases hx with (⟨c, rfl⟩ | ⟨c, d, rfl⟩) | ⟨c, d, rfl⟩
          · rw [mul_assoc, (hc' c).symm.eq, ← mul_assoc]
            exact mul_incl_mem_towerSpan _ (newGenerator_mul_mem_towerSpan X Y)
          · have := mul_incl_mem_towerSpan (incl p (M + 1) d) (incl_mul_mem_towerSpan
              (incl p (M + 1) c) (newGenerator_mul_newGenerator_mul_mem_towerSpan
                  (p := p) X true Y))
            simp only [map_mul, mul_assoc]
            rw [(hc c).left_comm, ← (hc' d).eq]
            simpa only [newGenerator, if_true, mul_assoc] using this
          · have := mul_incl_mem_towerSpan (incl p (M + 1) d) (incl_mul_mem_towerSpan
              (incl p (M + 1) c) (newGenerator_mul_newGenerator_mul_mem_towerSpan
                  (p := p) X false Y))
            simp only [map_mul, mul_assoc]
            rw [(hc c).left_comm, ← (hc' d).eq]
            simpa only [newGenerator, Bool.false_eq_true, if_false, mul_assoc] using this
        | zero => simp
        | add x y _ _ hx hy => rw [map_add, mul_add, add_mul]; exact add_mem hx hy
        | smul r x _ hx =>
          rw [map_smul, mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ r hx
    have newMul : ∀ (X : Bool), ∀ s ∈ towerSpan p N, newGenerator p N X * s ∈ towerSpan p N := by
      intro X s hs
      induction hs using Submodule.span_induction with
      | mem x hx =>
        rcases hx with (⟨a, rfl⟩ | ⟨a, b, rfl⟩) | ⟨a, b, rfl⟩
        · simpa using mul_incl_mem_towerSpan a (newGenerator_mem_towerSpan (p := p) (N := N) X)
        · simpa only [newGenerator, if_true, mul_assoc] using
            mul_incl_mem_towerSpan b (key X true a)
        · simpa only [newGenerator, Bool.false_eq_true, if_false, mul_assoc] using
            mul_incl_mem_towerSpan b (key X false a)
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
    suffices h : ∀ s ∈ towerSpan p N, x * s ∈ towerSpan p N by simpa using h 1 one_mem_towerSpan
    induction x using induction_generators with
    | algebraMap_mem r =>
      intro s hs
      rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hs
    | mul x y hx hy => intro s hs; rw [mul_assoc]; exact hx _ (hy s hs)
    | add x y hx hy => intro s hs; rw [add_mul]; exact add_mem (hx s hs) (hy s hs)
    | gen x =>
      have hG : ∀ i < N + 1, ∀ s ∈ towerSpan p N,
          (gNat p (N + 1 + 1) i : BMWAlgebra p _) * s ∈ towerSpan p N ∧
            eNat p (N + 1 + 1) i * s ∈ towerSpan p N := fun i hi s hs => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [← incl_gNat (by omega), ← incl_eNat (by omega)]
          exact ⟨incl_mul_mem_towerSpan _ hs, incl_mul_mem_towerSpan _ hs⟩
        · exact ⟨newMul true s hs, newMul false s hs⟩
      intro s hs
      cases x with
      | g i =>
        rw [show of p (.g i) = (gNat p (N + 1 + 1) i : BMWAlgebra p (N + 1 + 1)) by
          rw [gNat_fin]; rfl]
        exact (hG i i.isLt s hs).1
      | gInv i =>
        rw [show of p (.gInv i) = (↑(gNat p (N + 1 + 1) i)⁻¹ : BMWAlgebra p (N + 1 + 1)) by
          rw [gNat_fin]; rfl, gInv_eq i.isLt, sub_mul, smul_mul_assoc, add_mul, one_mul]
        exact sub_mem (Submodule.smul_mem _ _ (add_mem hs (hG i i.isLt s hs).2))
          (hG i i.isLt s hs).1
      | e i =>
        rw [show of p (.e i) = eNat p (N + 1 + 1) i by rw [eNat_of_lt i.isLt]; rfl]
        exact (hG i i.isLt s hs).2

end BMWAlgebra

open BMWAlgebra in
/-- The rule for a new cup-cap makes the loop value invertible. -/
theorem IsBMWMarkovTrace.isUnit_delta {tr : ∀ n, BMWAlgebra p (n + 1) →ₗ[R] R}
    (h : IsBMWMarkovTrace p tr) : IsUnit p.δ :=
  IsUnit.of_mul_eq_one _ ((h.mul_e 0 1).trans h.one)

open BMWAlgebra in
/-- A tower of BMW algebras has at most one Markov trace. -/
theorem IsBMWMarkovTrace.unique {tr tr' : ∀ n, BMWAlgebra p (n + 1) →ₗ[R] R}
    (h : IsBMWMarkovTrace p tr) (h' : IsBMWMarkovTrace p tr') : tr = tr' := by
  funext n
  induction n with
  | zero =>
    refine LinearMap.ext fun x => ?_
    obtain ⟨r, rfl⟩ := exists_eq_algebraMap x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h.one, h'.one]
  | succ n ih =>
    refine LinearMap.ext_on (Submodule.eq_top_iff'.2 (mem_towerSpan (p := p) n)) ?_
    rintro x ((⟨a, rfl⟩ | ⟨a, b, rfl⟩) | ⟨a, b, rfl⟩)
    · rw [h.incl, h'.incl, ih]
    · refine h.isUnit_delta.mul_left_cancel ?_
      rw [h.mul_comm, h'.mul_comm, ← mul_assoc, ← map_mul,
        gNat_of_lt (show n < n + 1 + 1 - 1 by omega), h.mul_g, h'.mul_g, ih]
    · refine h.isUnit_delta.mul_left_cancel ?_
      rw [h.mul_comm, h'.mul_comm, ← mul_assoc, ← map_mul,
        eNat_of_lt (show n < n + 1 + 1 - 1 by omega), h.mul_e, h'.mul_e, ih]

end Canon
