/-
The dual of a simple object of the Verlinde category is the object of the complement.
-/
import Canon.Lemmas.KazhdanWenzl.PieriTransfer
import Canon.Lemmas.TensorCat.DualStep
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.Lemmas.VerlindeSL.StepMonodromy

/-!
# Duals in the Verlinde category are complements

Let `q ^ 2` have order `l > n ≥ 2`, let the Verlinde category be ribbon with braiding
`γ (t - (1 + t) e)` of the vector object with itself and twist `γ q ^ (n + 1)` on it, where
`(γ q) ^ n q = 1`.  The dual of the object of an alcove diagram `μ` is the object of a diagram
`κ` whose `i`-th row and the `(n - 1 - i)`-th row of `μ` add up to one length for all `i < n`.

Along a step `μ → ν` the dual of `ν` is a diagram with a step to the dual of `μ`.  The twists of
duals agree, so the double braiding on this step is determined by that on `μ → ν`; this fixes the
content of the new cell modulo `l`, hence its row.

## Main results

* `KazhdanWenzl.Alc.row_eq_of_dvd`: the content modulo `l` fixes the row.
* `VerlindeSL.Ver.exists_complement_dual`: the dual is the object of a complement.
-/

universe v u

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl YoungDiagram

namespace KazhdanWenzl.Alc

variable {n l m : ℕ}

/-- A step of alcove diagrams makes one of the first `n` rows longer by one, and its content is
the former length of this row minus its index. -/
theorem exists_row_of_edge {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : edge n l m μ ν) :
    ∃ r < n, (∀ i, ν.1.1.rowLen i = if i = r then μ.1.1.rowLen i + 1 else μ.1.1.rowLen i) ∧
      VerlindeSL.addedContent n μ ν = (μ.1.1.rowLen r : ℤ) - r := by
  have hx := isAddable_of_cells_eq_insert (newCell_notMem (covBy_of_edge h))
    (cells_eq_insert_newCell (covBy_of_edge h))
  refine ⟨(newCell (covBy_of_edge h)).1, ν.isAlcove.fst_lt (newCell_mem (covBy_of_edge h)),
    rowLen_of_cells_eq_insert hx (cells_eq_insert_newCell (covBy_of_edge h)), ?_⟩
  rw [VerlindeSL.addedContent_eq h, hx.snd_eq]

/-- Two rows of an alcove diagram whose numbers `μ_i - i` are congruent modulo `l` are equal. -/
theorem row_eq_of_dvd (hnl : n ≤ l) (μ : Alc n l m) {r s : ℕ} (hr : r < n) (hs : s < n)
    (h : (l : ℤ) ∣ ((μ.1.1.rowLen r : ℤ) - r) - ((μ.1.1.rowLen s : ℤ) - s)) : r = s := by
  refine μ.isAlcove.eq_of_beta_cast_eq hr hs ?_
  rw [← Int.cast_natCast, ← Int.cast_natCast (beta n μ.1.1 s),
    ZMod.intCast_eq_intCast_iff_dvd_sub, show n + (l - n) = l by omega, ← dvd_neg]
  have e : ((μ.1.1.rowLen r : ℤ) - r) - ((μ.1.1.rowLen s : ℤ) - s) =
      -((beta n μ.1.1 s : ℤ) - beta n μ.1.1 r) := by
    unfold beta
    omega
  rwa [e] at h

/-- If the rows of `κ` are complementary to those of `μ`, so are those of a diagram with the same
differences of successive rows. -/
theorem add_rowLen_eq_of_rowDiff_eq {j j' : ℕ} {μ : Alc n l m} {κ : Alc n l j} {κ' : Alc n l j'}
    (hd : κ.rowDiff = κ'.rowDiff) {L : ℕ}
    (hκ : ∀ i < n, κ.1.1.rowLen i + μ.1.1.rowLen (n - 1 - i) = L) :
    ∀ i < n, κ'.1.1.rowLen i + μ.1.1.rowLen (n - 1 - i) =
      κ'.1.1.rowLen 0 + μ.1.1.rowLen (n - 1) := by
  have key : ∀ i < n, κ'.1.1.rowLen i + κ.1.1.rowLen 0 =
      κ.1.1.rowLen i + κ'.1.1.rowLen 0 := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : κ.1.1.rowLen i - κ.1.1.rowLen (i + 1) =
          κ'.1.1.rowLen i - κ'.1.1.rowLen (i + 1) := congrFun hd ⟨i, by omega⟩
      have h3 := κ.1.1.rowLen_anti i (i + 1) (Nat.le_succ i)
      have h4 := κ'.1.1.rowLen_anti i (i + 1) (Nat.le_succ i)
      omega
  intro i hi
  have h1 := key i hi
  have h2 := hκ i hi
  have h3 := hκ 0 (by omega)
  rw [Nat.sub_zero] at h3
  omega

/-- Complementary diagrams have `n L` cells together. -/
theorem add_eq_of_add_rowLen_eq {j : ℕ} {μ : Alc n l m} {κ : Alc n l j} {L : ℕ}
    (hκ : ∀ i < n, κ.1.1.rowLen i + μ.1.1.rowLen (n - 1 - i) = L) : j + m = n * L := by
  have h := Finset.sum_congr rfl fun i (hi : i ∈ Finset.range n) => hκ i (Finset.mem_range.1 hi)
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun i => μ.1.1.rowLen i) n,
    sum_rowLen κ.1.2.2, sum_rowLen μ.1.2.2, Finset.sum_const, Finset.card_range, smul_eq_mul,
    κ.1.2.1, μ.1.2.1] at h
  exact h

end KazhdanWenzl.Alc

namespace VerlindeSL

/-- The scalars of a step and of the dual step determine the content of the latter modulo the
order of `q ^ 2`. -/
theorem dvd_of_scalar_mul_eq_one {q : ℂˣ} {n l : ℕ} (hl : orderOf (q ^ 2) = l) {γ : ℂ}
    (hγ : (γ * q) ^ n * q = 1) {m j L : ℕ} {c c' : ℤ} (hL : j + 1 + m = n * L)
    (h : γ ^ (2 * m) * ((q : ℂ) ^ 2) ^ ((m : ℤ) + c) *
      (γ ^ (2 * j) * ((q : ℂ) ^ 2) ^ ((j : ℤ) + c')) * (γ * q * (q : ℂ) ^ n) ^ 2 = 1) :
    (l : ℤ) ∣ c + c' + n - L := by
  rw [← hl, orderOf_dvd_iff_zpow_eq_one]
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_one]
  set t : ℂ := (q : ℂ) ^ 2 with htdef
  have ht : t ≠ 0 := pow_ne_zero 2 q.ne_zero
  have hγn : (γ ^ (2 * n)) * t ^ ((n : ℤ) + 1) = 1 := by
    rw [zpow_add_one₀ ht, zpow_natCast]
    calc γ ^ (2 * n) * (t ^ n * t) = ((γ * q) ^ n * q) ^ 2 := by rw [htdef]; ring
      _ = 1 := by rw [hγ, one_pow]
  have e1 : (γ * q * (q : ℂ) ^ n) ^ 2 = γ ^ 2 * (t * t ^ n) := by rw [htdef]; ring
  rw [e1, zpow_add₀ ht, zpow_add₀ ht, zpow_natCast, zpow_natCast] at h
  have h' : γ ^ (2 * n * L) * (t ^ (m + j + 1 + n) * (t ^ c * t ^ c')) = 1 := by
    rw [← h, show 2 * n * L = 2 * m + 2 * j + 2 by rw [mul_assoc, ← hL]; omega]
    ring
  have hL' : (γ ^ (2 * n)) ^ L * (t ^ ((n : ℤ) + 1)) ^ L = 1 := by
    rw [← mul_pow, hγn, one_pow]
  have e2 : ((m + j + 1 + n : ℕ) : ℤ) = (n : ℤ) * L + n := by
    have := congrArg (Nat.cast (R := ℤ)) hL
    push_cast at this ⊢
    omega
  rw [pow_mul, ← zpow_natCast t, e2, ← zpow_add₀ ht, ← zpow_add₀ ht] at h'
  rw [← zpow_natCast (t ^ _) L, ← zpow_mul] at hL'
  have e3 : (γ ^ (2 * n)) ^ L ≠ 0 := left_ne_zero_of_mul_eq_one h'
  have h2 : t ^ ((n : ℤ) * L + n + (c + c')) = t ^ (((n : ℤ) + 1) * L) :=
    mul_left_cancel₀ e3 (h'.trans hL'.symm)
  rw [show c + c' + (n : ℤ) - L = (n : ℤ) * L + n + (c + c') - ((n : ℤ) + 1) * L by ring,
    zpow_sub₀ ht, h2, div_self (zpow_ne_zero _ ht)]

variable {q : ℂˣ} {n l : ℕ} [BraidedCategory (Ver q n).1] [RightRigidCategory (Ver q n).1]
  {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}

/-- **The dual of the object of a diagram is the object of a complementary diagram.** -/
theorem Ver.exists_complement_dual (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl))
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (γ : ℂ) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
      γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
        (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n))
    (hγ : (γ * q) ^ n * q = 1) {θ : 𝟭 (Ver q n).1 ≅ 𝟭 (Ver q n).1}
    (hθ : TensorCat.IsRibbon θ)
    (hθX : θ.hom.app (Ver.vectorObj q n) = (γ * q * (q : ℂ) ^ n) • 𝟙 (Ver.vectorObj q n)) :
    ∀ (m : ℕ) (μ : Alc n l m), ∃ (j : ℕ) (κ : Alc n l j) (L : ℕ),
      (∀ i < n, κ.1.1.rowLen i + μ.1.1.rowLen (n - 1 - i) = L) ∧
        Nonempty ((P.T m μ)ᘁ ≅ P.T j κ) := by
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
  have := TensorCat.IsLocallyFinite.hasKernels ℂ (Ver q n).1
  intro m
  induction m with
  | zero =>
    intro μ
    have hμ : μ.1.1 = ⊥ := eq_bot_of_card_eq_zero μ.1.2.1
    have h0 : ∀ i, μ.1.1.rowLen i = 0 := fun i => by
      rw [hμ]
      by_contra h
      exact notMem_bot _ (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
    refine ⟨0, μ, 0, fun i _ => by rw [h0, h0], ?_⟩
    have u : P.T 0 μ ≅ 𝟙_ (Ver q n).1 :=
      eqToIso (congrArg (P.T 0) (P.root_unique μ)) ≪≫ P.unitIso
    exact ⟨rightDualIso inferInstance (exactPairingCongrLeft u) ≪≫ u.symm⟩
  | succ m ih =>
    intro ν
    obtain ⟨⟨⟨μ, h⟩, -⟩⟩ := Alc.nonempty_pieriPath (n := n) (l := l) hn hnl (m + 1) ν
    obtain ⟨r, hr, hrow, hc⟩ := Alc.exists_row_of_edge h
    obtain ⟨j'', κ'', L'', hκ'', ⟨eμ⟩⟩ := ih μ
    have hsimple : ∀ (i : ℕ) (η : Alc n l i), Simple (P.T i η) := P.simple_T
    -- the morphism of the step and a morphism between the duals
    have hf : P.projR μ ν ≠ 0 := fun h0 => P.ne_zero (m + 1) ν (by
      rw [← P.inclR_projR μ ν h, h0, Limits.comp_zero])
    obtain ⟨g, hg⟩ := TensorCat.exists_ne_zero_dual_step (P.projR μ ν) hf
    have := hsimple (m + 1) ν
    have : Simple ((P.T (m + 1) ν)ᘁ) :=
      TensorCat.IsMultitensor.simple_of_exactPairing ℂ (P.T (m + 1) ν) _
    obtain ⟨j, κ, ⟨e⟩⟩ := hP.exhaust _ this
    let g₁ : P.T j κ ⊗ Ver.vectorObj q n ⟶ (P.T m μ)ᘁ := e.inv ▷ _ ≫ g
    have hg₁ : g₁ ≠ 0 := fun h0 => hg (by
      rw [← cancel_epi (e.inv ▷ Ver.vectorObj q n)]
      exact h0.trans Limits.comp_zero.symm)
    obtain ⟨κ', hκ'⟩ : ∃ κ', P.inclR κ κ' ≫ g₁ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hg₁ ?_
      rw [← Category.id_comp g₁, ← P.sum_projR_inclR κ, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hcon, Limits.comp_zero]
    have hedge : Alc.edge n l j κ κ' := by
      by_contra hne
      exact hκ' (by rw [P.inclR_eq_zero κ κ' hne, Limits.zero_comp])
    obtain ⟨r', hr', hrow', hc'⟩ := Alc.exists_row_of_edge hedge
    let g₂ : (P.T (m + 1) ν)ᘁ ⊗ Ver.vectorObj q n ⟶ (P.T m μ)ᘁ :=
      e.hom ▷ _ ≫ P.projR κ κ' ≫ P.inclR κ κ' ≫ g₁
    have hg₂ : g₂ ≠ 0 := fun h0 => hκ' (by
      have h1 := congrArg (fun z => P.inclR κ κ' ≫ e.inv ▷ Ver.vectorObj q n ≫ z) h0
      simp only [g₂, Limits.comp_zero, inv_hom_whiskerRight_assoc] at h1
      rwa [reassoc_of% P.inclR_projR κ κ' hedge] at h1)
    -- the object of `κ'` is the dual of that of `μ`
    have := hsimple (j + 1) κ'
    have := hsimple j'' κ''
    have hne : P.inclR κ κ' ≫ g₁ ≫ eμ.hom ≠ 0 := fun h0 => hκ' (by
      rw [← cancel_mono eμ.hom, Limits.zero_comp, Category.assoc]
      exact h0)
    have := isIso_of_hom_simple hne
    have hd := Ver.rowDiff_eq_of_iso hn hl hnl hP hidem (asIso (P.inclR κ κ' ≫ g₁ ≫ eμ.hom)).symm
    have hcomp := Alc.add_rowLen_eq_of_rowDiff_eq hd hκ''
    set L := κ'.1.1.rowLen 0 + μ.1.1.rowLen (n - 1)
    -- the scalars
    have hM := Ver.doubleBraiding_comp_projR hn hl hnl hidem γ hβ h
    have hM' := Ver.doubleBraiding_comp_projR hn hl hnl hidem γ hβ hedge
    set a' : ℂ := γ ^ (2 * j) * ((q : ℂ) ^ 2) ^ ((j : ℤ) + addedContent n κ κ')
    have hM₂ : (β_ ((P.T (m + 1) ν)ᘁ) (Ver.vectorObj q n)).hom ≫
        (β_ (Ver.vectorObj q n) ((P.T (m + 1) ν)ᘁ)).hom ≫ g₂ = a' • g₂ := by
      simp only [g₂]
      rw [← BraidedCategory.braiding_naturality_right_assoc,
        ← BraidedCategory.braiding_naturality_left_assoc]
      have h1 := congrArg (fun z => e.hom ▷ Ver.vectorObj q n ≫ z ≫ P.inclR κ κ' ≫ g₁) hM'
      simpa only [Category.assoc, Linear.comp_smul, Linear.smul_comp] using h1
    obtain ⟨α, hα⟩ := P.scalar m μ (θ.hom.app (P.T m μ))
    obtain ⟨b, hb⟩ := P.scalar (m + 1) ν (θ.hom.app (P.T (m + 1) ν))
    have hprod := TensorCat.mul_mul_sq_twist_eq_one hθ hα hb hθX hf hM hg₂ hM₂
    have hL := Alc.add_eq_of_add_rowLen_eq hcomp
    have hdvd := dvd_of_scalar_mul_eq_one hl hγ hL hprod
    rw [hc, hc'] at hdvd
    -- the rows agree
    have hs : n - 1 - r' < n := by omega
    have e1 := hcomp r' hr'
    rw [hrow', if_pos rfl] at e1
    have heq : r = n - 1 - r' := by
      refine μ.row_eq_of_dvd hnl.le hr hs ?_
      convert hdvd using 1
      omega
    refine ⟨j, κ, L, fun i hi => ?_, ⟨e⟩⟩
    have e2 := hcomp i hi
    rw [hrow' i] at e2
    rw [hrow (n - 1 - i)]
    by_cases hir : i = r'
    · subst hir
      rw [if_pos rfl] at e2
      rw [if_pos heq.symm]
      omega
    · rw [if_neg hir] at e2
      rw [if_neg (by omega)]
      omega

end VerlindeSL
