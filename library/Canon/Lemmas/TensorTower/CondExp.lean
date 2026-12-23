import Canon.Lemmas.TensorTower.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Conditional expectations of the infinite tensor power

The trace-preserving conditional expectation of `TensorTower n` onto the local algebra of a
finite set `S` of sites: the normalised partial trace over all other sites.
-/

namespace TensorTower

variable {n : ℕ} {R S S' T T' : Finset ℕ}

/-- The average of a function over the configurations on `T`. -/
noncomputable def avg (T : Finset ℕ) (F : Config n T → ℂ) : ℂ :=
  (∑ c, F c) / Fintype.card (Config n T)

/-- The average of the zero function is zero. -/
theorem avg_zero : avg T (fun _ : Config n T => (0 : ℂ)) = 0 := by
  simp [avg]

/-- The average is additive. -/
theorem avg_add (F G : Config n T → ℂ) : avg T (fun c => F c + G c) = avg T F + avg T G := by
  simp [avg, Finset.sum_add_distrib, add_div]

/-- The average is homogeneous. -/
theorem avg_smul (a : ℂ) (F : Config n T → ℂ) : avg T (fun c => a * F c) = a * avg T F := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

/-- A function of the restriction to a smaller set of sites has the same average. -/
theorem avg_res [NeZero n] (h : T ⊆ T') (G : Config n T → ℂ) :
    avg T' (fun c => G (res h c)) = avg T G := by
  unfold avg
  rw [sum_config h, card_config h]
  simp only [res_join, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Nat.cast_mul]
  have h1 := card_config_ne_zero (n := n) T
  have h2 := card_config_ne_zero (n := n) (T' \ T)
  field_simp

/-- Overwriting a joined configuration on `T` replaces its first part. -/
theorem glue_join (h : T ⊆ T') (s s₀ : Config n T) (u : Config n (T' \ T)) :
    glue T s (join h s₀ u) = join h s u := by
  refine (splitEquiv h).injective (Prod.ext ?_ ?_)
  · show res h (glue T s (join h s₀ u)) = res h (join h s u)
    rw [res_glue, res_join]
  · show res Finset.sdiff_subset (glue T s (join h s₀ u)) = res Finset.sdiff_subset (join h s u)
    rw [res_sdiff_join]
    funext m
    have hm : m.1 ∉ T := (Finset.mem_sdiff.1 m.2).2
    have := congrFun (res_sdiff_join h s₀ u) m
    simpa [res, glue, hm] using this

/-- The average over backgrounds of a function of the overwritten configuration is a normalised
sum over the configurations on the other sites. -/
theorem avg_glue [NeZero n] (h : T ⊆ T') (s : Config n T) (H : Config n T' → ℂ) :
    avg T' (fun c => H (glue T s c)) =
      (∑ u, H (join h s u)) / Fintype.card (Config n (T' \ T)) := by
  unfold avg
  rw [sum_config h, card_config h]
  simp only [glue_join, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.cast_mul]
  have h1 := card_config_ne_zero (n := n) T
  have h2 := card_config_ne_zero (n := n) (T' \ T)
  field_simp

/-- The normalised partial trace of a matrix on `T` over the sites outside `R`, as a matrix on
`R`. It is meant for `R ⊆ T`. -/
noncomputable def ptr (R : Finset ℕ) (x : Loc n T) : Loc n R :=
  fun s t => avg T (fun c => x (glue R s c) (glue R t c))

/-- The entries of the partial trace. -/
theorem ptr_apply (R : Finset ℕ) (x : Loc n T) (s t : Config n R) :
    ptr R x s t = avg T (fun c => x (glue R s c) (glue R t c)) := rfl

/-- The partial trace is additive. -/
theorem ptr_add (R : Finset ℕ) (x y : Loc n T) : ptr R (x + y) = ptr R x + ptr R y := by
  funext s t
  simp only [ptr_apply, Matrix.add_apply, avg_add]

/-- The partial trace is homogeneous. -/
theorem ptr_smul (R : Finset ℕ) (a : ℂ) (x : Loc n T) : ptr R (a • x) = a • ptr R x := by
  funext s t
  simp only [ptr_apply, Matrix.smul_apply, smul_eq_mul, avg_smul]

/-- The partial trace of `x ⊗ 1` over sites that include all the added ones is that of `x`. -/
theorem ptr_inclFun_of_subset [NeZero n] (hS : S ⊆ T) (h : T ⊆ T') (x : Loc n T) :
    ptr S (inclFun h x) = ptr S x := by
  funext s t
  rw [ptr_apply, ptr_apply, ← avg_res h]
  congr 1
  funext c
  have hag : AgreeOff T (glue S s c) (glue S t c) := by
    intro m hm
    have hmS : m.1 ∉ S := fun hmS => hm (hS hmS)
    simp [glue, hmS]
  rw [inclFun_apply, if_pos hag]
  rfl

/-- The restriction to `T` of a configuration overwritten on `R` is the restriction overwritten
on `R ∩ T`. -/
theorem res_glue_inter (h : T ⊆ T') (s : Config n R) (c : Config n T') :
    res h (glue R s c) =
      glue (R ∩ T) (res (Finset.inter_subset_left : R ∩ T ⊆ R) s) (res h c) := by
  funext m
  by_cases hmR : m.1 ∈ R
  · have hmRT : m.1 ∈ R ∩ T := Finset.mem_inter.2 ⟨hmR, m.2⟩
    simp [res, glue, hmR, hmRT]
  · have hmRT : m.1 ∉ R ∩ T := fun hmem => hmR (Finset.mem_inter.1 hmem).1
    simp [res, glue, hmR, hmRT]

/-- Two configurations on `R`, used to overwrite one background on `T'`, give results that agree
outside `T` exactly when they agree outside `R ∩ T`. -/
theorem agreeOff_glue_glue (hR : R ⊆ T') (s t : Config n R) (c : Config n T') :
    AgreeOff T (glue R s c) (glue R t c) ↔ AgreeOff (R ∩ T) s t := by
  constructor
  · intro hag m hm
    have hmT : m.1 ∉ T := fun hmT => hm (Finset.mem_inter.2 ⟨m.2, hmT⟩)
    have := hag ⟨m.1, hR m.2⟩ hmT
    simpa [glue, m.2] using this
  · intro hag m hm
    by_cases hmR : m.1 ∈ R
    · have := hag ⟨m.1, hmR⟩ (fun hmem => hm (Finset.mem_inter.1 hmem).2)
      simpa [glue, hmR] using this
    · simp [glue, hmR]

/-- Partial traces and inclusions commute: the partial trace onto `R` of `x ⊗ 1`, for `x` on `T`,
is the partial trace of `x` onto `R ∩ T`, tensored with the identity on the rest of `R`. -/
theorem ptr_inclFun [NeZero n] (h : T ⊆ T') (hR : R ⊆ T') (x : Loc n T) :
    ptr R (inclFun h x) =
      inclFun (Finset.inter_subset_left : R ∩ T ⊆ R) (ptr (R ∩ T) x) := by
  funext s t
  rw [ptr_apply, inclFun_apply]
  by_cases hag : AgreeOff (R ∩ T) s t
  · rw [if_pos hag, ptr_apply, ← avg_res h]
    congr 1
    funext c
    rw [inclFun_apply, if_pos ((agreeOff_glue_glue hR s t c).2 hag), res_glue_inter,
      res_glue_inter]
  · rw [if_neg hag]
    have h0 : (fun c => inclFun h x (glue R s c) (glue R t c)) = fun _ => (0 : ℂ) := by
      funext c
      rw [inclFun_apply, if_neg (fun h' => hag ((agreeOff_glue_glue hR s t c).1 h'))]
    rw [h0, avg_zero]

/-- The partial trace in the form of a normalised sum over the configurations on the sites that
are traced out. -/
theorem ptr_eq_sum_join [NeZero n] (h : S ⊆ T) (x : Loc n T) (s t : Config n S) :
    ptr S x s t = (∑ u, x (join h s u) (join h t u)) / Fintype.card (Config n (T \ S)) := by
  rw [ptr_apply]
  have key := avg_glue h s (fun p => x p (glue S t p))
  have e1 : (fun c => x (glue S s c) (glue S t c)) =
      fun c => (fun p => x p (glue S t p)) (glue S s c) := by
    funext c
    congr 1
    funext m
    by_cases hm : m.1 ∈ S <;> simp [glue, hm]
  rw [e1, key]
  simp only [glue_join]

/-- The partial trace preserves the normalised trace against matrices on the smaller set of
sites. -/
theorem locTr_ptr_mul [NeZero n] (h : S ⊆ T) (x : Loc n T) (y : Loc n S) :
    locTr S (ptr S x * y) = locTr T (x * inclFun h y) := by
  unfold locTr Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [sum_config h]
  simp only [sum_config h (fun q => x _ q * inclFun h y q _), inclFun_join]
  simp only [ptr_eq_sum_join h, card_config h]
  have hR : ∀ s u t, ∑ v, x (join h s u) (join h t v) * (if v = u then y t s else 0) =
      x (join h s u) (join h t u) * y t s := by
    intro s u t
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hL : ∀ s t, (∑ u, x (join h s u) (join h t u)) /
      (Fintype.card (Config n (T \ S)) : ℂ) * y t s =
      (∑ u, x (join h s u) (join h t u) * y t s) / (Fintype.card (Config n (T \ S)) : ℂ) := by
    intro s t
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  simp only [hR, hL, ← Finset.sum_div]
  rw [Nat.cast_mul, div_div, mul_comm (Fintype.card (Config n (T \ S)) : ℂ)]
  congr 1
  exact Finset.sum_congr rfl (fun s _ => Finset.sum_comm)

variable [NeZero n]

/-- The conditional expectation of the infinite tensor power onto the local algebra of the
sites `S`: a local operator on `T` is sent to its normalised partial trace over the sites of `T`
outside `S`. -/
noncomputable def cond (S : Finset ℕ) : TensorTower n →ₗ[ℂ] TensorTower n where
  toFun := DirectLimit.lift (fun _ _ (h : _ ≤ _) => incl (n := n) h)
    (fun T x => of S (ptr S (inclFun (Finset.subset_union_left : T ⊆ T ∪ S) x)))
    (fun T T' h x => by
      have hU : T ∪ S ⊆ T' ∪ S := Finset.union_subset_union_left h
      have e1 : inclFun (Finset.subset_union_left : T' ⊆ T' ∪ S) (incl h x) =
          inclFun hU (inclFun (Finset.subset_union_left : T ⊆ T ∪ S) x) := by
        rw [incl_apply, inclFun_inclFun, inclFun_inclFun]
      rw [e1, ptr_inclFun_of_subset Finset.subset_union_right hU])
  map_add' x y := by
    obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
    rw [← map_add]
    show of S (ptr S (inclFun _ (x + y))) = of S (ptr S (inclFun _ x)) + of S (ptr S (inclFun _ y))
    rw [inclFun_add, ptr_add, map_add]
  map_smul' a x := by
    obtain ⟨T, x, rfl⟩ := exists_of x
    rw [← map_smul]
    show of S (ptr S (inclFun _ (a • x))) = a • of S (ptr S (inclFun _ x))
    rw [inclFun_smul, ptr_smul, map_smul]

/-- The conditional expectation of a local operator, computed on any set of sites containing
`S`. -/
theorem cond_of (hS : S ⊆ T) (x : Loc n T) : cond S (of T x) = of S (ptr S x) := by
  show of S (ptr S (inclFun _ x)) = of S (ptr S x)
  rw [ptr_inclFun_of_subset hS]

/-- The conditional expectation onto `S` of a local operator on `T` is a local operator on
`S ∩ T`. -/
theorem cond_of_inter (S : Finset ℕ) (x : Loc n T) :
    cond S (of T x) = of (S ∩ T) (ptr (S ∩ T) x) := by
  show of S (ptr S (inclFun _ x)) = of (S ∩ T) (ptr (S ∩ T) x)
  rw [ptr_inclFun _ Finset.subset_union_right, ← incl_apply, of_incl]

/-- The conditional expectation onto `S` takes its values in the local algebra of `S`. -/
theorem cond_mem_loc (S : Finset ℕ) (x : TensorTower n) : cond S x ∈ loc n S := by
  obtain ⟨T, x, rfl⟩ := exists_of x
  exact of_mem_loc _

/-- The conditional expectation onto `S` maps the local algebra of `T` into that of `S ∩ T`. -/
theorem cond_mem_loc_inter (S : Finset ℕ) {x : TensorTower n} (hx : x ∈ loc n T) :
    cond S x ∈ loc n (S ∩ T) := by
  obtain ⟨x, rfl⟩ := mem_loc.1 hx
  rw [cond_of_inter]
  exact of_mem_loc _

/-- The conditional expectation preserves the trace against the local algebra of `S`. -/
theorem tr_cond_mul (S : Finset ℕ) (x : TensorTower n) {y : TensorTower n} (hy : y ∈ loc n S) :
    tr (cond S x * y) = tr (x * y) := by
  obtain ⟨T₀, x, rfl⟩ := exists_of x
  obtain ⟨y, rfl⟩ := mem_loc.1 hy
  have hS : S ⊆ T₀ ∪ S := Finset.subset_union_right
  rw [← of_incl (Finset.subset_union_left : T₀ ⊆ T₀ ∪ S) x, cond_of hS, ← map_mul, tr_of,
    locTr_ptr_mul hS, ← of_incl hS y, ← map_mul, tr_of]
  rfl

/-- An element of the local algebra of `S` is determined by its traces against that algebra. -/
theorem eq_of_tr_mul_eq {y y' : TensorTower n} (hy : y ∈ loc n S) (hy' : y' ∈ loc n S)
    (h : ∀ z ∈ loc n S, tr (y * z) = tr (y' * z)) : y = y' := by
  have hd : y - y' ∈ loc n S := sub_mem hy hy'
  have h0 : tr (star (star (y - y')) * star (y - y')) = 0 := by
    rw [star_star, sub_mul, map_sub, h _ (star_mem hd), sub_self]
  have := tr_star_mul_self_eq_zero h0
  rw [star_eq_zero] at this
  exact sub_eq_zero.1 this

/-- The conditional expectation onto `S` is the only map into the local algebra of `S` that
preserves the trace against it. -/
theorem eq_cond_of_tr_mul_eq {x y : TensorTower n} (hy : y ∈ loc n S)
    (h : ∀ z ∈ loc n S, tr (y * z) = tr (x * z)) : y = cond S x :=
  eq_of_tr_mul_eq hy (cond_mem_loc S x) (fun z hz => by rw [h z hz, tr_cond_mul S x hz])

/-- The conditional expectation onto `S` fixes the local algebra of `S`. -/
theorem cond_of_mem {x : TensorTower n} (hx : x ∈ loc n S) : cond S x = x :=
  (eq_cond_of_tr_mul_eq hx (fun _ _ => rfl)).symm

/-- The commuting square property: the conditional expectations onto two sets of sites compose
to the conditional expectation onto their intersection. -/
theorem cond_cond (S S' : Finset ℕ) (x : TensorTower n) :
    cond S (cond S' x) = cond (S ∩ S') x := by
  refine eq_cond_of_tr_mul_eq (cond_mem_loc_inter S (cond_mem_loc S' x)) (fun z hz => ?_)
  rw [tr_cond_mul S _ (loc_mono Finset.inter_subset_left hz),
    tr_cond_mul S' _ (loc_mono Finset.inter_subset_right hz)]

/-- The conditional expectation is a bimodule map over the local algebra of `S`. -/
theorem cond_mul_mul (S : Finset ℕ) {a b : TensorTower n} (ha : a ∈ loc n S) (hb : b ∈ loc n S)
    (x : TensorTower n) : cond S (a * x * b) = a * cond S x * b := by
  refine (eq_cond_of_tr_mul_eq (mul_mem (mul_mem ha (cond_mem_loc S x)) hb) (fun z hz => ?_)).symm
  have h1 : a * cond S x * b * z = a * (cond S x * (b * z)) := by simp only [mul_assoc]
  have h2 : a * x * b * z = a * (x * (b * z)) := by simp only [mul_assoc]
  rw [h1, h2, tr_mul_comm, mul_assoc, tr_cond_mul S x (mul_mem (mul_mem hb hz) ha), tr_mul_comm a]
  simp only [mul_assoc]

/-- The conditional expectation preserves the trace. -/
theorem tr_cond (S : Finset ℕ) (x : TensorTower n) : tr (cond S x) = tr x := by
  have := tr_cond_mul S x (one_mem (loc n S))
  rwa [mul_one, mul_one] at this

end TensorTower
