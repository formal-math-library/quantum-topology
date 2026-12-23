import Canon.Lemmas.Soergel.NullHom

/-!
# The model of `B ⊗ -` is adjoint to itself

For the transposition `s` of two variables `x_i`, `x_j` and `B = (R ⊗_{R^s} R)(1)`, the functor
`B ⊗ -` on complexes of graded bimodules is its own adjoint: bimodule maps `B ⊗ W → N` and
bimodule maps `W → B ⊗ N` of a given bidegree both correspond to the maps `W → N` of
`(R^s, R)`-bimodules, one step lower in internal degree.  This file proves it for the explicit
model `Soergel.BimoduleComplex.Bfun i j` of `B ⊗ -`:

* `IsSymHom i j W N a b t`: the linear map `t` is a homogeneous map of `(R^s, R)`-bimodules;
* `Bfun.homOut i j t : Bfun i j W → N` and `Bfun.homIn i j t : W → Bfun i j N`, the two bimodule
  maps attached to such a `t`, and their inverses `F ↦ F ∘ inl` and `G ↦ snd ∘ G`;
* `nullHom_Bfun_left_iff`: all chain maps `Bfun i j W → N` of bidegree `(a, b)` are
  null-homotopic exactly when all chain maps `W → Bfun i j N` of that bidegree are;
* `Contractible.nullHom_Bfun_left`: if `Bfun i j N` is contractible, then every chain map
  `Bfun i j W → N`, of every bidegree and for every `W`, is null-homotopic.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {i j : Fin n} {W N : BimoduleComplex k n}

namespace Bfun

variable {X : BimoduleComplex k n}

/-- The coefficient of `1 ⊗ 1` after left multiplication by `x_i` on `Bfun i j X`, for
`i ≠ j`. -/
theorem fst_xl_left (h : i ≠ j) (u : (Bfun i j X).carrier) :
    fst ((Bfun i j X).xl i u) = -X.xl i (X.xl j (snd u)) := by
  rw [fst_xl, eps_left h, one_smul]
  abel

/-- The coefficient of `x_i ⊗ 1` after left multiplication by `x_i` on `Bfun i j X`, for
`i ≠ j`. -/
theorem snd_xl_left (h : i ≠ j) (u : (Bfun i j X).carrier) :
    snd ((Bfun i j X).xl i u) = fst u + X.xl i (snd u) + X.xl j (snd u) := by
  rw [snd_xl, eps_left h, one_smul]
  abel

/-- The coefficient of `1 ⊗ 1` after left multiplication by `x_j` on `Bfun i j X`, for
`i ≠ j`. -/
theorem fst_xl_right (h : i ≠ j) (u : (Bfun i j X).carrier) :
    fst ((Bfun i j X).xl j u) =
      X.xl i (fst u) + X.xl j (fst u) + X.xl i (X.xl j (snd u)) := by
  rw [fst_xl, eps_right h, neg_smul, one_smul]
  abel

/-- The coefficient of `x_i ⊗ 1` after left multiplication by `x_j` on `Bfun i j X`, for
`i ≠ j`. -/
theorem snd_xl_right (h : i ≠ j) (u : (Bfun i j X).carrier) :
    snd ((Bfun i j X).xl j u) = -fst u := by
  rw [snd_xl, eps_right h, neg_smul, one_smul]
  abel

/-- A variable other than `x_i` and `x_j` acts on the coefficient of `1 ⊗ 1` of `Bfun i j X` as
on `X`. -/
theorem fst_xl_of_ne {p : Fin n} (hi : p ≠ i) (hj : p ≠ j) (u : (Bfun i j X).carrier) :
    fst ((Bfun i j X).xl p u) = X.xl p (fst u) := by
  rw [fst_xl, eps_of_ne hi hj, zero_smul, add_zero]

/-- A variable other than `x_i` and `x_j` acts on the coefficient of `x_i ⊗ 1` of `Bfun i j X`
as on `X`. -/
theorem snd_xl_of_ne {p : Fin n} (hi : p ≠ i) (hj : p ≠ j) (u : (Bfun i j X).carrier) :
    snd ((Bfun i j X).xl p u) = X.xl p (snd u) := by
  rw [snd_xl, eps_of_ne hi hj, zero_smul, add_zero]

/-- Every element of `Bfun i j X` is `(1 ⊗ 1) ⊗ x₀ + (x_i ⊗ 1) ⊗ x₁` for its two coefficients. -/
theorem inl_fst_add_inr_snd (u : (Bfun i j X).carrier) : inl (fst u) + inr (snd u) = u := by
  refine ext ?_ ?_
  · rw [map_add, fst_inl, fst_inr, add_zero]
  · rw [map_add, snd_inl, snd_inr, zero_add]

/-- The differential of `Bfun i j X` on `(1 ⊗ 1) ⊗ x`. -/
theorem d_inl (x : X.carrier) : (Bfun i j X).d (inl x) = inl (X.d x) := by
  refine ext ?_ ?_
  · rw [fst_d, fst_inl, fst_inl]
  · rw [snd_d, snd_inl, snd_inl, map_zero]

/-- Left multiplication by `x_i` carries `(1 ⊗ 1) ⊗ x` to `(x_i ⊗ 1) ⊗ x`. -/
theorem xl_left_inl (h : i ≠ j) (x : X.carrier) : (Bfun i j X).xl i (inl x) = inr x := by
  refine ext ?_ ?_
  · rw [fst_xl_left h, snd_inl, fst_inr, map_zero, map_zero, neg_zero]
  · rw [snd_xl_left h, snd_inl, fst_inl, snd_inr, map_zero, map_zero, add_zero, add_zero]

end Bfun

/-- The linear map `t : W → N` is a homogeneous map of `(R^s, R)`-bimodules of bidegree `(a, b)`,
for the transposition `s` of the variables `x_i` and `x_j`: it commutes with the right
multiplications, with the left multiplications by the other variables, and with the left
multiplications by `x_i + x_j` and by `x_i x_j`. -/
structure IsSymHom (i j : Fin n) (W N : BimoduleComplex k n) (a b : ℤ)
    (t : W.carrier →ₗ[k] N.carrier) : Prop where
  xr : ∀ p w, t (W.xr p w) = N.xr p (t w)
  xl_of_ne : ∀ p, p ≠ i → p ≠ j → ∀ w, t (W.xl p w) = N.xl p (t w)
  xl_add : ∀ w, t (W.xl i w) + t (W.xl j w) = N.xl i (t w) + N.xl j (t w)
  xl_mul : ∀ w, t (W.xl i (W.xl j w)) = N.xl i (N.xl j (t w))
  mem : ∀ p q w, w ∈ W.piece p q → t w ∈ N.piece (p + a) (q + b)

namespace IsSymHom

variable {a b : ℤ} {t : W.carrier →ₗ[k] N.carrier}

end IsSymHom

namespace Bfun

/-- The map `Bfun i j W → N` attached to a linear map `t : W → N`: it sends
`(1 ⊗ 1) ⊗ w₀ + (x_i ⊗ 1) ⊗ w₁` to `t w₀ + x_i t w₁`. -/
def homOut (i j : Fin n) (t : W.carrier →ₗ[k] N.carrier) :
    (Bfun i j W).carrier →ₗ[k] N.carrier :=
  t ∘ₗ fst + N.xl i ∘ₗ t ∘ₗ snd

/-- The map `W → Bfun i j N` attached to a linear map `t : W → N`: it sends `w` to
`(x_i ⊗ 1) ⊗ t w - (1 ⊗ 1) ⊗ t (x_j w)`. -/
def homIn (i j : Fin n) (t : W.carrier →ₗ[k] N.carrier) :
    W.carrier →ₗ[k] (Bfun i j N).carrier :=
  inr ∘ₗ t - inl ∘ₗ t ∘ₗ W.xl j

theorem homOut_apply (t : W.carrier →ₗ[k] N.carrier) (u : (Bfun i j W).carrier) :
    homOut i j t u = t (fst u) + N.xl i (t (snd u)) := rfl

@[simp]
theorem homOut_inl (t : W.carrier →ₗ[k] N.carrier) (w : W.carrier) :
    homOut i j t (inl w) = t w := by
  rw [homOut_apply, fst_inl, snd_inl, map_zero, map_zero, add_zero]

@[simp]
theorem fst_homIn (t : W.carrier →ₗ[k] N.carrier) (w : W.carrier) :
    fst (homIn i j t w) = -t (W.xl j w) := by
  simp [homIn]

@[simp]
theorem snd_homIn (t : W.carrier →ₗ[k] N.carrier) (w : W.carrier) :
    snd (homIn i j t w) = t w := by
  simp [homIn]

/-- If `t = d s + c s d` on `W`, then the attached maps out of `Bfun i j W` satisfy the same
relation. -/
theorem homOut_eq_d_add {t s : W.carrier →ₗ[k] N.carrier} {c : k}
    (h : ∀ w, t w = N.d (s w) + c • s (W.d w)) (u : (Bfun i j W).carrier) :
    homOut i j t u = N.d (homOut i j s u) + c • homOut i j s ((Bfun i j W).d u) := by
  simp only [homOut_apply, h, map_add, map_smul, fst_d, snd_d, N.d_xl_apply, smul_add]
  abel

/-- If `t = d s + c s d` on `W`, then the attached maps into `Bfun i j N` satisfy the same
relation. -/
theorem homIn_eq_d_add {t s : W.carrier →ₗ[k] N.carrier} {c : k}
    (h : ∀ w, t w = N.d (s w) + c • s (W.d w)) (w : W.carrier) :
    homIn i j t w = (Bfun i j N).d (homIn i j s w) + c • homIn i j s (W.d w) := by
  refine ext ?_ ?_
  · simp only [fst_homIn, h, map_add, map_smul, fst_d, W.d_xl_apply, map_neg, smul_neg]
    abel
  · simp only [snd_homIn, h, map_add, map_smul, snd_d]

/-- If `d t = c t d` on `W`, then the attached maps out of `Bfun i j W` satisfy the same
relation. -/
theorem d_homOut {t : W.carrier →ₗ[k] N.carrier} {c : k}
    (h : ∀ w, N.d (t w) = c • t (W.d w)) (u : (Bfun i j W).carrier) :
    N.d (homOut i j t u) = c • homOut i j t ((Bfun i j W).d u) := by
  simp only [homOut_apply, h, map_add, map_smul, fst_d, snd_d, N.d_xl_apply, smul_add]

/-- If `d t = c t d` on `W`, then the attached maps into `Bfun i j N` satisfy the same
relation. -/
theorem d_homIn {t : W.carrier →ₗ[k] N.carrier} {c : k}
    (h : ∀ w, N.d (t w) = c • t (W.d w)) (w : W.carrier) :
    (Bfun i j N).d (homIn i j t w) = c • homIn i j t (W.d w) := by
  refine ext ?_ ?_
  · simp only [fst_homIn, h, map_smul, fst_d, W.d_xl_apply, map_neg, smul_neg]
  · simp only [snd_homIn, h, map_smul, snd_d]

end Bfun

section Correspondence

variable {a b : ℤ}

/-- The restriction of a bimodule map `F : Bfun i j W → N` to the elements `(1 ⊗ 1) ⊗ w` is a
map of `(R^s, R)`-bimodules. -/
theorem IsBimodHom.isSymHom_comp_inl (h : i ≠ j) {F : (Bfun i j W).carrier →ₗ[k] N.carrier}
    (hF : IsBimodHom (Bfun i j W) N a b F) :
    IsSymHom i j W N (a - 1) b (F ∘ₗ Bfun.inl) := by
  have hinr : ∀ w, F (Bfun.inr w) = N.xl i (F (Bfun.inl w)) := fun w => by
    rw [← hF.xl, Bfun.xl_left_inl h]
  have hadd : ∀ w, F (Bfun.inl (W.xl i w)) + F (Bfun.inl (W.xl j w)) =
      N.xl i (F (Bfun.inl w)) + N.xl j (F (Bfun.inl w)) := fun w => by
    have e : (Bfun i j W).xl j (Bfun.inl w) =
        Bfun.inl (W.xl i w) + Bfun.inl (W.xl j w) - Bfun.inr w := by
      refine Bfun.ext ?_ ?_
      · simp [Bfun.fst_xl_right h]
      · simp [Bfun.snd_xl_right h]
    have h1 := hF.xl j (Bfun.inl w)
    rw [e, map_sub, map_add, hinr] at h1
    linear_combination (norm := module) h1
  refine ⟨fun p w => ?_, fun p hpi hpj w => ?_, hadd, fun w => ?_, fun p q w hw => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [← hF.xr, Bfun.inl_isRHom.xr]
  · simp only [LinearMap.comp_apply]
    rw [← hF.xl]
    congr 1
    refine Bfun.ext ?_ ?_
    · simp [Bfun.fst_xl_of_ne hpi hpj]
    · simp [Bfun.snd_xl_of_ne hpi hpj]
  · simp only [LinearMap.comp_apply]
    have e : (Bfun i j W).xl i (Bfun.inr w) =
        Bfun.inr (W.xl i w) + Bfun.inr (W.xl j w) - Bfun.inl (W.xl i (W.xl j w)) := by
      refine Bfun.ext ?_ ?_
      · simp [Bfun.fst_xl_left h]
      · simp [Bfun.snd_xl_left h]
    have h1 := hF.xl i (Bfun.inr w)
    rw [e, map_sub, map_add, hinr, hinr, hinr, ← map_add, hadd, map_add] at h1
    linear_combination (norm := module) -h1
  · simp only [LinearMap.comp_apply]
    have h1 := hF.mem _ _ _ (Bfun.inl_isRHom.mem p q w hw)
    have e1 : p + -1 + a = p + (a - 1) := by ring
    have e2 : q + 0 + b = q + b := by ring
    rwa [e1, e2] at h1

/-- A bimodule map `F : Bfun i j W → N` is the map attached to its restriction to the elements
`(1 ⊗ 1) ⊗ w`. -/
theorem IsBimodHom.homOut_comp_inl (h : i ≠ j) {F : (Bfun i j W).carrier →ₗ[k] N.carrier}
    (hF : IsBimodHom (Bfun i j W) N a b F) : Bfun.homOut i j (F ∘ₗ Bfun.inl) = F := by
  ext u
  rw [Bfun.homOut_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← hF.xl,
    Bfun.xl_left_inl h, ← map_add, Bfun.inl_fst_add_inr_snd]

/-- The map `Bfun i j W → N` attached to a map of `(R^s, R)`-bimodules is a bimodule map. -/
theorem IsSymHom.isBimodHom_homOut (h : i ≠ j) {t : W.carrier →ₗ[k] N.carrier}
    (ht : IsSymHom i j W N a b t) : IsBimodHom (Bfun i j W) N (a + 1) b (Bfun.homOut i j t) := by
  refine ⟨fun p u => ?_, fun p u => ?_, fun p q u hu => ?_⟩
  · rcases eq_or_ne p i with rfl | hpi
    · have h1 := ht.xl_mul (Bfun.snd u)
      have h2 := congrArg (N.xl p) (ht.xl_add (Bfun.snd u))
      rw [map_add, map_add] at h2
      simp only [Bfun.homOut_apply, Bfun.fst_xl_left h, Bfun.snd_xl_left h, map_add, map_neg,
        h1]
      linear_combination (norm := module) h2
    · rcases eq_or_ne p j with rfl | hpj
      · have h1 := ht.xl_mul (Bfun.snd u)
        have h2 := ht.xl_add (Bfun.fst u)
        simp only [Bfun.homOut_apply, Bfun.fst_xl_right h, Bfun.snd_xl_right h, map_add, map_neg,
          h1, N.xl_comm_apply p i]
        linear_combination (norm := module) h2
      · simp only [Bfun.homOut_apply, Bfun.fst_xl_of_ne hpi hpj, Bfun.snd_xl_of_ne hpi hpj,
          ht.xl_of_ne p hpi hpj, map_add, N.xl_comm_apply p i]
  · simp only [Bfun.homOut_apply, Bfun.fst_xr, Bfun.snd_xr, ht.xr, map_add, N.xl_xr_comm_apply]
  · obtain ⟨h1, h2⟩ := (Bfun.mem_piece_iff _ _ u).1 hu
    have h3 := ht.mem _ _ _ h1
    have h4 := N.xl_mem i _ _ _ (ht.mem _ _ _ h2)
    have e1 : p + 1 + a = p + (a + 1) := by ring
    have e2 : p - 1 + a + 2 = p + (a + 1) := by ring
    rw [e1] at h3
    rw [e2] at h4
    exact add_mem h3 h4

/-- The coefficient of `x_i ⊗ 1` of a bimodule map `G : W → Bfun i j N` is a map of
`(R^s, R)`-bimodules. -/
theorem IsBimodHom.isSymHom_snd_comp (h : i ≠ j) {G : W.carrier →ₗ[k] (Bfun i j N).carrier}
    (hG : IsBimodHom W (Bfun i j N) a b G) :
    IsSymHom i j W N (a - 1) b (Bfun.snd ∘ₗ G) := by
  have hfst : ∀ w, Bfun.fst (G w) = -Bfun.snd (G (W.xl j w)) := fun w => by
    rw [hG.xl, Bfun.snd_xl_right h, neg_neg]
  refine ⟨fun p w => ?_, fun p hpi hpj w => ?_, fun w => ?_, fun w => ?_, fun p q w hw => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [hG.xr, Bfun.snd_xr]
  · simp only [LinearMap.comp_apply]
    rw [hG.xl, Bfun.snd_xl_of_ne hpi hpj]
  · simp only [LinearMap.comp_apply]
    rw [hG.xl i, Bfun.snd_xl_left h, hfst]
    abel
  · simp only [LinearMap.comp_apply]
    have h1 := hfst (W.xl i w)
    rw [hG.xl i, Bfun.fst_xl_left h, W.xl_comm_apply j i] at h1
    exact neg_injective h1.symm
  · simp only [LinearMap.comp_apply]
    have h1 := Bfun.snd_isRHom.mem _ _ _ (hG.mem p q w hw)
    have e1 : p + a + -1 = p + (a - 1) := by ring
    have e2 : q + b + 0 = q + b := by ring
    rwa [e1, e2] at h1

/-- A bimodule map `G : W → Bfun i j N` is the map attached to its coefficient of `x_i ⊗ 1`. -/
theorem IsBimodHom.homIn_snd_comp (h : i ≠ j) {G : W.carrier →ₗ[k] (Bfun i j N).carrier}
    (hG : IsBimodHom W (Bfun i j N) a b G) : Bfun.homIn i j (Bfun.snd ∘ₗ G) = G := by
  ext w
  refine Bfun.ext ?_ ?_
  · rw [Bfun.fst_homIn, LinearMap.comp_apply, hG.xl, Bfun.snd_xl_right h, neg_neg]
  · rw [Bfun.snd_homIn, LinearMap.comp_apply]

/-- The map `W → Bfun i j N` attached to a map of `(R^s, R)`-bimodules is a bimodule map. -/
theorem IsSymHom.isBimodHom_homIn (h : i ≠ j) {t : W.carrier →ₗ[k] N.carrier}
    (ht : IsSymHom i j W N a b t) : IsBimodHom W (Bfun i j N) (a + 1) b (Bfun.homIn i j t) := by
  refine ⟨fun p w => ?_, fun p w => ?_, fun p q w hw => ?_⟩
  · rcases eq_or_ne p i with rfl | hpi
    · refine Bfun.ext ?_ ?_
      · rw [Bfun.fst_xl_left h, Bfun.fst_homIn, Bfun.snd_homIn, W.xl_comm_apply j p, ht.xl_mul]
      · have h1 := ht.xl_add w
        rw [Bfun.snd_xl_left h, Bfun.fst_homIn, Bfun.snd_homIn, Bfun.snd_homIn]
        linear_combination (norm := module) h1
    · rcases eq_or_ne p j with rfl | hpj
      · refine Bfun.ext ?_ ?_
        · have h1 := ht.xl_add (W.xl p w)
          have h2 := ht.xl_mul w
          rw [Bfun.fst_xl_right h, Bfun.fst_homIn, Bfun.fst_homIn, Bfun.snd_homIn]
          simp only [map_neg]
          linear_combination (norm := module) h2 - h1
        · rw [Bfun.snd_xl_right h, Bfun.fst_homIn, Bfun.snd_homIn, neg_neg]
      · refine Bfun.ext ?_ ?_
        · rw [Bfun.fst_xl_of_ne hpi hpj, Bfun.fst_homIn, Bfun.fst_homIn, W.xl_comm_apply j p,
            ht.xl_of_ne p hpi hpj, map_neg]
        · rw [Bfun.snd_xl_of_ne hpi hpj, Bfun.snd_homIn, Bfun.snd_homIn, ht.xl_of_ne p hpi hpj]
  · refine Bfun.ext ?_ ?_
    · rw [Bfun.fst_xr, Bfun.fst_homIn, Bfun.fst_homIn, W.xl_xr_comm_apply, ht.xr, map_neg]
    · rw [Bfun.snd_xr, Bfun.snd_homIn, Bfun.snd_homIn, ht.xr]
  · rw [Bfun.mem_piece_iff, Bfun.fst_homIn, Bfun.snd_homIn]
    have h1 := ht.mem _ _ _ (W.xl_mem j _ _ _ hw)
    have h2 := ht.mem _ _ _ hw
    have e1 : p + 2 + a = p + (a + 1) + 1 := by ring
    have e2 : p + a = p + (a + 1) - 1 := by ring
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨neg_mem h1, h2⟩

end Correspondence

/-- The self-adjointness of the model of `B ⊗ -` up to homotopy: all chain maps
`Bfun i j W → N` of bidegree `(a, b)` are null-homotopic exactly when all chain maps
`W → Bfun i j N` of bidegree `(a, b)` are. -/
theorem nullHom_Bfun_left_iff (h : i ≠ j) (W N : BimoduleComplex k n) (a b : ℤ) :
    NullHom (Bfun i j W) N a b ↔ NullHom W (Bfun i j N) a b := by
  constructor
  · intro hnull G hG
    have ht := hG.toIsBimodHom.isSymHom_snd_comp h
    have htd : ∀ w, N.d ((Bfun.snd ∘ₗ G) w) = ((b.negOnePow : ℤ) : k) • (Bfun.snd ∘ₗ G) (W.d w) :=
      fun w => by
        simp only [LinearMap.comp_apply]
        rw [← Bfun.snd_d, hG.d_apply, map_smul]
    obtain ⟨T, hT, hTeq⟩ := hnull (Bfun.homOut i j (Bfun.snd ∘ₗ G))
      ⟨(ht.isBimodHom_homOut h).congr_deg (by ring) rfl, Bfun.d_homOut htd⟩
    have hs := hT.isSymHom_comp_inl h
    have hst : ∀ w, (Bfun.snd ∘ₗ G) w =
        N.d ((T ∘ₗ Bfun.inl) w) + ((b.negOnePow : ℤ) : k) • (T ∘ₗ Bfun.inl) (W.d w) := fun w => by
      have h1 := hTeq (Bfun.inl w)
      rw [Bfun.homOut_inl, Bfun.d_inl] at h1
      exact h1
    refine ⟨Bfun.homIn i j (T ∘ₗ Bfun.inl), (hs.isBimodHom_homIn h).congr_deg (by ring) rfl,
      fun w => ?_⟩
    rw [← Bfun.homIn_eq_d_add hst, hG.toIsBimodHom.homIn_snd_comp h]
  · intro hnull F hF
    have ht := hF.toIsBimodHom.isSymHom_comp_inl h
    have htd : ∀ w, N.d ((F ∘ₗ Bfun.inl) w) = ((b.negOnePow : ℤ) : k) • (F ∘ₗ Bfun.inl) (W.d w) :=
      fun w => by
        simp only [LinearMap.comp_apply]
        rw [hF.d_apply, Bfun.d_inl]
    obtain ⟨H, hH, hHeq⟩ := hnull (Bfun.homIn i j (F ∘ₗ Bfun.inl))
      ⟨(ht.isBimodHom_homIn h).congr_deg (by ring) rfl, Bfun.d_homIn htd⟩
    have hs := hH.isSymHom_snd_comp h
    have hst : ∀ w, (F ∘ₗ Bfun.inl) w =
        N.d ((Bfun.snd ∘ₗ H) w) + ((b.negOnePow : ℤ) : k) • (Bfun.snd ∘ₗ H) (W.d w) := fun w => by
      have h1 := congrArg Bfun.snd (hHeq w)
      rw [Bfun.snd_homIn, map_add, map_smul, Bfun.snd_d] at h1
      exact h1
    refine ⟨Bfun.homOut i j (Bfun.snd ∘ₗ H), (hs.isBimodHom_homOut h).congr_deg (by ring) rfl,
      fun u => ?_⟩
    rw [← Bfun.homOut_eq_d_add hst, hF.toIsBimodHom.homOut_comp_inl h]

/-- If `Bfun i j N` is contractible, then every chain map from `Bfun i j W` to `N` is
null-homotopic, for every complex `W` and in every bidegree. -/
theorem Contractible.nullHom_Bfun_left (h : i ≠ j) (hN : Contractible (Bfun i j N))
    (W : BimoduleComplex k n) (a b : ℤ) : NullHom (Bfun i j W) N a b :=
  (nullHom_Bfun_left_iff h W N a b).2 (hN.nullHom_right W a b)

end BimoduleComplex

end Soergel
