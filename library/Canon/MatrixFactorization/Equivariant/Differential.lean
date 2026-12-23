import Canon.MatrixFactorization.Equivariant.Cochain

/-!
# The Chevalley–Eilenberg differential

The differential of the cochains of the unipotent radicals of the copies in a given set of
copies: `∑_a ξ_a X_a` minus the bracket term `∑_{i<j<l} ξ_{ij} ξ_{jl} ι_{il}`.
-/

noncomputable section

open Matrix

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ) {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']

/-- The forms whose coefficients are regular maps to `W`. -/
def cochains (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule ℂ (Finset (Root n ℓ) → S.Point → W) where
  carrier := {m | ∀ T, m T ∈ regularMaps S.ring W}
  add_mem' hm hm' T := add_mem (hm T) (hm' T)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hm T := Submodule.smul_mem _ c (hm T)

variable {S}

theorem mem_cochains {m : Finset (Root n ℓ) → S.Point → W} :
    m ∈ S.cochains W ↔ ∀ T, m T ∈ regularMaps S.ring W :=
  Iff.rfl

theorem single_mem_cochains (A : Finset (Root n ℓ)) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) : Forms.single A f ∈ S.cochains W := fun T => by
  by_cases h : T = A
  · rwa [h, Forms.single_apply_self]
  · rw [Forms.single_apply_ne h]; exact Submodule.zero_mem _

theorem mul_mem_cochains (B : W →ₗ[ℂ] W' →ₗ[ℂ] W'') (σ : W →ₗ[ℂ] W)
    {x : Finset (Root n ℓ) → S.Point → W} {y : Finset (Root n ℓ) → S.Point → W'}
    (hx : x ∈ S.cochains W) (hy : y ∈ S.cochains W') : Forms.mul B σ x y ∈ S.cochains W'' :=
  fun T => by
    have : Forms.mul B σ x y T = ∑ U ∈ T.powerset, fun z => Forms.shuffle U (T \ U) •
        B ((σ ^ (T \ U).card) (x U z)) (y (T \ U) z) := by
      funext z
      rw [Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _
      (bilinear_mem_regularMaps B (linearMap_comp_mem_regularMaps _ (hx U)) (hy _))

theorem ext_mem_cochains (a : Root n ℓ) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : Forms.ext a m ∈ S.cochains W :=
  mul_mem_cochains _ _ (single_mem_cochains _ (const_mem_regularMaps _)) hm

theorem int_mem_cochains (a : Root n ℓ) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : Forms.int a m ∈ S.cochains W := fun T => by
  by_cases h : a ∈ T
  · have : Forms.int a m T = 0 := funext fun z => if_pos h
    rw [this]; exact Submodule.zero_mem _
  · have : Forms.int a m T = Forms.shuffle {a} T • m (insert a T) := funext fun z => if_neg h
    rw [this]; exact Submodule.smul_mem _ _ (hm _)

theorem totalSign_mem_cochains (σ : W →ₗ[ℂ] W) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : Forms.totalSign σ m ∈ S.cochains W := fun T =>
  Submodule.smul_mem _ ((-1 : ℂ) ^ T.card) (linearMap_comp_mem_regularMaps σ (hm T))

variable (S)

/-- The action of the root `a` on the coefficients of a form. -/
def lieForm (ρ : Representation ℂ (EquivGroup G n ℓ) W) (a : Root n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) : Finset (Root n ℓ) → S.Point → W :=
  fun T => S.lie ρ a (m T)

/-- The bracket term of the root `a = (i, l)`: `∑_{i<j<l} ξ_{ij} ξ_{jl} ι_{il}`. -/
def bracketForm (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W) :
    Finset (Root n ℓ) → S.Point → W :=
  ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
    Forms.ext (Root.mk a.copy a.row j j.2.1)
      (Forms.ext (Root.mk a.copy j a.col j.2.2) (Forms.int a m))

/-- The part of the Chevalley–Eilenberg differential that belongs to the copies in `K`. -/
def ceOn (ρ : Representation ℂ (EquivGroup G n ℓ) W) (K : Finset (Fin ℓ))
    (m : Finset (Root n ℓ) → S.Point → W) : Finset (Root n ℓ) → S.Point → W :=
  ∑ a ∈ Finset.univ.filter fun a : Root n ℓ => a.copy ∈ K,
    (Forms.ext a (S.lieForm ρ a m) - S.bracketForm a m)

/-- The Chevalley–Eilenberg differential of the unipotent radicals of all the copies. -/
def ce (ρ : Representation ℂ (EquivGroup G n ℓ) W) (m : Finset (Root n ℓ) → S.Point → W) :
    Finset (Root n ℓ) → S.Point → W :=
  S.ceOn ρ Finset.univ m

variable {S} {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {ρ'' : Representation ℂ (EquivGroup G n ℓ) W''}
  {K : Finset (Fin ℓ)}

theorem lieForm_mem_cochains (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.lieForm ρ a m ∈ S.cochains W := fun T => lie_mem_regularMaps hρ a (hm T)

theorem bracketForm_mem_cochains (a : Root n ℓ) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : S.bracketForm a m ∈ S.cochains W :=
  Submodule.sum_mem _ fun _ _ => ext_mem_cochains _ (ext_mem_cochains _ (int_mem_cochains _ hm))

theorem ceOn_mem_cochains (hρ : IsRationalRep R₀ ρ) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : S.ceOn ρ K m ∈ S.cochains W :=
  Submodule.sum_mem _ fun a _ => Submodule.sub_mem _
    (ext_mem_cochains _ (lieForm_mem_cochains hρ a hm)) (bracketForm_mem_cochains a hm)

theorem ceOn_add (hρ : IsRationalRep R₀ ρ) {m m' : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) (hm' : m' ∈ S.cochains W) :
    S.ceOn ρ K (m + m') = S.ceOn ρ K m + S.ceOn ρ K m' := by
  simp only [ceOn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h₁ : S.lieForm ρ a (m + m') = S.lieForm ρ a m + S.lieForm ρ a m' :=
    funext fun T => lie_add hρ a (hm T) (hm' T)
  simp only [h₁, Forms.ext_add, bracketForm, Forms.int_add, Finset.sum_add_distrib]
  abel

theorem ceOn_smul (hρ : IsRationalRep R₀ ρ) (c : ℂ) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : S.ceOn ρ K (c • m) = c • S.ceOn ρ K m := by
  simp only [ceOn, Finset.smul_sum, smul_sub]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h₁ : S.lieForm ρ a (c • m) = c • S.lieForm ρ a m :=
    funext fun T => lie_smul hρ a c (hm T)
  simp only [h₁, Forms.ext_smul, bracketForm, Forms.int_smul, Finset.smul_sum]

theorem ceOn_neg (hρ : IsRationalRep R₀ ρ) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : S.ceOn ρ K (-m) = -S.ceOn ρ K m := by
  simpa using ceOn_smul (K := K) hρ (-1) hm

theorem ceOn_sub (hρ : IsRationalRep R₀ ρ) {m m' : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) (hm' : m' ∈ S.cochains W) :
    S.ceOn ρ K (m - m') = S.ceOn ρ K m - S.ceOn ρ K m' := by
  rw [sub_eq_add_neg, ceOn_add hρ hm (Submodule.neg_mem _ hm'), ceOn_neg hρ hm', ← sub_eq_add_neg]

theorem mapRep_const_zero (h : EquivGroup G n ℓ) : S.mapRep ρ h (0 : S.Point → W) = 0 :=
  map_zero _

theorem ceOn_zero (hρ : IsRationalRep R₀ ρ) : S.ceOn ρ K 0 = 0 := by
  simpa using ceOn_smul (K := K) hρ 0 (Submodule.zero_mem (S.cochains W))

variable {σ : W →ₗ[ℂ] W}

/-- The Chevalley–Eilenberg differential is an odd derivation of products along equivariant
bilinear maps. -/
theorem ceOn_mul (hρ : IsRationalRep R₀ ρ) (hρ' : IsRationalRep R₀ ρ')
    (hρ'' : IsRationalRep R₀ ρ'') (B : W →ₗ[ℂ] W' →ₗ[ℂ] W'')
    (hB : ∀ h v w, ρ'' h (B v w) = B (ρ h v) (ρ' h w)) (hσ : ∀ v, σ (σ v) = v)
    (hσρ : ∀ h v, σ (ρ h v) = ρ h (σ v)) {x : Finset (Root n ℓ) → S.Point → W}
    {y : Finset (Root n ℓ) → S.Point → W'} (hx : x ∈ S.cochains W) (hy : y ∈ S.cochains W') :
    S.ceOn ρ'' K (Forms.mul B σ x y) =
      Forms.mul B σ (S.ceOn ρ K x) y + Forms.mul B σ (Forms.totalSign σ x) (S.ceOn ρ' K y) := by
  simp only [ceOn, Forms.sum_mul, Forms.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpowρ : ∀ (k : ℕ) h v, (σ ^ k) (ρ h v) = ρ h ((σ ^ k) v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro h v; simp [pow_succ', ih, hσρ]
  have hlie : S.lieForm ρ'' a (Forms.mul B σ x y) =
      Forms.mul B σ (S.lieForm ρ a x) y + Forms.mul B σ x (S.lieForm ρ' a y) := by
    funext T
    have e : Forms.mul B σ x y T = ∑ U ∈ T.powerset, fun z => Forms.shuffle U (T \ U) •
        B ((σ ^ (T \ U).card) (x U z)) (y (T \ U) z) := by
      funext z
      rw [Finset.sum_apply]
      rfl
    have hreg : ∀ U, (fun z => B ((σ ^ (T \ U).card) (x U z)) (y (T \ U) z)) ∈
        regularMaps S.ring W'' := fun U =>
      bilinear_mem_regularMaps B (linearMap_comp_mem_regularMaps _ (hx U)) (hy _)
    rw [lieForm, e, lie_sum hρ'' a T.powerset
      (fun U z => Forms.shuffle U (T \ U) • B ((σ ^ (T \ U).card) (x U z)) (y (T \ U) z))
      fun U _ => Submodule.smul_mem _ _ (hreg U)]
    funext z
    simp only [Finset.sum_apply, Pi.add_apply, Forms.mul, lieForm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [show (fun z => Forms.shuffle U (T \ U) • B ((σ ^ (T \ U).card) (x U z)) (y (T \ U) z)) =
        Forms.shuffle U (T \ U) • fun z => B ((σ ^ (T \ U).card) (x U z)) (y (T \ U) z) from rfl,
      lie_smul hρ'' a _ (hreg U),
      lie_bilinear hρ hρ' B hB a (linearMap_comp_mem_regularMaps _ (hx U)) (hy _),
      lie_linearMap hρ (σ ^ (T \ U).card) (hpowρ _) a (hx U)]
    simp
  have hts : ∀ m : Finset (Root n ℓ) → S.Point → W,
      Forms.totalSign σ (Forms.totalSign σ m) = m := by
    intro m
    funext T z
    simp [Forms.totalSign, hσ, smul_smul, ← mul_pow]
  rw [Forms.sub_mul, Forms.mul_sub, hlie, Forms.ext_add, Forms.ext_mul B σ a,
    Forms.ext_mul' B σ hσ a x]
  simp only [bracketForm, Forms.int_mul B σ a x y, Forms.sum_mul, Forms.mul_sum, Forms.ext_add,
    Finset.sum_add_distrib]
  rw [add_sub_add_comm]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => by rw [Forms.ext_mul B σ, Forms.ext_mul B σ]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [Forms.ext_mul' B σ hσ, Forms.ext_mul' B σ hσ, hts]

/-- The differential anticommutes with the sign of the total degree. -/
theorem totalSign_ceOn (hρ : IsRationalRep R₀ ρ) (hσρ : ∀ h v, σ (ρ h v) = ρ h (σ v))
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    Forms.totalSign σ (S.ceOn ρ K m) = -S.ceOn ρ K (Forms.totalSign σ m) := by
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → Finset (Root n ℓ) → S.Point → W),
      Forms.totalSign σ (∑ i ∈ s, f i) = ∑ i ∈ s, Forms.totalSign σ (f i) := fun s f =>
    map_sum (AddMonoidHom.mk' (Forms.totalSign σ) (Forms.totalSign_add σ)) f s
  have hext : ∀ (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W),
      Forms.totalSign σ (Forms.ext a m) = -Forms.ext a (Forms.totalSign σ m) := by
    intro a m
    refine Forms.eq_of_single (fun m => Forms.totalSign σ (Forms.ext a m))
      (fun m => -Forms.ext a (Forms.totalSign σ m))
      (fun _ _ => by rw [Forms.ext_add, Forms.totalSign_add])
      (fun _ _ => by rw [Forms.totalSign_add, Forms.ext_add, neg_add]) (fun A f => ?_) m
    rw [Forms.ext_single, Forms.totalSign_single, Forms.ext_single]
    split_ifs with h
    · funext T z; simp [Forms.totalSign]
    · rw [Forms.totalSign_single]
      funext T z
      by_cases hT : T = {a} ∪ A
      · subst hT
        simp only [Pi.neg_apply, Forms.single_apply_self, Pi.smul_apply, map_smul, smul_smul,
          Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 h),
          Finset.card_singleton, ← neg_smul]
        congr 1
        ring
      · simp only [Pi.neg_apply, Forms.single_apply_ne hT, Pi.zero_apply, neg_zero]
  have hint : ∀ (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W),
      Forms.totalSign σ (Forms.int a m) = -Forms.int a (Forms.totalSign σ m) := by
    intro a m
    funext T z
    by_cases h : a ∈ T
    · simp [Forms.totalSign, Forms.int, h]
    · simp [Forms.totalSign, Forms.int, h, pow_succ, smul_smul, mul_comm]
  have hlie : ∀ a, Forms.totalSign σ (S.lieForm ρ a m) = S.lieForm ρ a (Forms.totalSign σ m) := by
    intro a
    funext T
    exact ((lie_smul hρ a ((-1 : ℂ) ^ T.card) (linearMap_comp_mem_regularMaps σ (hm T))).trans
      (congrArg _ (lie_linearMap hρ σ hσρ a (hm T)))).symm
  rw [ceOn, ceOn, hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sub_eq_add_neg, Forms.totalSign_add, hext, hlie, neg_sub, sub_eq_neg_add]
  congr 1
  have hneg : ∀ x : Finset (Root n ℓ) → S.Point → W,
      Forms.totalSign σ (-x) = -Forms.totalSign σ x := by
    intro x; funext T z; simp [Forms.totalSign]
  rw [hneg, bracketForm, hsum, bracketForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hext, hext, hint]
  simp only [Forms.ext, Forms.mul_neg, neg_neg]

end BorelSpace

end MatrixFactorization
