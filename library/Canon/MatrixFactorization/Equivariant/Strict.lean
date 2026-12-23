import Canon.MatrixFactorization.Equivariant.Category

/-!
# Factorizations with an equivariant differential

If the differential of a matrix factorization commutes with the unipotent radicals, then it is an
equivariant factorization with no corrections.
-/

noncomputable section

namespace MatrixFactorization

namespace Forms

variable {I : Type*} [LinearOrder I] {Z : Type*} {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']

/-- The value of a generator times a form. -/
theorem ext_apply (a : I) (m : Finset I → Z → V) (S : Finset I) (z : Z) :
    ext a m S z = if a ∈ S then shuffle {a} (S.erase a) • m (S.erase a) z else 0 := by
  rw [ext, mul]
  by_cases h : a ∈ S
  · rw [if_pos h, Finset.sum_eq_single {a} (fun T _ hT => by simp [single_apply_ne hT])
      (fun hT => absurd (Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 h)) hT)]
    simp [single_apply_self, Finset.sdiff_singleton_eq_erase]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun T hT => ?_
    have : T ≠ {a} := fun e =>
      h (Finset.singleton_subset_iff.1 (e ▸ Finset.mem_powerset.1 hT))
    simp [single_apply_ne this]

/-- An odd operator of degree zero on forms: pointwise linear maps with the sign of the degree. -/
def signedMap (L : Z → V →ₗ[ℂ] V') (m : Finset I → Z → V) : Finset I → Z → V' :=
  fun S z => (-1 : ℂ) ^ S.card • L z (m S z)

omit [LinearOrder I] in
theorem signedMap_add (L : Z → V →ₗ[ℂ] V') (m m' : Finset I → Z → V) :
    signedMap L (m + m') = signedMap L m + signedMap L m' := by
  funext S z
  simp [signedMap]

omit [LinearOrder I] in
theorem signedMap_neg (L : Z → V →ₗ[ℂ] V') (m : Finset I → Z → V) :
    signedMap L (-m) = -signedMap L m := by
  funext S z
  simp [signedMap]

omit [LinearOrder I] in
theorem signedMap_sub (L : Z → V →ₗ[ℂ] V') (m m' : Finset I → Z → V) :
    signedMap L (m - m') = signedMap L m - signedMap L m' := by
  rw [sub_eq_add_neg, signedMap_add, signedMap_neg, ← sub_eq_add_neg]

omit [LinearOrder I] in
theorem signedMap_sum {α : Type*} (L : Z → V →ₗ[ℂ] V') (s : Finset α)
    (m : α → Finset I → Z → V) :
    signedMap L (∑ i ∈ s, m i) = ∑ i ∈ s, signedMap L (m i) :=
  map_sum (AddMonoidHom.mk' (signedMap L) (signedMap_add L)) m s

omit [LinearOrder I] in
theorem signedMap_signedMap (L : Z → V' →ₗ[ℂ] V'') (L' : Z → V →ₗ[ℂ] V')
    (m : Finset I → Z → V) :
    signedMap L (signedMap L' m) = fun S z => L z (L' z (m S z)) := by
  funext S z
  simp [signedMap, smul_smul, ← mul_pow]

theorem signedMap_ext (L : Z → V →ₗ[ℂ] V') (a : I) (m : Finset I → Z → V) :
    signedMap L (ext a m) = -ext a (signedMap L m) := by
  funext S z
  simp only [signedMap, ext_apply, Pi.neg_apply]
  split_ifs with h
  · rw [map_smul, smul_smul, smul_smul, ← neg_smul, ← Finset.card_erase_add_one h]
    congr 1
    ring
  · simp

theorem signedMap_int (L : Z → V →ₗ[ℂ] V') (a : I) (m : Finset I → Z → V) :
    signedMap L (int a m) = -int a (signedMap L m) := by
  funext S z
  simp only [signedMap, int, Pi.neg_apply]
  split_ifs with h
  · simp
  · rw [map_smul, smul_smul, smul_smul, ← neg_smul, Finset.card_insert_of_notMem h]
    congr 1
    ring

end Forms

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}

/-- The action of a root commutes with operators that commute with its one-parameter subgroup. -/
theorem lie_pointwise (hρ : IsRationalRep R₀ ρ) {L : S.Point → W →ₗ[ℂ] W'} (a : Root n ℓ)
    (hL : ∀ t z w, L (rootSubgroup (G := G) a t • z) (ρ (rootSubgroup (G := G) a t) w) =
      ρ' (rootSubgroup (G := G) a t) (L z w))
    {f : S.Point → W} (hf : f ∈ regularMaps S.ring W) :
    S.lie ρ' a (fun z => L z (f z)) = fun z => L z (S.lie ρ a f z) := by
  have h := curveDeriv_linearMap (LinearMap.pi fun z => (L z).comp (LinearMap.proj z) :
    (S.Point → W) →ₗ[ℂ] (S.Point → W')) (curve_mem hρ a hf)
  calc S.lie ρ' a (fun z => L z (f z))
      = curveDeriv fun t => (LinearMap.pi fun z => (L z).comp (LinearMap.proj z) :
          (S.Point → W) →ₗ[ℂ] (S.Point → W')) (S.mapRep ρ (rootSubgroup (G := G) a t) f) := by
        rw [lie]
        congr 1
        funext t z
        have := hL t ((rootSubgroup (G := G) a t)⁻¹ • z) (f ((rootSubgroup (G := G) a t)⁻¹ • z))
        rw [smul_inv_smul] at this
        simp [this]
    _ = _ := h

theorem signedMap_mem_cochains {L : S.Point → W →ₗ[ℂ] W'}
    (hL : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W') {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : Forms.signedMap L m ∈ S.cochains W' := fun T =>
  Submodule.smul_mem _ ((-1 : ℂ) ^ T.card) (apply_mem_regularMaps hL (hm T))

/-- An equivariant odd operator anticommutes with the Chevalley–Eilenberg differential. -/
theorem ceOn_signedMap (hρ : IsRationalRep R₀ ρ) (hρ' : IsRationalRep R₀ ρ')
    {L : S.Point → W →ₗ[ℂ] W'} (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W')
    (hL : ∀ (a : Root n ℓ) t z w, L (rootSubgroup (G := G) a t • z) (ρ (rootSubgroup (G := G) a t) w) =
      ρ' (rootSubgroup (G := G) a t) (L z w))
    (K : Finset (Fin ℓ)) {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.ceOn ρ' K (Forms.signedMap L m) = -Forms.signedMap L (S.ceOn ρ K m) := by
  have hlie : ∀ a, S.lieForm ρ' a (Forms.signedMap L m) =
      Forms.signedMap L (S.lieForm ρ a m) := fun a => funext fun T =>
    (lie_smul hρ' a ((-1 : ℂ) ^ T.card) (apply_mem_regularMaps hreg (hm T))).trans
      (congrArg _ (lie_pointwise hρ a (hL a) (hm T)))
  rw [ceOn, ceOn, Forms.signedMap_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hbr : S.bracketForm a (Forms.signedMap L m) =
      -Forms.signedMap L (S.bracketForm a m) := by
    rw [bracketForm, bracketForm, Forms.signedMap_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Forms.signedMap_ext, Forms.signedMap_int, Forms.ext_neg, neg_neg]
  rw [hlie, hbr, Forms.signedMap_sub, Forms.signedMap_ext]
  abel

/-- A field with no corrections acts with the sign of the degree of a form. -/
theorem act_single_empty (hσ : ∀ w, σ (σ w) = w) {L : S.Point → W →ₗ[ℂ] W'}
    (hodd : ∀ z w, σ' (L z w) = -L z (σ w)) (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' (Forms.single ∅ L) m = Forms.signedMap L m := by
  rw [act, Forms.single_empty_mul]
  funext T z
  have h : ∀ k : ℕ, (conjParity σ σ' ^ k) (L z) = (-1 : ℂ) ^ k • L z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      ext w
      simp [hodd, hσ, pow_succ']
  simp [h, Forms.signedMap]

end BorelSpace

variable (S : BorelSpace G R₀ n ℓ) (F : S.Point → ℂ)

/-- A matrix factorization whose differential commutes with the unipotent radicals and has the
weight of `t` for `G × T^ℓ × T_sc`, as an equivariant factorization with no corrections. -/
def EquivariantFactorization.ofStrict {split : Bool} {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (hρ : IsRationalRep R₀ ρ) (σ : W →ₗ[ℂ] W)
    (hσ : ∀ w, σ (σ w) = w) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w))
    (D : S.Point → W →ₗ[ℂ] W) (hreg : ∀ w, (fun z => D z w) ∈ regularMaps S.ring W)
    (hodd : ∀ z w, σ (D z w) = -D z (σ w))
    (hweight : ∀ (s : StrongGroup G n ℓ) z w,
      D (strongIncl G n ℓ s • z) (ρ (strongIncl G n ℓ s) w) =
        (s.2.2.2 : ℂ) • ρ (strongIncl G n ℓ s) (D z w))
    (hroot : ∀ (a : Root n ℓ) t z w, D (rootSubgroup (G := G) a t • z) (ρ (rootSubgroup (G := G) a t) w) =
      ρ (rootSubgroup (G := G) a t) (D z w))
    (hsq : ∀ z w, D z (D z w) = F z • w) : EquivariantFactorization S F true split where
  carrier := W
  rep := ρ
  rational := hρ
  sign := σ
  sign_sign := hσ
  sign_rep := hσρ
  diff := Forms.single ∅ D
  homogeneous :=
    { regular := fun T w => by
        by_cases h : T = ∅
        · subst h; simpa [Forms.single_apply_self] using hreg w
        · simp only [Forms.single_apply_ne h]
          exact Submodule.zero_mem _
      parity := fun T z w => by
        by_cases h : T = ∅
        · subst h; simp [Forms.single_apply_self, hodd]
        · simp [Forms.single_apply_ne h]
      equivariant := fun s T z w => by
        by_cases h : T = ∅
        · subst h; simp [Forms.single_apply_self, hweight]
        · simp [Forms.single_apply_ne h] }
  filtered := ⟨1, fun k => if k = 0 then ⊤ else ⊥, rfl, rfl, fun i j hij => by
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, show j ≠ 0 by omega],
    fun k h w hw => by
      by_cases hk : k = 0
      · simp [hk]
      · simp_all,
    fun k w hw => by
      by_cases hk : k = 0
      · simp [hk]
      · simp_all,
    fun T hT z k w _ => by simp [Forms.single_apply_ne hT]⟩
  total_total m hm := by
    simp only [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.act_single_empty hσ hodd]
    rw [BorelSpace.ceOn_add hρ (BorelSpace.ceOn_mem_cochains hρ hm)
        (BorelSpace.signedMap_mem_cochains hreg hm), BorelSpace.ceOn_ceOn hρ hm,
      BorelSpace.ceOn_signedMap hρ hρ hreg hroot _ hm, Forms.signedMap_add,
      Forms.signedMap_signedMap, zero_add, neg_add_cancel_left]
    funext T z
    exact hsq z _
  diff_of_copy_ne := fun _ _ ⟨_, ha, _⟩ => Forms.single_apply_ne (Finset.ne_empty_of_mem ha) D

end MatrixFactorization
