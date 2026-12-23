import Canon.Lemmas.StringNet.FaceConfig

/-!
# Amplitudes across a cut under a map supported on one side

Let `E` be a map between the state spaces of two cell decompositions with a right inverse `H`
adjoint to it, supported on the faces of a set `R` and of the matching set `R'`: its matrix in
the bases of local data is the identity on the other faces and does not depend on them. If a
functional is a multiple of another composed with `E`, the two amplitude matrices across the
cuts have the same normalised Schmidt spectrum.

## Main results

* `StringNet.schmidtSum_sideAmplitude_eq_of_supported`: the spectrum under such a map.
* `StringNet.schmidtSum_sideAmplitude_compl`: the two sides of a cut have the same spectrum.
-/

universe v u t t'

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped ComplexConjugate

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  {D V E F : Type t} [Finite D] [Fintype F] [DecidableEq F] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base : F → D} (hbase : ∀ f, M.face (base f) = f)
  {D' V' E' F' : Type t'} [Finite D'] [Fintype F'] [DecidableEq F']
  {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'} {base' : F' → D'}
  (hbase' : ∀ f, M'.face (base' f) = f)
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)

/-- The local data of a labelling with indices on a set of faces. -/
noncomputable def sideOf (R : Set F) (p : StateIndex C M o base) : SideData C M o base R :=
  fun f => faceDataOf hbase p f.1

open Classical in
/-- Local data on the two sides of a cut glued together. -/
noncomputable def glueSides (R : Set F) (a : SideData C M o base R)
    (z : SideData C M o base Rᶜ) (f : F) : FaceData C M o base f :=
  (Equiv.piEquivPiSubtypeProd (· ∈ R) _).symm (a, z) f

omit [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C] [Fintype F] [DecidableEq F] in
/-- Glued data are the data of a labelling exactly when their two parts are. -/
theorem glueSides_eq_iff (R : Set F) (a : SideData C M o base R) (z : SideData C M o base Rᶜ)
    (p : StateIndex C M o base) :
    faceDataOf hbase p = glueSides R a z ↔ sideOf hbase R p = a ∧ sideOf hbase Rᶜ p = z := by
  classical
  unfold glueSides
  refine (Equiv.eq_symm_apply (Equiv.piEquivPiSubtypeProd (· ∈ R) _)).trans ?_
  simp only [Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_mk, Prod.mk.injEq]
  rfl

include hB in
/-- A map supported on one side of a cut keeps the normalised Schmidt spectrum. -/
theorem schmidtSum_sideAmplitude_eq_of_supported
    (T : labelSumSpace ℂ C M o base →ₗ[ℂ] labelSumSpace ℂ C M' o' base')
    (U : labelSumSpace ℂ C M' o' base' →ₗ[ℂ] labelSumSpace ℂ C M o base)
    (hadj : IsStateAdjoint T U) (hinv : ∀ y, T (U y) = y)
    (φ : labelSumSpace ℂ C M o base →ₗ[ℂ] ℂ) (φ' : labelSumSpace ℂ C M' o' base' →ₗ[ℂ] ℂ)
    (c : ℂ) (hc : c ≠ 0) (hφ : ∀ x, φ x = c * φ' (T x))
    (R : Set F) (R' : Set F') [Fintype R] [Fintype ↥Rᶜ] [Fintype R'] [Fintype ↥R'ᶜ]
    (σ : SideData C M' o' base' R'ᶜ ≃ SideData C M o base Rᶜ)
    (hlocal : ∀ p q, stateInner (T (stateVec B p)) (stateVec B q) ≠ 0 →
      σ (sideOf hbase' R'ᶜ q) = sideOf hbase Rᶜ p)
    (hindep : ∀ p q p₁ q₁, σ (sideOf hbase' R'ᶜ q) = sideOf hbase Rᶜ p →
      σ (sideOf hbase' R'ᶜ q₁) = sideOf hbase Rᶜ p₁ → sideOf hbase R p = sideOf hbase R p₁ →
      sideOf hbase' R' q = sideOf hbase' R' q₁ →
      stateInner (T (stateVec B p)) (stateVec B q) =
        stateInner (T (stateVec B p₁)) (stateVec B q₁))
    (hvalid : ∀ p q, σ (sideOf hbase' R'ᶜ q) = sideOf hbase Rᶜ p → ∀ z,
      ((∃ p₁, faceDataOf hbase p₁ = glueSides R (sideOf hbase R p) (σ z)) ↔
        ∃ q₁, faceDataOf hbase' q₁ = glueSides R' (sideOf hbase' R' q) z))
    {f : ℝ → ℝ} (hf : f 0 = 0) :
    Quantum.schmidtSum f (sideAmplitude B hbase φ R) =
      Quantum.schmidtSum f (sideAmplitude B hbase' φ' R') := by
  classical
  let m : StateIndex C M o base → StateIndex C M' o' base' → ℂ :=
    fun p q => stateInner (T (stateVec B p)) (stateVec B q)
  let Rel : SideData C M o base R → SideData C M' o' base' R' → Prop := fun a a' =>
    ∃ pq : StateIndex C M o base × StateIndex C M' o' base',
      σ (sideOf hbase' R'ᶜ pq.2) = sideOf hbase Rᶜ pq.1 ∧
        sideOf hbase R pq.1 = a ∧ sideOf hbase' R' pq.2 = a'
  let g : SideData C M o base R → SideData C M' o' base' R' → ℂ := fun a a' =>
    if h : Rel a a' then m h.choose.1 h.choose.2 else 0
  have hg : ∀ p q, m p q = if σ (sideOf hbase' R'ᶜ q) = sideOf hbase Rᶜ p then
      g (sideOf hbase R p) (sideOf hbase' R' q) else 0 := by
    intro p q
    split_ifs with h
    · have hr : Rel (sideOf hbase R p) (sideOf hbase' R' q) := ⟨(p, q), h, rfl, rfl⟩
      simp only [g, dif_pos hr]
      exact hindep p q _ _ h hr.choose_spec.1 hr.choose_spec.2.1.symm hr.choose_spec.2.2.symm
    · exact by_contra fun hm => h (hlocal p q hm)
  have hgvalid : ∀ a a' z, g a a' ≠ 0 → ((∃ p, faceDataOf hbase p = glueSides R a (σ z)) ↔
      ∃ q, faceDataOf hbase' q = glueSides R' a' z) := by
    intro a a' z ha
    have hr : Rel a a' := by
      by_contra hr
      exact ha (dif_neg hr)
    obtain ⟨⟨p, q⟩, h, rfl, rfl⟩ := hr
    exact hvalid p q h z
  -- sums over labellings with given outside data are sums over inside data
  have hsum : ∀ (z : SideData C M o base Rᶜ) (u : SideData C M o base R → ℂ),
      (∀ a, (¬ ∃ p, faceDataOf hbase p = glueSides R a z) → u a = 0) →
      ∑ p, (if sideOf hbase Rᶜ p = z then u (sideOf hbase R p) else 0) = ∑ a, u a := by
    intro z u hu
    rw [← Finset.sum_fiberwise Finset.univ (sideOf hbase R)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp : ∃ p, faceDataOf hbase p = glueSides R a z
    · obtain ⟨p, hp⟩ := hp
      obtain ⟨h1, h2⟩ := (glueSides_eq_iff hbase R a z p).1 hp
      rw [Finset.sum_eq_single p]
      · rw [if_pos h2, h1]
      · intro p' hp' hne
        refine if_neg fun h => hne (faceDataOf_injective hbase ?_)
        rw [hp, (glueSides_eq_iff hbase R a z p').2 ⟨(Finset.mem_filter.1 hp').2, h⟩]
      · exact fun h => absurd (by simp [h1]) h
    · rw [hu a hp]
      refine Finset.sum_eq_zero fun p' hp' => ?_
      split_ifs with h
      · rw [(Finset.mem_filter.1 hp').2, hu a hp]
      · rfl
  have hsum' : ∀ (z : SideData C M' o' base' R'ᶜ) (u : SideData C M' o' base' R' → ℂ),
      (∀ a, (¬ ∃ q, faceDataOf hbase' q = glueSides R' a z) → u a = 0) →
      ∑ q, (if sideOf hbase' R'ᶜ q = z then u (sideOf hbase' R' q) else 0) = ∑ a, u a := by
    intro z u hu
    rw [← Finset.sum_fiberwise Finset.univ (sideOf hbase' R')]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp : ∃ q, faceDataOf hbase' q = glueSides R' a z
    · obtain ⟨q, hq⟩ := hp
      obtain ⟨h1, h2⟩ := (glueSides_eq_iff hbase' R' a z q).1 hq
      rw [Finset.sum_eq_single q]
      · rw [if_pos h2, h1]
      · intro q' hq' hne
        refine if_neg fun h => hne (faceDataOf_injective hbase' ?_)
        rw [hq, (glueSides_eq_iff hbase' R' a z q').2 ⟨(Finset.mem_filter.1 hq').2, h⟩]
      · exact fun h => absurd (by simp [h1]) h
    · rw [hu a hp]
      refine Finset.sum_eq_zero fun q' hq' => ?_
      split_ifs with h
      · rw [(Finset.mem_filter.1 hq').2, hu a hp]
      · rfl
  let K' := sideAmplitude B hbase' φ' R'
  have hK' : ∀ a' z, (¬ ∃ q, faceDataOf hbase' q = glueSides R' a' z) → K' a' z = 0 :=
    fun a' z h => dataAmplitude_of_not_exists B hbase' φ' h
  let h : Matrix (SideData C M o base R) (SideData C M' o' base' R') ℂ :=
    Matrix.of fun a a' => conj (g a a')
  have hK : sideAmplitude B hbase φ R = conj c • (h * K').reindex (Equiv.refl _) σ := by
    ext a z
    simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Matrix.mul_apply, h, Matrix.of_apply, smul_eq_mul]
    by_cases hp : ∃ p, faceDataOf hbase p = glueSides R a z
    · obtain ⟨p, hp⟩ := hp
      obtain ⟨rfl, rfl⟩ := (glueSides_eq_iff hbase R a z p).1 hp
      change dataAmplitude B hbase φ (glueSides R _ _) = _
      rw [← hp, dataAmplitude_faceDataOf, hφ, map_mul,
        ← sum_stateInner_smul_stateVec B hB (T (stateVec B p)), map_sum, map_sum]
      congr 1
      refine Eq.trans ?_ (hsum' (σ.symm (sideOf hbase Rᶜ p))
        (fun a' => conj (g (sideOf hbase R p) a') * K' a' (σ.symm (sideOf hbase Rᶜ p)))
        fun a' ha' => by rw [hK' _ _ ha', mul_zero])
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, smul_eq_mul, map_mul, show stateInner (T (stateVec B p)) (stateVec B q) =
        m p q from rfl, hg]
      by_cases hσ : σ (sideOf hbase' R'ᶜ q) = sideOf hbase Rᶜ p
      · rw [if_pos hσ, if_pos (σ.eq_symm_apply.2 hσ)]
        congr 1
        rw [← hσ, σ.symm_apply_apply, ← dataAmplitude_faceDataOf B hbase' φ']
        exact congrArg _ ((glueSides_eq_iff hbase' R' _ _ q).2 ⟨rfl, rfl⟩)
      · rw [if_neg hσ, if_neg fun e => hσ (σ.eq_symm_apply.1 e), map_zero, zero_mul]
    · change dataAmplitude B hbase φ (glueSides R a z) = _
      rw [dataAmplitude_of_not_exists B hbase φ hp, Finset.sum_eq_zero, mul_zero]
      intro a' _
      by_cases ha : g a a' = 0
      · rw [ha, map_zero, zero_mul]
      · refine mul_eq_zero_of_right _ (hK' a' _ fun hq => hp ?_)
        have := (hgvalid a a' (σ.symm z) ha).2 hq
        rwa [σ.apply_symm_apply] at this
  -- the coefficients of `U` are the conjugates of those of `T`
  have hUT : ∀ q q', ∑ p, m p q' * conj (m p q) = if q = q' then 1 else 0 := by
    intro q q'
    rw [← stateInner_stateVec B hB q q']
    conv_rhs => rw [← hinv (stateVec B q), ← sum_stateInner_smul_stateVec B hB (U (stateVec B q)),
      map_sum]
    change _ = stateInnerLeft (stateVec B q') _
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm,
      show stateInner (U (stateVec B q)) (stateVec B p) = conj (m p q) by
        rw [← conj_stateInner, ← hadj]]
    rfl
  have hfix : h.conjTranspose * (h * K') = K' := by
    ext a'' z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h, Matrix.of_apply, RCLike.star_def,
      Complex.conj_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    have key : ∀ a', ∑ a, g a a'' * (conj (g a a') * K' a' z) =
        if a' = a'' then K' a' z else 0 := by
      intro a'
      simp only [← mul_assoc, ← Finset.sum_mul]
      by_cases hq' : ∃ q, faceDataOf hbase' q = glueSides R' a' z
      swap
      · simp [hK' a' z hq']
      by_cases hq'' : ∃ q, faceDataOf hbase' q = glueSides R' a'' z
      · obtain ⟨q, hq⟩ := hq'
        obtain ⟨rfl, hz⟩ := (glueSides_eq_iff hbase' R' a' z q).1 hq
        obtain ⟨q₂, hq₂⟩ := hq''
        obtain ⟨rfl, hz₂⟩ := (glueSides_eq_iff hbase' R' a'' z q₂).1 hq₂
        rw [← hsum (σ z) (fun a => g a (sideOf hbase' R' q₂) * conj (g a (sideOf hbase' R' q)))]
        · rw [show (∑ p, if sideOf hbase Rᶜ p = σ z then g (sideOf hbase R p) (sideOf hbase' R' q₂) *
              conj (g (sideOf hbase R p) (sideOf hbase' R' q)) else 0) =
              ∑ p, m p q₂ * conj (m p q) from Finset.sum_congr rfl fun p _ => by
            rw [hg, hg, hz, hz₂]
            by_cases h1 : σ z = sideOf hbase Rᶜ p
            · rw [if_pos h1, if_pos h1, if_pos h1.symm]
            · rw [if_neg h1, if_neg h1, if_neg fun e => h1 e.symm, zero_mul], hUT]
          have hiff : q = q₂ ↔ sideOf hbase' R' q = sideOf hbase' R' q₂ :=
            ⟨fun e => e ▸ rfl, fun e => faceDataOf_injective hbase' (by rw [hq, hq₂, e])⟩
          split_ifs with h1 h2 h2
          · rw [one_mul]
          · exact absurd (hiff.1 h1) h2
          · exact absurd (hiff.2 h2) h1
          · rw [zero_mul]
        · intro a ha
          by_cases h1 : g a (sideOf hbase' R' q) = 0
          · rw [h1, map_zero, mul_zero]
          · exact absurd ((hgvalid a _ z h1).2 ⟨q, hq⟩) ha
      · rw [if_neg fun e : a' = a'' => hq'' (e ▸ hq'), Finset.sum_eq_zero, zero_mul]
        intro a _
        by_cases h1 : g a a' = 0
        · rw [h1, map_zero, mul_zero]
        by_cases h2 : g a a'' = 0
        · rw [h2, zero_mul]
        exact absurd ((hgvalid a a'' z h2).1 ((hgvalid a a' z h1).2 hq')) hq''
    rw [Finset.sum_congr rfl fun a' _ => key a', Finset.sum_ite_eq' Finset.univ a'',
      if_pos (Finset.mem_univ _)]
  rw [hK, Quantum.schmidtSum_smul ((map_ne_zero _).2 hc) _ hf,
    Quantum.schmidtSum_reindex _ _ _ hf, Quantum.schmidtSum_mul_of_fixed h K' hfix hf]

omit [DaggerCategory C] [IsCStarFusion C] [Fintype F] in
/-- The two sides of a cut have the same normalised Schmidt spectrum. -/
theorem schmidtSum_sideAmplitude_compl
    (φ : labelSumSpace ℂ C M o base →ₗ[ℂ] ℂ) (R : Set F) [Fintype R] [Fintype ↥Rᶜ]
    [Fintype ↥Rᶜᶜ] {f : ℝ → ℝ} (hf : f 0 = 0) :
    Quantum.schmidtSum f (sideAmplitude B hbase φ Rᶜ) =
      Quantum.schmidtSum f (sideAmplitude B hbase φ R) := by
  classical
  let e : SideData C M o base R ≃ SideData C M o base Rᶜᶜ :=
    { toFun := fun a g => a ⟨g.1, not_not.1 g.2⟩
      invFun := fun b g => b ⟨g.1, fun h => h g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : sideAmplitude B hbase φ Rᶜ =
      (sideAmplitude B hbase φ R).transpose.reindex (Equiv.refl _) e := by
    ext z b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Equiv.refl_symm, Equiv.refl_apply, sideAmplitude, Matrix.of_apply]
    refine congrArg (dataAmplitude B hbase φ) (funext fun g => ?_)
    by_cases hg : g ∈ R
    · have hg' : g ∉ Rᶜ := fun h => h hg
      simp only [Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, dif_pos hg, dif_neg hg']
      rfl
    · have hg' : g ∈ Rᶜ := hg
      simp only [Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, dif_neg hg, dif_pos hg']
  rw [h, Quantum.schmidtSum_reindex _ _ _ hf, Quantum.schmidtSum_transpose _ hf]

end StringNet
