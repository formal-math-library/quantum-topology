import Canon.Lemmas.ComplementaryLemmas.Hecke.GLOneRat
import Canon.Lemmas.SingularCohomology.Basic
import Canon.NumberTheory.Automorphic.LocallySymmetric

open CategoryTheory Limits Opposite TopologicalSpace NumberField TensorProduct

/-- Characterisation: `G(ℤ) = G ∩ GL_n(ℤ)` is an arithmetic subgroup of `G(ℚ)`.
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
theorem isArithmetic_inf_integralSubgroup {n : ℕ} (G : Subgroup (GL (Fin n) ℚ)) :
    Matrix.GeneralLinearGroup.IsArithmeticSubgroup G
      (G ⊓ Matrix.GeneralLinearGroup.integralSubgroup n) :=
  ⟨inf_le_left, Subgroup.Commensurable.refl _⟩

/-- Characterisation: `G ∩ Γ(N)` is a congruence subgroup of `G(ℚ)` for `N ≥ 1`.
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
theorem isCongruence_inf_principalCongruenceSubgroup {n : ℕ} (G : Subgroup (GL (Fin n) ℚ))
    (N : ℕ) (hN : 0 < N) :
    Matrix.GeneralLinearGroup.IsCongruenceSubgroup G
      (G ⊓ Matrix.GeneralLinearGroup.principalCongruenceSubgroup n N) :=
  ⟨inf_le_left, N, hN, le_rfl, by rw [Subgroup.relIndex_self]; exact one_ne_zero⟩

/-- Degenerate: `Γ(1) = GL_n(ℤ)` (every integral matrix is `≡ 1 mod 1`).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
theorem principalCongruenceSubgroup_one (n : ℕ) :
    Matrix.GeneralLinearGroup.principalCongruenceSubgroup n 1 =
      Matrix.GeneralLinearGroup.integralSubgroup n := by
  unfold Matrix.GeneralLinearGroup.principalCongruenceSubgroup
    Matrix.GeneralLinearGroup.integralSubgroup
  rw [MonoidHom.range_eq_map]
  congr 1
  exact eq_top_iff.2 fun g _ => MonoidHom.mem_ker.2
    (Units.ext (Matrix.ext fun _ _ => Subsingleton.elim (α := ZMod 1) _ _))

/-- Non-instance: `GL_1(ℚ) = ℚ^×` is not an arithmetic subgroup of itself (`GL_1(ℤ) = {±1}` has
infinite index: no positive power of `2` is a unit of `ℤ`).
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
theorem not_isArithmeticSubgroup_top_one :
    ¬ Matrix.GeneralLinearGroup.IsArithmeticSubgroup (⊤ : Subgroup (GL (Fin 1) ℚ)) ⊤ := by
  rintro ⟨-, -, h⟩
  rw [top_inf_eq, Subgroup.relIndex_top_right] at h
  obtain ⟨m, hm, -, g, hg⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h
    (Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℚ) two_ne_zero))
  have hd := congrArg (fun x => ((Matrix.GeneralLinearGroup.det x : ℚˣ) : ℚ)) hg
  simp only [Matrix.GeneralLinearGroup.map_det, map_pow, Matrix.GeneralLinearGroup.det_scalar,
    Units.coe_map, Units.val_pow_eq_pow_val, Fintype.card_fin, pow_one, Units.val_mk0,
    MonoidHom.coe_coe, Int.coe_castRingHom] at hd
  rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det g) with h1 | h1 <;>
    rw [h1] at hd
  · rw [Units.val_one, Int.cast_one] at hd
    exact (one_lt_pow₀ one_lt_two hm.ne').ne hd
  · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hd
    exact (neg_one_lt_zero.trans (pow_pos two_pos m)).ne hd

open Matrix.GeneralLinearGroup in
/-- Characterisation: every congruence subgroup of `G(ℚ)` is arithmetic (`Γ(N)` has finite index
in `GL_n(ℤ)`), so the congruence topology is coarser than the arithmetic one.
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
theorem isArithmeticSubgroup_of_isCongruenceSubgroup {n : ℕ} {G H : Subgroup (GL (Fin n) ℚ)}
    (hH : Matrix.GeneralLinearGroup.IsCongruenceSubgroup G H) :
    Matrix.GeneralLinearGroup.IsArithmeticSubgroup G H := by
  obtain ⟨hHG, N, hN, hle, hidx⟩ := hH
  have : NeZero N := ⟨hN.ne'⟩
  set f := Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℚ)
  set ρ := Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod N))
  have hf : Function.Injective f := fun a b hab => Units.ext (Matrix.ext fun i j =>
    Int.cast_injective (congrArg (fun x : GL (Fin n) ℚ => x i j) hab))
  have hΓZ : principalCongruenceSubgroup n N ≤ integralSubgroup n := Subgroup.map_le_range _ _
  have hΓ : (principalCongruenceSubgroup n N).relIndex (integralSubgroup n) ≠ 0 := by
    have hZ : integralSubgroup n = Subgroup.map f ⊤ := MonoidHom.range_eq_map f
    have hP : principalCongruenceSubgroup n N = Subgroup.map f ρ.ker := rfl
    rw [hZ, hP, Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_top_right,
      Subgroup.index_ker]
    have : Finite (GL (Fin n) (ZMod N)) :=
      Finite.of_injective (fun u : GL (Fin n) (ZMod N) => (u : Matrix (Fin n) (Fin n) (ZMod N)))
        fun _ _ h => Units.ext h
    exact Nat.card_pos.ne'
  refine ⟨hHG, ?_⟩
  have h1 : H.Commensurable (G ⊓ principalCongruenceSubgroup n N) :=
    ⟨by rw [Subgroup.relIndex_eq_one.mpr hle]; exact one_ne_zero, hidx⟩
  have h2 : (G ⊓ principalCongruenceSubgroup n N).Commensurable (G ⊓ integralSubgroup n) := by
    refine ⟨?_, ?_⟩
    · rw [inf_comm G, inf_comm G]
      exact Subgroup.relIndex_inter_ne_zero hΓ G
    · rw [Subgroup.relIndex_eq_one.mpr (inf_le_inf_left G hΓZ)]
      exact one_ne_zero
  exact h1.trans h2

/-- Characterisation: for the discrete topology (`⊥ ∈ 𝓢`) the map `Γ → Γ̂` is injective.
Catalogue: nt-con-congruence-completion-and-arithmetic-completion-of-an-arithm. -/
theorem toCosetCompletion_injective_of_bot_mem {Γ : Type*} [Group Γ] (𝓢 : Set (Subgroup Γ))
    (h : ⊥ ∈ 𝓢) : Function.Injective (Subgroup.toCosetCompletion 𝓢) := fun g g' hg => by
  have h1 : (g : Γ ⧸ (⊥ : Subgroup Γ)) = g' :=
    congrArg (fun x : Subgroup.CosetCompletion 𝓢 => x.1 ⟨⊥, h⟩) hg
  rwa [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at h1

/-- The identity of `G(ℚ)` lies in the congruence kernel.
Catalogue: nt-def-congruence-kernel. -/
theorem toCosetCompletion_one_mem_congruenceKernel {n : ℕ} (G : Subgroup (GL (Fin n) ℚ)) :
    Subgroup.toCosetCompletion _ (1 : G) ∈ Matrix.GeneralLinearGroup.congruenceKernel G :=
  rfl

/-- Characterisation: `g ∈ G(ℚ)` with image in `C(G)` lies in every arithmetic congruence subgroup.
Catalogue: nt-def-congruence-kernel. -/
theorem mem_of_toCosetCompletion_mem_congruenceKernel {n : ℕ} (G : Subgroup (GL (Fin n) ℚ))
    (g : G) (hg : Subgroup.toCosetCompletion _ g ∈ Matrix.GeneralLinearGroup.congruenceKernel G)
    (H : Subgroup G) (_hA : Matrix.GeneralLinearGroup.IsArithmeticSubgroup G (H.map G.subtype))
    (hC : Matrix.GeneralLinearGroup.IsCongruenceSubgroup G (H.map G.subtype)) : g ∈ H := by
  have h1 : (g : G ⧸ H) = ((1 : G) : G ⧸ H) :=
    congrArg (fun x : Matrix.GeneralLinearGroup.CongruenceCompletion G => x.1 ⟨H, hC⟩) hg
  rw [QuotientGroup.eq, mul_one] at h1
  exact inv_mem_iff.mp h1

section LocallySymmetric

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  (Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F)))
  (K : Subgroup (GL (Fin n) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))

/-- The class in `X_K` of a point of `GL_n(F ⊗ ℝ) × GL_n(𝔸_{F,f})`. -/
noncomputable abbrev lssMk (x : GL (Fin n) (InfiniteAdeleRing F) ×
    GL (Fin n) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) : LocallySymmetricSpace Kinf K :=
  DoubleCoset.mk (glDiagonal F n).range ((glArchimedeanLevel F n Kinf).prod K) x

/-- Characterisation: positive real (here rational) scalars at infinity act trivially on `X_K`.
Catalogue: nt-def-locally-symmetric-space-3. -/
theorem lssMk_mul_positiveScalar (x : GL (Fin n) (InfiniteAdeleRing F) ×
    GL (Fin n) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) (q : ℚ) (hq : 0 < q) :
    lssMk Kinf K (x.1 * Matrix.GeneralLinearGroup.scalar (Fin n)
      (Units.map (algebraMap F (InfiniteAdeleRing F)).toMonoidHom
        (Units.mk0 (q : F) (by exact_mod_cast hq.ne'))), x.2) = lssMk Kinf K x := by
  set c : (InfiniteAdeleRing F)ˣ := Units.map (algebraMap F (InfiniteAdeleRing F)).toMonoidHom
    (Units.mk0 (q : F) (by exact_mod_cast hq.ne'))
  have hs : Matrix.GeneralLinearGroup.scalar (Fin n) c ∈ glArchimedeanLevel F n Kinf :=
    Subgroup.subset_closure (Or.inr ⟨c, subset_closure ⟨q, hq, rfl⟩, rfl⟩)
  refine (DoubleCoset.eq _ _ _ _).2
    ⟨1, one_mem _, ((Matrix.GeneralLinearGroup.scalar (Fin n) c)⁻¹, 1),
    Subgroup.mem_prod.2 ⟨inv_mem hs, one_mem K⟩,
    Prod.ext (by simp only [one_mul, Prod.mk_mul_mk, mul_inv_cancel_right, mul_one, Prod.mk.eta])
      (by simp only [one_mul, Prod.mk_mul_mk, mul_inv_cancel_right, mul_one, Prod.mk.eta])⟩

/-- Characterisation: `X_K` is a quotient by `GL_n(F)` acting diagonally on the left.
Catalogue: nt-def-locally-symmetric-space-3. -/
theorem lssMk_glDiagonal_mul (γ : GL (Fin n) F) (x : GL (Fin n) (InfiniteAdeleRing F) ×
    GL (Fin n) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    lssMk Kinf K (glDiagonal F n γ * x) = lssMk Kinf K x :=
  (DoubleCoset.eq _ _ _ _).2 ⟨(glDiagonal F n γ)⁻¹, (glDiagonal F n).range.inv_mem ⟨γ, rfl⟩, 1,
    one_mem _, by rw [mul_one, inv_mul_cancel_left]⟩

/-- Characterisation: `X_K` is a quotient by the level `K` acting on the right at finite places.
Catalogue: nt-def-locally-symmetric-space-3. -/
theorem lssMk_mul_level (x : GL (Fin n) (InfiniteAdeleRing F) ×
    GL (Fin n) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) (k) (hk : k ∈ K) :
    lssMk Kinf K (x * (1, k)) = lssMk Kinf K x :=
  (DoubleCoset.eq _ _ _ _).2 ⟨1, one_mem _, (1, k⁻¹), Subgroup.mem_prod.2 ⟨one_mem _, K.inv_mem hk⟩,
    Prod.ext (by simp only [one_mul, Prod.fst_mul, mul_one])
      (by simp only [one_mul, Prod.snd_mul, mul_inv_cancel_right])⟩

end LocallySymmetric

/-- Degenerate: for `n = 0` the locally symmetric space `X_K` is a point.
Catalogue: nt-def-locally-symmetric-space-3. -/
theorem locallySymmetricSpace_subsingleton_zero {F : Type} [Field F] [NumberField F]
    (Kinf : Subgroup (GL (Fin 0) (InfiniteAdeleRing F)))
    (K : Subgroup (GL (Fin 0) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))) :
    Subsingleton (LocallySymmetricSpace Kinf K) := by
  have : ∀ {R : Type} [CommRing R], Subsingleton (GL (Fin 0) R) := fun {R} _ =>
    ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    rw [Subsingleton.elim x y])⟩

/-- Exclusion: for `F = ℚ`, `n = 1`, `K_∞ = K = 1`, the classes of `(-1, 1)` and `1` in `X_K`
differ (the sign at infinity is absorbed neither by `ℝ_{>0}` nor by `ℚ^×`).
Catalogue: nt-def-locally-symmetric-space-3. -/
theorem locallySymmetricSpace_rat_one_mk_neg_one_ne_mk_one :
    (DoubleCoset.mk (glDiagonal ℚ 1).range
        ((glArchimedeanLevel ℚ 1 (⊥ : Subgroup (GL (Fin 1) (InfiniteAdeleRing ℚ)))).prod
          (⊥ : Subgroup (GL (Fin 1) (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ))))
        ((-1 : GL (Fin 1) (InfiniteAdeleRing ℚ)), 1) :
        LocallySymmetricSpace (⊥ : Subgroup (GL (Fin 1) (InfiniteAdeleRing ℚ)))
          (⊥ : Subgroup (GL (Fin 1) (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)))) ≠
      DoubleCoset.mk _ _ 1 := by
  intro he0
  let φ : InfiniteAdeleRing ℚ →+* ℝ :=
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).comp
      (Pi.evalRingHom _ Rat.infinitePlace)
  have hφc : Continuous φ :=
    (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal _).continuous.comp
      (continuous_apply _)
  have hφq : ∀ q : ℚ, φ (algebraMap ℚ _ q) = q := fun q =>
    RingHom.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ _)) (Rat.castHom ℝ)) q
  let ψ : GL (Fin 1) (InfiniteAdeleRing ℚ) →* ℝˣ :=
    (Units.map φ.toMonoidHom).comp Matrix.GeneralLinearGroup.det
  let P : Subgroup (GL (Fin 1) (InfiniteAdeleRing ℚ)) :=
    { carrier := {g | 0 < ((ψ g : ℝˣ) : ℝ)}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul] at ha hb ⊢
        exact mul_pos ha hb
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_inv, Units.val_inv_eq_inv_val] at ha ⊢
        exact inv_pos.2 ha }
  have hcl : closure ((fun q : ℚ => algebraMap ℚ (InfiniteAdeleRing ℚ) q) '' Set.Ioi 0) ⊆
      φ ⁻¹' Set.Ici 0 := by
    refine closure_minimal ?_ (isClosed_Ici.preimage hφc)
    rintro _ ⟨q, hq, rfl⟩
    simp only [Set.mem_preimage, Set.mem_Ici, hφq]
    exact_mod_cast (le_of_lt hq)
  have hP : glArchimedeanLevel ℚ 1 ⊥ ≤ P := by
    refine (Subgroup.closure_le P).2 ?_
    rintro g (hg | ⟨c, hc, rfl⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_bot] at hg; rw [hg]; exact P.one_mem
    · have h0 : 0 ≤ φ c := hcl hc
      have hne : φ c ≠ 0 := fun h => by
        have := congrArg φ c.mul_inv
        rw [map_mul, h, zero_mul, map_one] at this
        exact zero_ne_one this
      show 0 < ((ψ _ : ℝˣ) : ℝ)
      simp only [ψ, MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe]
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
      simp only [Matrix.GeneralLinearGroup.scalar, Units.coe_map]
      exact lt_of_le_of_ne h0 (Ne.symm hne)
  obtain ⟨h, ⟨γ, rfl⟩, k, hk, he⟩ :=
    (DoubleCoset.eq _ _ ((-1 : GL (Fin 1) (InfiniteAdeleRing ℚ)), 1) 1).1 he0
  obtain ⟨hk1, hk2⟩ := Subgroup.mem_prod.1 hk
  rw [Subgroup.mem_bot] at hk2
  have hf := congrArg Prod.snd he
  have hi := congrArg Prod.fst he
  simp only [Prod.snd_mul, Prod.fst_mul, hk2, mul_one, Prod.snd_one, Prod.fst_one] at hf hi
  have hγ : (γ : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = 1 := by
    have h00 := congrArg (fun g : GL (Fin 1) (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ) =>
      g.val 0 0) hf
    simp [glDiagonal] at h00
    obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField ℚ)
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) := ⟨p, hp, hp0⟩
    have : Nontrivial (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ) := ⟨⟨0, 1, fun h => zero_ne_one
      (congrArg (fun x : IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ => x v) h)⟩⟩
    exact (algebraMap ℚ _).injective (h00.symm.trans (map_one _).symm)
  have h1 : ((ψ (glDiagonal ℚ 1 γ).1 : ℝˣ) : ℝ) = 1 := by
    simp [ψ, glDiagonal, hγ]
  have h2 : ((ψ (-1) : ℝˣ) : ℝ) = -1 := by
    simp [ψ]
  have hψ := congrArg (fun g => ((ψ g : ℝˣ) : ℝ)) hi
  have hpos : 0 < ((ψ k.1 : ℝˣ) : ℝ) := hP hk1
  simp only [map_one, map_mul, Units.val_mul, Units.val_one, h1, h2] at hψ
  linarith

/-- Corollary of `locallySymmetricSpace_rat_one_mk_neg_one_ne_mk_one`: for `F = ℚ`, `n = 1`,
`K_∞ = K = 1`, `X_K` is not a point.
Catalogue: nt-def-locally-symmetric-space-3. -/
theorem not_subsingleton_locallySymmetricSpace_rat_one :
    ¬ Subsingleton (LocallySymmetricSpace (⊥ : Subgroup (GL (Fin 1) (InfiniteAdeleRing ℚ)))
      (⊥ : Subgroup (GL (Fin 1) (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)))) := fun hs =>
  locallySymmetricSpace_rat_one_mk_neg_one_ne_mk_one (hs.elim _ _)

section Hecke

open ComplementaryLemmas.Hecke

variable {G : Type*} [Group G] (K : Subgroup G) [IsHeckeTriple (⊤ : Submonoid G) K K]

section General

variable {K} {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- Characterisation: every Hecke operator lies in the Hecke algebra.
Catalogue: nt-def-hecke-algebra-15. -/
theorem HeckeAction.op_mem_algebra (T : HeckeAction K R M) (g : G) : T.op g ∈ T.algebra :=
  Algebra.subset_adjoin ⟨g, rfl⟩

/-- Characterisation: `T_g T_h = ∑ c(x) T_x` over the double cosets `KxK`, where `c(x)` is the
number of cosets `uK ⊆ KgK` with `u⁻¹x ∈ KhK`.
Catalogue: nt-def-hecke-algebra-15. -/
theorem HeckeAction.op_mul_eq (T : HeckeAction K R M) (g h : G) :
    T.op g * T.op h = ∑ᶠ D : DoubleCoset.Quotient (K : Set G) K,
      mulConst K g h D.out • T.op D.out := by
  rw [T.op_mul]
  exact finsum_congr fun D => by rw [heckeConv_indicator, natCast_zsmul]

/-- If `g` normalises `K`, so that `KgK = gK`, then `T_g T_h = T_{gh}`.
Catalogue: nt-def-hecke-algebra-15. -/
theorem HeckeAction.op_mul_of_mem_normalizer (T : HeckeAction K R M) {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) (h : G) : T.op g * T.op h = T.op (g * h) := by
  rw [T.op_mul_eq, finsum_mulConst_smul T.op T.op_mul_mem hg]

/-- Exclusion: if `g` normalises `K`, then `T_g` is not zero (on a non-zero module). So the
operators outside `K` cannot all be zero when such a `g` exists outside `K`.
Catalogue: nt-def-hecke-algebra-15. -/
theorem HeckeAction.op_ne_zero_of_mem_normalizer [Nontrivial M] (T : HeckeAction K R M) {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) : T.op g ≠ 0 := fun h0 => by
  have h1 := T.op_mul_of_mem_normalizer hg g⁻¹
  rw [h0, zero_mul, mul_inv_cancel, T.op_one] at h1
  exact zero_ne_one h1

/-- Transport of a Hecke action along an isomorphism of modules. -/
noncomputable def HeckeAction.transport (T : HeckeAction K R M) (e : M ≃ₗ[R] N) :
    HeckeAction K R N where
  op g := e.conj (T.op g)
  op_one := by rw [T.op_one]; exact e.conj_id
  op_mul_mem g k hk k' hk' := by rw [T.op_mul_mem g k hk k' hk']
  op_mul g h := by
    refine (e.conj_comp (T.op h) (T.op g)).symm.trans ?_
    rw [← Module.End.mul_eq_comp, T.op_mul]
    refine (e.conj.toAddEquiv.map_finsum _).trans (finsum_congr fun D => ?_)
    exact map_zsmul e.conj _ _

end General

/-- The Hecke action on the `K`-invariants of a representation `ρ` of `G`: `T_g m = ∑ ρ(u) m`, the
sum over the cosets `uK ⊆ KgK`. -/
noncomputable def invariantsHeckeAction {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (ρ : Representation R G M) :
    HeckeAction K R (Representation.invariants (ρ.comp K.subtype)) where
  op := doubleCosetOp ρ (finite_leftCosets K)
  op_one := doubleCosetOp_one ρ _
  op_mul_mem _ _ hk _ hk' := doubleCosetOp_congr ρ _ hk hk'
  op_mul g h := by
    simp only [heckeConv_indicator, natCast_zsmul]
    exact doubleCosetOp_mul ρ _ g h

/-- The Hecke action on a module on which `G` acts trivially. -/
noncomputable def trivialHeckeAction (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : HeckeAction K R M :=
  (invariantsHeckeAction K (1 : Representation R G M)).transport
    (LinearEquiv.ofTop _ (eq_top_iff.2 fun _ _ _ => rfl))

/-- In the trivial action `T_g` is multiplication by the number of cosets `uK ⊆ KgK`.
Catalogue: nt-def-hecke-algebra-15. -/
theorem trivialHeckeAction_op (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    (g : G) : (trivialHeckeAction K R M).op g = (leftCosets K g).ncard • 1 := by
  refine LinearMap.ext fun m => ?_
  change ∑ c ∈ (finite_leftCosets K g).toFinset, m = _
  rw [Finset.sum_const, ← Set.ncard_eq_toFinset_card _ (finite_leftCosets K g)]
  rfl

/-- Degenerate: the Hecke algebra of the trivial action is the scalars `R ⊆ End_R(M)`.
Catalogue: nt-def-hecke-algebra-15. -/
theorem trivialHeckeAction_algebra (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : (trivialHeckeAction K R M).algebra = ⊥ :=
  le_antisymm (Algebra.adjoin_le (by
    rintro _ ⟨g, rfl⟩
    rw [trivialHeckeAction_op]
    exact nsmul_mem (one_mem _) _)) bot_le

/-- The system `χ(g) = #(KgK/K)` appears in `𝔽_p` with the trivial action, for any set `S`.
Catalogue: nt-def-mod-p-automorphic-form-for-gl-n. -/
theorem ncard_mem_eigensystems_trivial (p : ℕ) [Fact p.Prime] (S : Set G) :
    (fun g => ((leftCosets K g.1).ncard : AlgebraicClosure (ZMod p))) ∈
      (trivialHeckeAction K (ZMod p) (ZMod p)).eigensystems S := by
  refine ⟨1 ⊗ₜ 1, fun h => ?_, fun g => ?_⟩
  · have h1 := congrArg (TensorProduct.rid (ZMod p) (AlgebraicClosure (ZMod p))) h
    simp only [rid_tmul, one_smul, map_zero, one_ne_zero] at h1
  · rw [trivialHeckeAction_op, LinearMap.baseChange_tmul, LinearMap.smul_apply,
      Module.End.one_apply, TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]

/-- Non-instance: a system with `χ(1) ≠ 1` does not appear (an eigenvector must be nonzero).
Catalogue: nt-def-mod-p-automorphic-form-for-gl-n. -/
theorem HeckeAction.apply_one_of_mem_eigensystems {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] (T : HeckeAction K (ZMod p) M) {S : Set G} (hS : 1 ∈ S)
    {χ : S → AlgebraicClosure (ZMod p)} (hχ : χ ∈ T.eigensystems S) : χ ⟨1, hS⟩ = 1 := by
  obtain ⟨v, hv, h⟩ := hχ
  have h1 := h ⟨1, hS⟩
  rw [T.op_one, LinearMap.baseChange_one, Module.End.one_apply] at h1
  refine smul_left_injective (AlgebraicClosure (ZMod p)) hv ?_
  dsimp only
  rw [one_smul, ← h1]

attribute [local instance] isHeckeTriple_of_normal

/-- Degenerate: the Hecke action of the trivial group (level `⊤`) on the zero module.
Catalogue: nt-def-hecke-algebra-15. -/
noncomputable def heckeActionPUnit : HeckeAction (⊤ : Subgroup PUnit) ℤ PUnit :=
  trivialHeckeAction ⊤ ℤ PUnit

/-- The Hecke action of an abelian group `A` at level `K` on `R`-valued functions on
`A/K`, `T_g f = f(· g)` (for `GL_1` the double coset `KgK = gK` acts by translation). -/
def translationHeckeAction {A : Type*} [CommGroup A] (K : Subgroup A) (R : Type*)
    [CommRing R] : HeckeAction K R (A ⧸ K → R) where
  op g := LinearMap.funLeft R R (· * (g : A ⧸ K))
  op_one := by
    ext f x
    simp only [QuotientGroup.mk_one, mul_one, LinearMap.funLeft_apply, Module.End.one_apply]
  op_mul_mem g k hk k' hk' := by
    have h1 : ((k : A) : A ⧸ K) = 1 := (QuotientGroup.eq_one_iff k).2 hk
    have h2 : ((k' : A) : A ⧸ K) = 1 := (QuotientGroup.eq_one_iff k').2 hk'
    ext f x
    simp only [QuotientGroup.mk_mul, h1, one_mul, h2, mul_one, LinearMap.funLeft_apply]
  op_mul g h := by
    simp only [heckeConv_indicator, natCast_zsmul]
    refine Eq.trans ?_ (finsum_mulConst_smul (K := K)
      (fun g => LinearMap.funLeft R R (· * (g : A ⧸ K))) (fun g k hk k' hk' => ?_) ?_ h).symm
    · ext f x
      simp only [Module.End.mul_apply, LinearMap.funLeft_apply, QuotientGroup.mk_mul, mul_assoc]
    · have h1 : ((k : A) : A ⧸ K) = 1 := (QuotientGroup.eq_one_iff k).2 hk
      have h2 : ((k' : A) : A ⧸ K) = 1 := (QuotientGroup.eq_one_iff k').2 hk'
      simp only [QuotientGroup.mk_mul, h1, one_mul, h2, mul_one]
    · simp only [Subgroup.normalizer_eq_top, Subgroup.mem_top]

/-- The Hecke operators of `GL_1/ℚ` at level `5` on `H^0(X_K; ℤ) = ℤ^{X_K}`: with `K_∞ = ℝ^×`,
`X_K = ℚ^× \ 𝔸_f^× / K = (ℤ/5)^× / {±1}`, and `T_g = [KgK] = [gK]` translates by the class of
`g ∈ (ℤ/5)^×` (Scholze, On torsion …, p. 5, in the case `n = 1`, `F = ℚ`). -/
def heckeActionGL1Level5 :
    HeckeAction (Subgroup.zpowers (-1 : (ZMod 5)ˣ)) ℤ
      ((ZMod 5)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 5)ˣ) → ℤ) :=
  translationHeckeAction _ ℤ

/-- The Hecke algebra of `GL_1/ℚ` at level `5` is not `⊥ = ℤ`: the translation `T_2` by the
class of `2 ∉ {±1}` is not a scalar.
Catalogue: nt-def-hecke-algebra-15. -/
theorem heckeActionGL1Level5_algebra_ne_bot : heckeActionGL1Level5.algebra ≠ ⊥ := by
  classical
  set u : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  have hu : ((u : (ZMod 5)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 5)ˣ))) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff]
    rintro ⟨k, hk⟩
    rcases Int.even_or_odd k with he | ho
    · rw [he.neg_one_zpow] at hk
      exact absurd (congrArg Units.val hk) (by decide)
    · rw [ho.neg_one_zpow] at hk
      exact absurd (congrArg Units.val hk) (by decide)
  intro h
  have hT : heckeActionGL1Level5.op u ∈ (⊥ : Subalgebra ℤ _) :=
    h ▸ HeckeAction.op_mem_algebra heckeActionGL1Level5 u
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hT
  let f : (ZMod 5)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 5)ˣ) → ℤ := fun x => if x = 1 then 1 else 0
  have e1 := congrFun (LinearMap.congr_fun hc f) 1
  have e2 := congrFun (LinearMap.congr_fun hc f) (u : (ZMod 5)ˣ ⧸ _)⁻¹
  simp only [algebraMap_int_eq, eq_intCast, Module.End.intCast_apply, Pi.smul_apply, ↓reduceIte,
    Int.zsmul_eq_mul, mul_one, heckeActionGL1Level5, translationHeckeAction,
    LinearMap.funLeft_apply, inv_eq_one, hu, mul_zero, inv_mul_cancel, zero_ne_one, f] at e1 e2

end Hecke

section CohomologyHecke

open AlgebraicTopology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F))}
  {K : Subgroup (GL (Fin n) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))}
  [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))) K K]
  {R : Type*} [CommRing R] {i : ℕ}

/-- The Hecke action on `H^i(X_K; R)` is unique: its operators are those of the Hecke
correspondences.
Catalogue: nt-def-hecke-algebra-15. -/
theorem cohomologyHeckeAction_op_unique
    (T T' : LocallySymmetricSpace.CohomologyHeckeAction Kinf K R i) : T.op = T'.op := by
  refine funext fun g => LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨ψ, hψ, h⟩ := T.op_mk g φ
  obtain ⟨ψ', hψ', h'⟩ := T'.op_mk g φ
  rw [h, h', Subtype.ext (hψ.trans hψ'.symm)]

/-- For `GL₁` over any number field the cohomology of `X_K` has its Hecke action, at all levels.
Catalogue: nt-def-hecke-algebra-15. -/
theorem nonempty_cohomologyHeckeAction_glOne (F : Type) [Field F] [NumberField F]
    (Kinf : Subgroup (GL (Fin 1) (InfiniteAdeleRing F)))
    (K : Subgroup (GL (Fin 1) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))) K K]
    (R : Type*) [CommRing R] (i : ℕ) :
    Nonempty (LocallySymmetricSpace.CohomologyHeckeAction Kinf K R i) :=
  ⟨ComplementaryLemmas.LocallySymmetricSpace.heckeActionGLOne R i Kinf K⟩

open ComplementaryLemmas ComplementaryLemmas.LocallySymmetricSpace in
/-- For `GL₁` over `ℚ` at the level `K(5)` the Hecke operator of the idele that is `2` at the place
`5`, and `1` elsewhere, is no scalar on `H⁰(X_K; ℤ)`.
Catalogue: nt-def-hecke-algebra-15. -/
theorem exists_cohomologyHeckeAction_op_ne_smul_one
    (Kinf : Subgroup (GL (Fin 1) (InfiniteAdeleRing ℚ))) :
    ∃ (_ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)))
        (Level.principalLevel ℚ 1 5) (Level.principalLevel ℚ 1 5))
      (T : NumberField.LocallySymmetricSpace.CohomologyHeckeAction Kinf
        (Level.principalLevel ℚ 1 5) ℤ 0), ∀ c : ℤ, T.op twoAtFive ≠ c • 1 :=
  have := Hecke.isHeckeTriple_of_isCompact_isOpen _ (Level.isCompact_principalLevel ℚ 1 5)
    (Level.isOpen_principalLevel ℚ 1 5)
  ⟨this, heckeActionGLOne ℤ 0 Kinf _, op_twoAtFive_ne_smul_one Kinf _⟩

end CohomologyHecke

/-- `ρ = {1/2, -1/2}`, the infinitesimal character of the trivial representation of
`GL_2(ℝ)`, over `ℚ`. -/
noncomputable def rhoGL2 : GLnInfinitesimalCharacter ℚ 2 :=
  ⟨fun _ => {1 / 2, -1 / 2}, fun _ => by
    simp only [one_div, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
      Nat.reduceAdd]⟩

/-- The infinitesimal character `{0}` of the trivial character of `GL_1(ℝ)`, over `ℚ`. -/
noncomputable def trivialGL1 : GLnInfinitesimalCharacter ℚ 1 :=
  ⟨fun _ => {0}, fun _ => by simp only [Multiset.card_singleton]⟩

/-- Non-instance: the trivial representation of `GL_2` (infinitesimal character `ρ`) is
C-algebraic but not L-algebraic.
Catalogue: nt-def-l-algebraic-automorphic-representation. -/
theorem rhoGL2_not_isLAlgebraic : ¬ rhoGL2.IsLAlgebraic := by
  intro h
  obtain ⟨m, hm⟩ := h (Rat.castHom ℂ) (1 / 2) (by
    simp only [rhoGL2, one_div, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      true_or])
  have h2 : ((2 * m : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [hm]; norm_num
  have h3 : 2 * m = 1 := by exact_mod_cast h2
  omega

/-- The trivial character of `GL_1` is L-algebraic.
Catalogue: nt-def-l-algebraic-automorphic-representation. -/
theorem trivialGL1_isLAlgebraic : trivialGL1.IsLAlgebraic := by
  intro φ z hz
  simp only [trivialGL1, Multiset.mem_singleton] at hz
  exact ⟨0, by simp only [Int.cast_zero, hz]⟩

/-- The constant tower with value `X` over the levels `ℕ`. -/
def constTower (X : TopCat.{0}) : LevelTower ℕ :=
  ⟨(Functor.const ℕ).obj X, fun _ => isProperMap_id⟩

/-- Degenerate: the constant tower on a point (every transition map the identity).
Catalogue: nt-def-completed-cohomology. -/
def constTowerPUnit : LevelTower ℕ :=
  constTower (TopCat.of PUnit)

/-- The locally symmetric space `(ℤ/p^m)^×` of `GL_1/ℚ` at level `1 + p^m ℤ_p`
(tame level `∏_{ℓ≠p} ℤ_ℓ^×`, `K_∞ = 1`, so `ℝ_{>0}K_∞ = ℝ_{>0}`; not the source's maximal compact
`K_∞ = {±1}`, for which the space is `(ℤ/p^m)^×/{±1}`), with its (discrete) topology. -/
def GL1Level (p m : ℕ) : Type := (ZMod (p ^ m))ˣ

instance (p m : ℕ) : Group (GL1Level p m) := inferInstanceAs (Group (ZMod (p ^ m))ˣ)

instance (p m : ℕ) : TopologicalSpace (GL1Level p m) := ⊥

instance (p m : ℕ) : DiscreteTopology (GL1Level p m) := ⟨rfl⟩

instance (p m : ℕ) [NeZero p] : Finite (GL1Level p m) :=
  inferInstanceAs (Finite (ZMod (p ^ m))ˣ)

/-- Reduction `(ℤ/p^m)^× → (ℤ/p^m')^×` for `m' ≤ m`. -/
def gl1LevelMap (p : ℕ) {m m' : ℕ} (h : m' ≤ m) : GL1Level p m →* GL1Level p m' :=
  Units.map (ZMod.castHom (pow_dvd_pow p h) _).toMonoidHom

theorem gl1LevelMap_id (p m : ℕ) (x : GL1Level p m) : gl1LevelMap p le_rfl x = x :=
  Units.ext (ZMod.cast_id _ _)

theorem gl1LevelMap_comp (p : ℕ) {m m' m'' : ℕ} (h : m' ≤ m) (h' : m'' ≤ m')
    (x : GL1Level p m) : gl1LevelMap p (h'.trans h) x = gl1LevelMap p h' (gl1LevelMap p h x) :=
  Units.ext (congrArg (fun φ : ZMod (p ^ m) →+* ZMod (p ^ m'') => φ (x.1 : ZMod (p ^ m)))
    (ZMod.castHom_comp (pow_dvd_pow p h') (pow_dvd_pow p h)).symm)

/-- The `p`-adic level tower `m ↦ (ℤ/p^m)^×` of `GL_1/ℚ` with `K_∞ = 1` (not the
source's `K_∞ = {±1}`, which gives `(ℤ/p^m)^×/{±1}`; levels `ℕᵒᵈ`: `m ≥ m'` means
`1 + p^m ℤ_p ⊆ 1 + p^{m'} ℤ_p`), with the reduction maps, which are finite coverings. -/
def gl1Tower (p : ℕ) [NeZero p] : LevelTower ℕᵒᵈ where
  space :=
    { obj m := TopCat.of (GL1Level p (OrderDual.ofDual m))
      map h := TopCat.ofHom ⟨gl1LevelMap p (leOfHom h), continuous_of_discreteTopology⟩
      map_id m := by ext x; exact gl1LevelMap_id p _ x
      map_comp f g := by
        ext x; exact gl1LevelMap_comp p (leOfHom f) (leOfHom g) x }
  isProperMap_map h := Continuous.isProperMap (ContinuousMap.continuous _)

/-- The `3`-adic tower `m ↦ (ℤ/3^m)^×` of the locally symmetric spaces of `GL_1/ℚ` (Scholze,
On torsion …, p. 7, in the case `n = 1`, `F = ℚ`). -/
def gl1TowerThree : LevelTower ℕᵒᵈ :=
  gl1Tower 3

/-- At a fixed level the compacts are ordered by inclusion (compact supports grow).
Catalogue: nt-def-completed-cohomology. -/
theorem constTower_le_of_le (X : TopCat.{0}) (k : ℕ) (L L' : Compacts X) (h : L ≤ L') :
    @LE.le (constTower X).LevelCompact _ (Sigma.mk k L) (Sigma.mk k L') :=
  show k ≤ k ∧ _ from ⟨le_rfl, fun _ x hx => h (show x ∈ L from hx)⟩

/-- The colimit runs towards smaller levels: `(1, L) ≤ (0, L)` when level `0 ≤ 1`.
Catalogue: nt-def-completed-cohomology. -/
theorem constTower_le_of_level (X : TopCat.{0}) (L : Compacts X) :
    @LE.le (constTower X).LevelCompact _ (Sigma.mk 1 L) (Sigma.mk 0 L) :=
  show (0 : ℕ) ≤ 1 ∧ _ from ⟨Nat.zero_le 1, fun _ _ hx => hx⟩

/-- Degenerate: for `p = 1` the coefficients `ℤ/1^m` are zero, so completed cohomology is zero.
Catalogue: nt-def-completed-cohomology. -/
theorem completedCohomology_one_subsingleton {J : Type} [Preorder J] (T : LevelTower J) (q : ℤ) :
    Subsingleton (T.completedCohomology 1 q) := by
  have hH : ∀ (m : ℕ) (P : (Arrow TopCat.{0})ᵒᵖ), IsZero ((TopCat.relativeSingularCohomologyFunctor
      ℤ (ModuleCat.of ℤ (ZMod (1 ^ m))) q).obj P) := fun m P => by
    have : Subsingleton (ZMod (1 ^ m)) := by rw [one_pow]; infer_instance
    refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
    change IsZero (ModuleCat.of ℤ (_ →ₗ[ℤ] ZMod (1 ^ m)))
    exact ModuleCat.isZero_of_subsingleton _
  have hT : ∀ m : ℕ, IsZero (T.towerCohomology (ModuleCat.of ℤ (ZMod (1 ^ m))) q) := fun m => by
    rw [IsZero.iff_id_eq_zero]
    exact colimit.hom_ext fun j => (hH m _).eq_of_src _ _
  apply ModuleCat.isZero_iff_subsingleton.mp
  rw [IsZero.iff_id_eq_zero]
  exact limit.hom_ext fun m => (hT m.unop).eq_of_tgt _ _

/-- At one level, tower cohomology is the Canon's compactly supported cohomology `H^q_c(S; π)`.
Catalogue: nt-def-completed-cohomology. -/
theorem towerCohomology_unit_iso (T : LevelTower Unit) (π : ModuleCat.{0} ℤ) (q : ℤ) :
    Nonempty (T.towerCohomology π q ≅
      TopCat.compactlySupportedSingularCohomology ℤ (T.space.obj ()) π q) := by
  have hid : ∀ h : () ≤ (), T.space.map (homOfLE h) = 𝟙 _ := fun _ =>
    (congrArg T.space.map (Subsingleton.elim _ _)).trans (T.space.map_id ())
  have hpt : ∀ (h : () ≤ ()) x, T.space.map (homOfLE h) x = x := fun h x => by rw [hid h]; rfl
  let e : Compacts (T.space.obj ()) ≃o T.LevelCompact :=
    { toFun := fun L => ⟨(), L⟩
      invFun := fun a => a.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {L L'} => by
        refine ⟨fun h x hx => ?_, fun h => ⟨le_rfl, fun h' x hx => ?_⟩⟩
        · exact h.2 le_rfl (show x ∈ T.space.map (homOfLE le_rfl) ⁻¹' (L : Set _) by
            rw [Set.mem_preimage, hpt]; exact hx)
        · rw [Set.mem_preimage, hpt] at hx
          exact h hx }
  unfold LevelTower.towerCohomology TopCat.compactlySupportedSingularCohomology
  refine ⟨(HasColimit.isoOfEquivalence
    (F := TopCat.compactComplementPairs _ ⋙ TopCat.relativeSingularCohomologyFunctor ℤ π q)
    (G := T.levelPairs ⋙ TopCat.relativeSingularCohomologyFunctor ℤ π q) e.equivalence
    (NatIso.ofComponents (fun _ => Iso.refl _) fun f => ?_)).symm⟩
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine congrArg (TopCat.relativeSingularCohomologyFunctor ℤ π q).map (Quiver.Hom.unop_inj ?_)
  exact Arrow.hom_ext _ _ (TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext (hpt _ x.1)))
    (TopCat.hom_ext (ContinuousMap.ext fun x => hpt _ x))
