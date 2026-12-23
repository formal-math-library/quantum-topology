import Canon.NumberTheory.ModularForms.EichlerShimura.LAdic

open CategoryTheory Limits Matrix Manifold
open scoped MatrixGroups TensorProduct

noncomputable section

namespace EichlerShimuraLAdicSanity

/-- The unipotent matrix `(1 a; 0 1) ∈ GL₂(ℤ)`. -/
def unipotent (a : ℤ) : GL (Fin 2) ℤ :=
  ⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- `(1 2; 0 1) ≡ 1 mod 2`, so it lies in the principal congruence subgroup of level `2`.
Catalogue: nt-def-principal-congruence-subgroup-3. -/
theorem unipotent_two_mem :
    unipotent 2 ∈ GeneralLinearGroup.principalCongruenceSubgroupGL2 ℤ 2 := by
  rw [GeneralLinearGroup.principalCongruenceSubgroupGL2, MonoidHom.mem_ker]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent]
  simpa using (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(2 : ℤ)})).2
    (Ideal.mem_span_singleton_self 2)

/-- `(1 1; 0 1) ≢ 1 mod 2`: it is not in the principal congruence subgroup of level `2`.
Catalogue: nt-def-principal-congruence-subgroup-3. -/
theorem unipotent_one_not_mem :
    unipotent 1 ∉ GeneralLinearGroup.principalCongruenceSubgroupGL2 ℤ 2 := by
  rw [GeneralLinearGroup.principalCongruenceSubgroupGL2, MonoidHom.mem_ker]
  intro h
  have h01 := (GeneralLinearGroup.ext_iff _ _).1 h 0 1
  have h2 : Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : ℤ)}) 1 = 0 := by
    simpa [unipotent] using h01
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  omega

/-- Level `1` is no condition: `K_1 = GL₂(R)` (reduction modulo `1` lands in the zero ring).
Catalogue: nt-def-principal-congruence-subgroup-3. -/
theorem principalCongruenceSubgroup_one (R : Type) [CommRing R] :
    GeneralLinearGroup.principalCongruenceSubgroupGL2 R 1 = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  rw [GeneralLinearGroup.principalCongruenceSubgroupGL2, MonoidHom.mem_ker]
  have : Subsingleton (R ⧸ Ideal.span {((1 : ℕ) : R)}) := by
    rw [Nat.cast_one, Ideal.span_singleton_one]
    exact Ideal.Quotient.subsingleton_iff.2 rfl
  ext i j
  exact Subsingleton.elim _ _

/-- Evaluating `algebraMap K 𝔸_f k` at a place `v` gives `k`. -/
theorem evalRingHom_algebraMap {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (v : IsDedekindDomain.HeightOneSpectrum R) (k : K) :
    RestrictedProduct.evalRingHom (fun v : IsDedekindDomain.HeightOneSpectrum R =>
      v.adicCompletion K) v (algebraMap K (IsDedekindDomain.FiniteAdeleRing R K) k) =
        (k : v.adicCompletion K) :=
  rfl

open IsDedekindDomain in
/-- `1/2 ∉ Ẑ`: it is not `2`-adically integral, so `Ẑ ≠ 𝔸_f`.
Catalogue: nt-def-principal-congruence-subgroup-3. -/
theorem half_not_mem_integralAdeles :
    algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (1 / 2) ∉
      FiniteAdeleRing.integralAdeles ℤ ℚ := by
  let v : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {2}, (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two, by simp⟩
  intro h
  have hv := Subring.mem_comap.1 (Subring.mem_iInf.1 h v)
  erw [evalRingHom_algebraMap] at hv
  rw [ValuationSubring.mem_toSubring, HeightOneSpectrum.mem_adicCompletionIntegers,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation', one_div, map_inv₀] at hv
  have h2 : v.valuation ℚ (algebraMap ℤ ℚ 2) < 1 :=
    (v.valuation_lt_one_iff_mem 2).2 (Ideal.mem_span_singleton_self 2)
  rw [map_ofNat] at h2
  have h0 : 0 < v.valuation ℚ 2 := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    norm_num
  exact absurd ((inv_le_one₀ h0).1 hv) (not_le.2 h2)

/-- `K_m ⊆ K_n` in `GL₂(R)` when `n ∣ m`.
Catalogue: nt-def-principal-congruence-subgroup-3. -/
theorem principalCongruenceSubgroupGL2_le_of_dvd (R : Type*) [CommRing R] {n m : ℕ}
    (h : n ∣ m) :
    GeneralLinearGroup.principalCongruenceSubgroupGL2 R m ≤
      GeneralLinearGroup.principalCongruenceSubgroupGL2 R n := by
  have key {I J : Ideal R} (hIJ : I ≤ J) :
      (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker ≤
        (GeneralLinearGroup.map (Ideal.Quotient.mk J)).ker := fun g hg => by
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [← Ideal.Quotient.factor_comp_mk hIJ, GeneralLinearGroup.map_comp,
      MonoidHom.comp_apply, hg, map_one]
  exact key (Ideal.span_singleton_le_span_singleton.2 (by gcongr))

/-- The adelic `K_n` decrease along divisibility: `K_m ⊆ K_n` in `GL₂(𝔸_f)` for `n ∣ m`.
Catalogue: nt-def-principal-congruence-subgroup-3. -/
theorem levelSubgroup_le_of_dvd {n m : ℕ} (h : n ∣ m) :
    ModularTower.levelSubgroup m ≤ ModularTower.levelSubgroup n :=
  Subgroup.map_mono (principalCongruenceSubgroupGL2_le_of_dvd _ h)

/-- Membership in `K_n(R)`: entrywise congruence to the identity modulo `n`. -/
theorem mem_principalCongruenceSubgroupGL2 (R : Type) [CommRing R] (n : ℕ)
    (g : GL (Fin 2) R) :
    g ∈ GeneralLinearGroup.principalCongruenceSubgroupGL2 R n ↔
      ∀ i j, (n : R) ∣ (g : Matrix (Fin 2) (Fin 2) R) i j -
        (1 : Matrix (Fin 2) (Fin 2) R) i j := by
  unfold GeneralLinearGroup.principalCongruenceSubgroupGL2
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one,
    ← Matrix.map_one (Ideal.Quotient.mk (Ideal.span {(n : R)})) (map_zero _) (map_one _),
    ← Matrix.ext_iff]
  simp only [Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]

/-- Degenerate level `0`: the adelic `K_0` is trivial (reduction modulo `0` is injective). -/
theorem levelSubgroup_zero : ModularTower.levelSubgroup 0 = ⊥ := by
  have h0 : GeneralLinearGroup.principalCongruenceSubgroupGL2
      (IsDedekindDomain.FiniteAdeleRing.integralAdeles ℤ ℚ) 0 = ⊥ := by
    ext g
    rw [mem_principalCongruenceSubgroupGL2, Subgroup.mem_bot, Units.ext_iff, Units.val_one,
      ← Matrix.ext_iff]
    simp only [Nat.cast_zero, zero_dvd_iff, sub_eq_zero]
  unfold ModularTower.levelSubgroup
  rw [h0, Subgroup.map_bot]

section Analytic

variable {FS : Type} [NormedAddCommGroup FS] [NormedSpace ℂ FS] [FiniteDimensional ℂ FS]
  {HS : Type} [TopologicalSpace HS] {IS : ModelWithCorners ℂ FS HS} [IS.Boundaryless]
  {S : Type} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ⊤ S]

/-- At level `1` the basis sections are the zero section: `E_1 = 0`.
Catalogue: nt-def-analytic-moduli-functor-g-n-a-elliptic-curves-with-full-leve. -/
theorem fullLevelStructure_one_P (X : AnalyticEllipticCurve IS S) (α : X.FullLevelStructure 1)
    (s : S) : α.P s = X.family.zero s := by
  obtain ⟨L, φ, x, y, ⟨-, h0, -, hφ⟩, hL, hP, -⟩ := α.isBasis s
  rw [hP, ← h0, Nat.cast_one, div_one, hφ, sub_zero, hL]
  exact Submodule.subset_span (Set.mem_insert x _)

/-- The basis sections are sections: `P s` lies in the fibre `E_s`.
Catalogue: nt-def-analytic-moduli-functor-g-n-a-elliptic-curves-with-full-leve. -/
theorem fullLevelStructure_proj_P (X : AnalyticEllipticCurve IS S) {n : ℕ}
    (α : X.FullLevelStructure n) (s : S) : X.family.proj (α.P s) = s := by
  obtain ⟨L, φ, x, y, ⟨-, -, hr, -⟩, -, hP, -⟩ := α.isBasis s
  have hx : φ (x / n) ∈ X.family.proj ⁻¹' {s} := hr ▸ Set.mem_range_self _
  rw [hP]
  exact hx

/-- Degenerate level `0` (junk value; the source has `n ≥ 1`): every curve has a level-`0`
structure, and every level-`0` structure is `P = Q = e`.
Catalogue: nt-def-analytic-moduli-functor-g-n-a-elliptic-curves-with-full-leve. -/
theorem fullLevelStructure_zero (X : AnalyticEllipticCurve IS S) :
    Nonempty (X.FullLevelStructure 0) ∧ ∀ (α : X.FullLevelStructure 0) (s : S),
      α.P s = X.family.zero s ∧ α.Q s = X.family.zero s := by
  refine ⟨⟨⟨X.family.zero, X.family.zero, X.family.mdifferentiable_zero,
    X.family.mdifferentiable_zero, fun s => ?_⟩⟩, fun α s => ?_⟩
  · obtain ⟨L, φ, h1, h2, h3, h4⟩ := X.family.exists_uniformization s
    refine ⟨L, φ, L.ω₁, L.ω₂, ⟨h1, h2, h3, h4⟩, ?_, ?_, ?_⟩
    · have h : ({L.ω₁, L.ω₂, 0} : Set ℂ) = insert 0 {L.ω₁, L.ω₂} := by
        ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      simp [PeriodPair.lattice, h, Submodule.span_insert_zero]
    all_goals rw [Nat.cast_zero, div_zero, h2]
  · obtain ⟨L, φ, x, y, ⟨-, h0, -, -⟩, -, hP, hQ⟩ := α.isBasis s
    rw [hP, hQ, Nat.cast_zero, div_zero, div_zero, h0]
    exact ⟨rfl, rfl⟩

/-- `IsogenyLevelEquiv` is symmetric (`K_n` is closed under inverses).
Catalogue: nt-def-analytic-moduli-functor-g-n-b-elliptic-curves-up-to-isogeny. -/
theorem isogenyLevelEquiv_symm {X Y : AnalyticEllipticCurve IS S} {n : ℕ}
    {p q : S → ℂ → Fin 2 → IsDedekindDomain.FiniteAdeleRing ℤ ℚ}
    (h : X.IsogenyLevelEquiv n Y p q) : Y.IsogenyLevelEquiv n X q p := by
  intro s
  obtain ⟨hV, k, hk, hpq⟩ := h s
  refine ⟨hV.symm, k⁻¹, inv_mem hk, fun c hc => ?_⟩
  rw [hpq c (hV ▸ hc), Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec]

/-- `IsogenyLevelEquiv` is transitive (`K_n` is closed under products).
Catalogue: nt-def-analytic-moduli-functor-g-n-b-elliptic-curves-up-to-isogeny. -/
theorem isogenyLevelEquiv_trans {X Y Z : AnalyticEllipticCurve IS S} {n : ℕ}
    {p q r : S → ℂ → Fin 2 → IsDedekindDomain.FiniteAdeleRing ℤ ℚ}
    (h₁ : X.IsogenyLevelEquiv n Y p q) (h₂ : Y.IsogenyLevelEquiv n Z q r) :
    X.IsogenyLevelEquiv n Z p r := by
  intro s
  obtain ⟨hV₁, k₁, hk₁, hpq⟩ := h₁ s
  obtain ⟨hV₂, k₂, hk₂, hqr⟩ := h₂ s
  refine ⟨hV₁.trans hV₂, k₂ * k₁, mul_mem hk₂ hk₁, fun c hc => ?_⟩
  rw [hqr c (hV₁ ▸ hc), hpq c hc, Matrix.mulVec_mulVec, Units.val_mul]

/-- A rational level-`n` structure is one of level `m` for `m ∣ n` (`K_n ⊆ K_m`).
Catalogue: nt-def-analytic-moduli-functor-g-n-b-elliptic-curves-up-to-isogeny. -/
theorem isRationalLevelStructure_of_dvd {X : AnalyticEllipticCurve IS S} {m n : ℕ}
    (hmn : m ∣ n) {p : S → ℂ → Fin 2 → IsDedekindDomain.FiniteAdeleRing ℤ ℚ}
    (hp : X.IsRationalLevelStructure n p) : X.IsRationalLevelStructure m p := by
  intro s₀
  obtain ⟨U, hU, ω, hω, H⟩ := hp s₀
  refine ⟨U, hU, ω, hω, fun s hs => ?_⟩
  obtain ⟨h₁, h₂, h₃, k, hk, h₄⟩ := H s hs
  exact ⟨h₁, h₂, h₃, k, levelSubgroup_le_of_dvd hmn hk, h₄⟩

/-- Degenerate level `0` (`K_0 = 1`): equivalence is equality of the `V_s` and of the
trivialisations on them.
Catalogue: nt-def-analytic-moduli-functor-g-n-b-elliptic-curves-up-to-isogeny. -/
theorem isogenyLevelEquiv_zero (X Y : AnalyticEllipticCurve IS S)
    (p q : S → ℂ → Fin 2 → IsDedekindDomain.FiniteAdeleRing ℤ ℚ) :
    X.IsogenyLevelEquiv 0 Y p q ↔ ∀ s, Submodule.span ℚ (X.periods s) =
      Submodule.span ℚ (Y.periods s) ∧
        ∀ c ∈ Submodule.span ℚ (X.periods s), q s c = p s c := by
  unfold AnalyticEllipticCurve.IsogenyLevelEquiv
  simp only [levelSubgroup_zero, Subgroup.mem_bot, exists_eq_left, Units.val_one,
    Matrix.one_mulVec]

end Analytic

namespace Scheme

open AlgebraicGeometry AlgebraicGeometry.Scheme MonoidalCategory CartesianMonoidalCategory MonObj

universe u

/-- Degenerate level `1`: `E_1 = 0`, and `P = Q = 0` is a level-`1` structure on every curve.
Catalogue: nt-con-universal-elliptic-curve-over-a-modular-curve. -/
theorem isLevelStructure_one {S : Scheme.{u}} (E : CommGrp (Over S)) :
    IsLevelStructure E 1 1 1 := by
  refine ⟨one_mem _, one_mem _, fun K _ _ x y hy => ⟨(0, 0), ?_, fun ab _ =>
    Subsingleton.elim _ _⟩⟩
  have hy1 : y = 1 := by simpa [torsionPoints] using hy
  simp [hy1]

/-- The classifying map of the universal curve itself is the identity of `M_n`.
Catalogue: nt-con-universal-elliptic-curve-over-a-modular-curve. -/
theorem UniversalLevelCurve.classifying_self {n : ℕ} (X : UniversalLevelCurve.{u} n)
    (f : X.M ⟶ X.M) (hf : ∃ g : X.E.obj.X.left ⟶ X.E.obj.X.left,
      IsPullback g X.E.obj.X.hom X.E.obj.X.hom f ∧
        η[X.E.obj.X].left ≫ g = f ≫ η[X.E.obj.X].left ∧ X.P.left ≫ g = f ≫ X.P.left ∧
          X.Q.left ≫ g = f ≫ X.Q.left) : f = 𝟙 _ := by
  obtain ⟨f₀, -, huniq⟩ := X.universal X.M X.E X.P X.Q X.isLevelStructure
  rw [huniq f hf,
    huniq (𝟙 _) ⟨𝟙 _, IsPullback.of_horiz_isIso ⟨by simp⟩, by simp, by simp, by simp⟩]

/-- Néron uniqueness: two Néron models of the same `E` are isomorphic over `C`.
Catalogue: nt-con-n-ron-model-of-the-universal-elliptic-curve-over-a-modular-c. -/
theorem neronModel_unique {U C : Scheme.{u}} {j : U ⟶ C} [IsOpenImmersion j] {E : Over U}
    (M₁ M₂ : NeronModel j E) : Nonempty (M₁.N ≅ M₂.N) := by
  obtain ⟨a, ha⟩ := (M₂.bijective M₁.N M₁.smooth).2 M₁.restrict.hom
  obtain ⟨b, hb⟩ := (M₁.bijective M₂.N M₂.smooth).2 M₂.restrict.hom
  dsimp only at ha hb
  refine ⟨⟨a, b, ?_, ?_⟩⟩
  · apply (M₁.bijective M₁.N M₁.smooth).1
    dsimp only
    simp [hb, ha]
  · apply (M₂.bijective M₂.N M₂.smooth).1
    dsimp only
    simp [ha, hb]

/-- Non-instance: an `E` that is not smooth over `U` has no Néron model.
Catalogue: nt-con-n-ron-model-of-the-universal-elliptic-curve-over-a-modular-c. -/
theorem neronModel_isEmpty_of_not_smooth {U C : Scheme.{u}} {j : U ⟶ C} [IsOpenImmersion j]
    {E : Over U} (hE : ¬ Smooth E.hom) : IsEmpty (NeronModel j E) := by
  refine ⟨fun M => hE ?_⟩
  have : Smooth M.N.hom := M.smooth
  rw [← Over.w M.restrict.inv]
  have : Smooth ((Over.pullback j).obj M.N).hom := by
    simp only [Over.pullback_obj_hom]
    infer_instance
  have : IsIso M.restrict.inv.left :=
    inferInstanceAs (IsIso ((Over.forget U).map M.restrict.inv))
  infer_instance

/-- Degenerate case `U = C`: a smooth, separated, finite-type `E` is its own Néron model.
Catalogue: nt-con-n-ron-model-of-the-universal-elliptic-curve-over-a-modular-c. -/
theorem neronModel_id_nonempty {U : Scheme.{u}} (E : Over U) (hs : Smooth E.hom)
    (hsep : IsSeparated E.hom) (hft : LocallyOfFiniteType E.hom ∧ QuasiCompact E.hom) :
    Nonempty (NeronModel (𝟙 U) E) := by
  refine ⟨{ N := E, smooth := hs, isSeparated := hsep, finiteType := hft,
            restrict := Over.pullbackId.app E, bijective := fun Y _ => ?_ }⟩
  have hF : (Over.pullback (𝟙 U)).FullyFaithful :=
    (Functor.FullyFaithful.id _).ofIso Over.pullbackId.symm
  exact Function.Bijective.comp (f := fun f => (Over.pullback (𝟙 U)).map f)
    (g := fun h => h ≫ (Over.pullbackId.app E).hom)
    ⟨fun a b h => (cancel_mono _).mp h,
      fun h => ⟨h ≫ (Over.pullbackId.app E).inv, by simp⟩⟩ (hF.map_bijective Y E)

/-- Along any open immersion `j : U ⟶ C` (e.g. `D(2) ↪ Spec ℤ`), the terminal `U`-scheme
`U → U` (the trivial group) has the Néron model `C → C`: its restriction to `U` is terminal,
and the mapping property holds since both Hom-sets are singletons.
Catalogue: nt-con-n-ron-model-of-the-universal-elliptic-curve-over-a-modular-c. -/
theorem neronModel_terminal_nonempty {U C : Scheme.{u}} (j : U ⟶ C) [IsOpenImmersion j] :
    Nonempty (NeronModel j (Over.mk (𝟙 U))) := by
  refine ⟨{ N := Over.mk (𝟙 C)
            smooth := show Smooth (𝟙 C) from inferInstance
            isSeparated := show IsSeparated (𝟙 C) from inferInstance
            finiteType := ⟨show LocallyOfFiniteType (𝟙 C) from inferInstance,
              show QuasiCompact (𝟙 C) from inferInstance⟩
            restrict := (Over.mkIdTerminal.isTerminalObj (Over.pullback j)
                (Over.mk (𝟙 C))).uniqueUpToIso Over.mkIdTerminal
            bijective := fun Y _ => ⟨fun f g _ => Over.mkIdTerminal.hom_ext f g,
              fun h => ⟨Over.mkIdTerminal.from Y, Over.mkIdTerminal.hom_ext _ _⟩⟩ }⟩

/-- A nonempty scheme has a geometric point `Spec K → S`, `K` algebraically closed. -/
theorem exists_geometricPoint (S : Scheme.{u}) (s : S) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K), Nonempty (Spec (.of K) ⟶ S) :=
  ⟨AlgebraicClosure (S.residueField s), inferInstance, inferInstance,
    ⟨Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) _)) ≫
      S.fromSpecResidueField s⟩⟩

/-- Level `0` is never a level structure over a nonempty base: `(1, 0)` and `(-1, 0)` in
`ZMod 0 × ZMod 0 = ℤ²` both give `P`, so the `∃!` fails at any geometric point.
Catalogue: nt-con-universal-elliptic-curve-over-a-modular-curve. -/
theorem isEmpty_of_isLevelStructure_zero {S : Scheme.{u}} (E : CommGrp (Over S))
    (P Q : 𝟙_ (Over S) ⟶ E.X) (h : IsLevelStructure E 0 P Q) : IsEmpty S := by
  refine ⟨fun s => ?_⟩
  obtain ⟨K, _, _, ⟨x⟩⟩ := exists_geometricPoint S s
  obtain ⟨ab, -, huniq⟩ := h.2.2 K x (toUnit (Over.mk x) ≫ P) (by simp [torsionPoints])
  have hv1 : (1 : ZMod 0).val = 1 := rfl
  have hvm : (-1 : ZMod 0).val = 1 := rfl
  have hv0 : (0 : ZMod 0).val = 0 := rfl
  have h1 := huniq (1, 0) (by simp only [hv1, hv0, pow_one, pow_zero, _root_.mul_one])
  have h2 := huniq (-1, 0) (by simp only [hvm, hv0, pow_one, pow_zero, _root_.mul_one])
  have h12 : ((1 : ℤ), (0 : ℤ)) = (-1, 0) := h1.trans h2.symm
  simp at h12

/-- Over an empty base, every `Y : Over S` has an empty (so initial) total space. -/
def isInitialOverLeft {S : Scheme.{u}} [IsEmpty S] (Y : Over S) : Limits.IsInitial Y.left :=
  have : IsEmpty Y.left := ⟨fun y => isEmptyElim (Y.hom.base y)⟩
  isInitialOfIsEmpty

/-- A morphism between empty schemes is an isomorphism. -/
theorem isIso_of_isEmpty {X Y : Scheme.{u}} [IsEmpty X] [IsEmpty Y] (f : X ⟶ Y) : IsIso f :=
  ⟨⟨isInitialOfIsEmpty.to X, isInitialOfIsEmpty.hom_ext _ _,
    isInitialOfIsEmpty.hom_ext _ _⟩⟩

/-- The trivial group over the empty scheme is an elliptic curve (every condition is vacuous). -/
def emptyEllipticCurve : EllipticCurve (∅ : Scheme.{u}) :=
  ⟨CommGrp.trivial (Over (∅ : Scheme.{u})), by
    have hX : IsEmpty (CommGrp.trivial (Over (∅ : Scheme.{u}))).X.left :=
      ⟨fun y => isEmptyElim ((CommGrp.trivial (Over (∅ : Scheme.{u}))).X.hom.base y)⟩
    have := isIso_of_isEmpty (CommGrp.trivial (Over (∅ : Scheme.{u}))).X.hom
    refine ⟨inferInstance, ⟨fun x => isEmptyElim x⟩, ⟨fun K _ y _ _ _ _ => ?_⟩⟩
    have : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
    exact isEmptyElim (y.base (Classical.arbitrary _))⟩

/-- Degenerate witness: at level `n = 0` (no level structure over a nonempty base) the empty
modular curve with the trivial curve over it is universal.
Catalogue: nt-con-universal-elliptic-curve-over-a-modular-curve. -/
def levelZeroCurve : UniversalLevelCurve.{0} 0 where
  M := ∅
  E := emptyEllipticCurve
  P := 𝟙 _
  Q := 𝟙 _
  isLevelStructure := by
    refine ⟨MonoidHom.mem_ker.2 (pow_zero _), MonoidHom.mem_ker.2 (pow_zero _),
      fun K _ _ x => ?_⟩
    have : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
    exact isEmptyElim (x.base (Classical.arbitrary _))
  universal S E' P' Q' h := by
    have := isEmpty_of_isLevelStructure_zero _ _ _ h
    have hS : Limits.IsInitial S := isInitialOfIsEmpty
    have hE' := isInitialOverLeft E'.obj.X
    have hE := @isInitialOverLeft (∅ : Scheme.{0}) _ emptyEllipticCurve.obj.X
    have hEmpty : Limits.IsInitial (∅ : Scheme.{0}) := isInitialOfIsEmpty
    have hU := isInitialOverLeft (𝟙_ (Over S))
    refine ⟨hS.to _, ⟨hE'.to _, ?_, hU.hom_ext _ _, hU.hom_ext _ _, hU.hom_ext _ _⟩,
      fun f _ => hS.hom_ext _ _⟩
    have : IsIso (hE'.to emptyEllipticCurve.obj.X.left) :=
      ⟨⟨hE.to _, hE'.hom_ext _ _, hE.hom_ext _ _⟩⟩
    have : IsIso (hS.to (∅ : Scheme.{0})) :=
      ⟨⟨hEmpty.to _, hS.hom_ext _ _, hEmpty.hom_ext _ _⟩⟩
    exact IsPullback.of_horiz_isIso ⟨hE'.hom_ext _ _⟩

/-- Degenerate witness: along the identity `j = 𝟙 : Spec ℤ → Spec ℤ` (`U = C`),
`Spec ℤ` over itself is the Néron model of itself (it is terminal among `C`-schemes).
Catalogue: nt-con-n-ron-model-of-the-universal-elliptic-curve-over-a-modular-c. -/
def neronModelId :
    NeronModel (𝟙 (Spec (.of ℤ))) (Over.mk (𝟙 (Spec (.of ℤ)))) where
  N := Over.mk (𝟙 _)
  smooth := show Smooth (𝟙 _) from inferInstance
  isSeparated := show IsSeparated (𝟙 _) from inferInstance
  finiteType := ⟨show LocallyOfFiniteType (𝟙 _) from inferInstance,
    show QuasiCompact (𝟙 _) from inferInstance⟩
  restrict := Over.pullbackId.app _
  bijective Y _ := ⟨fun f g _ => Over.mkIdTerminal.hom_ext f g,
    fun _ => ⟨Over.mkIdTerminal.from Y, Over.mkIdTerminal.hom_ext _ _⟩⟩

end Scheme

open scoped Classical in
/-- The indicator of a coset `g₀ K_n` is `K_n`-right-invariant, so lies at level `n` (a function
on `GL₂(𝔸_f)/K_n`).
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
theorem cosetIndicator_mem (k n : ℕ)
    (g₀ : GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing ℤ ℚ))
    (v : Sym[ℚ]^k (Fin 2 → ℚ)) :
    (fun g => if g₀⁻¹ * g ∈ ModularTower.levelSubgroup n then v else 0) ∈
      ModularTower.levelFunctions k n := by
  refine fun g x hx => ?_
  change (if g₀⁻¹ * (g * x) ∈ ModularTower.levelSubgroup n then v else 0) =
    if g₀⁻¹ * g ∈ ModularTower.levelSubgroup n then v else 0
  rw [← mul_assoc, Subgroup.mul_mem_cancel_right _ hx]

/-- `γ` acts on `v^{⊗k}` in `Sym^k ℚ²` as `(γ v)^{⊗k}` (column vectors).
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
theorem symRep_tprod (k : ℕ) (g : GLPos (Fin 2) ℚ) (v : Fin 2 → ℚ) :
    ModularTower.symRep k g (SymmetricPower.tprod ℚ (fun _ => v)) =
      SymmetricPower.tprod ℚ
        (fun _ => ((g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v) := by
  generalize hw : ((g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v = w
  unfold ModularTower.symRep
  simp [Representation.symmetricPowerIndexed, SymmetricPower.mapLinear, SymmetricPower.tprod,
    SymmetricPower.mk]
  exact congrArg AddCon.toQuotient ((PiTensorProduct.map_tprod _ _).trans (by rw [← hw]; rfl))

/-- Degenerate weight `k = 0`: `Sym^0 ℚ²` is the trivial representation.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
theorem symRep_zero (g : GLPos (Fin 2) ℚ) : ModularTower.symRep 0 g = LinearMap.id := by
  refine LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ..) (fun f => ?_)
  have hf : f = fun _ => (0 : Fin 2 → ℚ) := Subsingleton.elim _ _
  rw [hf, symRep_tprod]
  simp only [LinearMap.id_apply]
  congr 1
  funext x
  exact Fin.elim0 x

/-- The transition map from a level to itself is the identity.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
theorem levelTransition_refl (k n : ℕ) :
    ModularTower.levelTransition k (dvd_refl n) = 𝟙 _ := by
  ext x
  apply Subtype.ext
  change ((groupCohomology.functor ℚ _ 1).map (𝟙 _)).hom x.1 = x.1
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- `B⁺` is the upper-triangular subgroup: `g` fixes the cusp `∞` iff `g₁₀ = 0`.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
theorem mem_cuspStabilizer_iff (g : GL(2, ℚ)⁺) :
    g ∈ ModularTower.cuspStabilizer ↔
      ((g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by
  rw [ModularTower.cuspStabilizer, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    OnePoint.smul_infty_def, OnePoint.equivProjectivization_symm_apply_mk]
  simp

/-- `W_ℓ = W ⊗ ℚ_ℓ` is the base change of `W`: its `ℚ_ℓ`-rank is the `ℚ`-rank of `W`.
Catalogue: nt-con-l-adic-galois-representation-attached-to-the-modular-tower. -/
theorem rank_ellAdicCohomology (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    Module.rank ℚ_[ℓ] (ModularTower.ellAdicCohomology ℓ k) =
      Cardinal.lift (Module.rank ℚ (ModularTower.cohomology k)) :=
  Module.rank_baseChange

/-- The levels of `V(p)` are prime to `p`.
Catalogue: nt-con-the-space-v-p-the-limit-of-v-k-n-over-n-prime-to-p. -/
theorem not_dvd_primeToLevel {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ¬ p ∣ ModularTower.primeToLevel p j :=
  Nat.not_dvd_ordCompl hp (Nat.factorial_ne_zero j)

/-- Every level `n ≥ 1` prime to `p` divides a level of `V(p)` (cofinality).
Catalogue: nt-con-the-space-v-p-the-limit-of-v-k-n-over-n-prime-to-p. -/
theorem dvd_primeToLevel {p n : ℕ} (hn : n ≠ 0) (hpn : ¬ p ∣ n) :
    n ∣ ModularTower.primeToLevel p n :=
  Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero hn) le_rfl) hpn

end EichlerShimuraLAdicSanity
