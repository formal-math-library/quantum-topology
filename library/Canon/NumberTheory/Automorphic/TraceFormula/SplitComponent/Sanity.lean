import Canon.NumberTheory.Automorphic.TraceFormula.SplitComponent
import Canon.NumberTheory.Automorphic.TraceFormula.HeckeCharacter
import Canon.NumberTheory.Automorphic.AdelicQuotient.Sanity
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity

open CategoryTheory NumberField IsDedekindDomain AlgebraicGroup
open AdelicQuotient.Sanity
open scoped TensorProduct NumberField.AdeleRing

noncomputable section

namespace SplitComponent.Sanity

/-- `χ ↦ χ_R`, a homomorphism `Character G →* (G(R) →* R^×)`. -/
def appHom {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) (R : CommAlgCat.{0} k) :
    Character G →* (G.obj R →* Rˣ) where
  toFun χ := χ.app R
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The identity cocharacter of `𝔾_m` over `ℚ`. -/
def unitsCocharacter' : AlgebraicGeometry.AffineGroupScheme.Cocharacter unitsFunctor where
  app _ := GrpCat.ofHom (MonoidHom.id _)
  naturality _ _ _ := rfl

/-- The identity cocharacter has central image. -/
theorem unitsCocharacter'_central (S : CommAlgCat.{0} ℚ) (t : Sˣ) :
    (unitsCocharacter'.app S).hom t ∈ center unitsFunctor S := by
  rw [center_units_eq_top]; trivial

/-- `diag(2, 1) ∈ GL₂(ℚ)`. -/
def diagTwo : GL (Fin 2) ℚ :=
  ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1], by rw [Matrix.one_fin_two]; norm_num,
    by rw [Matrix.one_fin_two]; norm_num⟩

/-- `det : GL_n → GL(1)` as a character of `GL_n` over `ℚ`. -/
def detCharacter (n : ℕ) : Character (generalLinearFin (k := ℚ) n) :=
  ⟨fun _ => Matrix.GeneralLinearGroup.det, fun {R S} f g => by
    ext
    change ((Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map f.hom.toRingHom g) : (S : Type)ˣ) : (S : Type)) = _
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact (RingHom.map_det f.hom.toRingHom (Units.val (α := Matrix (Fin n) (Fin n) R) g)).symm⟩

/-- The real place of `ℚ`, as a coordinate `𝔸_ℚ → ℝ`. -/
def realCoord : 𝔸[ℚ] →+* ℝ :=
  (Pi.evalRingHom (fun _ => ℝ) (⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ :
      {w : InfinitePlace ℚ // w.IsReal})).comp ((RingHom.fst _ _).comp
    ((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom.comp
      (RingHom.fst (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))))

/-- Test (`X(GL(1))_ℚ ≅ ℤ`): the identity character `t ↦ t` of `GL(1)` has infinite order in
`X(GL(1))_ℚ`, `n χ = (t ↦ tⁿ)`.
Catalogue: nt-def-group-of-q-rational-characters-x-g-q. -/
theorem not_isOfFinAddOrder_unitsCharacter :
    ¬ IsOfFinAddOrder (Additive.ofMul unitsCharacter : CharacterGroup unitsFunctor) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, h⟩
  have h1 := congrArg (fun χ : CharacterGroup unitsFunctor =>
    (((Additive.toMul χ).app (.of ℚ ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) : ℚˣ) : ℚ)) h
  have h2 : (Additive.toMul (n • Additive.ofMul unitsCharacter)).app (.of ℚ ℚ) =
      (unitsCharacter.app (.of ℚ ℚ)) ^ n := by
    rw [toMul_nsmul, toMul_ofMul]; exact map_pow (appHom unitsFunctor (.of ℚ ℚ)) _ n
  rw [h2] at h1
  change (2 : ℚ) ^ n = 1 at h1
  exact absurd h1 (one_lt_pow₀ (by norm_num) hn.ne').ne'

/-- Test (`X(GL(n))_ℚ = ℤ · det`, `n = 2`): `det` has infinite order in `X(GL₂)_ℚ`,
`m det = det^m`, since `det diag(2, 1) = 2`.
Catalogue: nt-def-group-of-q-rational-characters-x-g-q. -/
theorem not_isOfFinAddOrder_detCharacter :
    ¬ IsOfFinAddOrder (Additive.ofMul (detCharacter 2) :
      CharacterGroup (generalLinearFin (k := ℚ) 2)) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, h⟩
  have h1 := congrArg (fun χ : CharacterGroup (generalLinearFin (k := ℚ) 2) =>
    (((Additive.toMul χ).app (.of ℚ ℚ) diagTwo : ℚˣ) : ℚ)) h
  have h2 : (Additive.toMul (n • Additive.ofMul (detCharacter 2))).app (.of ℚ ℚ) =
      ((detCharacter 2).app (.of ℚ ℚ)) ^ n := by
    rw [toMul_nsmul, toMul_ofMul]; exact map_pow (appHom _ (.of ℚ ℚ)) _ n
  have h3 : ((Matrix.GeneralLinearGroup.det diagTwo : ℚˣ) : ℚ) = 2 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    simp [diagTwo, Matrix.det_fin_two_of]
  rw [h2] at h1
  change ((Matrix.GeneralLinearGroup.det diagTwo : ℚˣ) : ℚ) ^ n = 1 at h1
  rw [h3] at h1
  exact absurd h1 (one_lt_pow₀ (by norm_num) hn.ne').ne'

/-- Degenerate: the trivial group has only the trivial character, `X(1) = 0`.
Catalogue: nt-def-group-of-q-rational-characters-x-g-q. -/
theorem subsingleton_characterGroup_trivial :
    Subsingleton (CharacterGroup (trivialFunctor ℚ)) := by
  refine ⟨fun a b => Additive.toMul.injective ?_⟩
  obtain ⟨a, ha⟩ := Additive.toMul a
  obtain ⟨b, hb⟩ := Additive.toMul b
  have : a = b := funext fun R => MonoidHom.ext fun g => by
    have hg : g = 1 := rfl
    rw [hg, map_one, map_one]
  subst this; rfl

/-- Degenerate: `𝔞_1 = 0` for the trivial group (dimension zero).
Catalogue: nt-def-split-component-of-a-reductive-group. -/
theorem subsingleton_splitComponentSpace_trivial :
    Subsingleton (SplitComponentSpace (trivialFunctor ℚ)) :=
  have := subsingleton_characterGroup_trivial
  ⟨fun H H' => AddMonoidHom.ext fun χ => by rw [Subsingleton.elim χ 0, map_zero, map_zero]⟩

/-- The pairing restricts on `X(G)` to evaluation: `⟨1 ⊗ χ, H⟩ = H(χ)` (not `-H(χ)`).
Catalogue: nt-def-dual-space-a-g-and-its-complexification-a-g-c. -/
theorem pairing_one_tmul {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    (χ : CharacterGroup G) (H : SplitComponentSpace G) :
    SplitComponentDual.pairing G ℝ ((1 : ℝ) ⊗ₜ χ) H = H χ :=
  one_smul ℝ (H χ)

/-- Degenerate: `𝔞_1^* = X(1) ⊗ ℝ = 0` for the trivial group.
Catalogue: nt-def-dual-space-a-g-and-its-complexification-a-g-c. -/
theorem subsingleton_splitComponentDual_trivial :
    Subsingleton (SplitComponentDual (trivialFunctor ℚ) ℝ) := by
  have := subsingleton_characterGroup_trivial
  have h0 : ∀ x : SplitComponentDual (trivialFunctor ℚ) ℝ, x = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul c χ => rw [Subsingleton.elim χ 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- `A_{GL(1)} = GL(1)`, `A_G(R) = R^×` for every `R`.
Catalogue: nt-def-split-component-of-a-reductive-group-2. -/
theorem centralSplitTorus_units (R : CommAlgCat.{0} ℚ) : centralSplitTorus unitsFunctor R = ⊤ :=
  eq_top_iff.mpr fun x _ => Subgroup.subset_closure
    ⟨unitsCocharacter', unitsCocharacter'_central, x, rfl⟩

/-- Non-instance: `diag(2, 1) ∉ A_{GL₂}(ℚ)`, although it is `λ(2)` for the non-central
cocharacter `λ(t) = diag(t, 1)`: `A_{GL₂}` is the centre, not every split torus.
Catalogue: nt-def-split-component-of-a-reductive-group-2. -/
theorem diagTwo_not_mem_centralSplitTorus :
    (diagTwo : (generalLinearFin (k := ℚ) 2).obj (.of ℚ ℚ)) ∉
      centralSplitTorus (generalLinearFin (k := ℚ) 2) (.of ℚ ℚ) := by
  intro h
  have hc : centralSplitTorus (generalLinearFin (k := ℚ) 2) (.of ℚ ℚ) ≤
      center (generalLinearFin (k := ℚ) 2) (.of ℚ ℚ) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨c, hc, t, rfl⟩
    exact hc _ t
  have h2 := ((hc h).2 (.of ℚ ℚ) (𝟙 _) (lowerUnipotent ℚ) trivial).eq
  change diagTwo * lowerUnipotent ℚ = lowerUnipotent ℚ * diagTwo at h2
  have h3 := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0) h2
  norm_num [diagTwo, lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two] at h3

/-- Test (`GL(1)`: `H(x) = log |x|`): `⟨H_G((2)_∞ × (1)_fin), id⟩ = log 2`, positive.
Catalogue: nt-def-harish-chandra-height-map-h-g. -/
theorem harishChandraMap_twoAtInfinity :
    (harishChandraMap unitsFunctor twoAtInfinity).toAdd (Additive.ofMul unitsCharacter) =
      Real.log 2 := by
  show Real.log (IdeleGroup.content ℚ (adeleUnitsToIdele ℚ twoAtInfinity) : ℝ) = Real.log 2
  rw [← ideleContent_eq_content, ideleContent_twoAtInfinity]

/-- Agreement: `G(𝔸_F)¹ = ker H_G` is the library's `normOneAdelicPoints G`.
Catalogue: nt-def-the-subgroup-g-a-1-and-the-direct-product-decomposition-of-g. -/
theorem ker_harishChandraMap {F : Type} [Field F] [NumberField F]
    (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) :
    (harishChandraMap G).ker = normOneAdelicPoints G := by
  ext x
  rw [MonoidHom.mem_ker, ← SetLike.mem_coe, coe_normOneAdelicPoints, Set.mem_ofPred_eq]
  constructor
  · intro h χ
    have h1 : Real.log (IdeleGroup.content F (adeleUnitsToIdele F (χ.app _ x)) : ℝ) = 0 :=
      congrArg (fun H : Multiplicative (SplitComponentSpace G) =>
        Multiplicative.toAdd H (Additive.ofMul χ)) h
    rw [ideleContent_eq_content]
    exact Real.eq_one_of_pos_of_log_eq_zero (IdeleGroup.content F _).2 h1
  · intro h
    refine Multiplicative.toAdd.injective (AddMonoidHom.ext fun χ => ?_)
    show Real.log (IdeleGroup.content F
      (adeleUnitsToIdele F ((Additive.toMul χ).app _ x)) : ℝ) = 0
    rw [← ideleContent_eq_content, h, Real.log_one]

/-- `a_{GL(1)} ≠ 0`: `H_G` is not trivial on `GL(1, 𝔸)`.
Catalogue: nt-def-split-component-of-a-reductive-group. -/
theorem harishChandraMap_units_ne_one : harishChandraMap unitsFunctor twoAtInfinity ≠ 1 :=
  fun h => by
    have h1 := harishChandraMap_twoAtInfinity
    rw [h] at h1
    exact absurd h1.symm (Real.log_pos (by norm_num)).ne'

/-- `r_∞ = (2)_∞ × (1)_fin` is `twoAtInfinity`.
Catalogue: nt-con-the-direct-product-decomposition-g-a-g-a-1-a-over-a-number-f. -/
theorem realDiagonal_two :
    Units.map (AdeleRing.realDiagonal ℚ) (Units.mk0 2 two_ne_zero) = twoAtInfinity := by
  refine Units.ext (Prod.ext ?_ rfl)
  show (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm (fun _ => (2 : ℝ), fun _ => ((2 : ℝ) : ℂ)) =
    algebraMap ℚ (InfiniteAdeleRing ℚ) 2
  rw [map_ofNat, ← map_ofNat (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm 2]
  congr 1

/-- `A_∞^+ ∌ -1` for `GL(1)` over `ℚ`: it is `ℝ_{>0}`, the identity component of `A_G(ℝ) = ℝ^×`.
Catalogue: nt-con-the-direct-product-decomposition-g-a-g-a-1-a-over-a-number-f. -/
theorem neg_one_not_mem_adelicSplitComponent :
    (-1 : 𝔸[ℚ]ˣ) ∉ adelicSplitComponent unitsFunctor := by
  intro h
  let ε : 𝔸[ℚ]ˣ →* ℝˣ := Units.map realCoord.toMonoidHom
  have hle : adelicSplitComponent unitsFunctor ≤ (Units.posSubgroup ℝ).comap ε := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨c, -, t, ht, rfl⟩
    let s : ℝˣ := Units.mk0 (Real.sqrt t) (Real.sqrt_pos.mpr ht).ne'
    have hts : t = s * s := Units.ext (by simp [s, Real.mul_self_sqrt ht.le])
    let φ : ℝˣ →* ℝˣ :=
      ε.comp ((c.app (.of ℚ 𝔸[ℚ])).hom.comp (Units.map (AdeleRing.realDiagonal ℚ)))
    show φ t ∈ Units.posSubgroup ℝ
    rw [hts, map_mul, Units.mem_posSubgroup, Units.val_mul]
    exact mul_self_pos.mpr (Units.ne_zero _)
  have h' := (Units.mem_posSubgroup _).mp (Subgroup.mem_comap.mp (hle h))
  have hv : ((ε (-1) : ℝˣ) : ℝ) = -1 := by simp [ε]
  exact absurd (h'.trans_eq hv) (by norm_num)

/-- `A_∞^+ ∩ G(𝔸)¹ ∌ r_∞` for `GL(1)`, `r = 2`: `r_∞ ∈ A_∞^+`, `H_G(r_∞) ≠ 0`.
Catalogue: nt-con-the-direct-product-decomposition-g-a-g-a-1-a-over-a-number-f. -/
theorem realDiagonal_two_mem_not_mem :
    twoAtInfinity ∈ adelicSplitComponent unitsFunctor ∧
      twoAtInfinity ∉ normOneAdelicPoints (F := ℚ) unitsFunctor :=
  ⟨realDiagonal_two ▸ Subgroup.subset_closure ⟨unitsCocharacter', unitsCocharacter'_central,
    Units.mk0 2 two_ne_zero, by norm_num, rfl⟩, twoAtInfinity_not_mem_normOneAdelicPoints⟩

/-- For `GL(1)` the twist by `s ⊗ id ∈ 𝔞_{G,ℂ}^*` is `|x|^s` (`IdeleGroup.contentPow`).
Catalogue: nt-con-twist-of-an-automorphic-representation-by-lambda-in-ia-g. -/
theorem twistCharacter_units (s : ℂ) (x : 𝔸[ℚ]ˣ) :
    twistCharacter unitsFunctor (s ⊗ₜ Additive.ofMul unitsCharacter) x =
      IdeleGroup.contentPow ℚ s (adeleUnitsToIdele ℚ x) := by
  refine Units.ext ?_
  simp only [twistCharacter, MonoidHom.mk'_apply, Units.val_mk0, SplitComponentDual.pairing]
  rfl

/-- Unitarity: for `λ = iμ ∈ i𝔞_G^*`, `|e^{λ(H_G(x))}| = 1`.
Catalogue: nt-con-twist-of-an-automorphic-representation-by-lambda-in-ia-g. -/
theorem norm_twistCharacter_toImaginary {F : Type} [Field F] [NumberField F]
    (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) (μ : SplitComponentDual G ℝ) (x : G.obj (.of F 𝔸[F])) :
    ‖(twistCharacter G (SplitComponentDual.toImaginary G μ) x : ℂ)‖ = 1 := by
  set H := (harishChandraMap G x).toAdd
  have key : (SplitComponentDual.pairing G ℂ (SplitComponentDual.toImaginary G μ) H).re = 0 := by
    induction μ using TensorProduct.induction_on with
    | zero => simp
    | tmul r χ =>
      change (Complex.I * (r : ℂ) * ((H χ : ℝ) : ℂ)).re = 0
      simp
    | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, Complex.add_re, ha, hb,
        add_zero]
  change ‖Complex.exp (SplitComponentDual.pairing G ℂ _ H)‖ = 1
  rw [Complex.norm_exp, key, Real.exp_zero]

/-- Degenerate: the twist by `λ = 0` is `π`.
Catalogue: nt-con-twist-of-an-automorphic-representation-by-lambda-in-ia-g. -/
theorem twistRepresentation_zero {F : Type} [Field F] [NumberField F]
    (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (G.obj (.of F 𝔸[F])) V) : twistRepresentation G 0 π = π := by
  ext x v
  simp [twistRepresentation, twistCharacter]

/-- Test (`GL(1)`: `π_s(x) = |x|^s π(x)`): twisting the trivial representation of `GL(1, 𝔸_ℚ)`
on `ℂ` by `λ = 1 ⊗ id` gives `x ↦ |x|`, so `(2)_∞ × (1)_fin` acts by `2` (not `1`, not `1/2`).
Catalogue: nt-con-twist-of-an-automorphic-representation-by-lambda-in-ia-g. -/
theorem twistRepresentation_units_trivial :
    twistRepresentation unitsFunctor ((1 : ℂ) ⊗ₜ Additive.ofMul unitsCharacter)
      (Representation.trivial ℂ (𝔸[ℚ]ˣ) ℂ) twoAtInfinity 1 = 2 := by
  change Complex.exp ((1 : ℂ) * (((harishChandraMap unitsFunctor twoAtInfinity).toAdd
    (Additive.ofMul unitsCharacter) : ℝ) : ℂ)) • (1 : ℂ) = 2
  rw [harishChandraMap_twoAtInfinity, one_mul, smul_eq_mul, mul_one, ← Complex.ofReal_exp,
    Real.exp_log two_pos]
  norm_num

/-- Unitarity: for `λ = iμ ∈ i𝔞_G^*` the twist of an isometric representation on an inner
product space is isometric, `‖π_λ(x) v‖ = ‖v‖`.
Catalogue: nt-con-twist-of-an-automorphic-representation-by-lambda-in-ia-g. -/
theorem norm_twistRepresentation_toImaginary {F : Type} [Field F] [NumberField F]
    (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) (μ : SplitComponentDual G ℝ) {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : Representation ℂ (G.obj (.of F 𝔸[F])) V)
    (hπ : ∀ x v, ‖π x v‖ = ‖v‖) (x : G.obj (.of F 𝔸[F])) (v : V) :
    ‖twistRepresentation G (SplitComponentDual.toImaginary G μ) π x v‖ = ‖v‖ := by
  change ‖((twistCharacter G (SplitComponentDual.toImaginary G μ) x : ℂ) • π x) v‖ = ‖v‖
  rw [LinearMap.smul_apply, norm_smul, norm_twistCharacter_toImaginary, one_mul, hπ]

/-- Test (`GL(1)` case of `S_ram(GL(n)) = ∅`): `𝔾_m` is unramified at every finite place.
Catalogue: nt-def-the-ramification-locus-sram-g-of-a-reductive-group-over-a-nu. -/
theorem ramificationLocus_multiplicativeGroup (F : Type) [Field F] [NumberField F] :
    ramificationLocus (AlgebraicGeometry.AffineGroupScheme.multiplicativeGroup F) = ∅ :=
  Set.eq_empty_of_forall_notMem fun v hv =>
    hv (AlgebraicGeometry.AffineGroupScheme.TorusExample.isUnramified_multiplicativeGroup
      (v.adicCompletion F) (v.adicCompletionIntegers F))

/-- Degenerate: `S_ram(1) = ∅`.
Catalogue: nt-def-the-ramification-locus-sram-g-of-a-reductive-group-over-a-nu. -/
theorem ramificationLocus_trivialGroup (F : Type) [Field F] [NumberField F] :
    ramificationLocus (AlgebraicGeometry.AffineGroupScheme.Example.trivialGroup F) = ∅ :=
  Set.eq_empty_of_forall_notMem fun v hv =>
    hv (AlgebraicGeometry.AffineGroupScheme.TorusExample.isUnramified_trivialGroup
      (v.adicCompletion F) (v.adicCompletionIntegers F))

end SplitComponent.Sanity
