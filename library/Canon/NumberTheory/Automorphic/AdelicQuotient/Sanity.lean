import Canon.AlgebraicGeometry.Group.Affine.Basic
import Canon.NumberTheory.Automorphic.AdelicQuotient
import Canon.NumberTheory.NumberField.IdeleGroup
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

open CategoryTheory NumberField IsDedekindDomain MeasureTheory AlgebraicGroup
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace AdelicQuotient.Sanity

/-- The multiplicative group `𝔾_m : R ↦ Rˣ` over `ℚ`. -/
def unitsFunctor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map (f.hom : _ →* _))

/-- The constant group functor with value `S₃`. -/
abbrev constPermFunctor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- The trivial group functor over `F`. -/
abbrev trivialFunctor (F : Type) [Field F] : CommAlgCat.{0} F ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of PUnit)

section Adelic

open scoped NumberField.AdeleRing

/-- `Z_{𝔾_m}(R) = 𝔾_m(R)`: a commutative group is its own centre. -/
theorem center_units_eq_top (R : CommAlgCat.{0} ℚ) :
    AlgebraicGroup.center unitsFunctor R = ⊤ :=
  eq_top_iff.mpr fun _ _ => ⟨trivial, fun S _ h _ => mul_comm (G := (S : Type)ˣ) _ h⟩

/-- A transposition of `S₃` is not in the centre of the constant group functor `S₃`. -/
theorem swap_not_mem_center (R : CommAlgCat.{0} ℚ) :
    (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∉ AlgebraicGroup.center constPermFunctor R := by
  intro h
  have h2 : Commute (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) (Equiv.swap 1 2) :=
    h.2 R (𝟙 R) (Equiv.swap 1 2) trivial
  exact absurd h2.eq (by decide)

/-- The identity cocharacter `R^× → (ℚ ⊗_ℚ R)^×`, `t ↦ 1 ⊗ t`, of `𝔾_m` over `ℚ`: the generator
of the central `ℚ`-rational cocharacters of `𝔾_m`, giving `A_{𝔾_m/ℚ} = ℝ_{>0}`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, equation (3.4.1), p. 18.
Catalogue: nt-con-a-g-split-component-of-the-center. -/
def unitsCocharacter : CentralCocharacter (F := ℚ) unitsFunctor where
  app R := Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] ℚ ⊗[ℚ] R).toMonoidHom
  naturality f t := Units.ext (Algebra.TensorProduct.map_tmul _ _ _ _)
  app_mem_center R t := by rw [center_units_eq_top]; trivial

/-- `A_{𝔾_m} ∋ 1 ⊗ t` for every `t > 0` (`A_{𝔾_m/ℚ} = ℝ_{>0}`). -/
theorem tmul_pos_mem_splitComponent (t : ℝˣ) (ht : 0 < (t : ℝ)) :
    unitsCocharacter.app (.of ℚ ℝ) t ∈ splitComponent (F := ℚ) unitsFunctor :=
  Subgroup.subset_closure ⟨unitsCocharacter, t, ht, rfl⟩

/-- `-1 ∉ A_{𝔾_m}` over `ℚ`: `A_G` is the identity component, not all of `S(ℝ) = ℝ^×`. -/
theorem neg_one_not_mem_splitComponent :
    (-1 : (ℚ ⊗[ℚ] ℝ)ˣ) ∉ splitComponent (F := ℚ) unitsFunctor := by
  intro h
  let ε : unitsFunctor.obj (.of ℚ (ℚ ⊗[ℚ] ℝ)) →* ℝˣ :=
    Units.map ((Algebra.TensorProduct.lid ℚ ℝ : ℚ ⊗[ℚ] ℝ →ₐ[ℚ] ℝ) : ℚ ⊗[ℚ] ℝ →* ℝ)
  have hle : splitComponent (F := ℚ) unitsFunctor ≤ (Units.posSubgroup ℝ).comap ε := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨c, t, ht, rfl⟩
    let s : ℝˣ := Units.mk0 (Real.sqrt t) (Real.sqrt_pos.mpr ht).ne'
    have hts : t = s * s := Units.ext (by simp [s, Real.mul_self_sqrt ht.le])
    have he : ε (c.app (.of ℚ ℝ) t) = ε (c.app (.of ℚ ℝ) s) * ε (c.app (.of ℚ ℝ) s) := by
      rw [hts, map_mul]
      exact map_mul ε _ _
    show ε (c.app (.of ℚ ℝ) t) ∈ Units.posSubgroup ℝ
    rw [he, Units.mem_posSubgroup, Units.val_mul]
    exact mul_self_pos.mpr (Units.ne_zero _)
  have h' := (Units.mem_posSubgroup _).mp (Subgroup.mem_comap.mp (hle h))
  have hv : ((ε (-1 : (ℚ ⊗[ℚ] ℝ)ˣ) : ℝˣ) : ℝ) = -1 := by
    show Algebra.TensorProduct.lid ℚ ℝ ((-1 : (ℚ ⊗[ℚ] ℝ)ˣ) : ℚ ⊗[ℚ] ℝ) = -1
    simp
  exact absurd (h'.trans_eq hv) (by norm_num)

/-- The identity character `id : 𝔾_m → 𝔾_m` over `ℚ`, `χ_R = id : Rˣ → Rˣ`: the generator of
`X*(𝔾_m) ≅ ℤ`, the character whose content cuts out the norm-one idèles `𝔸_ℚ¹`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, §6.1, unnumbered (p. 29, prose).
Catalogue: nt-def-norm-one-subgroup-of-the-adelic-points. -/
def unitsCharacter : Character unitsFunctor where
  app _ := MonoidHom.id _
  naturality _ _ := rfl

/-- The identity character is not the trivial one: `χ_ℚ(2) = 2 ≠ 1`. -/
theorem unitsCharacter_app_ne_one :
    unitsCharacter.app (.of ℚ ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) ≠ 1 := by
  intro h
  have h2 : ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) = 1 := congrArg Units.val h
  norm_num at h2

/-- `ideleContent` is the library's idèle content `IdeleGroup.content` on `𝔸_Fˣ = I_F`. -/
theorem ideleContent_eq_content {F : Type} [Field F] [NumberField F] (x : 𝔸[F]ˣ) :
    AdeleRing.ideleContent x = (IdeleGroup.content F (adeleUnitsToIdele F x) : ℝ) :=
  rfl

/-- The set description `G(𝔸_F)¹ = {g : |χ(g)| = 1 for every character χ}`. -/
theorem coe_normOneAdelicPoints {F : Type} [Field F] [NumberField F]
    (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) :
    (normOneAdelicPoints G : Set (G.obj (.of F 𝔸[F]))) =
      {g | ∀ χ : Character G, AdeleRing.ideleContent (χ.app (.of F 𝔸[F]) g) = 1} := by
  ext g
  simp only [normOneAdelicPoints, SetLike.mem_coe, Subgroup.mem_iInf, MonoidHom.mem_ker,
    MonoidHom.coe_comp, Function.comp_apply, Set.mem_ofPred_eq, ideleContent_eq_content,
    Subtype.ext_iff]
  rfl

/-- `-1 ∈ 𝔾_m(𝔸_ℚ)¹`: `χ(-1)² = 1` forces `|χ(-1)| = 1`, though `χ(-1) = -1 ≠ 1` for `χ = id`. -/
theorem neg_one_mem_normOneAdelicPoints :
    (-1 : 𝔸[ℚ]ˣ) ∈ normOneAdelicPoints (F := ℚ) unitsFunctor := by
  refine (Set.ext_iff.mp (coe_normOneAdelicPoints (F := ℚ) unitsFunctor) _).mpr ?_
  intro χ
  set y := χ.app (.of ℚ 𝔸[ℚ]) (-1 : 𝔸[ℚ]ˣ)
  have hm : (-1 : 𝔸[ℚ]ˣ) * (-1) = 1 := by simp
  have hyy : y * y = 1 :=
    (map_mul (χ.app (.of ℚ 𝔸[ℚ])) (-1 : 𝔸[ℚ]ˣ) (-1 : 𝔸[ℚ]ˣ)).symm.trans
      ((congrArg (χ.app (.of ℚ 𝔸[ℚ])) hm).trans (map_one _))
  have hy : (y : 𝔸[ℚ]) * y = 1 := by
    rw [← Units.val_mul, hyy, Units.val_one]
  have hn : ∀ {K : Type} [NormedField K] (a : K), a * a = 1 → ‖a‖ = 1 := fun a ha => by
    have h := congrArg norm ha
    rw [norm_mul, norm_one] at h
    exact (mul_self_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg a])
  have h1 : ∀ w : InfinitePlace ℚ, ‖(y : 𝔸[ℚ]).1 w‖ = 1 := fun w =>
    hn _ (congrArg (fun z : 𝔸[ℚ] => z.1 w) hy)
  have h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), ‖(y : 𝔸[ℚ]).2 v‖ = 1 := fun v =>
    hn _ (congrArg (fun z : 𝔸[ℚ] => z.2 v) hy)
  simp only [AdeleRing.ideleContent, h1, h2, one_pow, Finset.prod_const_one, finprod_one,
    mul_one]

/-- `1 ∈ G(𝔸_F)¹`: the content is normalised, `|1| = 1`. -/
theorem one_mem_normOneAdelicPoints {F : Type} [Field F] [NumberField F]
    (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) : 1 ∈ normOneAdelicPoints G := by
  rw [← SetLike.mem_coe, coe_normOneAdelicPoints]
  intro χ
  have h1 : ∀ w, (1 : 𝔸[F]).1 w = 1 := fun _ => rfl
  have h2 : ∀ v, (1 : 𝔸[F]).2 v = 1 := fun _ => rfl
  simp [AdeleRing.ideleContent, h1, h2]

/-- The idèle `(2)_∞ × (1)_fin` of `ℚ`. -/
def twoAtInfinity : 𝔸[ℚ]ˣ :=
  MulEquiv.prodUnits.symm
    (Units.map (algebraMap ℚ (InfiniteAdeleRing ℚ)).toMonoidHom (Units.mk0 2 two_ne_zero), 1)

/-- `|(2)_∞ × (1)_fin| = 2` over `ℚ`: the content sees the archimedean place. -/
theorem ideleContent_twoAtInfinity : AdeleRing.ideleContent twoAtInfinity = 2 := by
  have h1 : (∏ w : InfinitePlace ℚ, ‖(twoAtInfinity : 𝔸[ℚ]).1 w‖ ^ w.mult) =
      ‖algebraMap ℚ (InfiniteAdeleRing ℚ) 2‖ := rfl
  have h2 : ∀ v, ‖(twoAtInfinity : 𝔸[ℚ]).2 v‖ = 1 := fun v => by
    show ‖((1 : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : FiniteAdeleRing (𝓞 ℚ) ℚ) v‖ = 1
    rw [Units.val_one]
    exact norm_one
  rw [AdeleRing.ideleContent, h1, InfiniteAdeleRing.coe_norm_eq_abs_norm]
  have h3 := Algebra.norm_algebraMap (S := ℚ) (2 : ℚ)
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Module.finrank_self, pow_one] at h3
  have hf : ∏ᶠ v, ‖(twoAtInfinity : 𝔸[ℚ]).2 v‖ = 1 := by simp only [h2, finprod_one]
  rw [hf, mul_one]
  erw [h3]
  norm_num

/-- `(2)_∞ × (1)_fin ∉ 𝔾_m(𝔸_ℚ)¹`: its content under the identity character is `2 ≠ 1`. -/
theorem twoAtInfinity_not_mem_normOneAdelicPoints :
    twoAtInfinity ∉ normOneAdelicPoints (F := ℚ) unitsFunctor := by
  intro h
  replace h := (Set.ext_iff.mp (coe_normOneAdelicPoints (F := ℚ) unitsFunctor) _).mp h
  have h1 := h unitsCharacter
  rw [show unitsCharacter.app (.of ℚ 𝔸[ℚ]) twoAtInfinity = twoAtInfinity from rfl,
    ideleContent_twoAtInfinity] at h1
  norm_num at h1

variable {F : Type} [Field F] [NumberField F] (G : CommAlgCat.{0} F ⥤ GrpCat.{0})

/-- `h(G(𝔸_F^∞)) = 1`: one double coset when `K^∞` is everything. -/
theorem classNumber_top : classNumber G ⊤ = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, inferInstance⟩
  rw [← DoubleCoset.out_eq' _ _ a, ← DoubleCoset.out_eq' _ _ b, DoubleCoset.eq]
  exact ⟨1, one_mem _, a.out⁻¹ * b.out, trivial, by group⟩

/-- The trivial group has class number `1` at every level. -/
theorem classNumber_trivial (K : Subgroup ((trivialFunctor F).obj (.of F 𝔸ᶠ[F]))) :
    classNumber (trivialFunctor F) K = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, inferInstance⟩
  rw [← DoubleCoset.out_eq' _ _ a, ← DoubleCoset.out_eq' _ _ b]
  congr 1

/-- `h(K^∞) = 1 ↔ G(𝔸_F^∞) = G(F) K^∞`: one double coset exactly when `G(F)` and `K^∞` generate. -/
theorem classNumber_eq_one_iff (K : Subgroup (G.obj (.of F 𝔸ᶠ[F]))) :
    classNumber G K = 1 ↔ ∀ g, ∃ γ, ∃ k ∈ K, g = finiteDiagonal G γ * k := by
  rw [classNumber, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hu, -⟩ g
    have h := hu.elim (DoubleCoset.mk _ _ g) (DoubleCoset.mk _ _ 1)
    obtain ⟨a, ⟨γ, rfl⟩, k, hk, hg⟩ := (DoubleCoset.eq _ _ _ _).mp h
    refine ⟨γ⁻¹, k⁻¹, K.inv_mem hk, ?_⟩
    rw [map_inv]
    calc g = (finiteDiagonal G γ)⁻¹ * (finiteDiagonal G γ * g * k) * k⁻¹ := by group
      _ = _ := by rw [← hg]; group
  · intro h
    refine ⟨⟨fun a b => ?_⟩, inferInstance⟩
    rw [← DoubleCoset.out_eq' _ _ a, ← DoubleCoset.out_eq' _ _ b, DoubleCoset.eq]
    obtain ⟨γ, k, hk, hγ⟩ := h a.out
    obtain ⟨δ, l, hl, hδ⟩ := h b.out
    refine ⟨finiteDiagonal G (δ * γ⁻¹), ⟨_, rfl⟩, k⁻¹ * l, K.mul_mem (K.inv_mem hk) hl, ?_⟩
    rw [hγ, hδ, map_mul, map_inv]
    group

/-- `Γ_{γ}(K) = γ Γ_1(K) γ⁻¹` for rational `γ`: `γδγ⁻¹ ∈ Γ_{ι(γ)}(K) ↔ δ ∈ Γ_1(K)`. -/
theorem conj_mem_levelSubgroup (K : Subgroup (G.obj (.of F 𝔸ᶠ[F]))) (γ δ : G.obj (.of F F)) :
    γ * δ * γ⁻¹ ∈ levelSubgroup G K (finiteDiagonal G γ) ↔ δ ∈ levelSubgroup G K 1 := by
  have key : (MulAut.conj (finiteDiagonal G γ)⁻¹) (finiteDiagonal G (γ * δ * γ⁻¹)) =
      (MulAut.conj (1 : G.obj (.of F 𝔸ᶠ[F]))⁻¹) (finiteDiagonal G δ) := by
    rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
    group
  exact Iff.of_eq (congrArg (· ∈ K) key)

theorem levelSubgroup_one (K : Subgroup (G.obj (.of F 𝔸ᶠ[F]))) :
    levelSubgroup G K 1 = K.comap (finiteDiagonal G) := by
  ext γ
  simp [levelSubgroup]

omit [NumberField F] in
/-- A finite-index overgroup of `𝒢(𝒪_F)` is arithmetic. -/
theorem isArithmetic_of_integral_le (n : ℕ) (ρ : G ⟶ generalLinearFin n) [Mono ρ]
    (Γ : Subgroup (G.obj (.of F F)))
    (h : (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap (𝓞 F) F)).range.comap
      (ρ.app (.of F F)).hom ≤ Γ)
    (hf : ((Matrix.GeneralLinearGroup.map (n := Fin n)
      (algebraMap (𝓞 F) F)).range.comap (ρ.app (.of F F)).hom).relIndex Γ ≠ 0) :
    IsArithmetic G n ρ Γ :=
  ⟨by rw [Subgroup.relIndex_eq_one.mpr h]; exact one_ne_zero, hf⟩

omit [NumberField F] in
/-- A finite-index subgroup of `𝒢(𝒪_F)` is arithmetic. -/
theorem isArithmetic_of_le_integral (n : ℕ) (ρ : G ⟶ generalLinearFin n) [Mono ρ]
    (Γ : Subgroup (G.obj (.of F F)))
    (h : Γ ≤ (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap (𝓞 F) F)).range.comap
      (ρ.app (.of F F)).hom)
    (hf : Γ.relIndex ((Matrix.GeneralLinearGroup.map (n := Fin n)
      (algebraMap (𝓞 F) F)).range.comap (ρ.app (.of F F)).hom) ≠ 0) :
    IsArithmetic G n ρ Γ :=
  ⟨hf, by rw [Subgroup.relIndex_eq_one.mpr h]; exact one_ne_zero⟩

/-- The standard embedding `𝔾_m ↪ GL_1`, `t ↦ (t)`, over `ℚ`. -/
def unitsEmbedding : unitsFunctor ⟶ generalLinearFin (k := ℚ) 1 where
  app R :=
    GrpCat.ofHom (Units.map (Matrix.scalar (Fin 1) : R →+* Matrix (Fin 1) (Fin 1) R).toMonoidHom)
  naturality R S f := by
    ext t
    apply Units.ext
    ext i j
    show Matrix.scalar (Fin 1) (f.hom (@Units.val R _ t)) i j =
      (Matrix.scalar (Fin 1) (@Units.val R _ t)).map f.hom i j
    obtain rfl := Subsingleton.elim i j
    simp

instance unitsEmbedding_mono : Mono unitsEmbedding := by
  have (R : CommAlgCat.{0} ℚ) : Mono (unitsEmbedding.app R) :=
    (GrpCat.mono_iff_injective _).mpr fun a b h => Units.ext (by
      have h0 := congrArg (fun N : GL (Fin 1) R => (N : Matrix (Fin 1) (Fin 1) R) 0 0) h
      change Matrix.scalar (Fin 1) (@Units.val R _ a) 0 0 =
        Matrix.scalar (Fin 1) (@Units.val R _ b) 0 0 at h0
      simpa using h0)
  exact NatTrans.mono_of_mono_app _

/-- `𝔾_m(ℚ) = ℚˣ` is not arithmetic for `𝔾_m ↪ GL_1`: `𝒢(ℤ) = {±1}` has infinite index. -/
theorem top_not_isArithmetic :
    ¬ IsArithmetic (F := ℚ) unitsFunctor 1 unitsEmbedding ⊤ := by
  rintro ⟨-, h⟩
  let G0 := unitsFunctor.obj (.of ℚ ℚ)
  set H := (Matrix.GeneralLinearGroup.map (n := Fin 1) (algebraMap (𝓞 ℚ) ℚ)).range.comap
    (unitsEmbedding.app (.of ℚ ℚ)).hom
  have hsub : (H : Set G0) ⊆ Set.range (fun u : (𝓞 ℚ)ˣ =>
      (show G0 from Units.map (algebraMap (𝓞 ℚ) ℚ : 𝓞 ℚ →* ℚ) u)) := by
    rintro t ⟨M, hM⟩
    refine ⟨Matrix.GeneralLinearGroup.det M, Units.ext ?_⟩
    have h0 := congrArg (fun N : GL (Fin 1) ℚ => (N : Matrix (Fin 1) (Fin 1) ℚ) 0 0) hM
    change (M : Matrix (Fin 1) (Fin 1) (𝓞 ℚ)).map (algebraMap (𝓞 ℚ) ℚ) 0 0 =
      Matrix.scalar (Fin 1) (@Units.val ℚ _ t) 0 0 at h0
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique] using h0
  have : Finite (𝓞 ℚ)ˣ :=
    Finite.of_equiv _ (Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv).symm.toEquiv
  have hfin : Finite H := ((Set.finite_range _).subset hsub).to_subtype
  have hinf : Infinite G0 := Infinite.of_injective
    (fun n : ℕ => (show G0 from Units.mk0 ((n : ℚ) + 1) (by positivity))) fun a b hab => by
      simpa using congrArg (fun u : ℚˣ => (u : ℚ)) hab
  have hc := H.index_mul_card
  rw [Subgroup.relIndex_top_right] at h
  rw [Nat.card_eq_zero_of_infinite (α := G0), mul_eq_zero] at hc
  exact hc.elim h Nat.card_pos.ne'

section GLn

universe v

variable {k : Type v} [CommRing k] (n : ℕ)

/-- `GL_n(R) ≃* GL_R(R ⊗_k kⁿ)`, `M ↦ e⁻¹ ∘ M ∘ e` with `e : R ⊗_k kⁿ ≃ Rⁿ`. -/
def glFinEquiv (R : CommAlgCat.{v} k) :
    (generalLinearFin (k := k) n).obj R ≃*
      (Module.generalLinearGroupFunctor k (Fin n → k)).obj R :=
  Matrix.GeneralLinearGroup.toLin.trans
    (Units.mapEquiv (LinearEquiv.conjRingEquiv
      (TensorProduct.piScalarRight k R R (Fin n)).symm).toMulEquiv)

/-- `R ⊗_k kⁿ ≃ Rⁿ` commutes with base change along `f : R → S`. -/
theorem piScalarRight_rTensor {R S : CommAlgCat.{v} k} (f : R ⟶ S) (x : R ⊗[k] (Fin n → k)) :
    TensorProduct.piScalarRight k S S (Fin n) (f.hom.toLinearMap.rTensor _ x) =
      fun i => f.hom (TensorProduct.piScalarRight k R R (Fin n) x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul r w => ext i; simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]; ext i; simp

/-- `glFinEquiv` on elements. -/
theorem glFinEquiv_apply (R : CommAlgCat.{v} k) (g : (generalLinearFin (k := k) n).obj R)
    (x : R ⊗[k] (Fin n → k)) :
    Units.val (α := Module.End R (R ⊗[k] (Fin n → k))) (glFinEquiv n R g) x =
      (TensorProduct.piScalarRight k R R (Fin n)).symm
        ((Units.val (α := Matrix (Fin n) (Fin n) R) g).mulVec
          (TensorProduct.piScalarRight k R R (Fin n) x)) :=
  rfl

/-- `generalLinearFin n ≅ GL(kⁿ)`: the matrix-form `GL_n` agrees, naturally in the `k`-algebra
`R`, with the library's `Module.generalLinearGroupFunctor k (Fin n → k)`. -/
def generalLinearFinIso :
    generalLinearFin (k := k) n ≅ Module.generalLinearGroupFunctor k (Fin n → k) :=
  NatIso.ofComponents (fun R => (glFinEquiv n R).toGrpIso) fun {R S} f => by
    ext g : 2
    apply Units.ext
    apply (Algebra.TensorProduct.basis S (Pi.basisFun k (Fin n))).ext
    intro j
    change Units.val (α := Module.End S (S ⊗[k] (Fin n → k)))
        (glFinEquiv n S (Matrix.GeneralLinearGroup.map f.hom.toRingHom g)) _ =
      Module.End.baseChangeAlgHom f.hom
        (Units.val (α := Module.End R (R ⊗[k] (Fin n → k))) (glFinEquiv n R g)) _
    simp only [Algebra.TensorProduct.basis_apply, Pi.basisFun_apply, Module.End.baseChangeAlgHom,
      MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.liftBaseChange_tmul, one_smul,
      LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      LinearMap.coe_restrictScalars, glFinEquiv_apply]
    apply (TensorProduct.piScalarRight k S S (Fin n)).injective
    rw [piScalarRight_rTensor, LinearEquiv.apply_symm_apply]
    ext i
    erw [glFinEquiv_apply, LinearEquiv.apply_symm_apply]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.GeneralLinearGroup.map]
    rfl

end GLn

open Matrix.GeneralLinearGroup

/-- Agreement with Mathlib's `Γ₀(N) ≤ SL₂(ℤ)` on `SL₂(ℤ)`. -/
theorem mem_gamma0_iff_toGL_mem (N : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    A ∈ CongruenceSubgroup.Gamma0 N ↔ Matrix.SpecialLinearGroup.toGL A ∈ gammaZero ℤ N := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

/-- `Γ₀(1) = GL₂(ℤ)`. -/
theorem gammaZero_one (R : Type*) [CommRing R] : gammaZero R 1 = ⊤ :=
  eq_top_iff.mpr fun g _ => by
    show ((1 : ℕ) : R) ∣ _
    rw [Nat.cast_one]; exact one_dvd _

/-- `(1 x; 0 1) ∈ K₀(N)` for every `N` and `x ∈ ℤ̂`. -/
theorem upperRightHom_mem_adelicGammaZero (N : ℕ)
    (x : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ) :
    upperRightHom x ∈ adelicGammaZero N := by
  show ((N : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ)) ∣ _
  simp

/-- The place `2` of `ℚ`, the prime `(2)` of `𝓞 ℚ`. -/
def primeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).mpr
      ((MulEquiv.prime_iff Rat.ringOfIntegersEquiv.toMulEquiv).mp (by
        rw [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, map_ofNat]
        exact Int.prime_two)),
    by simp only [ne_eq, Ideal.span_singleton_eq_bot]; exact two_ne_zero⟩

instance : Nonempty (HeightOneSpectrum (𝓞 ℚ)) := ⟨primeTwo⟩

/-- `(1 0; 1 1) ∈ GL₂(R)`. -/
def lowerUnipotent (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- `(1 0; 1 1) ∉ K₀(0)`: the level is seen (`ℤ̂ ≠ 0`). -/
theorem lowerUnipotent_not_mem_adelicGammaZero_zero :
    lowerUnipotent (∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ) ∉
      adelicGammaZero 0 := by
  intro h
  have h' : ((0 : ℕ) : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ) ∣ 1 := h
  rw [Nat.cast_zero, zero_dvd_iff] at h'
  have h2 := congrArg Subtype.val (congrFun h' primeTwo)
  simp at h2

/-- `(1 0; 1 1) ∉ K₀(2)`: the level is seen at a source level (`2` is not a unit in `ℤ_2`). -/
theorem lowerUnipotent_not_mem_adelicGammaZero_two :
    lowerUnipotent (∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ) ∉
      adelicGammaZero 2 := by
  intro h
  obtain ⟨y, hy⟩ : ((2 : ℕ) : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ) ∣ 1 := h
  set v := primeTwo
  have h2 : IsUnit ((2 : ℕ) : v.adicCompletionIntegers ℚ) :=
    IsUnit.of_mul_eq_one (y v) (congrFun hy v).symm
  have h3 : ((2 : ℕ) : v.adicCompletionIntegers ℚ) = algebraMap (𝓞 ℚ) _ 2 := by
    rw [map_ofNat]; rfl
  rw [h3, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
    HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    HeightOneSpectrum.valuation_of_algebraMap] at h2
  have h4 := (HeightOneSpectrum.intValuation_lt_one_iff_mem v (2 : 𝓞 ℚ)).mpr
    (Ideal.subset_span (Set.mem_singleton 2))
  exact h4.ne h2

/-- `ℤ̂ → 𝔸ᶠ[ℚ]`, the integral finite adèles inside the finite adèles. -/
abbrev zhatToFiniteAdele :
    (∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ) →+* 𝔸ᶠ[ℚ] :=
  FiniteAdeleRing.structureRingHom (𝓞 ℚ) ℚ

/-- `K₀(N)` as a level `K^∞ ≤ GL₂(𝔸_ℚ^∞)`, its image under `ℤ̂ → 𝔸ᶠ[ℚ]`. -/
abbrev adelicGammaZeroLevel (N : ℕ) :
    Subgroup ((generalLinearFin (k := ℚ) 2).obj (.of ℚ 𝔸ᶠ[ℚ])) :=
  (adelicGammaZero N).map (Matrix.GeneralLinearGroup.map zhatToFiniteAdele)

/-- `Γ₀(N) ⊆ Γ_1(K₀(N))`: through `ℤ ⊆ ℚ ⊆ 𝔸ᶠ[ℚ]` and `ℤ ⊆ ℤ̂ ⊆ 𝔸ᶠ[ℚ]`, every element of
`Γ₀(N) ≤ GL₂(ℤ)` lands in the level `K₀(N) ≤ GL₂(𝔸_ℚ^∞)`. -/
theorem gammaZero_le_levelSubgroup_adelicGammaZero (N : ℕ) :
    (gammaZero ℤ N).map (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)) ≤
      levelSubgroup (generalLinearFin (k := ℚ) 2) (adelicGammaZeroLevel N) 1 := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [levelSubgroup_one]
  refine ⟨Matrix.GeneralLinearGroup.map (Int.castRingHom _) γ, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hγ
    refine ⟨Int.castRingHom _ c, ?_⟩
    show Int.castRingHom _ ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = _
    rw [hc, map_mul, map_natCast]
  · have he : zhatToFiniteAdele.comp (Int.castRingHom _) =
        (algebraMap ℚ 𝔸ᶠ[ℚ]).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
    refine Units.ext (Matrix.ext fun i j => ?_)
    exact congrArg (fun φ : ℤ →+* 𝔸ᶠ[ℚ] => φ ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j)) he

/-- `(1 0; 1 1) ∉ K₀(2)` as a level in `GL₂(𝔸_ℚ^∞)`: `ℤ̂ → 𝔸ᶠ[ℚ]` is injective, so the level
is seen after the embedding. -/
theorem lowerUnipotent_not_mem_adelicGammaZeroLevel_two :
    lowerUnipotent 𝔸ᶠ[ℚ] ∉ adelicGammaZeroLevel 2 := by
  rintro ⟨g, hg, he⟩
  have h1 : (g : Matrix (Fin 2) (Fin 2)
      (∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ)) 1 0 = 1 := by
    have h := congrArg (fun M : GL (Fin 2) 𝔸ᶠ[ℚ] => (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[ℚ]) 1 0) he
    change zhatToFiniteAdele ((g : Matrix (Fin 2) (Fin 2)
      (∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ)) 1 0) = 1 at h
    funext v
    exact Subtype.ext (congrArg (fun x : 𝔸ᶠ[ℚ] => x v) h)
  apply lowerUnipotent_not_mem_adelicGammaZero_two
  show ((2 : ℕ) : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletionIntegers ℚ) ∣ 1
  rw [← h1]
  exact hg

end Adelic

section L2

variable {G : Type*} [Group G] [MeasurableSpace G] {Γ A : Subgroup G}
  {μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A)))}

/-- Elements of `L²(G(F) A_G \ G(𝔸_F))` are left `A_G`-invariant. -/
theorem automorphicL2_center_invariant {φ : G → ℂ} (hφ : φ ∈ automorphicL2 Γ A μ) {a : G}
    (ha : a ∈ A) (g : G) : φ (a * g) = φ g := by
  obtain ⟨-, -, hA, -⟩ := hφ
  simpa using hA ⟨a, ha⟩ g

/-- Elements of `L²(G(F) A_G \ G(𝔸_F))` are left `G(F)`-invariant. -/
theorem automorphicL2_rational_invariant {φ : G → ℂ} (hφ : φ ∈ automorphicL2 Γ A μ) {γ : G}
    (hγ : γ ∈ Γ) (g : G) : φ (γ * g) = φ g := by
  obtain ⟨-, hΓ, -, -⟩ := hφ
  exact hΓ γ hγ g

/-- The pairing is conjugate-linear in the second variable: `(φ, iψ) = -i (φ, ψ)`. -/
theorem automorphicPairing_I_smul_right (φ ψ : G → ℂ) :
    automorphicPairing μ φ (fun g => Complex.I * ψ g) = -Complex.I * automorphicPairing μ φ ψ := by
  unfold automorphicPairing
  rw [← integral_const_mul]
  congr 1
  funext q
  simp only [map_mul, Complex.conj_I]
  ring

/-- Constants lie in `L²(G(F) A_G \ G(𝔸_F))` when the quotient has finite measure. -/
theorem const_mem_automorphicL2 [IsFiniteMeasure μ] (c : ℂ) :
    (fun _ => c) ∈ automorphicL2 Γ A μ :=
  ⟨measurable_const, fun _ _ _ => rfl, fun _ _ => by simp,
    fun _ => ‖c‖, memLp_const _, fun _ => le_rfl⟩

/-- `(1, 1) = μ(G(F) A_G \ G(𝔸_F))`: the pairing of the constant `1` with itself is the volume. -/
theorem automorphicPairing_one_one [IsFiniteMeasure μ] :
    automorphicPairing μ (fun _ => 1) (fun _ => 1) = (μ.real Set.univ : ℂ) := by
  simp [automorphicPairing]

end L2

section Convolution

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- `R(1, δ_a) φ = φ(· a)`: the action is by right translation. -/
theorem automorphicConvolution_dirac [MeasurableSingletonClass G] (a : G) (φ : G → ℂ) (g : G) :
    automorphicConvolution (Measure.dirac a) (fun _ => 1) φ g = φ (g * a) := by
  simp [automorphicConvolution, integral_dirac]

/-- `R(f)` preserves left `γ`-invariance (so it acts on functions on `G(F) \ G(𝔸_F)`). -/
theorem automorphicConvolution_left_invariant (ν : Measure G) (f φ : G → ℂ) (γ : G)
    (hφ : ∀ g, φ (γ * g) = φ g) (g : G) :
    automorphicConvolution ν f φ (γ * g) = automorphicConvolution ν f φ g := by
  simp only [automorphicConvolution, mul_assoc, hφ]

end Convolution

section Hecke

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] {Kinf : Subgroup Ginf} [CompactSpace Kinf]

/-- The product of `H = H_∞ ⊗ H^∞` on pure tensors is componentwise convolution:
`(S ⊗ f)(T ⊗ g) = (S * T) ⊗ (f ⋆ g)`, `S * T` the convolution of `H_∞` and
`f ⋆ g = heckeConvolution volume f g`. -/
theorem globalHeckeAlgebra_tmul_mul_tmul {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]
    [IsTopologicalGroup Gfin] [MeasureSpace Gfin] [BorelSpace Gfin]
    [(volume : Measure Gfin).IsHaarMeasure] (S T : archimedeanHeckeAlgebra 𝓜 Ginf Kinf)
    (f g : smoothCompactSupport Gfin) :
    ((S ⊗ₜ f) * (T ⊗ₜ g) : globalHeckeAlgebra 𝓜 Ginf Kinf Gfin) =
      archimedeanHeckeAlgebra.convolution S T ⊗ₜ
        ⟨heckeConvolution volume f g, (f * g).2⟩ :=
  Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

/-- `C_c^∞(pt) = ℂ`, `f ↦ f(pt)`. -/
def smoothCompactSupportPUnit : smoothCompactSupport PUnit ≃ₗ[ℂ] ℂ where
  toFun f := f.1 PUnit.unit
  invFun c := ⟨fun _ => c, IsLocallyConstant.const c, HasCompactSupport.of_compactSpace _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Dirac mass is the Haar measure of the one-point group. -/
instance : (volume : Measure PUnit).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top (Measure.dirac PUnit.unit) _
  map_mul_left_eq_self _ := by
    rw [show (fun x : PUnit => _ * x) = id from funext fun _ => rfl, Measure.map_id]
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    rw [show U = Set.univ from Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx]
    simp [volume]

/-- Convolution on the one-point group is the product of values: `C_c^∞(pt) = ℂ` as rings. -/
theorem smoothCompactSupportPUnit_mul (f g : smoothCompactSupport PUnit) :
    smoothCompactSupportPUnit (f * g) =
      smoothCompactSupportPUnit f * smoothCompactSupportPUnit g := by
  show ∫ x, f.1 x * g.1 (x⁻¹ * PUnit.unit) ∂(Measure.dirac PUnit.unit) = f.1 _ * g.1 _
  rw [integral_dirac]

variable (Kinf) in
/-- `H_∞ ⊗ C_c^∞(pt) ≃ H_∞`: at a one-point finite part the global Hecke algebra is `H_∞`. -/
def globalHeckeAlgebraPUnit :
    globalHeckeAlgebra 𝓜 Ginf Kinf PUnit ≃ₗ[ℂ] archimedeanHeckeAlgebra 𝓜 Ginf Kinf :=
  (TensorProduct.congr (LinearEquiv.refl ℂ _) smoothCompactSupportPUnit).trans
    (TensorProduct.rid ℂ _)

variable (Kinf) in
/-- `T ⊗ 2 ↦ 2 T` under `H_∞ ⊗ C_c^∞(pt) ≃ H_∞`. -/
theorem globalHeckeAlgebraPUnit_tmul (T : archimedeanHeckeAlgebra 𝓜 Ginf Kinf) :
    globalHeckeAlgebraPUnit Kinf
      (T ⊗ₜ smoothCompactSupportPUnit.symm (2 : ℂ)) = (2 : ℂ) • T := by
  simp [globalHeckeAlgebraPUnit]

variable (Kinf) in
/-- Degenerate case: at a one-point finite part, `H_∞ ⊗ C_c^∞(pt) ≃ H_∞` is multiplicative on pure
tensors, `(S ⊗ a)(T ⊗ b) ↦ (a S)(b T)`: the product of `H` is the convolution of `H_∞`. -/
theorem globalHeckeAlgebraPUnit_tmul_mul_tmul (S T : archimedeanHeckeAlgebra 𝓜 Ginf Kinf)
    (f g : smoothCompactSupport PUnit) :
    globalHeckeAlgebraPUnit Kinf ((S ⊗ₜ f) * (T ⊗ₜ g)) =
      globalHeckeAlgebraPUnit Kinf (S ⊗ₜ f) * globalHeckeAlgebraPUnit Kinf (T ⊗ₜ g) := by
  simp only [globalHeckeAlgebraPUnit, Algebra.TensorProduct.tmul_mul_tmul, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul,
    smoothCompactSupportPUnit_mul, smul_mul_smul_comm]

end Hecke

end AdelicQuotient.Sanity
