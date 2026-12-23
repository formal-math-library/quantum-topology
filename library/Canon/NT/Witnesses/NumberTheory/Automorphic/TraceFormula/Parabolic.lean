import Canon.NumberTheory.Automorphic.TraceFormula.Parabolic
import Canon.NumberTheory.Automorphic.TraceFormula.Parabolic.Sanity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

open CategoryTheory AlgebraicGroup NumberField
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.ClosedSubgroup
open AlgebraicGeometry.AffineGroupScheme.TorusExample AdelicQuotient.Sanity
open IsDedekindDomain
open scoped NumberField.AdeleRing TensorProduct

noncomputable section

namespace NT.Witnesses.NumberTheory.Automorphic.TraceFormula.Parabolic

/-- `f(c ≫ e) = f_R(e)` for the comorphism `c` of `f : H → G`. -/
theorem comorphism_comp {k : Type} [CommRing k] {H G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    (f : H ⟶ G) {R : CommAlgCat.{0} k} (e : (H ⋙ forget GrpCat).coreprX ⟶ R) :
    comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ e =
      (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
        ((f.app R).hom ((H ⋙ forget GrpCat).corepresentableBy.homEquiv e)) := by
  have h1 : (H ⋙ forget GrpCat).corepresentableBy.homEquiv e =
      (H ⋙ forget GrpCat).map e (H ⋙ forget GrpCat).coreprx := by
    rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp]
  rw [comorphism, Functor.CorepresentableBy.homEquiv_symm_comp, h1]
  congr 1
  exact (NatTrans.naturality_apply (Functor.whiskerRight f (forget GrpCat)) e _).symm

/-- For a closed embedding `f : H → G` and an injective `φ : A → B`, a point `x ∈ G(A)`
whose image lies in `f(H(B))` lies in `f(H(A))`. -/
theorem mem_range_of_map {k : Type} [CommRing k] {H G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    {f : H ⟶ G} (hf : IsClosedEmbedding f) {A B : CommAlgCat.{0} k} (φ : A ⟶ B)
    (hφ : Function.Injective φ.hom) (x : G.obj A)
    (hx : (G.map φ).hom x ∈ (f.app B).hom.range) : x ∈ (f.app A).hom.range := by
  let cH := (H ⋙ forget GrpCat).corepresentableBy
  let cG := (G ⋙ forget GrpCat).corepresentableBy
  let c := comorphism (Functor.whiskerRight f (forget GrpCat))
  obtain ⟨y, hy⟩ := hx
  let e := cG.homEquiv.symm x
  have h1 : c ≫ cH.homEquiv.symm y = e ≫ φ := by
    rw [comorphism_comp, Equiv.apply_symm_apply, hy, Functor.CorepresentableBy.homEquiv_symm_comp]
    rfl
  have hker : ∀ a ∈ RingHom.ker c.hom, e.hom a = 0 := by
    intro a ha
    apply hφ
    have h2 := congrArg (fun g => g.hom a) h1
    simp only [CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply] at h2
    rw [← h2, RingHom.mem_ker.mp ha, map_zero, map_zero]
  let e' := (Ideal.Quotient.liftₐ (RingHom.ker c.hom) e.hom hker).comp
    (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom
  have he' : c ≫ CommAlgCat.ofHom e' = e := by
    ext a
    change e' (c.hom a) = e.hom a
    have : (Ideal.quotientKerAlgEquivOfSurjective hf).symm (c.hom a) =
        Ideal.Quotient.mk (RingHom.ker c.hom) a :=
      (AlgEquiv.symm_apply_eq _).mpr rfl
    change Ideal.Quotient.liftₐ (RingHom.ker c.hom) e.hom hker
      ((Ideal.quotientKerAlgEquivOfSurjective hf).symm (c.hom a)) = e.hom a
    rw [this]
    rfl
  refine ⟨cH.homEquiv (CommAlgCat.ofHom e'), cG.homEquiv.symm.injective ?_⟩
  have h3 := comorphism_comp f (CommAlgCat.ofHom e')
  rw [he'] at h3
  exact h3.symm

local notation "Q̄" => AlgebraicClosure ℚ
local notation "Q̄̄" => AlgebraicClosure (AlgebraicClosure ℚ)
local notation "res" => CommAlgCat.restrictScalarsAlgebraMap ℚ (AlgebraicClosure ℚ)
local notation "res'" =>
  CommAlgCat.restrictScalarsAlgebraMap (AlgebraicClosure ℚ) (AlgebraicClosure (AlgebraicClosure ℚ))

/-- `(𝔾_m)_{ℚ̄}` and `𝔾_m` over `ℚ̄` have the same points. -/
def gmBaseChangeIso :
    (res ⋙ multiplicativeGroup ℚ) ⋙ forget GrpCat ≅ multiplicativeGroup Q̄ ⋙ forget GrpCat :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- `(𝔾_m)_{ℚ̄̄}`, base changed twice, and `𝔾_m` over `ℚ̄̄` have the same points. -/
def gmDoubleBaseChangeIso :
    (res' ⋙ res ⋙ multiplicativeGroup ℚ) ⋙ forget GrpCat ≅
      multiplicativeGroup Q̄̄ ⋙ forget GrpCat :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- `(𝔾_m)_{ℚ̄}` is a Borel subgroup of itself: smooth, connected, commutative. -/
theorem isBorel_self_res_gm : (selfSub (res ⋙ multiplicativeGroup ℚ)).IsBorel := by
  obtain ⟨a⟩ := algEquiv_of_iso gmBaseChangeIso.symm
  have hs := isSmooth_multiplicativeGroup Q̄
  have hc := isConnected_multiplicativeGroup Q̄
  have := hs.2
  exact ⟨⟨hs.1.equiv a, Algebra.IsGeometricallyReduced.of_injective a.symm.toAlgHom
      a.symm.injective⟩,
    (PrimeSpectrum.homeomorphOfRingEquiv a.toRingEquiv).connectedSpace_iff.mp hc,
    Group.isSolvable_of_comm fun a b => @mul_comm (Q̄̄)ˣ _ a b,
    fun _ _ _ _ _ _ x _ => ⟨x, rfl⟩⟩

/-- `𝔾_m` is a parabolic subgroup of itself over `ℚ`. -/
theorem isParabolic_gm : (selfSub (multiplicativeGroup ℚ)).IsParabolic :=
  ⟨isSmooth_multiplicativeGroup ℚ, selfSub _, isBorel_self_res_gm, fun _ x _ => ⟨x, rfl⟩⟩

/-- Every `ℚ`-algebra `R` injects into a `ℚ̄̄`-algebra, `R → ℚ̄̄ ⊗_ℚ R`. -/
theorem exists_injective_baseChange (R : CommAlgCat.{0} ℚ) :
    ∃ (S : CommAlgCat.{0} Q̄̄) (φ : R ⟶ (res).obj ((res').obj S)), Function.Injective φ.hom :=
  ⟨.of Q̄̄ (Q̄̄ ⊗[ℚ] R), ConcreteCategory.ofHom (C := CommAlgCat.{0} ℚ)
    { toRingHom := (Algebra.TensorProduct.includeRight (R := ℚ) (A := Q̄̄) (B := R)).toRingHom
      commutes' := fun r => DFunLike.congr_fun (RingHom.ext_rat
        ((Algebra.TensorProduct.includeRight (R := ℚ) (A := Q̄̄) (B := R)).toRingHom.comp
          (algebraMap ℚ R)) _) r },
    fun _ _ hab => Algebra.TensorProduct.includeRight_injective (R := ℚ) (A := Q̄̄) (B := R)
      (algebraMap ℚ Q̄̄).injective hab⟩

/-- `P₀ = 𝔾_m` is a minimal parabolic subgroup of `𝔾_m` over `ℚ`: every parabolic `Q` contains a
Borel subgroup of `(𝔾_m)_{ℚ̄}`, which is all of it, so `Q(ℚ̄̄ ⊗ R) = (ℚ̄̄ ⊗ R)^×` and, by descent,
`Q(R) = R^×`. -/
theorem isMinimalParabolic_gm : (selfSub (multiplicativeGroup ℚ)).IsMinimalParabolic := by
  refine ⟨isParabolic_gm, fun Q hQ _ R => ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨-, B, hB, hle⟩ := hQ
  obtain ⟨a⟩ := algEquiv_of_iso gmDoubleBaseChangeIso.symm
  have hs := isSmooth_multiplicativeGroup Q̄̄
  have hc := isConnected_multiplicativeGroup Q̄̄
  have := hs.2
  have hmax := hB.2.2.2 (selfSub _)
    ⟨hs.1.equiv a, Algebra.IsGeometricallyReduced.of_injective a.symm.toAlgHom a.symm.injective⟩
    ((PrimeSpectrum.homeomorphOfRingEquiv a.toRingEquiv).connectedSpace_iff.mp hc)
    (Group.isSolvable_of_comm fun a b => @mul_comm (Q̄̄)ˣ _ a b)
    (fun _ y _ => ⟨y, rfl⟩)
  obtain ⟨S, φ, hφ⟩ := exists_injective_baseChange R
  have h1 := hmax S ⟨((multiplicativeGroup ℚ).map φ).hom u, rfl⟩
  exact mem_range_of_map Q.isClosedEmbedding φ hφ u (hle _ h1)

/-- The units `u` of `A` with `‖φ(u)‖ = 1`, for a ring map `φ` to a normed field. -/
def normOneUnits {A E : Type*} [CommRing A] [NormedField E] (φ : A →+* E) : Subgroup Aˣ where
  carrier := {u | ‖φ u‖ = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul, norm_mul] at ha hb ⊢
    rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {u} hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [map_units_inv, norm_inv, hu, inv_one]

/-- The component `x ↦ x_w` of `𝔸_ℚ` at an infinite place. -/
def evalInfinite (w : InfinitePlace ℚ) : 𝔸[ℚ] →+* w.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace ℚ => w.Completion) w).comp
    (RingHom.fst (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))

/-- The component `x ↦ x_v` of `𝔸_ℚ` at a finite place. -/
def evalFinite (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) : 𝔸[ℚ] →+* v.adicCompletion ℚ :=
  (RestrictedProduct.evalRingHom _ v).comp
    (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))

/-- The standard maximal compact subgroup `K = {±1} × ∏_p ℤ_p^×` of `𝔸_ℚ^× = GL₁(𝔸_ℚ)`: the
idèles with `|x_v|_v = 1` at every place (`|x_∞| = 1` is `x_∞ = ±1`, `|x_p|_p = 1` is
`x_p ∈ ℤ_p^×`). -/
def maximalCompact : Subgroup 𝔸[ℚ]ˣ :=
  (⨅ w, normOneUnits (evalInfinite w)) ⊓ ⨅ v, normOneUnits (evalFinite v)

/-- A nonzero `y` of a normed field with `‖y‖ⁿ, ‖y⁻¹‖ⁿ ≤ B` for all `n` has norm `1`. -/
theorem norm_eq_one_of_bounded {E : Type*} [NormedField E] {y : E} (hy : y ≠ 0) (B : ℝ)
    (h1 : ∀ n : ℕ, ‖y‖ ^ n ≤ B) (h2 : ∀ n : ℕ, ‖y⁻¹‖ ^ n ≤ B) : ‖y‖ = 1 := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rcases lt_trichotomy ‖y‖ 1 with h | h | h
  · have h' : 1 < ‖y⁻¹‖ := by rw [norm_inv]; exact one_lt_inv₀ hpos |>.mpr h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h'
    exact absurd (h2 n) (not_le.mpr hn)
  · exact h
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    exact absurd (h1 n) (not_le.mpr hn)

/-- A character of a closed subgroup `H ≤ 𝔾_m` is a Laurent polynomial `p` in the
coordinate: `χ(h) = p(ι(h))` on `R`-points, for every `ℚ`-algebra `R`. -/
theorem exists_laurent (H : ClosedSubgroup (multiplicativeGroup ℚ)) (χ : Character H.group) :
    ∃ p : MonoidAlgebra ℚ (Multiplicative ℤ), ∀ (R : CommAlgCat.{0} ℚ) (h : H.group.obj R),
      ((χ.app R h : Rˣ) : R) = MonoidAlgebra.lift ℚ R (Multiplicative ℤ)
        ((Units.coeHom R).comp (zpowersHom Rˣ ((H.ι.app R).hom h))) p := by
  let E := multiplicativeGroupCorepresentableBy ℚ
  let cH := (H.group ⋙ forget GrpCat).corepresentableBy
  let cG := (multiplicativeGroup ℚ ⋙ forget GrpCat).corepresentableBy
  let X := (H.group ⋙ forget GrpCat).coreprX
  let univ : H.group.obj X := cH.homEquiv (𝟙 X)
  let L : CommAlgCat.{0} ℚ := .of ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))
  let comE : L ⟶ X := E.homEquiv.symm ((H.ι.app X).hom univ)
  have key : ∀ {R : CommAlgCat.{0} ℚ} (c : X ⟶ R),
      comE ≫ c = E.homEquiv.symm ((H.ι.app R).hom (cH.homEquiv c)) := by
    intro R c
    rw [Functor.CorepresentableBy.homEquiv_symm_comp]
    congr 1
    have h1 : cH.homEquiv c = (H.group ⋙ forget GrpCat).map c univ := by
      rw [← cH.homEquiv_comp, Category.id_comp]
    rw [h1]
    exact (NatTrans.naturality_apply (Functor.whiskerRight H.ι (forget GrpCat)) c univ).symm
  have hsurj : Function.Surjective comE.hom := by
    let c := comorphism (Functor.whiskerRight H.ι (forget GrpCat))
    let a : L ⟶ _ := E.homEquiv.symm (cG.homEquiv (𝟙 _))
    let s : _ ⟶ L := cG.homEquiv.symm (E.homEquiv (𝟙 _))
    have hsa : s ≫ a = 𝟙 _ := cG.homEquiv.injective (by
      rw [cG.homEquiv_comp, Equiv.apply_symm_apply, ← E.homEquiv_comp, Category.id_comp,
        Equiv.apply_symm_apply])
    have hac : a ≫ c = comE := E.homEquiv.injective (by
      rw [E.homEquiv_comp, Equiv.apply_symm_apply, ← cG.homEquiv_comp, Category.id_comp,
        Equiv.apply_symm_apply]
      exact Equiv.apply_symm_apply _ _)
    intro z
    obtain ⟨y, hy⟩ := H.isClosedEmbedding z
    refine ⟨s.hom y, ?_⟩
    have h2 : a.hom (s.hom y) = y := congrArg (fun g => g.hom y) hsa
    rw [← hac, CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply, h2, hy]
  obtain ⟨p, hp⟩ := hsurj ((χ.app X univ : Xˣ) : X)
  refine ⟨p, fun R h => ?_⟩
  let c := cH.homEquiv.symm h
  have hh : h = (H.group.map c).hom univ := by
    change h = (H.group ⋙ forget GrpCat).map c univ
    rw [← cH.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have h3 : ((χ.app R h : Rˣ) : R) = c.hom ((χ.app X univ : Xˣ) : X) := by
    conv_lhs => rw [hh]
    rw [χ.naturality]
    rfl
  rw [h3, ← hp]
  have h4 := congrArg (fun g => g.hom p) (key c)
  simp only [CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply] at h4
  rw [h4, Equiv.apply_symm_apply]
  rfl

/-- At one place `φ` where every element of `K` has norm `1`, a character of a closed
`H ≤ 𝔾_m` has norm `1` at `φ` on `K ∩ H(𝔸)`. -/
theorem norm_character_eq_one {E : Type*} [NormedField E] (φ : 𝔸[ℚ] →+* E)
    (hK : ∀ k ∈ maximalCompact, ‖φ k‖ = 1) (H : ClosedSubgroup (multiplicativeGroup ℚ))
    (χ : Character H.group) (h : H.group.obj (.of ℚ 𝔸[ℚ]))
    (hh : (H.ι.app _).hom h ∈ maximalCompact) :
    ‖φ (χ.app (.of ℚ 𝔸[ℚ]) h : 𝔸[ℚ])‖ = 1 := by
  obtain ⟨p, hp⟩ := exists_laurent H χ
  let B : ℝ := ∑ a ∈ p.coeff.support, ‖φ (algebraMap ℚ 𝔸[ℚ] (p.coeff a))‖
  have hbound : ∀ g : H.group.obj (.of ℚ 𝔸[ℚ]), (H.ι.app _).hom g ∈ maximalCompact →
      ‖φ (χ.app (.of ℚ 𝔸[ℚ]) g : 𝔸[ℚ])‖ ≤ B := by
    intro g hg
    rw [hp, MonoidAlgebra.lift_apply', Finsupp.sum, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [map_mul, norm_mul]
    have hu : ‖φ (((Units.coeHom 𝔸[ℚ]).comp (zpowersHom 𝔸[ℚ]ˣ ((H.ι.app _).hom g))) a)‖ = 1 :=
      hK _ (zpow_mem hg _)
    rw [hu, mul_one]
  have hK' : ∀ n : ℕ, (H.ι.app _).hom (h ^ n) ∈ maximalCompact := fun n => by
    rw [map_pow]; exact pow_mem hh n
  have hK'' : ∀ n : ℕ, (H.ι.app _).hom (h⁻¹ ^ n) ∈ maximalCompact := fun n => by
    rw [map_pow, map_inv]; exact pow_mem (inv_mem hh) n
  refine norm_eq_one_of_bounded ?_ B (fun n => ?_) (fun n => ?_)
  · exact ((Units.map (φ : 𝔸[ℚ] →* E)) (χ.app _ h)).ne_zero
  · have := hbound _ (hK' n)
    rwa [map_pow, Units.val_pow_eq_pow_val, map_pow, norm_pow] at this
  · have := hbound _ (hK'' n)
    rwa [map_pow, map_inv, Units.val_pow_eq_pow_val, map_pow, norm_pow, map_units_inv] at this

/-- The standard maximal compact `K = {±1} × ∏_p ℤ_p^×` of `GL₁(𝔸_ℚ) = 𝔸_ℚ^×`, with the law
`K ∩ H(𝔸) ⊆ H(𝔸)¹` for every closed subgroup `H ≤ 𝔾_m` (Arthur, §4, p. 24, at `G = GL(1)`). -/
def gmMaximalCompact : NormOneAdelicSubgroup (multiplicativeGroup ℚ) where
  carrier := maximalCompact
  mem_normOne H h hh := by
    rw [← SetLike.mem_coe, coe_normOneAdelicPoints]
    intro χ
    have hinf : ∀ w, ‖(χ.app (.of ℚ 𝔸[ℚ]) h : 𝔸[ℚ]).1 w‖ = 1 := fun w =>
      norm_character_eq_one (evalInfinite w)
        (fun k hk => (Subgroup.mem_iInf.mp (Subgroup.mem_inf.mp hk).1) w) H χ h hh
    have hfin : ∀ v, ‖(χ.app (.of ℚ 𝔸[ℚ]) h : 𝔸[ℚ]).2 v‖ = 1 := fun v =>
      norm_character_eq_one (evalFinite v)
        (fun k hk => (Subgroup.mem_iInf.mp (Subgroup.mem_inf.mp hk).2) v) H χ h hh
    simp only [AdeleRing.ideleContent, hinf, hfin, one_pow, Finset.prod_const_one, finprod_one,
      mul_one]

/-- The Iwasawa datum of `GL₁` over `ℚ`: `K = {±1} × ∏_p ℤ_p^×`, `P₀ = GL₁` (a torus is its own
minimal parabolic), and `𝔸_ℚ^× = P₀(𝔸_ℚ) K` (Arthur, §4, p. 24, at `G = GL(1)`). -/
def gmIwasawa : NormOneIwasawaDatum (multiplicativeGroup ℚ) where
  toNormOneAdelicSubgroup := gmMaximalCompact
  minimalParabolic := selfSub _
  isMinimalParabolic := isMinimalParabolic_gm
  exists_mul x := ⟨x, 1, one_mem _, (mul_one _).symm⟩

end NT.Witnesses.NumberTheory.Automorphic.TraceFormula.Parabolic
