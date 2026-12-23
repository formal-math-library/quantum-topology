/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/WittVector/Basic.lean
  Copyright (c) 2020 Johan Commelin. Authors: Johan Commelin, Robert Y. Lewis
-/
import Canon.NumberTheory.PAdicHodge.AInfCohomology.ProEtale
import Mathlib.RingTheory.WittVector.Compare

noncomputable section

open CategoryTheory Limits WittVector
open scoped TensorProduct

universe u

namespace AInfProEtaleSanity

/-- `p` is not a unit in `ZMod p` (it is `0`). -/
instance factNotIsUnitZMod (p : ℕ) [Fact p.Prime] : Fact ¬IsUnit (p : ZMod p) :=
  ⟨by rw [ZMod.natCast_self]; exact not_isUnit_zero⟩

/-- The identification `ZMod p / (p) → ZMod p` (`p = 0` in `ZMod p`). -/
def modPToZMod (p : ℕ) : ModP (ZMod p) p →+* ZMod p :=
  Ideal.Quotient.lift _ (RingHom.id _) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [CharP.cast_eq_zero, mul_zero, RingHom.id_apply]

/-- `modPToZMod` is a section of the quotient map. -/
theorem mk_modPToZMod (p : ℕ) (z : ModP (ZMod p) p) :
    Ideal.Quotient.mk _ (modPToZMod p z) = z := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [modPToZMod, Ideal.Quotient.lift_mk, RingHom.id_apply]

/-- `F` on truncations is `WittVector.frobenius` followed by truncation. -/
theorem frobenius_truncate {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (r : ℕ)
    (x : WittVector p R) :
    TruncatedWittVector.frobenius r (truncate (r + 1) x) = truncate r (frobenius x) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ x

/-- The `θ̃`-family of the perfectoid ring `O = ZMod p`, `θ̃_r = W_r(pr_r)`
(BMS Example 3.15). -/
def thetaFamilyZMod (p : ℕ) [Fact p.Prime] : Ainf.ThetaFamily (ZMod p) p where
  thetaTilde r := (truncate r).comp (WittVector.map ((modPToZMod p).comp (PreTilt.coeff r)))
  frobenius_comp r := RingHom.ext fun a => by
    simp only [RingHom.comp_apply]
    rw [frobenius_truncate]
    congr 1
    ext n
    rw [WittVector.coeff_frobenius_charP, WittVector.map_coeff, WittVector.map_coeff,
      RingHom.comp_apply, RingHom.comp_apply, ← map_pow (modPToZMod p), PreTilt.coeff_pow_p]
  mk_coeff r x i := by
    simp only [RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact mk_modPToZMod p _

/-- `θ̃_r = F ∘ θ̃_{r+1}` gives `ker θ̃_{r+1} ⊆ ker θ̃_r`. -/
theorem ker_succ_le {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
    (T : Ainf.ThetaFamily O p) (r : ℕ) :
    RingHom.ker (T.thetaTilde (r + 1)) ≤
      (RingHom.ker (T.thetaTilde r)).comap (AlgHom.id (Ainf O p) (Ainf O p)) := fun a ha => by
  rw [Ideal.mem_comap, AlgHom.id_apply, RingHom.mem_ker, ← T.frobenius_comp r,
    RingHom.comp_apply, RingHom.mem_ker.1 ha, map_zero]

/-- `p^r ∈ ker θ̃_r` for `O = ZMod p` (`W_r(𝔽_p) = ℤ/p^r`). -/
theorem pow_mem_ker_thetaTilde (p : ℕ) [Fact p.Prime] (r : ℕ) :
    (p : Ainf (ZMod p) p) ^ r ∈ RingHom.ker ((thetaFamilyZMod p).thetaTilde r) := by
  have := TruncatedWittVector.charP_zmod p r
  rw [RingHom.mem_ker, map_pow, map_natCast, ← Nat.cast_pow, CharP.cast_eq_zero]

/-- Every element of `W_n(𝔽_p) ≅ ℤ/p^n` is a natural number. -/
theorem exists_natCast_eq (p : ℕ) [Fact p.Prime] (n : ℕ) (a : TruncatedWittVector p n (ZMod p)) :
    ∃ m : ℕ, (m : TruncatedWittVector p n (ZMod p)) = a :=
  ⟨((TruncatedWittVector.zmodEquivTrunc p n).symm a).val, by
    rw [← map_natCast (TruncatedWittVector.zmodEquivTrunc p n), ZMod.natCast_zmod_val,
      RingEquiv.apply_symm_apply]⟩

/-- The kernel of `F : W_2(𝔽_p) → W_1(𝔽_p)` (that is `pℤ/p²`) has square zero. -/
theorem mul_eq_zero_of_frobenius (p : ℕ) [hp : Fact p.Prime]
    {a b : TruncatedWittVector p (1 + 1) (ZMod p)}
    (ha : TruncatedWittVector.frobenius 1 a = 0) (hb : TruncatedWittVector.frobenius 1 b = 0) :
    a * b = 0 := by
  obtain ⟨m, rfl⟩ := exists_natCast_eq p (1 + 1) a
  obtain ⟨n, rfl⟩ := exists_natCast_eq p (1 + 1) b
  have := TruncatedWittVector.charP_zmod p 1
  have : CharP (TruncatedWittVector p (1 + 1) (ZMod p)) (p ^ 2) :=
    TruncatedWittVector.charP_zmod p 2
  rw [map_natCast, CharP.cast_eq_zero_iff _ (p ^ 1), pow_one] at ha hb
  rw [← Nat.cast_mul, CharP.cast_eq_zero_iff _ (p ^ 2), pow_two]
  exact mul_dvd_mul ha hb

/-- The family `(p^r mod (ker θ̃_r)²)_r`, `p^r ∈ ker θ̃_r`, for `O = ZMod p`. -/
def pPowFamily (p : ℕ) [Fact p.Prime] :
    ∀ r : ℕ, (RingHom.ker ((thetaFamilyZMod p).thetaTilde r)).Cotangent :=
  fun r => Ideal.toCotangent _ ⟨_, pow_mem_ker_thetaTilde p r⟩

/-- The natural map `W_2(𝔽_p){1} → W_1(𝔽_p){1}` does not send `p²` to `p`:
`p² - p ∉ (ker θ̃_1)²` (apply `θ̃_2`, which maps `ker θ̃_1` into `ker F`, of square zero). -/
theorem mapCotangent_pPowFamily_ne (p : ℕ) [hp : Fact p.Prime] :
    Ideal.mapCotangent _ _ (AlgHom.id _ _) (ker_succ_le (thetaFamilyZMod p) 1)
      (pPowFamily p (1 + 1)) ≠ pPowFamily p 1 := by
  intro h
  rw [pPowFamily, pPowFamily, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq] at h
  set T := thetaFamilyZMod p
  have hmem : ((p : Ainf (ZMod p) p) ^ (1 + 1) - p ^ 1) ∈ RingHom.ker (T.thetaTilde 1) ^ 2 := h
  have hle : RingHom.ker (T.thetaTilde 1) ≤ (RingHom.ker
      (TruncatedWittVector.frobenius (p := p) (R := ZMod p) 1)).comap (T.thetaTilde (1 + 1)) :=
    fun a ha => by
      rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, T.frobenius_comp 1]
      exact ha
  have hK : RingHom.ker (TruncatedWittVector.frobenius (p := p) (R := ZMod p) 1) ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    exact (Ideal.mem_bot).2 (mul_eq_zero_of_frobenius p ha hb)
  have h2 : T.thetaTilde (1 + 1) ((p : Ainf (ZMod p) p) ^ (1 + 1) - p ^ 1) = 0 := by
    have := Ideal.le_comap_pow (T.thetaTilde (1 + 1)) 2 (Ideal.pow_right_mono hle 2 hmem)
    rwa [hK, Ideal.mem_comap, Ideal.mem_bot] at this
  have : CharP (TruncatedWittVector p (1 + 1) (ZMod p)) (p ^ 2) :=
    TruncatedWittVector.charP_zmod p 2
  have hp2 : (p : TruncatedWittVector p (1 + 1) (ZMod p)) ^ (1 + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact (CharP.cast_eq_zero_iff _ (p ^ 2) _).2 dvd_rfl
  rw [map_sub, map_pow, map_pow, map_natCast, hp2, zero_sub, neg_eq_zero, pow_one,
    CharP.cast_eq_zero_iff _ (p ^ 2)] at h2
  have := Nat.le_of_dvd hp.out.pos h2
  nlinarith [hp.out.two_le]

/-- The Frobenius of `O♭ = PreTilt (ZMod p)` (the perfection of `𝔽_p`) is the identity. -/
theorem frobenius_preTilt_zmod (p : ℕ) [Fact p.Prime] :
    frobenius (PreTilt (ZMod p) p) p = RingHom.id _ :=
  RingHom.ext fun x => Perfection.ext fun n => by
    change PreTilt.coeff n (x ^ p) = PreTilt.coeff n x
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
    rw [map_pow, ← hz, ← map_pow, ZMod.pow_card]

/-- `φ = W(Frobenius of O♭)` is the identity of `A_inf = W(O♭)` for `O = ZMod p`. -/
theorem witt_map_frobenius_zmod (p : ℕ) [Fact p.Prime] :
    WittVector.map (p := p) (frobenius (PreTilt (ZMod p) p) p) = RingHom.id _ := by
  rw [frobenius_preTilt_zmod, WittVector.map_id]

/-- `θ̃_k = F ∘ ⋯ ∘ F ∘ θ̃_n` for `k ≤ n` fixes natural numbers. -/
theorem thetaTilde_eq_natCast_of_le {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime]
    [Fact ¬IsUnit (p : O)] (T : Ainf.ThetaFamily O p) (y : Ainf O p) (m k : ℕ) :
    ∀ n, k ≤ n → T.thetaTilde n y = m → T.thetaTilde k y = m := by
  intro n hkn
  induction n, hkn using Nat.le_induction with
  | base => exact id
  | succ n _ ih =>
    intro h
    apply ih
    rw [← T.frobenius_comp n, RingHom.comp_apply, h, map_natCast]

/-- For `O = ZMod p` and `k ≤ 4`, `θ̃_4` maps `ker θ̃_k` into `p^k W_4(𝔽_p)`. -/
theorem ker_thetaTilde_le_comap (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≤ 4) :
    RingHom.ker ((thetaFamilyZMod p).thetaTilde k) ≤
      (Ideal.span {(p : TruncatedWittVector p 4 (ZMod p)) ^ k}).comap
        ((thetaFamilyZMod p).thetaTilde 4) := fun y hy => by
  obtain ⟨m, hm⟩ := exists_natCast_eq p 4 ((thetaFamilyZMod p).thetaTilde 4 y)
  have := TruncatedWittVector.charP_zmod p k
  rw [RingHom.mem_ker, thetaTilde_eq_natCast_of_le _ y m k 4 hk hm.symm,
    CharP.cast_eq_zero_iff _ (p ^ k)] at hy
  obtain ⟨q, rfl⟩ := hy
  rw [Ideal.mem_comap, ← hm, Nat.cast_mul, Nat.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- `θ̃_4` maps `ker θ̃_k · ker θ̃_l` into `p^{k+l} W_4(𝔽_p)` (`k, l ≤ 4`). -/
theorem mul_ker_thetaTilde_le_comap (p : ℕ) [Fact p.Prime] {k l : ℕ} (hk : k ≤ 4) (hl : l ≤ 4) :
    RingHom.ker ((thetaFamilyZMod p).thetaTilde k) *
        RingHom.ker ((thetaFamilyZMod p).thetaTilde l) ≤
      (Ideal.span {(p : TruncatedWittVector p 4 (ZMod p)) ^ (k + l)}).comap
        ((thetaFamilyZMod p).thetaTilde 4) := by
  refine (Ideal.mul_mono (ker_thetaTilde_le_comap p hk) (ker_thetaTilde_le_comap p hl)).trans
    ((Ideal.le_comap_mul _).trans ?_)
  rw [Ideal.span_singleton_mul_span_singleton, pow_add]

variable {k : Type u} [NormedField k] [IsUltrametricDist k] [IsNonarchimedeanField k]
  {A : Type u} [CommRing A] [TopologicalSpace A] [Algebra k A] (P : AffinoidAlgebra k A)
  (hP : P.IsTopologicallyFiniteType)

/-- `X` is terminal in `X_ét`: two maps `U → X` over `X` agree. -/
theorem etaleOver_hom_self_eq {U : P.EtaleOver} (f g : U ⟶ AffinoidAlgebra.EtaleOver.self P hP) :
    f = g :=
  AffinoidAlgebra.EtaleOver.Hom.ext (AlgHom.ext fun a =>
    ((AffinoidAlgebra.EtaleOver.Hom.toAlgHom f).commutes a).trans
      ((AffinoidAlgebra.EtaleOver.Hom.toAlgHom g).commutes a).symm)

/-- Every `U ∈ X_ét`, as a constant pro-object (`⸣lim⸣` over the point), is pro-étale over `X`.
Catalogue: nt-def-pro-tale-object. -/
theorem isProEtaleObject_of (U : P.EtaleOver) :
    P.IsProEtaleObject ((ProObject.of _).obj U) :=
  ⟨Discrete PUnit, inferInstance, inferInstance, (Functor.const _).obj U,
    { pt := (ProObject.of _).obj U, π := { app := fun _ => 𝟙 _ } },
    ⟨{ lift := fun s => s.π.app ⟨⟨⟩⟩
       fac := fun _ ⟨⟨⟩⟩ => Category.comp_id _
       uniq := fun _ m hm => (Category.comp_id m).symm.trans (hm ⟨⟨⟩⟩) }⟩,
    ⟨Iso.refl _⟩, fun _ _ _ => ⟨AlgHom.Finite.id _ _, fun x => ⟨x, by
      simp only [Functor.const_obj_map]
      rfl⟩⟩⟩

/-- Agreement with the upstream site: an object pro-étale over `X` (BMS's form, all transition
maps finite étale surjective) has a pro-étale map to `X` (Scholze's form), so it is an object of
`X_proét = AffinoidAlgebra.ProEtaleSite P hP`.
Catalogue: nt-def-pro-tale-object. -/
theorem exists_proEtaleMorphisms_of_isProEtaleObject {U : ProObject P.EtaleOver}
    (hU : P.IsProEtaleObject U) :
    ∃ g : U ⟶ (ProObject.of _).obj (AffinoidAlgebra.EtaleOver.self P hP),
      AffinoidAlgebra.proEtaleMorphisms P g := by
  obtain ⟨I, _, _, D, c, ⟨hc⟩, ⟨e⟩, htr⟩ := hU
  obtain ⟨i₀⟩ := IsCofiltered.nonempty (C := I)
  let q : D ⋙ ProObject.of _ ⟶
      (Functor.const I).obj ((ProObject.of _).obj (AffinoidAlgebra.EtaleOver.self P hP)) :=
    { app := fun i => (ProObject.of _).map (AffinoidAlgebra.EtaleOver.toSelf hP (D.obj i))
      naturality := fun i j t => by
        simp only [Functor.comp_map, Functor.const_obj_map, ← Functor.map_comp]
        congr 1
        exact etaleOver_hom_self_eq P hP _ _ }
  have key : ∀ {i j : I} (f : i ⟶ j), c.π.app i ≫ q.app i = c.π.app j ≫ q.app j := fun f => by
    rw [← c.w f, Category.assoc, q.naturality f, Functor.const_obj_map]
    exact congrArg (c.π.app _ ≫ ·) (Category.comp_id _).symm
  have hq : ∀ i, c.π.app i ≫ q.app i = c.π.app i₀ ≫ q.app i₀ := fun i =>
    (key (IsCofiltered.minToLeft i i₀)).symm.trans (key (IsCofiltered.minToRight i i₀))
  let π : (Functor.const I).obj U ⟶ D ⋙ ProObject.of _ :=
    { app := fun i => e.inv ≫ c.π.app i
      naturality := fun i j t => by
        simp only [Functor.const_obj_map, Category.assoc, Cone.w]
        exact Category.id_comp _ }
  refine ⟨e.inv ≫ c.π.app i₀ ≫ q.app i₀, ⟨{
    I := I
    D := D ⋙ ProObject.of _
    π := π
    isLimit := hc.ofIsoLimit (Cone.ext e fun j => (e.hom_inv_id_assoc _).symm)
    q := q
    etale := fun i => ⟨(Category.assoc e.inv (c.π.app i) (q.app i)).trans
        (congrArg (e.inv ≫ ·) (hq i)),
      ⟨D.obj i, _, AffinoidAlgebra.EtaleOver.toSelf hP (D.obj i), 𝟙 _, 𝟙 _, trivial,
        IsPullback.of_id_fst⟩⟩
    transition := ⟨i₀, fun i j t _ => ⟨⟨D.obj i, D.obj j, D.map t, 𝟙 _, 𝟙 _, (htr t).1,
      IsPullback.of_id_fst⟩, (htr t).2⟩⟩ }⟩⟩

/-- For `O = 𝔽_p` (`A_inf = ℤ_p`, `W_r(O){1} = p^r ℤ_p / p^{2r} ℤ_p`), the family
`(p^r mod (ker θ̃_r)²)_r` lies in `A_inf{1}`: the natural map sends `p^{r+1}` to `p · p^r`.
Catalogue: nt-con-tate-twist-2. -/
theorem pPowFamily_mem_tateTwist (p : ℕ) [Fact p.Prime] :
    pPowFamily p ∈ (thetaFamilyZMod p).tateTwist := by
  show ∀ r, _
  intro r
  rw [pPowFamily, pPowFamily, Ideal.mapCotangent_toCotangent, ← LinearMap.map_smul]
  congr 1
  exact Subtype.ext (pow_succ' _ r)

/-- `A_inf{1}` is not the undivided inverse limit `lim_r W_r(O){1}`: for `O = 𝔽_p` some element
of `A_inf{1}` is not compatible under the natural map `W_2(O){1} → W_1(O){1}` itself.
Catalogue: nt-con-tate-twist-2. -/
theorem exists_mem_tateTwist_mapCotangent_ne (p : ℕ) [Fact p.Prime] :
    ∃ x ∈ (thetaFamilyZMod p).tateTwist,
      Ideal.mapCotangent _ _ (AlgHom.id _ _) (ker_succ_le (thetaFamilyZMod p) 1) (x (1 + 1)) ≠
        x 1 :=
  ⟨pPowFamily p, pPowFamily_mem_tateTwist p, mapCotangent_pPowFamily_ne p⟩

/-- Outside the source's hypotheses `A_inf{1}` carries no Frobenius: for `O = 𝔽_p` (`ξ̃ = φ(ξ) = p`,
`A_inf{1}` not of rank one) there is no `ξ̃φ` on `A_inf{1}`. The element `x = (0, p, 0, 0, …)` of
`A_inf{1}` would need representatives `b ≡ p²` mod `p³` of `(ξ̃φ x)_2` with `p·b ∈ p⁴ℤ_p`.
Catalogue: nt-con-tate-twist-2. -/
theorem isEmpty_tateTwistFrobenius (p : ℕ) [hp : Fact p.Prime] :
    IsEmpty ((thetaFamilyZMod p).TateTwistFrobenius (p : Ainf (ZMod p) p)) := by
  refine ⟨fun F => ?_⟩
  set T := thetaFamilyZMod p
  have hp1 : (p : Ainf (ZMod p) p) ∈ RingHom.ker (T.thetaTilde 1) := by
    simpa only [pow_one] using pow_mem_ker_thetaTilde p 1
  have hK0 : ∀ y, y ∈ RingHom.ker (T.thetaTilde 0) := fun y =>
    RingHom.mem_ker.2 (TruncatedWittVector.ext fun i => i.elim0)
  let x : ∀ r, (RingHom.ker (T.thetaTilde r)).Cotangent :=
    Pi.single 1 (Ideal.toCotangent _ ⟨_, hp1⟩)
  have hx : x ∈ T.tateTwist := by
    show ∀ r, _
    rintro (_ | _ | r)
    · simp only [x, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1),
        smul_zero, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero]
      rw [pow_two, ← mul_one (p : Ainf (ZMod p) p)]
      exact Ideal.mul_mem_mul (hK0 _) (hK0 1)
    · simp only [x, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 + 1 : ℕ) ≠ 1),
        map_zero, ← map_smul]
      rw [eq_comm, Ideal.toCotangent_eq_zero, Submodule.coe_smul, smul_eq_mul, pow_two]
      exact Ideal.mul_mem_mul hp1 hp1
    · simp only [x, Pi.single_eq_of_ne (by omega : r + 1 + 1 + 1 ≠ 1),
        Pi.single_eq_of_ne (by omega : r + 1 + 1 ≠ 1), map_zero, smul_zero]
  obtain ⟨b, hb⟩ := Ideal.toCotangent_surjective _ ((F.toLinearMap ⟨x, hx⟩).1 (1 + 1))
  obtain ⟨b', hb'⟩ := Ideal.toCotangent_surjective _ ((F.toLinearMap ⟨x, hx⟩).1 (1 + 1 + 1))
  have h1 := F.apply_succ ⟨x, hx⟩ 1 ⟨_, hp1⟩ b
    (by simp only [x, Pi.single_eq_same]) hb
  have h2 := F.apply_succ ⟨x, hx⟩ (1 + 1) 0 b'
    (by simp only [x, map_zero, Pi.single_eq_of_ne (by decide : (1 + 1 : ℕ) ≠ 1)]) hb'
  have h3 := (F.toLinearMap ⟨x, hx⟩).2 (1 + 1)
  rw [← hb', ← hb, Ideal.mapCotangent_toCotangent, ← map_smul, Ideal.toCotangent_eq,
    pow_two] at h3
  rw [witt_map_frobenius_zmod, RingHom.id_apply, Ideal.map_id] at h1 h2
  rw [ZeroMemClass.coe_zero, mul_zero, sub_zero] at h2
  have hle : RingHom.ker (T.thetaTilde (1 + 1 + 1)) ≤ RingHom.ker (T.thetaTilde (1 + 1)) :=
    fun y hy => ker_succ_le T (1 + 1) hy
  have hA := mul_ker_thetaTilde_le_comap p (k := 1 + 1) (l := 1) (by norm_num) (by norm_num) h1
  have hB := mul_ker_thetaTilde_le_comap p (k := 1 + 1) (l := 1 + 1) (by norm_num)
    (by norm_num) (Ideal.mul_mono_left hle h2)
  have hC := mul_ker_thetaTilde_le_comap p (k := 1 + 1) (l := 1 + 1) (by norm_num)
    (by norm_num) h3
  rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hA hB hC
  obtain ⟨s, hs⟩ := hA
  obtain ⟨s', hs'⟩ := hB
  obtain ⟨s'', hs''⟩ := hC
  rw [map_sub, map_mul, map_natCast] at hs
  rw [map_sub, Submodule.coe_smul, smul_eq_mul, map_mul, map_natCast] at hs''
  simp only [AlgHom.id_apply] at hs''
  have := TruncatedWittVector.charP_zmod p 4
  have h4 : (p : TruncatedWittVector p 4 (ZMod p)) ^ 4 = 0 := by
    rw [← Nat.cast_pow]
    exact CharP.cast_eq_zero _ _
  have h3' : (p : TruncatedWittVector p 4 (ZMod p)) ^ 3 ≠ 0 := by
    rw [← Nat.cast_pow, Ne, CharP.cast_eq_zero_iff _ (p ^ 4)]
    exact fun h => absurd ((Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 h) (by norm_num)
  exact h3' (by linear_combination (p : TruncatedWittVector p 4 (ZMod p)) * hs + hs'' - hs' -
    (s + s'' - s') * h4)

/-- Over `O = 𝔽_p` (`A_inf = ℤ_p`, `ker θ̃_1 = (p)`) no generator of `ker θ̃_1` carries a Frobenius:
`TateTwistFrobenius` is empty at every `ξ ∈ A_inf`. For `ker θ̃_1 = (ξ)`, the element
`x = (0, p, 0, 0, …)` of `A_inf{1}` forces `p²ξ ∈ p⁴ℤ_p`, so `ξ ∈ ker θ̃_2` and `p ∈ (ξ) ⊆ (p²)`.
Without the generator hypothesis `p · id` would be a Frobenius at `ξ = p²`.
Catalogue: nt-con-tate-twist-2. -/
theorem isEmpty_tateTwistFrobenius_forall (p : ℕ) [hp : Fact p.Prime] (ξ : Ainf (ZMod p) p) :
    IsEmpty ((thetaFamilyZMod p).TateTwistFrobenius ξ) := by
  refine ⟨fun F => ?_⟩
  set T := thetaFamilyZMod p
  have hp1 : (p : Ainf (ZMod p) p) ∈ RingHom.ker (T.thetaTilde 1) := by
    simpa only [pow_one] using pow_mem_ker_thetaTilde p 1
  have hK0 : ∀ y, y ∈ RingHom.ker (T.thetaTilde 0) := fun y =>
    RingHom.mem_ker.2 (TruncatedWittVector.ext fun i => i.elim0)
  let x : ∀ r, (RingHom.ker (T.thetaTilde r)).Cotangent :=
    Pi.single 1 (Ideal.toCotangent _ ⟨_, hp1⟩)
  have hx : x ∈ T.tateTwist := by
    show ∀ r, _
    rintro (_ | _ | r)
    · simp only [x, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1),
        smul_zero, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero]
      rw [pow_two, ← mul_one (p : Ainf (ZMod p) p)]
      exact Ideal.mul_mem_mul (hK0 _) (hK0 1)
    · simp only [x, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 + 1 : ℕ) ≠ 1),
        map_zero, ← map_smul]
      rw [eq_comm, Ideal.toCotangent_eq_zero, Submodule.coe_smul, smul_eq_mul, pow_two]
      exact Ideal.mul_mem_mul hp1 hp1
    · simp only [x, Pi.single_eq_of_ne (by omega : r + 1 + 1 + 1 ≠ 1),
        Pi.single_eq_of_ne (by omega : r + 1 + 1 ≠ 1), map_zero, smul_zero]
  obtain ⟨b, hb⟩ := Ideal.toCotangent_surjective _ ((F.toLinearMap ⟨x, hx⟩).1 (1 + 1))
  obtain ⟨b', hb'⟩ := Ideal.toCotangent_surjective _ ((F.toLinearMap ⟨x, hx⟩).1 (1 + 1 + 1))
  have h1 := F.apply_succ ⟨x, hx⟩ 1 ⟨_, hp1⟩ b
    (by simp only [x, Pi.single_eq_same]) hb
  have h2 := F.apply_succ ⟨x, hx⟩ (1 + 1) 0 b'
    (by simp only [x, map_zero, Pi.single_eq_of_ne (by decide : (1 + 1 : ℕ) ≠ 1)]) hb'
  have h3 := (F.toLinearMap ⟨x, hx⟩).2 (1 + 1)
  rw [← hb', ← hb, Ideal.mapCotangent_toCotangent, ← map_smul, Ideal.toCotangent_eq,
    pow_two] at h3
  rw [witt_map_frobenius_zmod, RingHom.id_apply, Ideal.map_id] at h1 h2
  rw [ZeroMemClass.coe_zero, mul_zero, sub_zero] at h2
  have hle : RingHom.ker (T.thetaTilde (1 + 1 + 1)) ≤ RingHom.ker (T.thetaTilde (1 + 1)) :=
    fun y hy => ker_succ_le T (1 + 1) hy
  have hA := mul_ker_thetaTilde_le_comap p (k := 1 + 1) (l := 1) (by norm_num) (by norm_num) h1
  have hB := mul_ker_thetaTilde_le_comap p (k := 1 + 1) (l := 1 + 1) (by norm_num)
    (by norm_num) (Ideal.mul_mono_left hle h2)
  have hC := mul_ker_thetaTilde_le_comap p (k := 1 + 1) (l := 1 + 1) (by norm_num)
    (by norm_num) h3
  rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hA hB hC
  obtain ⟨s, hs⟩ := hA
  obtain ⟨s', hs'⟩ := hB
  obtain ⟨s'', hs''⟩ := hC
  obtain ⟨m, hm⟩ := exists_natCast_eq p 4 (T.thetaTilde 4 ξ)
  rw [map_sub, map_mul, map_natCast, ← hm] at hs
  rw [map_sub, Submodule.coe_smul, smul_eq_mul, map_mul, map_natCast] at hs''
  simp only [AlgHom.id_apply] at hs''
  have := TruncatedWittVector.charP_zmod p 4
  have h4 : (p : TruncatedWittVector p 4 (ZMod p)) ^ 4 = 0 := by
    rw [← Nat.cast_pow]
    exact CharP.cast_eq_zero _ _
  have hkey : ((p ^ 2 * m : ℕ) : TruncatedWittVector p 4 (ZMod p)) = 0 := by
    push_cast
    linear_combination (p : TruncatedWittVector p 4 (ZMod p)) * hs + hs'' - hs' -
      (s + s'' - s') * h4
  rw [CharP.cast_eq_zero_iff _ (p ^ 4), show p ^ 4 = p ^ 2 * p ^ 2 by ring,
    Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos 2)] at hkey
  have := TruncatedWittVector.charP_zmod p 2
  have hξ2 : ξ ∈ RingHom.ker (T.thetaTilde 2) := by
    rw [RingHom.mem_ker, thetaTilde_eq_natCast_of_le T ξ m 2 4 (by norm_num) hm.symm]
    exact (CharP.cast_eq_zero_iff _ (p ^ 2) m).2 hkey
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (F.ker_thetaTilde_one ▸ hp1)
  have h2p : T.thetaTilde 2 (p : Ainf (ZMod p) p) = 0 := by
    rw [← hc, map_mul, RingHom.mem_ker.1 hξ2, mul_zero]
  rw [map_natCast, CharP.cast_eq_zero_iff _ (p ^ 2)] at h2p
  have := Nat.le_of_dvd hp.out.pos h2p
  nlinarith [hp.out.two_le]

section ZModSq

variable (p : ℕ) [hp : Fact p.Prime]

/-- `p` is not a unit in `ℤ/p²`. -/
instance factNotIsUnitZModSq : Fact ¬IsUnit (p : ZMod (p ^ 2)) := ⟨fun h => by
  have h1 : ((p : ZMod (p ^ 2)) * p) = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  obtain ⟨u, hu⟩ := h
  have h2 : (p : ZMod (p ^ 2)) = 0 := by
    have := congrArg (· * (↑u⁻¹ : ZMod (p ^ 2))) h1
    simpa [← hu, mul_assoc] using this
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd hp.out.pos h2
  have := Nat.pow_lt_pow_right hp.out.one_lt (show 1 < 2 by norm_num)
  rw [pow_one] at this
  omega⟩

/-- Two ring maps out of `ℤ_p` agree when `p` is nilpotent in the target. -/
theorem padicInt_ringHom_ext' {T : Type*} [CommRing T] (M : ℕ) (hM : (p : T) ^ M = 0)
    (f g : ℤ_[p] →+* T) : f = g := by
  have key : ∀ h : ℤ_[p] →+* T, ∀ x, h x = (x.appr M : T) := fun h x => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec M x)
    have hx : x = (x.appr M : ℤ_[p]) + c * (p : ℤ_[p]) ^ M := by rw [hc]; ring
    rw [congrArg h hx, map_add, map_mul, map_pow, map_natCast, map_natCast, hM, mul_zero,
      add_zero]
  exact RingHom.ext fun x => (key f x).trans (key g x).symm

/-- The ring map `ℤ_p → ℤ/p^M → T` when `p^M = 0` in `T`. -/
def padicIntToSq {T : Type*} [CommRing T] (M : ℕ) (hM : (p : T) ^ M = 0) : ℤ_[p] →+* T :=
  letI := ringChar.charP T
  (ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow]; exact hM)) T).comp (PadicInt.toZModPow M)

/-- A ring map `ℤ_p → T`, `T` of characteristic `p^k`, has kernel `(p^k)`. -/
theorem padicInt_hom_eq_zero_iff {T : Type*} [CommRing T] (k : ℕ) [CharP T (p ^ k)]
    (g : ℤ_[p] →+* T) (x : ℤ_[p]) : g x = 0 ↔ x ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
  have hk : (p : T) ^ k = 0 := by rw [← Nat.cast_pow, CharP.cast_eq_zero]
  rw [padicInt_ringHom_ext' p k hk g ((ZMod.castHom dvd_rfl T).comp (PadicInt.toZModPow k)),
    RingHom.comp_apply, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  exact ⟨fun h => ZMod.castHom_injective T (h.trans (map_zero _).symm),
    fun h => by rw [h, map_zero]⟩

/-- `ℤ/p → (ℤ/p²)/p`. -/
def iotaSq : ZMod p →+* ModP (ZMod (p ^ 2)) p := ZMod.castHom dvd_rfl _

/-- `(ℤ/p²)/p → ℤ/p`. -/
def modPToSq : ModP (ZMod (p ^ 2)) p →+* ZMod p :=
  Ideal.Quotient.lift _ (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp

/-- `iotaSq` is a section of `modPToSq`. -/
theorem iotaSq_modPToSq (z : ModP (ZMod (p ^ 2)) p) : iotaSq p (modPToSq p z) = z := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  have : (iotaSq p).comp (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) =
      Ideal.Quotient.mk _ := Subsingleton.elim _ _
  rw [modPToSq, Ideal.Quotient.lift_mk, ← RingHom.comp_apply, this]

/-- Frobenius is the identity on `(ℤ/p²)/p = 𝔽_p`. -/
theorem pow_p_modPSq (z : ModP (ZMod (p ^ 2)) p) : z ^ p = z := by
  rw [← iotaSq_modPToSq p z, ← map_pow, ZMod.pow_card]

/-- Every coordinate map `O♭ → O/p` is the zeroth one, for `O = ℤ/p²`. -/
theorem preTilt_coeff_eq_sq (r : ℕ) (y : PreTilt (ZMod (p ^ 2)) p) :
    PreTilt.coeff r y = PreTilt.coeff 0 y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [← ih, ← PreTilt.coeff_pow_p y r, pow_p_modPSq]

/-- The Frobenius of `O♭` is the identity, for `O = ℤ/p²`. -/
theorem frobenius_preTilt_sq :
    frobenius (PreTilt (ZMod (p ^ 2)) p) p = RingHom.id _ :=
  RingHom.ext fun x => Perfection.ext fun n => by
    change PreTilt.coeff n (x ^ p) = PreTilt.coeff n x
    rw [map_pow, pow_p_modPSq]

/-- `φ` is the identity of `A_inf(ℤ/p²)`. -/
theorem witt_map_frobenius_sq :
    WittVector.map (p := p) (frobenius (PreTilt (ZMod (p ^ 2)) p) p) = RingHom.id _ := by
  rw [frobenius_preTilt_sq, WittVector.map_id]

/-- `O♭ → 𝔽_p`, `x ↦ x⁽⁰⁾`, for `O = ℤ/p²`. -/
def preTiltToZMod : PreTilt (ZMod (p ^ 2)) p →+* ZMod p :=
  (modPToSq p).comp (PreTilt.coeff 0)

theorem preTiltToZMod_injective : Function.Injective (preTiltToZMod p) := fun a b h =>
  Perfection.ext fun n => by
    change PreTilt.coeff n a = PreTilt.coeff n b
    rw [preTilt_coeff_eq_sq p n a, preTilt_coeff_eq_sq p n b,
      ← iotaSq_modPToSq p (PreTilt.coeff 0 a),
      ← iotaSq_modPToSq p (PreTilt.coeff 0 b)]
    exact congrArg (iotaSq p) h

theorem preTiltToZMod_surjective : Function.Surjective (preTiltToZMod p) := fun z =>
  ⟨ZMod.castHom dvd_rfl _ z, RingHom.congr_fun
    (Subsingleton.elim ((preTiltToZMod p).comp (ZMod.castHom dvd_rfl _)) (RingHom.id _)) z⟩

/-- `A_inf(ℤ/p²) = W(𝔽_p) ≅ ℤ_p`. -/
def toPadicIntSq : Ainf (ZMod (p ^ 2)) p →+* ℤ_[p] :=
  (WittVector.equiv p : WittVector p (ZMod p) →+* ℤ_[p]).comp (WittVector.map (preTiltToZMod p))

theorem toPadicIntSq_injective : Function.Injective (toPadicIntSq p) :=
  (WittVector.equiv p).injective.comp (map_injective _ (preTiltToZMod_injective p))

theorem toPadicIntSq_surjective : Function.Surjective (toPadicIntSq p) :=
  (WittVector.equiv p).surjective.comp (map_surjective _ (preTiltToZMod_surjective p))

/-- `p^{2r} = 0` in `W_r(ℤ/p²)`, a ring of order `p^{2r}`. -/
theorem pow_eq_zero_truncSq (r : ℕ) :
    (p : TruncatedWittVector p r (ZMod (p ^ 2))) ^ (2 * r) = 0 := by
  have hcard : Fintype.card (TruncatedWittVector p r (ZMod (p ^ 2))) = p ^ (2 * r) := by
    rw [TruncatedWittVector.card, ZMod.card, ← pow_mul]
  have := card_nsmul_eq_zero (x := (1 : TruncatedWittVector p r (ZMod (p ^ 2))))
  rw [hcard, nsmul_one, Nat.cast_pow] at this
  exact this

/-- Reduction modulo `p`, `W_r(ℤ/p²) → W_r((ℤ/p²)/p)`. -/
def reduceSq (r : ℕ) :
    TruncatedWittVector p r (ZMod (p ^ 2)) →+* TruncatedWittVector p r (ModP (ZMod (p ^ 2)) p) :=
  RingHom.liftOfSurjective (WittVector.truncate r) (WittVector.truncate_surjective p r _)
    ⟨(WittVector.truncate r).comp (WittVector.map (Ideal.Quotient.mk _)), fun x hx => by
      rw [RingHom.mem_ker] at hx ⊢
      ext i
      rw [RingHom.comp_apply, coeff_truncate, map_coeff, ← coeff_truncate, hx]
      simp⟩

theorem reduceSq_coeff (r : ℕ) (z : TruncatedWittVector p r (ZMod (p ^ 2))) (i : Fin r) :
    (reduceSq p r z).coeff i = Ideal.Quotient.mk _ (z.coeff i) := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p r _ z
  rw [reduceSq, RingHom.liftOfSurjective_comp_apply, RingHom.comp_apply, coeff_truncate,
    map_coeff, coeff_truncate]

/-- The `θ̃`-family of `O = ℤ/p²`, `θ̃_r : A_inf(O) ≅ ℤ_p → ℤ/p^{2r} → W_r(O)` (the
ring maps out of `ℤ_p` are unique once `p` is nilpotent in the target). Not perfectoid. -/
def thetaFamilyZModSq : Ainf.ThetaFamily (ZMod (p ^ 2)) p where
  thetaTilde r := (padicIntToSq p (2 * r) (pow_eq_zero_truncSq p r)).comp (toPadicIntSq p)
  frobenius_comp r := by
    rw [← RingHom.comp_assoc]
    congr 1
    exact padicInt_ringHom_ext' p (2 * r) (pow_eq_zero_truncSq p r) _ _
  mk_coeff r x i := by
    rw [← reduceSq_coeff]
    have hM : (p : TruncatedWittVector p r (ModP (ZMod (p ^ 2)) p)) ^ (2 * r) = 0 := by
      rw [← map_natCast (reduceSq p r), ← map_pow, pow_eq_zero_truncSq, map_zero]
    have hx : (WittVector.truncate r).comp (WittVector.map (PreTilt.coeff r)) =
        ((WittVector.truncate r).comp ((WittVector.map (iotaSq p)).comp
          ((WittVector.equiv p).symm : ℤ_[p] →+* WittVector p (ZMod p)))).comp
          (toPadicIntSq p) := by
      refine RingHom.ext fun y => ?_
      simp only [toPadicIntSq, RingHom.comp_apply]
      erw [RingEquiv.symm_apply_apply]
      congr 1
      ext n
      simp only [map_coeff, preTiltToZMod, RingHom.comp_apply, iotaSq_modPToSq,
        preTilt_coeff_eq_sq]
    have h := congrArg (fun f => f x) (congrArg (·.comp (toPadicIntSq p))
      (padicInt_ringHom_ext' p (2 * r) hM
        ((reduceSq p r).comp (padicIntToSq p (2 * r) (pow_eq_zero_truncSq p r)))
        ((WittVector.truncate r).comp ((WittVector.map (iotaSq p)).comp
          ((WittVector.equiv p).symm : ℤ_[p] →+* WittVector p (ZMod p))))))
    simp only [← hx] at h
    rw [← RingHom.comp_apply (reduceSq p r), ← RingHom.comp_assoc]
    rw [h, RingHom.comp_apply, coeff_truncate, map_coeff]

/-- If the coordinates `x_0, …, x_n` of `x ∈ W(ℤ)` are divisible by `p²`, then
`p^{n+2}` divides the ghost component `w_n(x) = Σ p^i x_i^{p^{n-i}}`. -/
theorem pow_dvd_ghostComponent_of_sq_dvd {x : WittVector p ℤ} {n : ℕ}
    (hx : ∀ i ≤ n, (p : ℤ) ^ 2 ∣ x.coeff i) : (p : ℤ) ^ (n + 2) ∣ ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, wittPolynomial, MvPolynomial.aeval_sum]
  apply Finset.dvd_sum
  intro i hi
  simp only [Finset.mem_range] at hi
  have : (MvPolynomial.aeval x.coeff) ((MvPolynomial.monomial (R := ℤ)
      (Finsupp.single i (p ^ (n - i)))) (p ^ i)) =
      ((p : ℤ) ^ i) * (x.coeff i) ^ (p ^ (n - i)) := by
    simp [MvPolynomial.aeval_monomial, map_pow]
  rw [this]
  have hk : n - i + 1 ≤ p ^ (n - i) := ((n - i).lt_two_pow_self).succ_le.trans
    (Nat.pow_le_pow_left (Nat.Prime.two_le Fact.out) _)
  refine (pow_dvd_pow _ (show n + 2 ≤ i + 2 * p ^ (n - i) by omega)).trans ?_
  rw [pow_add, pow_mul]
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (hx i (Nat.le_of_lt_succ hi)) _)

/-- The ghost component `w_n` modulo `p^{n+2}` on `W(ℤ/p²)`. -/
def ghostModSq (n : ℕ) : WittVector p (ZMod (p ^ 2)) →+* ZMod (p ^ (n + 2)) :=
  RingHom.liftOfSurjective (WittVector.map (Int.castRingHom (ZMod (p ^ 2))))
    (map_surjective _ ZMod.intCast_surjective)
    ⟨(Int.castRingHom _).comp (ghostComponent n), fun x hx => by
      rw [RingHom.mem_ker] at hx ⊢
      rw [RingHom.comp_apply, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      refine pow_dvd_ghostComponent_of_sq_dvd p fun i _ => ?_
      have := congrArg (WittVector.coeff · i) hx
      simp only [map_coeff, eq_intCast, zero_coeff] at this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this⟩

/-- `w_n` modulo `p^{n+2}` only sees the coordinates `0, …, n`. -/
theorem ghostModSq_eq_zero {n : ℕ} (z : WittVector p (ZMod (p ^ 2)))
    (hz : ∀ i ≤ n, z.coeff i = 0) : ghostModSq p n z = 0 := by
  obtain ⟨x, rfl⟩ := map_surjective (Int.castRingHom (ZMod (p ^ 2))) ZMod.intCast_surjective z
  rw [ghostModSq, RingHom.liftOfSurjective_comp_apply]
  show ((ghostComponent n x : ℤ) : ZMod (p ^ (n + 2))) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  refine pow_dvd_ghostComponent_of_sq_dvd p fun i hi => ?_
  have := hz i hi
  simp only [map_coeff, eq_intCast] at this
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

/-- `m = 0` in `W_{r+1}(ℤ/p²)` forces `p^{r+2} ∣ m`. -/
theorem dvd_of_natCast_truncSq_eq_zero (r m : ℕ)
    (h : (m : TruncatedWittVector p (r + 1) (ZMod (p ^ 2))) = 0) : p ^ (r + 2) ∣ m := by
  rw [← map_natCast (WittVector.truncate (p := p) (R := ZMod (p ^ 2)) (r + 1))] at h
  have hz := (mem_ker_truncate (r + 1) _).1 (RingHom.mem_ker.2 h)
  have := ghostModSq_eq_zero p (n := r) _ fun i hi => hz i (Nat.lt_succ_of_le hi)
  rwa [map_natCast, ZMod.natCast_eq_zero_iff] at this

/-- `V` commutes with multiplication by a natural number. -/
theorem iterate_verschiebung_nsmul {R : Type*} [CommRing R] (k m : ℕ) (w : WittVector p R) :
    (verschiebung (p := p) (R := R))^[k] (m • w) = m • (verschiebung (p := p) (R := R))^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_nsmul]

/-- The coordinates `0, …, r` of `p^{r+2} ∈ W(ℤ/p²)` vanish (induction on `r`: if the
first `r` coordinates of `z` vanish, `z = V^r w` and `pz = V^r(pw)` has `r`-th coordinate `p z_r`,
which is `0` because `z_r ≡ 0 mod p`, as `p^{r+2} = 0` in `W_{r+1}(𝔽_p) = ℤ/p^{r+1}`). -/
theorem coeff_pow_sq_eq_zero (r : ℕ) :
    ∀ i < r + 1, ((p : WittVector p (ZMod (p ^ 2))) ^ (r + 2)).coeff i = 0 := by
  induction r with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [← WittVector.constantCoeff_apply]
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  | succ r ih =>
    set z := (p : WittVector p (ZMod (p ^ 2))) ^ (r + 2)
    have hz := eq_iterate_verschiebung ih
    have hpz : (p : WittVector p (ZMod (p ^ 2))) ^ (r + 1 + 2) =
        (verschiebung)^[r + 1] (p • z.shift (r + 1)) := by
      rw [iterate_verschiebung_nsmul, ← hz, nsmul_eq_mul, pow_succ' _ (r + 2)]
    have hred : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (z.coeff (r + 1)) = 0 := by
      have hc : (WittVector.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) z).coeff
          (r + 1) = 0 := by
        have := TruncatedWittVector.charP_zmod p (r + 2)
        have h0 : WittVector.truncate (r + 2)
            (WittVector.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) z) = 0 := by
          rw [map_pow, map_natCast, map_pow, map_natCast, ← Nat.cast_pow, CharP.cast_eq_zero]
        have := congrArg (TruncatedWittVector.coeff ⟨r + 1, by omega⟩) h0
        rwa [coeff_truncate, TruncatedWittVector.coeff_zero] at this
      rwa [map_coeff] at hc
    have hpc : (p : ZMod (p ^ 2)) * z.coeff (r + 1) = 0 := by
      rw [← ZMod.natCast_zmod_val (z.coeff (r + 1))] at hred ⊢
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at hred
      obtain ⟨k, hk⟩ := hred
      rw [hk, ← Nat.cast_mul, ← mul_assoc, ← sq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    intro i hi
    rw [hpz]
    rcases Nat.lt_or_ge i (r + 1) with h | h
    · exact iterate_verschiebung_coeff_eq_zero _ h
    · obtain rfl : i = r + 1 := by omega
      have h1 := iterate_verschiebung_coeff (p := p) (p • z.shift (r + 1)) (r + 1) 0
      rw [zero_add] at h1
      rw [h1]
      rw [← WittVector.constantCoeff_apply]
      rw [map_nsmul, nsmul_eq_mul]
      change (p : ZMod (p ^ 2)) * (z.shift (r + 1)).coeff 0 = 0
      rw [WittVector.shift_coeff, add_zero]
      exact hpc

/-- `W_{r+1}(ℤ/p²)` has characteristic `p^{r+2}`. -/
instance charP_truncSq (r : ℕ) :
    CharP (TruncatedWittVector p (r + 1) (ZMod (p ^ 2))) (p ^ (r + 2)) :=
  ⟨fun m => ⟨dvd_of_natCast_truncSq_eq_zero p r m, fun ⟨k, hk⟩ => by
    have h0 : ((p ^ (r + 2) : ℕ) : TruncatedWittVector p (r + 1) (ZMod (p ^ 2))) = 0 := by
      rw [← map_natCast (WittVector.truncate (p := p) (R := ZMod (p ^ 2)) (r + 1)), Nat.cast_pow]
      ext i
      rw [coeff_truncate, TruncatedWittVector.coeff_zero]
      exact coeff_pow_sq_eq_zero p r i i.2
    rw [hk, Nat.cast_mul, h0, zero_mul]⟩⟩

/-- `ker θ̃_0 = A_inf` (`W_0(O) = 0`). -/
theorem mem_ker_thetaTildeSq_zero (y : Ainf (ZMod (p ^ 2)) p) :
    y ∈ RingHom.ker ((thetaFamilyZModSq p).thetaTilde 0) :=
  RingHom.mem_ker.2 (TruncatedWittVector.ext fun i => i.elim0)

/-- `ker θ̃_{r+1} = (p^{r+2})` for `O = ℤ/p²` (`A_inf(O) ≅ ℤ_p`). -/
theorem mem_ker_thetaTildeSq_succ (r : ℕ) (y : Ainf (ZMod (p ^ 2)) p) :
    y ∈ RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1)) ↔
      toPadicIntSq p y ∈ Ideal.span {(p : ℤ_[p]) ^ (r + 2)} := by
  rw [RingHom.mem_ker]
  exact padicInt_hom_eq_zero_iff p (T := TruncatedWittVector p (r + 1) (ZMod (p ^ 2))) (r + 2)
    (padicIntToSq p (2 * (r + 1)) (pow_eq_zero_truncSq p (r + 1))) (toPadicIntSq p y)

/-- `p · ker θ̃_{r+1} ⊆ ker θ̃_{r+2}` for `O = ℤ/p²`. -/
theorem mul_mem_ker_thetaTildeSq (r : ℕ) {y : Ainf (ZMod (p ^ 2)) p}
    (hy : y ∈ RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1))) :
    (p : Ainf (ZMod (p ^ 2)) p) * y ∈
      RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1 + 1)) := by
  rw [mem_ker_thetaTildeSq_succ] at hy ⊢
  rw [Ideal.mem_span_singleton] at hy ⊢
  rw [map_mul, map_natCast, pow_succ' _ (r + 2)]
  exact mul_dvd_mul_left _ hy

/-- `ξ̃ · ker θ̃_{r+1} ⊆ ker θ̃_{r+2}` and `ξ̃ · (ker θ̃_{r+1})² ⊆ (ker θ̃_{r+2})²`,
`ξ̃ = p²`. -/
theorem sq_mul_mem_ker_thetaTildeSq (r : ℕ) {y : Ainf (ZMod (p ^ 2)) p}
    (hy : y ∈ RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1))) :
    (p : Ainf (ZMod (p ^ 2)) p) ^ 2 * y ∈
      RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1 + 1)) := by
  rw [show (p : Ainf (ZMod (p ^ 2)) p) ^ 2 * y = p * (p * y) by ring]
  exact Ideal.mul_mem_left _ _ (mul_mem_ker_thetaTildeSq p r hy)

theorem sq_mul_mem_ker_thetaTildeSq_sq (r : ℕ) {y : Ainf (ZMod (p ^ 2)) p}
    (hy : y ∈ RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1)) ^ 2) :
    (p : Ainf (ZMod (p ^ 2)) p) ^ 2 * y ∈
      RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1 + 1)) ^ 2 := by
  rw [sq (RingHom.ker _)] at hy ⊢
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [show (p : Ainf (ZMod (p ^ 2)) p) ^ 2 * (a * b) = (p * a) * (p * b) by ring]
    exact Ideal.mul_mem_mul (mul_mem_ker_thetaTildeSq p r ha) (mul_mem_ker_thetaTildeSq p r hb)
  · rw [mul_add]
    exact add_mem ha hb

/-- `ker θ̃_1 = (p²)` for `O = ℤ/p²`. -/
theorem ker_thetaTildeSq_one :
    RingHom.ker ((thetaFamilyZModSq p).thetaTilde 1) =
      Ideal.span {(p : Ainf (ZMod (p ^ 2)) p) ^ 2} := by
  ext y
  rw [mem_ker_thetaTildeSq_succ p 0, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c', rfl⟩ := toPadicIntSq_surjective p c
    refine ⟨c', toPadicIntSq_injective p ?_⟩
    rw [hc, map_mul, map_pow, map_natCast]
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_pow, map_natCast]
    exact dvd_mul_right _ _

/-- Multiplication by `ξ̃ = p²`, `ker θ̃_{r+1} → ker θ̃_{r+2}`, for `O = ℤ/p²`. -/
def mulXiKer (r : ℕ) :
    RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1)) →ₗ[Ainf (ZMod (p ^ 2)) p]
      RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1 + 1)) where
  toFun a := ⟨(p : Ainf (ZMod (p ^ 2)) p) ^ 2 * a, sq_mul_mem_ker_thetaTildeSq p r a.2⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_left_comm _ _ _)

theorem mulXiKer_le (r : ℕ) :
    (RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1)) •
        (⊤ : Submodule (Ainf (ZMod (p ^ 2)) p)
          (RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1))))) ≤
      LinearMap.ker ((Ideal.toCotangent _).comp (mulXiKer p r)) := fun a ha => by
  have h0 : Ideal.toCotangent _ a = 0 := (Submodule.Quotient.mk_eq_zero _).2 ha
  rw [Ideal.toCotangent_eq_zero] at h0
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Ideal.toCotangent_eq_zero]
  exact sq_mul_mem_ker_thetaTildeSq_sq p r h0

/-- Multiplication by `ξ̃ = p²`, `W_{r+1}(O){1} → W_{r+2}(O){1}`, for `O = ℤ/p²`. -/
def mulXiCotangent (r : ℕ) :
    (RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1))).Cotangent →ₗ[Ainf (ZMod (p ^ 2)) p]
      (RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1 + 1))).Cotangent :=
  Submodule.liftQ _ ((Ideal.toCotangent _).comp (mulXiKer p r)) (mulXiKer_le p r)

theorem mulXiCotangent_toCotangent (r : ℕ)
    (a : RingHom.ker ((thetaFamilyZModSq p).thetaTilde (r + 1))) :
    mulXiCotangent p r (Ideal.toCotangent _ a) = Ideal.toCotangent _ (mulXiKer p r a) :=
  rfl

/-- `W_0(O){1} = 0`. -/
theorem cotangent_zero_eq (c d : (RingHom.ker ((thetaFamilyZModSq p).thetaTilde 0)).Cotangent) :
    c = d := by
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ c
  obtain ⟨b, rfl⟩ := Ideal.toCotangent_surjective _ d
  rw [Ideal.toCotangent_eq, sq (RingHom.ker _)]
  have := Ideal.mul_mem_mul (mem_ker_thetaTildeSq_zero p ((a : Ainf (ZMod (p ^ 2)) p) - b))
    (mem_ker_thetaTildeSq_zero p 1)
  rwa [mul_one] at this

/-- The components of `ξ̃φ` on `∏_r W_r(O){1}`: `0` in degrees `0, 1` and
`x_{r+1} ↦ ξ̃ x_{r+1}` into degree `r + 2` (`φ = id` on `A_inf(ℤ/p²) = ℤ_p`). -/
def xiPhiComponent :
    ∀ r : ℕ, (∀ s : ℕ, (RingHom.ker ((thetaFamilyZModSq p).thetaTilde s)).Cotangent)
    →ₗ[Ainf (ZMod (p ^ 2)) p] (RingHom.ker ((thetaFamilyZModSq p).thetaTilde r)).Cotangent
  | 0 => 0
  | 1 => 0
  | r + 2 => (mulXiCotangent p r).comp (LinearMap.proj (r + 1))

/-- `ξ̃φ` on `∏_r W_r(O){1}`. -/
def xiPhi : (∀ s : ℕ, (RingHom.ker ((thetaFamilyZModSq p).thetaTilde s)).Cotangent)
    →ₗ[Ainf (ZMod (p ^ 2)) p]
      (∀ s : ℕ, (RingHom.ker ((thetaFamilyZModSq p).thetaTilde s)).Cotangent) :=
  LinearMap.pi (xiPhiComponent p)

/-- `ξ̃φ` preserves `A_inf{1}`. -/
theorem xiPhi_mem_tateTwist
    {x : ∀ s : ℕ, (RingHom.ker ((thetaFamilyZModSq p).thetaTilde s)).Cotangent}
    (hx : x ∈ (thetaFamilyZModSq p).tateTwist) :
    xiPhi p x ∈ (thetaFamilyZModSq p).tateTwist := by
  show ∀ r, _
  rintro (_ | _ | s)
  ·
    exact cotangent_zero_eq p _ _
  ·
    obtain ⟨a, ha⟩ := Ideal.toCotangent_surjective _ (x (0 + 1))
    show Ideal.mapCotangent _ _ _ _ (mulXiCotangent p 0 (x (0 + 1))) =
      (p : Ainf (ZMod (p ^ 2)) p) • 0
    rw [smul_zero, ← ha, mulXiCotangent_toCotangent, Ideal.mapCotangent_toCotangent,
      Ideal.toCotangent_eq_zero]
    have hξ : (p : Ainf (ZMod (p ^ 2)) p) ^ 2 ∈
        RingHom.ker ((thetaFamilyZModSq p).thetaTilde (0 + 1)) := by
      rw [ker_thetaTildeSq_one]
      exact Ideal.mem_span_singleton_self _
    rw [sq (RingHom.ker _)]
    exact Ideal.mul_mem_mul hξ a.2
  ·
    obtain ⟨a, ha⟩ := Ideal.toCotangent_surjective _ (x (s + 1 + 1))
    obtain ⟨b, hb⟩ := Ideal.toCotangent_surjective _ (x (s + 1))
    have h := hx (s + 1)
    rw [← ha, ← hb, Ideal.mapCotangent_toCotangent, ← map_smul, Ideal.toCotangent_eq] at h
    show Ideal.mapCotangent _ _ _ _ (mulXiCotangent p (s + 1) (x (s + 1 + 1))) =
      (p : Ainf (ZMod (p ^ 2)) p) • mulXiCotangent p s (x (s + 1))
    rw [← ha, ← hb, mulXiCotangent_toCotangent, mulXiCotangent_toCotangent,
      Ideal.mapCotangent_toCotangent, ← map_smul, Ideal.toCotangent_eq]
    simp only [AlgHom.id_apply, SetLike.val_smul, smul_eq_mul, mulXiKer, LinearMap.coe_mk,
      AddHom.coe_mk] at h ⊢
    rw [show (p : Ainf (ZMod (p ^ 2)) p) ^ 2 * a - p * (p ^ 2 * b) =
      p ^ 2 * (a - p * b) by ring]
    exact sq_mul_mem_ker_thetaTildeSq_sq p s h

/-- An off-source Frobenius `ξ̃φ` on the Tate twist `A_inf{1}` of `O = ℤ/p²`
(`A_inf(O) = W(𝔽_p) ≅ ℤ_p`, `φ = id`, `ker θ̃_r = (p^{r+1})` for `r ≥ 1`, `ξ̃ = p²` the generator
of `ker θ̃_1 = (p²)`): `x_{r+1} ↦ ξ̃ x_{r+1} ∈ W_{r+2}(O){1}`, and `0` in degrees `0, 1`. The fields
are jointly satisfiable at a generator of `ker θ̃_1`; `ℤ/p²` is not perfectoid and its `A_inf{1}`
is not free of rank one, so this is not the source's object (`O = O_C`). -/
def tateTwistFrobeniusZModSq :
    (thetaFamilyZModSq p).TateTwistFrobenius ((p : Ainf (ZMod (p ^ 2)) p) ^ 2) where
  toLinearMap :=
    { toFun := fun x => ⟨xiPhi p x.1, xiPhi_mem_tateTwist p x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by
        rw [witt_map_frobenius_sq, RingHom.id_apply]
        exact map_smul _ _ _) }
  apply_succ x r a b ha hb := by
    rw [witt_map_frobenius_sq, RingHom.id_apply, Ideal.map_id]
    rcases r with _ | s
    ·
      have hξ : (p : Ainf (ZMod (p ^ 2)) p) ^ 2 ∈
          RingHom.ker ((thetaFamilyZModSq p).thetaTilde (0 + 1)) := by
        rw [ker_thetaTildeSq_one]
        exact Ideal.mem_span_singleton_self _
      have := Ideal.mul_mem_mul (sub_mem b.2 (Ideal.mul_mem_right (a : Ainf (ZMod (p ^ 2)) p) _ hξ))
        (mem_ker_thetaTildeSq_zero p 1)
      rwa [mul_one] at this
    ·
      change Ideal.toCotangent _ b = mulXiCotangent p s (x.1 (s + 1)) at hb
      rw [← ha, mulXiCotangent_toCotangent, Ideal.toCotangent_eq, sq (RingHom.ker _)] at hb
      exact Ideal.mul_mono_right (fun y hy => ker_succ_le (thetaFamilyZModSq p) (s + 1) hy) hb
  ker_thetaTilde_one := ker_thetaTildeSq_one p

end ZModSq

/-- The instance at `p = 2`: `O = ℤ/4`, `A_inf(O) = ℤ_2`, `ξ̃ = 4`, `ξ̃φ : x_{r+1} ↦ 4 x_{r+1}`.
Off-source (`ℤ/4` is not perfectoid; `A_inf{1}` is not free of rank one): a degenerate witness,
not the source's `O = O_C`.
Catalogue: nt-con-tate-twist-2. -/
def tateTwistFrobeniusZModFour :
    (thetaFamilyZModSq 2).TateTwistFrobenius ((2 : Ainf (ZMod (2 ^ 2)) 2) ^ 2) := by
  exact_mod_cast tateTwistFrobeniusZModSq 2

section Twist

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  (T : Ainf.ThetaFamily O p) (M : Type*) [AddCommGroup M] [Module (Ainf O p) M]

/-- `M{0} = M`: `m ⊗ (1 ⊗ 1) ↦ m` (both tensor powers are empty at `n = 0`).
Catalogue: nt-not-twist-notation-m-n-for-ainf-modules. -/
theorem tateTwistTensor_zero :
    ∃ e : T.tateTwistTensor M 0 ≃ₗ[Ainf O p] M,
      ∀ m : M, e (m ⊗ₜ (PiTensorProduct.tprod (Ainf O p) (fun i : Fin 0 => i.elim0) ⊗ₜ
          PiTensorProduct.tprod (Ainf O p) (fun i : Fin 0 => i.elim0))) = m := by
  let e : M ⊗[Ainf O p] (⨂[Ainf O p]^0 T.tateTwist ⊗[Ainf O p]
      ⨂[Ainf O p]^0 (Module.Dual (Ainf O p) T.tateTwist)) ≃ₗ[Ainf O p] M :=
    TensorProduct.congr (LinearEquiv.refl _ M)
      (TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0))
        (PiTensorProduct.isEmptyEquiv (Fin 0)) ≪≫ₗ TensorProduct.lid _ _) ≪≫ₗ
      TensorProduct.rid _ _
  have he : ∀ m : M, e (m ⊗ₜ (PiTensorProduct.tprod (Ainf O p) (fun i : Fin 0 => i.elim0) ⊗ₜ
      PiTensorProduct.tprod (Ainf O p) (fun i : Fin 0 => i.elim0))) = m := fun m => by
    simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.lid_tmul, one_smul,
      TensorProduct.rid_tmul]
  exact ⟨e, he⟩

/-- `M{1} = M ⊗ A_inf{1}`: `m ⊗ (x ⊗ 1) ↦ m ⊗ x` (the positive twist uses `A_inf{1}`, not its
dual).
Catalogue: nt-not-twist-notation-m-n-for-ainf-modules. -/
theorem tateTwistTensor_one :
    ∃ e : T.tateTwistTensor M 1 ≃ₗ[Ainf O p] M ⊗[Ainf O p] T.tateTwist,
      ∀ (m : M) (x : T.tateTwist),
        e (m ⊗ₜ (PiTensorProduct.tprod (Ainf O p) (fun _ : Fin 1 => x) ⊗ₜ
          PiTensorProduct.tprod (Ainf O p) (fun i : Fin 0 => i.elim0))) = m ⊗ₜ x := by
  let e : M ⊗[Ainf O p] (⨂[Ainf O p]^1 T.tateTwist ⊗[Ainf O p]
      ⨂[Ainf O p]^0 (Module.Dual (Ainf O p) T.tateTwist)) ≃ₗ[Ainf O p]
      M ⊗[Ainf O p] T.tateTwist :=
    TensorProduct.congr (LinearEquiv.refl _ M)
      (TensorProduct.congr (PiTensorProduct.subsingletonEquiv 0)
        (PiTensorProduct.isEmptyEquiv (Fin 0)) ≪≫ₗ TensorProduct.rid _ _)
  have he : ∀ (m : M) (x : T.tateTwist),
      e (m ⊗ₜ (PiTensorProduct.tprod (Ainf O p) (fun _ : Fin 1 => x) ⊗ₜ
        PiTensorProduct.tprod (Ainf O p) (fun i : Fin 0 => i.elim0))) = m ⊗ₜ x := fun m x => by
    simp only [e, TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.trans_apply,
      PiTensorProduct.subsingletonEquiv_apply_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod,
      TensorProduct.rid_tmul, one_smul]
  exact ⟨e, he⟩

/-- `M{-1} = M ⊗ A_inf{1}^∨`: `m ⊗ (1 ⊗ f) ↦ m ⊗ f` (negative twists use the dual); `-1` is
written `Int.negSucc 0`.
Catalogue: nt-not-twist-notation-m-n-for-ainf-modules. -/
theorem tateTwistTensor_neg_one :
    ∃ e : T.tateTwistTensor M (Int.negSucc 0) ≃ₗ[Ainf O p]
        M ⊗[Ainf O p] Module.Dual (Ainf O p) T.tateTwist,
      ∀ (m : M) (f : Module.Dual (Ainf O p) T.tateTwist),
        e (m ⊗ₜ (PiTensorProduct.tprod (Ainf O p) (fun i : Fin 0 => i.elim0) ⊗ₜ
          PiTensorProduct.tprod (Ainf O p) (fun _ : Fin 1 => f))) = m ⊗ₜ f := by
  let e : M ⊗[Ainf O p] (⨂[Ainf O p]^0 T.tateTwist ⊗[Ainf O p]
      ⨂[Ainf O p]^1 (Module.Dual (Ainf O p) T.tateTwist)) ≃ₗ[Ainf O p]
      M ⊗[Ainf O p] Module.Dual (Ainf O p) T.tateTwist :=
    TensorProduct.congr (LinearEquiv.refl _ M)
      (TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0))
        (PiTensorProduct.subsingletonEquiv 0) ≪≫ₗ TensorProduct.lid _ _)
  have he : ∀ (m : M) (f : Module.Dual (Ainf O p) T.tateTwist),
      e (m ⊗ₜ (PiTensorProduct.tprod (Ainf O p) (fun i : Fin 0 => i.elim0) ⊗ₜ
        PiTensorProduct.tprod (Ainf O p) (fun _ : Fin 1 => f))) = m ⊗ₜ f := fun m f => by
    simp only [e, TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.trans_apply,
      PiTensorProduct.subsingletonEquiv_apply_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod,
      TensorProduct.lid_tmul, one_smul]
  exact ⟨e, he⟩

end Twist

end AInfProEtaleSanity
