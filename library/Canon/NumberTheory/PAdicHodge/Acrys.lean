import Canon.RingTheory.Perfectoid.SmallAlgebra
import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.PDThickening
import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.Acris
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.Spaces

universe u v w w'

open Ideal WittVector CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

/-- The image in `B` of the `q`-adic completion of a subalgebra `T ⊆ B` (for `B` `q`-adically
complete): the `b ∈ B` that are `q`-adic limits in `B` of sequences `t n ∈ T` Cauchy for the
`q`-adic topology of `T` itself, `t (n + 1) - t n ∈ qⁿ T` and `b - t n ∈ qⁿ B` (it contains `T`, and
lies in, but in general is smaller than, the `q`-adic closure of `T`).
See more: bms-integral-padic-hodge, Lemma 12.8, unnumbered within statement.
Catalogue: nt-def-the-subalgebras-acrys-m. -/
def Subalgebra.adicCompletionRange {R : Type u} {B : Type v} [CommRing R] [CommRing B]
    [Algebra R B] (T : Subalgebra R B) (q : ℕ) : Subalgebra R B where
  carrier := {a | ∃ t : ℕ → B, (∀ n, t n ∈ T) ∧
    (∀ n, ∃ c ∈ T, t (n + 1) - t n = (q : B) ^ n * c) ∧ ∀ n, a - t n ∈ span {(q : B) ^ n}}
  mul_mem' := by
    rintro a a' ⟨b, hbm, hb, hab⟩ ⟨c, hcm, hc, hac⟩
    refine ⟨fun n => b n * c n, fun n => mul_mem (hbm n) (hcm n), fun n => ?_,
      fun n => Ideal.mul_sub_mul_mem _ (hab n) (hac n)⟩
    obtain ⟨d, hdm, hd⟩ := hb n
    obtain ⟨e, hem, he⟩ := hc n
    exact ⟨b (n + 1) * e + d * c n, add_mem (mul_mem (hbm _) hem) (mul_mem hdm (hcm _)),
      by linear_combination b (n + 1) * he + c n * hd⟩
  add_mem' := by
    rintro a a' ⟨b, hbm, hb, hab⟩ ⟨c, hcm, hc, hac⟩
    refine ⟨fun n => b n + c n, fun n => add_mem (hbm n) (hcm n), fun n => ?_, fun n => ?_⟩
    · obtain ⟨d, hdm, hd⟩ := hb n
      obtain ⟨e, hem, he⟩ := hc n
      exact ⟨d + e, add_mem hdm hem, by linear_combination hd + he⟩
    · rw [add_sub_add_comm]
      exact add_mem (hab n) (hac n)
  algebraMap_mem' r := ⟨fun _ => algebraMap R B r, fun _ => T.algebraMap_mem r,
    fun _ => ⟨0, zero_mem _, by rw [sub_self, mul_zero]⟩,
    fun _ => by rw [sub_self]; exact zero_mem _⟩

section ACrys
variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

/-- The `A_crys`-algebra `A_crys(R) = A(R) ⊗̂_{A_inf} A_crys`: the `p`-adic completion of the base
change of `A_crys` along the `A_inf`-algebra `A = A(R)` (the framed lift of `R`, `A(R)/ξ = R`).
See more: bms-integral-padic-hodge, §12.1, unnumbered, prose.
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
def RelativeACris.Witt.BaseChange (A : Type v) [CommRing A]
    [Algebra (WittVector p (PreTilt O p)) A] : Type (max u v) :=
  AdicCompletion (span {(p : A ⊗[WittVector p (PreTilt O p)] RelativeACris.Witt O p)})
    (A ⊗[WittVector p (PreTilt O p)] RelativeACris.Witt O p)

namespace RelativeACris.Witt.BaseChange
variable (A : Type v) [CommRing A] [Algebra (WittVector p (PreTilt O p)) A]

set_option warn.classDefReducibility false in
/-- The ring structure of `A_crys(R)`, that of the adic completion. It is deliberately
semireducible (not instance-reducible): its projections then stay folded, as for a ring variable,
so that `Semiring.toModule` and the ring's `AddCommGroup` agree at instance transparency and
`IsAdicComplete (span {(p : A_crys(R))}) A_crys(R)` elaborates.
See more: bms-integral-padic-hodge, §12.1, unnumbered, prose.
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
@[instance] def instCommRing : CommRing (BaseChange O p A) :=
  AdicCompletion.instCommRing _

/-- The completion map `A(R) ⊗_{A_inf} A_crys → A_crys(R)`.
See more: bms-integral-padic-hodge, §12.1, unnumbered, prose.
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
instance instAlgebraTensor :
    Algebra (A ⊗[WittVector p (PreTilt O p)] RelativeACris.Witt O p) (BaseChange O p A) :=
  AdicCompletion.instAlgebra _

/-- The `A(R)`-algebra structure of `A_crys(R)`: `a ↦ a ⊗ 1`.
See more: bms-integral-padic-hodge, §12.1, unnumbered, prose.
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
instance instAlgebra : Algebra A (BaseChange O p A) :=
  ((algebraMap (A ⊗[WittVector p (PreTilt O p)] RelativeACris.Witt O p) (BaseChange O p A)).comp
    Algebra.TensorProduct.includeLeftRingHom).toAlgebra

/-- The `A_crys`-algebra structure of `A_crys(R)`: `c ↦ 1 ⊗ c`.
See more: bms-integral-padic-hodge, §12.1, unnumbered, prose.
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
instance instAlgebraWitt : Algebra (RelativeACris.Witt O p) (BaseChange O p A) :=
  ((algebraMap (A ⊗[WittVector p (PreTilt O p)] RelativeACris.Witt O p) (BaseChange O p A)).comp
    Algebra.TensorProduct.includeRight.toRingHom).toAlgebra

/-- The `A_inf`-algebra structure of `A_crys(R)`, through the tensor product.
See more: bms-integral-padic-hodge, §12.1, unnumbered, prose.
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
instance instAlgebraAinf : Algebra (WittVector p (PreTilt O p)) (BaseChange O p A) :=
  ((algebraMap (A ⊗[WittVector p (PreTilt O p)] RelativeACris.Witt O p) (BaseChange O p A)).comp
    (algebraMap (WittVector p (PreTilt O p)) _)).toAlgebra

/-- `A_inf → A(R) → A_crys(R)` is the `A_inf`-structure.
See more: bms-integral-padic-hodge, §12.1, unnumbered, prose.
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
instance instIsScalarTower :
    IsScalarTower (WittVector p (PreTilt O p)) A (BaseChange O p A) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `A_inf → A_crys → A_crys(R)` is the `A_inf`-structure, so the `A(R)`- and `A_crys`-algebra
structures agree on `A_inf`.
See more: bms-integral-padic-hodge, §12.1, unnumbered, prose.
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
instance instIsScalarTowerWitt :
    IsScalarTower (WittVector p (PreTilt O p)) (RelativeACris.Witt O p) (BaseChange O p A) :=
  IsScalarTower.of_algebraMap_eq fun r =>
    congrArg (algebraMap (A ⊗[WittVector p (PreTilt O p)] RelativeACris.Witt O p)
      (BaseChange O p A)) (Algebra.TensorProduct.algebraMap_apply' r)

end RelativeACris.Witt.BaseChange

/-- The `A_inf`-subalgebra `B_m = A_inf[γ_j(ξ) : j ≤ m]` of `A_crys` generated by the
`γ_j(ξ) = ξ^j/j!`, `j ≤ m`, for `ξ ∈ ker θ` (a generator of `ker θ` in the source).
See more: bms-integral-padic-hodge, Lemma 12.8, unnumbered within statement.
Catalogue: nt-def-the-subalgebras-acrys-m. -/
def RelativeACris.Witt.dpAdjoin (ξ : RingHom.ker (fontaineTheta O p)) (m : ℕ) :
    Subalgebra (WittVector p (PreTilt O p)) (RelativeACris.Witt O p) :=
  Algebra.adjoin (WittVector p (PreTilt O p)) (Set.range fun j : Fin (m + 1) =>
    CompatibleDividedPowerEnvelope.Completion.dpow (I := RelativeACris.Witt.pdIdeal O p) (p := p)
      (hpI := RelativeACris.Witt.natCast_mem_pdIdeal O p) j.val ⟨ξ, mem_sup_left ξ.2⟩)

/-- `A_crys^(m) ⊆ A_crys`: the image in `A_crys` of the `p`-adic completion of
`B_m = A_inf[γ_j(ξ) : j ≤ m]` (`Subalgebra.adicCompletionRange`): `a` lies in it iff `a` is the
`A_crys`-limit of a sequence in `B_m` that is Cauchy for the `p`-adic topology of `B_m` itself.
See more: bms-integral-padic-hodge, Lemma 12.8, unnumbered within statement.
Catalogue: nt-def-the-subalgebras-acrys-m. -/
def RelativeACris.Witt.dpSubalgebra (ξ : RingHom.ker (fontaineTheta O p)) (m : ℕ) :
    Subalgebra (WittVector p (PreTilt O p)) (RelativeACris.Witt O p) :=
  (RelativeACris.Witt.dpAdjoin O p ξ m).adicCompletionRange p

end ACrys

section PDEnvelope

/-- Functoriality of the compatible envelope along an algebra map `A → B` carrying `I` into `J`:
`γ_n(x) ↦ γ_n(x)`, through `DividedPowerAlgebra.map` on `Γ_A(I) → Γ_B(J)` (used for
`A_crys → D_Σ`).
See more: bms-integral-padic-hodge, §12.2, unnumbered, prose.
Catalogue: nt-con-the-pd-envelope-d. -/
def CompatibleDividedPowerEnvelope.baseChangeHom {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] {I : Ideal A} {J : Ideal B} {p : ℕ} {hpI : (p : A) ∈ I}
    {hpJ : (p : B) ∈ J} (h : ∀ x ∈ I, algebraMap A B x ∈ J) :
    CompatibleDividedPowerEnvelope I p hpI →+* CompatibleDividedPowerEnvelope J p hpJ :=
  let ι : I →ₗ[A] J :=
    { toFun := fun x => ⟨algebraMap A B x, h x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun a x => Subtype.ext (by
        simp only [SetLike.val_smul, smul_eq_mul, map_mul, RingHom.id_apply,
          Submodule.coe_smul_of_tower, Algebra.smul_def]) }
  let ψ : DividedPowerAlgebra A I →+* CompatibleDividedPowerEnvelope J p hpJ :=
    (Ideal.Quotient.mk _).comp (DividedPowerAlgebra.map B ι).toRingHom
  have hψ (n : ℕ) (x : I) : ψ (DividedPowerAlgebra.dp A n x) =
      Ideal.Quotient.mk _ (DividedPowerAlgebra.dp B n (ι x)) := by
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      DividedPowerAlgebra.map_apply_dp]
  have hψa (a : A) : ψ (algebraMap A _ a) =
      Ideal.Quotient.mk _ (algebraMap B (DividedPowerAlgebra B J) (algebraMap A B a)) := by
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, IsScalarTower.algebraMap_apply A B (DividedPowerAlgebra B J)]
  let χ : DividedPowerEnvelope I →+* CompatibleDividedPowerEnvelope J p hpJ :=
    Ideal.Quotient.lift _ ψ fun a ha => by
      refine (Ideal.span_le (I := RingHom.ker ψ)).mpr ?_ ha
      rintro _ ⟨x, rfl⟩
      have hx : DividedPowerAlgebra.dp B 1 (ι x) -
          algebraMap B (DividedPowerAlgebra B J) (algebraMap A B x) ∈
          Ideal.span (Set.range fun y : J =>
            DividedPowerAlgebra.dp B 1 y - algebraMap B (DividedPowerAlgebra B J) (y : B)) :=
        Ideal.subset_span ⟨ι x, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hψ, hψa, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact zero_mem _
  have hχ (a : DividedPowerAlgebra A I) : χ (Ideal.Quotient.mk _ a) = ψ a :=
    Ideal.Quotient.lift_mk _ _ _
  Ideal.Quotient.lift _ (χ.comp (Ideal.Quotient.mk _)) fun a ha => by
    refine RingHom.mem_ker.mp ((Ideal.span_le (I := RingHom.ker χ)).mpr ?_
      (Ideal.mem_comap.mp ha))
    rintro _ ⟨n, rfl⟩
    have hp : ι ⟨p, hpI⟩ = ⟨p, hpJ⟩ := Subtype.ext (map_natCast _ p)
    have hrel : (Ideal.Quotient.mk _ (((n.factorial / p ^ padicValNat p n.factorial : ℕ) :
        DividedPowerAlgebra B J) * DividedPowerAlgebra.dp B n ⟨p, hpJ⟩ -
          (p : DividedPowerAlgebra B J) ^ (n - padicValNat p n.factorial)) :
        CompatibleDividedPowerEnvelope J p hpJ) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mpr (Ideal.subset_span ⟨n, by
        simp only [map_sub, map_mul, map_natCast, map_pow, DividedPowerEnvelope.dpow]⟩))
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_natCast, map_pow, map_natCast,
      DividedPowerEnvelope.dpow, hχ, hψ, hp]
    simpa only [map_sub, map_mul, map_natCast, map_pow] using hrel

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

omit [IsAdicComplete (span {(p : O)}) O] in
/-- `p ∈ ker f` when `pS = 0`. Definition obligation of `TorusAlgebra.PDEnvelope` and
`TorusAlgebra.PDEnvelope.fromWitt`, named so that both use the same proof term (an inline proof
is abstracted into an auxiliary lemma whose statement D_Σ's instances must then unfold to match).
See more: bms-integral-padic-hodge, §12.2, unnumbered, prose.
Catalogue: nt-con-the-pd-envelope-d. -/
theorem TorusAlgebra.PDEnvelope.natCast_mem_ker (σ : Type v) {S : Type w} [CommRing S]
    (f : TorusAlgebra (WittVector p (PreTilt O p)) σ →+* S) (hS : (p : S) = 0) :
    (p : TorusAlgebra (WittVector p (PreTilt O p)) σ) ∈ RingHom.ker f :=
  RingHom.mem_ker.mpr ((map_natCast f p).trans hS)

/-- The envelope `D_Σ`: the `p`-adically completed divided power envelope, compatible with
`γ_n(p) = pⁿ/n!`, of the kernel of `f : S_Σ = A_inf[ℤ^Σ] → S`, where `S` is an `O`-algebra with
`pS = 0` and `f` is compatible with `θ` on `A_inf` (`f(a) = θ(a)` in `S`): the source's `T_u ↦ u`
onto `S = R/p`, i.e. the closed immersion `Spec(R/p) ⊂ Spec(S_Σ)`. Since `ker θ + (p)` goes into
`ker f`, `A_crys` maps to `D_Σ` (`TorusAlgebra.PDEnvelope.fromWitt`).
See more: bms-integral-padic-hodge, §12.2, unnumbered, prose.
Catalogue: nt-con-the-pd-envelope-d. -/
abbrev TorusAlgebra.PDEnvelope (σ : Type v) {S : Type w} [CommRing S] [Algebra O S]
    (f : TorusAlgebra (WittVector p (PreTilt O p)) σ →+* S) (hS : (p : S) = 0)
    (_hf : f.comp (algebraMap (WittVector p (PreTilt O p)) _) =
      (algebraMap O S).comp (fontaineTheta O p)) : Type (max u v) :=
  CompatibleDividedPowerEnvelope.Completion (RingHom.ker f) p
    (TorusAlgebra.PDEnvelope.natCast_mem_ker O p σ f hS)

/-- The `A_crys`-algebra structure map `A_crys → D_Σ`: envelope functoriality along
`A_inf → A_inf[ℤ^Σ]` (which carries `ker θ + (p)` into `ker f`), then `p`-adic completion.
See more: bms-integral-padic-hodge, §12.2, unnumbered, prose.
Catalogue: nt-con-the-pd-envelope-d. -/
def TorusAlgebra.PDEnvelope.fromWitt (σ : Type v) {S : Type w} [CommRing S] [Algebra O S]
    (f : TorusAlgebra (WittVector p (PreTilt O p)) σ →+* S) (hS : (p : S) = 0)
    (hf : f.comp (algebraMap (WittVector p (PreTilt O p)) _) =
      (algebraMap O S).comp (fontaineTheta O p)) :
    RelativeACris.Witt O p →+* TorusAlgebra.PDEnvelope O p σ f hS hf :=
  CompatibleDividedPowerEnvelope.Completion.lift (TorusAlgebra.PDEnvelope O p σ f hS hf)
    ((algebraMap (CompatibleDividedPowerEnvelope (RingHom.ker f) p
        (TorusAlgebra.PDEnvelope.natCast_mem_ker O p σ f hS))
        (TorusAlgebra.PDEnvelope O p σ f hS hf)).comp
      (CompatibleDividedPowerEnvelope.baseChangeHom (A := WittVector p (PreTilt O p))
        (B := TorusAlgebra (WittVector p (PreTilt O p)) σ)
        (hpJ := TorusAlgebra.PDEnvelope.natCast_mem_ker O p σ f hS)
        fun x hx => Ideal.mem_comap.mp <| by
        refine (sup_le (fun y hy => ?_) ((span_singleton_le_iff_mem _).2 ?_) :
          RelativeACris.Witt.pdIdeal O p ≤ (RingHom.ker f).comap (algebraMap _ _)) hx
        · rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hf, RingHom.comp_apply,
            RingHom.mem_ker.mp hy, map_zero]
        · rw [Ideal.mem_comap, RingHom.mem_ker, map_natCast, map_natCast, hS]))

/-- `D_Σ` is an `A_crys`-algebra through `TorusAlgebra.PDEnvelope.fromWitt`.
See more: bms-integral-padic-hodge, §12.2, unnumbered, prose.
Catalogue: nt-con-the-pd-envelope-d. -/
instance TorusAlgebra.PDEnvelope.instAlgebraWitt (σ : Type v) {S : Type w} [CommRing S]
    [Algebra O S] (f : TorusAlgebra (WittVector p (PreTilt O p)) σ →+* S) (hS : (p : S) = 0)
    (hf : f.comp (algebraMap (WittVector p (PreTilt O p)) _) =
      (algebraMap O S).comp (fontaineTheta O p)) :
    Algebra (RelativeACris.Witt O p) (TorusAlgebra.PDEnvelope O p σ f hS hf) :=
  (TorusAlgebra.PDEnvelope.fromWitt O p σ f hS hf).toAlgebra

end PDEnvelope

/-- The universal `p`-adically complete PD thickening `A_crys(S/p)` of `S/p` compatible with the PD
structure on `ℤ_p` (`S = R_∞,Σ` in the source): the `p`-adic completion of the envelope of
`ker(W(S♭) → S → S/p)` compatible with `γ_n(p) = pⁿ/n!`.
See more: bms-integral-padic-hodge, §12.2, unnumbered, prose.
Catalogue: nt-con-the-universal-pd-thickening-acrys-r-p. -/
abbrev ACrys.OfModP (S : Type v) [CommRing S] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (span {(p : S)}) S] : Type v :=
  CompatibleDividedPowerEnvelope.Completion
    (RingHom.ker ((Ideal.Quotient.mk (span {(p : S)})).comp (fontaineTheta S p))) p
    (RingHom.mem_ker.mpr (by
      rw [RingHom.comp_apply, map_natCast (fontaineTheta S p)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)))

/-- The mod-`p` fibre `Y = X ×_{Spf O} Spec(O/p) = Spec(O/p ⊗_O R)` of `X = Spf R`, `R` an
`O`-algebra: a nilpotent thickening of the special fibre `X ×_{Spf O} Spec k`.
See more: bms-integral-padic-hodge, §12, unnumbered, prose.
Catalogue: nt-def-the-mod-p-fibre-y-of-a-smooth-p-adic-formal-scheme. -/
abbrev AlgebraicGeometry.modPFibre (O : Type u) [CommRing O] (p : ℕ) (R : Type v) [CommRing R]
    [Algebra O R] : Scheme.{max u v} :=
  Spec (CommRingCat.of ((O ⧸ span {(p : O)}) ⊗[O] R))

namespace AlgebraicGeometry.Scheme
variable (Y : Scheme.{u}) (p : ℕ)

/-- An object `(U, T, γ)` of the crystalline site `(Y/ℤ_p)_crys` (affine objects): an affine open
`U ⊆ Y`, a surjection `θ : T → Γ(Y, U)` with `p` nilpotent on `T`, and divided powers `γ` on
`ker θ` compatible with those of `p`: `u_n γ_n(a p) = aⁿ p^(n - v_p(n!))`, `u_n = n!/p^(v_p(n!))`.
See more: bms-integral-padic-hodge, §12, unnumbered, prose.
Catalogue: nt-con-canonical-map-from-the-crystalline-site-to-the-zariski-site. -/
structure CrystallineSite where
  /-- The open `U ⊆ Y`. -/
  U : Y.Opens
  /-- `U` is affine. -/
  isAffineOpen : IsAffineOpen U
  /-- The ring of the thickening `T`. -/
  carrier : Type u
  /-- The ring structure of `T`. -/
  [commRing : CommRing carrier]
  /-- The surjection `θ : O_T → O_U`. -/
  θ : carrier →+* Γ(Y, U)
  /-- `θ` is onto (`U ⊆ T` is a closed immersion). -/
  surjective : Function.Surjective θ
  /-- The divided powers of `ker θ`. -/
  dpow : DividedPowers (RingHom.ker θ)
  /-- `p` is nilpotent on `T`. -/
  isNilpotent : IsNilpotent (p : carrier)
  /-- `γ` is compatible with the divided powers `γ_n(p) = pⁿ/n!` of `p`. -/
  dpow_natCast_mul : ∀ (n : ℕ) (a : carrier), a * p ∈ RingHom.ker θ →
    ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : carrier) * dpow n (a * p) =
      a ^ n * (p : carrier) ^ (n - padicValNat p n.factorial)

attribute [instance] CrystallineSite.commRing

/-- The category `(Y/ℤ_p)_crys`: a morphism `(U, T) → (U', T')` is `U ⊆ U'` with a PD morphism
`T' → T` compatible with `θ` and the restriction `Γ(Y, U') → Γ(Y, U)`.
See more: bms-integral-padic-hodge, §12, unnumbered, prose.
Catalogue: nt-con-canonical-map-from-the-crystalline-site-to-the-zariski-site. -/
instance : Category (CrystallineSite Y p) where
  Hom X X' := {g : X'.carrier →+* X.carrier // ∃ h : X.U ≤ X'.U,
    X.θ.comp g = (Y.presheaf.map (homOfLE h).op).hom.comp X'.θ ∧
      DividedPowers.IsDPMorphism X'.dpow X.dpow g}
  id X := ⟨RingHom.id _, le_rfl, by
    rw [show (homOfLE (le_refl X.U)).op = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
      CommRingCat.hom_id, RingHom.id_comp, RingHom.comp_id],
    (DividedPowers.DPMorphism.id X.dpow).isDPMorphism⟩
  comp f g := ⟨f.1.comp g.1, by
    obtain ⟨h₁, hf, hf'⟩ := f.2
    obtain ⟨h₂, hg, hg'⟩ := g.2
    refine ⟨h₁.trans h₂, ?_, hf'.comp _ hg'⟩
    rw [← RingHom.comp_assoc, hf, RingHom.comp_assoc, hg, ← RingHom.comp_assoc,
      ← CommRingCat.hom_comp, ← CategoryTheory.Functor.map_comp]
    rfl⟩
  id_comp f := Subtype.ext (RingHom.id_comp f.1)
  comp_id f := Subtype.ext (RingHom.comp_id f.1)
  assoc f g h := Subtype.ext (RingHom.comp_assoc h.1 g.1 f.1)

/-- The canonical map `u : (Y/ℤ_p)_crys → Y_Zar = X_Zar`, `(U, T, γ) ↦ U`.
See more: bms-integral-padic-hodge, §12, unnumbered, prose.
Catalogue: nt-con-canonical-map-from-the-crystalline-site-to-the-zariski-site. -/
def CrystallineSite.toZariski : CrystallineSite Y p ⥤ Y.Opens where
  obj X := X.U
  map f := homOfLE (f.2.elim fun h _ => h)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {Y p} in
/-- A Zariski covering sieve of `(U, T)`: it contains localisations `(U ∩ D(θ fᵢ), T_{fᵢ}) → (U, T)`
at elements `fᵢ ∈ T` generating the unit ideal (so the `Spec T_{fᵢ}` cover `Spec T`).
See more: bms-integral-padic-hodge, §12, unnumbered, prose.
Catalogue: nt-con-canonical-map-from-the-crystalline-site-to-the-zariski-site. -/
def CrystallineSite.IsZariskiCover {X : CrystallineSite Y p} (S : Sieve X) : Prop :=
  ∃ (ι : Type u) (f : ι → X.carrier), Ideal.span (Set.range f) = ⊤ ∧
    ∀ i, ∃ (Xᵢ : CrystallineSite Y p) (g : Xᵢ ⟶ X), S.arrows g ∧ Xᵢ.U = Y.basicOpen (X.θ (f i)) ∧
      @IsLocalization.Away _ _ (f i) Xᵢ.carrier _ g.1.toAlgebra

/-- The Zariski topology of `(Y/ℤ_p)_crys`: the topology generated by the localisation covers
(`IsZariskiCover`) and by the sieves `u⁻¹(𝒰)` of open covers `𝒰` of `u(U, T) = U` (each of which
contains the localisation cover of `T` by the restrictions of `T` to the members of `𝒰`, so they
add no new covers; they are listed so that `u` is cocontinuous by construction).
See more: bms-integral-padic-hodge, §12, unnumbered, prose.
Catalogue: nt-con-canonical-map-from-the-crystalline-site-to-the-zariski-site. -/
def CrystallineSite.zariskiTopology : GrothendieckTopology (CrystallineSite Y p) :=
  sInf {J | (∀ (X : CrystallineSite Y p) (S : Sieve X), CrystallineSite.IsZariskiCover S →
      S ∈ J X) ∧
    ∀ (X : CrystallineSite Y p) (S : Sieve ((CrystallineSite.toZariski Y p).obj X)),
      S ∈ Opens.grothendieckTopology Y ((CrystallineSite.toZariski Y p).obj X) →
        S.functorPullback (CrystallineSite.toZariski Y p) ∈ J X}

/-- `u : (Y/ℤ_p)_crys → Y_Zar` is cocontinuous: it pulls open covers of `U` back to covers.
See more: bms-integral-padic-hodge, §12, unnumbered, prose.
Catalogue: nt-con-canonical-map-from-the-crystalline-site-to-the-zariski-site. -/
instance CrystallineSite.isCocontinuous_toZariski :
    (CrystallineSite.toZariski Y p).IsCocontinuous (CrystallineSite.zariskiTopology Y p)
      (Opens.grothendieckTopology Y) where
  cover_lift hS := (GrothendieckTopology.mem_sInf _ _).mpr fun _ hJ => hJ.2 _ _ hS

/-- The morphism of topoi `u`, as its pushforward `u_* : Sh((Y/ℤ_p)_crys) ⥤ Sh(Y_Zar)`,
`(u_* F)(V) = lim_{u(U, T) ⊆ V} F(U, T) = Γ((V/ℤ_p)_crys, F)`.
See more: bms-integral-padic-hodge, §12, unnumbered, prose.
Catalogue: nt-con-canonical-map-from-the-crystalline-site-to-the-zariski-site. -/
def CrystallineSite.pushforward (A : Type w) [Category.{w'} A]
    [∀ F : (CrystallineSite Y p)ᵒᵖ ⥤ A,
      (CrystallineSite.toZariski Y p).op.HasPointwiseRightKanExtension F] :
    Sheaf (CrystallineSite.zariskiTopology Y p) A ⥤
      Sheaf (Opens.grothendieckTopology Y) A :=
  (CrystallineSite.toZariski Y p).sheafPushforwardCocontinuous A _ _

end AlgebraicGeometry.Scheme
