import Canon.NumberTheory.ModularForms.ModularCurve.Isogeny
import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius.Relative

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open scoped Obj RestrictedProduct

noncomputable section
local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace DoubleCoset

variable {G V : Type*} [Group G] (R : Type*) [Semiring R] [AddCommMonoid V] [Module R V]

open scoped Classical in
/-- `[K g K]` on `f : G → V`: `(T f)(x) = ∑ f(x hᵢ)` over `hᵢ K ⊆ K g K`
(`0` if infinite). The representatives `hᵢ` are the chosen `Quotient.out`s, so on an `f` that is
not right-`K`-invariant the value depends on that choice (a junk value).
See more: deligne-bourbaki-355, §3, unnumbered (end of the discussion following Proposition 3.15).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def heckeSum (K : Subgroup G) (g : G) : (G → V) →ₗ[R] (G → V) :=
  if h : (Set.range fun k : K => (((k : G) * g : G) : G ⧸ K)).Finite then
    ∑ c ∈ h.toFinset, LinearMap.funLeft R V (· * c.out)
  else 0

end DoubleCoset

namespace ModularTower
/-- `[K_n g K_n]` on `H⁰(ℍ × GL₂(𝔸_f)/K_n, Sym^k)`: it preserves `K_n`-invariance and
commutes with `GL₂(ℚ)⁺`.
See more: deligne-bourbaki-355, §3, unnumbered (end of the discussion following Proposition 3.15).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def heckeRep (k n : ℕ) (g : GL (Fin 2) 𝔸f) : levelRep k n ⟶ levelRep k n :=
  Rep.ofHom
    { toLinearMap := (DoubleCoset.heckeSum ℚ (levelSubgroup n) g).restrict fun f hf => by
        change ∀ y, ∀ u ∈ levelSubgroup n,
          DoubleCoset.heckeSum ℚ _ g f (y * u) = DoubleCoset.heckeSum ℚ _ g f y
        intro y u hu
        have hf' : ∀ y, ∀ u ∈ levelSubgroup n, f (y * u) = f y := hf
        unfold DoubleCoset.heckeSum
        split_ifs with h
        · simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply]
          refine Finset.sum_nbij' (u • ·) (u⁻¹ • ·) (fun c hc => ?_) (fun c hc => ?_)
            (fun c _ => inv_smul_smul u c) (fun c _ => smul_inv_smul u c) fun c _ => ?_
          · obtain ⟨k', rfl⟩ := (Set.Finite.mem_toFinset h).1 hc
            exact (Set.Finite.mem_toFinset h).2 ⟨⟨u, hu⟩ * k', by
              simp only [Subgroup.coe_mul, _root_.mul_assoc, MulAction.Quotient.smul_mk,
                smul_eq_mul]⟩
          · obtain ⟨k', rfl⟩ := (Set.Finite.mem_toFinset h).1 hc
            exact (Set.Finite.mem_toFinset h).2
              ⟨⟨u, hu⟩⁻¹ * k', by
                simp only [Subgroup.coe_mul, InvMemClass.coe_inv, _root_.mul_assoc,
                  MulAction.Quotient.smul_mk, smul_eq_mul]⟩
          · have hm : (u * c.out)⁻¹ * (u • c).out ∈ levelSubgroup n :=
              QuotientGroup.eq.mp (by
                rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
                  QuotientGroup.out_eq'])
            rw [← mul_inv_cancel_left (u * c.out) (u • c).out, ← _root_.mul_assoc,
              hf' _ _ hm, _root_.mul_assoc]
        · rfl
      isIntertwining' γ := LinearMap.ext fun f => Subtype.ext <| funext fun x => by
        change DoubleCoset.heckeSum ℚ (levelSubgroup n) g (adelicFunctions k γ f.1) x =
          adelicFunctions k γ (DoubleCoset.heckeSum ℚ (levelSubgroup n) g f.1) x
        unfold DoubleCoset.heckeSum adelicFunctions
        split_ifs
        · simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply, map_sum,
            MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, _root_.mul_assoc]
        · simp only [LinearMap.zero_apply, Pi.zero_apply, MonoidHom.coe_mk, OneHom.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, map_zero] }

/-- The operator `[K_n g K_n]` induced on `H^i(M_n^an, Sym^k) = H^i(GL₂(ℚ)⁺, levelRep k n)`.
See more: deligne-bourbaki-355, §3, unnumbered (end of the discussion following Proposition 3.15).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def heckeOperator (k n : ℕ) (g : GL (Fin 2) 𝔸f) (i : ℕ) :
    groupCohomology (levelRep k n) i ⟶ groupCohomology (levelRep k n) i :=
  (groupCohomology.functor ℚ _ i).map (heckeRep k n g)

/-- The place `(p)` of `ℚ`, as a height-one prime of `ℤ`.
See more: deligne-bourbaki-355, §3, unnumbered (end of the discussion following Proposition 3.15).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def primePlace (p : ℕ) [hp : Fact p.Prime] : IsDedekindDomain.HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp.out)
  ne_bot := by
    simpa only [ne_eq, Submodule.span_eq_bot, Set.mem_singleton_iff, forall_eq,
      Int.natCast_eq_zero] using hp.out.ne_zero

open scoped Classical in
/-- `ϖ_p ∈ 𝔸_f^×`: `p` at the place `p`, `1` at every other place.
See more: deligne-bourbaki-355, §3, unnumbered (end of the discussion following Proposition 3.15).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def padicUniformizer (p : ℕ) [hp : Fact p.Prime] : 𝔸fˣ :=
  have h : (p : (primePlace p).adicCompletion ℚ) ≠ 0 := by
    simpa only [ne_eq, map_natCast] using
      (map_ne_zero (algebraMap ℚ ((primePlace p).adicCompletion ℚ))).2
        (Nat.cast_ne_zero.2 hp.out.ne_zero)
  { val := (RestrictedProduct.mulSingle _ (primePlace p)
        (p : (primePlace p).adicCompletion ℚ) :
      Πʳ v : IsDedekindDomain.HeightOneSpectrum ℤ,
        [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ])
    inv := (RestrictedProduct.mulSingle _ (primePlace p)
        (p : (primePlace p).adicCompletion ℚ)⁻¹ :
      Πʳ v : IsDedekindDomain.HeightOneSpectrum ℤ,
        [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ])
    val_inv := (RestrictedProduct.mulSingle_mul _ _ _ _).symm.trans (by
      rw [mul_inv_cancel₀ h]; exact RestrictedProduct.mulSingle_one _ _)
    inv_val := (RestrictedProduct.mulSingle_mul _ _ _ _).symm.trans (by
      rw [inv_mul_cancel₀ h]; exact RestrictedProduct.mulSingle_one _ _) }

/-- `diag(1, ϖ_p) ∈ GL₂(𝔸_f)`, the element whose double coset is `T_p`.
See more: deligne-bourbaki-355, §3, unnumbered (end of the discussion following Proposition 3.15).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def heckeElement (p : ℕ) [Fact p.Prime] : GL (Fin 2) 𝔸f :=
  Units.map (diagonalRingHom (Fin 2) 𝔸f).toMonoidHom
    (MulEquiv.piUnits.symm ![1, padicUniformizer p])

/-- `T_p = q_{1*} q_2^*` on `H^i(M_n^an, Sym^k(R¹f_*ℚ))`: `[K_n diag(1, ϖ_p) K_n]`.
See more: deligne-bourbaki-355, §3, unnumbered (end of the discussion following Proposition 3.15).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def heckeT (p : ℕ) [Fact p.Prime] (k n i : ℕ) :
    groupCohomology (levelRep k n) i ⟶ groupCohomology (levelRep k n) i :=
  heckeOperator k n (heckeElement p) i

/-- `u⁻¹ = p⁻¹ · ϖ_p ∈ Ẑ^× ⊂ 𝔸_f^×`: `p⁻¹` at every place `ℓ ≠ p`, `1` at the
place `p` (so `ϖ_p = p · u⁻¹`, with `p` the rational scalar).
See more: deligne-bourbaki-355, §3, unnumbered (end of the discussion following Proposition 3.15).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def idelicScalar (p : ℕ) [hp : Fact p.Prime] : 𝔸fˣ :=
  (Units.map (algebraMap ℚ 𝔸f).toMonoidHom
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.2 hp.out.ne_zero)))⁻¹ *
    padicUniformizer p

/-- The central `z⁻¹ = diag(u⁻¹, u⁻¹) ∈ GL₂(𝔸_f)`, `u⁻¹ = p⁻¹ · ϖ_p`: for
`α : E_n ≅ (ℤ/n)²` right translation by `z⁻¹` multiplies the basis `α⁻¹(e₁, e₂)` by `p⁻¹`,
i.e. it is `(E, α) ↦ (E, αp) = I_p(E, α)`, and it fixes the lattice.
See more: deligne-bourbaki-355, §3, unnumbered (end of the discussion following Proposition 3.15).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def heckeScalar (p : ℕ) [Fact p.Prime] : GL (Fin 2) 𝔸f :=
  Units.map (diagonalRingHom (Fin 2) 𝔸f).toMonoidHom
    (MulEquiv.piUnits.symm ![idelicScalar p, idelicScalar p])

/-- `I_p^*` on `H^i(M_n^an, Sym^k(R¹f_*ℚ))`, the pull-back by `I_p : M_n → M_n`,
`(E, α) ↦ (E, αp)`: `[K_n z⁻¹ K_n]` for the central `z⁻¹ = diag(u⁻¹, u⁻¹)`,
`u⁻¹ = p⁻¹ · ϖ_p` (one coset), so that `R_p = [K_n diag(ϖ_p, ϖ_p) K_n] = p^k I_p^*`.
See more: deligne-bourbaki-355, §3, unnumbered (end of the discussion following Proposition 3.15).
Catalogue: nt-con-hecke-operator-t-p-on-modular-curve-cohomology. -/
def heckeI (p : ℕ) [Fact p.Prime] (k n i : ℕ) :
    groupCohomology (levelRep k n) i ⟶ groupCohomology (levelRep k n) i :=
  heckeOperator k n (heckeScalar p) i

end ModularTower

namespace AlgebraicGeometry.Scheme

universe u
variable (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Scheme.{u}} (hS : (p : Γ(S, ⊤)) = 0)

/-- The Frobenius twist `E^(p) = E ×_{S, F_S} S` of an elliptic curve over `S` of char. `p`.
See more: deligne-bourbaki-355, p. 24–25, prose, unnumbered.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
abbrev EllipticCurve.frobeniusTwist (E : EllipticCurve S) : EllipticCurve S :=
  (EllipticCurve.pullback (S.absoluteFrobenius p hS)).obj E

/-- The Frobenius `F : E → E^(p)` (a `p`-isogeny, the relative Frobenius) and the
Verschiebung `V : E^(p) → E` (a `p`-isogeny with `V ∘ F = p`) of `(E, α)`; `F ∘ α`,
`V ∘ F ∘ α` are level structures.
See more: deligne-bourbaki-355, p. 24–25, prose, unnumbered.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
structure LevelCurve.FrobeniusVerschiebung (A : LevelCurve n S) where
  /-- The Frobenius `F : E → E^(p)`. -/
  frobenius : A.E ⟶ A.E.frobeniusTwist p hS
  /-- `F` is the relative Frobenius. -/
  frobenius_left : ((CommGrp.forget _).map frobenius.hom).left =
    Hom.relativeFrobenius p A.E.obj.X.hom hS
  /-- The Verschiebung `V : E^(p) → E`. -/
  verschiebung : A.E.frobeniusTwist p hS ⟶ A.E
  /-- `V ∘ F = [p]`. -/
  frobenius_comp_verschiebung :
    (CommGrp.forget _).map (frobenius ≫ verschiebung).hom = 𝟙 A.E.obj.X ^ p
  /-- `F` is a `p`-isogeny. -/
  isIsogenyOfDegree_frobenius : EllipticCurve.IsIsogenyOfDegree p frobenius
  /-- `V` is a `p`-isogeny. -/
  isIsogenyOfDegree_verschiebung : EllipticCurve.IsIsogenyOfDegree p verschiebung
  /-- `F ∘ α` is a level structure on `E^(p)`. -/
  isLevelStructure_frobenius : IsLevelStructure (A.E.frobeniusTwist p hS).obj n
    (A.P ≫ (CommGrp.forget _).map frobenius.hom) (A.Q ≫ (CommGrp.forget _).map frobenius.hom)
  /-- `V ∘ F ∘ α = pα` is a level structure on `E`. -/
  isLevelStructure_verschiebung : IsLevelStructure A.E.obj n
    ((A.P ≫ (CommGrp.forget _).map frobenius.hom) ≫ (CommGrp.forget _).map verschiebung.hom)
    ((A.Q ≫ (CommGrp.forget _).map frobenius.hom) ≫ (CommGrp.forget _).map verschiebung.hom)

namespace LevelCurve.FrobeniusVerschiebung

variable {p} {hS} {A : LevelCurve n S} (D : A.FrobeniusVerschiebung p hS)

/-- `(E^(p), F ∘ α)`.
See more: deligne-bourbaki-355, p. 24–25, prose, unnumbered.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
def twist : LevelCurve n S :=
  ⟨A.E.frobeniusTwist p hS, _, _, D.isLevelStructure_frobenius⟩

/-- The first diagram, `F : (E, α) → (E^(p), F ∘ α)`.
See more: deligne-bourbaki-355, p. 24–25, prose, unnumbered.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
def frobeniusDiagram : HeckeDiagram n p S :=
  ⟨A, D.twist, D.frobenius, D.isIsogenyOfDegree_frobenius, rfl, rfl⟩

/-- The second diagram, `V : (E^(p), F ∘ α) → (E, pα)`.
See more: deligne-bourbaki-355, p. 24–25, prose, unnumbered.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
def verschiebungDiagram : HeckeDiagram n p S :=
  ⟨D.twist, ⟨A.E, _, _, D.isLevelStructure_verschiebung⟩, D.verschiebung,
    D.isIsogenyOfDegree_verschiebung, rfl, rfl⟩

/-- `φ₁(E, α) ∈ M_{n,p}(S)`, a section of `q₁`.
See more: deligne-bourbaki-355, p. 24–25, prose, unnumbered.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
def phi₁ : HeckeModuli n p S := Quot.mk _ D.frobeniusDiagram

/-- `φ₂(E, α) ∈ M_{n,p}(S)`, with `q₂ φ₂(E, α) = (E, pα)`.
See more: deligne-bourbaki-355, p. 24–25, prose, unnumbered.
Catalogue: nt-con-frobenius-and-verschiebung-isogenies. -/
def phi₂ : HeckeModuli n p S := Quot.mk _ D.verschiebungDiagram

end LevelCurve.FrobeniusVerschiebung

end AlgebraicGeometry.Scheme
