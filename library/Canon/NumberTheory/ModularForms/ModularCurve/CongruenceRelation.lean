import Canon.Lemmas.ComplementaryLemmas.EtalePush.Coefficients
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Trace
import Canon.NumberTheory.ModularForms.ModularCurve.InteriorCohomology
import Canon.NumberTheory.ModularForms.ModularCurve.Ordinary

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace AlgebraicGeometry.Scheme

universe u

variable {S : Scheme.{u}}

/-- The ordinary points of an elliptic curve `E/S` at `p`: the points `s` such that every geometric
fibre `E_x`, `x : Spec K → S` through `s` with `K` algebraically closed, has a nonzero `K`-point of
order `p`. In characteristic `p` this says the Hasse invariant of `E_x` is nonzero.
See more: deligne-bourbaki-355, p. 25, prose, unnumbered.
Catalogue: nt-def-ordinary-locus-of-a-modular-curve-hasse-invariant. -/
def EllipticCurve.ordinaryPoints (E : EllipticCurve S) (p : ℕ) : Set S :=
  {s | ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ S), s ∈ Set.range x →
    torsionPoints E.obj p (Over.mk x) ≠ ⊥}

/-- The ordinary locus of `E/S`, the open where the Hasse invariant is nonzero: the interior of
the set of ordinary points.
See more: deligne-bourbaki-355, p. 25, prose, unnumbered.
Catalogue: nt-def-ordinary-locus-of-a-modular-curve-hasse-invariant. -/
def EllipticCurve.ordinaryLocus (E : EllipticCurve S) (p : ℕ) : S.Opens :=
  TopologicalSpace.Opens.interior (E.ordinaryPoints p)

/-- The fibre at `p` of a scheme, `M ⊗ 𝔽_p = M ×_ℤ Spec 𝔽_p`.
See more: deligne-bourbaki-355, p. 25, prose, unnumbered.
Catalogue: nt-def-ordinary-locus-of-a-modular-curve-hasse-invariant. -/
abbrev modPFibre (M : Scheme.{u}) (p : ℕ) : Scheme.{u} :=
  M ⨯ Spec (.of (ULift.{u} (ZMod p)))

/-- `H_n ⊆ M_n ⊗ 𝔽_p`: the ordinary locus of the universal curve `E_n ⊗ 𝔽_p`.
See more: deligne-bourbaki-355, p. 25, prose, unnumbered.
Catalogue: nt-def-ordinary-locus-of-a-modular-curve-hasse-invariant. -/
def UniversalLevelCurve.ordinaryLocus {n : ℕ} (X : UniversalLevelCurve.{u} n) (p : ℕ) :
    (modPFibre X.M p).Opens :=
  ((EllipticCurve.pullback (prod.fst : modPFibre X.M p ⟶ X.M)).obj X.E).ordinaryLocus p

/-- The base `Spec ℤ[1/nℓ]` of the l.c.c. `ℤ_ℓ`-sheaves `R¹ã_!(M_n, Sym^k R¹f_{n*}ℤ_ℓ)`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
abbrev integralBase (n ℓ : ℕ) : Scheme.{u} :=
  Spec (.of (ULift.{u} (Localization.Away ((n * ℓ : ℕ) : ℤ))))

/-- The base `Spec 𝔽_p` of the restriction to characteristic `p`.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
abbrev modPBase (p : ℕ) : Scheme.{u} := Spec (.of (ULift.{u} (ZMod p)))

/-- The closed point `i : Spec 𝔽_p → Spec ℤ[1/nℓ]`, for `p` prime to `nℓ`.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def modPPoint {p n ℓ : ℕ} (h : p.Coprime (n * ℓ)) : modPBase.{u} p ⟶ integralBase.{u} n ℓ :=
  Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
    ((IsLocalization.Away.lift (S := Localization.Away ((n * ℓ : ℕ) : ℤ)) ((n * ℓ : ℕ) : ℤ)
      (g := Int.castRingHom (ZMod p)) (by
        rw [eq_intCast, Int.cast_natCast]
        exact (ZMod.isUnit_iff_coprime _ _).2 h.symm)).comp ULift.ringEquiv.toRingHom)))

instance {p n ℓ : ℕ} (h : p.Coprime (n * ℓ)) : IsClosedImmersion (modPPoint.{u} h) :=
  IsClosedImmersion.spec_of_surjective _ fun x ↦ by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective x.down
    exact ⟨m, (map_intCast _ m).trans (ULift.ext _ _ hm)⟩

end AlgebraicGeometry.Scheme

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

/-- The modular curve `M_{n,p}` over `M_n`: it represents the functor `F_{n,p}` of `p`-isogenies
`φ : E → E'` of elliptic curves with level-`n` structures, and `q₁`, `q₂ : M_{n,p} → M_n` classify
the source and the target of the universal isogeny.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
structure HeckeCurve (n p : ℕ) where
  /-- `M_n` with its universal curve. -/
  X : UniversalLevelCurve.{u} n
  /-- `M_{n,p}`. -/
  Mp : Scheme.{u}
  /-- The universal `p`-isogeny. -/
  isogeny : HeckeDiagram n p Mp
  /-- Every `p`-isogeny is a base change of the universal one, along a unique map to `M_{n,p}`. -/
  universal : ∀ (S : Scheme.{u}) (x : HeckeModuli n p S),
    ∃! f : S ⟶ Mp, HeckeModuli.map f (Quot.mk _ isogeny) = x
  /-- `q₁ : M_{n,p} → M_n`, the source of the `p`-isogeny. -/
  q₁ : Mp ⟶ X.M
  /-- `q₂ : M_{n,p} → M_n`, the target of the `p`-isogeny. -/
  q₂ : Mp ⟶ X.M
  /-- The source of the universal isogeny is `q₁^* E_n`. -/
  sourceIso : isogeny.source.E ≅ (EllipticCurve.pullback q₁).obj X.E
  /-- `sourceIso` respects the first section of the level structures. -/
  sourceIso_P : isogeny.source.P ≫ (CommGrp.forget _).map sourceIso.hom.hom =
    EllipticCurve.pullbackSection q₁ X.P
  /-- `sourceIso` respects the second section of the level structures. -/
  sourceIso_Q : isogeny.source.Q ≫ (CommGrp.forget _).map sourceIso.hom.hom =
    EllipticCurve.pullbackSection q₁ X.Q
  /-- The target of the universal isogeny is `q₂^* E_n`. -/
  targetIso : isogeny.target.E ≅ (EllipticCurve.pullback q₂).obj X.E
  /-- `targetIso` respects the first section of the level structures. -/
  targetIso_P : isogeny.target.P ≫ (CommGrp.forget _).map targetIso.hom.hom =
    EllipticCurve.pullbackSection q₂ X.P
  /-- `targetIso` respects the second section of the level structures. -/
  targetIso_Q : isogeny.target.Q ≫ (CommGrp.forget _).map targetIso.hom.hom =
    EllipticCurve.pullbackSection q₂ X.Q
  /-- `q₁` is finite. -/
  isFinite_q₁ : IsFinite q₁
  /-- `q₁` is flat. -/
  flat_q₁ : Flat q₁
  /-- `q₂` is finite. -/
  isFinite_q₂ : IsFinite q₂
  /-- `q₂` is flat. -/
  flat_q₂ : Flat q₂
  /-- `q₁` has degree `p + 1` (the `p + 1` subgroups of order `p`). -/
  finrank_q₁ : ∀ y, q₁.finrank y = p + 1

namespace HeckeCurve

variable {n p : ℕ} (C : HeckeCurve.{u} n p) {B Z : Scheme.{u}} (f : Z ⟶ C.Mp) (b : Z ⟶ B)
  (ℓ k : ℕ)

/-- The map `Z → M_{n,p}` that classifies a `p`-isogeny over `Z`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def classify (x : HeckeModuli n p Z) : Z ⟶ C.Mp := (C.universal Z x).choose

variable (B) in
/-- The universal elliptic curve over `M_n × B`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def curve : EllipticCurve (C.X.M ⨯ B) := (EllipticCurve.pullback prod.fst).obj C.X.E

variable (B) in
/-- The sheaves `Sym^k R¹f_{n*} ℤ/ℓ^m` on `M_n × B`, for varying `m`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def sheaf : ℕᵒᵖ ⥤ Sheaf (C.X.M ⨯ B).smallEtaleTopology AddCommGrpCat.{u} :=
  symCohomology (C.curve B).obj ℓ k

/-- The source of the `p`-isogeny over `Z` that `f : Z → M_{n,p}` classifies.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def source : EllipticCurve Z := (EllipticCurve.pullback f).obj C.isogeny.source.E

/-- The sheaves `Sym^k R¹g_* ℤ/ℓ^m` on `Z`, where `g` is the source of the `p`-isogeny over `Z`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def sheaf' : ℕᵒᵖ ⥤ Sheaf Z.smallEtaleTopology AddCommGrpCat.{u} :=
  symCohomology (C.source f).obj ℓ k

/-- The map `Z → M_n × B` given by the source of the `p`-isogeny.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def proj₁ : Z ⟶ C.X.M ⨯ B := prod.lift (f ≫ C.q₁) b

/-- The map `Z → M_n × B` given by the target of the `p`-isogeny.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def proj₂ : Z ⟶ C.X.M ⨯ B := prod.lift (f ≫ C.q₂) b

/-- The pull-back of sections of `Sym^k R¹f_{n*} ℤ/ℓ^m` along `proj₁`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def pull₁ : C.sheaf B ℓ k ⟶ C.sheaf' f ℓ k ⋙ etalePush (C.proj₁ f b) :=
  symCohomology.comap (pullbackSquareHom C.sourceIso.hom f prod.fst _
    (prod.lift_fst (f ≫ C.q₁) b)).hom ℓ k

/-- The pull-back of sections of `Sym^k R¹f_{n*} ℤ/ℓ^m` along `proj₂`, followed by `φ^*` for the
`p`-isogeny `φ` over `Z`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def pull₂ : C.sheaf B ℓ k ⟶ C.sheaf' f ℓ k ⋙ etalePush (C.proj₂ f b) :=
  symCohomology.comap (pullbackSquareHom (C.isogeny.φ ≫ C.targetIso.hom) f prod.fst _
    (prod.lift_fst (f ≫ C.q₂) b)).hom ℓ k

/-- The pull-back of sections of `Sym^k R¹f_{n*} ℤ/ℓ^m` along a change `g : B' → B` of the base.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def pullBase {B' : Scheme.{u}} (g : B' ⟶ B) :
    C.sheaf B ℓ k ⟶ C.sheaf B' ℓ k ⋙ etalePush (prod.map (𝟙 C.X.M) g) :=
  symCohomology.comap (pullbackSquareHom ((EllipticCurve.pullbackId _).inv.app C.X.E) prod.fst
    prod.fst _ (prod.map_fst (𝟙 C.X.M) g)).hom ℓ k

/-- A family of `p`-isogenies `f : Z → M_{n,p}`, `b : Z → B` acts on the interior cohomology of
`M_n × B` by `(q₁f)_* (q₂f)^*`. This is what the action needs: a compactification of `Z` to which
`q₁f` and `q₂f` extend, and the trace of `q₁f` on coefficients.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
structure Action (K : CurveCompactification (prod.snd : C.X.M ⨯ B ⟶ B)) where
  /-- A compactification of `Z` over `B`. -/
  compact : CurveCompactification b
  /-- `q₁f` extends to a finite map of the compactifications. -/
  extend₁ : K.Extension compact (C.proj₁ f b)
  /-- `q₂f` extends to a finite map of the compactifications. -/
  extend₂ : K.Extension compact (C.proj₂ f b)
  /-- A map from the direct image along `q₁f` to `Sym^k R¹f_{n*} ℤ/ℓ^m`, for every `m`. -/
  coeffTrace (k : ℕ) : C.sheaf' f ℓ k ⋙ etalePush (C.proj₁ f b) ⟶ C.sheaf B ℓ k
  /-- It is the trace of the finite flat map `q₁f`. -/
  isTrace (k : ℕ) (m : ℕᵒᵖ) :
    IsTrace (C.proj₁ f b) ((C.pull₁ f b ℓ k).app m) ((coeffTrace k).app m)

namespace Action

variable {C f b ℓ} {K : CurveCompactification (prod.snd : C.X.M ⨯ B ⟶ B)} (A : C.Action f b ℓ K)

/-- The pull-back along `q₁f`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def pullback₁ : K.cohomology 1 (C.sheaf B ℓ k) ⟶ A.compact.cohomology 1 (C.sheaf' f ℓ k) :=
  A.extend₁.pullback 1 (C.pull₁ f b ℓ k)

/-- The pull-back along `q₂f`, through the `p`-isogeny.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def pullback₂ : K.cohomology 1 (C.sheaf B ℓ k) ⟶ A.compact.cohomology 1 (C.sheaf' f ℓ k) :=
  A.extend₂.pullback 1 (C.pull₂ f b ℓ k)

/-- The push-forward along `q₁f`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def trace₁ : A.compact.cohomology 1 (C.sheaf' f ℓ k) ⟶ K.cohomology 1 (C.sheaf B ℓ k) :=
  A.extend₁.push 1 (A.coeffTrace k)

/-- The endomorphism `(q₁f)_* (q₂f)^*` of the interior cohomology of `M_n × B`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def operator : K.cohomology 1 (C.sheaf B ℓ k) ⟶ K.cohomology 1 (C.sheaf B ℓ k) :=
  A.pullback₂ k ≫ A.trace₁ k

end Action

end HeckeCurve

end ComplementaryLemmas

namespace AlgebraicGeometry.Scheme

open ComplementaryLemmas

universe u

/-- Deligne's integral Hecke correspondence at a prime `p ∤ nℓ`: the curves `M_{n,p} ⇉ M_n` over
`ℤ[1/nℓ]` with what is needed to act on the interior cohomology `R¹ã_!` of `M_n`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
structure HeckeCorrespondence (ℓ n p : ℕ) extends HeckeCurve.{u} n p where
  /-- `p` is prime. -/
  prime : p.Prime
  /-- `p` is prime to `n` and `ℓ`. -/
  coprime : p.Coprime (n * ℓ)
  /-- A compactification of `M_n` over `ℤ[1/nℓ]`. -/
  compact : CurveCompactification (prod.snd : X.M ⨯ integralBase.{u} n ℓ ⟶ _)
  /-- The `p`-isogenies over `ℤ[1/nℓ]` act on the cohomology of `M_n`. -/
  action : toHeckeCurve.Action (prod.fst : Mp ⨯ integralBase.{u} n ℓ ⟶ Mp) prod.snd ℓ compact

namespace HeckeCorrespondence

variable {ℓ n p : ℕ} (C : HeckeCorrespondence.{u} ℓ n p) (k : ℕ)

/-- `R¹ã_!(M_n, Sym^k R¹f_{n*}ℤ_ℓ)`, as the projective system of the étale sheaves
`R¹ã_!(M_n, Sym^k R¹f_{n*}ℤ/ℓ^m)` on `Spec ℤ[1/nℓ]`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def H : ℕᵒᵖ ⥤ Sheaf (integralBase.{u} n ℓ).smallEtaleTopology AddCommGrpCat.{u} :=
  C.compact.cohomology 1 (C.sheaf _ ℓ k)

/-- The integral Hecke endomorphism `T_p = q_{1*} q_2^*` of `R¹ã_!(M_n, Sym^k R¹f_{n*}ℤ_ℓ)`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def heckeT : C.H k ⟶ C.H k := C.action.operator k

/-- The restriction `i^* R¹ã_!(M_n, Sym^k R¹f_{n*}ℤ_ℓ)` to `Spec 𝔽_p`.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def fibre : ℕᵒᵖ ⥤ Sheaf (modPBase.{u} p).smallEtaleTopology AddCommGrpCat.{u} :=
  C.H k ⋙ (modPPoint C.coprime).etaleBaseChange.sheafPullback AddCommGrpCat.{u} _ _

/-- The universal elliptic curve over `M_n ⊗ 𝔽_p`, with its level structure.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def levelCurveModP : LevelCurve n (modPFibre C.X.M p) :=
  .pullback prod.fst ⟨C.X.E, C.X.P, C.X.Q, C.X.isLevelStructure⟩

lemma natCast_modPFibre (M : Scheme.{u}) (p : ℕ) : (p : Γ(modPFibre M p, ⊤)) = 0 := by
  let f : modPFibre M p ⟶ modPBase p := prod.snd
  have h : (p : Γ(modPBase.{u} p, ⊤)) = 0 := by
    rw [← map_natCast (Scheme.ΓSpecIso (.of (ULift.{u} (ZMod p)))).inv.hom,
      show (p : ULift.{u} (ZMod p)) = 0 from ULift.ext _ _ (ZMod.natCast_self p), map_zero]
  rw [← map_natCast f.appTop.hom, h, map_zero]

/-- The Hecke correspondence in characteristic `p`. The universal curve `E` over `M_n ⊗ 𝔽_p` has two
`p`-isogenies, the Frobenius `F : E → E^(p)` and the Verschiebung `V : E^(p) → E`. They act on the
interior cohomology of `M_n ⊗ 𝔽_p` by operators `F_p` and `V_p`. Deligne proves that
`T_p ⊗ 𝔽_p = F_p + V_p`; this equation is not part of the definition.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
structure ModP [Fact p.Prime] where
  /-- The Frobenius and the Verschiebung of the universal curve over `M_n ⊗ 𝔽_p`. -/
  isogenies : C.levelCurveModP.FrobeniusVerschiebung p (natCast_modPFibre _ _)
  /-- A compactification of `M_n ⊗ 𝔽_p`. -/
  compact : CurveCompactification (prod.snd : modPFibre C.X.M p ⟶ modPBase p)
  /-- The inclusion of `M_n ⊗ 𝔽_p` in `M_n` extends to the compactifications. -/
  extend : C.compact.Extension (compact.over (modPPoint C.coprime))
    (prod.map (𝟙 C.X.M) (modPPoint C.coprime))
  /-- The Frobenius isogenies act on the cohomology of `M_n ⊗ 𝔽_p`. -/
  frobenius : C.Action (C.classify isogenies.phi₁) prod.snd ℓ compact
  /-- The Verschiebung isogenies act on the cohomology of `M_n ⊗ 𝔽_p`. -/
  verschiebung : C.Action (C.classify isogenies.phi₂) prod.snd ℓ compact

namespace ModP

/-- `T_p ⊗ 𝔽_p`: the endomorphism that `T_p` induces on the restriction of
`R¹ã_!(M_n, Sym^k R¹f_{n*}ℤ_ℓ)` to `Spec 𝔽_p`.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def heckeT : C.fibre k ⟶ C.fibre k :=
  Functor.whiskerRight (C.heckeT k)
    ((modPPoint C.coprime).etaleBaseChange.sheafPullback AddCommGrpCat.{u} _ _)

variable {C} [Fact p.Prime] (D : C.ModP)

/-- `R¹ã_!(M_n ⊗ 𝔽_p, Sym^k R¹f_{n*}ℤ_ℓ)`, as a projective system of étale sheaves on `Spec 𝔽_p`.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def H : ℕᵒᵖ ⥤ Sheaf (modPBase.{u} p).smallEtaleTopology AddCommGrpCat.{u} :=
  D.compact.cohomology 1 (C.sheaf _ ℓ k)

/-- The base change map from the restriction of `R¹ã_!(M_n, Sym^k R¹f_{n*}ℤ_ℓ)` to
`R¹ã_!(M_n ⊗ 𝔽_p, Sym^k R¹f_{n*}ℤ_ℓ)`.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def baseChange : C.fibre k ⟶ D.H k := D.extend.restrict 1 (C.pullBase ℓ k _)

/-- The operator `F_p` of the Frobenius isogenies.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def frobeniusPart : D.H k ⟶ D.H k := D.frobenius.operator k

/-- The operator `V_p` of the Verschiebung isogenies.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def verschiebungPart : D.H k ⟶ D.H k := D.verschiebung.operator k

end ModP

end HeckeCorrespondence

end AlgebraicGeometry.Scheme
