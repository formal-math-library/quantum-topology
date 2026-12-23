import Canon.AlgebraicGeometry.AbelianVariety.NeronModel.ComponentGroup
import Canon.NumberTheory.ArithmeticDuality.ArtinVerdier
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.Algebra.Homology.Double
import Mathlib.CategoryTheory.Sites.Abelian

universe w w' v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

noncomputable section
local notation "ℚ/ℤ" => ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}}

/-- The map `G ⟶ H` of sheaves of points on the big étale site of `S` (Milne's `X_sm`) induced by
a homomorphism `φ : G ⟶ H` of commutative group schemes: `σ ↦ φ ∘ σ` on `T`-points.
See more: milne-adt, §2, prose (before Proposition 2.9), p. 250.
See more: milne-adt, Remark 7.14, prose, p. 288.
Catalogue: nt-con-the-two-term-complexes-b-n-and-a-n.
Catalogue: nt-con-complexes-b-n-a-n-and-their-derived-pairing-into-g-m. -/
def pointsArrow {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
    (φ : G ⟶ H) [IsMonHom φ] : Arrow (Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u}) :=
  haveI : Scheme.etaleTopology.{u}.Subcanonical := .of_le
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
  { left := ⟨yonedaAdditiveObj (CommGrp.mk G), Presheaf.isSheaf_of_isSheaf_comp _ _
      (forget AddCommGrpCat.{u}) <| (isSheaf_iff_isSheaf_of_type _ _).2 <|
        GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj G)⟩
    right := ⟨yonedaAdditiveObj (CommGrp.mk H), Presheaf.isSheaf_of_isSheaf_comp _ _
      (forget AddCommGrpCat.{u}) <| (isSheaf_iff_isSheaf_of_type _ _).2 <|
        GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj H)⟩
    hom := ⟨{ app T := AddCommGrpCat.ofHom (IsMonHom.monoidHom φ T.unop).toAdditive
              naturality _ _ f := AddCommGrpCat.ext fun σ =>
                Category.assoc f.unop (Additive.toMul σ) φ }⟩ }

variable [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}]

/-- The data of Milne's complexes for `n` and Néron models `ℬ`, `𝒜`: the open subgroup schemes
`ℬ` (all components), `ℬ^{nΦ'}` (classes in the sheaf image `nΦ'`), `𝒜^{Φ_n}` (classes killed by
`n`) and `𝒜°`, with `n : ℬ → ℬ^{nΦ'}` and `n : 𝒜^{Φ_n} → 𝒜°` (unique: inclusions are monic).
See more: milne-adt, §2, prose (before Proposition 2.9), p. 250.
See more: milne-adt, Remark 7.14, prose, p. 288.
Catalogue: nt-con-the-two-term-complexes-b-n-and-a-n.
Catalogue: nt-con-complexes-b-n-a-n-and-their-derived-pairing-into-g-m. -/
structure NeronComplexData (n : ℕ) (ℬ 𝒜 : Over S) [GrpObj ℬ] [IsCommMonObj ℬ] [GrpObj 𝒜]
    [IsCommMonObj 𝒜] where
  /-- `ℬ` itself, the subscheme for `Γ' = Φ'`. -/ bAll : ComponentSubscheme ℬ fun _ => ⊤
  /-- `ℬ^{nΦ'}`. -/
  bImage : ComponentSubscheme ℬ fun T =>
    ((cokernel.π (n • 𝟙 (componentGroup ℬ))).hom.app (op T)).hom.ker
  /-- `𝒜^{Φ_n}`. -/
  aTorsion : ComponentSubscheme 𝒜 fun T => ((n • 𝟙 (componentGroup 𝒜)).hom.app (op T)).hom.ker
  /-- `𝒜°`. -/ aNeutral : ComponentSubscheme 𝒜 fun _ => ⊥
  /-- `n : ℬ → ℬ^{nΦ'}`. -/ dB : bAll.obj ⟶ bImage.obj
  /-- It is multiplication by `n`. -/ dB_incl : dB ≫ bImage.incl = bAll.incl ^ n
  /-- `n : 𝒜^{Φ_n} → 𝒜°`. -/ dA : aTorsion.obj ⟶ aNeutral.obj
  /-- It is multiplication by `n`. -/ dA_incl : dA ≫ aNeutral.incl = aTorsion.incl ^ n
  /-- `dB` is a homomorphism. -/ [isMonHom_dB : IsMonHom dB]
  /-- `dA` is a homomorphism. -/ [isMonHom_dA : IsMonHom dA]

attribute [instance] NeronComplexData.isMonHom_dB NeronComplexData.isMonHom_dA

variable {n : ℕ} {ℬ 𝒜 : Over S} [GrpObj ℬ] [IsCommMonObj ℬ] [GrpObj 𝒜] [IsCommMonObj 𝒜]

/-- `B{n}`: the two-term complex `n : ℬ → ℬ^{nΦ'}` of sheaves on the big étale site, in degrees
`0, 1`, so that `0 → ℬ^{nΦ'}[-1] → B{n} → ℬ → 0`.
See more: milne-adt, §2, prose (before Proposition 2.9), p. 250.
See more: milne-adt, Remark 7.14, prose, p. 288.
Catalogue: nt-con-the-two-term-complexes-b-n-and-a-n.
Catalogue: nt-con-complexes-b-n-a-n-and-their-derived-pairing-into-g-m. -/
def NeronComplexData.bComplex (D : NeronComplexData n ℬ 𝒜) :
    CochainComplex (Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u}) ℤ :=
  HomologicalComplex.double (pointsArrow D.dB).hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)

/-- `A{n}`: the two-term complex `n : 𝒜^{Φ_n} → 𝒜°` of sheaves on the big étale site, in degrees
`0, 1`, so that `0 → 𝒜°[-1] → A{n} → 𝒜^{Φ_n} → 0`.
See more: milne-adt, §2, prose (before Proposition 2.9), p. 250.
See more: milne-adt, Remark 7.14, prose, p. 288.
Catalogue: nt-con-the-two-term-complexes-b-n-and-a-n.
Catalogue: nt-con-complexes-b-n-a-n-and-their-derived-pairing-into-g-m. -/
def NeronComplexData.aComplex (D : NeronComplexData n ℬ 𝒜) :
    CochainComplex (Sheaf (Scheme.etaleTopology.over S) AddCommGrpCat.{u}) ℤ :=
  HomologicalComplex.double (pointsArrow D.dA).hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)

variable {K : Type u} [Field K] (j : Spec (.of K) ⟶ S)
  {B A : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B] [GrpObj A] [IsCommMonObj A]
  [EnoughInjectives (SheafOfModules.{u} (B ⊗ A).left.ringCatSheaf)] {L : (B ⊗ A).left.Modules}

/-- The pairing `B{n} ⊗^L A{n} → G_m` (SGA 7 VIII 2), recorded by the data inducing it: the
extensions `E₀` of the Poincaré biextension `W` to `(ℬ, 𝒜°)` and `E₁` to `(ℬ^{nΦ'}, 𝒜^{Φ_n})`,
and the isomorphism `(1 × n)^*E₀ ≅ (n × 1)^*E₁` over `ℬ × 𝒜^{Φ_n}`: on `T`-points, `w` over
`(b, n a)` goes to `corr w a` over `(n b, a)`, equivariantly, naturally and additively.
`B`, `A` are any commutative group schemes over `K` with a Poincaré biextension (Milne: `A` an
abelian variety, `B` its dual): no field uses that hypothesis, only existence and uniqueness do.
See more: milne-adt, §2, prose (before Proposition 2.9), p. 250.
See more: milne-adt, Remark 7.14, prose, p. 288.
Catalogue: nt-con-derived-pairing-b-n-l-a-n-gm.
Catalogue: nt-con-complexes-b-n-a-n-and-their-derived-pairing-into-g-m. -/
structure NeronComplexData.Pairing (D : NeronComplexData n ℬ 𝒜) (P : PoincareBiextension B A L)
    (eB : (Over.pullback j).obj ℬ ≅ B) (eA : (Over.pullback j).obj 𝒜 ≅ A) where
  /-- `E₀` over `(ℬ, 𝒜°)`. -/ ext₀ : P.ComponentExtension j eB eA D.bAll D.aNeutral
  /-- `E₁` over `(ℬ^{nΦ'}, 𝒜^{Φ_n})`. -/ ext₁ : P.ComponentExtension j eB eA D.bImage D.aTorsion
  /-- `w ↦ corr w a`. -/
  corr {T : Over S} (w : T ⟶ ext₀.biext.W) (a : T ⟶ D.aTorsion.obj) :
    w ≫ ext₀.biext.π ≫ snd _ _ = a ≫ D.dA → (T ⟶ ext₁.biext.W)
  /-- `corr w a` lies over `(n b, a)`. -/
  corr_π {T : Over S} (w a h) : corr (T := T) w a h ≫ ext₁.biext.π =
    lift (w ≫ ext₀.biext.π ≫ fst _ _ ≫ D.dB) a
  /-- `G_m`-equivariance. -/
  corr_act {T : Over S} (w a) (g : T ⟶ (mu S 0).X) (h h') :
    corr (lift w g ≫ RightActObj.act) a h' = lift (corr w a h) g ≫ RightActObj.act
  /-- Naturality in `T`. -/
  comp_corr {T T' : Over S} (f : T' ⟶ T) (w a h h') : f ≫ corr w a h = corr (f ≫ w) (f ≫ a) h'
  /-- Additivity for the laws over `ℬ`. -/
  corr_addB {T : Over S} (w w' a a' h₁ h₂ h₃ h₄ h₅) : corr (ext₀.biext.lawB.add w w' h₁) (a * a')
    h₂ = ext₁.biext.lawB.add (corr (T := T) w a h₃) (corr w' a' h₄) h₅
  /-- Additivity for the laws over `𝒜`. -/
  corr_addA {T : Over S} (w w' a h₁ h₂ h₃ h₄ h₅) : corr (ext₀.biext.lawA.add w w' h₁) a h₂ =
    ext₁.biext.lawA.add (corr (T := T) w a h₃) (corr w' a h₄) h₅

variable {j} {D : NeronComplexData n ℬ 𝒜} {P : PoincareBiextension B A L}
  {eB : (Over.pullback j).obj ℬ ≅ B} {eA : (Over.pullback j).obj 𝒜 ≅ A}

/-- The canonical pairing `B_n × A_n → G_m` on `T`-points, `B_n = Ker(n : ℬ → ℬ^{nΦ'})`,
`A_n = Ker(n : 𝒜^{Φ_n} → 𝒜°)`: `corr` sends `e_B(b)` over `(b, 0)` to a point over `(0, a)`, and
`⟨b, a⟩` is the `g` with `e_A(a) g = corr(e_B(b))`. `B`, `A` are as for `NeronComplexData.Pairing`.
See more: milne-adt, p.254 (pdf p.262), prose, before Corollary 3.4.
See more: milne-adt, §9, prose before Proposition 9.1, p. 294.
Catalogue: nt-con-canonical-pairing-b-n-a-n-g-m-extending-the-poincar-biextens.
Catalogue: nt-con-canonical-pairing-b-n-a-n-g-m-from-n-ron-models-of-a-dual-pa. -/
def NeronComplexData.Pairing.torsionPairing (E : D.Pairing j P eB eA) {T : Over S}
    (b : T ⟶ D.bAll.obj) (a : T ⟶ D.aTorsion.obj) (hb : b ≫ D.dB = 1) (ha : a ≫ D.dA = 1) :
    T ⟶ (mu S 0).X :=
  E.ext₁.biext.diff (a ≫ E.ext₁.biext.lawA.zero) (E.corr (b ≫ E.ext₀.biext.lawB.zero) a (by
    rw [Category.assoc, E.ext₀.biext.lawB.zero_q, MonObj.comp_one, ha])) (by
    rw [E.corr_π]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      rw [E.ext₁.biext.lawA.zero_q, MonObj.comp_one, ← Category.assoc E.ext₀.biext.π,
        ← Category.assoc E.ext₀.biext.lawB.zero, E.ext₀.biext.lawB.zero_p, Category.id_comp, hb]
    · simp only [Category.assoc, lift_snd]
      rw [E.ext₁.biext.lawA.zero_p, Category.comp_id])

end AlgebraicGeometry.GroupScheme
