import Canon.AlgebraicGeometry.AbelianVariety.HondaTate
import Canon.AlgebraicGeometry.Group.Torus.Induced
import Mathlib.GroupTheory.GroupExtension.Defs

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

noncomputable section

namespace AlgebraicGroup

variable {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L]

/-- The action of `Γ = Aut_F(L)` on `G(L)` by functoriality, `σ • g = G(σ) g`.
See more: milne-intro-shimura-varieties, p. 136, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered
  (p.362, following the definition of protorus).
Catalogue: nt-def-affine-extension-with-protorus-kernel. -/
def galoisAut (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) : (L ≃ₐ[F] L) →* MulAut (G.obj (.of F L)) where
  toFun σ := (G.mapIso (CommAlgCat.isoMk σ)).groupIsoToMulEquiv
  map_one' := by
    ext x
    change (G.map (CommAlgCat.ofHom (AlgEquiv.refl : L ≃ₐ[F] L).toAlgHom)).hom x = x
    rw [show CommAlgCat.ofHom (AlgEquiv.refl : L ≃ₐ[F] L).toAlgHom = 𝟙 (CommAlgCat.of F L) from
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl), G.map_id]
    rfl
  map_mul' σ τ := by
    ext x
    change (G.map (CommAlgCat.ofHom (σ * τ).toAlgHom)).hom x = (G.map (CommAlgCat.ofHom
      σ.toAlgHom)).hom ((G.map (CommAlgCat.ofHom τ.toAlgHom)).hom x)
    rw [show CommAlgCat.ofHom (σ * τ).toAlgHom = CommAlgCat.ofHom τ.toAlgHom ≫
      CommAlgCat.ofHom σ.toAlgHom from CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl), G.map_comp]
    rfl

/-- The general linear group `GL(V)`, `A ↦ (End_F V ⊗_F A)ˣ`
(`= GL(V ⊗_F A)`, `V` finite-dimensional).
See more: milne-intro-shimura-varieties, p. 135, prose.
Catalogue: nt-con-the-split-affine-extension-e-v-of-gl-v. -/
def generalLinear (V : Type u) [AddCommGroup V] [Module F V] : CommAlgCat.{u} F ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Module.End F V ⊗[F] A)ˣ
  map f := GrpCat.ofHom (Units.map (Algebra.TensorProduct.map (AlgHom.id F (Module.End F V))
    f.hom : Module.End F V ⊗[F] _ →* Module.End F V ⊗[F] _))
  map_id A := by
    ext x
    simp only [CommAlgCat.hom_id, Algebra.TensorProduct.map_id, GrpCat.hom_ofHom, Units.coe_map,
      MonoidHom.coe_coe, AlgHom.coe_id, id_eq, GrpCat.hom_id, MonoidHom.id_apply]
  map_comp f g := by
    ext x
    simp only [CommAlgCat.hom_comp, Algebra.TensorProduct.map_id_comp, GrpCat.hom_ofHom,
      Units.coe_map, MonoidHom.coe_coe, AlgHom.coe_comp, Function.comp_apply, GrpCat.hom_comp,
      MonoidHom.coe_comp]

end AlgebraicGroup

variable {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L]

/-- An extension `1 → G(L) → E → Γ → 1`, `Γ = Aut_F(L)`, inducing the natural action of `Γ`:
some lift `e_σ` of each `σ` satisfies `e_σ g e_σ⁻¹ = σ g` on `G(L)`.
See more: milne-intro-shimura-varieties, p. 136, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered
  (p.362, following the definition of protorus).
Catalogue: nt-def-galois-gerbe-langlands-rapoport. -/
structure GaloisGroupExtension (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) where
  /-- The group `E`. -/
  E : Type u
  [group : Group E]
  /-- The exact sequence `1 → G(L) → E → Γ → 1`. -/
  seq : GroupExtension (G.obj (.of F L)) E (L ≃ₐ[F] L)
  /-- Some lift of each `σ ∈ Γ` acts on `G(L)` as `σ`. -/
  natural : ∀ σ, ∃ e, seq.rightHom e = σ ∧
    ∀ g, e * seq.inl g * e⁻¹ = seq.inl (AlgebraicGroup.galoisAut L G σ g)

attribute [instance] GaloisGroupExtension.group

/-- `E` is affine: over `Gal(L/K)` for some finite `K/F` in `L`, `E → Γ` has a homomorphic section.
See more: milne-intro-shimura-varieties, p. 136, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered
  (p.362, following the definition of protorus).
Catalogue: nt-def-galois-gerbe-langlands-rapoport. -/
def GaloisGroupExtension.IsAffine {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    (E : GaloisGroupExtension L G) : Prop :=
  ∃ K : IntermediateField F L, FiniteDimensional F K ∧
    ∃ s : K.fixingSubgroup →* E.E, ∀ σ, E.seq.rightHom (s σ) = σ

/-- An `L/F`-affine extension (Galois gerbe) with kernel `G`.
See more: milne-intro-shimura-varieties, p. 136, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered
  (p.362, following the definition of protorus).
Catalogue: nt-def-galois-gerbe-langlands-rapoport. -/
structure AffineExtension (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) extends GaloisGroupExtension L G where
  /-- `E` splits over an open subgroup of `Γ`. -/
  isAffine : toGaloisGroupExtension.IsAffine

/-- An affine extension with protorus kernel `T = lim_← Tⱼ` (`c` a limit cone of a cofiltered
diagram `D` of tori): an extension of `Γ` by `T(L)` whose push-out along each `T(L) → Tⱼ(L)` is
affine, i.e. maps over `Γ` to an affine extension with kernel `Tⱼ`, extending `T(L) → Tⱼ(L)`.
See more: milne-intro-shimura-varieties, p. 136, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered
  (p.362, following the definition of protorus).
Catalogue: nt-def-affine-extension-with-protorus-kernel. -/
structure ProtorusAffineExtension {J : Type u} [SmallCategory J]
    {D : J ⥤ (CommAlgCat.{u} F ⥤ CommGrpCat.{u})} (c : Cone D) extends
    GaloisGroupExtension L (c.pt ⋙ forget₂ CommGrpCat GrpCat) where
  /-- Each push-out to a torus `Tⱼ` is affine. -/
  pushout_affine : ∀ j, ∃ (Eⱼ : AffineExtension L (D.obj j ⋙ forget₂ CommGrpCat GrpCat))
    (f : E →* Eⱼ.E), (∀ t, f (seq.inl t) = Eⱼ.seq.inl
      (((Functor.whiskerRight (c.π.app j) (forget₂ CommGrpCat GrpCat)).app (.of F L)).hom t)) ∧
    ∀ e, Eⱼ.seq.rightHom (f e) = seq.rightHom e

namespace GaloisGroupExtension

variable {L} {G₁ G₂ : CommAlgCat.{u} F ⥤ GrpCat.{u}}

/-- A homomorphism `E₁ → E₂` of extensions of `Γ` (affine, or with protorus kernel):
`φ : E₁ → E₂` over `Γ` restricting on `G₁(L)` to a homomorphism `G₁ → G₂` of algebraic groups
over `L` (given on `R`-points, `R` an `L`-algebra).
See more: milne-intro-shimura-varieties, p. 135, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered
  (p.362, following the definition of cl(E)).
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
structure Hom (E₁ : GaloisGroupExtension L G₁) (E₂ : GaloisGroupExtension L G₂) where
  /-- The homomorphism `φ : E₁ → E₂`. -/
  toMonoidHom : E₁.E →* E₂.E
  /-- The homomorphism `G₁ → G₂` over `L`, on `R`-points. -/
  kerHom : ∀ (R : Type u) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R],
    G₁.obj (.of F R) →* G₂.obj (.of F R)
  /-- `kerHom` is natural in `L`-algebra maps. -/
  kerHom_natural : ∀ (R S : Type u) [CommRing R] [Algebra F R] [Algebra L R]
    [IsScalarTower F L R] [CommRing S] [Algebra F S] [Algebra L S] [IsScalarTower F L S]
    (f : R →ₐ[L] S) (g : G₁.obj (.of F R)),
    kerHom S ((G₁.map (CommAlgCat.ofHom (f.restrictScalars F))).hom g) =
      (G₂.map (CommAlgCat.ofHom (f.restrictScalars F))).hom (kerHom R g)
  /-- `φ` restricts to `kerHom` on `G₁(L)`. -/
  comm_inl : ∀ g, toMonoidHom (E₁.seq.inl g) = E₂.seq.inl (kerHom L g)
  /-- `φ` lies over `Γ`. -/
  comm_rightHom : ∀ e, E₂.seq.rightHom (toMonoidHom e) = E₁.seq.rightHom e

/-- A morphism `φ → φ'` of homomorphisms: `g ∈ G₂(L)` with `φ' = ad(g) ∘ φ`, both on `E₁` and on
the kernel parts (on `R`-points through the image `g_R` of `g` in `G₂(R)`).
See more: milne-intro-shimura-varieties, p. 135, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered
  (p.362, following the definition of cl(E)).
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
structure Hom.TwoCell {E₁ : GaloisGroupExtension L G₁} {E₂ : GaloisGroupExtension L G₂}
    (φ φ' : E₁.Hom E₂) where
  /-- The conjugating element `g ∈ G₂(L)`. -/
  g : G₂.obj (.of F L)
  /-- `φ' e = g φ(e) g⁻¹`. -/
  conj : ∀ e, φ'.toMonoidHom e = E₂.seq.inl g * φ.toMonoidHom e * (E₂.seq.inl g)⁻¹
  /-- `φ'.kerHom R x = g_R φ.kerHom(x) g_R⁻¹` for every `L`-algebra `R`, `g_R` the image of `g`. -/
  conj_kerHom : ∀ (R : Type u) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R]
    (x : G₁.obj (.of F R)), φ'.kerHom R x =
      (G₂.map (CommAlgCat.ofHom ((Algebra.ofId L R).restrictScalars F))).hom g * φ.kerHom R x *
        ((G₂.map (CommAlgCat.ofHom ((Algebra.ofId L R).restrictScalars F))).hom g)⁻¹

end GaloisGroupExtension

namespace AffineExtension

variable {L} {G₁ G₂ : CommAlgCat.{u} F ⥤ GrpCat.{u}}

/-- A homomorphism `E₁ → E₂` of affine extensions: a homomorphism of the underlying extensions.
See more: milne-intro-shimura-varieties, p. 135, prose.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered
  (p.362, following the definition of cl(E)).
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
abbrev Hom (E₁ : AffineExtension L G₁) (E₂ : AffineExtension L G₂) :=
  E₁.toGaloisGroupExtension.Hom E₂.toGaloisGroupExtension

variable (L)

/-- The split affine extension `E_G` of an algebraic group `G`: the semidirect product
`G(L) ⋊ Gal(L/F)`, with `Gal(L/F)` acting on `G(L)` through its action on `L`.
See more: milne-intro-shimura-varieties, p. 135.
Catalogue: nt-def-galois-gerbe-langlands-rapoport. -/
def split (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) : AffineExtension L G where
  E := G.obj (.of F L) ⋊[AlgebraicGroup.galoisAut L G] (L ≃ₐ[F] L)
  seq := SemidirectProduct.toGroupExtension _
  natural σ := ⟨SemidirectProduct.inr σ, SemidirectProduct.rightHom_inr σ, fun g => by
    rw [SemidirectProduct.toGroupExtension_inl, ← map_inv, ← SemidirectProduct.inl_aut]⟩
  isAffine := ⟨⊥, (IntermediateField.botEquiv F L).symm.toLinearEquiv.finiteDimensional,
    SemidirectProduct.inr.comp (Subgroup.subtype _), fun σ => SemidirectProduct.rightHom_inr _⟩

/-- The split affine extension `E_V = GL(V)(L) ⋊ Γ`.
See more: milne-intro-shimura-varieties, p. 135, prose.
Catalogue: nt-con-the-split-affine-extension-e-v-of-gl-v. -/
abbrev splitGL (V : Type u) [AddCommGroup V] [Module F V] : AffineExtension L
    (AlgebraicGroup.generalLinear (F := F) V) :=
  split L (AlgebraicGroup.generalLinear V)

end AffineExtension

namespace GaloisGroupExtension

variable {L} [Normal F L] (F' L' : Type u) [Field F'] [Field L'] [Algebra F F'] [Algebra F' L']
  [Algebra F L'] [IsScalarTower F F' L'] [Algebra L L'] [IsScalarTower F L L']
  {T : CommAlgCat.{u} F ⥤ CommGrpCat.{u}}
  (E : GaloisGroupExtension L (T ⋙ forget₂ CommGrpCat GrpCat))

/-- The restriction `Γ' = Aut_{F'}(L') → Γ = Aut_F(L)`, `σ ↦ σ|_L` (for `Γ_l ↪ Γ`).
See more: milne-intro-shimura-varieties, p. 138.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered subsection (p. 364).
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
def galoisRestrict : (L' ≃ₐ[F'] L') →* (L ≃ₐ[F] L) :=
  (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom F)

/-- The pull-back `E ×_Γ Γ'` of `E` along `Γ' → Γ`.
See more: milne-intro-shimura-varieties, p. 138.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered subsection (p. 364).
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
def pullback : Subgroup (E.E × (L' ≃ₐ[F'] L')) :=
  MonoidHom.eqLocus (E.seq.rightHom.comp (MonoidHom.fst _ _))
    ((galoisRestrict (L := L) F' L').comp (MonoidHom.snd _ _))

/-- The kernel map `T(L) → T(L')` induced by `L → L'`.
See more: milne-intro-shimura-varieties, p. 138.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered subsection (p. 364).
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
def localKerMap : (T ⋙ forget₂ CommGrpCat GrpCat).obj (.of F L) →*
    (T ⋙ forget₂ CommGrpCat GrpCat).obj (.of F L') :=
  ((T ⋙ forget₂ CommGrpCat GrpCat).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom F L L'))).hom

/-- `T(L') ⋊ (E ×_Γ Γ')`, the pull-back acting on `T(L')` through `Γ'`.
See more: milne-intro-shimura-varieties, p. 138.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered subsection (p. 364).
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
abbrev localSemidirect : Type u :=
  (T ⋙ forget₂ CommGrpCat GrpCat).obj (.of F L') ⋊[((AlgebraicGroup.galoisAut L'
    (T ⋙ forget₂ CommGrpCat GrpCat)).comp (AlgEquiv.restrictScalarsHom F)).comp
    ((MonoidHom.snd _ _).comp (E.pullback F' L').subtype)] E.pullback F' L'

/-- The local form `E(l)`: the push-out of `E ×_Γ Γ'` along `T(L) → T(L')`, the quotient of
`T(L') ⋊ (E ×_Γ Γ')` by the `(φ(a)⁻¹, ι(a))`; `P(l)` is `P.localForm ℚ_l ℚ_lᵃ`.
See more: milne-intro-shimura-varieties, p. 138.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered (p. 364).
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
abbrev localForm : Type u :=
  E.localSemidirect F' L' ⧸ Subgroup.normalClosure {x : E.localSemidirect F' L' |
    ∃ a, x.left = (localKerMap (L := L) (T := T) L' a)⁻¹ ∧
      (x.right : E.E × (L' ≃ₐ[F'] L')) = (E.seq.inl a, 1)}

/-- The kernel inclusion `T(L') → E(l)`.
See more: milne-intro-shimura-varieties, p. 138.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered (p. 364).
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
def localInl : (T ⋙ forget₂ CommGrpCat GrpCat).obj (.of F L') →* E.localForm F' L' :=
  (QuotientGroup.mk' _).comp SemidirectProduct.inl

/-- The push-out map `E ×_Γ Γ' → E(l)`.
See more: milne-intro-shimura-varieties, p. 138.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered (p. 364).
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
def localOfPullback : E.pullback F' L' →* E.localForm F' L' :=
  (QuotientGroup.mk' _).comp SemidirectProduct.inr

/-- The projection `E(l) → Γ'`.
See more: milne-intro-shimura-varieties, p. 138.
See more: clay-harmonic-analysis-trace-formula, §15, unnumbered (p. 364).
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
def localProj : E.localForm F' L' →* (L' ≃ₐ[F'] L') :=
  QuotientGroup.lift _ ((MonoidHom.snd _ _).comp ((E.pullback F' L').subtype.comp
    SemidirectProduct.rightHom)) (Subgroup.normalClosure_le_normal (by
      rintro x ⟨a, -, h⟩
      simp only [Functor.comp_obj, SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.coe_comp,
        MonoidHom.coe_snd, Subgroup.coe_subtype, SemidirectProduct.rightHom_eq_right,
        Function.comp_apply, h]))

end GaloisGroupExtension
