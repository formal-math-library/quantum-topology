import Canon.AlgebraicGeometry.Moduli.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.AffineSpace

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.Moduli.Basic

/-- `R ↦ {E / R Weierstrass with Δ invertible}`, functorial by base change. -/
noncomputable def ellipticWeierstrass : CommRingCat.{u} ⥤ Type u where
  obj R := {W : WeierstrassCurve R // W.IsElliptic}
  map f := TypeCat.ofHom fun W =>
    ⟨W.1.map f.hom, by have := W.2; infer_instance⟩
  map_id R := by
    refine ConcreteCategory.hom_ext _ _ fun W => Subtype.ext ?_
    exact W.1.map_id
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun W => Subtype.ext ?_
    exact (W.1.map_map f.hom g.hom).symm

/-- Isomorphism of Weierstrass elliptic curves over `R` (a change of variables). -/
def isoRel (R : Type u) [CommRing R] : Setoid {W : WeierstrassCurve R // W.IsElliptic} :=
  (MulAction.orbitRel (WeierstrassCurve.VariableChange R) (WeierstrassCurve R)).comap Subtype.val

/-- The moduli problem of elliptic curves up to isomorphism on `ℚ`-schemes `T`: Weierstrass
curves over `Γ(T, 𝒪_T)` with invertible discriminant, `≈` a change of variables over `Γ(T)`.
Milne's moduli problem of elliptic curves over `k = ℚ`, with families restricted to those with a
global Weierstrass equation (every elliptic curve over a field has one).
Catalogue: nt-def-moduli-problem. -/
noncomputable def ellCurves :
    ModuliProblem.{0} (Over (Spec (CommRingCat.of ℚ))) where
  functor := (Over.forget _).op ⋙ Scheme.Γ ⋙ ellipticWeierstrass
  rel T := isoRel Γ(T.left, ⊤)
  map_rel := by
    rintro T S φ m m' ⟨C, hC⟩
    exact ⟨C.map (Scheme.Γ.map ((Over.forget _).op.map φ.op)).hom,
      (WeierstrassCurve.map_variableChange m'.1 C _).trans
        (congrArg (fun W : WeierstrassCurve Γ(S.left, ⊤) => W.map _) hC)⟩

/-- The affine line `𝔸¹_ℚ` as a `ℚ`-scheme. -/
noncomputable abbrev line : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝔸(PUnit; Spec (CommRingCat.of ℚ)) ↘ Spec (CommRingCat.of ℚ))

/-- The point `Spec ℚ` of the category of `ℚ`-schemes. -/
noncomputable abbrev ratPt : Over (Spec (CommRingCat.of ℚ)) := Over.mk (𝟙 _)

/-- The coordinate function `x` on `𝔸¹_ℚ`. -/
noncomputable abbrev lineCoord : Γ(line.left, ⊤) := AffineSpace.coord _ PUnit.unit

/-- The moduli problem of regular functions on `ℚ`-schemes: `M(T) = Γ(T, 𝒪_T)`, pulled back along
morphisms, with `≈` equality. Its `ℚ`-points are the rational numbers.
Catalogue: nt-def-moduli-problem. -/
noncomputable def functions : ModuliProblem.{0} (Over (Spec (CommRingCat.of ℚ))) where
  functor := (Over.forget _).op ⋙ Scheme.Γ ⋙ forget CommRingCat
  rel _ := ⟨Eq, eq_equivalence⟩
  map_rel := by
    intro T S φ m m' h
    change m = m' at h
    subst h
    rfl

/-- `ℚ`-morphisms `T ⟶ 𝔸¹_ℚ` are the regular functions on `T`, by `f ↦ f^*(x)`. -/
noncomputable def lineEquiv (T : Over (Spec (CommRingCat.of ℚ))) :
    (T ⟶ line) ≃ Γ(T.left, ⊤) where
  toFun f := f.left.appTop lineCoord
  invFun m := Over.homMk (AffineSpace.homOfVector T.hom fun _ => m)
    (AffineSpace.homOfVector_over _ _)
  left_inv f := by
    ext1
    apply AffineSpace.hom_ext
    · simpa using (Over.w f).symm
    · intro i
      cases i
      simp
  right_inv m := by simp

private lemma lineEquiv_comp {T S : Over (Spec (CommRingCat.of ℚ))} (φ : T ⟶ S) (f : S ⟶ line) :
    lineEquiv T (φ ≫ f) = functions.functor.map φ.op (lineEquiv S f) := by
  change (φ.left ≫ f.left).appTop lineCoord = φ.left.appTop (f.left.appTop lineCoord)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- `M(ℚ)/≈ ≃ 𝔸¹(ℚ)` for the problem of regular functions, `[m] ↦` the point `x = m`. -/
noncomputable def functionsEquiv : Quotient (functions.rel ratPt) ≃ (ratPt ⟶ line) where
  toFun := Quotient.lift (lineEquiv ratPt).symm fun _ _ h => congrArg _ h
  invFun v := Quotient.mk _ (lineEquiv ratPt v)
  left_inv q := by
    obtain ⟨m, rfl⟩ := Quotient.mk_surjective q
    exact congrArg (Quotient.mk _) ((lineEquiv ratPt).apply_symm_apply m)
  right_inv v := (lineEquiv ratPt).symm_apply_apply v

/-- The affine line `𝔸¹_ℚ`, with `α : [m] ↦ (x = m)`, is a solution of the moduli problem of
regular functions on `ℚ`-schemes (Milne's setting with `k = ℚ`, `pt = Spec ℚ`): a function `m` on
`T` gives the morphism `T ⟶ 𝔸¹` with `x ↦ m`, inducing `t ↦ α(m_t)`, and universality is read off
at the family `(𝔸¹, x)`. Milne's remark that a fine moduli variety is a coarse one, at the line.
Catalogue: nt-def-coarse-moduli-space. -/
noncomputable def lineSolution : functions.Solution ratPt line where
  α := functionsEquiv
  regular T m := ⟨(lineEquiv T).symm m, fun t => by
    change (lineEquiv ratPt).symm (functions.functor.map t.op m) = _
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [lineEquiv_comp]
    exact congrArg _ ((lineEquiv T).apply_symm_apply m).symm⟩
  universal Z β h := by
    obtain ⟨g, hg⟩ := h line lineCoord
    refine ⟨g, fun v => ?_⟩
    have e : lineEquiv ratPt v = functions.functor.map v.op lineCoord := by
      rw [← Category.comp_id v, lineEquiv_comp, Category.comp_id]
      rfl
    exact (congrArg (fun m => β (Quotient.mk _ m)) e).trans (hg v)

end NT.Witnesses.AlgebraicGeometry.Moduli.Basic
