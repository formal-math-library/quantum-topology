/-
Crossings of undecorated pieces and their decoration.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricFillPath
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SlopeFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Uniqueness.Induction

/-!
# Crossings before decoration

The geometry of a crossing, connected pieces filled along slopes and glued, does not depend on
the decorations.  It is a crossing of the plain system, in which every such filling and every
linear gluing compares; a crossing of a decorated system follows when decorations exist and compare
along every filling along a slope and every linear gluing.

## Main definitions

* `SeibergWitten.TorsionSide.Comparison.plain`: connected pieces, nothing to compare.
* `SeibergWitten.TorsionSide.Valuation.Crossing.comap`: a crossing of renamed pieces.
* `SeibergWitten.TorsionSide.Comparison.IsComplete.crossing`: a plain crossing decorated.
-/

open scoped Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

universe u v w

/-- A crossing of pieces named through a map is one of the names. -/
def Valuation.Crossing.comap {𝒯 : TorusSystem.{u, v, w}} {D D' : Type*} {piece : D → 𝒯.Piece}
    {cls : ∀ d, 𝒯.H (piece d) →+ ℤ} (φ : D' → D) {d d' d₀ : D'}
    (C : Valuation.Crossing piece cls (φ d) (φ d') (φ d₀)) :
    Valuation.Crossing (fun d => piece (φ d)) (fun d => cls (φ d)) d d' d₀ :=
  { C with }

end SeibergWitten.TorsionSide

namespace SeibergWitten.TorsionSide.Comparison

attribute [local instance] TorusSystem.addCommGroupH

/-- Connected pieces without decorations: fillings along slopes and linear gluings
compare. -/
def plain : Comparison where
  Base E := PLift (ConnectedSpace E.carrier)
  IsFillComparison _ _ f _ _ := f.IsSlopeStandard
  IsGlueComparison _ _ _ g _ _ := g.IsLinear

variable (K : Comparison)

/-- Decorations exist on connected pieces and compare along all fillings along slopes and all
linear gluings. -/
structure IsComplete : Prop where
  nonempty_base : ∀ E : TorusManifold, ConnectedSpace E.carrier → Nonempty (K.Base E)
  exists_fill : ∀ {E M : TorusManifold} (b : K.Base E) (b' : K.Base M) (f : TorusFilling E M),
    f.IsSlopeStandard → ∃ (s : M.H) (σ : ℤˣ), K.IsFillComparison b b' f s σ
  exists_glue : ∀ {E₁ E₂ M : TorusManifold} (b₁ : K.Base E₁) (b₂ : K.Base E₂) (b : K.Base M)
    (g : TorusGluing E₁ E₂ M), g.IsLinear →
      ∃ (s : M.H) (σ : ℤˣ), K.IsGlueComparison b₁ b₂ b g s σ

variable {K}

/-- A chosen decoration of a plain piece. -/
def IsComplete.decoratedPiece (hK : K.IsComplete) (P : (geometricSystem plain).Piece) :
    (geometricSystem K).Piece :=
  ⟨P.manifold, (hK.nonempty_base _ P.base.down).some⟩

/-- A plain filling, decorated. -/
def IsComplete.fill (hK : K.IsComplete) {E M : (geometricSystem plain).Piece}
    (b : K.Base E.manifold) (b' : K.Base M.manifold) (f : (geometricSystem plain).Filling E M) :
    (geometricSystem K).Filling (K.piece E.manifold b) (K.piece M.manifold b') :=
  ⟨f.filling, (hK.exists_fill b b' f.filling f.isComparison).choose,
    (hK.exists_fill b b' f.filling f.isComparison).choose_spec.choose,
    (hK.exists_fill b b' f.filling f.isComparison).choose_spec.choose_spec⟩

/-- A plain slope filling, decorated. -/
def IsComplete.slopeFilling (hK : K.IsComplete) {Z : (geometricSystem plain).Piece}
    {π : (geometricSystem plain).H Z →+ ℤ × (ℤ × ℤ)} {slope : ℤ × ℤ →+ ℤ}
    (S : Valuation.SlopeFilling (𝒯 := geometricSystem plain) Z π slope) :
    Valuation.SlopeFilling (𝒯 := geometricSystem K) (hK.decoratedPiece Z) π slope where
  piece := hK.decoratedPiece S.piece
  filling := hK.fill (hK.decoratedPiece Z).base (hK.decoratedPiece S.piece).base S.filling
  proj := S.proj
  proj_comp := S.proj_comp
  coreSign := S.coreSign
  proj_core := S.proj_core
  isAdmissible := S.isAdmissible

variable {D : Type*} {piece : D → (geometricSystem plain).Piece}
  {cls : ∀ d, (geometricSystem plain).H (piece d) →+ ℤ} {d d' d₀ : D}

/-- **A plain crossing, decorated**, with given decorations of the three exteriors. -/
def IsComplete.crossing (hK : K.IsComplete) (b : ∀ d, K.Base (piece d).manifold)
    (C : Valuation.Crossing piece cls d d' d₀) :
    Valuation.Crossing (𝒯 := geometricSystem K) (fun d => K.piece (piece d).manifold (b d))
      cls d d' d₀ where
  Z := hK.decoratedPiece C.Z
  proj := C.proj
  nearlyAdmissible := C.nearlyAdmissible
  q := C.q
  q_ne_zero := C.q_ne_zero
  meridional := hK.slopeFilling C.meridional
  twisted := hK.slopeFilling C.twisted
  longitudinal := hK.slopeFilling C.longitudinal
  fillOld := hK.fill (hK.decoratedPiece C.meridional.piece).base (b d) C.fillOld
  cls_fillOld := C.cls_fillOld
  fillNew := hK.fill (hK.decoratedPiece C.twisted.piece).base (b d') C.fillNew
  cls_fillNew := C.cls_fillNew
  summed := hK.decoratedPiece C.summed
  summedCls := C.summedCls
  fillSmooth := hK.fill (hK.decoratedPiece C.longitudinal.piece).base
    (hK.decoratedPiece C.summed).base C.fillSmooth
  cls_fillSmooth := C.cls_fillSmooth
  band := hK.decoratedPiece C.band
  gluing :=
    ⟨C.gluing.gluing,
      (hK.exists_glue (b d₀) (hK.decoratedPiece C.band).base (hK.decoratedPiece C.summed).base
        C.gluing.gluing C.gluing.isComparison).choose,
      (hK.exists_glue _ _ _ C.gluing.gluing C.gluing.isComparison).choose_spec.choose,
      (hK.exists_glue _ _ _ C.gluing.gluing C.gluing.isComparison).choose_spec.choose_spec⟩
  cls_gluing := C.cls_gluing
  isAdmissible_smoothed := C.isAdmissible_smoothed
  isAdmissible_band := C.isAdmissible_band

end SeibergWitten.TorsionSide.Comparison

end
