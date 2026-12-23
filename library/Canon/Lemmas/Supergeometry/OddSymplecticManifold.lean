import Canon.Lemmas.Supergeometry.Antibracket
import Canon.Lemmas.Supergeometry.Germs
import Canon.Lemmas.Supergeometry.LocalIso

/-!
# Odd symplectic manifolds and hedgehog fibrations

## Main definitions

* `Supermanifold.OddSymplecticManifold`: graded manifolds with an odd symplectic form.
* `Supermanifold.OddSymplecticManifold.darboux`: superdomains with Darboux coordinates.
* `Supermanifold.OddSymplecticManifold.IsHedgehogFibration p`: the map `p` is a hedgehog fibration.
-/

open TopologicalSpace

noncomputable section

namespace Supermanifold

/-- A graded manifold with an odd symplectic form of degree `-1`. Near every point there are Darboux
coordinates `x_i`, `θ_i` of degrees `d_i` and `-1 - d_i`, where `d_i` is even. The form is given by
its bracket, and the grading by the derivation that multiplies a function of degree `d` by `d`. -/
structure OddSymplecticManifold where
  /-- The manifold; its functions have a parity. -/
  space : Supermanifold.{0}
  /-- The derivation that multiplies the functions of degree `d` by `d`. -/
  euler (U : Opens space.space) : space.functions U → space.functions U
  /-- The bracket of functions. -/
  bracket (U : Opens space.space) : space.functions U → space.functions U → space.functions U
  restrict_euler {U U' : Opens space.space} (h : U ≤ U') (a : space.functions U') :
    space.restrict h (euler U' a) = euler U (space.restrict h a)
  restrict_bracket {U U' : Opens space.space} (h : U ≤ U') (a b : space.functions U') :
    space.restrict h (bracket U' a b) = bracket U (space.restrict h a) (space.restrict h b)
  exists_darboux (y : space.space) : ∃ (m : ℕ) (W : Opens (EuclideanSpace ℝ (Fin m)))
    (f : Hom (superDomain m m W) space) (d : Fin m → ℤ), f.IsOpenEmbeddingOn ⊤ ∧ (∃ x, f x = y) ∧
      (∀ i, Even (d i)) ∧
      (∀ U a, f.pullback U (euler U a) = eulerField (V := openImage _) d (f.pullback U a)) ∧
      ∀ U a b, f.pullback U (bracket U a b) =
        antibracket (V := openImage _) (f.pullback U a) (f.pullback U b)

namespace OddSymplecticManifold

/-- The superdomain with Darboux coordinates `x_i`, `θ_i` of degrees `d_i` and `-1 - d_i`. -/
def darboux {m : ℕ} (d : Fin m → ℤ) (hd : ∀ i, Even (d i)) : OddSymplecticManifold where
  space := superDomain m m ⊤
  euler U := eulerField (V := openImage U) d
  bracket U := antibracket (V := openImage U)
  restrict_euler h a := (eulerField_grassmannRestrict (openImage_mono h) d a).symm
  restrict_bracket h a b := (antibracket_grassmannRestrict (openImage_mono h) a b).symm
  exists_darboux y := ⟨m, ⊤, .id _, d, isOpenEmbeddingOn_id ⊤, ⟨y, rfl⟩, hd, fun _ _ => rfl,
    fun _ _ _ => rfl⟩

variable {Y Y' F : OddSymplecticManifold}

/-- The map `f` on an open part of `Y` preserves degrees and brackets. -/
def IsPoisson {U : Opens Y.space.space} (f : Hom (Y.space.sub U) F.space) : Prop :=
  (∀ V a, f.pullback V (F.euler V a) = Y.euler _ (f.pullback V a)) ∧
    ∀ V a b, f.pullback V (F.bracket V a b) = Y.bracket _ (f.pullback V a) (f.pullback V b)

/-- The map `g` is a symplectomorphism. -/
def IsSymplectomorphism (g : Hom F.space F.space) : Prop :=
  IsPoisson (g.comp (F.space.incl ⊤)) ∧ ∃ k, g.comp k = .id F.space ∧ k.comp g = .id F.space

/-- The map `g` is connected to the identity by a smooth path `H` of symplectomorphisms. Here `Z` is
the product of `F` and the line with the coordinate `t`. -/
def IsIsotopicToId (g : Hom F.space F.space) : Prop :=
  ∃ (Z : Supermanifold.{0}) (t : Z.functions ⊤) (q H : Hom Z F.space),
    (Z.functions ⊤).parity t = t ∧
    (∀ (T : Supermanifold.{0}) (r : T.functions ⊤) (k : Hom T F.space),
      (T.functions ⊤).parity r = r → ∃! h : Hom T Z, h.onGlobal t = r ∧ q.comp h = k) ∧
    ∀ (s : ℝ) (i : Hom F.space Z), i.onGlobal t = algebraMap ℝ _ s → q.comp i = .id F.space →
      IsSymplectomorphism (H.comp i) ∧ (s = 0 → H.comp i = .id F.space) ∧ (s = 1 → H.comp i = g)

/-- The part of `Y` over the open set `V` is the product of `V` and the odd symplectic manifold `F`,
with the projections `p` and `ψ`, and its form is the sum of the forms of the two factors. -/
structure IsTrivialization (p : Hom Y.space Y'.space) (V : Opens Y'.space.space)
    (ψ : Hom (Y.space.sub (V.comap p.toContinuousMap)) F.space) : Prop where
  isPoisson_left : IsPoisson (p.comp (Y.space.incl (V.comap p.toContinuousMap)))
  isPoisson_right : IsPoisson ψ
  bracket_eq_zero {V₁ V₂} (a : Y'.space.functions V₁) (b : F.space.functions V₂) :
    Y.bracket _ ((Y.space.sub _).restrict inf_le_left ((p.comp (Y.space.incl _)).pullback V₁ a))
      ((Y.space.sub _).restrict inf_le_right (ψ.pullback V₂ b)) = 0
  existsUnique (T : Supermanifold.{0}) (f : Hom T Y'.space) (g : Hom T F.space)
    (hf : ∀ t, f t ∈ V) : ∃! h : Hom T (Y.space.sub (V.comap p.toContinuousMap)),
      (p.comp (Y.space.incl _)).comp h = f ∧ ψ.comp h = g

/-- The map `p` is a **hedgehog fibration**: it is onto, and near every point of `Y'` the manifold
`Y` is a product with one odd symplectic manifold `F`, the fibre. Two such products differ near each
point by a symplectomorphism of `F` that is connected to the identity. -/
def IsHedgehogFibration (p : Hom Y.space Y'.space) : Prop :=
  Function.Surjective p.toContinuousMap ∧ ∃ (F : OddSymplecticManifold)
    (𝒜 : ∀ V : Opens Y'.space.space, Set (Hom (Y.space.sub (V.comap p.toContinuousMap)) F.space)),
    (∀ y, ∃ V, y ∈ V ∧ (𝒜 V).Nonempty) ∧ (∀ V, ∀ ψ ∈ 𝒜 V, IsTrivialization p V ψ) ∧
    ∀ V, ∀ ψ ∈ 𝒜 V, ∀ V', ∀ ψ' ∈ 𝒜 V', ∀ y ∈ V ⊓ V', ∃ (N : Opens Y'.space.space) (h : N ≤ V)
      (h' : N ≤ V') (g : Hom F.space F.space), y ∈ N ∧ IsIsotopicToId g ∧
        ψ'.comp (Y.space.inclusion (Opens.comap_mono _ h')) =
          g.comp (ψ.comp (Y.space.inclusion (Opens.comap_mono _ h)))

end OddSymplecticManifold

end Supermanifold
