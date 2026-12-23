import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Coefficients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagsAt

/-!
# Direct images for the strands of one edge

If an index is split off a strand of a web, then every class is a combination of the powers of the
class of this index. The highest coefficient is the direct image for a bundle of projective spaces.
If all strands of an edge are split, then the constant coefficient is a left inverse of the inverse
image.

## Main definitions

* `WebsterWilliamson.QuotientStack.FlagTheory.splitImage`: the highest coefficient for one index.
* `WebsterWilliamson.QuotientStack.FlagTheory.constantTerm`: the constant coefficient for all
  strands of an edge.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.splitImage_map`,
  `WebsterWilliamson.QuotientStack.FlagTheory.constantTerm_map`: these maps are natural.
-/

open CategoryTheory Soergel

noncomputable section

universe w

namespace WebsterWilliamson

variable {N : ℕ}

/-- The exponents of the monomials of a basis depend on the blocks alone. -/
theorem blockExponents_congr {ι κ : Type*} {c : Fin N → ι} {c' : Fin N → κ}
    (h : ∀ i j, c i = c j ↔ c' i = c' j) : blockExponents c = blockExponents c' := by
  ext e
  simp only [mem_blockExponents, earlierCount]
  congr! 7
  exact h _ _

namespace Web

variable (W : Web N) (x : W.Edge)

instance [h : Finite W.Edge] {p : Fin N} : Finite (W.splitOff x p).Edge :=
  h

/-- The number of the indices in the strand of an index on an edge. -/
def strandSize (p : Fin N) : ℕ :=
  (Finset.univ.filter fun i ↦ W.edge x i = W.edge x p).card

theorem strandSize_pos (p : Fin N) : 0 < W.strandSize x p :=
  Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

end Web

namespace QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R)

theorem coefficient_map_of_eq {S S' U U' : QuotientStack k} {φ : Map S S'} {hφ : φ.IsSmooth}
    {χ : Character S} {n n' : ℕ} {h : Function.Bijective (T.powerSum hφ χ n)} {ψ : Map U U'}
    {hψ : ψ.IsSmooth} {χ' : Character U} (h' : Function.Bijective (T.powerSum hψ χ' n'))
    (hn : n = n') {f : T.H S →ₗ[R] T.H U} {f' : T.H S' →ₗ[R] T.H U'}
    (hf : ∀ y, f (T.pull hφ y) = T.pull hψ (f' y)) (hf' : ∀ x, f (T.mul χ x) = T.mul χ' (f x))
    {i : Fin n} {i' : Fin n'} (hi : (i : ℕ) = i') (x : T.H S) :
    coefficient h' i' (f x) = f' (coefficient h i x) := by
  subst hn
  obtain rfl := Fin.ext hi
  exact coefficient_map (h := h) h' f.toAddMonoidHom f'.toAddMonoidHom hf hf' i x

section

variable (W : Web N) [Finite W.Vertex] [Finite W.Edge] (x : W.Edge) (p : Fin N)

theorem bijective_powerSum_fromSplitOff : Function.Bijective (T.powerSum
    (W.isSplit_fromSplitOff x p).isSmooth (W.isSplit_fromSplitOff x p).character
      (W.strandSize x p)) :=
  (funext (T.powerSum_apply _ _)) ▸ T.bijective_split (W.isSplit_fromSplitOff x p)

/-- The direct image for the bundle of projective spaces that forgets an index which is split off:
the coefficient of the highest power of the class of the index. -/
def splitImage : T.H ((W.splitOff x p).stack k) →ₗ[R] T.H (W.stack k) :=
  coefficient (T.bijective_powerSum_fromSplitOff W x p)
    ⟨_, Nat.sub_lt (W.strandSize_pos x p) one_pos⟩

/-- The constant coefficient with respect to the classes of the strands of an edge. -/
def constantTerm : T.H ((W.flagsAt {x}).stack k) →ₗ[R] T.H (W.stack k) :=
  LinearMap.proj (⟨0, by simp [mem_blockExponents]⟩ : blockExponents (W.edge x)) ∘ₗ
    (LinearEquiv.ofBijective _ (T.bijective_edgeMap (W := W) (x₀ := x) rfl)).symm.toLinearMap

end

variable {V W : Web N} [Finite V.Vertex] [Finite V.Edge] [Finite W.Vertex] [Finite W.Edge]
  {x : W.Edge} {x' : V.Edge}

/-- The direct image for the strand of an index is natural. -/
theorem splitImage_map {p p' : Fin N} (hn : W.strandSize x p = V.strandSize x' p')
    {f : T.H ((W.splitOff x p).stack k) →ₗ[R] T.H ((V.splitOff x' p').stack k)}
    {g : T.H (W.stack k) →ₗ[R] T.H (V.stack k)}
    (h₁ : ∀ y, f (T.pull (W.isSplit_fromSplitOff x p).isSmooth y) =
      T.pull (V.isSplit_fromSplitOff x' p').isSmooth (g y))
    (h₂ : ∀ y, f (T.mul (W.isSplit_fromSplitOff x p).character y) =
      T.mul (V.isSplit_fromSplitOff x' p').character (f y)) (y) :
    T.splitImage V x' p' (f y) = g (T.splitImage W x p y) :=
  T.coefficient_map_of_eq _ hn h₁ h₂ (congrArg (· - 1) hn) y

theorem constantTerm_edgeMap {E : Finset (Fin N → ℕ)} (hE : E = blockExponents (W.edge x))
    (h₀ : 0 ∈ E) (z : E → T.H (W.stack k)) :
    T.constantTerm W x (T.edgeMap W x E z) = z ⟨0, h₀⟩ := by
  subst hE
  exact congrFun ((LinearEquiv.ofBijective _ (T.bijective_edgeMap rfl)).symm_apply_apply z) _

/-- The constant coefficient is natural. -/
theorem constantTerm_map (hE : blockExponents (W.edge x) = blockExponents (V.edge x'))
    {f : T.H ((W.flagsAt {x}).stack k) →ₗ[R] T.H ((V.flagsAt {x'}).stack k)}
    {g : T.H (W.stack k) →ₗ[R] T.H (V.stack k)}
    (h₁ : ∀ y, f (T.pull (W.isSmooth_fromFlagsAt _ k) y) =
      T.pull (V.isSmooth_fromFlagsAt _ k) (g y))
    (h₂ : ∀ i y, f (T.mul (W.edgeCharacter k x i) y) = T.mul (V.edgeCharacter k x' i) (f y)) (y) :
    T.constantTerm V x' (f y) = g (T.constantTerm W x y) := by
  obtain ⟨z, rfl⟩ := (T.bijective_edgeMap rfl).2 y
  have h₀ : 0 ∈ blockExponents (W.edge x) := by simp [mem_blockExponents]
  rw [T.map_edgeMap h₁ h₂, T.constantTerm_edgeMap hE h₀, T.constantTerm_edgeMap rfl h₀]

/-- Products with classes of the web before the index is split off. -/
theorem splitImage_mul {p : Fin N} {χ : Character (W.stack k)}
    {χ' : Character ((W.splitOff x p).stack k)}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : ((W.splitOff x p).stack k).Group A),
      χ.value A (((W.fromSplitOff x p).map k).onGroup A g) = χ'.value A g) (y) :
    T.splitImage W x p (T.mul χ' y) = T.mul χ (T.splitImage W x p y) :=
  T.splitImage_map rfl (fun y ↦ (T.pull_mul _ h y).symm)
    (fun y ↦ LinearMap.congr_fun (T.commute _ _).eq y) y

/-- Products with classes of the web before the strands are split. -/
theorem constantTerm_mul {χ : Character (W.stack k)} {χ' : Character ((W.flagsAt {x}).stack k)}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : ((W.flagsAt {x}).stack k).Group A),
      χ.value A (((W.fromFlagsAt {x}).map k).onGroup A g) = χ'.value A g) (y) :
    T.constantTerm W x (T.mul χ' y) = T.mul χ (T.constantTerm W x y) :=
  T.constantTerm_map rfl (fun y ↦ (T.pull_mul _ h y).symm)
    (fun _ y ↦ LinearMap.congr_fun (T.commute _ _).eq y) y

end QuotientStack.FlagTheory

end WebsterWilliamson
