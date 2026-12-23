/-
Shadow state sums in pointed categories.
-/
import Canon.Lemmas.CraneYetter.PointedBasis
import Canon.Lemmas.TensorCat.Shadow.PointedSymbol
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# Shadow state sums in pointed categories

With all spaces of germs at most one-dimensional there is at most one state, and the vectors of
the germs are scalars.

* `Geometry.SimplicialComplex.PointedShadow.scalar_recast`,
  `Geometry.SimplicialComplex.PointedShadow.scalar_dualGermVector`: scalars of moved and of dual
  vectors.
* `Geometry.SimplicialComplex.PointedShadow.uniqueStates`: the one state of an admissible
  colouring.
-/

noncomputable section

namespace Geometry.SimplicialComplex.PointedShadow

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed

universe u v

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k} {ι : Type*}
  (V : ι → Pointed b)

/-- Three legs admit a nonzero vector. -/
def IsAdmissible (x y z : ι × Bool) : Prop :=
  (0 : G) = (legObj V x).deg + ((legObj V y).deg + (legObj V z).deg)

theorem scalar_recast {x y z x' y' z' : ι × Bool} (hx : x = x') (hy : y = y') (hz : z = z')
    (f : multiplicitySpace V x y z) :
    scalar (recast V f : multiplicitySpace V x' y' z') = scalar f := by
  subst hx hy hz
  simp [recast]

theorem nonempty_index {x y z : ι × Bool} (h : IsAdmissible V x y z) {κ : Type*}
    (B : Module.Basis κ k (multiplicitySpace V x y z)) : Nonempty κ := by
  by_contra hκ
  rw [not_nonempty_iff] at hκ
  have : Subsingleton (multiplicitySpace V x y z) := B.repr.toEquiv.subsingleton
  have h1 := congrArg scalar (Subsingleton.elim
    (ofScalar 1 h : multiplicitySpace V x y z) 0)
  exact one_ne_zero (α := k) h1

theorem scalar_basis_ne_zero {x y z : ι × Bool} {κ : Type*}
    (B : Module.Basis κ k (multiplicitySpace V x y z)) (i : κ) : scalar (B i) ≠ 0 := fun h =>
  B.ne_zero i (Pointed.hom_ext h)

theorem deg_negLeg (ℓ : ι × Bool) : (legObj V (negLeg ℓ)).deg = -(legObj V ℓ).deg := by
  obtain ⟨i, _ | _⟩ := ℓ
  · show (V i).deg = -(-(V i).deg)
    simp
  · rfl

theorem capFactor_ne_zero (t : G → kˣ) (ℓ : ι × Bool) : capFactor V t ℓ ≠ 0 := by
  unfold capFactor
  split_ifs
  · exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  · exact one_ne_zero

open Classical in
/-- The dual vector is the inverse of the vector and of its three caps. -/
theorem scalar_dualGermVector (t : G → kˣ) {x y z : ι × Bool} (h : IsAdmissible V x y z)
    {κ : Type*} (B : Module.Basis κ k (multiplicitySpace V x y z)) (i : κ) :
    scalar (dualGermVector k (autOfUnits (b := b) t) V B i) =
      (scalar (B i) * (capFactor V t x * capFactor V t y * capFactor V t z))⁻¹ := by
  have := CraneYetter.subsingleton_index_pointed B
  set c := scalar (B i) * (capFactor V t x * capFactor V t y * capFactor V t z) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (scalar_basis_ne_zero V B i)
    (mul_ne_zero (mul_ne_zero (capFactor_ne_zero V t x) (capFactor_ne_zero V t y))
      (capFactor_ne_zero V t z))
  have h' : (0 : G) = (legObj V (negLeg z)).deg +
      ((legObj V (negLeg y)).deg + (legObj V (negLeg x)).deg) := by
    rw [deg_negLeg, deg_negLeg, deg_negLeg,
      show -(legObj V z).deg + (-(legObj V y).deg + -(legObj V x).deg) =
        -((legObj V x).deg + ((legObj V y).deg + (legObj V z).deg)) by abel, ← h, neg_zero]
  have key : ∀ g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x),
      multiplicityPairing k (autOfUnits (b := b) t) V (B i) g = c * scalar g := fun g => by
    rw [multiplicityPairing_eq, hc]
    ring
  have hex : ∃! g, ∀ j, multiplicityPairing k (autOfUnits (b := b) t) V (B j) g =
      if j = i then 1 else 0 := by
    refine ⟨ofScalar c⁻¹ h', fun j => ?_, fun g hg => ?_⟩
    · rw [Subsingleton.elim j i, key, if_pos rfl]
      exact mul_inv_cancel₀ hc0
    · have := hg i
      rw [key, if_pos rfl] at this
      apply Pointed.hom_ext
      exact eq_inv_of_mul_eq_one_right this
  unfold dualGermVector
  split_ifs with hd
  swap
  · exact absurd (by convert hex) hd
  have := hd.choose_spec.1 i
  rw [key, if_pos rfl] at this
  exact eq_inv_of_mul_eq_one_right this

/-- The factor of the transposition of the first two of three legs. -/
def firstFactor (r : ι → k) (x y z : ι × Bool) : k :=
  r x.1 * r y.1 / r z.1 * b.toFun (legObj V x).deg (legObj V y).deg

/-- The factor of the transposition of the last two of three legs. -/
def lastFactor (r : ι → k) (x y z : ι × Bool) : k :=
  r y.1 * r z.1 / r x.1 * b.toFun (legObj V y).deg (legObj V z).deg

/-- The factor by which a listing changes into another. -/
def relistFactor {n : ℕ} (r : ι → k) (L : Fin n → ι × Bool) (a c : Fin 3 → Fin n) : k :=
  if c = a then 1
  else if c = ![a 1, a 0, a 2] then firstFactor V r (L (a 0)) (L (a 1)) (L (a 2))
  else if c = ![a 0, a 2, a 1] then lastFactor V r (L (a 0)) (L (a 1)) (L (a 2))
  else if c = ![a 1, a 2, a 0] then
    lastFactor V r (L (a 1)) (L (a 0)) (L (a 2)) * firstFactor V r (L (a 0)) (L (a 1)) (L (a 2))
  else if c = ![a 2, a 0, a 1] then
    firstFactor V r (L (a 0)) (L (a 2)) (L (a 1)) * lastFactor V r (L (a 0)) (L (a 1)) (L (a 2))
  else firstFactor V r (L (a 1)) (L (a 2)) (L (a 0)) *
    (lastFactor V r (L (a 1)) (L (a 0)) (L (a 2)) *
      firstFactor V r (L (a 0)) (L (a 1)) (L (a 2)))

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ε : T.RegionOrientation} {F : T.GermFrame} {col : Finset E → ι}

/-- The one state of a colouring that is admissible at all germs. -/
@[instance_reducible]
def uniqueStates (h : ∀ e : FirstEnds F, IsAdmissible V
      (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 0))
      (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 1))
      (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 2))) :
    Unique (EdgeStates k V ε F col) :=
  have : ∀ e : FirstEnds F,
      Subsingleton (Module.Free.ChooseBasisIndex k (germSpace V ε F col e.1.1 e.1.2)) := fun e =>
    CraneYetter.subsingleton_index_pointed (Module.Free.chooseBasis k _)
  { default := fun e => (nonempty_index V (h e) (Module.Free.chooseBasis k _)).some
    uniq := fun _ => Subsingleton.elim _ _ }

theorem scalar_germVector_first (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (r : ι → k)
    (s : EdgeStates k V ε F col) {w x : E} (h : T.IsSingularEdge w x ∧ F.isFirst w x) :
    scalar (germVector k θ V r ε F col s w x) =
      scalar (Module.Free.chooseBasis k (germSpace V ε F col w x) (s ⟨(w, x), h⟩)) := by
  rw [germVector, dif_pos h]

theorem scalar_germVector_second (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (r : ι → k)
    (s : EdgeStates k V ε F col) {w x : E} (hn : ¬(T.IsSingularEdge w x ∧ F.isFirst w x))
    (h : T.IsSingularEdge x w ∧ F.isFirst x w) :
    germVector k θ V r ε F col s w x =
      relist k V r (germLeg ε col w x) ![F.side x w 2, F.side x w 1, F.side x w 0] (F.side w x)
        (recast V (dualGermVector k θ V (Module.Free.chooseBasis k (germSpace V ε F col x w))
          (s ⟨(x, w), h⟩))) := by
  rw [germVector, dif_neg hn, dif_pos h]

/-- A listing changed into a reordering of it. -/
theorem scalar_relist {n : ℕ} (r : ι → k) (pt : Fin n → E) (hpt : Function.Injective pt)
    (leg : E → ι × Bool) (L : Fin n → ι × Bool) (hL : ∀ i, leg (pt i) = L i)
    (a c : Fin 3 → Fin n) (hc : c ∈ [a, ![a 1, a 0, a 2], ![a 0, a 2, a 1], ![a 1, a 2, a 0],
      ![a 2, a 0, a 1], ![a 2, a 1, a 0]]) {p q : Fin 3 → E} (hp : p = pt ∘ a) (hq : q = pt ∘ c)
    (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    scalar (relist k V r leg p q f) = relistFactor V r L a c * scalar f := by
  subst hp hq
  have e : ∀ i j l : Fin 3, (pt ∘ c = ![(pt ∘ a) i, (pt ∘ a) j, (pt ∘ a) l]) ↔
      c = ![a i, a j, a l] := by
    intro i j l
    constructor
    · intro h
      funext m
      apply hpt
      have := congrFun h m
      fin_cases m <;> simpa using this
    · rintro rfl
      funext m
      fin_cases m <;> rfl
  have e₀ : pt ∘ c = pt ∘ a ↔ c = a := hpt.comp_left.eq_iff
  unfold relist relistFactor
  simp only [e, e₀]
  split_ifs with h₁ h₂ h₃ h₄ h₅
  · subst h₁
    rw [scalar_recast V rfl rfl rfl, one_mul]
  · subst h₂
    refine (scalar_recast V rfl rfl rfl _).trans ?_
    rw [scalar_swapFirst]
    simp only [firstFactor, Function.comp, hL, mul_assoc]
  · subst h₃
    refine (scalar_recast V rfl rfl rfl _).trans ?_
    rw [scalar_swapLast]
    simp only [lastFactor, Function.comp, hL, mul_assoc]
  · subst h₄
    refine (scalar_recast V rfl rfl rfl _).trans ?_
    rw [scalar_swapLast, scalar_swapFirst]
    simp only [firstFactor, lastFactor, Function.comp, hL, mul_assoc]
  · subst h₅
    refine (scalar_recast V rfl rfl rfl _).trans ?_
    rw [scalar_swapFirst, scalar_swapLast]
    simp only [firstFactor, lastFactor, Function.comp, hL, mul_assoc]
  · have h6 : c = ![a 2, a 1, a 0] := by simpa [h₁, h₂, h₃, h₄, h₅] using hc
    subst h6
    refine (scalar_recast V rfl rfl rfl _).trans ?_
    rw [scalar_swapFirst, scalar_swapLast, scalar_swapFirst]
    simp only [firstFactor, lastFactor, Function.comp, hL, mul_assoc]

/-- A finite product over the vertices of one valence of a triangle model. -/
theorem finprod_valence {n : ℕ} {M : Type*} [CommMonoid M] 
    (S : Finset (Fin n)) (p : (Fin n →₀ ℝ) → Prop) (pt : Fin n → Fin n →₀ ℝ)
    (hpt : Function.Injective pt) (hp : ∀ w, p w ↔ ∃ i ∈ S, pt i = w) (f : (Fin n →₀ ℝ) → M) :
    ∏ᶠ w : {w // p w}, f w = ∏ i ∈ S, f (pt i) := by
  classical
  refine (finprod_subtype_eq_finprod_cond (f := f) p).trans ?_
  rw [show ∏ i ∈ S, f (pt i) = ∏ w ∈ S.image pt, f w from
      (Finset.prod_image fun a _ c _ h => hpt h).symm]
  exact finprod_cond_eq_prod_of_cond_iff _ fun {w} _ => by simp [hp, Finset.mem_image]

end Geometry.SimplicialComplex.PointedShadow
