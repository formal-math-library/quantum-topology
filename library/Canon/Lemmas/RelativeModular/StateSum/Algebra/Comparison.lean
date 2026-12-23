/-
The data of the state sum in the language of systems of 6j-symbols.
-/
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Symbol
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Copairing
import Canon.Lemmas.RelativeModular.StateSum.Basic.Theta

/-!
# Symbols, pairings and contractions of the state sum

The state sum is written with symmetrised vectors at the vertices of labelled graphs, theta
pairings and dual bases. At the families of vectors of coloured triangles these are the symbol
of the coloured tetrahedron, the pairing of opposite triangles and their contraction.

## Main results

* `RelativeModular.modifiedSixJ_eq_tetraSymbol`.
* `RelativeModular.thetaPairing_eq_trianglePairing`.
* `RelativeModular.triangleCovec_eq_sum_of_dual`: the change to other dual bases.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory StringDiagram

universe w₁ w v u

namespace RelativeModular

open PivotalCategoryB TensorCat TetrahedralLabelling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

attribute [local instance] leftDualPairing GenericEnd.pairing GenericEnd.pairing'

variable (hC : IsAmbidextrousSpherical k 𝒞 X d)

/-- The modified 6j-symbol of symmetrised vectors is the symbol of the coloured tetrahedron, when
at each face one of them is the component of the vector given for that face. -/
theorem modifiedSixJ_eq_tetraSymbol {L : TetrahedralLabelling C}
    {e : Fin 4 → Fin 4 → GenericEnd k 𝒞 X} (he : ∀ a b, a ≠ b → e b a = (e a b).flip)
    (hL : ∀ a b h, L.edgeEnd a b h =
      (e (TuraevViro.oppositeEdge a b).1 (TuraevViro.oppositeEdge a b).2).1)
    {x : ∀ τ, L.multiplicitySpace τ} (hx : L.IsSymmetrized x)
    (v : Fin 4 → TriangleVectors k 𝒞 X)
    (h : ∀ a, ∃ τ : alternatingGroup (Fin 4), τ.1 0 = a ∧ ∃ hrow : L.ends τ =
        [(e (τ.1 2) (τ.1 3)).1, (e (τ.1 1) (τ.1 2)).1, (e (τ.1 3) (τ.1 1)).1],
      x τ ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) hrow) =
        ((turnTriangles k 𝒞 X)^[frameShift τ] (v a)) (e (τ.1 2) (τ.1 3)) (e (τ.1 3) (τ.1 1))
          (e (τ.1 1) (τ.1 2))) :
    L.modifiedSixJ k (IsGenericSimple k 𝒞 X) d x = tetraSymbol hC e v := by
  let g := fun a b => e (TuraevViro.oppositeEdge a b).1 (TuraevViro.oppositeEdge a b).2
  have hg : ∀ a b, a ≠ b → g b a = (g a b).flip := fun a b h => by
    simp only [g, oppositeEdge_swap a b]
    exact he _ _ ((by decide : ∀ a b : Fin 4, a ≠ b →
      (TuraevViro.oppositeEdge a b).1 ≠ (TuraevViro.oppositeEdge a b).2) a b h)
  obtain rfl : L = graphLabelling g hg := by
    obtain ⟨edgeEnd, _⟩ := L
    obtain rfl : edgeEnd = fun a b _ => (g a b).1 := funext₃ hL
    rfl
  rw [tetraSymbol_eq_graphSymbol hC he hg fun _ _ => rfl, graphSymbol_eq]
  refine congrArg _ (funext fun σ => ?_)
  obtain ⟨τ, hτ, hrow, hval⟩ := h (σ.1 0)
  rw [hx.eq_carry (k := k) τ σ hτ.symm,
    (isSymmetrized_graphFamily g hg v).eq_carry (k := k) τ σ hτ.symm]
  refine congrArg _ ?_
  obtain ⟨h₁, h₂, h₃⟩ : TuraevViro.oppositeEdge (τ.1 0) (τ.1 1) = (τ.1 2, τ.1 3) ∧
      TuraevViro.oppositeEdge (τ.1 0) (τ.1 2) = (τ.1 3, τ.1 1) ∧
      TuraevViro.oppositeEdge (τ.1 0) (τ.1 3) = (τ.1 1, τ.1 2) :=
    (by decide +kernel : ∀ τ : alternatingGroup (Fin 4),
      TuraevViro.oppositeEdge (τ.1 0) (τ.1 1) = (τ.1 2, τ.1 3) ∧
      TuraevViro.oppositeEdge (τ.1 0) (τ.1 2) = (τ.1 3, τ.1 1) ∧
      TuraevViro.oppositeEdge (τ.1 0) (τ.1 3) = (τ.1 1, τ.1 2)) τ
  have key : ∀ (W : TriangleVectors k 𝒞 X) (a b c a' b' c' : GenericEnd k 𝒞 X), a = a' → b = b' →
      c = c' → ∀ (φ : 𝟙_ C ⟶ rowObj (endRow id [a.1, c.1, b.1]))
        (hr : [a.1, c.1, b.1] = [a'.1, c'.1, b'.1]),
      φ ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) hr) = W a' b' c' → φ = W a b c := by
    rintro W a b c _ _ _ rfl rfl rfl φ hr hφ
    exact (Category.comp_id φ).symm.trans hφ
  refine key _ _ _ _ _ _ _ (by simp only [h₁]) (by simp only [h₂]) (by simp only [h₃])
    (x τ) hrow ?_
  exact hval.trans (congrArg
    (fun a => ((turnTriangles k 𝒞 X)^[frameShift τ] (v a)) (e (τ.1 2) (τ.1 3))
      (e (τ.1 3) (τ.1 1)) (e (τ.1 1) (τ.1 2))) hτ.symm)

/-- The theta pairing of two vectors is the pairing of opposite triangles. -/
theorem thetaPairing_eq_trianglePairing {e₁ e₂ e₃ : C × Bool} (x y z : GenericEnd k 𝒞 X)
    (h₁ : e₁ = x.1) (h₂ : e₂ = z.1) (h₃ : e₃ = y.1)
    (φ : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (ψ : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]))
    (u v : TriangleVectors k 𝒞 X)
    (hu : u x y z = φ ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
      (by rw [h₁, h₂, h₃] : [e₁, e₂, e₃] = [x.1, z.1, y.1])))
    (hv : turnTriangles k 𝒞 X v y.flip x.flip z.flip =
      ψ ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
        (by rw [h₁, h₂, h₃]; rfl : [flipEnd e₃, flipEnd e₂, flipEnd e₁] =
          [y.flip.1, z.flip.1, x.flip.1]))) :
    thetaPairing k (IsGenericSimple k 𝒞 X) d φ ψ = trianglePairing hC x y z u v := by
  subst h₁ h₂ h₃
  obtain rfl : φ = u x y z := ((Category.comp_id φ).symm.trans hu.symm :)
  obtain rfl : ψ = turnTriangles k 𝒞 X v y.flip x.flip z.flip :=
    ((Category.comp_id ψ).symm.trans hv.symm :)
  refine Eq.trans (hC.isTrivalentAmbidextrous.thetaPairing_eq (e₁ := x.1) (e₂ := z.1) (e₃ := y.1)
    x.2 _ _) ?_
  rw [trianglePairing_apply,
    hC.isPairwiseAmbidextrous.theta_turnRight _ _ (x.isGenericSimple_obj hC)
      (y.flip.isGenericSimple_obj hC) z.pairing_compatible]
  conv_rhs => rw [mergeEquiv_apply, turnVector_three]
  rfl

/-- In dual families at two opposite triangles of which the second spans, a dual vector of the
opposite triangle has the pairings with the first family as its coefficients. -/
theorem triangleCovec_eq_sum_of_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y z : GenericEnd k 𝒞 X} (u' v' : ι → TriangleVectors k 𝒞 X)
    (hd : ∀ i j, trianglePairing hC x y z (u' i) (v' j) = if i = j then 1 else 0)
    {r : Fin (triangleRank hC x y z)} (hv : ∃ a : ι → k,
      triangleCovec hC x y z r = ∑ i, a i • v' i) :
    triangleCovec hC x y z r =
      ∑ i, trianglePairing hC x y z (u' i) (triangleCovec hC x y z r) • v' i := by
  obtain ⟨a, ha⟩ := hv
  conv_lhs => rw [ha]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [ha, hd]

end RelativeModular
