/-
Legs on a row of four colours moved along equal colours.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimIdentified
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwoTubes

/-!
# Readings in a row of four colours

Two quadruples of colours that are equal as lists have the same legs, when the legs at equal
colours are the same.  A map which reads the tree values on one rim of a band in the row of its
discs reads a value on the paths of another rim as that value in the row.

## Main results

* `IsBandTreeValue.rowValue_eq`: **a value on another rim read in the row.**
* `eqToHom_row_legs`: **the legs along equal rows.**
* `eqToHom_leafLeg`: the legs at equal colours.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet

/-- **The legs along equal rows.** -/
theorem eqToHom_row_legs {E : Type u} [Category.{v} E] [MonoidalCategory E]
    {Z₀ Z₁ Z₂ Z₃ Z₀' Z₁' Z₂' Z₃' A B D F : E} (h : [Z₀, Z₁, Z₂, Z₃] = [Z₀', Z₁', Z₂', Z₃'])
    {a : Z₀ ⟶ A} {b : Z₁ ⟶ B} {c : Z₂ ⟶ D} {d : Z₃ ⟶ F} {a' : Z₀' ⟶ A} {b' : Z₁' ⟶ B}
    {c' : Z₂' ⟶ D} {d' : Z₃' ⟶ F} (ha : ∀ e, eqToHom e ≫ a' = a) (hb : ∀ e, eqToHom e ≫ b' = b)
    (hc : ∀ e, eqToHom e ≫ c' = c) (hd : ∀ e, eqToHom e ≫ d' = d) :
    eqToHom (congrArg (listObj id) h) ≫ (a' ⊗ₘ (b' ⊗ₘ (c' ⊗ₘ ((ρ_ Z₃').hom ≫ d')))) =
      (a ⊗ₘ (b ⊗ₘ (c ⊗ₘ ((ρ_ Z₃).hom ≫ d))) : listObj id [Z₀, Z₁, Z₂, Z₃] ⟶ _) := by
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain rfl : a' = a := by simpa using ha rfl
  obtain rfl : b' = b := by simpa using hb rfl
  obtain rfl : c' = c := by simpa using hc rfl
  obtain rfl : d' = d := by simpa using hd rfl
  exact Category.id_comp _

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The legs at equal colours. -/
theorem eqToHom_leafLeg {Z Z' : DrinfeldCenter C} {W : DrinfeldCenter C} (hZ : Z' = W)
    (hZ' : Z = W) (e : (treeColour (some (ᘁZ : DrinfeldCenter C)) : DrinfeldCenter C) =
      treeColour (some (ᘁZ' : DrinfeldCenter C))) :
    eqToHom e ≫ (leafColourIso Z').hom ≫ eqToHom hZ =
      (leafColourIso Z).hom ≫ eqToHom hZ' := by
  subst hZ hZ'
  exact Category.id_comp _

open TuraevViro.Excision (leftDualColours)

variable [IsAlgClosed k] [PivotalCategoryB C] [IsFusion k C] {Rm κ : Type} [Finite Rm] [Fintype κ]
  [Nonempty κ] {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}}
  {S : BandShape C Rm κ} {pair pair' : Rm → Rm} {b₀ : Rm} {T T' TG : TreeShape}
  {arcs arcs' segs segs' Ps : List (List Rm)} {cs cs' : List κ} {sgn : Rm → Bool}
  {σ p : Rm → Rm} {d : Rm → κ}

open Classical in
/-- **A value on another rim read in the row.** -/
theorem IsBandTreeValue.rowValue_eq {w₀ : k}
    {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
    (hrim : IsSubdividedRim S pair b₀ T arcs cs segs)
    (hrim' : IsSubdividedRim S pair' b₀ T' arcs' cs' segs')
    {D : Type*} {j : Rm → D} (hj : Function.Injective j) {flip : D → D}
    (hp : ∀ b, pair b ≠ b → flip (j b) = j (pair b))
    (hp' : ∀ b, pair' b ≠ b → flip (j b) = j (pair' b))
    (hPs : Ps.Perm (rimPaths S arcs cs))
    (hS : IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀ TG σ p d)
    (hsgn : ∀ a ∈ pathSides Ps, sgn a = false) (hd : (TG.leaves σ b₀).map d = cs) :
    let z : κ → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S.colour i)) i)
    let zc : Rm → Center C := fun b =>
      treeColour (leftDualColours (fun i => some (S.colour i)) (d b))
    ∀ (ψ : 𝟙_ (DrinfeldCenter C) ⟶ listObj id (cs'.map z)),
      (∀ (T₁ : TreeShape) (s t : Rm → Rm) (d₁ : Rm → κ) (a : List Rm),
        (∀ b ∈ a, pair' (S.next b) ≠ S.next b) →
        IsTreePathShape { S with sign := rimSign pair' arcs' } pair'
          (((cs'.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ a)
          b₀ T₁ s t d₁ →
        ∀ (f : 𝟙_ C ⟶ (T₁.block s (fun b => z (d₁ b)) b₀).1)
          (e : (T₁.leaves s b₀).map (fun b => z (d₁ b)) = cs'.map z),
        IsBandTreeValue k r w₀ S pair' b₀ (rimSign pair' arcs')
          (((cs'.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ a) T₁
          Φ (T₁.block s (fun b => z (d₁ b)) b₀) f →
        (DrinfeldCenter.forget C).map ψ =
          f ≫ ((TreeShape.flatIso s (fun b => z (d₁ b)) T₁ b₀).hom ≫
            eqToHom (congrArg (listObj id) e)).f) →
      ∀ (G : 𝟙_ (DrinfeldCenter C) ⟶ (TG.block σ zc b₀ : DrinfeldCenter C))
        (e : (TG.leaves σ b₀).map zc = cs'.map z),
      IsBandTreeValue k r w₀ S pair b₀ sgn (pathSides Ps) TG Φ (TG.block σ zc b₀)
        ((DrinfeldCenter.forget C).map G) →
      ψ = G ≫ ((TreeShape.flatIso σ zc TG b₀).hom ≫ eqToHom (congrArg (listObj id) e) :
        (TG.block σ zc b₀ : DrinfeldCenter C) ⟶ (listObj id (cs'.map z) : DrinfeldCenter C)) := by
  intro z zc ψ hψ G e hG
  obtain ⟨a, ha, hSa, hga, -⟩ := hG.rim_identified hrim hrim' hj hp hp' hPs hS hsgn hd
  apply (DrinfeldCenter.forget C).map_injective
  refine (hψ TG σ p d a ha hSa ((DrinfeldCenter.forget C).map G) e hga).trans ?_
  refine Eq.trans ?_ ((DrinfeldCenter.forget C).map_comp G ((TreeShape.flatIso σ zc TG b₀).hom ≫
    eqToHom (congrArg (listObj id) e) : (TG.block σ zc b₀ : DrinfeldCenter C) ⟶
      (listObj id (cs'.map z) : DrinfeldCenter C))).symm
  rfl

end ShortProofs.TuraevViroExtended

end
