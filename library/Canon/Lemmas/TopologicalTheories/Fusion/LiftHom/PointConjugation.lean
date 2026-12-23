/-
Conjugation of 2-morphisms by points of twisted graded 2-vector spaces.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.Lemmas.BraidedDualizability.ThreeCells.PairSection
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.RelatedAction
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Objects
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Chart

/-!
# Conjugation by points

For 1-morphisms of the centre of `2Vect_G^ω` every 2-morphism has exactly one conjugate by each
point, conjugation by `g` and then by `h` is conjugation by `g * h`, and a 2-morphism is compatible
with the cells when it is its own conjugate at all points.

* `FarTopology.Fusion.PointConjugation.existsUnique`: the conjugate at a point.
* `FarTopology.Fusion.PointConjugation.Related.point_mul`: the group law.
* `FarTopology.Fusion.PointConjugation.cellCompatible_of_points`: points detect compatibility.
-/

universe z

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.PointConjugation

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω}

/-- Tensoring with a point on the left is bijective on 2-morphisms. -/
theorem leftMap₂_point_bijective {X Y : GradedTwoVect k G} {f g : X ⟶ Y} (x : G) :
    Function.Bijective (fun η : f ⟶ g =>
      leftMap₂ (S := tensorAssociator k G) (point x) η) := by
  have hmat : ∀ (η : f ⟶ g) (b : f.basis) (c : g.basis),
      (leftMap₂ (S := tensorAssociator k G) (point x) η).mat ((), b) ((), c) = η.mat b c :=
    fun η b c => by
      change Hom₂.mat (𝟙 (𝟙 (point x : GradedTwoVect k G))) () () * η.mat b c = _
      rw [id_mat, if_pos rfl, one_mul]
  refine ⟨fun η θ h => hom₂_ext fun b c => ?_, fun ξ => ⟨⟨fun b c => ξ.mat ((), b) ((), c),
    fun b c hne => ξ.mat_eq_zero _ _ fun e =>
      hne ⟨congrArg Prod.snd e.1, congrArg Prod.snd e.2⟩⟩,
    hom₂_ext fun b c => ?_⟩⟩
  · rw [← hmat η, ← hmat θ]
    exact congrArg (fun t => Hom₂.mat t ((), b) ((), c)) h
  · obtain ⟨⟨⟩, b⟩ := b
    obtain ⟨⟨⟩, c⟩ := c
    exact hmat _ b c

/-- Tensoring with a point on the right is injective on 2-morphisms. -/
theorem rightMap₂_point_injective {X Y : GradedTwoVect k G} {f g : X ⟶ Y} (x : G)
    {η θ : f ⟶ g} (h : rightMap₂ (S := tensorAssociator k G) η (point x) =
      rightMap₂ (S := tensorAssociator k G) θ (point x)) : η = θ := by
  have hmat : ∀ (η : f ⟶ g) (b : f.basis) (c : g.basis),
      (rightMap₂ (S := tensorAssociator k G) η (point x)).mat (b, ()) (c, ()) = η.mat b c :=
    fun η b c => by
      change η.mat b c * Hom₂.mat (𝟙 (𝟙 (point x : GradedTwoVect k G))) () () = _
      rw [id_mat, if_pos rfl, mul_one]
  refine hom₂_ext fun b c => ?_
  rw [← hmat η, ← hmat θ]
  exact congrArg (fun t => Hom₂.mat t (b, ()) (c, ())) h

/-- The product of two points is the point of the product. -/
theorem nonempty_point_mul (g h : G) :
    Nonempty (Bicategory.Equivalence (tensorObj (point g) (point h) : GradedTwoVect k G)
      (point (g * h))) := by
  let e : (tensorObj (point g) (point h) : GradedTwoVect k G).ι ≃ (point (g * h) :
      GradedTwoVect k G).ι :=
    { toFun := fun _ => ()
      invFun := fun _ => ((), ())
      left_inv := fun _ => Subsingleton.elim (α := Unit × Unit) _ _
      right_inv := fun _ => rfl }
  let u : (tensorObj (point g) (point h) : GradedTwoVect k G) ⟶ point (g * h) :=
    reindex e fun _ => rfl
  obtain ⟨η⟩ := nonempty_comp_transpose_iso (f := u) (Equiv.refl _) (fun _ => rfl) e.injective
  obtain ⟨ε⟩ := nonempty_comp_transpose_iso (f := transpose u) e (fun _ => rfl)
    Function.injective_id
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩

variable {a a' : GradedTwoVect k G} {h : TwoHalfBraiding (monoidal ω hω) a}
  {h' : TwoHalfBraiding (monoidal ω hω) a'}

variable (F H : TwoHalfBraiding.Hom h h')

/-- A 2-morphism has exactly one conjugate at every point. -/
theorem existsUnique (x : G) (η : F.hom ⟶ H.hom) :
    ∃! η', Related F.cell H.cell (point x) η η' := by
  obtain ⟨e, he⟩ := h.isEquivalence (point x)
  have : (precomp ((monoidal ω hω).tensorObj (point x) a') (h.app (point x))).IsEquivalence := by
    show (precomp _ (h.braid.app (point x))).IsEquivalence
    rw [← he]
    exact BraidedDualizability.ThreeCells.isEquivalence_precomp _ e
  let F' := precomp ((monoidal ω hω).tensorObj (point x) a') (h.app (point x))
  obtain ⟨ξ, hξ⟩ := F'.map_surjective ((F.cell (point x)).inv ≫
    rightMap₂ η (point x) ▷ h'.app (point x) ≫ (H.cell (point x)).hom)
  obtain ⟨η', hη'⟩ := (leftMap₂_point_bijective (f := F.hom) (g := H.hom) x).2 ξ
  refine ⟨η', ?_, fun θ hθ => ?_⟩
  · show _ = _
    refine (Iso.inv_comp_eq _).1 ?_
    rw [show leftMap₂ (point x) η' = ξ from hη']
    exact hξ.symm
  · refine (leftMap₂_point_bijective (f := F.hom) (g := H.hom) x).1 (F'.map_injective ?_)
    exact ((Iso.inv_comp_eq _).2 hθ).symm.trans (hξ.symm.trans (congrArg F'.map hη'.symm))

variable {F H}

/-- The conjugate at a point is unique. -/
theorem unique {x : G} {η η' η'' : F.hom ⟶ H.hom} (h₁ : Related F.cell H.cell (point x) η η')
    (h₂ : Related F.cell H.cell (point x) η η'') : η' = η'' :=
  (existsUnique F H x η).unique h₁ h₂

/-- A 2-morphism is determined by its conjugate at a point, for cells into any half-braiding. -/
theorem unique' {c c' : GradedTwoVect k G} {l : BraidFamily (monoidal ω hω).toTensorAssociator c}
    {l' : TwoHalfBraiding (monoidal ω hω) c'} {f g : c ⟶ c'} {γ : CellOver _ l l'.app f}
    {δ : CellOver _ l l'.app g} {x : G} {η θ η' : f ⟶ g}
    (h₁ : Related γ δ (point x) η η') (h₂ : Related γ δ (point x) θ η') : η = θ := by
  obtain ⟨e, he⟩ := l'.isEquivalence (point x)
  refine rightMap₂_point_injective x ?_
  have h₁₂ := (cancel_mono (δ (point x)).hom).1 (Eq.trans h₁ h₂.symm)
  change _ ▷ l'.braid.app (point x) = _ ▷ l'.braid.app (point x) at h₁₂
  rw [← he] at h₁₂
  exact eq_of_whiskerRight_eq e.unit.symm h₁₂

/-- **The group law.** -/
theorem Related.point_mul {x y : G} {η η' η'' : F.hom ⟶ H.hom}
    (hx : Related F.cell H.cell (point x) η η') (hy : Related F.cell H.cell (point y) η' η'') :
    Related F.cell H.cell (point (x * y)) η η'' :=
  (Related.tensorObj F.monoidal H.monoidal hx hy).of_equivalence F.natural H.natural
    (nonempty_point_mul x y).some

/-- Conjugation at the unit is trivial. -/
theorem eq_of_related_one {η η' : F.hom ⟶ H.hom}
    (h₁ : Related F.cell H.cell (point 1) η η') : η' = η := by
  obtain ⟨η'', h₂, -⟩ := existsUnique F H 1 η'
  have h₃ := Related.point_mul h₁ h₂
  rw [one_mul] at h₃
  obtain rfl := unique h₃ h₁
  exact unique' h₂ h₁

/-- The 2-morphisms out of a sum of points are detected at the points. -/
theorem eq_of_whiskerLeft_tensor_point {X Y : GradedTwoVect k G}
    {φ ψ : tensorObj a X ⟶ Y} {η θ : φ ⟶ ψ}
    (hh : ∀ i : X.ι, (tensorAssociator k G).tensorHom (𝟙 a) (single (pointPlace i rfl)) ◁ η =
      (tensorAssociator k G).tensorHom (𝟙 a) (single (pointPlace i rfl)) ◁ θ) : η = θ := by
  ext b c
  by_cases hs : φ.src b = ψ.src c
  · have h' := congrArg (fun t => t.mat
      (Meet.mk (f := tensorMap (idHom a) (single (pointPlace (φ.src b).2 rfl))) (g := φ)
        ((φ.src b).1, ()) b rfl)
      (Meet.mk (f := tensorMap (idHom a) (single (pointPlace (φ.src b).2 rfl))) (g := ψ)
        ((φ.src b).1, ()) c hs)) (hh (φ.src b).2)
    exact (if_pos rfl).symm.trans (h'.trans (if_pos rfl))
  · rw [η.mat_eq_zero b c (fun e => hs e.1), θ.mat_eq_zero b c (fun e => hs e.1)]

/-- **Points detect compatibility.** -/
theorem cellCompatible_of_points {η : F.hom ⟶ H.hom}
    (hη : ∀ x : G, Related F.cell H.cell (point x) η η) : CellCompatible F.cell H.cell η :=
  fun X => eq_of_whiskerLeft_tensor_point fun i =>
    (hη (X.deg i)).whiskerLeft_of_map F.natural H.natural (single (pointPlace i rfl))

end FarTopology.Fusion.PointConjugation

end
