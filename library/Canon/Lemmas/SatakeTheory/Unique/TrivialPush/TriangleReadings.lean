import Canon.Lemmas.LanglandsTheory.Sections.CoCartesianValues
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.EdgeReadings

/-!
# Readings of triangles

A triangle of sheaves whose second side lies over an identity, and one whose first side does, are
read at the points over an output of the operator under their other sides.  If the triangles have a
common long side, the other sides are read as two merges, compared along the steps of the sides over
the identities.

## Main results

* `SatakeTheory.exists_arrows_of_comp_id`, `SatakeTheory.exists_arrows_of_id_comp`: the two triangles.
* `SatakeTheory.exists_isComparedWith_of_triangles`: the compared merges.
-/

universe w u u' v v'

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral InfinityCat.Operators
open LanglandsTheory (startPart pushHom)
open LanglandsTheory.Sections

noncomputable section

namespace SatakeTheory

section Merge

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} {E' : Type u'} [Category.{v'} E']
  {Q : E' ⥤ FinPtd.{w}} {R : OperatorMap Q P} {n : ℕ} {z : Fin n → Colour Q}
  {z' : Fin n → Colour P} {N : Colour Q} {M : Colour P}

/-- Merges are compared if the arrows of two triangles with a common side are theirs. -/
theorem Merge.isComparedWith_of_arrows {m : Merge Q z N} {m' : Merge P z' M}
    {c : ∀ i, R.colour (z i) ⟶ z' i} {c' : R.colour N ⟶ M} {A₁ B₁ N₁ M₁ A₂ B₂ M₂ : E}
    {x₁ x₂ y₂ : Fin n → E} (α : A₁ ⟶ B₁) [IsIso α] {π₁ : ∀ i, B₁ ⟶ x₁ i} {θ₁ : B₁ ⟶ N₁}
    {κ : N₁ ⟶ M₁} (ζ : A₂ ⟶ B₂) {χ : ∀ i, A₂ ⟶ x₂ i} {γ : ∀ i, x₂ i ⟶ y₂ i}
    {π₂ : ∀ i, B₂ ⟶ y₂ i} {θ₂ : B₂ ⟶ M₂} (hχ : ∀ i, χ i ≫ γ i = ζ ≫ π₂ i)
    (hd : ∀ i, Arrow.mk (α ≫ π₁ i) = Arrow.mk (χ i))
    (hd' : Arrow.mk (α ≫ θ₁ ≫ κ) = Arrow.mk (ζ ≫ θ₂))
    (hm : ∀ i, Arrow.mk (R.functor.map (m.proj i)) = Arrow.mk (π₁ i))
    (hmθ : Arrow.mk (R.functor.map m.op) = Arrow.mk θ₁)
    (hm' : ∀ i, Arrow.mk (m'.proj i) = Arrow.mk (π₂ i)) (hm'θ : Arrow.mk m'.op = Arrow.mk θ₂)
    (hc : ∀ i, Arrow.mk (c i).1 = Arrow.mk (γ i)) (hc' : Arrow.mk c'.1 = Arrow.mk κ) :
    m.IsComparedWith R m' c c' := by
  obtain rfl : R.functor.obj m.tuple = B₁ := congrArg Comma.left hmθ
  obtain rfl : R.functor.obj N.1 = N₁ := congrArg Comma.right hmθ
  obtain rfl : M.1 = M₁ := congrArg Comma.right hc'
  obtain rfl : m'.tuple = B₂ := congrArg Comma.left hm'θ
  obtain rfl : M.1 = M₂ := congrArg Comma.right hm'θ
  obtain rfl : A₁ = A₂ := congrArg Comma.left hd'
  obtain rfl : (fun i => R.functor.obj (z i).1) = x₁ := funext fun i => congrArg Comma.right (hm i)
  obtain rfl : (fun i => R.functor.obj (z i).1) = x₂ := funext fun i => congrArg Comma.left (hc i)
  obtain rfl : (fun i => (z' i).1) = y₂ := funext fun i => congrArg Comma.right (hc i)
  obtain rfl := Arrow.mk_injective _ _ hmθ
  obtain rfl := Arrow.mk_injective _ _ hm'θ
  obtain rfl := Arrow.mk_injective _ _ hc'
  refine ⟨inv α ≫ ζ, fun i => ?_, ?_⟩
  · rw [Category.assoc, Arrow.mk_injective _ _ (hm' i), ← hχ, ← Arrow.mk_injective _ _ (hd i),
      Category.assoc, IsIso.inv_hom_id_assoc, ← Arrow.mk_injective _ _ (hm i),
      ← Arrow.mk_injective _ _ (hc i)]
  · rw [Category.assoc, ← Arrow.mk_injective _ _ hd', IsIso.inv_hom_id_assoc]

end Merge

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {ρ : Operation π}
  (P : UnderFamily ω β a ρ) [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]
variable {Y Z : O} {f : Y ⟶ Z} {r : Fin (π.obj Z).card} {m : ℕ} {i₀ : Fin m → Fin (π.obj Y).card}
  (hr : ∀ i, positionMap π f (i₀ i) = some r)

/-- **A triangle over an arrow and an identity**: its long side is read as the first side followed
by the step of the second one. -/
theorem exists_arrows_of_comp_id (hq : IsCoCartesianFamily p) [Quasicategory B]
    {t : partPoints ω (.mk₂ f (𝟙 Z)) ⟶ E}
    {ht : IsCorrespondenceSection ω β p (.mk₂ f (𝟙 Z)) t} {s₂ : partPoints ω (.mk₁ f) ⟶ E}
    {hs₂ : IsCorrespondenceSection ω β p (.mk₁ f) s₂}
    {s₀ : partPoints ω (constantChain (.mk₀ Z) 1) ⟶ E}
    {hs₀ : IsCorrespondenceSection ω β p (constantChain (.mk₀ Z) 1) s₀}
    {s₁ : partPoints ω (.mk₁ f) ⟶ E} {hs₁ : IsCorrespondenceSection ω β p (.mk₁ f) s₁}
    (h₂ : (correspondenceFamily ω β p).δ 2 ⟨.mk₂ f (𝟙 Z), t, ht⟩ = ⟨.mk₁ f, s₂, hs₂⟩)
    (h₀ : (correspondenceFamily ω β p).δ 0 ⟨.mk₂ f (𝟙 Z), t, ht⟩ =
      ⟨constantChain (.mk₀ Z) 1, s₀, hs₀⟩)
    (h₁ : (correspondenceFamily ω β p).δ 1 ⟨.mk₂ f (𝟙 Z), t, ht⟩ = ⟨.mk₁ f, s₁, hs₁⟩)
    (u : ρ ⟶ (SubOperation.toOperation (.mk₁ f)).obj (startPart r))
    (u' : ρ ⟶ positionOperation (.mk₀ Z) r) (hpre : u.pre ≫ f = u'.pre) (hpost : u.post = u'.post) :
    ∃ (A A' N M : SectionsHo p a) (x : Fin m → SectionsHo p a) (α : A ⟶ A') (_ : IsIso α)
      (π' : ∀ i, A' ⟶ x i) (θ : A' ⟶ N) (κ : N ⟶ M),
      (∀ i, Arrow.mk (P.valueHom hs₂ u (toInput (hr i))) = Arrow.mk (π' i)) ∧
      Arrow.mk (P.valueHom hs₂ u (pushHom (σ := .mk₁ f) r)) = Arrow.mk θ ∧
      Arrow.mk ((readingFunctor (P.pointsAt u') (P.pointsAt_toOperation u')
        (P.pointsAt_base u')).map (stepClass hs₀)) = Arrow.mk κ ∧
      (∀ i, Arrow.mk (P.valueHom hs₁ u (toInput (hr i))) = Arrow.mk (α ≫ π' i)) ∧
      Arrow.mk (P.valueHom hs₁ u (pushHom (σ := .mk₁ f) r)) = Arrow.mk (α ≫ θ ≫ κ) := by
  have le12 : (1 : Fin 3) ≤ 2 := by decide
  let σ : ComposableArrows O 2 := .mk₂ f (𝟙 Z)
  have h12 : positionMap π (σ.map (homOfLE le12)) r = some r :=
    congrFun (positionMap_id π Z) r
  have h02 : ∀ i, positionMap π (σ.map (homOfLE (Fin.zero_le (2 : Fin 3)))) (i₀ i) = some r :=
    fun i => (congrArg (fun g => positionMap π g (i₀ i)) (Category.comp_id f)).trans (hr i)
  let X : SubOperation π σ := ⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩
  let a1 : SubOperation π σ := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩
  let a0 : Fin m → SubOperation π σ := fun i => ⟨0, 0, 0, le_rfl, le_rfl, i₀ i⟩
  let aN : SubOperation π σ := ⟨1, 1, 1, le_rfl, le_rfl, r⟩
  let a12 : SubOperation π σ := ⟨1, 1, 2, le_rfl, le12, r⟩
  let aM : SubOperation π σ := ⟨2, 2, 2, le_rfl, le_rfl, r⟩
  let q1 : X ⟶ a1 := ⟨le_rfl, le_rfl, le12, h12⟩
  let q0 : ∀ i, X ⟶ a0 i := fun i => ⟨le_rfl, le_rfl, Fin.zero_le _, h02 i⟩
  let qN : X ⟶ aN := ⟨Fin.zero_le _, Fin.zero_le _, le12, h12⟩
  let q12 : X ⟶ a12 := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let qM : X ⟶ aM := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let τ₀ := (SimplexCategory.δ (0 : Fin 3)).toOrderHom
  let τ₁ := (SimplexCategory.δ (1 : Fin 3)).toOrderHom
  let τ₂ := (SimplexCategory.δ (2 : Fin 3)).toOrderHom
  let v : ρ ⟶ (SubOperation.toOperation σ).obj X :=
    ⟨u.pre, u.post, (congrArg (fun g => u.pre ≫ g ≫ u.post) (Category.comp_id f)).trans u.fac,
      u.map_root⟩
  let f1 : ∀ i, a1 ⟶ a0 i := fun i => ⟨le_rfl, le_rfl, Fin.zero_le _, hr i⟩
  let g1 : a1 ⟶ aN := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let f12 : a12 ⟶ aN := ⟨le_rfl, le_rfl, le12, h12⟩
  let g12 : a12 ⟶ aM := ⟨le12, le12, le_rfl, positionMap_map_self _⟩
  have i1 : IsIso (P.valueHom ht v q1) :=
    P.isIso_valueStep ht v hq (𝟙 X) q1 q1 rfl (isIso_toFinPtd_map q1 fun b hb =>
      SubOperation.mem_leaves.2 ((congrArg (fun g => positionMap π g b)
        (Category.comp_id f)).symm.trans (SubOperation.mem_leaves.1 hb)))
  have i12 : IsIso (P.valueStep ht v q12 qN f12) :=
    P.isIso_valueStep ht v hq q12 qN f12 rfl (isIso_toFinPtd_map f12 fun b hb => by
      rw [SubOperation.mem_leaves] at hb ⊢
      exact hb)
  have hM : P.valueHom ht v q1 ≫ P.valueStep ht v q1 qN g1 ≫
      inv (P.valueStep ht v q12 qN f12) ≫ P.valueStep ht v q12 qM g12 = P.valueHom ht v qM := by
    rw [← Category.assoc, P.valueHom_comp_valueStep, ← P.valueHom_comp_valueStep ht v q12 qN f12,
      Category.assoc, IsIso.hom_inv_id_assoc, P.valueHom_comp_valueStep]
  refine ⟨_, _, _, _, _, P.valueHom ht v q1, i1, fun i => P.valueStep ht v q1 (q0 i) (f1 i),
    P.valueStep ht v q1 qN g1,
    inv (P.valueStep ht v q12 qN f12) ≫ P.valueStep ht v q12 qM g12, fun i => ?_, ?_, ?_,
    fun i => ?_, ?_⟩
  · exact arrow_valueHom_of_face P ht h₂
      (x := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩) (y := ⟨0, 0, 0, le_rfl, le_rfl, i₀ i⟩)
      (heq_part (congrArg Sigma.fst h₂) rfl) (heq_part (congrArg Sigma.fst h₂) rfl)
      ⟨le_rfl, le_rfl, Fin.zero_le _, hr i⟩ (toInput (hr i)) v q1 (q0 i) u
      (heq_of_eq (Category.comp_id u.pre)) (heq_of_eq (Category.id_comp u.post))
  · exact arrow_valueHom_of_face P ht h₂
      (x := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩) (y := ⟨1, 1, 1, le_rfl, le_rfl, r⟩)
      (heq_part (congrArg Sigma.fst h₂) rfl) (heq_part (congrArg Sigma.fst h₂) rfl)
      ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩ (pushHom (σ := .mk₁ f) r) v q1
      qN u (heq_of_eq (Category.comp_id u.pre)) (heq_of_eq (Category.id_comp u.post))
  · exact (arrow_step_of_face P ht h₀ v (r := r) (r₀ := r) (b := r) rfl rfl q12 qN qM
      ⟨le_rfl, le_rfl, Fin.zero_le _, h12⟩
      ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩ u' (heq_of_eq hpre)
      (heq_of_eq ((Category.id_comp u.post).trans hpost))
      (@IsIso.hom_inv_id_assoc _ _ _ _ _ i12 _ _)).symm
  · refine (arrow_valueHom_of_face P ht h₁
      (x := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩) (y := ⟨0, 0, 0, le_rfl, le_rfl, i₀ i⟩)
      (heq_part (congrArg Sigma.fst h₁) rfl) (heq_part (congrArg Sigma.fst h₁) rfl)
      ⟨le_rfl, le_rfl, Fin.zero_le _, h02 i⟩ (toInput (hr i)) v (𝟙 X) (q0 i) u
      (heq_of_eq (Category.comp_id u.pre)) (heq_of_eq (Category.id_comp u.post))).trans ?_
    exact congrArg Arrow.mk (P.valueHom_comp_valueStep ht v q1 (q0 i) (f1 i)).symm
  · refine (arrow_valueHom_of_face P ht h₁
      (x := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩) (y := ⟨1, 1, 1, le_rfl, le_rfl, r⟩)
      (heq_part (congrArg Sigma.fst h₁) rfl) (heq_part (congrArg Sigma.fst h₁) rfl)
      ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩ (pushHom (σ := .mk₁ f) r) v
      (𝟙 X) qM u (heq_of_eq (Category.comp_id u.pre))
      (heq_of_eq (Category.id_comp u.post))).trans ?_
    exact congrArg Arrow.mk hM.symm

/-- **A triangle over an identity and an arrow**: its long side is read as the steps of the first
side at the inputs followed by the second one. -/
theorem exists_arrows_of_id_comp (hq : IsCoCartesianFamily p) [Quasicategory B]
    {t : partPoints ω (.mk₂ (𝟙 Y) f) ⟶ E}
    {ht : IsCorrespondenceSection ω β p (.mk₂ (𝟙 Y) f) t}
    {s₂ : partPoints ω (constantChain (.mk₀ Y) 1) ⟶ E}
    {hs₂ : IsCorrespondenceSection ω β p (constantChain (.mk₀ Y) 1) s₂}
    {s₀ : partPoints ω (.mk₁ f) ⟶ E} {hs₀ : IsCorrespondenceSection ω β p (.mk₁ f) s₀}
    {s₁ : partPoints ω (.mk₁ f) ⟶ E} {hs₁ : IsCorrespondenceSection ω β p (.mk₁ f) s₁}
    (h₂ : (correspondenceFamily ω β p).δ 2 ⟨.mk₂ (𝟙 Y) f, t, ht⟩ =
      ⟨constantChain (.mk₀ Y) 1, s₂, hs₂⟩)
    (h₀ : (correspondenceFamily ω β p).δ 0 ⟨.mk₂ (𝟙 Y) f, t, ht⟩ = ⟨.mk₁ f, s₀, hs₀⟩)
    (h₁ : (correspondenceFamily ω β p).δ 1 ⟨.mk₂ (𝟙 Y) f, t, ht⟩ = ⟨.mk₁ f, s₁, hs₁⟩)
    (u : ρ ⟶ (SubOperation.toOperation (.mk₁ f)).obj (startPart r))
    (u' : ∀ i, ρ ⟶ positionOperation (.mk₀ Y) (i₀ i)) (hpre : ∀ i, u.pre = (u' i).pre)
    (hpost : ∀ i, f ≫ u.post = (u' i).post) :
    ∃ (A A' M : SectionsHo p a) (x y : Fin m → SectionsHo p a) (ζ : A ⟶ A') (χ : ∀ i, A ⟶ x i)
      (γ : ∀ i, x i ⟶ y i) (π' : ∀ i, A' ⟶ y i) (θ : A' ⟶ M), (∀ i, χ i ≫ γ i = ζ ≫ π' i) ∧
      (∀ i, Arrow.mk (P.valueHom hs₀ u (toInput (hr i))) = Arrow.mk (π' i)) ∧
      Arrow.mk (P.valueHom hs₀ u (pushHom (σ := .mk₁ f) r)) = Arrow.mk θ ∧
      (∀ i, Arrow.mk ((readingFunctor (P.pointsAt (u' i)) (P.pointsAt_toOperation (u' i))
        (P.pointsAt_base (u' i))).map (stepClass hs₂)) = Arrow.mk (γ i)) ∧
      (∀ i, Arrow.mk (P.valueHom hs₁ u (toInput (hr i))) = Arrow.mk (χ i)) ∧
      Arrow.mk (P.valueHom hs₁ u (pushHom (σ := .mk₁ f) r)) = Arrow.mk (ζ ≫ θ) := by
  have le12 : (1 : Fin 3) ≤ 2 := by decide
  let σ : ComposableArrows O 2 := .mk₂ (𝟙 Y) f
  have h01 : ∀ i, positionMap π (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) (i₀ i) = some (i₀ i) :=
    fun i => congrFun (positionMap_id π Y) (i₀ i)
  have h02 : ∀ i, positionMap π (σ.map (homOfLE (Fin.zero_le (2 : Fin 3)))) (i₀ i) = some r :=
    fun i => (congrArg (fun g => positionMap π g (i₀ i)) (Category.id_comp f)).trans (hr i)
  let X : SubOperation π σ := ⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩
  let b0 : Fin m → SubOperation π σ := fun i => ⟨0, 0, 0, le_rfl, le_rfl, i₀ i⟩
  let b1 : Fin m → SubOperation π σ := fun i => ⟨0, 0, 1, le_rfl, Fin.zero_le _, i₀ i⟩
  let b11 : Fin m → SubOperation π σ := fun i => ⟨1, 1, 1, le_rfl, le_rfl, i₀ i⟩
  let b12 : SubOperation π σ := ⟨1, 1, 2, le_rfl, le12, r⟩
  let bM : SubOperation π σ := ⟨2, 2, 2, le_rfl, le_rfl, r⟩
  let q0 : ∀ i, X ⟶ b0 i := fun i => ⟨le_rfl, le_rfl, Fin.zero_le _, h02 i⟩
  let q1 : ∀ i, X ⟶ b1 i := fun i => ⟨le_rfl, le_rfl, le12, hr i⟩
  let q11 : ∀ i, X ⟶ b11 i := fun i => ⟨Fin.zero_le _, Fin.zero_le _, le12, hr i⟩
  let q12 : X ⟶ b12 := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let qM : X ⟶ bM := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let v : ρ ⟶ (SubOperation.toOperation σ).obj X :=
    ⟨u.pre, u.post, (congrArg (fun g => u.pre ≫ g ≫ u.post) (Category.id_comp f)).trans u.fac,
      u.map_root⟩
  let f1 : ∀ i, b1 i ⟶ b0 i := fun i => ⟨le_rfl, le_rfl, Fin.zero_le _, h01 i⟩
  let g1 : ∀ i, b1 i ⟶ b11 i := fun i =>
    ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let f12 : ∀ i, b12 ⟶ b11 i := fun i => ⟨le_rfl, le_rfl, le12, hr i⟩
  let g12 : b12 ⟶ bM := ⟨le12, le12, le_rfl, positionMap_map_self _⟩
  have i1 : ∀ i, IsIso (P.valueStep ht v (q1 i) (q0 i) (f1 i)) := fun i =>
    P.isIso_valueStep ht v hq (q1 i) (q0 i) (f1 i) rfl (isIso_toFinPtd_map (f1 i) fun b hb => by
      rw [SubOperation.mem_leaves] at hb ⊢
      exact hb)
  have hχ : ∀ i, P.valueHom ht v (q0 i) ≫ inv (P.valueStep ht v (q1 i) (q0 i) (f1 i)) ≫
      P.valueStep ht v (q1 i) (q11 i) (g1 i) =
        P.valueHom ht v q12 ≫ P.valueStep ht v q12 (q11 i) (f12 i) := fun i => by
    rw [← P.valueHom_comp_valueStep ht v (q1 i) (q0 i) (f1 i), Category.assoc,
      IsIso.hom_inv_id_assoc, P.valueHom_comp_valueStep, P.valueHom_comp_valueStep]
  refine ⟨_, _, _, _, _, P.valueHom ht v q12, fun i => P.valueHom ht v (q0 i), fun i =>
    inv (P.valueStep ht v (q1 i) (q0 i) (f1 i)) ≫ P.valueStep ht v (q1 i) (q11 i) (g1 i),
    fun i => P.valueStep ht v q12 (q11 i) (f12 i), P.valueStep ht v q12 qM g12, fun i => ?_,
    fun i => ?_, ?_, fun i => ?_, fun i => ?_, ?_⟩
  · exact hχ i
  · exact arrow_valueHom_of_face P ht h₀
      (x := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩) (y := ⟨0, 0, 0, le_rfl, le_rfl, i₀ i⟩)
      (heq_part (congrArg Sigma.fst h₀) rfl) (heq_part (congrArg Sigma.fst h₀) rfl)
      ⟨le_rfl, le_rfl, Fin.zero_le _, hr i⟩ (toInput (hr i)) v q12 (q11 i) u
      (heq_of_eq (Category.comp_id u.pre)) (heq_of_eq (Category.id_comp u.post))
  · exact arrow_valueHom_of_face P ht h₀
      (x := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩) (y := ⟨1, 1, 1, le_rfl, le_rfl, r⟩)
      (heq_part (congrArg Sigma.fst h₀) rfl) (heq_part (congrArg Sigma.fst h₀) rfl)
      ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩ (pushHom (σ := .mk₁ f) r) v
      q12 qM u (heq_of_eq (Category.comp_id u.pre)) (heq_of_eq (Category.id_comp u.post))
  · exact (arrow_step_of_face P ht h₂ v (r := i₀ i) (r₀ := i₀ i) (b := i₀ i) rfl rfl (q1 i) (q0 i)
      (q11 i) ⟨le_rfl, le_rfl, Fin.zero_le _, h01 i⟩
      ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩ (u' i)
      (heq_of_eq ((Category.comp_id u.pre).trans (hpre i))) (heq_of_eq (hpost i))
      (@IsIso.hom_inv_id_assoc _ _ _ _ _ (i1 i) _ _)).symm
  · exact arrow_valueHom_of_face P ht h₁
      (x := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩) (y := ⟨0, 0, 0, le_rfl, le_rfl, i₀ i⟩)
      (heq_part (congrArg Sigma.fst h₁) rfl) (heq_part (congrArg Sigma.fst h₁) rfl)
      ⟨le_rfl, le_rfl, Fin.zero_le _, h02 i⟩ (toInput (hr i)) v (𝟙 X) (q0 i) u
      (heq_of_eq (Category.comp_id u.pre)) (heq_of_eq (Category.id_comp u.post))
  · refine (arrow_valueHom_of_face P ht h₁
      (x := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩) (y := ⟨1, 1, 1, le_rfl, le_rfl, r⟩)
      (heq_part (congrArg Sigma.fst h₁) rfl) (heq_part (congrArg Sigma.fst h₁) rfl)
      ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩ (pushHom (σ := .mk₁ f) r) v
      (𝟙 X) qM u (heq_of_eq (Category.comp_id u.pre))
      (heq_of_eq (Category.id_comp u.post))).trans ?_
    exact congrArg Arrow.mk (P.valueHom_comp_valueStep ht v q12 qM g12).symm

section Pullback

variable {W' K' : SSet.{w}} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} {a' : K' ⟶ B}
  {g : W ⟶ W'} {k : K ⟶ K'} (hgω : g ≫ ω' = ω) (hgβ : g ≫ β' = β) (P' : UnderFamily ω' β' a' ρ)
  (hk : k ≫ a' = a) (hP : P.path ≫ g = k ▷ _ ≫ P'.path)

omit [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p] in
include hP in
/-- The arrows read in a pulled-back section. -/
theorem arrow_valueHom_comp_map {n : ℕ} {σ : ComposableArrows O n} {s : partPoints ω' σ ⟶ E}
    (hs : IsCorrespondenceSection ω' β' p σ s) {x y : SubOperation π σ}
    (u : ρ ⟶ (SubOperation.toOperation σ).obj x) (v : x ⟶ y) :
    Arrow.mk ((sectionsFunctor p k hk).map (P'.valueHom hs u v)) =
      Arrow.mk (P.valueHom (hs.comp_map p g hgω hgβ) u v) := by
  have key : ∀ {C D : Type w} [Category.{0} C] [Category.{w} D] {F G : C ⥤ D}, F = G →
      ∀ {c c' : C} (φ : c ⟶ c'), Arrow.mk (F.map φ) = Arrow.mk (G.map φ) := by
    rintro C D _ _ F _ rfl c c' φ
    rfl
  exact key (values_comp_map hgω hgβ P P' hk hP hs u).symm _

include hP in
/-- **In two triangles with a common long side** the first side of one is read as a merge that is
compared with that of the second side of the other along the steps of the other sides. -/
theorem exists_isComparedWith_of_triangles [Quasicategory B] (hq : IsCoCartesianFamily p)
    (hi₀ : StrictMono i₀) (hr : ∀ i, positionMap π f i = some r ↔ i ∈ Set.range i₀)
    {sε : partPoints ω' (.mk₁ f) ⟶ E} {hsε : IsCorrespondenceSection ω' β' p (.mk₁ f) sε}
    {sδ : partPoints ω (.mk₁ f) ⟶ E} {hsδ : IsCorrespondenceSection ω β p (.mk₁ f) sδ}
    {sd : partPoints ω (.mk₁ f) ⟶ E} {hsd : IsCorrespondenceSection ω β p (.mk₁ f) sd}
    {s₀ : partPoints ω (constantChain (.mk₀ Y) 1) ⟶ E}
    {hs₀ : IsCorrespondenceSection ω β p (constantChain (.mk₀ Y) 1) s₀}
    {s₁ : partPoints ω (constantChain (.mk₀ Z) 1) ⟶ E}
    {hs₁ : IsCorrespondenceSection ω β p (constantChain (.mk₀ Z) 1) s₁}
    {tA : partPoints ω (.mk₂ f (𝟙 Z)) ⟶ E}
    {htA : IsCorrespondenceSection ω β p (.mk₂ f (𝟙 Z)) tA}
    {tB : partPoints ω (.mk₂ (𝟙 Y) f) ⟶ E}
    {htB : IsCorrespondenceSection ω β p (.mk₂ (𝟙 Y) f) tB}
    (hA₂ : (correspondenceFamily ω β p).δ 2 ⟨.mk₂ f (𝟙 Z), tA, htA⟩ =
      ⟨.mk₁ f, _, hsε.comp_map p g hgω hgβ⟩)
    (hA₀ : (correspondenceFamily ω β p).δ 0 ⟨.mk₂ f (𝟙 Z), tA, htA⟩ =
      ⟨constantChain (.mk₀ Z) 1, s₁, hs₁⟩)
    (hA₁ : (correspondenceFamily ω β p).δ 1 ⟨.mk₂ f (𝟙 Z), tA, htA⟩ = ⟨.mk₁ f, sd, hsd⟩)
    (hB₂ : (correspondenceFamily ω β p).δ 2 ⟨.mk₂ (𝟙 Y) f, tB, htB⟩ =
      ⟨constantChain (.mk₀ Y) 1, s₀, hs₀⟩)
    (hB₀ : (correspondenceFamily ω β p).δ 0 ⟨.mk₂ (𝟙 Y) f, tB, htB⟩ = ⟨.mk₁ f, sδ, hsδ⟩)
    (hB₁ : (correspondenceFamily ω β p).δ 1 ⟨.mk₂ (𝟙 Y) f, tB, htB⟩ = ⟨.mk₁ f, sd, hsd⟩)
    (u : ρ ⟶ (SubOperation.toOperation (.mk₁ f)).obj (startPart r))
    (u₁ : ρ ⟶ positionOperation (.mk₀ Z) r) (hpre₁ : u.pre ≫ f = u₁.pre) (hpost₁ : u.post = u₁.post)
    (u₀ : ∀ i, ρ ⟶ positionOperation (.mk₀ Y) (i₀ i)) (hpre₀ : ∀ i, u.pre = (u₀ i).pre)
    (hpost₀ : ∀ i, f ≫ u.post = (u₀ i).post)
    {z : Fin m → Colour (sectionsIndex p a')} {N : Colour (sectionsIndex p a')}
    {M : Merge (sectionsIndex p a') z N}
    (hM : ∀ i, Arrow.mk (M.proj i) =
      Arrow.mk (P'.valueHom hsε u (toInput ((hr _).2 ⟨i, rfl⟩))))
    (hM' : Arrow.mk M.op = Arrow.mk (P'.valueHom hsε u (pushHom (σ := .mk₁ f) r)))
    {z' : Fin m → Colour (sectionsIndex p a)} {N' : Colour (sectionsIndex p a)}
    {c : ∀ i, (sectionsOperatorMap hq k hk).colour (z i) ⟶ z' i}
    (hc : ∀ i, Arrow.mk (c i).1 = Arrow.mk ((readingFunctor (P.pointsAt (u₀ i))
      (P.pointsAt_toOperation (u₀ i)) (P.pointsAt_base (u₀ i))).map (stepClass hs₀)))
    {c' : (sectionsOperatorMap hq k hk).colour N ⟶ N'}
    (hc' : Arrow.mk c'.1 = Arrow.mk ((readingFunctor (P.pointsAt u₁) (P.pointsAt_toOperation u₁)
      (P.pointsAt_base u₁)).map (stepClass hs₁))) :
    ∃ L : Merge (sectionsIndex p a) z' N',
      Arrow.mk L.op = Arrow.mk (P.valueHom hsδ u (pushHom (σ := .mk₁ f) r)) ∧
        M.IsComparedWith (sectionsOperatorMap hq k hk) L c c' := by
  obtain ⟨A₁, B₁, N₁, M₁, x₁, α, hα, π₁, θ₁, κ, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_arrows_of_comp_id P (fun i => (hr (i₀ i)).2 ⟨i, rfl⟩) hq hA₂ hA₀ hA₁ u u₁ hpre₁ hpost₁
  obtain ⟨A₂, B₂, M₂, x₂, y₂, ζ, χ, γ, π₂, θ₂, hχ, k₁, k₂, k₃, k₄, k₅⟩ :=
    exists_arrows_of_id_comp P (fun i => (hr (i₀ i)).2 ⟨i, rfl⟩) hq hB₂ hB₀ hB₁ u u₀ hpre₀ hpost₀
  have hz' : ∀ i, (z' i).1 = (P.values hsδ u).obj (Under.mk (toInput ((hr _).2 ⟨i, rfl⟩))) :=
    fun i => (congrArg Comma.right ((hc i).trans (k₃ i))).trans (congrArg Comma.right (k₁ i)).symm
  have hN' : N'.1 = (P.values hsδ u).obj (Under.mk (pushHom (σ := .mk₁ f) r)) :=
    (congrArg Comma.right (hc'.trans h₃)).trans
      ((congrArg Comma.right (h₅.symm.trans k₅)).trans (congrArg Comma.right k₂).symm)
  obtain ⟨L, hL, hL'⟩ := exists_merge_of_section P hq hi₀ hr hsδ u hz' hN'
  refine ⟨L, hL', ?_⟩
  exact Merge.isComparedWith_of_arrows α ζ hχ (fun i => (h₄ i).symm.trans (k₄ i))
    (h₅.symm.trans k₅)
    (fun i => (arrow_mk_map (sectionsFunctor p k hk) (hM i)).trans
      ((arrow_valueHom_comp_map P hgω hgβ P' hk hP hsε u _).trans (h₁ i)))
    ((arrow_mk_map (sectionsFunctor p k hk) hM').trans
      ((arrow_valueHom_comp_map P hgω hgβ P' hk hP hsε u _).trans h₂))
    (fun i => (hL i).trans (k₁ i)) (hL'.trans k₂) (fun i => (hc i).trans (k₃ i)) (hc'.trans h₃)

end Pullback

end SatakeTheory
