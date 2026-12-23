import Canon.Lemmas.SatakeTheory.Unique.Lines.LineFactors
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique
import Canon.Lemmas.SatakeTheory.Unique.Values.UnitSummands

/-!
# Monoidal functors that differ by base objects after a restriction

Let `R` be a functor on the objects over one step for which a base object `p` acts trivially, and
which determines the action of `p`, as the restriction to an open of the curve does for the direct
image `p` of its structure sheaf.  If the values of two monoidal functors `F` and `G` at `V` and `W`
differ by base objects after `R`, so do those at `V ⊗ W`, by the product.  If `F` is full and
faithful after `R`, the same holds for the values of `G` at retracts.

## Main definitions and results

* `SatakeTheory.IsLocalAction P a R c y x`: after `R` the object `x` is `c · y`.
* `SatakeTheory.IsLocalUnit P a R p`: the base object `p` is a unit after `R`.
* `SatakeTheory.OneLabelFunctor.isLocalAction_tensor`
* `SatakeTheory.OneLabelFunctor.exists_isLocalAction_retract`
* `SatakeTheory.OneLabelFunctor.isLocalAction_unit`
-/

universe w v₁ u₁ v₂ u₂ v u

open CategoryTheory Functor Limits MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w}) {Λ : Type*}
  (a : Λ → 𝒳) {𝒟 : Type u₂} [Category.{v₂} 𝒟] (R : P.Fiber (steps 1) ⥤ 𝒟)

/-- After the functor `R` the object `x` is the action of `c` on `y`. -/
def IsLocalAction (c : Λ) (y x : P.Fiber (steps 1)) : Prop :=
  ∃ z : P.Fiber (steps 1), IsAction P (a c) y.1 z.1 ∧ Nonempty (R.obj x ≅ R.obj z)

/-- The base object `p` is a unit after `R`: it acts trivially there, and `R` determines its
action. -/
structure IsLocalUnit (p : Λ) : Prop where
  iso {x y : P.Fiber (steps 1)} (h : IsAction P (a p) x.1 y.1) : Nonempty (R.obj x ≅ R.obj y)
  congr {x y z : P.Fiber (steps 1)} (h : Nonempty (R.obj x ≅ R.obj y))
    (hz : IsAction P (a p) x.1 z.1) : IsAction P (a p) y.1 z.1

variable {P a R} (hP : HasTuples P)

include hP in
/-- The value of an action is known up to isomorphism over one step. -/
theorem nonempty_iso_of_isAction {A y : 𝒳} {z z' : P.Fiber (steps 1)} (h : IsAction P A y z.1)
    (h' : IsAction P A y z'.1) : Nonempty (z ≅ z') := by
  have hy := IsHomLift.id (p := P) (h.obj_eq 1)
  obtain ⟨i, r, hi, hr, h₁, h₂⟩ := h.exists_maps hP h' hy hy
  exact ⟨⟨⟨i, hi⟩, ⟨r, hr⟩, Subtype.ext (h₁ (Category.comp_id _)),
    Subtype.ext (h₂ (Category.comp_id _))⟩⟩

variable [CommMonoid Λ] (hmul : ∀ c d, IsBaseProduct P (a c) (a d) (a (c * d)))

include hP hmul

/-- Base objects act on objects over one step. -/
theorem exists_fiber_isAction (c : Λ) (y : P.Fiber (steps 1)) :
    ∃ z : P.Fiber (steps 1), IsAction P (a c) y.1 z.1 := by
  obtain ⟨z, hz⟩ := exists_isAction hP ((hmul c c).obj_eq 0) y.2
  obtain ⟨_, _, _, φ, -, hφ⟩ := id hz
  exact ⟨⟨z, @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ φ hφ.toIsHomLift⟩, hz⟩

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {F G : OneLabelFunctor C P}
  {c d : Λ} {V W : C}

/-- **Local factors multiply**: if after a restriction `F V` is `c · G V` and `F W` is `d · G W`,
then `F (V ⊗ W)` is `c d · G (V ⊗ W)`. -/
theorem isLocalAction_tensor {p : Λ} (hR : IsLocalUnit P a R p)
    (h : IsLocalAction P a R c (G.toFiber.obj V) (F.toFiber.obj V))
    (h' : IsLocalAction P a R d (G.toFiber.obj W) (F.toFiber.obj W)) :
    IsLocalAction P a R (c * d) (G.toFiber.obj (V ⊗ W)) (F.toFiber.obj (V ⊗ W)) := by
  obtain ⟨y, hy, he⟩ := h
  obtain ⟨z, hz, he'⟩ := h'
  obtain ⟨l, hl⟩ := exists_fiber_isAction hP hmul p (F.toFiber.obj V)
  obtain ⟨m, hm⟩ := exists_fiber_isAction hP hmul p (F.toFiber.obj W)
  obtain ⟨x, hx⟩ := exists_fiber_isAction hP hmul p (F.toFiber.obj (V ⊗ W))
  obtain ⟨x', hx'⟩ := exists_fiber_isAction hP hmul p x
  obtain ⟨t, ht⟩ := exists_fiber_isAction hP hmul (c * d) (G.toFiber.obj (V ⊗ W))
  obtain ⟨s, hs⟩ := exists_fiber_isAction hP hmul p t
  obtain ⟨s', hs'⟩ := exists_fiber_isAction hP hmul p s
  -- both products are the convolution of `l` and `m`
  have h₁ : IsConvolution P l.1 m.1 x'.1 := (isConvolution_iff hP hl hm (hmul p p)
    (F.isConvolution V W)).2 ((isAction_comp_iff hP hx (hmul p p)).1 hx')
  have h₂ := (isConvolution_iff hP ((isAction_comp_iff hP hy (hmul p c)).1 (hR.congr he hl))
    ((isAction_comp_iff hP hz (hmul p d)).1 (hR.congr he' hm)) (hmul _ _)
    (G.isConvolution V W)).1 h₁
  have h₃ := (isAction_comp_iff hP ht (hmul (p * p) (c * d))).1
    ((isAction_comp_iff hP hs (hmul p p)).1 hs')
  obtain ⟨i⟩ := nonempty_iso_of_isAction hP ((mul_mul_mul_comm p c p d) ▸ h₂) h₃
  obtain ⟨e₁⟩ := hR.iso hx
  obtain ⟨e₂⟩ := hR.iso hx'
  obtain ⟨e₃⟩ := hR.iso hs
  obtain ⟨e₄⟩ := hR.iso hs'
  exact ⟨t, ht, ⟨e₁ ≪≫ e₂ ≪≫ R.mapIso i ≪≫ e₄.symm ≪≫ e₃.symm⟩⟩

/-- **Local factors at retracts**: if after `R` the value `F W` is `c · G W`, and `V` is a retract
of `W`, then `c · G V` is the value of `F` at a retract of `W`. -/
theorem exists_isLocalAction_retract [IsIdempotentComplete C]
    (hF : ∀ V W : C, Function.Bijective fun f : V ⟶ W => R.map (F.toFiber.map f))
    (h : IsLocalAction P a R c (G.toFiber.obj W) (F.toFiber.obj W)) {i : V ⟶ W} {r : W ⟶ V}
    (hir : i ≫ r = 𝟙 V) : ∃ (Q : C) (j : Q ⟶ W) (q : W ⟶ Q), j ≫ q = 𝟙 Q ∧
      IsLocalAction P a R c (G.toFiber.obj V) (F.toFiber.obj Q) := by
  obtain ⟨z, hz, ⟨e⟩⟩ := h
  obtain ⟨y, hy⟩ := exists_fiber_isAction hP hmul c (G.toFiber.obj V)
  obtain ⟨i', r', hi', hr', h₁, -⟩ := hy.exists_maps hP hz (G.isHomLift_map i) (G.isHomLift_map r)
  let s : y ⟶ z := ⟨i', hi'⟩
  let t : z ⟶ y := ⟨r', hr'⟩
  have hst : s ≫ t = 𝟙 y := Subtype.ext (h₁ ((G.toFunctor.map_comp i r).symm.trans
    ((congrArg _ hir).trans (G.toFunctor.map_id V))))
  have hst : R.map s ≫ R.map t = 𝟙 _ := by rw [← R.map_comp, hst, R.map_id]
  obtain ⟨f, hf⟩ := (hF W W).2 (e.hom ≫ R.map t ≫ R.map s ≫ e.inv)
  have hf : R.map (F.toFiber.map f) = e.hom ≫ R.map t ≫ R.map s ≫ e.inv := hf
  obtain ⟨Q, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split W f ((hF W W).1 (by
    simp only [F.toFiber.map_comp, R.map_comp, hf, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hst]))
  refine ⟨Q, j, q, hjq, y, hy, ⟨R.map (F.toFiber.map j) ≫ e.hom ≫ R.map t,
    R.map s ≫ e.inv ≫ R.map (F.toFiber.map q), ?_, ?_⟩⟩
  · simp only [Category.assoc]
    rw [← reassoc_of% hf, ← R.map_comp, ← R.map_comp, ← F.toFiber.map_comp, ← F.toFiber.map_comp,
      ← hqj]
    simp [hjq]
  · simp only [Category.assoc]
    rw [← R.map_comp_assoc (F.toFiber.map q), ← F.toFiber.map_comp, hqj, hf]
    simp [hst]

/-- **Local factors at a simple object and its dual** multiply to a factor at the unit, if the
summands of the product over the unit are units and it is not the value of `F` at zero. -/
theorem isLocalAction_unit [Preadditive C] [IsIdempotentComplete C] {p : Λ}
    (hR : IsLocalUnit P a R p)
    (hsimple : ∀ V : C, ¬ IsZero V → ∃ (U : C) (i : U ⟶ V) (r : V ⟶ U), Simple U ∧ i ≫ r = 𝟙 U)
    (hF : ∀ V W : C, Function.Bijective fun f : V ⟶ W => R.map (F.toFiber.map f))
    (hVW : ∀ f g : 𝟙_ C ⟶ V ⊗ W, f ≠ 0 → ∃ t : 𝟙_ C ⟶ 𝟙_ C, g = t ≫ f) {i : 𝟙_ C ⟶ V ⊗ W}
    {r : V ⊗ W ⟶ 𝟙_ C} (hir : i ≫ r = 𝟙 _)
    (h : IsLocalAction P a R c (G.toFiber.obj V) (F.toFiber.obj V))
    (h' : IsLocalAction P a R d (G.toFiber.obj W) (F.toFiber.obj W))
    (hw : ∀ (U : C) (y : P.Fiber (steps 1)) (s : R.obj (F.toFiber.obj U) ⟶ R.obj y)
      (t : R.obj y ⟶ R.obj (F.toFiber.obj U)), Simple U → s ≫ t = 𝟙 _ →
        IsAction P (a (c * d)) (G.toFiber.obj (𝟙_ C)).1 y.1 → Nonempty (U ≅ 𝟙_ C))
    (h₀ : ∀ Q : C, IsZero Q → IsLocalAction P a R (c * d) (G.toFiber.obj (𝟙_ C)) (F.toFiber.obj Q) →
      ¬ IsLocalAction P a R (c * d) (G.toFiber.obj (V ⊗ W)) (F.toFiber.obj (V ⊗ W))) :
    IsLocalAction P a R (c * d) (G.toFiber.obj (𝟙_ C)) (F.toFiber.obj (𝟙_ C)) := by
  have hcd := isLocalAction_tensor hP hmul hR h h'
  obtain ⟨Q, j, q, hjq, y, hy, ⟨e⟩⟩ := exists_isLocalAction_retract hP hmul hF hcd hir
  obtain hQ | ⟨⟨i⟩⟩ := isZero_or_nonempty_iso hsimple hVW hjq fun U i r hU hir => hw U y
    (R.map (F.toFiber.map i) ≫ e.hom) (e.inv ≫ R.map (F.toFiber.map r)) hU (by
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← R.map_comp, ← F.toFiber.map_comp, hir,
        F.toFiber.map_id, R.map_id]) hy
  · exact absurd hcd (h₀ Q hQ ⟨y, hy, ⟨e⟩⟩)
  · exact ⟨y, hy, ⟨R.mapIso (F.toFiber.mapIso i).symm ≪≫ e⟩⟩

end OneLabelFunctor

end SatakeTheory
