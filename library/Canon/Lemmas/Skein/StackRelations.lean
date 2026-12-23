/-
Skein triples and trivial components are carried along by stacking.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.Stack
import Canon.Skein.Module

/-!
# Stacking and the skein relations

In a thickened surface `F × ℝ`, stacking a skein triple with a fixed framed link, above or below,
gives a skein triple, and likewise for the union with a trivial framed knot.  The coordinate ball
of the relation is pushed up or down together with the links.  These are the facts that make the
submodule of skein relations stable under left and right multiplication by a framed link, so that
stacking descends to the skein module.

The statements are about framed links with prescribed underlying sets, so that they apply to any
definition of the stack as a framed link, and about any orientation of `F × ℝ` that is preserved
by the height change; the product of an orientation of `F` with a constant orientation of the
line is such an orientation.

## Main statements

* `Skein.IsOrientedBall.prodMap_id`: an oriented coordinate ball followed by a height change is an
  oriented coordinate ball.
* `Skein.IsSkeinTriple.union_prodMap_id`: a skein triple pushed by one height change, each member
  united with a fixed link pushed by a height change with no common value, is a skein triple.
* `Skein.IsTrivialUnion.union_prodMap_id`: the same for the union with a trivial framed knot.
* `Skein.IsSkeinTriple.stack_left`, `Skein.IsSkeinTriple.stack_right`,
  `Skein.IsTrivialUnion.stack_left`, `Skein.IsTrivialUnion.stack_right`: the cases of stacking.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- An oriented coordinate ball of `F × ℝ` followed by a height change `(x, t) ↦ (x, h t)` with
positive derivative is an oriented coordinate ball, for every orientation of `F × ℝ` that the
height change preserves. -/
theorem IsOrientedBall.prodMap_id {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hφ : IsOrientedBall o φ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t)
    (ho : o.Preserves o (Prod.map (id : F → F) h)) :
    IsOrientedBall o fun q => ((φ q).1, h (φ q).2) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  refine ⟨contMDiff_prodMap_id_comp hh h1, fun p => ?_, fun x hx y hy hxy => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (g := Prod.map (id : F → F) h) (ho (φ p)) (h2 p)
      ((mdifferentiableAt_id (I := I)).prodMap'
        ((hh.differentiable (by simp)) (φ p).2).mdifferentiableAt)
      (h1.mdifferentiableAt (by simp))
  · have he := Prod.ext_iff.1 hxy
    exact h3 hx hy (Prod.ext he.1 (injective_of_deriv_pos hd he.2))

/-- A piece of a band seen through a coordinate ball stays such a piece when the bands and the
ball are composed with the same map, and further bands are added to the family. -/
theorem IsCrossStrip.comp_append {M N : Type*} {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : IsCrossStrip b φ σ) (g : M → N) (b' : Fin n' → ℝ × ℝ → N) :
    IsCrossStrip (Fin.append (fun i p => g (b i p)) b') (fun q => g (φ q)) σ := by
  obtain ⟨i, t₀, c, e, hc, he, hst⟩ := hσ
  refine ⟨Fin.castAdd n' i, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  rw [Fin.append_left, hst t ht s hs]

/-- A skein triple in `F × ℝ` pushed by a height change `h`, each of its three links united with
a fixed framed link pushed by a height change `h'` with no value in common with `h`, is a skein
triple: if the underlying sets of `Sp`, `S0`, `Si` are these unions, then `(Sp, S0, Si)` is a
skein triple.  The orientation of `F × ℝ` is assumed to be preserved by the height change `h`. -/
theorem IsSkeinTriple.union_prodMap_id {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {Lp L0 Li L' Sp S0 Si : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : IsSkeinTriple o Lp L0 Li) {h h' : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) (hh' : ContDiff ℝ ∞ h') (hd' : ∀ t, 0 < deriv h' t)
    (hne : ∀ s t, h s ≠ h' t) (ho : o.Preserves o (Prod.map (id : F → F) h))
    (hSp : (Sp : Set (F × ℝ)) = Prod.map id h '' (Lp : Set (F × ℝ)) ∪
      Prod.map id h' '' (L' : Set (F × ℝ)))
    (hS0 : (S0 : Set (F × ℝ)) = Prod.map id h '' (L0 : Set (F × ℝ)) ∪
      Prod.map id h' '' (L' : Set (F × ℝ)))
    (hSi : (Si : Set (F × ℝ)) = Prod.map id h '' (Li : Set (F × ℝ)) ∪
      Prod.map id h' '' (L' : Set (F × ℝ))) :
    IsSkeinTriple o Sp S0 Si := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLp, hover, hunder⟩, hp, h0, hi, hp0, hpi⟩ := hL
  obtain ⟨n', b', hb', hL'⟩ := L'.exists_bands
  have hinj : Function.Injective h := injective_of_deriv_pos hd
  have himg : ∀ X : Set (EuclideanSpace ℝ (Fin 3)),
      (fun q => ((φ q).1, h (φ q).2)) '' X = Prod.map (id : F → F) h '' (φ '' X) := fun X =>
    Set.image_comp (Prod.map (id : F → F) h) φ X
  refine ⟨fun q => ((φ q).1, h (φ q).2), hφ.prodMap_id hh hd ho,
    ⟨n + n', Fin.append (fun i p => ((b i p).1, h (b i p).2))
      (fun i p => ((b' i p).1, h' (b' i p).2)),
      hb.append_prodMap_id hb' hh hd hh' hd' hne, ?_,
      hover.comp_append (Prod.map (id : F → F) h) _,
      hunder.comp_append (Prod.map (id : F → F) h) _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSp, bandSet_append]
    have e₁ := bandSet_comp (Prod.map (id : F → F) h) b
    have e₂ := bandSet_comp (Prod.map (id : F → F) h') b'
    rw [← hLp] at e₁
    rw [← hL'] at e₂
    exact (congrArg₂ _ e₁ e₂).symm
  · rw [hSp, himg, himg, union_inter_image hinj hne, hp]
  · rw [hS0, himg, himg, union_inter_image hinj hne, h0]
  · rw [hSi, himg, himg, union_inter_image hinj hne, hi]
  · rw [hSp, hS0, himg, union_diff_image hinj hne, union_diff_image hinj hne, hp0]
  · rw [hSp, hSi, himg, union_diff_image hinj hne, union_diff_image hinj hne, hpi]

/-- The union with a trivial framed knot in `F × ℝ`, pushed by a height change `h` and united
with a fixed framed link pushed by a height change `h'` with no value in common with `h`, is a
union with a trivial framed knot: if the underlying sets of `S` and `S'` are the unions of the
pushed `L`, respectively `Lo`, with the pushed `L'`, and `Lo` is the union of `L` with a trivial
framed knot, then `S'` is the union of `S` with a trivial framed knot. -/
theorem IsTrivialUnion.union_prodMap_id {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {L Lo L' S S' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : IsTrivialUnion o L Lo)
    {h h' : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t)
    (hne : ∀ s t, h s ≠ h' t) (ho : o.Preserves o (Prod.map (id : F → F) h))
    (hS : (S : Set (F × ℝ)) = Prod.map id h '' (L : Set (F × ℝ)) ∪
      Prod.map id h' '' (L' : Set (F × ℝ)))
    (hS' : (S' : Set (F × ℝ)) = Prod.map id h '' (Lo : Set (F × ℝ)) ∪
      Prod.map id h' '' (L' : Set (F × ℝ))) :
    IsTrivialUnion o S S' := by
  obtain ⟨φ, hφ, hdisj, hLo⟩ := hL
  have hinj : Function.Injective h := injective_of_deriv_pos hd
  have himg : ∀ X : Set (EuclideanSpace ℝ (Fin 3)),
      (fun q => ((φ q).1, h (φ q).2)) '' X = Prod.map (id : F → F) h '' (φ '' X) := fun X =>
    Set.image_comp (Prod.map (id : F → F) h) φ X
  refine ⟨fun q => ((φ q).1, h (φ q).2), hφ.prodMap_id hh hd ho, ?_, ?_⟩
  · rw [himg, hS, Set.disjoint_union_right]
    exact ⟨Set.disjoint_image_of_injective (Function.injective_id.prodMap hinj) hdisj,
      disjoint_image_of_forall_ne hne _ _⟩
  · rw [himg, hS', hS, hLo, Set.image_union, Set.union_right_comm]

section Stack

variable {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}

/-- Stacking a skein triple on top of a fixed framed link gives a skein triple. -/
theorem IsSkeinTriple.stack_left {Lp L0 Li Sp S0 Si : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : IsSkeinTriple o Lp L0 Li) (ho : o.Preserves o (Prod.map (id : F → F) up))
    (hSp : (Sp : Set (F × ℝ)) = Prod.map id up '' (Lp : Set (F × ℝ)) ∪
      Prod.map id down '' (L' : Set (F × ℝ)))
    (hS0 : (S0 : Set (F × ℝ)) = Prod.map id up '' (L0 : Set (F × ℝ)) ∪
      Prod.map id down '' (L' : Set (F × ℝ)))
    (hSi : (Si : Set (F × ℝ)) = Prod.map id up '' (Li : Set (F × ℝ)) ∪
      Prod.map id down '' (L' : Set (F × ℝ))) :
    IsSkeinTriple o Sp S0 Si :=
  hL.union_prodMap_id contDiff_up deriv_up_pos contDiff_down deriv_down_pos up_ne_down ho hSp hS0
    hSi

/-- Stacking a fixed framed link on top of a skein triple gives a skein triple. -/
theorem IsSkeinTriple.stack_right {Lp L0 Li Sp S0 Si : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : IsSkeinTriple o Lp L0 Li) (ho : o.Preserves o (Prod.map (id : F → F) down))
    (hSp : (Sp : Set (F × ℝ)) = Prod.map id up '' (L' : Set (F × ℝ)) ∪
      Prod.map id down '' (Lp : Set (F × ℝ)))
    (hS0 : (S0 : Set (F × ℝ)) = Prod.map id up '' (L' : Set (F × ℝ)) ∪
      Prod.map id down '' (L0 : Set (F × ℝ)))
    (hSi : (Si : Set (F × ℝ)) = Prod.map id up '' (L' : Set (F × ℝ)) ∪
      Prod.map id down '' (Li : Set (F × ℝ))) :
    IsSkeinTriple o Sp S0 Si :=
  hL.union_prodMap_id contDiff_down deriv_down_pos contDiff_up deriv_up_pos
    (fun s t => (up_ne_down t s).symm) ho (hSp.trans (Set.union_comm _ _))
    (hS0.trans (Set.union_comm _ _)) (hSi.trans (Set.union_comm _ _))

/-- Stacking the union of a framed link with a trivial framed knot on top of a fixed framed link
gives the union of the stack with a trivial framed knot. -/
theorem IsTrivialUnion.stack_left {L Lo S S' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : IsTrivialUnion o L Lo) (ho : o.Preserves o (Prod.map (id : F → F) up))
    (hS : (S : Set (F × ℝ)) = Prod.map id up '' (L : Set (F × ℝ)) ∪
      Prod.map id down '' (L' : Set (F × ℝ)))
    (hS' : (S' : Set (F × ℝ)) = Prod.map id up '' (Lo : Set (F × ℝ)) ∪
      Prod.map id down '' (L' : Set (F × ℝ))) :
    IsTrivialUnion o S S' :=
  hL.union_prodMap_id contDiff_up deriv_up_pos up_ne_down ho hS hS'

/-- Stacking a fixed framed link on top of the union of a framed link with a trivial framed knot
gives the union of the stack with a trivial framed knot. -/
theorem IsTrivialUnion.stack_right {L Lo S S' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : IsTrivialUnion o L Lo) (ho : o.Preserves o (Prod.map (id : F → F) down))
    (hS : (S : Set (F × ℝ)) = Prod.map id up '' (L' : Set (F × ℝ)) ∪
      Prod.map id down '' (L : Set (F × ℝ)))
    (hS' : (S' : Set (F × ℝ)) = Prod.map id up '' (L' : Set (F × ℝ)) ∪
      Prod.map id down '' (Lo : Set (F × ℝ))) :
    IsTrivialUnion o S S' :=
  hL.union_prodMap_id contDiff_down deriv_down_pos (fun s t => (up_ne_down t s).symm) ho
    (hS.trans (Set.union_comm _ _)) (hS'.trans (Set.union_comm _ _))

end Stack

end Skein
