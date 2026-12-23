import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointTransfer

/-!
# Surfaces on common points upside down

A surface read on common points is, upside down, read on the same points with the ends exchanged.
So the surface with vertical seams between equal states is the identity upside down as well.

## Main results

* `Canon.ClarkMorrisonWalker.IsPointSurface.reverse`,
  `Canon.ClarkMorrisonWalker.ofSurface_reverse_crossingMate_refl`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum DisorientedSurface CategoryTheory

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {E : Type} [Fintype E]
  {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
  {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)} {j : Setoid E} {w : E → ℤ}

/-- Turning a surface upside down exchanges the ends of its points. -/
theorem IsPointSurface.reverse (h : IsPointSurface Y p q j w) :
    IsPointSurface Y.reverse q p j w := by
  obtain ⟨L, hL, hreg⟩ := h.exists_label
  have hswap : Bijective (swapAtom (S := disorientedSmoothing D B)
      (T := disorientedSmoothing D' B') (Z := Y.Seam)) :=
    ⟨LeftInverse.injective (g := swapAtom) (by rintro (a | a | a) <;> rfl),
      LeftInverse.surjective
        (g := swapAtom (S := disorientedSmoothing D' B') (T := disorientedSmoothing D B))
        (by rintro (a | a | a) <;> rfl)⟩
  refine ⟨fun z => (h.seamOf_surjective z).elim fun m hm => ⟨m.swap, ?_⟩, h.exists_upper,
    h.exists_lower, fun e e' hj hne => ?_, fun e he => h.weight_eq_zero e fun x hx =>
        (he x hx).symm,
    fun a => L (swapAtom a), ?_, ?_⟩
  · show Y.seamOf m.swap.swap = z
    rwa [Sum.swap_swap]
  · obtain ⟨x, hx, hx'⟩ := h.exists_end e e' hj hne
    exact ⟨x, hx, hx'.symm⟩
  · rintro e a ⟨z, c, hz, hc, rfl⟩
    refine hL e _ ⟨z.swap, c.swap, ?_, ?_, ?_⟩
    · rcases z with P | P <;> exact hz
    · rcases z with P | P <;> rcases c with c | c <;> exact hc
    · rcases c with (c | y) | (c | y) <;> rfl
  · show Y.regions.map (ComponentData.map swapAtom) = _
    rw [hreg]
    exact map_labelComponents hswap (fun a c => by rcases a with a | a | a <;>
      rcases c with c | c | c <;> exact Iff.rfl) fun a => by rcases a with a | a | a <;> rfl

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The surface with vertical seams between equal states is the identity upside down. -/
theorem ofSurface_reverse_crossingMate_refl (D : LinkDiagram) (B : Finset (Fin D.numCrossings))
    (hf : (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B B)
      (samePoint D)).reverse.IsUndotted) :
    (UndottedDisorientedCob.ofSurface (stateSurface
      (isSeamPairing_crossingMate (Equiv.refl _) B B) (samePoint D)).reverse hf :
        StateHom R ω B B) = 𝟙 _ := by
  have hs := ((isCarried_self D).isPointSurface B B (isCarried_self D).samePoint_iff).reverse
  have hj : carriedStrands (E := MarkedPoint D.toUnorientedDiagram) Sum.inl
      (fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D B ((Equiv.refl _) c)) =
      cutSetoid D (IsDisorientedAt D B) := by
    rw [carriedStrands_inl]
    exact congrArg _ (funext fun c => propext (and_self_iff))
  have hw : cylinderWeight (Equiv.refl _) some some B B = fun _ => 0 := by
    funext e
    rcases e with x | i <;> simp [cylinderWeight]
  refine Subtype.ext (Eq.trans ?_
    ((CategoryTheory.Quotient.functor _).map_id (Free.of R (disorientedSmoothing D B))))
  refine congrArg (fun Y => DisorientedLocalCob.ofCombination (Finsupp.single Y 1))
    (DottedDisorientedCobordism.mk_eq_mk_iff.2
      (hs.isHomeomorphic (isPointSurface_refl D B) hj hw fun m m' => ?_))
  -- both ends of a vertical seam carry one mark, so exchanging them changes no seam
  refine Iff.trans (seamOf_iff_of_mate (Y := stateSurface
    (isSeamPairing_crossingMate (Equiv.refl _) B B) (samePoint D))
    (Y' := DisorientedSurface.refl (disorientedSmoothing D B)) (fun m => ?_) m.swap m'.swap)
    (by rcases m with m | m <;> rcases m' with m' | m' <;> exact Iff.rfl)
  refine (mate_stateSurface _ _ m).trans ?_
  rcases m with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
  · exact (crossingMate_inl_of_dis (σ := Equiv.refl _) hc hc t).trans
      (mate_refl (disorientedSmoothing D B) _).1.symm
  · exact (crossingMate_inr_of_dis (σ := Equiv.refl _) hc hc t).trans
      (mate_refl (disorientedSmoothing D B) _).2.symm

end Canon.ClarkMorrisonWalker
