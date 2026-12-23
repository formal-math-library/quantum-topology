/-
The functor of a system of discs is quasi-fully faithful.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Decompose
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.FreeDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.ZeroValues
import Canon.Lemmas.StatementNotions.OpenModuli.NerveCells
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Pairings

/-!
# The functor of a system of discs

Every filling system of a thick surface is the filling system of the seams of a dissection. So the
dissections give a basis of the chains of surfaces without outgoing boundaries that is carried to
one cell for each orbit of filling systems: the functor of a system of discs is quasi-fully
faithful.

## Main results

* `StatementNotions.OpenModuli.Dissection.exists_filling_eq`: the filling systems of dissections.
* `StatementNotions.OpenModuli.isQuasiFullyFaithful_of_hasDiscCells`: the functor.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily ChainFactorization.DerivedExtension TheoryCalabiYau

attribute [local instance] inhabitedExtendedSimplex

variable {L K : Type u}

/-- The branes at the two ends of a part of the free boundary agree. -/
theorem SurfaceFamily.branes_next {α β : OpenClosedBoundary L} {n : ℕ} (X : SurfaceFamily α β n)
    (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    Sum.elim α.src β.tgt e = Sum.elim α.tgt β.src (X.next e) := by
  obtain ⟨z, x, -, -, hx⟩ := X.exists_mk_eq_side ((ExtendedSimplex.chart n).symm 0) e e.isRight
  have h1 := label_eq_of_mk_eq_side hx
  have h2 := label_eq_of_mk_eq_side (hx.trans (X.side_next e).symm)
  rw [h1] at h2
  generalize X.next e = e' at h2 ⊢
  rcases e with e | e <;> rcases e' with e' | e' <;> exact h2

variable [Field K] [CharZero K]
  {d : ℤ} {D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d}
  {X Y : Open K d L}

/-- Unions of discs with the same next open boundaries as a surface. -/
theorem HasDiscCells.exists_next_eq (hD : HasDiscCells D)
    (S : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0) {s : Multiset L}
    (h : Y.obj.boundary.numOpen = 0 ∨ s = 0 ∧
      (∀ e, S.next e ≠ e ∧ S.next (S.next e) = e) ∧ (∀ o, (S.next (.inl o)).isRight)) :
    ∃ W : DiscCells D X Y, W.free = s ∧ W.surface.next = S.next := by
  obtain ⟨l, hl⟩ := CellList.exists_isDiscs (π := S.next.symm) X.property Y.property (fun e => by
    have := S.branes_next (S.next.symm e)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm) s
  obtain ⟨W, -, hW, hn⟩ := hD hl (h.imp id fun ⟨h0, h1, h2⟩ => by
    rw [show S.next.symm = S.next from Equiv.ext fun e => S.next.symm_apply_eq.2 (h1 e).2.symm]
    exact ⟨h0, h1, h2⟩)
  exact ⟨W, hW, hn⟩

namespace Dissection

/-- **Every filling system** of a thick surface without outgoing boundaries is the one of the seams
of a dissection. -/
theorem exists_filling_eq (hD : HasDiscCells D)
    {S : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0} (hS : S.IsThick)
    (hY : Y.obj.boundary.numOpen = 0) (A : S.Fillings) : ∃ p : Dissection D S, p.filling = A := by
  obtain ⟨γ, B, C, Z, i, j, φ, h, hφ, hγ, hBC, hB, hC, hA⟩ := hS.exists_isComposite A.2 default
  let M : Open K d L := ⟨⟨γ⟩, hγ⟩
  obtain ⟨s, hs⟩ := exists_isDiscs_next fun x => (hBC.left x).1
  obtain ⟨t, ht⟩ := exists_isDiscs_next hBC.right
  obtain ⟨V, rfl, hV⟩ := hD.exists_next_eq (X := X) (Y := M) B (.inr
    ⟨hs.eq_zero fun x => (hBC.left x).2, fun e => ⟨hBC.next_ne e, hBC.next_next e⟩,
      hBC.isRight_next⟩)
  obtain ⟨W, rfl, hW⟩ := hD.exists_next_eq (X := M) (Y := Y) C (s := t) (.inl hY)
  obtain ⟨ψ, hψ⟩ := V.exists_isSmoothIso hB (hV ▸ hs)
  obtain ⟨χ, hχ⟩ := W.exists_isSmoothIso hC (hW ▸ ht)
  have hVW : AreStripsDiscs V.surface W.surface :=
    { left := fun x => ⟨V.isDiscs_surface.simplyConnectedSpace x, by
        obtain ⟨x, rfl⟩ := hψ.surjective default x
        rw [hψ.endsAt_apply]
        exact (hBC.left x).2⟩
      right := W.isDiscs_surface.simplyConnectedSpace
      next_next := hV ▸ hBC.next_next
      next_ne := hV ▸ hBC.next_ne
      isRight_next := hV ▸ hBC.isRight_next
      stable := hV ▸ hW ▸ hBC.stable }
  obtain ⟨Z', i', j', h'⟩ := exists_isComposite V.surface W.surface
  obtain ⟨ω, hω, hi, hj⟩ := h.exists_isSmoothIso h' hψ hχ
  obtain ⟨ω', hω', hωω, -⟩ := hω.exists_symm
  refine ⟨⟨M, V, W, Z', i', j', _, hVW, h', hω'.trans hφ⟩, Subtype.ext ?_⟩
  rw [hA, ← h.range_arcs_union_eq hBC.left hBC.next_next hBC.isRight_next]
  have hl : hχ.isEmbeddingFamily.arcs '' C.leastArcs = W.surface.leastArcs :=
    image_leastArcs hχ.isEmbeddingFamily hχ.surjective (f := id) Function.surjective_id (by
      rintro (k | k) b z
      exacts [(hχ.incoming k b z).symm, (hχ.outgoing k b z).symm])
  exact (congrArg (_ '' ·) ((congrArg (_ ∪ _ '' ·) hl.symm).trans
    (IsEmbeddingFamily.image_range_union h.left.isEmbeddingFamily h.right.isEmbeddingFamily
      h'.left.isEmbeddingFamily h'.right.isEmbeddingFamily hψ.isEmbeddingFamily hψ.surjective
      hχ.isEmbeddingFamily hω.isEmbeddingFamily hi hj _).symm)).trans
    (hω.isEmbeddingFamily.image_arcs_comp _ _ (fun b x => congrArg (φ b) (hωω b x).symm) _)

end Dissection

/-- **The values of a system of discs** are a quasi-isomorphism on the chains of surfaces without
outgoing boundaries. -/
theorem isHomologyIso_functor [CharZero K] (hD : HasDiscCells D)
    (hY : Y.obj.boundary.numOpen = 0) : IsHomologyIso (ChainDGCategory.d X Y)
      (ChainDGCategory.d (D.functor.obj X) (D.functor.obj Y)) (mapLinear D.functor X Y) := by
  have hT := isSmooth_orientationTheory L
  let o (i : ThickType (boundaryType X).1 (boundaryType Y).1) :
      (orientationTheory L).Or i.surface := (hT.nonempty i.surface).some
  choose dim hdim using
    fun i : ThickType (boundaryType X).1 (boundaryType Y).1 => i.surface.exists_dim K
  refine isHomologyIso_of_cells (coverFillingFlags o) d hdim (fun i A => ?_)
    (LinearMap.ext fun f => D.functor.map_d f) (Dissection.span_chain hD hY)
    (b := fun i p => ⟨p.filling⟩) (fun i p => ?_) (fun i A => ?_) (fun i p p' g h => ?_)
    fun i p h => p.chain_eq_zero hY h
  · have := i.isThick_surface.finite_stabilizer A.down
    exact (Set.toFinite (MulAction.stabilizer i.surface.MappingClassGroup A.down :
      Set i.surface.MappingClassGroup)).subset fun g hg => congrArg ULift.down hg
  · obtain ⟨z, hz, h⟩ := p.exists_isCell o (hdim i)
    exact ⟨z, hz.1, hz.2, h⟩
  · obtain ⟨p, hp⟩ := Dissection.exists_filling_eq hD i.isThick_surface hY A.down
    exact ⟨p, 1, by rw [hp, one_smul]⟩
  · obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
    have hγ : IsSmoothIso i.surface i.surface fun _ => γ.1 := γ.2
    obtain ⟨ψ, hψ, hψ', -⟩ := p'.isSmoothIso.exists_symm
    have h1 := congrArg (hψ.isEmbeddingFamily.arcs '' ·) (congrArg (fun A => A.down.1) h)
    obtain ⟨ε, hε⟩ := p.exists_chain_eq_smul p' hY ((p.isSmoothIso.trans hγ).trans hψ)
      (Subtype.ext ((((p.isSmoothIso.trans hγ).isEmbeddingFamily.image_arcs_comp
        hψ.isEmbeddingFamily _ (fun _ _ => rfl) _).symm.trans (congrArg
          (hψ.isEmbeddingFamily.arcs '' ·) (p.isSmoothIso.isEmbeddingFamily.image_arcs_comp
            hγ.isEmbeddingFamily _ (fun _ _ => rfl) _).symm)).trans
        (h1.symm.trans ((p'.isSmoothIso.isEmbeddingFamily.image_arcs_comp hψ.isEmbeddingFamily
          (.refl _) (fun b x => (hψ' b x).symm) _).trans
            (IsEmbeddingFamily.image_arcs_eq_self _ (fun _ _ => rfl) _)))))
    exact ⟨_, hε⟩

/-- **The functor of a system of discs** is quasi-fully faithful. -/
theorem isQuasiFullyFaithful_of_hasDiscCells [CharZero K] (hD : HasDiscCells D) :
    IsQuasiFullyFaithful D.functor :=
  D.isQuasiFullyFaithful_functor fun _ => isHomologyIso_functor hD rfl

end StatementNotions.OpenModuli

end
