/-
The groups of codes of vertical vertices as groups of Seifert fibre spaces with mirrors.
-/
import Canon.Lemmas.Links3.Proofs.Seifert.VerticalCode
import Canon.Published3.Seifert.MirroredGroup

/-!
# Seifert fibre spaces with mirrors in their boundary

The proofs that decide isomorphism of the groups of graph manifolds adjoin reflections to the group
of a Seifert fibred piece, one for a boundary torus that is a mirror and one for every annulus of a
chain.  This is the official orbifold fundamental group of the piece with these mirrors, and the
listed presentation of a code presents it.

## Main results

* `Published3.Links.MirroredSeifert.exists_presentation_equiv`: the listed presentation of a code.
* `Published3.Links.MirroredSeifert.exists_verticalGroup_equiv`: the group of a vertical vertex.
-/

open LowDimensionalTopology LowDimensionalTopology.Fibred

namespace Published3.Links.MirroredSeifert

open Published3.Seifert SeifertBordered

variable {ε : Bool} {g n r : ℕ} {p : Fin r → ℕ × ℤ} {μ : Fin n → Option ℕ}

/-- A reflection is an involution. -/
theorem reflection_mul_self (j : Fin n) (i : Fin ((μ j).getD 1)) :
    (MirroredGroup.reflection j i : MirroredGroup ε g p μ) * MirroredGroup.reflection j i = 1 := by
  have h := PresentedGroup.one_of_mem (rels := mirroredRelators ε g p μ)
    (Or.inr ⟨⟨j, i⟩, Or.inl rfl⟩)
  rwa [map_pow, pow_two] at h

/-- The fibre commutes with the reflections. -/
theorem commute_fibre (j : Fin n) (i : Fin ((μ j).getD 1)) :
    Commute (MirroredGroup.ofBordered BorderedGroup.fibre : MirroredGroup ε g p μ)
      (MirroredGroup.reflection j i) := by
  have h := PresentedGroup.one_of_mem (rels := mirroredRelators ε g p μ)
    (Or.inr ⟨⟨j, i⟩, Or.inr (Or.inl rfl)⟩)
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h
  exact h.symm

/-- A boundary circle under a mirror commutes with the reflection. -/
theorem commute_boundaryLoop {j : Fin n} (hj : μ j = none) (i : Fin ((μ j).getD 1)) :
    Commute (MirroredGroup.ofBordered (BorderedGroup.boundaryLoop j) : MirroredGroup ε g p μ)
      (MirroredGroup.reflection j i) := by
  have h := PresentedGroup.one_of_mem (rels := mirroredRelators ε g p μ)
    (Or.inr ⟨⟨j, i⟩, Or.inr (Or.inr ⟨hj, rfl⟩)⟩)
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h
  exact h.symm

variable {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin n → Bool} {len : Fin n → ℕ}

/-- **The group of a vertical vertex** is the group of the Seifert fibre space with mirrors.  A
circle with a mirror has one reflection, and the chain of a circle has one for every annulus. -/
theorem exists_verticalGroup_equiv (hfull : full = fun j => (μ j).isNone)
    (hlen : len = fun j => (μ j).getD 1) :
    ∃ φ : VerticalGroup ε g α β full len ≃* MirroredGroup ε g (fun i => (α i, β i)) μ,
      (∀ b, φ (vIncl b) = MirroredGroup.ofBordered (borderedGroupEquiv α β ε g n b)) ∧
      ∀ (j : Fin n) (i : Fin (len j)) (i' : Fin ((μ j).getD 1)), (i : ℕ) = i' →
        φ (vMirror ⟨j, i⟩) = MirroredGroup.reflection j i' := by
  subst hfull hlen
  let e := borderedGroupEquiv α β ε g n
  let S := reflectionSubgroup ε g α β (fun j => (μ j).isNone) (fun j => (μ j).getD 1)
  have hsub (x) (b) (hb : b ∈ S x) :
      Commute (MirroredGroup.ofBordered (μ := μ) (e b)) (MirroredGroup.reflection x.1 x.2) := by
    have hf := commute_fibre (ε := ε) (g := g) (p := fun i => (α i, β i)) x.1 x.2
    rw [← borderedGroupEquiv_fibre] at hf
    simp only [S, reflectionSubgroup] at hb
    split at hb
    · next h =>
      refine Subgroup.closure_induction (p := fun b _ => Commute (MirroredGroup.ofBordered
        (μ := μ) (e b)) (MirroredGroup.reflection x.1 x.2)) ?_ ?_ ?_ ?_ hb
      · rintro b (rfl | rfl)
        · have hl := commute_boundaryLoop (ε := ε) (g := g) (p := fun i => (α i, β i))
            (Option.isNone_iff_eq_none.1 h) x.2
          rwa [← borderedGroupEquiv_periph] at hl
        · exact hf
      · rw [map_one, map_one]
        exact Commute.one_left _
      · intro b b' _ _ hb hb'
        rw [map_mul, map_mul]
        exact hb.mul_left hb'
      · intro b _ hb
        rw [map_inv, map_inv]
        exact hb.inv_left
    · obtain ⟨m, rfl⟩ := hb
      change Commute (MirroredGroup.ofBordered (μ := μ) (e (SeifertBordered.fibre ^ m))) _
      rw [map_zpow, map_zpow]
      exact hf.zpow_left m
  let A : MirrorGroup S →* MirroredGroup ε g (fun i => (α i, β i)) μ :=
    MirrorGroup.lift (MirroredGroup.ofBordered.comp e.toMonoidHom)
      (fun x => MirroredGroup.reflection x.1 x.2) (fun x => reflection_mul_self x.1 x.2) hsub
  have hcomm (x) (b) (hb : b ∈ S x) : MirrorGroup.mirror S x * MirrorGroup.incl S b *
      (MirrorGroup.mirror S x)⁻¹ * (MirrorGroup.incl S b)⁻¹ = 1 := by
    rw [(MirrorGroup.commute_mirror S hb).symm.eq, mul_inv_cancel_right, mul_inv_cancel]
  let f : Option (Generator g (r + n) ε) ⊕ (Σ j, Fin ((μ j).getD 1)) → MirrorGroup S :=
    Sum.elim (fun x => MirrorGroup.incl S (e.symm (PresentedGroup.of x))) (MirrorGroup.mirror S)
  have hf (w) : FreeGroup.lift f (FreeGroup.map Sum.inl w) =
      MirrorGroup.incl S (e.symm (PresentedGroup.mk _ w)) :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift f).comp (FreeGroup.map Sum.inl))
      ((MirrorGroup.incl S).comp (e.symm.toMonoidHom.comp (PresentedGroup.mk _))) fun x => by
        simp [f]; rfl) w
  have hfib : e.symm (PresentedGroup.of none) = SeifertBordered.fibre :=
    e.symm_apply_eq.2 (borderedGroupEquiv_fibre α β).symm
  have hper (j) : e.symm (PresentedGroup.of (some (.a (Fin.natAdd r j)))) = periph j :=
    e.symm_apply_eq.2 (borderedGroupEquiv_periph α β j).symm
  let B : MirroredGroup ε g (fun i => (α i, β i)) μ →* MirrorGroup S :=
    PresentedGroup.toGroup (f := f) (by
      rintro _ (⟨w, hw, rfl⟩ | ⟨x, rfl | rfl | ⟨hx, rfl⟩⟩)
      · rw [hf, PresentedGroup.one_of_mem hw, map_one, map_one]
      · rw [map_pow, FreeGroup.lift_apply_of, pow_two]
        exact MirrorGroup.mirror_mul_self S x
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        exact hcomm x _ (hfib ▸ fibre_mem_reflectionSubgroup x)
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        refine hcomm x _ ?_
        rw [hper]
        simp only [S, reflectionSubgroup, hx, Option.isNone_none, if_true]
        exact periph_mem_peripheralSubgroup x.1)
  have hB (b) : B (MirroredGroup.ofBordered b) = MirrorGroup.incl S (e.symm b) :=
    DFunLike.congr_fun (PresentedGroup.ext (φ := B.comp MirroredGroup.ofBordered)
      (ψ := (MirrorGroup.incl S).comp e.symm.toMonoidHom) fun x => by
        rw [MonoidHom.comp_apply, MirroredGroup.ofBordered, PresentedGroup.toGroup.of]
        exact PresentedGroup.toGroup.of _) b
  have hA (b) : A (MirrorGroup.incl S b) = MirroredGroup.ofBordered (e b) :=
    MirrorGroup.lift_incl _ _ _ hsub b
  have hA' (x) : A (MirrorGroup.mirror S x) = MirroredGroup.reflection x.1 x.2 :=
    MirrorGroup.lift_mirror _ _ _ hsub x
  have hB' (x) : B (PresentedGroup.of (.inr x)) = MirrorGroup.mirror S x :=
    PresentedGroup.toGroup.of _
  refine ⟨A.toMulEquiv B (MirrorGroup.hom_ext (MonoidHom.ext fun b => ?_) fun x => ?_)
    (PresentedGroup.ext fun x => ?_), hA, fun j i i' h => ?_⟩
  · simp [hA, hB]
  · rw [MonoidHom.comp_apply, hA']
    exact hB' x
  · rcases x with x | x
    · have h := hB (PresentedGroup.of x)
      rw [MirroredGroup.ofBordered, PresentedGroup.toGroup.of] at h
      rw [MonoidHom.comp_apply, h, hA, e.apply_symm_apply]
      exact PresentedGroup.toGroup.of _
    · rw [MonoidHom.comp_apply, hB', hA']
      rfl
  · obtain rfl : i = i' := Fin.ext h
    exact hA' _

/-- The mirrors on the boundary tori that a code describes: the whole torus, or as many annuli as
the chain has reflections. -/
def mirrors (c : VerticalCode) (j : Fin c.numCircles) : Option ℕ :=
  if c.full j then none else some (c.len j)

open ListedSeifert in
/-- **The presentation of a code** is a presentation of the orbifold fundamental group of the
Seifert fibre space with mirrors in its boundary.  The fibre and the generators of the base come
first, in their order, and then the reflections. -/
theorem exists_presentation_equiv (c : VerticalCode) :
    ∃ φ : MirroredGroup c.1.1 c.1.2 (fun i => (c.orders i, c.invariants i)) (mirrors c) ≃*
        listedGroup (VerticalCode.presentation c),
      (∀ x, φ (MirroredGroup.ofBordered (PresentedGroup.of x)) =
        PresentedGroup.of (number _ _ _ x)) ∧
      ∀ j i, φ (MirroredGroup.reflection j i) = PresentedGroup.of (c.mirrorLetter (j, i)) := by
  obtain ⟨e, -, -, he', he⟩ := VerticalCode.exists_presentation_iso c
  have hlen : c.len = fun j => (mirrors c j).getD 1 := funext fun j => by
    rw [mirrors]
    split_ifs with h
    · simp only [VerticalCode.full, VerticalCode.len, circleMirror, circleLen] at h ⊢
      generalize c.circle j = x at h ⊢
      rcases x with ⟨k, _ | m⟩ | l <;> simp_all
    · rfl
  obtain ⟨ψ, h1, h2⟩ := exists_verticalGroup_equiv (ε := c.1.1) (g := c.1.2) (μ := mirrors c)
    (α := c.orders) (β := c.invariants) (full := c.full)
    (funext fun j => by cases h : c.full j <;> simp [mirrors, h]) hlen
  refine ⟨ψ.symm.trans e, fun x => ?_, fun j i => ?_⟩
  · obtain ⟨y, rfl⟩ := (Equiv.optionCongr
      (SeifertPresentation.generatorEquiv c.1.2 (c.numCones + c.numCircles) c.1.1)).surjective x
    have h := h1 (PresentedGroup.of y)
    rw [borderedGroupEquiv_of] at h
    refine (congrArg e (ψ.symm_apply_eq.2 h.symm)).trans ((he y).trans ?_)
    exact congrArg PresentedGroup.of (number_map y).symm
  · have h := h2 j ⟨i, by rw [hlen]; exact i.2⟩ i rfl
    exact (congrArg e (ψ.symm_apply_eq.2 h.symm)).trans (he' _)

end Published3.Links.MirroredSeifert
