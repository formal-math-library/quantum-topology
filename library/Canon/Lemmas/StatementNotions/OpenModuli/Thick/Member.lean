/-
Families of surfaces with constant collars are families of complex structures on one surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.BijectiveFamily
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Isotopies

/-!
# Families of surfaces with constant collars

A family of surfaces whose collars are constant is a family of complex structures on any of its
members. A smooth isomorphism between families of complex structures on one surface is a
diffeomorphism, followed by a family of diffeomorphisms that are isotopic to the identity.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_isIso`
* `StatementNotions.OpenModuli.SurfaceFamily.IsSmoothIso.exists_isSimplex`
-/

open ChainFactorization Set Function Topology Manifold
open StableMappingClass.EarleEells StableMappingClass.Classifying
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

attribute [local instance] inhabitedExtendedSimplex

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ} {X : SurfaceFamily α β n}
  {Y : SurfaceFamily α β 0}

theorem IsThick.incoming_eq (h : X.IsThick) (i : Fin α.numOpen) (b b' : ExtendedSimplex n)
    (z : halfAnnulus) : X.incoming i b z = X.incoming i b' z := by
  obtain ⟨R, o, e, -, -, he⟩ := h
  have h1 : ∀ b, X.incoming i b z = e (.inl i) z.1 := fun b => by
    rw [← he b _ _ z.2.1 z.2.2]
    exact congrArg (X.incoming i b) (Subtype.ext (coe_toHalfAnnulus z.2)).symm
  rw [h1, h1]

theorem IsThick.outgoing_eq (h : X.IsThick) (j : Fin β.numOpen) (b b' : ExtendedSimplex n)
    (z : halfAnnulus) : X.outgoing j b z = X.outgoing j b' z := by
  obtain ⟨R, o, e, -, -, he⟩ := h
  have hz := halfTurn_mem z.2.1 z.2.2
  have h1 : ∀ b, X.outgoing j b z = e (.inr j) (halfTurn z.1) := fun b => by
    rw [← he b _ _ hz.1 hz.2]
    refine congrArg (X.outgoing j b) (Subtype.ext ?_)
    rw [comp_apply, halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans z.2.1)),
      coe_toHalfAnnulus z.2]
  rw [h1, h1]

/-- A family with constant collars is smoothly isomorphic to the constant family of one member. -/
theorem IsThick.isSmoothIso (h : X.IsThick) :
    IsSmoothIso (family (default : (X.comap fun _ : Fin 1 => 0).Structures n)) X fun _ x => x := by
  refine ⟨⟨.refl _, fun b (x : X.carrier) v => ?_, fun b x y h =>
    congrArg X.label (Subtype.ext h.symm)⟩, fun _ => surjective_id,
    fun i _ _ => h.incoming_eq i _ _ _, fun j _ _ => h.outgoing_eq j _ _ _⟩
  have hid : mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : X.carrier => x) x = .id ℝ _ := mfderiv_id
  obtain ⟨s, t, ht, h1⟩ := X.isComplexFamily.oriented (X.isComplexFamily.comp_self b x)
    (b₀ := b) (fun v => ⟨0, 1, one_pos, by simp⟩) (ExtendedSimplex.map (fun _ : Fin 1 => 0) default)
      v
  refine ⟨s, t, ht, ?_⟩
  change mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : X.carrier => x) x _ = s • mfderiv (𝓡∂ 2) (𝓡∂ 2)
    (fun x : X.carrier => x) x _ + t • X.J b x (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : X.carrier => x) x _)
  rw [hid]
  exact h1

/-- **A family with constant collars** is a family of complex structures on any surface that is
smoothly isomorphic to a member. -/
theorem IsThick.exists_isIso (h : X.IsThick) {φ}
    (hφ : IsSmoothIso Y (X.comap fun _ : Fin 1 => 0) φ) :
    ∃ J : Y.Structures n, IsIso (family J) X fun _ => φ default := by
  have h1 : IsSmoothIso Y (X.comap fun _ : Fin 1 => 0) fun _ => φ default := by
    have : φ = fun _ => φ default := funext fun b => congrArg φ (Subsingleton.elim _ _)
    exact this ▸ hφ
  exact ⟨_, isIso_pullStructures ((h1.const default default).trans h.isSmoothIso)⟩

theorem isCompact_compl_collars (Y : SurfaceFamily α β 0) : IsCompact Y.collarsᶜ :=
  (Y.isCompact_core default).of_isClosed_subset Y.isOpen_collars.isClosed_compl
    (compl_subset_compl.2 (union_subset_union (iUnion_mono fun _ => image_subset_range _ _)
      (iUnion_mono fun _ => image_subset_range _ _)))

/-- **A smooth isomorphism** between families of complex structures on one surface is a
diffeomorphism, followed by isotopies. -/
theorem IsSmoothIso.exists_isSimplex {J J' : Y.Structures n}
    {φ : ExtendedSimplex n → Y.carrier → Y.carrier} (h : IsSmoothIso (family J) (family J') φ) :
    ∃ (γ : Y.diffeomorphisms) (ψ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) Y.collars),
      (smoothIsotopyGroup (𝓡∂ 2) Y.collars).IsSimplex ψ ∧ ∀ b x, φ b x = (ψ b).1 (γ.1 x) := by
  let b₀ : ExtendedSimplex n := HigherBord.ExtSimplex.vertex 0
  let γ : Y.diffeomorphisms := ⟨.ofBijective (φ b₀) ⟨h.injective b₀, h.surjective b₀⟩, h.member b₀⟩
  have h' : IsSmoothIso (family J) (family J') fun b => φ b ∘ γ.1.symm :=
    (isSmoothIso_of_mem (γ⁻¹).2 J J).trans h
  have hK : ∀ b, ∀ x ∈ Y.collars, φ b (γ.1.symm x) = x := fun b x hx => by
    have hx' : γ.1.symm x = x := γ.1.symm_apply_eq.2 (apply_eq_of_mem_collars γ.2 hx).symm
    rw [hx']
    rcases hx with hx | hx
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
      exact h.incoming i b z
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hx
      exact h.outgoing j b z
  -- families of diffeomorphisms over vector spaces
  have hF {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {σ : V → ExtendedSimplex n} (hσ : ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ σ) :
      ∃ F : Move (𝓡∂ 2) V Y.carrier, ∀ v x, F.toFun (v, x) = φ (σ v) (γ.1.symm x) := by
    obtain ⟨F, hF⟩ := exists_move_of_bijective (k := fun p => φ (σ p.1) (γ.1.symm p.2))
      (h'.isEmbeddingFamily.contMDiff_uncurry.comp ((hσ.comp contMDiff_fst).prodMk contMDiff_snd))
      Y.isCompact_compl_collars (fun q x hx => hK _ x (notMem_compl_iff.1 hx))
      (fun q => ⟨h'.injective (σ q), h'.surjective (σ q)⟩)
      fun q x => (h'.isEmbeddingFamily.isInvertible_mfderiv (σ q) x).injective
    exact ⟨F, fun v x => congrFun hF (v, x)⟩
  refine ⟨γ, fun b => ⟨.ofBijective _ ⟨h'.injective b, h'.surjective b⟩, ?_⟩, ?_, fun b x => ?_⟩
  · obtain ⟨F, hF⟩ := hF (σ := fun t : ℝ => simplexPoint (b₀.1 + t • (b.1 - b₀.1)))
      (contMDiff_simplexPoint.comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff)
    refine ⟨F, fun x => ?_, fun x => ?_, fun t x hx => (hF t x).trans (hK _ x hx)⟩
    · rw [hF, zero_smul, add_zero, simplexPoint_val]
      exact γ.1.apply_symm_apply x
    · rw [hF, one_smul, add_sub_cancel, simplexPoint_val]
      rfl
  · exact hF contMDiff_simplexPoint
  · exact (congrArg (φ b) (γ.1.symm_apply_apply x)).symm

end StatementNotions.OpenModuli.SurfaceFamily

end
