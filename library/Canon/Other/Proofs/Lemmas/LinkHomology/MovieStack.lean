import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.ElementaryExamples
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieTransport

/-!
# Movies of stacks and of products

Movies of two collared cobordisms run one after the other are a movie of their stack, with the
composite of their formal maps; the product cobordism has a movie with the identity map. These
make the formal complex a functor once isotopic movies have equal maps.
-/

noncomputable section

open Set CategoryTheory

namespace Canon

variable {L₀ L₁ L₂ : Link} {S : LinkCobordism L₀ L₁} {T : LinkCobordism L₁ L₂}

namespace LinkCobordism

variable (hS : S.IsCollared) (hT : T.IsCollared)

/-- The lower half of a stack is the first cobordism at half speed. -/
theorem agreesRetimed_stack_lower : AgreesRetimed S (stack S T hS hT) 0 1 (1 / 2) 0 := by
  have hr : ∀ x t, rescale 0 (x, (1 / 2 : ℝ) * t + 0) = (x, t) := fun x t => by
    simp [rescale_apply]
  have hm : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      (x, (1 / 2 : ℝ) * t + 0) ∈ stackCarrier S T ↔ (x, t) ∈ S.carrier := fun x t ht => by
    rw [mem_stackCarrier, hr, or_iff_left_iff_imp]
    intro hx
    have h := (time_upper hx).1
    obtain rfl : t = 1 := le_antisymm ht.2 (by dsimp at h; linarith)
    have h0 : (x, (0 : ℝ)) ∈ T.carrier := by simpa [rescale_apply] using hx
    exact S.slice_one.1.superset (T.slice_zero.1.subset h0)
  refine ⟨by norm_num, hm, fun t ht L hL => ⟨?_, fun i s => ?_⟩⟩
  · exact (Set.ext fun x => hm x t ht).trans hL.1
  · obtain ⟨w, hw, hpos⟩ := hL.2 i s
    refine ⟨(w.1, w.2 / 2), by simpa using hw, Or.inl ?_⟩
    rw [hr, stretch_apply, stretch_apply]
    simpa [mul_div_cancel₀] using hpos

/-- The upper half of a stack is the second cobordism at half speed. -/
theorem agreesRetimed_stack_upper : AgreesRetimed T (stack S T hS hT) 0 1 (1 / 2) (1 / 2) := by
  have hr : ∀ x t, rescale 1 (x, (1 / 2 : ℝ) * t + 1 / 2) = (x, t) := fun x t => by
    simp [rescale_apply]; ring
  have hm : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      (x, (1 / 2 : ℝ) * t + 1 / 2) ∈ stackCarrier S T ↔ (x, t) ∈ T.carrier := fun x t ht => by
    rw [mem_stackCarrier, hr, or_iff_right_iff_imp]
    intro hx
    have h := (time_lower hx).2
    obtain rfl : t = 0 := le_antisymm (by dsimp at h; linarith) ht.1
    have h1 : (x, (1 : ℝ)) ∈ S.carrier := by simpa [rescale_apply] using hx
    exact T.slice_zero.1.superset (S.slice_one.1.subset h1)
  refine ⟨by norm_num, hm, fun t ht L hL => ⟨?_, fun i s => ?_⟩⟩
  · exact (Set.ext fun x => hm x t ht).trans hL.1
  · obtain ⟨w, hw, hpos⟩ := hL.2 i s
    refine ⟨(w.1, w.2 / 2), by simpa using hw, Or.inr ?_⟩
    rw [hr, stretch_apply, stretch_apply]
    simpa [mul_div_cancel₀] using hpos

end LinkCobordism

namespace LinkHomology

open LinkCobordism BarNatan UnorientedVirtualTangleDiagram

variable {k : Type*} [CommRing k] {D₀ D₁ D₂ : LinkDiagram} {V₀ : D₀.Drawing L₀}
  {V₁ : D₁.Drawing L₁} {V₂ : D₂.Drawing L₂}
  {h₀ : (VirtualTangleDiagram.ofLinkDiagram D₀).IsPlanar}
  {h₁ : (VirtualTangleDiagram.ofLinkDiagram D₁).IsPlanar}
  {h₂ : (VirtualTangleDiagram.ofLinkDiagram D₂).IsPlanar}

/-- Movies of two collared cobordisms make a movie of their stack whose formal map is the
composite. -/
theorem exists_movie_stack (hS : S.IsCollared) (hT : T.IsCollared)
    (J : Movie S 0 V₀ 1 V₁) (J' : Movie T 0 V₁ 1 V₂)
    {ψ : (VirtualTangleDiagram.ofLinkDiagram D₀).bracket k h₀ ⟶
      (VirtualTangleDiagram.ofLinkDiagram D₁).bracket k h₁}
    {χ : (VirtualTangleDiagram.ofLinkDiagram D₁).bracket k h₁ ⟶
      (VirtualTangleDiagram.ofLinkDiagram D₂).bracket k h₂}
    (hψ : J.IsFormalMovieMap k h₀ h₁ ψ) (hχ : J'.IsFormalMovieMap k h₁ h₂ χ) :
    ∃ M : Movie (stack S T hS hT) 0 V₀ 1 V₂, M.IsFormalMovieMap k h₀ h₂ (ψ ≫ χ) := by
  have key : ∀ a m m' b : ℝ, a = 0 → b = 1 → m' = m →
      ∀ (A : Movie (stack S T hS hT) a V₀ m V₁) (B : Movie (stack S T hS hT) m' V₁ b V₂),
        A.IsFormalMovieMap k h₀ h₁ ψ → B.IsFormalMovieMap k h₁ h₂ χ →
          ∃ M : Movie (stack S T hS hT) 0 V₀ 1 V₂, M.IsFormalMovieMap k h₀ h₂ (ψ ≫ χ) := by
    rintro a m m' b rfl rfl rfl A B hA hB
    exact ⟨A.append B,
      (Movie.isFormalMovieMap_append_iff A B h₀ h₂ _).2 ⟨h₁, ψ, χ, hA, hB, rfl⟩⟩
  exact key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    ((Movie.isFormalMovieMap_retime_iff J (agreesRetimed_stack_lower hS hT) h₀ h₁ ψ).2 hψ)
    ((Movie.isFormalMovieMap_retime_iff J' (agreesRetimed_stack_upper hS hT) h₁ h₂ χ).2 hχ)

/-- The formal map of a relabelling by the identity is the identity. -/
theorem eq_id_of_isFormalStepMap_relabel {D : LinkDiagram}
    {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar} (M : D.Relabelling D)
    (hc : M.crossing = Equiv.refl _) (hk : M.circle = Equiv.refl _)
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket k hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D).bracket k hD}
    (h : (MovieStep.relabel M).IsFormalStepMap k hD hD φ) : φ = 𝟙 _ := by
  have hp : ∀ p, M.point p = p := fun p => by
    rcases p with ⟨c, s⟩ | i <;> simp [LinkDiagram.Relabelling.point, hc, hk]
  have hi : ∀ B : Finset (Fin D.numCrossings), B.image M.crossing = B := fun B => by
    simp [hc]
  have hsurf : ∀ B : Finset (Fin D.numCrossings),
      pointSurface k hD hD B B (fun p q => q = M.point p) = 𝟙 _ := by
    intro B
    have key : ∀ B', B' = B → ∀ (ε : (stateSmoothing hD B).Circle ≃ (stateSmoothing hD B').Circle)
        hm, (∀ p, ε (closedCircleOf hD B p) = closedCircleOf hD B' (M.point p)) →
        pointSurface k hD hD B B' (fun p q => q = M.point p) =
          UndottedCob.ofCobordism (Cobordism.relabel ε hm) (UndottedCob.isUndotted_relabel _ _) →
        pointSurface k hD hD B B (fun p q => q = M.point p) = 𝟙 _ := by
      rintro _ rfl ε hm hε e
      obtain rfl : ε = Equiv.refl _ := Equiv.ext fun C => by
        obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
        exact (hε p).trans (congrArg (closedCircleOf hD _) (hp p))
      exact e.trans (Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _)))
    exact key _ (hi B) _ _ (relabelCircle_closedCircleOf hD hD M B)
      (pointSurface_relabel k hD hD M B)
  ext r : 1
  refine Mat_.hom_ext _ _ fun B B' => ?_
  rw [HomologicalComplex.id_f]
  refine (h r B B').trans ?_
  unfold MovieStep.relabelEntry
  by_cases hB : B = B'
  · subst hB
    rw [if_pos (hi _).symm, Mat_.id_apply_self]
    have h0 : inversionsOn M.crossing (layerState B) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => if_neg fun hxy => ?_
      simp only [hc, Equiv.refl_apply] at hxy
      exact hxy.2.asymm hxy.1
    rw [h0, pow_zero, one_smul]
    exact hsurf _
  · rw [if_neg (fun e => hB (Subtype.ext ((hi _).symm.trans e.symm))),
      Mat_.id_apply_of_ne _ _ _ hB]
    rfl

/-- The product cobordism has a movie, and a formal map of it is the identity. -/
theorem exists_movie_product {D : LinkDiagram} {L : Link} (V : D.Drawing L) :
    ∃ J : Movie (LinkCobordism.product L) 0 V 1 V,
      ∀ (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) φ,
        J.IsFormalMovieMap k hD hD φ → φ = 𝟙 _ := by
  let M : D.Relabelling D := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩
  refine ⟨(Movie.nil V).cons (.relabel M) zero_lt_one (isSliceAt_product L ⟨zero_le_one, le_rfl⟩)
    (isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one (fun _ hτ => isSliceAt_product L hτ)
      (fun _ => rfl) fun _ => rfl),
    fun hD φ h => ?_⟩
  obtain ⟨hE, ψ, χ, hψ, hχ, rfl⟩ := (Movie.isFormalMovieMap_cons_iff k hD _ _ _ _ _ hD φ).1 h
  rw [Movie.IsFormalMovieMap] at hψ
  subst hψ
  rw [eq_id_of_isFormalStepMap_relabel M rfl rfl hχ]
  exact Category.comp_id _

end LinkHomology

end Canon
