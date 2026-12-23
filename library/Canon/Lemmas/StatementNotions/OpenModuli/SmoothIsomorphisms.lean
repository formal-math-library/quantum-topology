/-
Families over an interval that join smoothly isomorphic surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback

/-!
# Smoothly isomorphic surfaces

A diffeomorphism of two surfaces that respects the orientations, the labels and the collars need not
be holomorphic. But the complex structure of the one surface can be moved to that of the other. So
the surfaces are, up to isomorphism, the ends of a family over an interval.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsSmoothEmbedding.exists_interval`
-/

open Set Filter Topology Function Manifold ChainFactorization
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The extended simplex of dimension `0` is a point. -/
instance : Subsingleton (ExtendedSimplex 0) :=
  ⟨fun a b => Subtype.ext (funext fun i => by
    have ha := a.2
    have hb := b.2
    rw [Fin.sum_univ_one] at ha hb
    rw [Fin.fin_one_eq_zero i, ha, hb])⟩

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {X Y : SurfaceFamily α β 0}
  {φ : ExtendedSimplex 0 → X.carrier → Y.carrier}

/-- **Smoothly isomorphic surfaces** are the ends of a family over an interval. -/
theorem IsSmoothEmbedding.exists_interval (h : IsSmoothEmbedding X Y φ)
    (hs : ∀ b, Surjective (φ b)) (hin : ∀ i b z, φ b (X.incoming i b z) = Y.incoming i b z)
    (hout : ∀ j b z, φ b (X.outgoing j b z) = Y.outgoing j b z) :
    ∃ (H : SurfaceFamily α β 1) (f : ExtendedSimplex 0 → X.carrier → H.carrier)
      (g : ExtendedSimplex 0 → H.carrier → Y.carrier), IsIso X (H.comap (Fin.succAbove 1)) f ∧
        IsIso (H.comap (Fin.succAbove 0)) Y g ∧ ∀ b x, g b (f b x) = φ b x := by
  let p : ExtendedSimplex 0 := ⟨fun _ => 1, by simp⟩
  have hp : ∀ b : ExtendedSimplex 0, b = p := fun b => Subsingleton.elim b p
  let K : Set X.carrier := {x | IsHolomorphicAt X Y φ p x}
  have hK : ∀ {c : ExtendedSimplex 0 → halfAnnulus → X.carrier}
      {c' : ExtendedSimplex 0 → halfAnnulus → Y.carrier} {E E' : Set halfAnnulus},
      IsCollar X.J c E → IsCollar Y.J c' E' → (∀ b z, φ b (c b z) = c' b z) → ∀ z, c p z ∈ K := by
    intro c c' E E' hc hc' hcc z v
    obtain ⟨v, rfl⟩ := hc.isEmbeddingFamily.surjective_mfderiv p z v
    have h1 : φ p ∘ c p = c' p := funext fun z => hcc p z
    have h2 : ∀ w, mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ p) (c p z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (c p) z w) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (c' p) z w := fun w => by
      rw [← h1, mfderiv_comp z (h.mdifferentiableAt p _)
        (hc.isEmbeddingFamily.mdifferentiableAt p z)]
      rfl
    have h3 := hc'.holomorphic p z v
    rw [← h2 v, ← hcc p z] at h3
    exact (congrArg _ (hc.holomorphic p z v).symm).trans ((h2 _).trans h3)
  have hX : X.J = fun _ => X.J p := funext fun b => by rw [hp b]
  have hY : pullbackEnd φ Y.J = fun _ => pullbackEnd φ Y.J p := funext fun b => by rw [hp b]
  have hJ₀ : IsRelComplexFamily (n := 0) (X.J p) K fun _ => X.J p :=
    ⟨hX ▸ X.isComplexFamily, fun _ _ v => ⟨0, 1, one_pos, by simp⟩, fun _ _ _ => rfl⟩
  have hJ₁ : IsRelComplexFamily (n := 0) (X.J p) K fun _ => pullbackEnd φ Y.J p := by
    refine ⟨hY ▸ Y.isComplexFamily.pullback h.isEmbeddingFamily, fun _ x v => ?_,
      fun _ x hx => ?_⟩
    · obtain ⟨s, t, ht, hst⟩ := h.oriented p x v
      refine ⟨-(t⁻¹ * s), t⁻¹, inv_pos.2 ht,
        (h.isEmbeddingFamily.isInvertible_mfderiv p x).injective ?_⟩
      rw [mfderiv_pullbackEnd h.isEmbeddingFamily, map_add, map_smul, map_smul, hst, smul_add,
        smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, neg_smul, neg_add_cancel_left]
    · ext v : 1
      refine (h.isEmbeddingFamily.isInvertible_mfderiv p x).injective ?_
      rw [mfderiv_pullbackEnd h.isEmbeddingFamily]
      exact (hx v).symm
  have h0 : ∀ b : ExtendedSimplex 0,
      (ExtendedSimplex.map (Fin.succAbove (1 : Fin 2)) b).1 1 = 0 := fun b => by
    simp [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply]
  have h1 : ∀ b : ExtendedSimplex 0, (ExtendedSimplex.map (Fin.succAbove (0 : Fin 2)) b).1 0 = 0 ∧
      (ExtendedSimplex.map (Fin.succAbove (0 : Fin 2)) b).1 1 = 1 := fun b => by
    rw [hp b]
    simp only [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply, p]
    exact ⟨by simp, by simp; rfl⟩
  obtain ⟨J, hJ, hJ'⟩ := exists_isRelComplexFamily (l := 0) (K := K) hJ₀.isComplexFamily
    (J := fun b => if b.1 1 = 0 then X.J p else pullbackEnd φ Y.J p) fun j => by
      fin_cases j
      · simpa only [Fin.zero_eta, (h1 _).2, one_ne_zero, if_false] using hJ₁
      · simpa only [Fin.mk_one, h0, if_true] using hJ₀
  have hc : ∀ {c : ExtendedSimplex 0 → halfAnnulus → X.carrier} {E : Set halfAnnulus},
      IsCollar X.J c E → (∀ z, c p z ∈ K) →
        IsCollar J (fun b => c (ExtendedSimplex.map (fun _ => 0) b)) E := fun {c E} hc hcK =>
    ⟨hc.isEmbeddingFamily.comap _, fun b z v => by
      have h2 : ∀ q : ExtendedSimplex 0, X.J q (c q z) = J b (c q z) := fun q => by
        rw [hp q]
        exact (hJ.eq_of_mem b _ (hcK z)).symm
      exact (hc.holomorphic _ z v).trans (DFunLike.congr_fun (h2 _) _),
    fun _ _ _ => hc.eq_of_mem _ _⟩
  let H : SurfaceFamily α β 1 :=
    { X.comap (fun _ : Fin 2 => 0) with
      J := J
      isComplexFamily := hJ.isComplexFamily
      isCollar_incoming := fun i => hc (X.isCollar_incoming i)
        (hK (X.isCollar_incoming i) (Y.isCollar_incoming i) (hin i))
      isCollar_outgoing := fun j => hc (X.isCollar_outgoing j)
        (hK (X.isCollar_outgoing j) (Y.isCollar_outgoing j) (hout j)) }
  have e0 : ∀ b, J (ExtendedSimplex.map (Fin.succAbove 1) b) = X.J b := fun b => by
    rw [hJ' 1 _ (h0 b), if_pos (h0 b), hp b]
  have e1 : ∀ b, J (ExtendedSimplex.map (Fin.succAbove 0) b) = pullbackEnd φ Y.J b := fun b => by
    rw [hJ' 0 _ (h1 b).1, (h1 b).2, if_neg one_ne_zero, hp b]
  have hpos : ∀ {a c d : Plane}, a = d → ∃ s t : ℝ, 0 < t ∧ a = s • c + t • d := fun h =>
    ⟨0, 1, one_pos, by simp [h]⟩
  refine ⟨H, fun _ x => x, φ, ?_, ?_, fun _ _ => rfl⟩
  · have h2 : ∀ b x, IsHolomorphicAt X (H.comap (Fin.succAbove 1)) (fun _ x => x) b x :=
      fun b x v => ((IsEmbedding.refl X).holomorphic b x v).trans (by rw [← e0]; rfl)
    exact ⟨⟨.refl _, fun b x v => hpos (h2 b x v),
      fun b x y hxy => congrArg X.label (Subtype.ext hxy.symm)⟩,
      fun _ => surjective_id, fun b x _ => h2 b x,
      fun i b z => congrArg (X.incoming i · z) (Subsingleton.elim _ _),
      fun j b z => congrArg (X.outgoing j · z) (Subsingleton.elim _ _)⟩
  · have h2 : ∀ b x, IsHolomorphicAt (H.comap (Fin.succAbove 0)) Y φ b x := fun b x v =>
      (congrArg (fun J => mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x (J x v)) (e1 b)).trans
        (mfderiv_pullbackEnd h.isEmbeddingFamily b x v)
    exact ⟨⟨h.isEmbeddingFamily, fun b x v => hpos (h2 b x v), h.label⟩,
      hs, fun b x _ => h2 b x,
      fun i b z => (congrArg (fun c => φ b (X.incoming i c z)) (Subsingleton.elim _ _)).trans
        (hin i b z),
      fun j b z => (congrArg (fun c => φ b (X.outgoing j c z)) (Subsingleton.elim _ _)).trans
        (hout j b z)⟩

end SurfaceFamily

end StatementNotions.OpenModuli
