/-
Composites of Hamiltonian algebras when the middle groups are permuted.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CompositeUnique

/-!
# Composites and gluings along isomorphisms

A composite of two Hamiltonian algebras is one of any isomorphic pair.  More generally the middle
groups may be permuted, in the same way on both sides: this changes neither the ideal of the
diagonal moment map nor the invariants.

## Main results

* `HamiltonianAlgebra.IsComposite.of_equiv`: composites.
* `HamiltonianAlgebra.IsGluingAlong.of_equiv`: gluings along one factor.
-/

noncomputable section

open TensorProduct

namespace HamiltonianAlgebra

section Composite

variable {ι κ μ : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : μ → ComplexAlgebraicGroup} {X X' : HamiltonianAlgebra (Sum.elim a b)}
  {Y Y' : HamiltonianAlgebra (Sum.elim b c)} {Z : HamiltonianAlgebra (Sum.elim a c)}

/-- A composite is one of every pair that is isomorphic after the points and the Lie algebras of the
middle groups are permuted in the same way on both sides. -/
theorem IsComposite.of_equiv (h : IsComposite X Y Z)
    (σ : ∀ k, (b k).Point → (b k).Point) (hσ : ∀ k, Function.Surjective (σ k))
    (τ : ∀ k, (b k).LieAlg → (b k).LieAlg) (hτ : ∀ k, Function.Surjective (τ k))
    (e : X.carrier ≃ₐ[ℂ] X'.carrier)
    (he : ∀ u v, e (X.poisson.bracket u v) = X'.poisson.bracket (e u) (e v))
    (hel : ∀ i g u, e ((X.action (.inl i)).act g u) = (X'.action (.inl i)).act g (e u))
    (her : ∀ k g u, e ((X.action (.inr k)).act (σ k g) u) = (X'.action (.inr k)).act g (e u))
    (heml : ∀ i ξ, e ((X.action (.inl i)).comoment ξ) = (X'.action (.inl i)).comoment ξ)
    (hemr : ∀ k ξ, e ((X.action (.inr k)).comoment (τ k ξ)) = (X'.action (.inr k)).comoment ξ)
    (f : Y.carrier ≃ₐ[ℂ] Y'.carrier)
    (hf : ∀ u v, f (Y.poisson.bracket u v) = Y'.poisson.bracket (f u) (f v))
    (hfl : ∀ k g u, f ((Y.action (.inl k)).act (σ k g) u) = (Y'.action (.inl k)).act g (f u))
    (hfr : ∀ m g u, f ((Y.action (.inr m)).act g u) = (Y'.action (.inr m)).act g (f u))
    (hfml : ∀ k ξ, f ((Y.action (.inl k)).comoment (τ k ξ)) = (Y'.action (.inl k)).comoment ξ)
    (hfmr : ∀ m ξ, f ((Y.action (.inr m)).comoment ξ) = (Y'.action (.inr m)).comoment ξ) :
    IsComposite X' Y' Z := by
  obtain ⟨π, hπ, hker, hbr, hl, hr, hml, hmr⟩ := h
  let E := Algebra.TensorProduct.congr e f
  have hI : ∀ z, E z ∈ momentIdeal X' Y' ↔ z ∈ momentIdeal X Y := by
    have hEI : (momentIdeal X Y).map E.toRingEquiv.toRingHom = momentIdeal X' Y' := by
      rw [momentIdeal, momentIdeal, Ideal.map_span, ← Set.range_comp]
      congr 1
      have key : ∀ k ξ, E ((X.action (.inr k)).comoment (τ k ξ) ⊗ₜ[ℂ] (1 : Y.carrier) +
          (1 : X.carrier) ⊗ₜ[ℂ] (Y.action (.inl k)).comoment (τ k ξ)) =
          (X'.action (.inr k)).comoment ξ ⊗ₜ[ℂ] (1 : Y'.carrier) +
            (1 : X'.carrier) ⊗ₜ[ℂ] (Y'.action (.inl k)).comoment ξ := fun k ξ ↦
        (map_add E _ _).trans (congrArg₂ (· + ·)
          (congrArg₂ (· ⊗ₜ[ℂ] ·) (hemr k ξ) (map_one f))
          (congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one e) (hfml k ξ)))
      refine Set.ext fun x ↦ ⟨?_, ?_⟩
      · rintro ⟨⟨k, ξ⟩, rfl⟩
        obtain ⟨ξ, rfl⟩ := hτ k ξ
        exact ⟨⟨k, ξ⟩, (key k ξ).symm⟩
      · rintro ⟨⟨k, ξ⟩, rfl⟩
        exact ⟨⟨k, τ k ξ⟩, key k ξ⟩
    intro z
    rw [← hEI]
    exact Ideal.apply_mem_of_equiv_iff (f := E.toRingEquiv)
  have hdiag : ∀ k g z, E (diagonalAct X Y k (σ k g) z) = diagonalAct X' Y' k g (E z) :=
    fun k g z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul u v => exact congrArg₂ (· ⊗ₜ[ℂ] ·) (her k g u) (hfl k g v)
  have hS : ∀ z, E z ∈ invariantsModulo X' Y' (momentIdeal X' Y') ↔
      z ∈ invariantsModulo X Y (momentIdeal X Y) := fun z ↦ by
    refine ⟨fun h k g ↦ ?_, fun h k g ↦ ?_⟩
    · obtain ⟨g, rfl⟩ := hσ k g
      rw [← hI, map_sub, hdiag]
      exact h k g
    · rw [← hdiag, ← map_sub, hI]
      exact h k _
  let φ : invariantsModulo X' Y' (momentIdeal X' Y') →ₐ[ℂ] invariantsModulo X Y (momentIdeal X Y) :=
    (E.symm.toAlgHom.comp (Subalgebra.val _)).codRestrict _ fun z ↦
      (hS _).1 (by rw [show E (E.symm.toAlgHom.comp (Subalgebra.val _) z) = z.1 from
        E.apply_symm_apply z.1]; exact z.2)
  have key : ∀ (w : X'.carrier ⊗[ℂ] Y'.carrier) (v : X.carrier ⊗[ℂ] Y.carrier) (x : Z.carrier),
      E v = w → (∃ r : invariantsModulo X Y (momentIdeal X Y), r.1 = v ∧ π r = x) →
      ∃ r : invariantsModulo X' Y' (momentIdeal X' Y'), r.1 = w ∧ π.comp φ r = x := by
    rintro _ _ _ rfl ⟨r, rfl, rfl⟩
    exact ⟨⟨E r.1, (hS r.1).2 r.2⟩, rfl, congrArg π (Subtype.ext (E.symm_apply_apply r.1))⟩
  have hφ : ∀ z, E (φ z).1 = z.1 := fun z ↦ E.apply_symm_apply z.1
  refine ⟨π.comp φ, fun x ↦ ?_, fun z ↦ ?_, fun z w ↦ ?_, fun i g z ↦ ?_, fun m g z ↦ ?_,
    fun i ξ ↦ ?_, fun m ξ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := hπ x
    obtain ⟨s, -, hs⟩ := key _ r.1 (π r) rfl ⟨r, rfl, rfl⟩
    exact ⟨s, hs⟩
  · rw [← hφ z, hI]
    exact hker (φ z)
  · refine key _ _ _ ?_ (hbr (φ z) (φ w))
    rw [← hφ z, ← hφ w]
    exact congr_tensorProduct_bracket e he f hf _ _
  · refine key _ _ _ ?_ (hl i g (φ z))
    rw [← hφ z]
    induction (φ z).1 using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul u v => exact congrArg (· ⊗ₜ[ℂ] f v) (hel i g u)
  · refine key _ _ _ ?_ (hr m g (φ z))
    rw [← hφ z]
    induction (φ z).1 using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul u v => exact congrArg (e u ⊗ₜ[ℂ] ·) (hfr m g v)
  · exact key _ _ _ (congrArg₂ (· ⊗ₜ[ℂ] ·) (heml i ξ) (map_one f)) (hml i ξ)
  · exact key _ _ _ (congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one e) (hfmr m ξ)) (hmr m ξ)

end Composite

/-- An isomorphism up to permutations of the points and the Lie algebras remains one when the family
of groups is replaced by an equal one. -/
private theorem exists_algEquiv_cast {ι : Type} {H K : ι → ComplexAlgebraicGroup} (h : H = K)
    (X X' : HamiltonianAlgebra H) {Y Y' : HamiltonianAlgebra K}
    (hY : (h ▸ X : HamiltonianAlgebra K) = Y) (hY' : (h ▸ X' : HamiltonianAlgebra K) = Y')
    (σ : ∀ s, (H s).Point → (H s).Point) (σ' : ∀ s, (K s).Point → (K s).Point)
    (hσ : ∀ s, HEq (σ s) (σ' s))
    (τ : ∀ s, (H s).LieAlg → (H s).LieAlg) (τ' : ∀ s, (K s).LieAlg → (K s).LieAlg)
    (hτ : ∀ s, HEq (τ s) (τ' s))
    (e : X.carrier ≃ₐ[ℂ] X'.carrier)
    (he : ∀ u v, e (X.poisson.bracket u v) = X'.poisson.bracket (e u) (e v))
    (hea : ∀ s g u, e ((X.action s).act (σ s g) u) = (X'.action s).act g (e u))
    (hem : ∀ s ξ, e ((X.action s).comoment (τ s ξ)) = (X'.action s).comoment ξ) :
    ∃ e' : Y.carrier ≃ₐ[ℂ] Y'.carrier,
      (∀ u v, e' (Y.poisson.bracket u v) = Y'.poisson.bracket (e' u) (e' v)) ∧
      (∀ s g u, e' ((Y.action s).act (σ' s g) u) = (Y'.action s).act g (e' u)) ∧
      ∀ s ξ, e' ((Y.action s).comoment (τ' s ξ)) = (Y'.action s).comoment ξ := by
  subst h
  subst hY
  subst hY'
  obtain rfl : σ = σ' := funext fun s ↦ eq_of_heq (hσ s)
  obtain rfl : τ = τ' := funext fun s ↦ eq_of_heq (hτ s)
  exact ⟨e, he, hea, hem⟩

section Gluing

variable {G : ComplexAlgebraicGroup} {α β γ : Type} {X X' : HamiltonianAlgebra fun _ : α ↦ G}
  {Y Y' : HamiltonianAlgebra fun _ : β ↦ G} {Z : HamiltonianAlgebra fun _ : γ ↦ G} {i : α} {j : β}
  {ε : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ}

/-- A gluing is one of every pair that is isomorphic after the points and the Lie algebra of the
group are permuted in the same way at the two glued factors. -/
theorem IsGluingAlong.of_equiv (h : X.IsGluingAlong Y Z i j ε)
    {σ : G.Point → G.Point} (hσ : Function.Surjective σ)
    {τ : G.LieAlg → G.LieAlg} (hτ : Function.Surjective τ)
    (e : X.carrier ≃ₐ[ℂ] X'.carrier)
    (he : ∀ u v, e (X.poisson.bracket u v) = X'.poisson.bracket (e u) (e v))
    (hea : ∀ a ≠ i, ∀ g u, e ((X.action a).act g u) = (X'.action a).act g (e u))
    (hei : ∀ g u, e ((X.action i).act (σ g) u) = (X'.action i).act g (e u))
    (hem : ∀ a ≠ i, ∀ ξ, e ((X.action a).comoment ξ) = (X'.action a).comoment ξ)
    (hemi : ∀ ξ, e ((X.action i).comoment (τ ξ)) = (X'.action i).comoment ξ)
    (f : Y.carrier ≃ₐ[ℂ] Y'.carrier)
    (hf : ∀ u v, f (Y.poisson.bracket u v) = Y'.poisson.bracket (f u) (f v))
    (hfa : ∀ b ≠ j, ∀ g u, f ((Y.action b).act g u) = (Y'.action b).act g (f u))
    (hfj : ∀ g u, f ((Y.action j).act (σ g) u) = (Y'.action j).act g (f u))
    (hfm : ∀ b ≠ j, ∀ ξ, f ((Y.action b).comoment ξ) = (Y'.action b).comoment ξ)
    (hfmj : ∀ ξ, f ((Y.action j).comoment (τ ξ)) = (Y'.action j).comoment ξ) :
    X'.IsGluingAlong Y' Z i j ε := by
  obtain ⟨A, K, B, hX, hY, hZ, h⟩ := h
  obtain rfl : A = fun _ ↦ G := funext fun a ↦ by
    first | exact congrFun hX (.inl a) | exact (congrFun hX (.inl a)).symm
  obtain rfl : G = K := by
    first | exact congrFun hX (.inr ()) | exact (congrFun hX (.inr ())).symm
  obtain rfl : B = fun _ ↦ G := funext fun b ↦ by
    first | exact congrFun hY (.inr b) | exact (congrFun hY (.inr b)).symm
  have hF : (fun _ : {a // a ≠ i} ⊕ Unit ↦ G) = Sum.elim (fun _ ↦ G) fun _ ↦ G :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  have hF' : (fun _ : Unit ⊕ {b // b ≠ j} ↦ G) = Sum.elim (fun _ ↦ G) fun _ ↦ G :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  obtain ⟨e', he', hea', hem'⟩ := exists_algEquiv_cast hF (X.reindex (factorLast i))
    (X'.reindex (factorLast i)) rfl rfl
    (fun | .inl _ => id | .inr _ => σ) (fun | .inl _ => id | .inr _ => σ)
    (fun | .inl _ => HEq.refl _ | .inr _ => HEq.refl _)
    (fun | .inl _ => id | .inr _ => τ) (fun | .inl _ => id | .inr _ => τ)
    (fun | .inl _ => HEq.refl _ | .inr _ => HEq.refl _) e he
    (fun | .inl a => hea a.1 a.2 | .inr _ => hei) (fun | .inl a => hem a.1 a.2 | .inr _ => hemi)
  obtain ⟨f', hf', hfa', hfm'⟩ := exists_algEquiv_cast hF'
    (Y.reindex ((Equiv.sumComm _ _).trans (factorLast j)))
    (Y'.reindex ((Equiv.sumComm _ _).trans (factorLast j))) rfl rfl
    (fun | .inl _ => σ | .inr _ => id) (fun | .inl _ => σ | .inr _ => id)
    (fun | .inl _ => HEq.refl _ | .inr _ => HEq.refl _)
    (fun | .inl _ => τ | .inr _ => id) (fun | .inl _ => τ | .inr _ => id)
    (fun | .inl _ => HEq.refl _ | .inr _ => HEq.refl _) f hf
    (fun | .inl _ => hfj | .inr b => hfa b.1 b.2) (fun | .inl _ => hfmj | .inr b => hfm b.1 b.2)
  refine ⟨_, _, _, hX, hY, hZ, ?_⟩
  try simp only [IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and, and_true,
    false_and, false_or, or_false, reduceIte] at h ⊢
  exact IsComposite.of_equiv h (fun _ ↦ σ) (fun _ ↦ hσ) (fun _ ↦ τ) (fun _ ↦ hτ)
    e' he' (fun a ↦ hea' (.inl a)) (fun k ↦ hea' (.inr k)) (fun a ↦ hem' (.inl a))
    (fun k ↦ hem' (.inr k)) f' hf' (fun k ↦ hfa' (.inl k)) (fun b ↦ hfa' (.inr b))
    (fun k ↦ hfm' (.inl k)) (fun b ↦ hfm' (.inr b))

/-- A gluing is one of every isomorphic pair. -/
theorem IsGluingAlong.of_isomorphic (h : X.IsGluingAlong Y Z i j ε) (hX : X.Isomorphic X')
    (hY : Y.Isomorphic Y') : X'.IsGluingAlong Y' Z i j ε := by
  obtain ⟨e, he, hea, hem⟩ := isomorphic_iff.1 hX
  obtain ⟨f, hf, hfa, hfm⟩ := isomorphic_iff.1 hY
  exact h.of_equiv (σ := id) Function.surjective_id (τ := id) Function.surjective_id e he
    (fun a _ ↦ hea a) (hea i) (fun a _ ↦ hem a) (hem i) f hf (fun b _ ↦ hfa b) (hfa j)
    (fun b _ ↦ hfm b) (hfm j)

end Gluing

end HamiltonianAlgebra
