/-
The cotangent bundle with the scaling of its fibres as an identity for composition.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Gluing
import Canon.Lemmas.Supplements.Hamiltonian.ClosedVariety
import Canon.Lemmas.Supplements.Hamiltonian.Exchange
import Canon.Lemmas.Supplements.Hamiltonian.SymplecticComposite
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentGraph
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.HamiltonianVariety

/-!
# The unit law with scalings

The cotangent bundle `T*G`, with `ℂ^×` scaling its fibres with weight two, is an identity for the
composition of symplectic Hamiltonian varieties: scaling an invariant function on the zero fibre
scales the function on `X` that it restricts to over the unit of `G`.

## Main results

* `Supplements.Hamiltonian.isSymplecticComposite_cotangent_left`: the left unit law.
* `Supplements.Hamiltonian.isGluingAlong_cotangent`: `T*G` is a unit at every factor.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra
open LaurentPolynomial (T)
open FurtherTheorems.MooreTachikawa FurtherNotions.Hamiltonian

namespace Supplements.Hamiltonian

variable {G : ComplexAlgebraicGroup}

/-- An operator on the product that fixes the functions on the group and multiplies the fibre
coordinates and the moment map by one number commutes with the restriction to the unit. -/
theorem toUnit_map {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {e : G.CotangentFunctions ≃ₐ[ℂ] A} {φ : G.LieAlg →ₗ[ℂ] B} {F : A →ₐ[ℂ] A} {F' : B →ₐ[ℂ] B}
    {c : ℂ} (hb : ∀ f, F (e (baseFunction f)) = e (baseFunction f))
    (hf : ∀ η, F (e (fibreFunction η)) = c • e (fibreFunction η)) (hφ : ∀ η, F' (φ η) = c • φ η)
    (z : A ⊗[ℂ] B) :
    toUnit e φ (Algebra.TensorProduct.map F F' z) = F' (toUnit e φ z) := by
  refine DFunLike.congr_fun (cotangentProduct_algHom_ext e
    (F := (toUnit e φ).comp (Algebra.TensorProduct.map F F')) (F' := F'.comp (toUnit e φ))
    (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z
  all_goals rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one]
  · rw [hb, toUnit_base, AlgHom.commutes]
  · rw [hf, ← smul_tmul', map_smul, toUnit_fibre, hφ]
  · rw [toUnit_one_tmul, toUnit_one_tmul]

variable {μ : Type} {c : μ → ComplexAlgebraicGroup} {symplectic : Prop}
  [Algebra.Smooth ℂ G.functions]

/-- The zero fibre of the moment map on `T*G × X` is reduced when `X` is. -/
theorem isRadical_momentIdeal_cotangent_left
    {C : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] C.carrier} (he : C.IsCotangentTrivialization e)
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) c)) [IsReduced X.carrier] :
    (momentIdeal C X).IsRadical := by
  rintro z ⟨n, hn⟩
  rw [← HamiltonianAlgebra.toGraph_eq_zero_iff he X, map_pow] at hn
  refine (HamiltonianAlgebra.toGraph_eq_zero_iff he X z).1 (evalPoint_ext fun g ↦ ?_)
  rw [map_zero]
  exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow, hn, map_zero]⟩

/-- The cotangent bundle, its fibres scaled with weight two, is a left identity for composition. -/
theorem isSymplecticComposite_cotangent_left
    {C : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)) symplectic}
    {e : G.CotangentFunctions ≃ₐ[ℂ] C.carrier} (he : C.underlying.IsCotangentTrivialization e)
    (hb : ∀ h t f, (C.scaling h).act t (e (baseFunction f)) = e (baseFunction f))
    (hf : ∀ h t η, (C.scaling h).act t (e (fibreFunction η)) = t (T 2) • e (fibreFunction η))
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) c) symplectic) [hX : IsReduced X.carrier] :
    C.IsSymplecticComposite X X := by
  have hI := (isRadical_momentIdeal_cotangent_left he X.underlying).radical
  have hs := fun h t z ↦ map_scaling_mem_radical (X := C) (Y := X) h t (z := z)
  rw [hI] at hs
  have hq := isSubquotient_cotangent_left he X.underlying
  obtain ⟨-, -, -, hl, hr, hml, hmr⟩ := isSubquotient_outer_iff.1 hq
  unfold IsSymplecticComposite
  rw [hI]
  refine ⟨_, hq.surjective, hq.eq_zero_iff, ⟨fun _ ↦ hq.exists_mem _, hq.bracket⟩, hl, hr, hml, hmr,
    fun h t z ↦ ?_⟩
  refine ⟨⟨Algebra.TensorProduct.map ((C.scaling h).act t) ((X.scaling h).act t) z.1,
    fun k g ↦ ?_⟩, rfl, toUnit_map (hb h t) (hf h t) (X.scale_comoment h (.inl ()) t) z.1⟩
  rw [diagonalAct_map_scaling, ← map_sub]
  exact hs h t _ (z.2 k g)

/-- The cotangent bundle, its fibres scaled with weight two, glued to any factor of any algebra
changes nothing. -/
theorem isGluingAlong_cotangent {β : Type}
    {C : HamiltonianAlgebra (fun _ : Unit ⊕ Unit ↦ G) symplectic}
    {e : G.CotangentFunctions ≃ₐ[ℂ] C.carrier}
    (he : C.split.underlying.IsCotangentTrivialization e)
    (hb : ∀ h t f, (C.scaling h).act t (e (baseFunction f)) = e (baseFunction f))
    (hf : ∀ h t η, (C.scaling h).act t (e (fibreFunction η)) = t (T 2) • e (fibreFunction η))
    (X : HamiltonianAlgebra (fun _ : β ↦ G) symplectic) (j : β) :
    C.IsGluingAlong X X (.inr ()) j (replaceFactor j) := by
  refine isGluingAlong_power_iff.2 ⟨fun hs ↦ ?_, fun _ ↦ (isGluingAlong_power_iff.1
    (HamiltonianAlgebra.isGluingAlong_cotangent (T := C.underlying) ⟨e, he⟩ X.underlying j)).2
      not_false⟩
  have := (X.isSymplectic hs).isReduced
  obtain ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := isSymplecticComposite_cotangent_left he hb hf
    (fromFactor X j) (hX := this)
  refine ⟨π, h₁, h₂, h₃, ?_, h₅, ?_, h₇, h₈⟩
  · rintro ⟨⟨⟩ | ⟨⟩, h⟩
    · exact h₄ ()
    · exact absurd rfl h
  · rintro ⟨⟨⟩ | ⟨⟩, h⟩
    · exact h₆ ()
    · exact absurd rfl h

omit [Algebra.Smooth ℂ G.functions] in
variable (G) in
/-- For every group some morphism, with its symplectic form and its scaling, is `T*G`, and glued to
any factor of any other it changes nothing. -/
theorem exists_isGluingAlong_cotangent :
    ∃ C : HamiltonianAlgebra (fun _ : Unit ⊕ Unit ↦ G) True,
      C.underlying.IsCotangentAlong (Equiv.refl _) ∧
      ∀ {β : Type} (X : HamiltonianAlgebra (fun _ : β ↦ G) True) (j : β),
        C.IsGluingAlong X X (.inr ()) j (replaceFactor j) := by
  have := G.finiteType
  have := smooth_of_finiteType_of_charZero ℂ G.functions
  obtain ⟨C, e, he⟩ := Correspondence.exists_isCotangent G
  let V : HamiltonianAlgebra (fun _ : Unit ⊕ Unit ↦ G) True :=
    HamiltonianWitness.unsplit C.toVariety
  let e' : G.CotangentFunctions ≃ₐ[ℂ] V.carrier := e
  have he' : V.split.underlying.IsCotangentTrivialization e' := ⟨he.bracket_base,
    he.bracket_fibre_base, he.bracket_fibre, he.source_base, he.source_fibre, he.target_base,
    he.target_fibre, he.source_comoment, he.target_comoment⟩
  exact ⟨V, ⟨e', he'⟩, isGluingAlong_cotangent (e := e') he' (fun _ ↦ he.scaling_base)
    fun _ ↦ he.scaling_fibre⟩

/-- Two quotients of an algebra with the same kernel are isomorphic under it. -/
private theorem exists_algEquiv_of_same_kernel {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] (π : A →ₐ[ℂ] B) (ρ : A →ₐ[ℂ] C)
    (hπ : Function.Surjective π) (hρ : Function.Surjective ρ) (h : ∀ z, π z = 0 ↔ ρ z = 0) :
    ∃ g : B ≃ₐ[ℂ] C, ∀ z, g (π z) = ρ z := by
  have hs : ∀ x, π (Function.surjInv hπ x) = x := Function.surjInv_eq hπ
  have hg : ∀ x z, π z = x → ρ (Function.surjInv hπ x) = ρ z := fun x z hz ↦ by
    rw [← sub_eq_zero, ← map_sub, ← h, map_sub, hs, hz, sub_self]
  let g : B →ₐ[ℂ] C :=
    { toFun := fun x ↦ ρ (Function.surjInv hπ x)
      map_one' := (hg 1 1 (map_one π)).trans (map_one ρ)
      map_mul' := fun x y ↦ (hg (x * y) (Function.surjInv hπ x * Function.surjInv hπ y)
        (by rw [map_mul, hs, hs])).trans (map_mul ρ _ _)
      map_zero' := (hg 0 0 (map_zero π)).trans (map_zero ρ)
      map_add' := fun x y ↦ (hg (x + y) (Function.surjInv hπ x + Function.surjInv hπ y)
        (by rw [map_add, hs, hs])).trans (map_add ρ _ _)
      commutes' := fun r ↦
        (hg (algebraMap ℂ B r) (algebraMap ℂ A r) (π.commutes r)).trans (ρ.commutes r) }
  refine ⟨AlgEquiv.ofBijective g ⟨?_, ?_⟩, fun z ↦ hg (π z) z rfl⟩
  · exact (injective_iff_map_eq_zero g).2 fun x hx ↦ (hs x).symm.trans ((h _).2 hx)
  · intro y
    obtain ⟨z, hz⟩ := hρ y
    exact ⟨π z, (hg (π z) z rfl).trans hz⟩

/-- Two symplectic composites of one pair are isomorphic by a map that commutes with the
scalings. -/
private theorem exists_algEquiv_scaling_of_composites {ι κ : Type}
    {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
    {X : HamiltonianAlgebra (Sum.elim a b) symplectic}
    {Y : HamiltonianAlgebra (Sum.elim b c) symplectic}
    {Z Z' : HamiltonianAlgebra (Sum.elim a c) symplectic}
    (hZ : X.IsSymplecticComposite Y Z) (hZ' : X.IsSymplecticComposite Y Z') :
    ∃ f : Z.carrier ≃ₐ[ℂ] Z'.carrier,
      ∀ h t x, f ((Z.scaling h).act t x) = (Z'.scaling h).act t (f x) := by
  obtain ⟨π, hπ, hker, -, -, -, -, -, hs⟩ := hZ
  obtain ⟨π', hπ', hker', -, -, -, -, -, hs'⟩ := hZ'
  obtain ⟨f, hf⟩ := exists_algEquiv_of_same_kernel π π' hπ hπ'
    fun z ↦ (hker z).trans (hker' z).symm
  refine ⟨f, fun h t x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hπ x
  obtain ⟨r, hr, hrt⟩ := hs h t z
  obtain ⟨r', hr', hrt'⟩ := hs' h t z
  have hrr : r = r' := Subtype.ext (hr.trans hr'.symm)
  exact (congrArg f hrt.symm).trans ((hf r).trans ((congrArg π' hrr).trans
    (hrt'.trans (congrArg ((Z'.scaling h).act t) (hf z).symm))))

/-- Gluings may differ in their scalings alone: `T*ℂ^×` glued to the plane whose coordinates have
the weights `(1, 1)` is this plane and not the one with the weights `(2, 0)`. -/
theorem exists_isGluingAlong_planeVariety :
    ∃ C : HamiltonianAlgebra (fun _ : Unit ⊕ Unit ↦ HamiltonianWitness.multiplicativeGroup) True,
      C.IsGluingAlong (HamiltonianWitness.planeVariety 1 1 rfl)
        (HamiltonianWitness.planeVariety 1 1 rfl) (.inr ()) () (replaceFactor ()) ∧
      ¬ C.IsGluingAlong (HamiltonianWitness.planeVariety 1 1 rfl)
        (HamiltonianWitness.planeVariety 2 0 rfl) (.inr ()) () (replaceFactor ()) := by
  obtain ⟨C, -, hC⟩ := exists_isGluingAlong_cotangent HamiltonianWitness.multiplicativeGroup
  refine ⟨C, hC _ (), fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_algEquiv_scaling_of_composites
    ((isGluingAlong_power_iff.1 (hC (HamiltonianWitness.planeVariety 1 1 rfl) ())).1 trivial)
    ((isGluingAlong_power_iff.1 h).1 trivial)
  exact not_exists_conj_planeScaling ⟨f, hf trivial⟩

end Supplements.Hamiltonian

end
