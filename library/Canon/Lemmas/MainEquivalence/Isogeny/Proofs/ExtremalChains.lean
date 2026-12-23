import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.MiddleBundles
import Canon.Lemmas.MainEquivalence.Parabolic.IsomorphicLevi

/-!
# Chains of two steps of extremal degree

Let `A` be a chain of bundles for a reductive group whose first and last bundle come from bundles
for a Levi subgroup. If both steps of the chain raise the degree as much as their poles allow, then
the bundle in the middle comes from the Levi subgroup too, with the lift of the last bundle.

## Main results

* `MainEquivalence.reducesAlong_overLift`: the middle bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke
  PositiveGradedBialgebra SatakeTheory.Parabolic SatakeTheory.Tori
open AlgebraicGeometry.SchemeTorsor

namespace MainEquivalence

/-- A ring isomorphic to an algebraically closed field is one. -/
theorem exists_field_of_ringEquiv {K F : Type u} [i : CommRing K] [Field F] [IsAlgClosed F]
    (ε : K ≃+* F) : ∃ F' : Field K, F'.toCommRing = i ∧ IsAlgClosed K := by
  let _ : Field K := (ε.toMulEquiv.isField (Field.toIsField F)).toField
  exact ⟨inferInstance, rfl, IsAlgClosed.of_ringEquiv F K ε.symm⟩

section Middle

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {l : Λ →+ ℤ} {V : FDComod.{u, u} k H}
  {χ : Λ} {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (D : BorelTorus k H Λ)
  (hl : D.IsDominant l)
  (hχ : ∀ α ∈ D.positiveRoots, ∀ c, D.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace D.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace D.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace D.torus V ν ≠ ⊥ → l ν < l χ)
  -- the Levi subgroup, up to isomorphism
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
  (hker : RingHom.ker π = fixedIdeal (innerAction D.torus) l)
  {W : FDComod.{u, u} k H'} (hW₁ : Module.finrank k W = 1)
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] π (FDComod.coeffMap V ξ v))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Ring

variable {K : Type u} [CommRing K] [Algebra k K] {F : Type u} [Field F] [IsAlgClosed F]
  (ε : K ≃+* F) {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor (hopfGroup k H') (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  (u : TorsorMapAlong π Q P) {N : Modification K x P}
  {I' R' : Type u} [Fintype I'] [CommRing R'] [Algebra k R']
  {x' : I' → ((Spec (.of R')).asOver (Spec (.of k)) ⟶ X)}
  {P' : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {N' : Modification K x' P'} (θ : MapOver (X ◁ algHomEquivSpec N'.map) N.source P')
  {Q' : SchemeTorsor (hopfGroup k H') (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
  (u' : TorsorMapAlong π Q' N'.source)
  {J : Type u} [Fintype J] {y : J → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)}
  {S : SchemeTorsor (hopfGroup k H') (graphsComplement y)}
  (s : MapOver (graphsComplementι y ≫ X ◁ algHomEquivSpec N.map) S Q)
  (s' : MapOver (graphsComplementι y) S Q')
  {p : S.tot ⟶ (P.pullback (offToBase x N.map)).tot} (hp : p ≫ P.pullbackFst _ = s.hom ≫ u.hom)
  (hp₁ : p ≫ (P.pullback _).proj ≫ graphsComplementι _ = S.proj ≫ graphsComplementι y)
  {p' : S.tot ⟶ (P'.pullback (offToBase x' N'.map)).tot}
  (hp' : p' ≫ P'.pullbackFst _ = p ≫ N.off.hom ≫ θ.hom)
  (hs' : p' ≫ N'.off.hom = s'.hom ≫ u'.hom)

include ε hH hl hχ hv hξv hξ hlt hπ hker hW₁ hW hp hp₁ hp' hs' in
/-- **Two steps that raise the degree as much as possible**, over a ring that is isomorphic to an
algebraically closed field. -/
theorem reducesAlong_of_degree_eq_of_ringEquiv {n : ℕ} (e : Module.Basis (Fin n) k V) {a : I → ℤ}
    {a' : I' → ℤ} (h : HasPolesLE a (FDComod.coeff V e) N.off)
    (h' : HasPolesLE a' (FDComod.coeff V e) N'.off) {q q' : ℤ}
    (hQ : HasFibreDegree (Q.associatedBundle W) q)
    (hQ' : HasFibreDegree (Q'.associatedBundle W) q') (hq : q' = q + ∑ i, a i + ∑ i, a' i) :
    ReducesAlong u N := by
  obtain ⟨_, hK, _⟩ := exists_field_of_ringEquiv ε
  subst hK
  exact reducesAlong_of_degree_eq_of_ker hH D hl hχ hv hξv hξ hlt hπ hker hW₁ hW u θ u' s s' hp hp₁
    hp' hs' e h h' hQ hQ' hq

end Ring

section Chains

variable {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {B C : GlobalChain.{u, u + 1} X (hopfGroup k H')} (S : InducedGlobalBundles π C)
  {T : InducedGlobalBundles π B} {r : GlobalChain.Hom A S.chain} [IsIso r.map]
  {g : GlobalChain.Hom B C} {t : GlobalChain.Hom A T.chain} [IsIso t.map]
  (hr : Function.Surjective (ModuleOperation.labelMap r.operation))
  (hg : Function.Surjective (ModuleOperation.labelMap g.operation))
  (ht : t.comp (T.map S g) = r) {c₀ c₁ : GlobalCut A.operation} {d : GlobalCut B.operation}
  {d' : GlobalCut C.operation} (hd : c₀.1 ≤ d.1.lift t.operation)
  {F : Type u} [Field F] [IsAlgClosed F] (ε : A.algebra ≃+* F)
  -- the two steps
  {N : GlobalNode C.operation} (h₁ : d'.1 ≤ N) (h₂ : c₁.1 ≤ N.lift r.operation) {I : Type u}
  [Fintype I] {f : I → Fin C.operation.tgt.size} (hf : N.punctured ⊆ Set.range f)
  {N' : GlobalNode A.operation} (h₀ : c₀.1 ≤ N') (h₁' : c₁.1 ≤ N') {I' : Type u}
  [Fintype I'] {f' : I' → Fin A.operation.tgt.size} (hf' : N'.punctured ⊆ Set.range f')

include ε hH hl hχ hv hξv hξ hlt hπ hker hW₁ hW hr hg ht hd in
/-- **The middle bundle of a chain** whose steps raise the degree as much as possible comes from the
Levi subgroup, with the lift of the last bundle. -/
theorem reducesAlong_overLift {n : ℕ} (e : Module.Basis (Fin n) k V) {a : I → ℤ}
    {a' : I' → ℤ} (h : HasPolesLE a (FDComod.coeff V e) (overLift S h₁ h₂ hf).off)
    (h' : HasPolesLE a' (FDComod.coeff V e) (stepBetween h₀ h₁' hf').off) {q q' : ℤ}
    (hQ : HasFibreDegree ((C.cutBundle d'.1 d'.2).torsor.associatedBundle W) q)
    (hQ' : HasFibreDegree ((B.cutBundle d.1 d.2).torsor.associatedBundle W) q')
    (hq : q' = q + ∑ i, a i + ∑ i, a' i) :
    ReducesAlong (S.cutAlong d') (overLift S h₁ h₂ hf) := by
  let w := wholeNode C.operation
  let y : ULift.{u} (Fin C.operation.tgt.size) → (testScheme A.algebra ⟶ X) :=
    paramTuple (fun j => C.points j.down) (inv r.map).hom
  have hy (j) : y ⟨j⟩ = testHom (inv r.map) ≫ C.points j :=
    congrArg (· ≫ C.points j) (algHomEquivSpec_eq_testHom (inv r.map))
  have hr₁ : testHom (inv r.map) ≫ testHom r.map = 𝟙 (testScheme A.algebra) := by
    rw [← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id, PuncturedDiscData.testHom_id]
  have hya (i) : ∃ j, y j = A.points (f' i) := by
    obtain ⟨j, hj⟩ := hr (f' i)
    refine ⟨⟨j⟩, (hy j).trans ?_⟩
    rw [← hj]
    exact (congrArg (_ ≫ ·) (r.points_eq j)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hr₁).trans (Category.id_comp _)))
  let α : graphsComplement y ⟶ w.domain C.points :=
    offToDomain w C.points (inv r.map) (inv r.map) _ fun i _ => ⟨⟨i⟩, (hy i).symm⟩
  have hα : α ≫ domainι C.points w = graphsComplementι y ≫ X ◁ testHom (inv r.map) :=
    offToDomain_ι ..
  have hw (n : GlobalNode A.operation) : n ≤ w.lift r.operation :=
    ⟨fun i _ => (hr i).imp fun _ h => ⟨trivial, h⟩,
      fun _ _ i _ => (hr i).imp fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨s, p, hp, hp₁, hp₂⟩ :=
    exists_lastReduction S h₁ h₂ hf hα (fun i => ⟨⟨f i⟩, hy _⟩) (hw c₁.1)
  have hg : d.1 ≤ w.lift g.operation :=
    ⟨fun i _ => (hg i).imp fun _ h => ⟨trivial, h⟩,
      fun _ _ i _ => (hg i).imp fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨Q, b, u, s', hs'⟩ := exists_firstReduction S hα ht hd hg (hw c₀.1)
  obtain ⟨p', hp', hp₂'⟩ := exists_comp_stepBetween_off_of_hom h₀ h₁' hf' r hya (hw N') (hw c₀.1)
    (hw c₁.1) (comp_along_proj S hα)
  have hb : inv (X ◁ testHom t.map) = X ◁ testHom (inv t.map) := by
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, IsIso.inv_hom_id,
      PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id]
  have hQ₁ : HasFibreDegree (Q.associatedBundle W) q' :=
    hasFibreDegree_of_mapOver (hb ▸ invOver b) hQ'
  have H₀ := reducesAlong_of_degree_eq_of_ringEquiv hH D hl hχ hv hξv hξ hlt hπ hker hW₁ hW ε
    (S.cutAlong d') (N := overLift S h₁ h₂ hf) (N' := stepBetween h₀ h₁' hf')
    (MapOver.idMap _ Modification.whiskerLeft_algHomEquivSpec_id) u s s' (p := p) (p' := p') hp hp₁
    (hp'.trans (hp₂.symm.trans (congrArg (p ≫ ·) (Category.comp_id _).symm)))
    (hp₂'.trans hs'.symm) e h h' hQ hQ₁ hq
  exact H₀

end Chains

end Middle

end MainEquivalence
