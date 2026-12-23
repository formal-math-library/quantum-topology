/-
Azumaya sheaves of algebras: étale neighbourhoods and fibres.
-/
import Canon.Lemmas.RingTheory.Azumaya.Descent
import Canon.Lemmas.RingTheory.Azumaya.EtaleLocal
import Canon.Lemmas.RingTheory.Azumaya.Fibres
import Canon.Lemmas.ShortProofs.QuiverSheaf.SheafLocal
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Smooth.Flat

/-!
# Azumaya sheaves of algebras, étale-locally and at closed points

A quasi-coherent sheaf of algebras on a scheme is Azumaya on an open set exactly when, étale-locally
on that set, it is the algebra of endomorphisms of a vector bundle of positive rank.  For a coherent
sheaf of algebras on a reduced scheme locally of finite type over an algebraically closed field this
means that its fibres at the closed points of the open set are matrix algebras of positive size.

## Main results

* `ShortProofs.AlgebraSheaf.isAzumayaOn_iff_etale`
* `ShortProofs.AlgebraSheaf.isAzumayaOn_iff_fibre`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TensorProduct TopologicalSpace

namespace ShortProofs.AlgebraSheaf

open QuiverSheaf

variable {X : Scheme.{u}} {A : TopCat.Sheaf RingCat.{u} X} {ι : X.ringCatSheaf ⟶ A}

/-- The sections over a basic open set are the localised sections, so they are an Azumaya algebra if
these are. -/
theorem isAzumaya_basicOpen_of_tensor (hc : IsCentral A ι)
    (hq : ∀ (U : X.affineOpens) (g : Γ(X, U)), InvertsOn A ι U g) (U : X.affineOpens)
    (g : Γ(X, U)) :
    letI := sectionsAlgebra A ι hc U
    letI := sectionsAlgebra A ι hc (X.basicOpen g)
    IsAzumaya Γ(X, X.basicOpen g)
        (Γ(X, X.basicOpen g) ⊗[Γ(X, U)] A.presheaf.obj (op (U : X.Opens))) →
      IsAzumaya Γ(X, X.basicOpen g) (A.presheaf.obj (op (X.basicOpen g))) := by
  let := sectionsAlgebra A ι hc U
  let := resAlgebra hc (X.basicOpen_le g)
  let := sectionsAlgebra A ι hc (X.basicOpen g)
  have := U.2.isLocalization_basicOpen g
  have := isScalarTower_res hc U.1 g
  have := isLocalizedModule_resAlgHom hc hq U g
  have hb := (isLocalizedModule_iff_isBaseChange (.powers g) Γ(X, X.basicOpen g)
    (resAlgHom hc (X.basicOpen_le g)).toLinearMap).1 this
  exact fun h => IsAzumaya.of_AlgEquiv _ _ _ (AlgEquiv.ofLinearEquiv hb.equiv
    (by simp [Algebra.TensorProduct.one_def]) (LinearMap.map_mul_of_map_mul_tmul fun a b c d => by
      simpa [mul_smul] using smul_comm a b _))

/-- **Azumaya algebras are étale-locally endomorphisms of vector bundles.**  A quasi-coherent sheaf
`A` of algebras is Azumaya on the open set `V` if and only if every point of `V` is in the image of
an étale map from the spectrum of a ring `S` to an affine open set `U` inside `V` along which `A`
pulls back to the algebra of endomorphisms of a vector bundle `P` of positive rank. -/
theorem isAzumayaOn_iff_etale (hc : IsCentral A ι)
    (hq : ∀ (U : X.affineOpens) (g : Γ(X, U)), InvertsOn A ι U g) (V : X.Opens) :
    IsAzumayaOn A ι V ↔ ∀ x ∈ V, ∃ (U : X.affineOpens)
      (_ : Algebra Γ(X, U) (A.presheaf.obj (op (U : X.Opens)))), (U : X.Opens) ≤ V ∧
        (∀ c : Γ(X, U), algebraMap Γ(X, U) (A.presheaf.obj (op (U : X.Opens))) c =
          ι.hom.app (op (U : X.Opens)) c) ∧
        ∃ (S : Type u) (_ : CommRing S) (_ : Algebra Γ(X, U) S) (P : Type u) (_ : AddCommGroup P)
          (_ : Module S P), Algebra.Etale Γ(X, U) S ∧
            x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) S)) ≫ U.2.fromSpec) ∧
            Module.Finite S P ∧ Module.Projective S P ∧ FaithfulSMul S P ∧
            Nonempty (S ⊗[Γ(X, U)] A.presheaf.obj (op (U : X.Opens)) ≃ₐ[S] Module.End S P) := by
  constructor
  · rintro ⟨_, _, h⟩ x hx
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
    let U : X.affineOpens := ⟨U, hU⟩
    let := sectionsAlgebra A ι hc U
    have := h U hUV
    obtain ⟨S, _, _, n, _, _, ⟨q, hq⟩, ⟨e⟩⟩ := IsAzumaya.exists_etale_algEquiv_matrix
      (A.presheaf.obj (op (U : X.Opens))) (U.2.primeIdealOf ⟨x, hxU⟩)
    refine ⟨U, inferInstance, hUV, fun _ => rfl, S, inferInstance, inferInstance, Fin n → S,
      inferInstance, inferInstance, inferInstance, ⟨q, ?_⟩, inferInstance, inferInstance, ?_,
      ⟨e.trans Matrix.toLinAlgEquiv'⟩⟩
    · exact (congrArg U.2.fromSpec hq).trans (U.2.fromSpec_primeIdealOf ⟨x, hxU⟩)
    · exact ⟨fun {a b} h => by simpa using congrFun (h 1) 0⟩
  · intro h
    have key (x : V) : ∃ W : X.affineOpens, x.1 ∈ (W : X.Opens) ∧
        letI := sectionsAlgebra A ι hc W
        IsAzumaya Γ(X, W) (A.presheaf.obj (op (W : X.Opens))) := by
      obtain ⟨U, a, -, ha, S, _, _, P, _, _, _, ⟨q, hqx⟩, _, _, _, ⟨e⟩⟩ := h x.1 x.2
      obtain rfl : a = sectionsAlgebra A ι hc U := Algebra.algebra_ext _ _ ha
      let := sectionsAlgebra A ι hc U
      have := IsAzumaya.moduleEnd S P
      obtain ⟨f, hf, h1⟩ := IsAzumaya.exists_away_of_flat S (.of_AlgEquiv _ _ _ e.symm)
        (Set.mem_range_self q)
      have := U.2.isLocalization_basicOpen f
      refine ⟨⟨X.basicOpen f, U.2.basicOpen f⟩, ?_, isAzumaya_basicOpen_of_tensor hc hq U f (h1 _)⟩
      rw [← hqx]
      change Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) S)) q ∈
        U.2.fromSpec ⁻¹ᵁ X.basicOpen f
      rw [U.2.fromSpec_preimage_basicOpen]
      exact hf
    choose W hW hA using key
    exact isAzumayaOn_of_cover hc hq W V (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hW _⟩) hA

/-- **The fibres of an Azumaya algebra.**  Let `A` be a coherent sheaf of algebras on a reduced
scheme locally of finite type over an algebraically closed field.  It is Azumaya on the open set `V`
if and only if its fibre at each closed point `m` of each affine open set `U` inside `V` is a matrix
algebra of positive size over the residue field. -/
theorem isAzumayaOn_iff_fibre {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [IsReduced X] (hA : IsCoherent A ι) (V : X.Opens) :
    IsAzumayaOn A ι V ↔ ∀ U : X.affineOpens, (U : X.Opens) ≤ V →
      ∃ _ : Algebra Γ(X, U) (A.presheaf.obj (op (U : X.Opens))),
        (∀ c : Γ(X, U), algebraMap Γ(X, U) (A.presheaf.obj (op (U : X.Opens))) c =
          ι.hom.app (op (U : X.Opens)) c) ∧
        ∀ (m : Ideal Γ(X, U)) [m.IsMaximal], ∃ (n : ℕ) (_ : NeZero n),
          Nonempty ((Γ(X, U) ⧸ m) ⊗[Γ(X, U)] A.presheaf.obj (op (U : X.Opens)) ≃ₐ[Γ(X, U) ⧸ m]
            Matrix (Fin n) (Fin n) (Γ(X, U) ⧸ m)) := by
  obtain ⟨hq, hfin⟩ := hA.choose_spec
  have key (U : X.affineOpens) : letI := sectionsAlgebra A ι hA.choose U
      IsAzumaya Γ(X, U) (A.presheaf.obj (op (U : X.Opens))) ↔
        ∀ (m : Ideal Γ(X, U)) [m.IsMaximal], ∃ (n : ℕ) (_ : NeZero n),
          Nonempty ((Γ(X, U) ⧸ m) ⊗[Γ(X, U)] A.presheaf.obj (op (U : X.Opens)) ≃ₐ[Γ(X, U) ⧸ m]
            Matrix (Fin n) (Fin n) (Γ(X, U) ⧸ m)) := by
    let := sectionsAlgebra A ι hA.choose U
    let φ : k →+* Γ(X, U) := (f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    have hφ : φ.FiniteType := (f.finiteType_appLE (isAffineOpen_top _) U.2 le_top).comp
      (.of_surjective _ (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
    let := φ.toAlgebra
    have : Algebra.FiniteType k Γ(X, U) := hφ
    have : IsNoetherianRing Γ(X, U) := Algebra.FiniteType.isNoetherianRing k _
    have : IsJacobsonRing Γ(X, U) := isJacobsonRing_of_finiteType (A := k)
    have := (hfin U).1
    have := Module.finitePresentation_of_finite Γ(X, U) (A.presheaf.obj (op (U : X.Opens)))
    refine IsAzumaya.iff_forall_fibre fun m _ => ?_
    let := Ideal.Quotient.field m
    have : Algebra.FiniteType k (Γ(X, U) ⧸ m) :=
      .of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
    have := finite_of_finite_type_of_isJacobsonRing k (Γ(X, U) ⧸ m)
    exact .of_ringEquiv k _ ((RingEquiv.ofBijective (algebraMap k (Γ(X, U) ⧸ m))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).trans
        (.ofBijective _ m.bijective_algebraMap_quotient_residueField))
  constructor
  · rintro ⟨_, _, h⟩ U hU
    exact ⟨sectionsAlgebra A ι hA.choose U, fun _ => rfl, (key U).1 (h U hU)⟩
  · refine fun h => ⟨hA.choose, hq, fun U hU => (key U).2 ?_⟩
    obtain ⟨a, ha, h⟩ := h U hU
    obtain rfl : a = sectionsAlgebra A ι hA.choose U := Algebra.algebra_ext _ _ ha
    exact h

end ShortProofs.AlgebraSheaf

end
