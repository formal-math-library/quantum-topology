/-
The derived tensor product in a crossing on top of a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.ExcessComponent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingSequences
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.BubbleTensor

/-!
# The derived tensor product in a crossing on top of a cap

On `Y_{n+2} × (Y_n × Y_{n+2})`, the middle chains first, let the first two chains be related by the
cap at `i` and the middle and the last by the crossing at the same place, with a line bundle `B` on
the pairs of the crossing.  The two loci meet with one excess dimension in a bundle of projective
lines over the correspondence of the cap.  So the derived tensor product is `E_i ⊗ B` there in
degree zero and, the conormal line cancelling `E_i` against the bundle of the last chain,
`E'_i ⊗ B` twisted by `-d` in degree minus one.

## Main definitions and results

* `KernelCalculus.CautisKamnitzer.curlTensor`, with `nonempty_curlTensor_iso`
* `KernelCalculus.CautisKamnitzer.nonempty_homology_zero_curlTensor`
* `KernelCalculus.CautisKamnitzer.nonempty_homology_neg_one_curlTensor`
* `KernelCalculus.CautisKamnitzer.isZero_homology_curlTensor`
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram
  CategoryTheory Matrix MonoidalCategory

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open Chain

variable {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The product of the middle factor and the two outer ones. -/
@[reducible]
def curlDiagram : GradedRingDiagram (ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2))) :=
  (chartDiagram hn d w).prod ((chartDiagram hn' d w).prod (chartDiagram hn d w))

/-- The projection to the middle chains. -/
@[reducible] def curlFst : Map (curlDiagram hn hn' d w) (chartDiagram hn d w) :=
  GradedRingDiagram.Map.fst (chartDiagram hn d w)
    ((chartDiagram hn' d w).prod (chartDiagram hn d w))

/-- The first two factors. -/
@[reducible] def curlPair₁ :
    Map (curlDiagram hn hn' d w) ((chartDiagram hn' d w).prod (chartDiagram hn d w)) :=
  Map.proj₁₂ _ _ _

/-- The last two factors. -/
@[reducible] def curlPair₂ : Map (curlDiagram hn hn' d w) (crossingProduct hn d w) :=
  Map.proj₂₃ _ _ _

/-- The functions vanishing where the middle chain is related to the first one by the cap. -/
@[reducible] def curlCapIdeal (U : ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2))) :
    Ideal ((curlDiagram hn hn' d w).ring U) :=
  (locusIdeal hn' hn (fun _ _ M L => InCapCorrespondence i M L)
    ((curlPair₁ hn hn' d w).base U)).map ((curlPair₁ hn hn' d w).app U).toRingHom

/-- The functions vanishing where the middle chain is related to the last one by the crossing. -/
@[reducible] def curlCrossIdeal (U : ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2))) :
    Ideal ((curlDiagram hn hn' d w).ring U) :=
  (crossingIdeal hn d w i ((curlPair₂ hn hn' d w).base U)).map
    ((curlPair₂ hn hn' d w).app U).toRingHom

/-- The functions vanishing on the locus of the composite. -/
@[reducible] def curlIdeal (U : ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2))) :
    Ideal ((curlDiagram hn hn' d w).ring U) :=
  curlCapIdeal hn hn' d w i U ⊔ curlCrossIdeal hn hn' d w i U

theorem res_mem_curlCapIdeal {U V : ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2))}
    (h : U ≤ V) : ∀ x ∈ curlCapIdeal hn hn' d w i U,
      (curlDiagram hn hn' d w).res h x ∈ curlCapIdeal hn hn' d w i V :=
  (curlPair₁ hn hn' d w).res_mem_map (fun h x hx => res_mem_locusIdeal hn' hn _ h x hx) h

theorem res_mem_curlCrossIdeal {U V : ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2))}
    (h : U ≤ V) : ∀ x ∈ curlCrossIdeal hn hn' d w i U,
      (curlDiagram hn hn' d w).res h x ∈ curlCrossIdeal hn hn' d w i V :=
  (curlPair₂ hn hn' d w).res_mem_map (fun h x hx => res_mem_locusIdeal hn hn _ h x hx) h

theorem res_mem_curlIdeal {U V : ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2))}
    (h : U ≤ V) : ∀ x ∈ curlIdeal hn hn' d w i U,
      (curlDiagram hn hn' d w).res h x ∈ curlIdeal hn hn' d w i V := fun x hx => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (res_mem_curlCapIdeal hn hn' d w i h a ha)
    (res_mem_curlCrossIdeal hn hn' d w i h b hb)

/-- The ideal of the locus of the composite contains the parts of pure weight of its functions. -/
theorem hasComponents_curlIdeal (U : ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2))) :
    HasComponents (curlIdeal hn hn' d w i U) :=
  ((hasComponents_capLocus hn hn' d w i _).map (curlPair₁ hn hn' d w)).sup
    (HasComponents.map (curlPair₂ hn hn' d w)
      fun _ hx k => component_mem_crossingIdeal hn d w i hx k)

/-- **The points of the composite.** -/
theorem forall_mem_curlIdeal_iff (U : ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2)))
    (A : Type) [CommRing A] [Algebra ℂ A] (ψ : (curlDiagram hn hn' d w).ring U →ₐ[ℂ] A) :
    (∀ x ∈ curlIdeal hn hn' d w i U, ψ x = 0) ↔
      CapRel i ((chartChain hn' U.2.1).map ((ψ.comp Algebra.TensorProduct.includeRight).comp
          Algebra.TensorProduct.includeLeft).toRingHom)
          ((chartChain hn U.1).map (ψ.comp Algebra.TensorProduct.includeLeft).toRingHom) ∧
        CrossRel i ((chartChain hn U.1).map (ψ.comp Algebra.TensorProduct.includeLeft).toRingHom)
          ((chartChain hn U.2.2).map ((ψ.comp Algebra.TensorProduct.includeRight).comp
            Algebra.TensorProduct.includeRight).toRingHom) :=
  forall_mem_tripleIdeal_iff (A := A) (Rel₁ := fun _ _ M L => CapRel i M L)
    (Rel₂ := fun _ _ L L' => CrossRel i L L')
    (I₁ := locusIdeal hn' hn (fun _ _ M L => InCapCorrespondence i M L) (U.2.1, U.1))
    (I₂ := crossingIdeal hn d w i (U.1, U.2.2))
    (M₀ := chartChain hn' U.2.1) (K₀ := chartChain hn U.1) (L₀ := chartChain hn U.2.2)
    (forall_mem_capLocus_iff hn hn' i (U.2.1, U.1))
    (fun _ _ _ φ => forall_mem_locusIdeal_iff (Rel := fun _ _ L L' => InCrossingLocus i L L')
      (fun _ _ _ _ _ _ hs ht => exists_ideal_crossRel i hs ht) (U.1, U.2.2) φ) ψ

variable {κ : Type} [Fintype κ] (B : (crossingProduct hn d w).Subquotient κ)

/-- The derived pullback of the sheaf of the cap, as a subquotient. -/
@[reducible] def curlCapData : (curlDiagram hn hn' d w).Subquotient (Fin 2 × Fin N) :=
  ((lineData hn d w i.castSucc).pullbackSpan (curlFst hn hn' d w)).restrictTo
    (curlCapIdeal hn hn' d w i) fun h => res_mem_curlCapIdeal hn hn' d w i h

/-- The derived pullback of the bundle on the locus of the crossing, as a subquotient. -/
@[reducible] def curlCrossData : (curlDiagram hn hn' d w).Subquotient κ :=
  (B.pullbackSpan (curlPair₂ hn hn' d w)).restrictTo
    (curlCrossIdeal hn hn' d w i) fun h => res_mem_curlCrossIdeal hn hn' d w i h

/-- The derived tensor product of the two pullbacks. -/
@[reducible] def curlTensor : DerivedCategory (curlDiagram hn hn' d w).Modules :=
  DerivedTensorOpen.derivedTensorSingle (curlCapData hn hn' d w i).toModule
    (curlCrossData hn hn' d w i B).toModule

/-- The data of `E_i ⊗ B` on the locus of the composite. -/
@[reducible] def curlZeroData : (curlDiagram hn hn' d w).Subquotient ((Fin 2 × Fin N) × κ) :=
  (((lineData hn d w i.castSucc).pullbackSpan (curlFst hn hn' d w)).tensorSpan
    (B.pullbackSpan (curlPair₂ hn hn' d w))).restrictTo (curlIdeal hn hn' d w i)
      fun h => res_mem_curlIdeal hn hn' d w i h

/-- The data of `E'_i ⊗ B` on the locus of the composite. -/
@[reducible] def curlTorData : (curlDiagram hn hn' d w).Subquotient ((Fin 2 × Fin N) × κ) :=
  ((((lineData hn d w i.castSucc).pullbackSpan (GradedRingDiagram.Map.snd (chartDiagram hn d w)
      (chartDiagram hn d w))).tensorSpan B).pullbackSpan (curlPair₂ hn hn' d w)).restrictTo
    (curlIdeal hn hn' d w i) fun h => res_mem_curlIdeal hn hn' d w i h

variable (hB : ∀ U, ∃ g φ η, B.IsTrivialisedBy U g φ η)

include hB

/-- **The derived pullbacks are sheaves.** -/
theorem nonempty_curlTensor_iso :
    Nonempty (((derivedTensor (curlDiagram hn hn' d w)).obj
        ((derivedPullback (curlPair₁ hn hn' d w)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn' d w hn i)))).obj
        ((derivedPullback (curlPair₂ hn hn' d w)).obj
          ((DerivedCategory.singleFunctor _ 0).obj
            (restrictToLocus d w hn hn (fun _ _ L L' => InCrossingLocus i L L') B).toModule)) ≅
      curlTensor hn hn' d w i B) := by
  refine Subquotient.nonempty_derivedTensor_obj_iso
    (Subquotient.nonempty_derivedPullback_iso_of_eq (curlPair₁ hn hn' d w)
      (restrictToLocus d w hn' hn (fun _ _ M L => InCapCorrespondence i M L)
        ((lineData hn d w i.castSucc).pullbackSpan
          (Map.snd (chartDiagram hn' d w) (chartDiagram hn d w)))) (fun U => ?_)
      (M := capSheaf hn' d w hn i) rfl (N := (curlCapData hn hn' d w i).toModule)
      (congrArg Subquotient.toModule ?_))
    (Subquotient.nonempty_derivedPullback_iso_of_eq (X := crossingProduct hn d w)
      (curlPair₂ hn hn' d w)
      (restrictToLocus d w hn hn (fun _ _ L L' => InCrossingLocus i L L') B) (fun U => ?_)
      (M := (restrictToLocus d w hn hn (fun _ _ L L' => InCrossingLocus i L L') B).toModule) rfl
      (N := (curlCrossData hn hn' d w i B).toModule) (congrArg Subquotient.toModule ?_)) rfl
  · obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i (U.1, U.1)
    exact ⟨_, _, _, _, (h.isTrivialisedBy_line.pullback _).isCyclicBy_restrictTo _ _
      (hasComponents_capLocus hn hn' d w i _)⟩
  · refine Eq.trans ?_ (Subquotient.restrictTo_pullback _ _ _ _).symm
    rw [Subquotient.pullback_pullback, Map.proj₁₂_comp_snd]
    rfl
  · obtain ⟨g, φ, η, h⟩ := hB ((curlPair₂ hn hn' d w).base U)
    exact ⟨_, _, _, _, h.isCyclicBy_restrictTo _ _
      fun _ hx k => component_mem_crossingIdeal hn d w i hx k⟩
  · exact (Subquotient.restrictTo_pullback _ _ _ _).symm

/-- **Degree zero is `E_i ⊗ B` on the composite.** -/
theorem nonempty_homology_zero_curlTensor :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj (curlTensor hn hn' d w i B) ≅
      (curlZeroData hn hn' d w i B).toModule) := by
  obtain ⟨e⟩ := DerivedTensorOpen.nonempty_homology_zero_iso _ _
    (Subquotient.tensorPairing (curlCapData hn hn' d w i) (curlCrossData hn hn' d w i B))
    fun U => by
      obtain ⟨c, v, c', v', η, η', h⟩ := exists_isCrossingBasis hn d w i (U.1, U.1)
      obtain ⟨g, φ, ζ, hg⟩ := hB ((curlPair₂ hn hn' d w).base U)
      exact ((h.isTrivialisedBy_line.pullback (curlFst hn hn' d w)).isCyclicBy_restrictTo _ _
        ((hasComponents_capLocus hn hn' d w i _).map _)).bijective_lift_tensorPairing
          ((hg.pullback (curlPair₂ hn hn' d w)).isCyclicBy_restrictTo _ _
            (HasComponents.map _ fun _ hx k => component_mem_crossingIdeal hn d w i hx k))
  exact ⟨e ≪≫ eqToIso (congrArg Subquotient.toModule
    (Subquotient.restrictTo_tensor_restrictTo _ _))⟩

omit hB

section Chart

variable {T V : ChartSet (n + 2)} {c e : Fin 2 × Fin N → chartOverlap hn T}
  {c₂ e₂ : Fin 2 × Fin N → chartOverlap hn T} {c' e' : Fin 2 × Fin N → chartOverlap hn V}
  {η η₂ η' : ℤ} (h : IsCrossingBasis hn d w i (T, T) c e c₂ e₂ η η₂)
  (h' : IsCrossingBasis hn d w i (T, V) c e c' e' η η')

include h

/-- The coefficient as a function on the pairs cuts out the chains of the cap in the first. -/
theorem leftFun_capCoefficient_cuts (A : Type) [CommRing A] [Algebra ℂ A]
    (φ : (crossingProduct hn d w).ring (T, V) →ₐ[ℂ] A) :
    ((((chartChain hn T).map (leftFun hn d w (T, V)).toRingHom).map φ.toRingHom).member
        (i + 2)).map (shift A N) ≤
      (((chartChain hn T).map (leftFun hn d w (T, V)).toRingHom).map φ.toRingHom).member i ↔
    φ (leftFun hn d w (T, V) (capCoefficient hn T c₂ e)) = 0 := by
  rw [Chain.map_map]
  exact h.isCapDivisor_capCoefficient A (φ.comp (leftFun hn d w (T, V)))

include h'

/-- **The colon of the crossing by the coefficient** is generated by the factor of the diagonal. -/
theorem mem_of_capCoefficient_mul_mem {x : (crossingProduct hn d w).ring (T, V)}
    (hx : leftFun hn d w (T, V) (capCoefficient hn T c₂ e) * x ∈ crossingIdeal hn d w i (T, V)) :
    x ∈ Ideal.span {diagonalFactor hn d w (T, V) c e'} ⊔ crossingIdeal hn d w i (T, V) :=
  h'.isCrossingIdeals.mem_span_sup_of_divisor_mul_mem
    (leftFun_capCoefficient_cuts hn d w i h) hx

/-- **The factor of the diagonal is regular modulo the crossing and the coefficient.** -/
theorem mem_of_diagonalFactor_mul_mem {x : (crossingProduct hn d w).ring (T, V)}
    (hx : diagonalFactor hn d w (T, V) c e' * x ∈ crossingIdeal hn d w i (T, V) ⊔
      Ideal.span {leftFun hn d w (T, V) (capCoefficient hn T c₂ e)}) :
    x ∈ crossingIdeal hn d w i (T, V) ⊔
      Ideal.span {leftFun hn d w (T, V) (capCoefficient hn T c₂ e)} :=
  h'.isCrossingIdeals.mem_sup_span_of_diagonalFactor_mul_mem
    (leftFun_capCoefficient_cuts hn d w i h) hx

/-- The two functions together vanish on the locus of the crossing. -/
theorem capCoefficient_mul_diagonalFactor_mem :
    leftFun hn d w (T, V) (capCoefficient hn T c₂ e) * diagonalFactor hn d w (T, V) c e' ∈
      crossingIdeal hn d w i (T, V) :=
  h'.isCrossingIdeals.divisor_mul_diagonalFactor_mem (leftFun_capCoefficient_cuts hn d w i h)

omit h'

/-- The locus of the cap is a piece of the zeros of the coefficient. -/
theorem exists_isAwayPiece_capLocus (V' : ChartSet n) :
    ∃ g, IsAwayPiece (Algebra.TensorProduct.includeRight : chartOverlap hn T →ₐ[ℂ]
        chartOverlap hn' V' ⊗[ℂ] chartOverlap hn T).toRingHom
      (Ideal.span {capCoefficient hn T c₂ e}) g
      (locusIdeal hn' hn (fun _ _ M L => InCapCorrespondence i M L) (V', T)) := by
  obtain ⟨v, hv⟩ := T.2
  let σ := Algebra.TensorProduct.comm ℂ (chartOverlap hn T) (chartOverlap hn' V')
  let I := locusIdeal hn' hn (fun _ _ M L => InCapCorrespondence i M L) (V', T)
  obtain ⟨g, hg⟩ := exists_isAwayPiece_capRel (Nat.le_of_lt_succ i.2) hn
    (isUniversalFor_chartChain hn' V') (isUniversalFor_chartChain hn T)
    (Finset.mem_image_of_mem (wordFrame hn) hv) h.isCapDivisor_capCoefficient
    (I := I.comap σ.toAlgHom.toRingHom) fun A _ _ φ => by
      have hcomp : ∀ x, φ (σ.symm (σ x)) = φ x := fun x => by rw [AlgEquiv.symm_apply_apply]
      refine Iff.trans ⟨fun h₀ y hy => ?_, fun h₀ x hx => ?_⟩
        ((forall_mem_capLocus_iff hn hn' i (V', T) A (φ.comp σ.symm.toAlgHom)).trans ?_)
      · exact h₀ (σ.symm y) (show σ (σ.symm y) ∈ I by rwa [AlgEquiv.apply_symm_apply])
      · exact (hcomp x).symm.trans (h₀ (σ x) hx)
      · have hl : (φ.comp σ.symm.toAlgHom).comp Algebra.TensorProduct.includeLeft =
            φ.comp Algebra.TensorProduct.includeRight := AlgHom.ext fun x => rfl
        have hr : (φ.comp σ.symm.toAlgHom).comp Algebra.TensorProduct.includeRight =
            φ.comp Algebra.TensorProduct.includeLeft := AlgHom.ext fun x => rfl
        rw [hl, hr]
  exact ⟨g, hg.of_comap σ.toRingEquiv fun r => rfl⟩

end Chart

include hB in
/-- **The conormal sections of the cap and the crossing.** -/
theorem nonempty_curlConormal :
    Nonempty (Subquotient.ConormalBundle
      ((lineData hn d w i.castSucc).pullbackSpan (curlFst hn hn' d w))
      (curlCrossData hn hn' d w i B)
      ((((lineData hn d w i.castSucc).pullbackSpan (GradedRingDiagram.Map.snd (chartDiagram hn d w)
        (chartDiagram hn d w))).tensorSpan B).pullbackSpan (curlPair₂ hn hn' d w))
      (curlCapIdeal hn hn' d w i) (curlCrossIdeal hn hn' d w i)
      (fun h => res_mem_curlCapIdeal hn hn' d w i h) (-d)) := by
  choose c e c' e' η η' h using fun V => exists_isCrossingBasis hn d w i (V, V)
  choose g φ ζ hg using hB
  have h₂ (T V : ChartSet (n + 2)) :
      IsCrossingBasis hn d w i (T, V) (c T) (e T) (c' V) (e' V) (η T) (η' V) :=
    ⟨(h T).basis, (h V).basis', (h T).vec, (h T).form, (h V).vec', (h V).form'⟩
  let f := curlFst hn hn' d w
  let p := curlPair₂ hn hn' d w
  let q := GradedRingDiagram.Map.snd (chartDiagram hn d w) (chartDiagram hn d w)
  refine ⟨{
    gen := fun U => f.app U ∘ e' U.1
    form := fun U => f.app U ∘ c' U.1
    wt := fun U => η' U.1
    isTrivialised := fun U => (h U.1).isTrivialisedBy_line.pullback f
    gen' := fun U => p.app U ∘ g (p.base U)
    form' := fun U => p.app U ∘ φ (p.base U)
    wt' := fun U => ζ (p.base U)
    isCyclic := fun U => ((hg (p.base U)).pullback p).isCyclicBy_restrictTo _ _
      (HasComponents.map _ fun _ hx k => component_mem_crossingIdeal hn d w i hx k)
    lineGen := fun U => p.app U ∘ fun r => (q.app (p.base U) ∘ e' U.2.2) r.1 * g (p.base U) r.2
    lineForm := fun U => p.app U ∘ fun r => (q.app (p.base U) ∘ c' U.2.2) r.1 * φ (p.base U) r.2
    lineWt := fun U => η' U.2.2 + ζ (p.base U)
    isTrivialisedLine := fun U =>
      (((h U.2.2).isTrivialisedBy_line.pullback q).tensor (hg (p.base U))).pullback p
    hasComponents := fun U => (hasComponents_capLocus hn hn' d w i _).map _
    elt := fun U => f.app U (capCoefficient hn U.1 (c' U.1) (e U.1)) *
      p.app U (diagonalFactor hn d w (p.base U) (c U.1) (e' U.2.2))
    elt_mem_piece := fun U => ?_
    elt_mem := fun U => ?_
    elt_mem' := fun U => ?_
    inf_le := fun U => ?_
    regular := fun U => ?_
    compatible := fun {U V} hUV => ?_ }⟩
  · rw [show η' U.2.2 + ζ (p.base U) + -d - (η' U.1 + ζ (p.base U)) =
      (η U.1 - d - η' U.1) + (-η U.1 + η' U.2.2) by ring]
    exact mul_mem_piece (f.app_mem_piece (h U.1).capCoefficient_mem_piece)
      (p.app_mem_piece (h₂ U.1 U.2.2).diagonalFactor_mem_piece)
  · refine Ideal.mul_mem_right _ _ ?_
    have e₁ := Map.proj₁₂_app_one_tmul (chartDiagram hn' d w) (chartDiagram hn d w)
      (chartDiagram hn d w) U (capCoefficient hn U.1 (c' U.1) (e U.1))
    exact e₁ ▸ Ideal.mem_map_of_mem ((curlPair₁ hn hn' d w).app U).toRingHom
      (fun _ _ _ φ hφ => ((h U.1).isCapDivisor_capCoefficient _
        (φ.comp Algebra.TensorProduct.includeRight)).1
          (Submodule.map_le_iff_le_comap.2 (hφ.mem (Nat.le_of_lt_succ i.2)).le))
  · have e₂ := Map.proj₂₃_app_tmul_one (chartDiagram hn' d w) (chartDiagram hn d w)
      (chartDiagram hn d w) U (capCoefficient hn U.1 (c' U.1) (e U.1))
    rw [← e₂]
    exact (map_mul (p.app U) _ _) ▸ Ideal.mem_map_of_mem (p.app U).toRingHom
      (capCoefficient_mul_diagonalFactor_mem hn d w i (h U.1) (h₂ U.1 U.2.2))
  · obtain ⟨t, ht⟩ := exists_isAwayPiece_capLocus hn hn' d w i (h U.1) U.2.1
    exact (excess_tripleIdeal_component (h U.1).isSMulRegular_capCoefficient ht
      (fun x => mem_of_capCoefficient_mul_mem hn d w i (h U.1) (h₂ U.1 U.2.2))
      (fun x => mem_of_diagonalFactor_mul_mem hn d w i (h U.1) (h₂ U.1 U.2.2))).1
  · obtain ⟨t, ht⟩ := exists_isAwayPiece_capLocus hn hn' d w i (h U.1) U.2.1
    exact (excess_tripleIdeal_component (h U.1).isSMulRegular_capCoefficient ht
      (fun x => mem_of_capCoefficient_mul_mem hn d w i (h U.1) (h₂ U.1 U.2.2))
      (fun x => mem_of_diagonalFactor_mul_mem hn d w i (h U.1) (h₂ U.1 U.2.2))).2
  · let X := curlDiagram hn hn' d w
    let ρ := chartRes hn hUV.1
    let ρ' := chartRes hn hUV.2.2
    have hb : IsCrossingBasis hn d w i (V.1, V.1) (ρ ∘ c U.1) (ρ ∘ e U.1) (ρ ∘ c' U.1)
        (ρ ∘ e' U.1) (η U.1) (η' U.1) := (h U.1).res hn d w i (V := (V.1, V.1)) ⟨hUV.1, hUV.1⟩
    have hb₂ : IsCrossingBasis hn d w i (p.base V) (ρ ∘ c U.1) (ρ ∘ e U.1) (ρ' ∘ c' U.2.2)
        (ρ' ∘ e' U.2.2) (η U.1) (η' U.2.2) :=
      (h₂ U.1 U.2.2).res hn d w i (V := p.base V) (p.base_monotone hUV)
    let σ := (crossingProduct hn d w).res (p.base_monotone hUV)
    let a₁ := c' V.1 ⬝ᵥ (ρ ∘ e' U.1)
    let a₂ := c' V.2.2 ⬝ᵥ (ρ' ∘ e' U.2.2)
    let b₁ := e V.1 ⬝ᵥ (ρ ∘ c U.1)
    let β := φ (p.base V) ⬝ᵥ (σ ∘ g (p.base U))
    let k := capCoefficient hn V.1 (ρ ∘ c' U.1) (ρ ∘ e U.1)
    let δU := diagonalFactor hn d w (p.base V) (ρ ∘ c U.1) (ρ' ∘ e' U.2.2)
    let δV := diagonalFactor hn d w (p.base V) (c V.1) (e' V.2.2)
    let G : (Fin 2 × Fin N) × κ → X.ring V := fun r =>
      (f.app V ∘ e' V.1) r.1 * (p.app V ∘ g (p.base V)) r.2
    let G' : (Fin 2 × Fin N) × κ → X.ring V := fun r =>
      (f.app V ∘ (ρ ∘ e' U.1)) r.1 * (p.app V ∘ (σ ∘ g (p.base U))) r.2
    have hk : capCoefficient hn V.1 (c' V.1) (e V.1) = k * (a₁ * b₁) :=
      (h V.1).capCoefficient_eq_mul hb
    have hδ : δU - leftFun hn d w (p.base V) b₁ * rightFun hn d w (p.base V) a₂ * δV ∈
        crossingIdeal hn d w i (p.base V) := by
      have h₃ : IsCrossingBasis hn d w i (p.base V) (c V.1) (e V.1) (c' V.2.2) (e' V.2.2) (η V.1)
          (η' V.2.2) := h₂ V.1 V.2.2
      have h0 := h₃.diagSum_sub_mem hn d w i hb₂.isTrivialisedBy.mem_num
      have h₄ : crossingGen hn d w (p.base V) (e V.1) (c' V.2.2) ⬝ᵥ
          crossingGen hn d w (p.base V) (ρ ∘ c U.1) (ρ' ∘ e' U.2.2) =
            leftFun hn d w (p.base V) b₁ * rightFun hn d w (p.base V) a₂ :=
        (dotProduct_crossingGen hn d w (U := p.base V) _ _ _ _).trans (congrArg₂ (· * ·)
          ((leftFun hn d w (p.base V)).toRingHom.map_dotProduct _ _).symm
          ((rightFun hn d w (p.base V)).toRingHom.map_dotProduct _ _).symm)
      refine Eq.mp (congrArg (· ∈ _) ?_) h0
      rw [h₄, diagSum_apply]
      rfl
    have hI : f.app V k ∈ curlCapIdeal hn hn' d w i V := by
      have e₁ := Map.proj₁₂_app_one_tmul (chartDiagram hn' d w) (chartDiagram hn d w)
        (chartDiagram hn d w) V k
      exact e₁ ▸ Ideal.mem_map_of_mem ((curlPair₁ hn hn' d w).app V).toRingHom
        (fun _ _ _ φ hφ => (hb.isCapDivisor_capCoefficient _
          (φ.comp Algebra.TensorProduct.includeRight)).1
            (Submodule.map_le_iff_le_comap.2 (hφ.mem (Nat.le_of_lt_succ i.2)).le))
    let rest := f.app V a₁ * p.app V β *
      p.app V (δU - leftFun hn d w (p.base V) b₁ * rightFun hn d w (p.base V) a₂ * δV)
    have hrest : rest ∈ curlCrossIdeal hn hn' d w i V :=
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hδ)
    have hx : G' - (f.app V a₁ * p.app V β) • G ∈
        (((lineData hn d w i.castSucc).pullbackSpan f).tensorSpan (B.pullbackSpan p)).den V := by
      have hS := ((h V.1).isTrivialisedBy_line.pullback f (V := V)).tensor
        ((hg (p.base V)).pullback p)
      have h0 := hS.sub_mem G' (Submodule.subset_span ⟨f.app V ∘ (ρ ∘ e' U.1),
        Submodule.subset_span ⟨_, hb.isTrivialisedBy_line.mem_num, rfl⟩,
        p.app V ∘ (σ ∘ g (p.base U)), Submodule.subset_span
          ⟨_, B.res_num (p.base_monotone hUV) _ (hg (p.base U)).mem_num, rfl⟩, rfl⟩)
      rwa [dotProduct_prod_mul,
        show (f.app V ∘ c' V.1) ⬝ᵥ (f.app V ∘ (ρ ∘ e' U.1)) = f.app V a₁ from
          ((f.app V).toRingHom.map_dotProduct _ _).symm,
        show (p.app V ∘ φ (p.base V)) ⬝ᵥ (p.app V ∘ (σ ∘ g (p.base U))) = p.app V β from
          ((p.app V).toRingHom.map_dotProduct _ _).symm] at h0
    have hkey : (f.app V k * p.app V δU) • (G' - (f.app V a₁ * p.app V β) • G) +
        (f.app V k * rest) • G ∈
        ((((lineData hn d w i.castSucc).pullbackSpan f).idealPart (curlCapIdeal hn hn' d w i)
          (fun h => res_mem_curlCapIdeal hn hn' d w i h)).tensorSpan
            (curlCrossData hn hn' d w i B)).den V := by
      refine add_mem (Subquotient.smul_mem_den_tensor_idealPart
        (J := curlCrossIdeal hn hn' d w i)
        (hJ := fun h => res_mem_curlCrossIdeal hn hn' d w i h) (Ideal.mul_mem_right _ _ hI) hx) ?_
      refine Submodule.mem_sup_right (Submodule.subset_span ⟨f.app V k • (f.app V ∘ e' V.1),
        ⟨Submodule.smul_mem _ _ ((h V.1).isTrivialisedBy_line.pullback f (V := V)).mem_num,
          Submodule.mem_sup_right (Submodule.smul_mem_smul hI
            ((h V.1).isTrivialisedBy_line.pullback f (V := V)).mem_num)⟩,
        rest • (p.app V ∘ g (p.base V)), Submodule.mem_sup_right
          (Submodule.smul_mem_smul hrest ((hg (p.base V)).pullback p (V := V)).mem_num),
        funext fun r => ?_⟩)
      simp only [G, Pi.smul_apply, smul_eq_mul]
      ring
    refine Eq.mp (congrArg (· ∈ _) ?_) hkey
    have hline : (p.app V ∘ fun r : (Fin 2 × Fin N) × κ =>
          (q.app (p.base V) ∘ c' V.2.2) r.1 * φ (p.base V) r.2) ⬝ᵥ
        (X.res hUV ∘ (p.app U ∘ fun r : (Fin 2 × Fin N) × κ =>
          (q.app (p.base U) ∘ e' U.2.2) r.1 * g (p.base U) r.2)) =
        p.app V (rightFun hn d w (p.base V) a₂ * β) := by
      rw [show X.res hUV ∘ (p.app U ∘ fun r : (Fin 2 × Fin N) × κ =>
          (q.app (p.base U) ∘ e' U.2.2) r.1 * g (p.base U) r.2) =
          p.app V ∘ fun r : (Fin 2 × Fin N) × κ =>
            (q.app (p.base V) ∘ (ρ' ∘ e' U.2.2)) r.1 * (σ ∘ g (p.base U)) r.2 from
        funext fun r => (p.natural hUV _).trans (congrArg (p.app V)
          ((map_mul σ _ _).trans (congrArg (· * _) (q.natural (p.base_monotone hUV) _))))]
      refine ((p.app V).toRingHom.map_dotProduct _ _).symm.trans (congrArg (p.app V) ?_)
      rw [dotProduct_prod_mul]
      exact congrArg (· * β) ((q.app (p.base V)).toRingHom.map_dotProduct _ _).symm
    have hres : X.res hUV (f.app U (capCoefficient hn U.1 (c' U.1) (e U.1)) *
        p.app U (diagonalFactor hn d w (p.base U) (c U.1) (e' U.2.2))) =
        f.app V k * p.app V δU := by
      refine (map_mul _ _ _).trans (congrArg₂ (· * ·)
        ((f.natural hUV _).trans (congrArg (f.app V) (chartRes_capCoefficient hn hUV.1 _ _)))
        ((p.natural hUV _).trans (congrArg (p.app V) ?_)))
      refine (σ.toRingHom.map_dotProduct _ _).trans (congrArg₂ (· ⬝ᵥ ·)
        (funext fun r => (GradedRingDiagram.Map.fst (chartDiagram hn d w)
          (chartDiagram hn d w)).natural (p.base_monotone hUV) _)
        (funext fun r => q.natural (p.base_monotone hUV) _))
    funext r
    show _ = X.res hUV (_ * (f.app U (e' U.1 r.1) * p.app U (g (p.base U) r.2))) - _
    refine Eq.trans ?_ (congrArg (· - _) ((map_mul (X.res hUV) _ _).trans (congrArg₂ (· * ·) hres
      ((map_mul (X.res hUV) _ _).trans (congrArg₂ (· * ·) (f.natural hUV _)
        (p.natural hUV _)))))).symm
    have hk' : f.app V (capCoefficient hn V.1 (c' V.1) (e V.1)) =
        f.app V k * (f.app V a₁ * f.app V b₁) :=
      (congrArg (f.app V) hk).trans ((map_mul _ _ _).trans (congrArg _ (map_mul (f.app V) _ _)))
    erw [hline, hk']
    simp only [rest, G, G', δV, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, map_mul, map_sub]
    rw [show p.app V (leftFun hn d w (p.base V) b₁) = f.app V b₁ from
      Map.proj₂₃_app_tmul_one (chartDiagram hn' d w) (chartDiagram hn d w) (chartDiagram hn d w)
        V b₁]
    ring_nf
    rfl

include hB in
/-- **Degree minus one is `E'_i ⊗ B` on the composite, twisted by `-d`.** -/
theorem nonempty_homology_neg_one_curlTensor :
    Nonempty ((DerivedCategory.homologyFunctor _ (-1)).obj (curlTensor hn hn' d w i B) ≅
      ((curlDiagram hn hn' d w).twist (-d)).obj (curlTorData hn hn' d w i B).toModule) := by
  obtain ⟨D⟩ := nonempty_curlConormal hn hn' d w i B hB
  exact D.nonempty_homology_neg_one_iso_of_eq (C := curlTensor hn hn' d w i B)
    (M := (curlCapData hn hn' d w i).toModule) (N := (curlCrossData hn hn' d w i B).toModule)
    rfl rfl rfl (curlIdeal hn hn' d w i) (fun h => res_mem_curlIdeal hn hn' d w i h) (fun U => rfl)
    (M' := (curlTorData hn hn' d w i B).toModule) rfl

include hB in
/-- **The other degrees vanish.** -/
theorem isZero_homology_curlTensor {k : ℤ} (h₀ : k ≠ 0) (h₁ : k ≠ -1) :
    Limits.IsZero ((DerivedCategory.homologyFunctor _ k).obj (curlTensor hn hn' d w i B)) := by
  rcases lt_or_gt_of_ne h₀ with hk | hk
  swap
  · exact DerivedTensorOpen.isZero_homology_of_pos _ _ hk
  obtain ⟨D⟩ := nonempty_curlConormal hn hn' d w i B hB
  refine Subquotient.isZero_homology_of_eq (C := curlTensor hn hn' d w i B)
    (M := (curlCapData hn hn' d w i).toModule) (N := (curlCrossData hn hn' d w i B).toModule)
    rfl rfl rfl (fun U => ⟨_, _, _, D.isTrivialised U⟩) D.hasComponents
    fun U => ⟨_, _, _, _, D.isCyclic U, fun F hF₀ hF π hπ => ?_⟩
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i (U.1, U.1)
  obtain ⟨t, ht⟩ := exists_isAwayPiece_capLocus hn hn' d w i h U.2.1
  exact @exactAt_tensorRight_triple_left (chartOverlap hn' U.2.1) (chartOverlap hn U.1)
    (chartOverlap hn U.2.2) _ _ _ _ _ _
    _ (crossingIdeal hn d w i (U.1, U.2.2)) _ t
    h.isSMulRegular_capCoefficient ht k (by omega) F hF₀ hF π hπ

end KernelCalculus.CautisKamnitzer

end
