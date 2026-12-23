/-
A cap followed by a cup at another place.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPiece
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeTor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.StepTransferData
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingInverse
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelComposite

/-!
# A cap followed by a cup at another place

Caps at two different places meet properly on the longer chains, so a cap followed by a cup at
another place is Tor-independent.  When the middle chain is determined and natural maps of
coordinates carry the two bundles on it to bundles of the outer factors, the convolution of their
sheaves is a twist of the product of the latter on the outer chains.

## Main results

* `KernelCalculus.CautisKamnitzer.exists_resolution_exactAt_capRel_capRel`: caps at two places are
  Tor-independent.
* `KernelCalculus.CautisKamnitzer.nonempty_cupObject_conv_capObject_long`
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry GradedRingDiagram Matrix

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Chain

variable {N n : ℕ}

variable {R P Q : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P] [CommRing Q]
  [Algebra ℂ Q]

/-- **Caps at two different places are Tor-independent** on the longer chains. -/
theorem exists_resolution_exactAt_capRel_capRel {j a : ℕ} (hj : j ≤ n) (ha : a ≤ n) (haj : a ≠ j)
    (hm : n + 2 ≤ N) {S S' : Finset (Frame N n)} {T : Finset (Frame N (n + 2))}
    {M₀ : Chain R N n} {V : Chain P N (n + 2)} {M₀' : Chain Q N n} (hM : M₀.IsUniversalFor S)
    (hV : V.IsUniversalFor T) (hM' : M₀'.IsUniversalFor S') {v : ℕ → Fin 2}
    (hv : stackFrame v hm ∈ T) {I₁ : Ideal (R ⊗[ℂ] P)}
    (hI₁ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
      (∀ x ∈ I₁, φ x = 0) ↔ CapRel j (M₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        (V.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom))
    {I₂ : Ideal (P ⊗[ℂ] Q)}
    (hI₂ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : P ⊗[ℂ] Q →ₐ[ℂ] A),
      (∀ x ∈ I₂, φ x = 0) ↔
        CapRel a (M₀'.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)
          (V.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)) :
    ∃ (F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
      (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom))),
      QuasiIso π ∧ ∀ n : ℤ, n ≠ 0 →
        (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt n := by
  obtain ⟨δ, hδ⟩ := exists_capDivisor hm (show a + 2 ≤ n + 2 by omega) hV hv
  obtain ⟨h, hh⟩ := exists_isAwayPiece_capRel ha hm hM' hV hv hδ hI₂
  exact exists_resolution_exactAt_tensorRight
    (isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx =>
      capDivisor_eq_zero hm hV hv (by omega) hδ hx)
    (isSMulRegular_quotient_capRel hj hm hM hV hv ha haj hδ hI₁) hh

/-- The twist of a composite of kernels, for kernels equal to the given ones. -/
theorem nonempty_twist_kernelComp_of_eq {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {d : ℤ}
    {w : Fin 2 → ℤ}
    {K K' : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules}
    {L L' : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules}
    {T : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hc d w)).Modules} {m : ℤ}
    (h : Nonempty ((((chartDiagram ha d w).prod (chartDiagram hc d w)).derivedTwist m).obj
      (kernelComp K L) ≅ T)) (hK : K = K') (hL : L = L') :
    Nonempty ((((chartDiagram ha d w).prod (chartDiagram hc d w)).derivedTwist m).obj
      (kernelComp K' L') ≅ T) := by
  subst hK hL
  exact h

variable (hm : n + 2 ≤ N) (hN : n + 2 + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- **A cap followed by a cup at another place**: the bundles are carried to the outer factors. -/
theorem nonempty_cupObject_conv_capObject_long {Rel : ChainRelation N (n + 2) N (n + 2)}
    (p q : Fin (n + 2 + 1)) (hpq : (q : ℕ) ≠ p) (hex : IsClosedRelation Rel)
    (hc : ∀ U, HasComponents (X := (chartDiagram hm d w).prod (chartDiagram hm d w))
      (locusIdeal hm hm Rel U))
    (hcomp : ∀ (A : Type) [CommRing A] (M M' : Chain A N (n + 2))
      (K : Chain A N (n + 2 + 2)), CapRel p M K → CapRel q M' K → Rel A M M')
    (huniq : ∀ (A : Type) [CommRing A] (M M' : Chain A N (n + 2))
      (K K' : Chain A N (n + 2 + 2)),
      CapRel p M K → CapRel q M' K → CapRel p M K' → CapRel q M' K' → K = K')
    (hlift : ∀ (A : Type) [CommRing A] (M M' : Chain A N (n + 2)) (v v' : ℕ → Fin 2),
      M.IsFramedBy (stackFrame v hm) → M'.IsFramedBy (stackFrame v' hm) → Rel A M M' →
        ∃ K : Chain A N (n + 2 + 2), CapRel p M K ∧ CapRel q M' K ∧ ∃ s, K.IsFramedBy s)
    (l₁ l₂ : Fin (n + 2)) (m₁ m₂ : ℤ)
    (f₁ f₂ : ∀ (C : Type) [CommRing C], (Fin 2 × Fin N → C) →ₗ[C] (Fin 2 × Fin N → C))
    (hf₁ : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : Fin 2 × Fin N → C),
      g ∘ f₁ C v = f₁ C' (g ∘ v))
    (hf₂ : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : Fin 2 × Fin N → C),
      g ∘ f₂ C v = f₂ C' (g ∘ v))
    (hw₁ : ∀ (U : ChartSet (n + 2 + 2) × ChartSet (n + 2) × ChartSet (n + 2))
      (v : Fin 2 × Fin N → ((chartDiagram hN d w).prod
        ((chartDiagram hm d w).prod (chartDiagram hm d w))).ring U) (k : ℤ),
      (∀ i, v i ∈ ((chartDiagram hN d w).prod
        ((chartDiagram hm d w).prod (chartDiagram hm d w))).piece U (k - torusWeight d w i)) →
      ∀ i, f₁ _ v i ∈ ((chartDiagram hN d w).prod
        ((chartDiagram hm d w).prod (chartDiagram hm d w))).piece U (k + m₁ - torusWeight d w i))
    (hw₂ : ∀ (U : ChartSet (n + 2 + 2) × ChartSet (n + 2) × ChartSet (n + 2))
      (v : Fin 2 × Fin N → ((chartDiagram hN d w).prod
        ((chartDiagram hm d w).prod (chartDiagram hm d w))).ring U) (k : ℤ),
      (∀ i, v i ∈ ((chartDiagram hN d w).prod
        ((chartDiagram hm d w).prod (chartDiagram hm d w))).piece U (k - -torusWeight d w i)) →
      ∀ i, f₂ _ v i ∈ ((chartDiagram hN d w).prod
        ((chartDiagram hm d w).prod (chartDiagram hm d w))).piece U (k + m₂ - -torusWeight d w i))
    (hmem₁ : ∀ (C : Type) [CommRing C] (M' : Chain C N (n + 2)) (K : Chain C N (n + 2 + 2)),
      CapRel q M' K → ∀ r ≤ 1, ∀ x ∈ K.member ((p : ℕ) + r), f₁ C x ∈ M'.member ((l₁ : ℕ) + r))
    (hmem₂ : ∀ (C : Type) [CommRing C] (M : Chain C N (n + 2)) (K : Chain C N (n + 2 + 2)),
      CapRel p M K → ∀ r ≤ 1, ∀ x ∈ annihilatorVectors (K.member ((q : ℕ) + 1 + r)),
        f₂ C x ∈ annihilatorVectors (M.member ((l₂ : ℕ) + r)))
    (hunit₁ : ∀ (C : Type) [CommRing C] (M' : Chain C N (n + 2)) (K : Chain C N (n + 2 + 2)),
      CapRel q M' K → ∀ c e c' e', IsStepBasis K p c e → IsStepBasis M' l₁ c' e' →
        IsUnit (c' ⬝ᵥ f₁ C e))
    (hunit₂ : ∀ (C : Type) [CommRing C] (M : Chain C N (n + 2)) (K : Chain C N (n + 2 + 2)),
      CapRel p M K → ∀ c e c' e', IsStepBasis K ((q : ℕ) + 1) c e → IsStepBasis M l₂ c' e' →
        IsUnit (e' ⬝ᵥ f₂ C c)) :
    Nonempty ((((chartDiagram hm d w).prod (chartDiagram hm d w)).derivedTwist (m₁ + m₂)).obj
        (kernelComp (cupObject hN hm d w q) (capObject hN hm d w p)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (restrictToLocus d w hm hm Rel
        (((lineData hm d w l₁).pullbackSpan (Map.snd _ _)).tensorSpan
          ((dualLineData hm d w l₂).pullbackSpan (Map.fst _ _)))).toModule) := by
  let X := chartDiagram hm d w
  let Y := chartDiagram hN d w
  refine nonempty_twist_kernelComp_of_eq (K' := cupObject hN hm d w q)
    (L' := capObject hN hm d w p) (nonempty_twist_kernelComp_iso hm hN hm d w
    (Rel₁ := fun _ _ M K => InCapCorrespondence p M K)
    (Rel₂ := fun _ _ K M' => InCapCorrespondence q M' K) (Rel₃ := Rel)
    ((lineData hN d w p.castSucc).pullbackSpan (Map.snd X Y))
    ((dualLineData hN d w q.succ).pullbackSpan (Map.fst Y X))
    ((lineData hm d w l₁).pullbackSpan (Map.snd X X))
    ((dualLineData hm d w l₂).pullbackSpan (Map.fst X X)) m₁ m₂
    (isClosedRelation_cap p hN) (isClosedRelation_cup q hN) hex
    (fun _ _ _ _ g _ _ h => CapRel.map h hN g) (fun _ _ _ _ g _ _ h => CapRel.map h hN g)
    (fun A _ M K M' h h' => hcomp A M M' K h h')
    (fun A _ M K K' M' h h' k k' => huniq A M M' K K' h h' k k')
    hlift (hasComponents_capIdeal hm hN d w p) (hasComponents_cupIdeal hm hN d w q) hc
    ?_ f₁ f₂ hf₁ hf₂ hw₁ hw₂ ?_ ?_) (StatementNotions.obj_eq_of_functorValue_eq rfl)
    (StatementNotions.obj_eq_of_functorValue_eq rfl)
  · -- the two sheaves are Tor-independent
    intro U
    obtain ⟨v, hv⟩ := U.1.2
    exact exists_resolution_exactAt_capRel_capRel
      (R := chartOverlap hm U.2.1) (P := chartOverlap hN U.1) (Q := chartOverlap hm U.2.2)
      (j := (p : ℕ)) (a := (q : ℕ)) (by omega) (by omega) hpq hN
      (isUniversalFor_chartChain hm U.2.1) (isUniversalFor_chartChain hN U.1)
      (isUniversalFor_chartChain hm U.2.2) (Finset.mem_image_of_mem _ hv)
      (I₁ := locusIdeal hm hN (fun _ _ M K => InCapCorrespondence p M K) (U.2.1, U.1))
      (fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hm) (hb := hN)
        (Rel := fun _ _ M K => InCapCorrespondence p M K) (isClosedRelation_cap p hN)
        (U.2.1, U.1) φ)
      (I₂ := locusIdeal hN hm (fun _ _ K M' => InCapCorrespondence q M' K) (U.1, U.2.2))
      fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hN) (hb := hm)
        (Rel := fun _ _ K M' => InCapCorrespondence q M' K) (isClosedRelation_cup q hN)
        (U.1, U.2.2) φ
  · intro U C θ χ₁ χ₃ V
    obtain ⟨-, h₂⟩ := rel_compositeLocusIdeal_mk hm hN hm d w
      (Rel₁ := fun _ _ M K => InCapCorrespondence p M K)
      (Rel₂ := fun _ _ K M' => InCapCorrespondence q M' K)
      (isClosedRelation_cap p hN) (isClosedRelation_cup q hN) U
    have hρ : χ₁.comp ((Map.snd X Y).app (U.2.1, U.1)).toRingHom =
        θ.comp ((Map.fst Y (X.prod X)).app U).toRingHom :=
      congrArg (fun g => θ.comp (AlgHom.toRingHom g))
        (Map.proj₁₂_app_comp_snd (X := X) (Y := Y) (Z := X) U)
    rw [← hρ] at h₂
    exact transfer_pullback_lineData (k := p.castSucc) (l := l₁) (f₁ C) (Map.snd X Y) (Map.snd X X)
      (U₀ := (U.2.1, U.1)) (V₀ := U.2) χ₁ χ₃ (hmem₁ C _ _ h₂) (hunit₁ C _ _ h₂)
  · intro U C θ χ₂ χ₃ V
    obtain ⟨h₁, -⟩ := rel_compositeLocusIdeal_mk hm hN hm d w
      (Rel₁ := fun _ _ M K => InCapCorrespondence p M K)
      (Rel₂ := fun _ _ K M' => InCapCorrespondence q M' K)
      (isClosedRelation_cap p hN) (isClosedRelation_cup q hN) U
    have hρ : χ₂.comp ((Map.fst Y X).app (U.1, U.2.2)).toRingHom =
        θ.comp ((Map.fst Y (X.prod X)).app U).toRingHom :=
      congrArg (fun g => θ.comp (AlgHom.toRingHom g))
        (Map.proj₂₃_app_comp_fst (X := X) (Y := Y) (Z := X) U)
    rw [← hρ] at h₁
    exact transfer_pullback_dualLineData (k := q.succ) (l := l₂) (f₂ C) (Map.fst Y X) (Map.fst X X)
      (U₀ := (U.1, U.2.2)) (V₀ := U.2) χ₂ χ₃ (hmem₂ C _ _ h₁) (hunit₂ C _ _ h₁)

end KernelCalculus.CautisKamnitzer

end
