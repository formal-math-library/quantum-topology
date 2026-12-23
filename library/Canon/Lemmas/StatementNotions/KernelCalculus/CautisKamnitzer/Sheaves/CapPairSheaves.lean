/-
The composites of the sheaves of two caps or cups.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapFlat
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.StepTransferData
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingInverse
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelComposite

/-!
# The composites of the sheaves of two caps or cups

Two caps, two cups, or a cup followed by a cap through shorter chains, form Tor-independent
correspondences with a determined middle chain, since a cap is flat over the shorter chains.  When
natural maps of coordinates carry the bundle on the middle chains to one of an outer factor, the
convolution of their sheaves is a twist of the two bundles on the outer chains.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_capObject_conv_capObject`
* `KernelCalculus.CautisKamnitzer.nonempty_cupObject_conv_cupObject`
* `KernelCalculus.CautisKamnitzer.nonempty_capObject_conv_cupObject_short`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n ≤ N) (hm : n + 2 ≤ N) (hN : n + 2 + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- An isomorphism up to the twist by zero is one. -/
theorem nonempty_iso_of_derivedTwist_zero {P : Type} [Preorder P] {X : GradedRingDiagram P}
    {K L : DerivedCategory X.Modules} (h : Nonempty ((X.derivedTwist 0).obj K ≅ L)) :
    Nonempty (K ≅ L) :=
  h.map fun e => ((derivedTwistZeroIso X).app K).symm ≪≫ e

/-- **Two caps in succession**, the bundle of the first carried to the longest chains. -/
theorem nonempty_capObject_conv_capObject {Rel : ChainRelation N n N (n + 2 + 2)}
    (p : Fin (n + 1)) (q : Fin (n + 2 + 1)) (hex : IsClosedRelation Rel)
    (hc : ∀ U, HasComponents (X := (chartDiagram hn d w).prod (chartDiagram hN d w))
      (locusIdeal hn hN Rel U))
    (hRel : ∀ (A : Type) [CommRing A] (M : Chain A N n) (K : Chain A N (n + 2 + 2)),
      Rel A M K ↔ ∃ L : Chain A N (n + 2), CapRel p M L ∧ CapRel q L K)
    (l : Fin (n + 2 + 2)) (m : ℤ)
    (f : ∀ (C : Type) [CommRing C], (Fin 2 × Fin N → C) →ₗ[C] (Fin 2 × Fin N → C))
    (hf : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : Fin 2 × Fin N → C),
      g ∘ f C v = f C' (g ∘ v))
    (hw : ∀ (U : ChartSet (n + 2) × ChartSet n × ChartSet (n + 2 + 2))
      (v : Fin 2 × Fin N → ((chartDiagram hm d w).prod
        ((chartDiagram hn d w).prod (chartDiagram hN d w))).ring U) (k : ℤ),
      (∀ i, v i ∈ ((chartDiagram hm d w).prod
        ((chartDiagram hn d w).prod (chartDiagram hN d w))).piece U (k - torusWeight d w i)) →
      ∀ i, f _ v i ∈ ((chartDiagram hm d w).prod
        ((chartDiagram hn d w).prod (chartDiagram hN d w))).piece U (k + m - torusWeight d w i))
    (hmem : ∀ (C : Type) [CommRing C] (L : Chain C N (n + 2)) (K : Chain C N (n + 2 + 2)),
      CapRel q L K → ∀ r ≤ 1, ∀ x ∈ L.member ((p : ℕ) + r), f C x ∈ K.member ((l : ℕ) + r))
    (hunit : ∀ (C : Type) [CommRing C] (L : Chain C N (n + 2)) (K : Chain C N (n + 2 + 2)),
      CapRel q L K → ∀ c e c' e', IsStepBasis L p c e → IsStepBasis K l c' e' →
        IsUnit (c' ⬝ᵥ f C e)) :
    Nonempty ((((chartDiagram hn d w).prod (chartDiagram hN d w)).derivedTwist m).obj
        (kernelComp (capObject hN hm d w q) (capObject hm hn d w p)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (restrictToLocus d w hn hN Rel
        (((lineData hN d w l).pullbackSpan (Map.snd _ _)).tensorSpan
          ((lineData hN d w q.castSucc).pullbackSpan (Map.snd _ _)))).toModule) := by
  refine nonempty_twist_kernelComp_congr hn hm hN d w ((capObject_eq hN hm d w q).trans ?_)
    ((capObject_eq hm hn d w p).trans ?_) (add_zero m).symm
    (nonempty_twist_kernelComp_iso hn hm hN d w
    (Rel₁ := fun _ _ M L => InCapCorrespondence p M L)
    (Rel₂ := fun _ _ L K => InCapCorrespondence q L K) (Rel₃ := Rel)
    ((lineData hm d w p.castSucc).pullbackSpan (Map.snd _ _))
    ((lineData hN d w q.castSucc).pullbackSpan (Map.snd _ _))
    ((lineData hN d w l).pullbackSpan (Map.snd _ _))
    ((lineData hN d w q.castSucc).pullbackSpan (Map.snd _ _)) m 0
    (isClosedRelation_cap p hm) (isClosedRelation_cap q hN) hex
    (fun _ _ _ _ g _ _ h => CapRel.map h hm g) (fun _ _ _ _ g _ _ h => CapRel.map h hN g)
    (fun A _ M L K h h' => (hRel A M K).2 ⟨L, h, h'⟩)
    (fun A _ M L L' K _ h _ h' => CapRel.left_unique h h' hN)
    (fun A _ M K v v' _ hK h => by
      obtain ⟨L, h₁, h₂⟩ := (hRel A M K).1 h
      exact ⟨L, h₁, h₂, h₂.exists_frame_left hN hK⟩)
    (hasComponents_capIdeal hn hm d w p) (hasComponents_capIdeal hm hN d w q) hc
    (fun U => exists_resolution_exactAt_tensorRight_of_flat
      (R := chartOverlap hn U.2.1) (P := chartOverlap hm U.1) (Q := chartOverlap hN U.2.2)
      (locusIdeal hn hm (fun _ _ M L => InCapCorrespondence p M L) (U.2.1, U.1))
      (flat_quotient_capRel (j := (q : ℕ)) (by omega) hN (U.1.2.image (wordFrame hm))
        (fun s hs => by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
          exact ⟨_, rfl⟩)
        (U.2.2.2.image (wordFrame hN)) (isUniversalFor_chartChain hm U.1)
        (isUniversalFor_chartChain hN U.2.2)
        (I := locusIdeal hm hN (fun _ _ L K => InCapCorrespondence q L K) (U.1, U.2.2))
        fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hm) (hb := hN)
          (Rel := fun _ _ L K => InCapCorrespondence q L K) (isClosedRelation_cap q hN)
          (U.1, U.2.2) φ))
    f (fun C _ => LinearMap.id) hf (fun _ _ _ _ _ _ => rfl) hw
    (fun U v k hv i => by rw [add_zero]; exact hv i)
    (fun U => by
      let X := chartDiagram hn d w
      let Y := chartDiagram hm d w
      let Z := chartDiagram hN d w
      intro C θ χ₁ χ₃ V
      obtain ⟨-, h₂⟩ := rel_compositeLocusIdeal_mk hn hm hN d w
        (Rel₁ := fun _ _ M L => InCapCorrespondence p M L)
        (Rel₂ := fun _ _ L K => InCapCorrespondence q L K)
        (isClosedRelation_cap p hm) (isClosedRelation_cap q hN) U
      have hρ : χ₁.comp ((Map.snd X Y).app (U.2.1, U.1)).toRingHom =
          θ.comp ((Map.fst Y (X.prod Z)).app U).toRingHom :=
        congrArg (fun g => θ.comp (AlgHom.toRingHom g))
          (Map.proj₁₂_app_comp_snd (X := X) (Y := Y) (Z := Z) U)
      rw [← hρ] at h₂
      exact transfer_pullback_lineData (k := p.castSucc) (l := l) (f C) (Map.snd X Y) (Map.snd X Z)
        (U₀ := (U.2.1, U.1)) (V₀ := U.2) χ₁ χ₃ (hmem C _ _ h₂) (hunit C _ _ h₂))
    (fun U => by
      let X := chartDiagram hn d w
      let Y := chartDiagram hm d w
      let Z := chartDiagram hN d w
      intro C θ χ₂ χ₃ V
      obtain ⟨h, h', h''⟩ := transfer_lineData_self (d := d) (w := w) q.castSucc
        (σ := χ₂.comp ((Map.snd Y Z).app (U.1, U.2.2)).toRingHom)
        (σ' := χ₃.comp ((Map.snd X Z).app U.2).toRingHom)
        (congrArg (fun g => θ.comp (AlgHom.toRingHom g))
          (Map.proj₂₃_app_comp_snd (X := X) (Y := Y) (Z := Z) U))
      exact Subquotient.transfer_pullback _ _ (Map.snd Y Z) (Map.snd X Z) (U := (U.1, U.2.2))
        (V := U.2) χ₂ χ₃ LinearMap.id h h' h''))
  · exact congr rfl rfl
  · exact congr rfl rfl

/-- **Two cups in succession**, the bundle of the second carried to the longest chains. -/
theorem nonempty_cupObject_conv_cupObject {Rel : ChainRelation N (n + 2 + 2) N n}
    (p : Fin (n + 1)) (q : Fin (n + 2 + 1)) (hex : IsClosedRelation Rel)
    (hc : ∀ U, HasComponents (X := (chartDiagram hN d w).prod (chartDiagram hn d w))
      (locusIdeal hN hn Rel U))
    (hRel : ∀ (A : Type) [CommRing A] (K : Chain A N (n + 2 + 2)) (M : Chain A N n),
      Rel A K M ↔ ∃ L : Chain A N (n + 2), CapRel p M L ∧ CapRel q L K)
    (l : Fin (n + 2 + 2)) (m : ℤ)
    (f : ∀ (C : Type) [CommRing C], (Fin 2 × Fin N → C) →ₗ[C] (Fin 2 × Fin N → C))
    (hf : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : Fin 2 × Fin N → C),
      g ∘ f C v = f C' (g ∘ v))
    (hw : ∀ (U : ChartSet (n + 2) × ChartSet (n + 2 + 2) × ChartSet n)
      (v : Fin 2 × Fin N → ((chartDiagram hm d w).prod
        ((chartDiagram hN d w).prod (chartDiagram hn d w))).ring U) (k : ℤ),
      (∀ i, v i ∈ ((chartDiagram hm d w).prod
        ((chartDiagram hN d w).prod (chartDiagram hn d w))).piece U (k - -torusWeight d w i)) →
      ∀ i, f _ v i ∈ ((chartDiagram hm d w).prod
        ((chartDiagram hN d w).prod (chartDiagram hn d w))).piece U (k + m - -torusWeight d w i))
    (hmem : ∀ (C : Type) [CommRing C] (L : Chain C N (n + 2)) (K : Chain C N (n + 2 + 2)),
      CapRel q L K → ∀ r ≤ 1, ∀ x ∈ annihilatorVectors (L.member ((p : ℕ) + 1 + r)),
        f C x ∈ annihilatorVectors (K.member ((l : ℕ) + r)))
    (hunit : ∀ (C : Type) [CommRing C] (L : Chain C N (n + 2)) (K : Chain C N (n + 2 + 2)),
      CapRel q L K → ∀ c e c' e', IsStepBasis L ((p : ℕ) + 1) c e → IsStepBasis K l c' e' →
        IsUnit (e' ⬝ᵥ f C c)) :
    Nonempty ((((chartDiagram hN d w).prod (chartDiagram hn d w)).derivedTwist m).obj
        (kernelComp (cupObject hm hn d w p) (cupObject hN hm d w q)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (restrictToLocus d w hN hn Rel
        (((dualLineData hN d w q.succ).pullbackSpan (Map.fst _ _)).tensorSpan
          ((dualLineData hN d w l).pullbackSpan (Map.fst _ _)))).toModule) := by
  refine nonempty_twist_kernelComp_congr hN hm hn d w ((cupObject_eq hm hn d w p).trans ?_)
    ((cupObject_eq hN hm d w q).trans ?_) (zero_add m).symm
    (nonempty_twist_kernelComp_iso hN hm hn d w
    (Rel₁ := fun _ _ K L => InCapCorrespondence q L K)
    (Rel₂ := fun _ _ L M => InCapCorrespondence p M L) (Rel₃ := Rel)
    ((dualLineData hN d w q.succ).pullbackSpan (Map.fst _ _))
    ((dualLineData hm d w p.succ).pullbackSpan (Map.fst _ _))
    ((dualLineData hN d w q.succ).pullbackSpan (Map.fst _ _))
    ((dualLineData hN d w l).pullbackSpan (Map.fst _ _)) 0 m
    (isClosedRelation_cup q hN) (isClosedRelation_cup p hm) hex
    (fun _ _ _ _ g _ _ h => CapRel.map h hN g) (fun _ _ _ _ g _ _ h => CapRel.map h hm g)
    (fun A _ K L M h h' => (hRel A K M).2 ⟨L, h', h⟩)
    (fun A _ K L L' M h _ h' _ => CapRel.left_unique h h' hN)
    (fun A _ K M v v' hK _ h => by
      obtain ⟨L, h₁, h₂⟩ := (hRel A K M).1 h
      exact ⟨L, h₂, h₁, h₂.exists_frame_left hN hK⟩)
    (hasComponents_cupIdeal hm hN d w q) (hasComponents_cupIdeal hn hm d w p) hc
    (fun U => exists_resolution_exactAt_tensorRight_of_flat_or
      (R := chartOverlap hN U.2.1) (P := chartOverlap hm U.1) (Q := chartOverlap hn U.2.2)
      (locusIdeal hN hm (fun _ _ K L => InCapCorrespondence q L K) (U.2.1, U.1))
      (locusIdeal hm hn (fun _ _ L M => InCapCorrespondence p M L) (U.1, U.2.2))
      (Or.inl (flat_quotient_cupRel (j := (q : ℕ)) (by omega) hN (U.1.2.image (wordFrame hm))
        (fun s hs => by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
          exact ⟨_, rfl⟩)
        (U.2.1.2.image (wordFrame hN)) (isUniversalFor_chartChain hm U.1)
        (isUniversalFor_chartChain hN U.2.1)
        (I := locusIdeal hN hm (fun _ _ K L => InCapCorrespondence q L K) (U.2.1, U.1))
        fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hN) (hb := hm)
          (Rel := fun _ _ K L => InCapCorrespondence q L K) (isClosedRelation_cup q hN)
          (U.2.1, U.1) φ)))
    (fun C _ => LinearMap.id) f (fun _ _ _ _ _ _ => rfl) hf
    (fun U v k hv i => by rw [add_zero]; exact hv i) hw
    (fun U => by
      let X := chartDiagram hN d w
      let Y := chartDiagram hm d w
      let Z := chartDiagram hn d w
      intro C θ χ₁ χ₃ V
      obtain ⟨h, h', h''⟩ := transfer_dualLineData_self (d := d) (w := w) q.succ
        (σ := χ₁.comp ((Map.fst X Y).app (U.2.1, U.1)).toRingHom)
        (σ' := χ₃.comp ((Map.fst X Z).app U.2).toRingHom)
        (congrArg (fun g => θ.comp (AlgHom.toRingHom g))
          (Map.proj₁₂_app_comp_fst (X := X) (Y := Y) (Z := Z) U))
      exact Subquotient.transfer_pullback _ _ (Map.fst X Y) (Map.fst X Z) (U := (U.2.1, U.1))
        (V := U.2) χ₁ χ₃ LinearMap.id h h' h'')
    (fun U => by
      let X := chartDiagram hN d w
      let Y := chartDiagram hm d w
      let Z := chartDiagram hn d w
      intro C θ χ₂ χ₃ V
      obtain ⟨h₁, -⟩ := rel_compositeLocusIdeal_mk hN hm hn d w
        (Rel₁ := fun _ _ K L => InCapCorrespondence q L K)
        (Rel₂ := fun _ _ L M => InCapCorrespondence p M L)
        (isClosedRelation_cup q hN) (isClosedRelation_cup p hm) U
      have hρ : χ₂.comp ((Map.fst Y Z).app (U.1, U.2.2)).toRingHom =
          θ.comp ((Map.fst Y (X.prod Z)).app U).toRingHom :=
        congrArg (fun g => θ.comp (AlgHom.toRingHom g))
          (Map.proj₂₃_app_comp_fst (X := X) (Y := Y) (Z := Z) U)
      rw [← hρ] at h₁
      exact transfer_pullback_dualLineData (k := p.succ) (l := l) (f C) (Map.fst Y Z) (Map.fst X Z)
        (U₀ := (U.1, U.2.2)) (V₀ := U.2) χ₂ χ₃ (hmem C _ _ h₁) (hunit C _ _ h₁)))
  · exact congr rfl rfl
  · exact congr rfl rfl

/-- **A cup followed by a cap through shorter chains**: both bundles live on the outer factors. -/
theorem nonempty_capObject_conv_cupObject_short {Rel : ChainRelation N (n + 2) N (n + 2)}
    (p q : Fin (n + 1)) (hex : IsClosedRelation Rel)
    (hc : ∀ U, HasComponents (X := (chartDiagram hm d w).prod (chartDiagram hm d w))
      (locusIdeal hm hm Rel U))
    (hRel : ∀ (A : Type) [CommRing A] (M M' : Chain A N (n + 2)),
      Rel A M M' ↔ ∃ L : Chain A N n, CapRel q L M ∧ CapRel p L M') :
    Nonempty (kernelComp (capObject hm hn d w p) (cupObject hm hn d w q) ≅
      (DerivedCategory.singleFunctor _ 0).obj (restrictToLocus d w hm hm Rel
        (((dualLineData hm d w q.succ).pullbackSpan (Map.fst _ _)).tensorSpan
          ((lineData hm d w p.castSucc).pullbackSpan (Map.snd _ _)))).toModule) := by
  refine nonempty_iso_of_derivedTwist_zero (nonempty_twist_kernelComp_congr (m' := 0) hm hn hm d w
    ((capObject_eq hm hn d w p).trans ?_) ((cupObject_eq hm hn d w q).trans ?_) (add_zero 0).symm
    (nonempty_twist_kernelComp_iso hm hn hm d w
    (Rel₁ := fun _ _ M L => InCapCorrespondence q L M)
    (Rel₂ := fun _ _ L M => InCapCorrespondence p L M) (Rel₃ := Rel)
    ((dualLineData hm d w q.succ).pullbackSpan (Map.fst _ _))
    ((lineData hm d w p.castSucc).pullbackSpan (Map.snd _ _))
    ((dualLineData hm d w q.succ).pullbackSpan (Map.fst _ _))
    ((lineData hm d w p.castSucc).pullbackSpan (Map.snd _ _)) 0 0
    (isClosedRelation_cup q hm) (isClosedRelation_cap p hm) hex
    (fun _ _ _ _ g _ _ h => CapRel.map h hm g) (fun _ _ _ _ g _ _ h => CapRel.map h hm g)
    (fun A _ M L M' h h' => (hRel A M M').2 ⟨L, h, h'⟩)
    (fun A _ M L L' M' h _ h' _ => CapRel.left_unique h h' hm)
    (fun A _ M M' v v' hM _ h => by
      obtain ⟨L, h₁, h₂⟩ := (hRel A M M').1 h
      exact ⟨L, h₁, h₂, h₁.exists_frame_left hm hM⟩)
    (hasComponents_cupIdeal hn hm d w q) (hasComponents_capIdeal hn hm d w p) hc
    (fun U => exists_resolution_exactAt_tensorRight_of_flat
      (R := chartOverlap hm U.2.1) (P := chartOverlap hn U.1) (Q := chartOverlap hm U.2.2)
      (locusIdeal hm hn (fun _ _ M L => InCapCorrespondence q L M) (U.2.1, U.1))
      (flat_quotient_capRel (j := (p : ℕ)) (by omega) hm (U.1.2.image (wordFrame hn))
        (fun s hs => by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
          exact ⟨_, rfl⟩)
        (U.2.2.2.image (wordFrame hm)) (isUniversalFor_chartChain hn U.1)
        (isUniversalFor_chartChain hm U.2.2)
        (I := locusIdeal hn hm (fun _ _ L M => InCapCorrespondence p L M) (U.1, U.2.2))
        fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hn) (hb := hm)
          (Rel := fun _ _ L M => InCapCorrespondence p L M) (isClosedRelation_cap p hm)
          (U.1, U.2.2) φ))
    (fun C _ => LinearMap.id) (fun C _ => LinearMap.id) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun U v k hv i => by rw [add_zero]; exact hv i)
    (fun U v k hv i => by rw [add_zero]; exact hv i)
    (fun U => by
      let X := chartDiagram hm d w
      let Y := chartDiagram hn d w
      intro C θ χ₁ χ₃ V
      obtain ⟨h, h', h''⟩ := transfer_dualLineData_self (d := d) (w := w) q.succ
        (σ := χ₁.comp ((Map.fst X Y).app (U.2.1, U.1)).toRingHom)
        (σ' := χ₃.comp ((Map.fst X X).app U.2).toRingHom)
        (congrArg (fun g => θ.comp (AlgHom.toRingHom g))
          (Map.proj₁₂_app_comp_fst (X := X) (Y := Y) (Z := X) U))
      exact Subquotient.transfer_pullback _ _ (Map.fst X Y) (Map.fst X X) (U := (U.2.1, U.1))
        (V := U.2) χ₁ χ₃ LinearMap.id h h' h'')
    (fun U => by
      let X := chartDiagram hm d w
      let Y := chartDiagram hn d w
      intro C θ χ₂ χ₃ V
      obtain ⟨h, h', h''⟩ := transfer_lineData_self (d := d) (w := w) p.castSucc
        (σ := χ₂.comp ((Map.snd Y X).app (U.1, U.2.2)).toRingHom)
        (σ' := χ₃.comp ((Map.snd X X).app U.2).toRingHom)
        (congrArg (fun g => θ.comp (AlgHom.toRingHom g))
          (Map.proj₂₃_app_comp_snd (X := X) (Y := Y) (Z := X) U))
      exact Subquotient.transfer_pullback _ _ (Map.snd Y X) (Map.snd X X) (U := (U.1, U.2.2))
        (V := U.2) χ₂ χ₃ LinearMap.id h h' h'')))
  · exact congr rfl rfl
  · exact congr rfl rfl

end KernelCalculus.CautisKamnitzer

end
