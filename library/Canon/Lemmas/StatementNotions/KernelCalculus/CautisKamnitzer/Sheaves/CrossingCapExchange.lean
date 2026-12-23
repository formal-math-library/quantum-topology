/-
The kernel of a crossing moved past that of a distant cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CrossCapTor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingCapLoci
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.StepTransferData
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientSwap
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingConjugation
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelComposite

/-!
# The kernel of a crossing moved past that of a distant cap

The sheaf of a cap and `O_Z` at a distant place are Tor-independent in either order: with the
shorter chains in the middle the cap is flat over them, with the longer ones the equation of the
cap is regular on the crossing.  The middle chain is determined, the outer loci agree and the
crossing changes neither end of the step of the cap's line bundle.  So the two convolutions are
the same sheaf.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_iso_of_twist_zero`
* `KernelCalculus.CautisKamnitzer.nonempty_crossingObject_exchange_capObject`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix

open scoped TensorProduct

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

open _root_.AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {C : Type} [CommRing C]

/-- **The structure sheaves correspond at every point.** -/
theorem transfer_unit {U : P} {V : Q} (χ : X.ring U →+* C) (χ' : Y.ring V →+* C) :
    (∀ x ∈ (unit X).num U, (LinearMap.id (R := C) (M := PUnit.{1} → C)) (χ ∘ x) ∈
        Submodule.span C ((χ' ∘ ·) '' ((unit Y).num V : Set _))) ∧
      (∀ x ∈ (unit X).den U, (LinearMap.id (R := C) (M := PUnit.{1} → C)) (χ ∘ x) ∈
        Submodule.span C ((χ' ∘ ·) '' ((unit Y).den V : Set _))) ∧
      ∃ g φ η g' φ' η', (unit X).IsTrivialisedBy U g φ η ∧ (unit Y).IsTrivialisedBy V g' φ' η' ∧
        IsUnit ((χ' ∘ φ') ⬝ᵥ (LinearMap.id (R := C) (M := PUnit.{1} → C)) (χ ∘ g)) := by
  refine ⟨fun x _ => ?_, fun x hx => ?_, _, _, _, _, _, _, isTrivialisedBy_unit U,
    isTrivialisedBy_unit V, ?_⟩
  · rw [LinearMap.id_apply, show χ ∘ x = χ (x PUnit.unit) • (χ' ∘ fun _ => (1 : Y.ring V)) from
      funext fun _ => by simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.mem_top, rfl⟩)
  · rw [(Submodule.mem_bot _).1 hx, show χ ∘ (0 : PUnit.{1} → X.ring U) = 0 from
      funext fun _ => map_zero χ, map_zero]
    exact zero_mem _
  · simp [dotProduct]

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Chain

variable {N : ℕ}

/-- An isomorphism up to the twist `{0 + 0}` is one. -/
theorem nonempty_iso_of_twist_zero {P : Type} [Preorder P] {X : GradedRingDiagram P}
    {K L : DerivedCategory X.Modules} (h : Nonempty ((X.derivedTwist (0 + 0)).obj K ≅ L)) :
    Nonempty (K ≅ L) := by
  rw [add_zero] at h
  exact ⟨((derivedTwistZeroIso X).app K).symm ≪≫ h.some⟩

/-- Two objects which are isomorphic sheaves in degree zero are isomorphic. -/
theorem nonempty_iso_of_single {P : Type} [Preorder P] {X : GradedRingDiagram P} {M M' : X.Modules}
    {K L : DerivedCategory X.Modules} (k : K ≅ (DerivedCategory.singleFunctor _ 0).obj M)
    (l : L ≅ (DerivedCategory.singleFunctor _ 0).obj M') (h : Nonempty (M ≅ M')) :
    Nonempty (K ≅ L) :=
  h.map fun e => k ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e ≪≫ l.symm

/-- The kernel `O_Z` in degree zero, written out. -/
theorem crossingObject_eq {n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1)) :
    crossingObject hn d w i = (DerivedCategory.singleFunctor
      ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules 0).obj (crossingSheaf d w hn i) :=
  inDegreeZero_eq hn d w (crossingSheaf d w hn i)

section Transfer

variable {m : ℕ} {hm : m + 2 ≤ N} {d : ℤ} {w : Fin 2 → ℤ} {P Q : Type} [Preorder P] [Preorder Q]
  {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} (F : Map X (chartDiagram hm d w))
  (G : Map Y (chartDiagram hm d w)) {C : Type} [CommRing C] {U : P} {V : Q} (χ : X.ring U →+* C)
  (χ' : Y.ring V →+* C) (k : Fin (m + 2))
  (h : ∀ r ≤ 1, ((chartChain hm (G.base V)).map (χ'.comp (G.app V).toRingHom)).member (k + r) =
    ((chartChain hm (F.base U)).map (χ.comp (F.app U).toRingHom)).member (k + r))

include h

/-- **Where the two ends of a step agree, the line bundle is kept.** -/
theorem transfer_lineData_of_member_eq :
    (∀ x ∈ ((lineData hm d w k).pullbackSpan F).num U, LinearMap.id (R := C) (χ ∘ x) ∈
        Submodule.span C ((χ' ∘ ·) '' (((lineData hm d w k).pullbackSpan G).num V : Set _))) ∧
      (∀ x ∈ ((lineData hm d w k).pullbackSpan F).den U, LinearMap.id (R := C) (χ ∘ x) ∈
        Submodule.span C ((χ' ∘ ·) '' (((lineData hm d w k).pullbackSpan G).den V : Set _))) ∧
      ∃ g φ η g' φ' η', ((lineData hm d w k).pullbackSpan F).IsTrivialisedBy U g φ η ∧
        ((lineData hm d w k).pullbackSpan G).IsTrivialisedBy V g' φ' η' ∧
          IsUnit ((χ' ∘ φ') ⬝ᵥ LinearMap.id (R := C) (χ ∘ g)) := by
  obtain ⟨h₁, h₂, h₃⟩ := transfer_lineData (hm := hm) (hn := hm) (d := d) (w := w)
    (χ.comp (F.app U).toRingHom) (χ'.comp (G.app V).toRingHom) (k := k) (l := k) LinearMap.id
    (fun r hr x hx => (h r hr).symm ▸ hx) fun c e c' e' hb hb' => (isUnit_of_member_eq h hb hb').1
  exact Subquotient.transfer_pullback _ _ F G χ χ' LinearMap.id h₁ h₂ h₃

/-- **Where the two ends of a step agree, the dual bundle is kept.** -/
theorem transfer_dualLineData_of_member_eq :
    (∀ x ∈ ((dualLineData hm d w k).pullbackSpan F).num U, LinearMap.id (R := C) (χ ∘ x) ∈
        Submodule.span C ((χ' ∘ ·) '' (((dualLineData hm d w k).pullbackSpan G).num V : Set _))) ∧
      (∀ x ∈ ((dualLineData hm d w k).pullbackSpan F).den U, LinearMap.id (R := C) (χ ∘ x) ∈
        Submodule.span C ((χ' ∘ ·) '' (((dualLineData hm d w k).pullbackSpan G).den V : Set _))) ∧
      ∃ g φ η g' φ' η', ((dualLineData hm d w k).pullbackSpan F).IsTrivialisedBy U g φ η ∧
        ((dualLineData hm d w k).pullbackSpan G).IsTrivialisedBy V g' φ' η' ∧
          IsUnit ((χ' ∘ φ') ⬝ᵥ LinearMap.id (R := C) (χ ∘ g)) := by
  obtain ⟨h₁, h₂, h₃⟩ := transfer_dualLineData (hm := hm) (hn := hm) (d := d) (w := w)
    (χ.comp (F.app U).toRingHom) (χ'.comp (G.app V).toRingHom) (k := k) (l := k) LinearMap.id
    (fun r hr x hx => (h r hr).symm ▸ hx) fun c e c' e' hb hb' => (isUnit_of_member_eq h hb hb').2
  exact Subquotient.transfer_pullback _ _ F G χ χ' LinearMap.id h₁ h₂ h₃

end Transfer

variable {n : ℕ} (hn : n + 2 ≤ N) (hN : n + 2 + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
  (a : Fin (n + 1)) (a' b : Fin (n + 2 + 1)) (hab : IsShiftedPlace a a' b)

/-- The line bundle of the cap on the second factor. -/
@[reducible] def capLine {m : ℕ} (hm : m ≤ N) :
    ((chartDiagram hm d w).prod (chartDiagram hN d w)).Subquotient (Fin 2 × Fin N) :=
  (lineData hN d w b.castSucc).pullbackSpan (Map.snd _ _)

include hab in
/-- **The cap after the crossing**, with the shorter chains in the middle. -/
theorem nonempty_capObject_conv_crossingObject :
    Nonempty (kernelComp (capObject hN hn d w b) (crossingObject hn d w a) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (restrictToLocus d w hn hN (crossCapRelation N (n + 2) a b)
          ((Subquotient.unit _).tensorSpan (capLine hN d w b hn))).toModule) := by
  refine nonempty_iso_of_twist_zero (nonempty_twist_kernelComp_congr hn hn hN d w
    ((capObject_eq hN hn d w b).trans ?_) ((crossingObject_eq hn d w a).trans ?_) rfl
    (nonempty_twist_kernelComp_iso hn hn hN d w
    (Subquotient.unit _) (capLine hN d w b hn) (Subquotient.unit _) (capLine hN d w b hn) 0 0
    (isClosedRelation_cross a) (isClosedRelation_cap b hN)
    (isClosedRelation_crossCapRelation (by omega) (by omega) hab hN)
    (fun _ _ _ _ f _ _ h => CrossRel.map h f) (fun _ _ _ _ f _ _ h => CapRel.map h hN f)
    (fun R _ M K L h h' => ⟨K, h, h'⟩) (fun R _ M K K' L _ h _ h' => h.left_unique h' hN)
    (fun R _ M L v v' _ hL h => ?_) (hasComponents_crossIdeal d w hn a)
    (hasComponents_capIdeal hn hN d w b) (hasComponents_crossCapIdeal hN d w hn)
    (fun U => ?_) (fun _ _ => LinearMap.id) (fun _ _ => LinearMap.id)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun U x k hx j => by rw [add_zero]; exact hx j)
    (fun U x k hx j => by rw [add_zero]; exact hx j)
    (fun U => Subquotient.transfer_unit _ _) fun U => ?_))
  · exact congr rfl rfl
  · exact congr rfl rfl
  · obtain ⟨M', h₁, h₂⟩ := h
    exact ⟨M', h₁, h₂, h₂.exists_frame_left hN hL⟩
  · obtain ⟨v, hv⟩ := U.1.2
    obtain ⟨v', hv'⟩ := U.2.2.2
    exact exists_resolution_exactAt_tensorRight_of_flat
      (R := chartOverlap hn U.2.1) (P := chartOverlap hn U.1) (Q := chartOverlap hN U.2.2)
      (locusIdeal hn hn (fun _ _ L L' => InCrossingLocus a L L') (U.2.1, U.1))
      (flat_quotient_capRel (j := (b : ℕ)) (by omega) hN ⟨_, Finset.mem_image_of_mem _ hv⟩
        (fun s hs => by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
          exact ⟨_, rfl⟩)
        ⟨_, Finset.mem_image_of_mem _ hv'⟩ (isUniversalFor_chartChain hn U.1)
        (isUniversalFor_chartChain hN U.2.2)
        fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hn) (hb := hN)
          (Rel := fun _ _ M L => InCapCorrespondence b M L) (isClosedRelation_cap b hN)
          (U.1, U.2.2) φ)
  · intro C θ χ₂ χ₃ V
    refine transfer_lineData_of_member_eq (Map.snd _ _) (Map.snd _ _) χ₂ χ₃ _ fun r _ => ?_
    refine congrArg (fun f => ((chartChain hN U.2.2).map f).member ((b.castSucc : ℕ) + r))
      (RingHom.ext fun x => ?_)
    exact (congrArg θ (DFunLike.congr_fun (Map.proj₂₃_app_comp_snd (X := chartDiagram hn d w)
      (Y := chartDiagram hn d w) (Z := chartDiagram hN d w) U) x)).symm

include hab in
/-- **The crossing after the cap**, with the longer chains in the middle. -/
theorem nonempty_crossingObject_conv_capObject_of_distant :
    Nonempty (kernelComp (crossingObject hN d w a') (capObject hN hn d w b) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (restrictToLocus d w hn hN (crossCapRelation N (n + 2) a b)
          ((capLine hN d w b hn).tensorSpan (Subquotient.unit _))).toModule) := by
  have hba : (b : ℕ) ≠ a' ∧ (b : ℕ) ≠ a' + 1 := by
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := hab <;> omega
  refine nonempty_iso_of_twist_zero (nonempty_twist_kernelComp_congr hn hN hN d w
    ((crossingObject_eq hN d w a').trans ?_) ((capObject_eq hN hn d w b).trans ?_) rfl
    (nonempty_twist_kernelComp_iso hn hN hN d w
    (capLine hN d w b hn) (Subquotient.unit _) (capLine hN d w b hn) (Subquotient.unit _) 0 0
    (isClosedRelation_cap b hN) (isClosedRelation_cross a')
    (isClosedRelation_crossCapRelation (by omega) (by omega) hab hN)
    (fun _ _ _ _ f _ _ h => CapRel.map h hN f) (fun _ _ _ _ f _ _ h => CrossRel.map h f)
    (fun R _ M K L h h' => (crossCapRelation_iff (by omega) (by omega) hab hN).2 ⟨K, h, h'⟩)
    (fun R _ M K K' L h h₂ h' h₂' => h.right_unique h' <| by
      rw [h₂ (b + 1) (by omega) (by omega), h₂' (b + 1) (by omega) (by omega)])
    (fun R _ M L v v' hM hL h => ?_) (hasComponents_capIdeal hn hN d w b)
    (hasComponents_crossIdeal d w hN a') (hasComponents_crossCapIdeal hN d w hn)
    (fun U => ?_) (fun _ _ => LinearMap.id) (fun _ _ => LinearMap.id)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun U x k hx j => by rw [add_zero]; exact hx j)
    (fun U x k hx j => by rw [add_zero]; exact hx j)
    (fun U => ?_) fun U => Subquotient.transfer_unit _ _))
  · exact congr rfl rfl
  · exact congr rfl rfl
  · obtain ⟨L', h₁, h₂⟩ := (crossCapRelation_iff (by omega) (by omega) hab hN).1 h
    exact ⟨L', h₁, h₂, h₁.exists_frame_right (by omega) hN hM
      ⟨_, h₂ (b + 1) (by omega) (by omega) ▸ hL.isFramed_member (by omega)⟩⟩
  · obtain ⟨v, hv⟩ := U.1.2
    obtain ⟨v', hv'⟩ := U.2.2.2
    exact exists_resolution_capCross (R := chartOverlap hn U.2.1) (P := chartOverlap hN U.1)
      (Q := chartOverlap hN U.2.2) (j := (b : ℕ)) (c := (a' : ℕ)) (by omega) (by omega) hba.1 hN
      (isUniversalFor_chartChain hn U.2.1) (isUniversalFor_chartChain hN U.1)
      (isUniversalFor_chartChain hN U.2.2) (Finset.mem_image_of_mem (wordFrame hN) hv)
      ⟨_, Finset.mem_image_of_mem _ hv'⟩
      (I₁ := locusIdeal hn hN (fun _ _ M L => InCapCorrespondence b M L) (U.2.1, U.1))
      (fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hn) (hb := hN)
        (Rel := fun _ _ M L => InCapCorrespondence b M L) (isClosedRelation_cap b hN)
        (U.2.1, U.1) φ)
      (I₂ := locusIdeal hN hN (fun _ _ L L' => InCrossingLocus a' L L') (U.1, U.2.2))
      fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hN) (hb := hN)
        (Rel := fun _ _ L L' => InCrossingLocus a' L L') (isClosedRelation_cross a')
        (U.1, U.2.2) φ
  · intro C θ χ₁ χ₃ V
    refine transfer_lineData_of_member_eq (Map.snd _ _) (Map.snd _ _) χ₁ χ₃ _ fun r hr => ?_
    have h := (rel_compositeLocusIdeal_mk (d := d) (w := w) hn hN hN (isClosedRelation_cap b hN)
      (isClosedRelation_cross a') U).2 ((b : ℕ) + r) (by omega) (by omega)
    refine Eq.trans ?_ (h.symm.trans ?_)
    · rfl
    · exact congrArg (fun f => ((chartChain hN U.1).map f).member _)
        (congrArg (fun g : _ →ₐ[ℂ] _ => θ.comp g.toRingHom)
          (Map.proj₁₂_app_comp_snd (X := chartDiagram hn d w) (Y := chartDiagram hN d w)
            (Z := chartDiagram hN d w) U)).symm

include hab in
/-- **A crossing moved past a distant cap**, for `O_Z`. -/
theorem nonempty_crossingObject_exchange_capObject :
    Nonempty (kernelComp (crossingObject hN d w a') (capObject hN hn d w b) ≅
      kernelComp (capObject hN hn d w b) (crossingObject hn d w a)) := by
  obtain ⟨e₁⟩ := nonempty_capObject_conv_crossingObject hn hN d w a a' b hab
  obtain ⟨e₂⟩ := nonempty_crossingObject_conv_capObject_of_distant hn hN d w a a' b hab
  exact nonempty_iso_of_single e₂ e₁ (Subquotient.nonempty_tensor_swap_iso _ _ _ _ fun _ => rfl)

end KernelCalculus.CautisKamnitzer

end
