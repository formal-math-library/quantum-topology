import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison
import Canon.Lemmas.StableHomotopy.SignLoopAdditive

/-!
# The second map of the stabilization sequence without its action

Without its action `Σⁿ MTH_n^β` is the Thom spectrum of the kernel of the sign in `Ĥ_n`, so it is
`Σⁿ MTH_n` up to weak equivalence. The second map `Σⁿ MTH_n^β → MTH ∧ S^{1-σ}` of the sequence
(8.1) of Freed–Hopkins is then the inclusion `Σⁿ MTH_n → MTH`.

## Main statements

* `Supplements.map_kernelSheet_comp_toStableSpan`: on the Thom spectrum of the kernel of the sign.
* `Supplements.exists_iso_comp_toStableSpan`: on `Σⁿ MTH_n`.
-/

open Matrix CategoryTheory StiefelThom SymmetryType SymmetryType.Stabilization

noncomputable section

namespace Supplements

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The maps of the tower to its colimit are compatible. -/
theorem stage_comp_stabilization (k : ℕ) :
    T.suspensionMap k ≫ T.stabilization (k + 1) = T.stabilization k :=
  SequentialSpectrum.hom_ext fun q x =>
    show Quot.mk (T.StageRel q) ⟨k + 1, SequentialSpectrum.Hom.app (T.suspensionMap k) q x⟩ =
      Quot.mk (T.StageRel q) ⟨k, x⟩ from
        (Quot.sound (show T.StageRel q ⟨k, x⟩ ⟨k + 1, _⟩ from rfl)).symm

/-- The maps to `MTH` from the Thom spectra of the kernels of the sign are compatible. -/
theorem kernelStab_comp_kernelToStable (k : ℕ) :
    T.kernelStab k ≫ T.kernelToStable (k + 1) = T.kernelToStable k := by
  rw [kernelToStable, kernelToStable, ← stage_comp_stabilization T (k + 3)]
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
  refine congrArg (· ≫ T.stabilization (k + 3 + 1)) ?_
  exact spectrumExtend_stab (n := m + 1 + k) (N := m + 1 + (k + 3)) (by omega)
    (T.coe_ρ_kernelToGroup k) (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun ((T.continuous_extendedFst k).comp continuous_subtype_val))
    (T.coe_ρ_kernelToGroup (k + 1)) (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun ((T.continuous_extendedFst (k + 1)).comp continuous_subtype_val))
    (fun _ => rfl) (fun γ => congrArg Subtype.val (T.ρ_incl (k + 3) γ))
    (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.kernelIncl k).continuous_toFun)
    (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.continuous_incl (k + 3))) fun _ => rfl

/-- A zigzag `b`, `i⁻¹`, `p`, `s⁻¹` after a map `a` is the map `c` if `a ≫ b = e ≫ i` and
`e ≫ p = c ≫ s`. -/
theorem comp_zigzag_eq {C : Type*} [Category C] {K A B B' D E : C} {a : K ⟶ A} {b : A ⟶ B}
    (i : B' ≅ B) {p : B' ⟶ D} (s : E ≅ D) {e : K ⟶ B'} {c : K ⟶ E} (h₁ : a ≫ b = e ≫ i.hom)
    (h₂ : e ≫ p = c ≫ s.hom) : a ≫ b ≫ i.inv ≫ p ≫ s.inv = c := by
  rw [reassoc_of% h₁, Iso.hom_inv_id_assoc, reassoc_of% h₂, Iso.hom_inv_id, Category.comp_id]

/-- A zigzag of equivariant maps after a map `a`, without the action, is the map `c` if `a ≫ b =
e ≫ i` and `e ≫ p = c ≫ s` up to homotopy. -/
theorem comp_hoForget_map_eq {A B C D E : GSpectrum.{0} ℤˣ} {K : SequentialSpectrum.{0}}
    {a : K ⟶ A.toSequentialSpectrum} {b : A ⟶ B} {i : C ⟶ B} {p : C ⟶ D} {s : E ⟶ D}
    (hi : GSpectrum.borelWeakEquivalences ℤˣ i) (hs : GSpectrum.borelWeakEquivalences ℤˣ s)
    (e : SequentialSpectrum.toHomotopyCategory.obj K ⟶
      SequentialSpectrum.toHomotopyCategory.obj C.toSequentialSpectrum)
    {c : K ⟶ E.toSequentialSpectrum}
    (h₁ : SequentialSpectrum.toHomotopyCategory.map (a ≫ b.hom) =
      e ≫ SequentialSpectrum.toHomotopyCategory.map i.hom)
    (h₂ : e ≫ SequentialSpectrum.toHomotopyCategory.map p.hom =
      SequentialSpectrum.toHomotopyCategory.map (c ≫ s.hom)) :
    SequentialSpectrum.toHomotopyCategory.map a ≫ GSpectrum.hoForget.map
        ((GSpectrum.toBorelHomotopyCategory ℤˣ).map b ≫ (Localization.Construction.wIso i hi).inv ≫
          (GSpectrum.toBorelHomotopyCategory ℤˣ).map p ≫
            (Localization.Construction.wIso s hs).inv) =
      SequentialSpectrum.toHomotopyCategory.map c := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact comp_zigzag_eq (GSpectrum.hoForget.mapIso (Localization.Construction.wIso i hi))
    (GSpectrum.hoForget.mapIso (Localization.Construction.wIso s hs))
    ((SequentialSpectrum.toHomotopyCategory.map_comp a b.hom).symm.trans h₁)
    (h₂.trans (SequentialSpectrum.toHomotopyCategory.map_comp c s.hom))

variable {T} in
/-- In the homotopy category the stabilization of the Thom spectra of the kernels of the sign is
the turned one followed by the inclusion of the stabiliser of the auxiliary direction. -/
theorem map_turnedHom_comp_lowerToKernel {k : ℕ} {h : T.signKernel (k + 1)}
    (hh : (T.signKernelRep (k + 1) h).1 * embedMatrix Fin.succ =
      embedMatrix (Fin.castLE (by omega : m + (k + 1) ≤ m + 1 + (k + 1)) ∘ turnedCoord k))
    (hj : Joined (T.signKernelRep (k + 1) h) 1) :
    SequentialSpectrum.toHomotopyCategory.map (turnedHom hh ≫ T.lowerToKernel (k + 1)) =
      SequentialSpectrum.toHomotopyCategory.map (T.kernelStab k) := by
  have := T.isTopologicalGroup (k + 1 + 3)
  refine (congrArg SequentialSpectrum.toHomotopyCategory.map
    (turnedHom_comp_lowerToKernel hh)).trans ((Functor.map_comp _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) ((map_spectrumConjugate_eq (T.signKernelRep (k + 1)).toMonoidHom h hj
    true).trans (CategoryTheory.Functor.map_id _ _))).trans (Category.comp_id _)

/-- If `st` is `τ ≫ l` up to homotopy, a composite that factors through `st` is one that factors
through `τ ≫ l`. -/
theorem map_comp_eq_of_factor {C D : Type*} [Category C] [Category D] (Q : C ⥤ D)
    {K A B M Z Y : C} {τ : K ⟶ M} {l : M ⟶ Z} {st : K ⟶ Z} (hτ : Q.map (τ ≫ l) = Q.map st)
    (t : Z ⟶ Y) {a : K ⟶ A} {b : A ⟶ Y} {e : K ⟶ B} {i : B ⟶ Y} (h₁ : a ≫ b = st ≫ t)
    (h₂ : e ≫ i = τ ≫ l ≫ t) : Q.map (a ≫ b) = Q.map e ≫ Q.map i := by
  rw [h₁, Q.map_comp, ← hτ, ← Q.map_comp, ← Q.map_comp, h₂, Category.assoc]

/-- `MTH^γ → Ω^σ (MTH[1])` is, without the action, the map of loops of `MTH ∧ S¹ → MTH[1]`. -/
theorem stableTwistToShift_hom :
    (ReflectionLift.stableTwistToShift T).hom =
      SequentialSpectrum.loopMap T.madsenTillmannShift :=
  SequentialSpectrum.hom_ext fun _ _ => rfl

/-- The first stage of the bulk, read in the second. -/
theorem kernelSheet_comp_bulk :
    T.kernelSheet 0 ≫ T.reflectionLift.stageToStableSpan.bulk.hom =
      T.kernelStab 0 ≫ T.kernelSheet 1 ≫ (GSpectrum.colimitIncl
        (fun k => (T.reflectionLift.span k).bulk) (fun k => (T.reflectionLift.spanMap k).bulk)
          1).hom := by
  refine Eq.trans (congrArg (T.kernelSheet 0 ≫ ·) (congrArg GSpectrum.Hom.hom
    (GSpectrum.colimitIncl_comp (fun k => (T.reflectionLift.span k).bulk)
      (fun k => (T.reflectionLift.spanMap k).bulk) 0).symm)) ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ (GSpectrum.colimitIncl (fun k => (T.reflectionLift.span k).bulk)
    (fun k => (T.reflectionLift.spanMap k).bulk) 1).hom)
      (T.kernelSheet_comp_equivariantSuspensionMap 0)

variable {T} in
/-- The first stage of the middle, read in the bulk of the stable span. -/
theorem sheet_comp_incl (L : T.ReflectionLift) (k : ℕ) {K : SequentialSpectrum.{0}}
    (τ : K ⟶ T.lowerSpectrum k) :
    (τ ≫ L.sheet k ≫ (GSpectrum.colimitIncl (fun k => (L.span k).boundary)
        (fun k => (L.spanMap k).boundary) k).hom) ≫ L.stableSpan.incl.hom =
      τ ≫ T.lowerToKernel k ≫ T.kernelSheet k ≫ (GSpectrum.colimitIncl
        (fun k => (L.span k).bulk) (fun k => (L.spanMap k).bulk) k).hom := by
  refine (Category.assoc _ _ _).trans (congrArg (τ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ (GSpectrum.colimitIncl (fun k => (L.span k).bulk)
    (fun k => (L.spanMap k).bulk) k).hom) (L.sheet_comp_splitToBulk k)).trans
      (Category.assoc _ _ _))
  exact (Category.assoc _ _ _).symm

variable {T} in
/-- The first stage of the middle, read in the positive part of the stable span. -/
theorem sheet_comp_proj (L : T.ReflectionLift) (k : ℕ) {K : SequentialSpectrum.{0}}
    (τ : K ⟶ T.lowerSpectrum k) :
    (τ ≫ L.sheet k ≫ (GSpectrum.colimitIncl (fun k => (L.span k).boundary)
        (fun k => (L.spanMap k).boundary) k).hom) ≫ L.stableSpan.proj.hom =
      τ ≫ T.lowerToKernel k ≫ T.kernelToStable k ≫ T.madsenTillmann.loopUnit ≫
        SequentialSpectrum.loopMap T.madsenTillmannShift := by
  refine (Category.assoc _ _ _).trans (congrArg (τ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((L.sheet_stableSpan_proj k).trans ?_)
  rw [← T.lowerToKernel_kernelToStable, Category.assoc]

/-- **The second map** of the stabilization sequence on the Thom spectrum of the kernel of the sign,
without the action: the map to `MTH` followed by the unit `X → Ω(X ∧ S¹)`. -/
theorem map_kernelSheet_comp_toStableSpan :
    SequentialSpectrum.toHomotopyCategory.map (T.kernelSheet 0) ≫
        GSpectrum.hoForget.map (ReflectionLift.toStableSpan T).1.2 =
      SequentialSpectrum.toHomotopyCategory.map
        (T.kernelToStable 0 ≫ T.madsenTillmann.loopUnit) := by
  obtain ⟨h, hj, hh⟩ := T.exists_turn 0
  have hτ := map_turnedHom_comp_lowerToKernel hh hj
  refine comp_hoForget_map_eq (a := T.kernelSheet 0)
    T.reflectionLift.borelWeakEquivalences_stableSpan_incl
    (ReflectionLift.borelWeakEquivalences_stableTwistToShift (T := T)) _
    (map_comp_eq_of_factor _ hτ _ (kernelSheet_comp_bulk T)
      (sheet_comp_incl T.reflectionLift 1 (turnedHom hh)))
    (map_comp_eq_of_factor _ hτ _ ?_ (sheet_comp_proj T.reflectionLift 1 (turnedHom hh))).symm
  refine (congrArg (fun f => (T.kernelToStable 0 ≫ T.madsenTillmann.loopUnit) ≫ f)
    (stableTwistToShift_hom T)).trans ?_
  refine (congrArg (fun f => (f ≫ T.madsenTillmann.loopUnit) ≫
    SequentialSpectrum.loopMap T.madsenTillmannShift)
      (kernelStab_comp_kernelToStable T 0).symm).trans ?_
  exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- The transpose of an orthogonal matrix carries the coordinates back. -/
theorem transpose_mul_embedMatrix {n N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : Rᵀ * R = 1)
    {σ τ : Fin n → Fin N} (h : R * embedMatrix σ = embedMatrix τ) :
    Rᵀ * embedMatrix τ = embedMatrix σ := by
  rw [← h, ← Matrix.mul_assoc, hR, Matrix.one_mul]

section Turn

variable {T} {k : ℕ} {h : T.signKernel (k + 1)}
  (hh : (T.signKernelRep (k + 1) h).1 * embedMatrix Fin.succ =
    embedMatrix (Fin.castLE (by omega : m + (k + 1) ≤ m + 1 + (k + 1)) ∘ turnedCoord k))
include hh

/-- The turned stabilization is an isomorphism onto the stabiliser of the auxiliary direction. -/
theorem bijective_turnedIncl : Function.Bijective (turnedIncl hh) := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · have e' := congrArg Subtype.val hab
    have e : h * T.kernelIncl k a * h⁻¹ = h * T.kernelIncl k b * h⁻¹ := Subtype.ext e'
    exact Subtype.ext (T.extendedIncl_injective k
      (congrArg Subtype.val (mul_left_cancel (mul_right_cancel e))))
  · let R := (T.signKernelRep (k + 1) h).1
    let σ : Fin (m + 1 + k) → Fin (m + 1 + (k + 1)) :=
      Fin.castLE (by omega : m + (k + 1) ≤ m + 1 + (k + 1)) ∘ turnedCoord k
    have hσ : Function.Injective σ := (Fin.castLE_injective _).comp (turnedCoord k).injective
    let x' : T.signKernel (k + 1) := ⟨x.1, x.2.1⟩
    let y := h⁻¹ * x' * h
    have hRR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' _ ℝ).1 (T.signKernelRep (k + 1) h).2
    have hX : (T.signKernelRep (k + 1) x').1 = placeMatrix σ
        (Matrix.of fun i j => (T.signKernelRep (k + 1) x').1 (σ i) (σ j)) := by
      refine eq_placeMatrix hσ _ (fun _ _ => rfl) fun a b hab => x.2.2 a b ?_
      refine hab.imp (fun ha => not_lt.1 fun hlt => ha ?_) fun ha => not_lt.1 fun hlt => ha ?_
      all_goals exact ⟨(turnedCoord k).symm ⟨_, hlt⟩, Fin.ext (by simp [σ])⟩
    have hy : (T.signKernelRep (k + 1) y).1 = placeMatrix Fin.succ
        (Matrix.of fun i j => (T.signKernelRep (k + 1) x').1 (σ i) (σ j)) := by
      refine Eq.trans ?_ (mul_placeMatrix_mul (R := Rᵀ) (σ := σ) (τ := Fin.succ)
        (by rw [transpose_transpose]; exact hRR) (transpose_mul_embedMatrix hRR hh) _)
      rw [← hX, transpose_transpose]
      show (T.signKernelRep (k + 1) (h⁻¹ * x' * h)).1 = _
      rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul]
      rfl
    obtain ⟨z, hz⟩ := (T.mem_range_extendedIncl_iff k (g := y.1)).2
      ((congrFun (congrFun hy 0) 0).trans ((placeMatrix_apply_of_notMem _ (Or.inl (by simp))).trans
        (if_pos rfl)))
    have hz1 : (T.extendedHom k z).1 = 1 :=
      (congrArg (fun g => (T.extendedHom (k + 1) g).1) hz).trans y.2
    have e : h * T.kernelIncl k ⟨z, hz1⟩ * h⁻¹ = x' := by
      rw [show T.kernelIncl k ⟨z, hz1⟩ = y from Subtype.ext hz]
      show h * (h⁻¹ * x' * h) * h⁻¹ = x'
      group
    have e' := congrArg Subtype.val e
    exact ⟨⟨z, hz1⟩, Subtype.ext e'⟩

/-- The turned stabilization is a weak equivalence of Thom spectra. -/
theorem weakEquivalences_turnedHom : SequentialSpectrum.weakEquivalences (turnedHom hh) := by
  have := T.t2Space_extendedGroup (k + 1)
  have : CompactSpace (T.signKernel k) := isCompact_iff_compactSpace.1
    ((isClosed_singleton (x := (1 : ℤˣ))).preimage
      (continuous_fst.comp (T.continuous_extendedHom k))).isCompact
  let e := MulEquiv.ofBijective (turnedIncl hh).toMonoidHom (bijective_turnedIncl hh)
  have hc : Continuous e.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)
    (turnedIncl hh).continuous_toFun
  exact SequentialSpectrum.weakEquivalences.comp_mem _ _
    (weakEquivalences_spectrumRename _ _ true)
    (weakEquivalences_spectrumMap_of_join (MonoidHom.id _) (fun _ _ => rfl) (MonoidHom.id _)
      (fun _ _ => rfl) (φ := (turnedIncl hh).toMonoidHom) (ψ := e.symm.toMonoidHom)
      e.symm_apply_apply e.apply_symm_apply (fun _ => rfl)
      (fun γ p => MilnorJoin.mapFun_smul _ γ p)
      (MilnorJoin.continuous_mapFun (turnedIncl hh).continuous_toFun)
      (g := MilnorJoin.mapFun e.symm.toMonoidHom)
      (fun γ p => MilnorJoin.mapFun_smul _ γ p) (MilnorJoin.continuous_mapFun hc) true)

end Turn

/-- **The second map** of the stabilization sequence without the action: `Σⁿ MTH_n^β` is `Σⁿ MTH_n`,
and the map is the inclusion `Σⁿ MTH_n → MTH` followed by the unit `X → Ω(X ∧ S¹)`. -/
theorem exists_iso_comp_toStableSpan :
    ∃ a : SequentialSpectrum.toHomotopyCategory.obj (T.madsenTillmannSuspension 0) ≅
        SequentialSpectrum.toHomotopyCategory.obj
          (T.equivariantMadsenTillmannSuspension 0).toSequentialSpectrum,
      a.hom ≫ GSpectrum.hoForget.map (ReflectionLift.toStableSpan T).1.2 =
        SequentialSpectrum.toHomotopyCategory.map
          (T.stabilization 0 ≫ T.madsenTillmann.loopUnit) := by
  obtain ⟨h₀, hh₀, hj₀, -⟩ := T.reflectionLift.exists_conjugators
  obtain ⟨h, hj, hh⟩ := T.exists_turn 0
  let P := SequentialSpectrum.toHomotopyCategory.{0}
  let θ := Localization.Construction.wIso _ (hh₀ 0).weakEquivalences_spectrumHom
  let τ := Localization.Construction.wIso _ (weakEquivalences_turnedHom hh)
  let κ := Localization.Construction.wIso _
    (T.weakEquivalences_kernelSheet 0 (T.reflectionLift.surjective_sign_extendedRep 0))
  have e : P.map (T.kernelToStable 0 ≫ T.madsenTillmann.loopUnit) =
      τ.hom ≫ P.map (T.lowerToStable 1 ≫ T.madsenTillmann.loopUnit) := by
    rw [← kernelStab_comp_kernelToStable, ← T.lowerToKernel_kernelToStable, Category.assoc,
      Category.assoc, P.map_comp, P.map_comp (T.lowerToKernel 1)]
    refine (congrArg (· ≫ _) (map_turnedHom_comp_lowerToKernel hh hj).symm).trans ?_
    exact (congrArg (· ≫ _) (P.map_comp _ _)).trans (Category.assoc _ _ _)
  refine ⟨θ ≪≫ τ.symm ≪≫ κ, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (θ.hom ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (τ.inv ≫ ·) ((map_kernelSheet_comp_toStableSpan T).trans e)).trans
      (Iso.inv_hom_id_assoc τ _)))).trans ?_)
  refine (P.map_comp _ _).symm.trans ?_
  refine (congrArg P.map (Category.assoc _ _ _).symm).trans ((P.map_comp _ _).trans ?_)
  exact (congrArg (· ≫ _) ((hh₀ 0).map_spectrumHom_lowerToStable (hj₀ 0))).trans
    (P.map_comp _ _).symm

end Supplements
