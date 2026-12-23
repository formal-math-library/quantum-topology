import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison
import Canon.Lemmas.StableHomotopy.ColimitSpan

/-!
# Isomorphic stabilizations have isomorphic spans

Two stabilizations of a symmetry type in dimension at least three are isomorphic over the orthogonal
groups (`FurtherNotions.exists_stabilization_isomorphism`). An isomorphism carries the lift of the
reflection of the one to that of the other, so it gives isomorphisms of the Madsen–Tillmann spectra
and of the stabilization spans, compatible with the maps to the stable spans.

## Main definitions

* `SymmetryType.Stabilization.Isomorphism T T'`: isomorphisms of the groups over the orthogonal
  groups, compatible with the inclusions.
* `SymmetryType.Stabilization.Isomorphism.stableIso`: the isomorphism of the spectra `MTH`.
* `SymmetryType.Stabilization.Isomorphism.spanIso`: the isomorphism of the spans.
* `SymmetryType.Stabilization.Isomorphism.stableSpanHom`: the map of the stable spans.

## Main statements

* `SymmetryType.Stabilization.Isomorphism.stageToStableSpan_stableSpanHom`: the maps to the stable
  spans are compatible.
-/

open Matrix CategoryTheory StiefelThom

noncomputable section

/-- The map of equivariant Thom spectra over homomorphisms under which the representations
correspond. -/
def GSpectrum.madsenTillmannSuspensionIn.map {Γ₁ Γ₁' Γ₂ Γ₂' : Type}
    [Group Γ₁] [TopologicalSpace Γ₁] [Group Γ₁'] [TopologicalSpace Γ₁'] [Group Γ₂]
    [TopologicalSpace Γ₂] [Group Γ₂'] [TopologicalSpace Γ₂'] {n : ℕ}
    {ρ₁ : Γ₁ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ} {φ₁ : Γ₁ →ₜ* Γ₁'}
    {ρ₂ : Γ₂ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ} {φ₂ : Γ₂ →ₜ* Γ₂'} (ι : Γ₁ →* Γ₂)
    (ι' : Γ₁' →ₜ* Γ₂') (hφ : ∀ γ, φ₂ (ι γ) = ι' (φ₁ γ)) (hρ : ∀ γ, ρ₂ (ι γ) = ρ₁ γ) :
    GSpectrum.madsenTillmannSuspensionIn ρ₁ φ₁ ⟶ GSpectrum.madsenTillmannSuspensionIn ρ₂ φ₂ where
  hom := spectrumMap (ρ := rotation ρ₁) (ρ' := rotation ρ₂) (φ := ι)
    (fun γ => congrArg Prod.snd (hρ γ))
    (f := ReflectionJoin.map (sign ρ₁) φ₁.toMonoidHom (sign ρ₂) φ₂.toMonoidHom ι'.toMonoidHom)
    (ReflectionJoin.map_smul hφ fun γ => congrArg Prod.fst (hρ γ))
    (ReflectionJoin.continuous_map ι'.continuous_toFun) true
  hom_act q g x := by
    induction x using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl

/-- The maps over inverse homomorphisms of the universal bundles are inverse. -/
theorem GSpectrum.madsenTillmannSuspensionIn.map_comp_map {Γ₁ Γ₁' Γ₂ Γ₂' : Type}
    [Group Γ₁] [TopologicalSpace Γ₁] [Group Γ₁'] [TopologicalSpace Γ₁'] [Group Γ₂]
    [TopologicalSpace Γ₂] [Group Γ₂'] [TopologicalSpace Γ₂'] {n : ℕ}
    {ρ₁ : Γ₁ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ} {φ₁ : Γ₁ →ₜ* Γ₁'}
    {ρ₂ : Γ₂ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ} {φ₂ : Γ₂ →ₜ* Γ₂'} {ι : Γ₁ →* Γ₂}
    {ι' : Γ₁' →ₜ* Γ₂'} (hφ : ∀ γ, φ₂ (ι γ) = ι' (φ₁ γ)) (hρ : ∀ γ, ρ₂ (ι γ) = ρ₁ γ)
    {κ : Γ₂ →* Γ₁} {κ' : Γ₂' →ₜ* Γ₁'} (hφ' : ∀ γ, φ₁ (κ γ) = κ' (φ₂ γ))
    (hρ' : ∀ γ, ρ₁ (κ γ) = ρ₂ γ) (h : ∀ γ, κ' (ι' γ) = γ) :
    GSpectrum.madsenTillmannSuspensionIn.map ι ι' hφ hρ ≫
      GSpectrum.madsenTillmannSuspensionIn.map κ κ' hφ' hρ' = 𝟙 _ := by
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => ?_)
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
      exact (MilnorJoin.mapFun_comp κ'.toMonoidHom ι'.toMonoidHom x.1.1.1).symm.trans
        ((congrArg (fun φ : Γ₁' →* Γ₁' => MilnorJoin.mapFun φ x.1.1.1)
          (MonoidHom.ext h)).trans (MilnorJoin.mapFun_id _))
    · rfl

namespace SymmetryType.Stabilization

section Groups

universe u

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  {T T' : S.Stabilization}

/-- An isomorphism of stabilizations over the orthogonal groups. -/
structure Isomorphism (T T' : S.Stabilization) where
  /-- The isomorphisms of the groups. -/
  equiv : ∀ k, T.group k ≃ₜ* T'.group k
  ρ_equiv : ∀ k g, T'.ρ k (equiv k g) = T.ρ k g
  equiv_incl : ∀ k g, equiv (k + 1) (T.incl k g) = T'.incl k (equiv k g)

namespace Isomorphism

variable (e : T.Isomorphism T')

/-- The inverse isomorphism. -/
def symm : T'.Isomorphism T where
  equiv k := (e.equiv k).symm
  ρ_equiv k g := by rw [← e.ρ_equiv, ContinuousMulEquiv.apply_symm_apply]
  equiv_incl k g := (e.equiv (k + 1)).injective (by
    rw [e.equiv_incl, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply])

/-- The isomorphism of the extended groups. -/
def extended (k : ℕ) : T.extendedGroup k →ₜ* T'.extendedGroup k where
  toFun x := ⟨(e.equiv (k + 3) x.1.1, x.1.2), (e.ρ_equiv _ _).trans x.2⟩
  map_one' := Subtype.ext (Prod.ext (map_one (e.equiv (k + 3))) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul (e.equiv (k + 3)) _ _) rfl)
  continuous_toFun := (((e.equiv (k + 3)).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

theorem extended_extendedIncl (k : ℕ) (x : T.extendedGroup k) :
    e.extended (k + 1) (T.extendedIncl k x) = T'.extendedIncl k (e.extended k x) :=
  Subtype.ext (Prod.ext (e.equiv_incl (k + 3) _) rfl)

end Isomorphism

end Groups

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T T' : S.Stabilization} (e : T.Isomorphism T')

namespace Isomorphism

/-- The isomorphism of the groups `H_{n+k-1}`. -/
def lower (k : ℕ) : T.lowerGroup k →ₜ* T'.lowerGroup k where
  toFun x := ⟨e.extended k x.1, x.2⟩
  map_one' := Subtype.ext (map_one (e.extended k))
  map_mul' _ _ := Subtype.ext (map_mul (e.extended k) _ _)
  continuous_toFun := ((e.extended k).continuous_toFun.comp continuous_subtype_val).subtype_mk _

theorem lower_lowerIncl (k : ℕ) (x : T.lowerGroup k) :
    e.lower (k + 1) (T.lowerIncl k x) = T'.lowerIncl k (e.lower k x) :=
  Subtype.ext (e.extended_extendedIncl k x.1)

/-- The lift of the reflection is carried to that of the other stabilization. -/
def mapLift (L : T.ReflectionLift) : T'.ReflectionLift where
  lift := e.extended 0 L.lift
  extendedHom_lift := L.extendedHom_lift
  exists_extendedFst_lift := by
    have hc : ∀ {x}, (T.ρ 3).CentralisesKer x → (T'.ρ 3).CentralisesKer (e.equiv 3 x) :=
      fun {x} hx z hz => by
        have h := (hx ((e.equiv 3).symm z) ((e.symm.ρ_equiv 3 z).trans hz)).map (e.equiv 3)
        rwa [ContinuousMulEquiv.apply_symm_apply] at h
    obtain ⟨x, y, p, ⟨hx, hy, hp⟩, ⟨cx, cy, cp⟩, h⟩ := L.exists_extendedFst_lift
    refine ⟨e.equiv 3 x, e.equiv 3 y, e.equiv 3 p, ⟨?_, ?_, ?_⟩, ⟨hc cx, hc cy, hc cp⟩, ?_⟩
    · rw [e.ρ_equiv, hx]
    · rw [e.ρ_equiv, hy]
    · rw [e.ρ_equiv, hp]
    · refine (congrArg (e.equiv 3) h).trans ?_
      simp only [map_mul, map_inv]

variable (L : T.ReflectionLift) (L' : T'.ReflectionLift)

theorem extended_element (k : ℕ) : e.extended k (L.element k) = L'.element k := by
  induction k with
  | zero => exact congrArg ReflectionLift.lift (Subsingleton.elim (e.mapLift L) L')
  | succ k ih => exact (e.extended_extendedIncl k _).trans (congrArg _ ih)

/-- The splitting homomorphisms correspond. -/
theorem splitting_lower (k : ℕ) (p : T.lowerGroup k × ℤˣ) :
    L'.splitting k (e.lower k p.1, p.2) = e.extended k (L.splitting k p) := by
  obtain ⟨g, s⟩ := p
  show e.extended k g.1 * L'.signHom k s = e.extended k (g.1 * L.signHom k s)
  rw [map_mul]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [map_one, map_one, map_one]
  · rw [ReflectionLift.signHom_neg_one, ReflectionLift.signHom_neg_one, e.extended_element L L']

/-- The isomorphism `H_{n+k-1} × {±1}`. -/
def lowerProd (k : ℕ) : T.lowerGroup k × ℤˣ →ₜ* T'.lowerGroup k × ℤˣ :=
  (e.lower k).prodMap (ContinuousMonoidHom.id ℤˣ)

/-- The map of the spectra `Σ^{n+k-1} MTH_{n+k-1}`. -/
def lowerSpectrumHom (k : ℕ) : T.lowerSpectrum k ⟶ T'.lowerSpectrum k :=
  spectrumMap (ρ := (T.lowerRep k).toMonoidHom) (ρ' := (T'.lowerRep k).toMonoidHom)
    (φ := (e.lower k).toMonoidHom) (fun _ => rfl)
    (MilnorJoin.mapFun_smul (e.lower k).toMonoidHom)
    (MilnorJoin.continuous_mapFun (e.lower k).continuous_toFun) true

/-- The map of the spectra of the splittings. -/
def splitSpectrumHom (k : ℕ) : L.splitSpectrum k ⟶ L'.splitSpectrum k :=
  GSpectrum.madsenTillmannSuspensionIn.map (e.lowerProd k).toMonoidHom (e.lowerProd k)
    (fun _ => rfl) fun γ => congrArg (T'.extendedHom k) (e.splitting_lower L L' k γ)

/-- The map of the equivariant spectra. -/
def bulkHom (k : ℕ) :
    T.equivariantMadsenTillmannSuspension k ⟶ T'.equivariantMadsenTillmannSuspension k :=
  GSpectrum.madsenTillmannSuspensionIn.map (e.extended k).toMonoidHom (e.extended (k + 1))
    (fun γ => (e.extended_extendedIncl k γ).symm) fun _ => rfl

theorem splitToBulk_bulkHom (k : ℕ) :
    L.splitToBulk k ≫ e.bulkHom k = e.splitSpectrumHom L L' k ≫ L'.splitToBulk k := by
  have he : (e.extended (k + 1)).toMonoidHom.comp
        ((T.extendedEmbedding k).comp (L.splitting k)).toMonoidHom =
      ((T'.extendedEmbedding k).comp (L'.splitting k)).toMonoidHom.comp
        (e.lowerProd k).toMonoidHom :=
    MonoidHom.ext fun γ => (e.extended_extendedIncl k _).trans
      (congrArg (T'.extendedIncl k) (e.splitting_lower L L' k γ).symm)
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => ?_)
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
      exact (MilnorJoin.mapFun_comp _ _ _).symm.trans ((congrArg
        (fun φ : T.lowerGroup k × ℤˣ →* T'.extendedGroup (k + 1) => MilnorJoin.mapFun φ x.1.1.1)
        he).trans (MilnorJoin.mapFun_comp _ _ _))
    · rfl

theorem splitToLoopShift_lowerSpectrumHom (k : ℕ) :
    L.splitToLoopShift k ≫ GSpectrum.signLoopFunctor.map
        (SequentialSpectrum.shiftOneMap (e.lowerSpectrumHom k)) =
      e.splitSpectrumHom L L' k ≫ L'.splitToLoopShift k := by
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => Path.ext (funext fun t => ?_))
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext ?_ rfl))
      exact (MilnorJoin.mapFun_comp (e.lower k).toMonoidHom (MonoidHom.fst (T.lowerGroup k) ℤˣ)
        x.1.1.1).symm.trans (MilnorJoin.mapFun_comp (MonoidHom.fst (T'.lowerGroup k) ℤˣ)
          (e.lowerProd k).toMonoidHom x.1.1.1)
    · rfl

/-- The map of the spans. -/
def spanHom (k : ℕ) : L.span k ⟶ L'.span k where
  bulk := e.bulkHom k
  boundary := e.splitSpectrumHom L L' k
  positive := SequentialSpectrum.shiftOneMap (e.lowerSpectrumHom k)
  incl_comm := e.splitToBulk_bulkHom L L' k
  proj_comm := e.splitToLoopShift_lowerSpectrumHom L L' k

theorem spanHom_comp_spanHom (e' : T'.Isomorphism T) (h : ∀ k g, e'.equiv k (e.equiv k g) = g)
    (k : ℕ) : e.spanHom L L' k ≫ e'.spanHom L' L k = 𝟙 (L.span k) := by
  have hx : ∀ k x, e'.extended k (e.extended k x) = x := fun k x =>
    Subtype.ext (Prod.ext (h (k + 3) _) rfl)
  have hl : ∀ x, e'.lower k (e.lower k x) = x := fun x => Subtype.ext (hx k x.1)
  refine PositivitySpan.Hom.ext ?_ ?_ ?_
  · exact GSpectrum.madsenTillmannSuspensionIn.map_comp_map
      (fun γ => (e.extended_extendedIncl k γ).symm) (fun _ => rfl)
      (fun γ => (e'.extended_extendedIncl k γ).symm) (fun _ => rfl) (hx (k + 1))
  · exact GSpectrum.madsenTillmannSuspensionIn.map_comp_map (ρ₁ := L.splittingRep k)
      (ρ₂ := L'.splittingRep k) (φ₁ := ContinuousMonoidHom.id _) (φ₂ := ContinuousMonoidHom.id _)
      (ι := (e.lowerProd k).toMonoidHom) (ι' := e.lowerProd k)
      (κ := (e'.lowerProd k).toMonoidHom) (κ' := e'.lowerProd k) (fun _ => rfl)
      (fun γ => congrArg (T'.extendedHom k) (e.splitting_lower L L' k γ)) (fun _ => rfl)
      (fun γ => congrArg (T.extendedHom k) (e'.splitting_lower L' L k γ))
      fun γ => Prod.ext (hl γ.1) rfl
  · refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext ?_ rfl))
        exact (MilnorJoin.mapFun_comp (e'.lower k).toMonoidHom (e.lower k).toMonoidHom
          x.1.1).symm.trans ((congrArg (fun φ : T.lowerGroup k →* T.lowerGroup k =>
            MilnorJoin.mapFun φ x.1.1) (MonoidHom.ext hl)).trans (MilnorJoin.mapFun_id _))
      · rfl

/-- The spans of the two stabilizations are isomorphic. -/
def spanIso (k : ℕ) : L.span k ≅ L'.span k where
  hom := e.spanHom L L' k
  inv := e.symm.spanHom L' L k
  hom_inv_id := e.spanHom_comp_spanHom L L' e.symm (fun k => (e.equiv k).symm_apply_apply) k
  inv_hom_id := e.symm.spanHom_comp_spanHom L' L e (fun k => (e.equiv k).apply_symm_apply) k

/-! ### The stable spans -/

/-- The map of the spectra of the stages. -/
def stageHom (k : ℕ) : T.madsenTillmannSuspension k ⟶ T'.madsenTillmannSuspension k :=
  spectrumMap (ρ := T.ρ k) (ρ' := T'.ρ k) (φ := (e.equiv k : T.group k →* T'.group k))
    (e.ρ_equiv k) (MilnorJoin.mapFun_smul _) (MilnorJoin.continuous_mapFun (e.equiv k).continuous)
    true

theorem stageHom_suspensionMap (k : ℕ) :
    T.suspensionMap k ≫ e.stageHom (k + 1) = e.stageHom k ≫ T'.suspensionMap k := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext ?_ rfl))
      exact (MilnorJoin.mapFun_comp _ _ _).symm.trans ((congrArg
        (fun φ : T.group k →* T'.group (k + 1) => MilnorJoin.mapFun φ x.1.1)
        (MonoidHom.ext (e.equiv_incl k))).trans (MilnorJoin.mapFun_comp _ _ _))
    · rfl

/-- The map of the stable spectra. -/
def stableHom : T.madsenTillmann ⟶ T'.madsenTillmann :=
  SequentialSpectrum.colimitDesc T.madsenTillmannSuspension T.suspensionMap
    (fun k => e.stageHom k ≫ T'.stabilization k) fun k => by
      rw [← Category.assoc, e.stageHom_suspensionMap, Category.assoc]
      exact congrArg (e.stageHom k ≫ ·) (SequentialSpectrum.colimitIncl_comp _ _ k)

theorem lowerToStable_stableHom (k : ℕ) :
    T.lowerToStable k ≫ e.stableHom = e.lowerSpectrumHom k ≫ T'.lowerToStable k := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (fun y => Quot.mk (T'.StageRel q) ⟨k + 3, Space.mk _ y⟩)
        (Subtype.ext (Prod.ext ?_ rfl))
      exact (MilnorJoin.mapFun_comp _ _ _).symm.trans (MilnorJoin.mapFun_comp _ _ _)
    · rfl

theorem equivariantSuspensionMap_bulkHom (k : ℕ) :
    T.equivariantSuspensionMap k ≫ e.bulkHom (k + 1) =
      e.bulkHom k ≫ T'.equivariantSuspensionMap k := by
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => ?_)
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
      exact (MilnorJoin.mapFun_comp _ _ _).symm.trans ((congrArg
        (fun φ : T.extendedGroup (k + 1) →* T'.extendedGroup (k + 1 + 1) =>
          MilnorJoin.mapFun φ x.1.1.1) (MonoidHom.ext (e.extended_extendedIncl (k + 1)))).trans
            (MilnorJoin.mapFun_comp _ _ _))
    · rfl

theorem splitMap_splitSpectrumHom (k : ℕ) :
    L.splitMap k ≫ e.splitSpectrumHom L L' (k + 1) =
      e.splitSpectrumHom L L' k ≫ L'.splitMap k := by
  have he : (e.lowerProd (k + 1)).toMonoidHom.comp (T.splitIncl k).toMonoidHom =
      (T'.splitIncl k).toMonoidHom.comp (e.lowerProd k).toMonoidHom :=
    MonoidHom.ext fun γ => Prod.ext (e.lower_lowerIncl k γ.1) rfl
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => ?_)
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
      exact (MilnorJoin.mapFun_comp _ _ _).symm.trans ((congrArg
        (fun φ : T.lowerGroup k × ℤˣ →* T'.lowerGroup (k + 1) × ℤˣ =>
          MilnorJoin.mapFun φ x.1.1.1) he).trans (MilnorJoin.mapFun_comp _ _ _))
    · rfl

theorem lowerMap_lowerSpectrumHom (k : ℕ) :
    T.lowerMap k ≫ e.lowerSpectrumHom (k + 1) = e.lowerSpectrumHom k ≫ T'.lowerMap k := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext ?_ rfl))
      exact (MilnorJoin.mapFun_comp _ _ _).symm.trans ((congrArg
        (fun φ : T.lowerGroup k →* T'.lowerGroup (k + 1) => MilnorJoin.mapFun φ x.1.1)
        (MonoidHom.ext (e.lower_lowerIncl k))).trans (MilnorJoin.mapFun_comp _ _ _))
    · rfl

theorem spanMap_spanHom (k : ℕ) :
    L.spanMap k ≫ e.spanHom L L' (k + 1) = e.spanHom L L' k ≫ L'.spanMap k :=
  PositivitySpan.Hom.ext (e.equivariantSuspensionMap_bulkHom k) (e.splitMap_splitSpectrumHom L L' k)
    (congrArg SequentialSpectrum.shiftOneMap (e.lowerMap_lowerSpectrumHom k))

/-- The map of the stable spans. -/
def stableSpanHom : L.stableSpan ⟶ L'.stableSpan :=
  GSpectrum.colimitSpanMap (X := L.span) (X' := L'.span) (f := L.spanMap) (f' := L'.spanMap)
    (j := fun k => SequentialSpectrum.shiftOneMap (T.lowerToStable k))
    (j' := fun k => SequentialSpectrum.shiftOneMap (T'.lowerToStable k))
    L.spanMap_proj_lowerToStable L'.spanMap_proj_lowerToStable
    (e.spanHom L L') (e.spanMap_spanHom L L') (SequentialSpectrum.shiftOneMap e.stableHom)
    fun k => congrArg SequentialSpectrum.shiftOneMap (e.lowerToStable_stableHom k)

/-- The maps to the stable spans are compatible. -/
theorem stageToStableSpan_stableSpanHom :
    L.stageToStableSpan ≫ e.stableSpanHom L L' = e.spanHom L L' 0 ≫ L'.stageToStableSpan :=
  GSpectrum.toColimitSpan_comp_map (X := L.span) (X' := L'.span) (f := L.spanMap)
    (f' := L'.spanMap) (j := fun k => SequentialSpectrum.shiftOneMap (T.lowerToStable k))
    (j' := fun k => SequentialSpectrum.shiftOneMap (T'.lowerToStable k))
    L.spanMap_proj_lowerToStable L'.spanMap_proj_lowerToStable (e.spanHom L L')
    (e.spanMap_spanHom L L') (SequentialSpectrum.shiftOneMap e.stableHom)
    fun k => congrArg SequentialSpectrum.shiftOneMap (e.lowerToStable_stableHom k)

/-- The map `MTH ∧ S¹ → MTH[1]` is natural. -/
theorem suspensionMap_stableHom_shift :
    SequentialSpectrum.suspensionMap e.stableHom ≫ T'.madsenTillmannShift =
      T.madsenTillmannShift ≫ SequentialSpectrum.shiftOneMap e.stableHom := by
  refine SequentialSpectrum.hom_ext fun q p => ?_
  induction p using Quot.ind with
  | _ p =>
    obtain ⟨z, t⟩ := p
    induction z using Quot.ind with
    | _ a =>
      obtain ⟨k, x⟩ := a
      refine congrArg (fun y => Quot.mk (T'.StageRel (q + 1)) ⟨k, y⟩) ?_
      induction x using Quotient.inductionOn with
      | _ x => rcases x with x | v <;> rfl

theorem stableHom_comp_stableHom (e' : T'.Isomorphism T) (h : ∀ k g, e'.equiv k (e.equiv k g) = g) :
    e.stableHom ≫ e'.stableHom = 𝟙 T.madsenTillmann := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quot.ind with
  | _ a =>
    obtain ⟨k, x⟩ := a
    refine congrArg (fun y => Quot.mk (T.StageRel q) ⟨k, y⟩) ?_
    induction x using Quotient.inductionOn with
    | _ x =>
      rcases x with x | u
      · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext ?_ rfl))
        exact (MilnorJoin.mapFun_comp _ _ _).symm.trans ((congrArg
          (fun φ : T.group k →* T.group k => MilnorJoin.mapFun φ x.1.1)
          (MonoidHom.ext (h k))).trans (MilnorJoin.mapFun_id _))
      · rfl

/-- The isomorphism of the stable spectra. -/
def stableIso : T.madsenTillmann ≅ T'.madsenTillmann where
  hom := e.stableHom
  inv := e.symm.stableHom
  hom_inv_id := e.stableHom_comp_stableHom e.symm fun k => (e.equiv k).symm_apply_apply
  inv_hom_id := e.symm.stableHom_comp_stableHom e fun k => (e.equiv k).apply_symm_apply

end Isomorphism

end SymmetryType.Stabilization
