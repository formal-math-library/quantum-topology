/-
The two directions of the fibres over a set of regular fibres with a section.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.BundleMap
import Mathlib.Topology.Covering.Basic

/-!
# Directions of the fibres

Over an open set `R` of regular fibres with a section the round coordinate of a fibre which is
one on the section is fixed up to inversion, so it is fixed by its quarter point.  The quarter
points are a double cover of `R`, and with the round coordinates their product with the circle is
a double cover of the part of the manifold over `R`.

## Main definitions

* `NormalSurfaces.SeifertClass.IsRoundSection`: round tubes and a section over `R`.
* `NormalSurfaces.SeifertClass.directions`: the quarter points.
* `NormalSurfaces.SeifertClass.directionMap`, `NormalSurfaces.SeifertClass.directionProd`: the two
  covers.

## Main results

* `NormalSurfaces.SeifertClass.IsRoundSection.isCoveringMap_directionMap`,
  `NormalSurfaces.SeifertClass.IsRoundSection.isCoveringMap_directionProd`.
-/

open Set Filter Topology Manifold3

noncomputable section

namespace NormalSurfaces.SeifertClass

variable {M : Type*} [TopologicalSpace M]

/-- Round tubes, an open set of regular fibres and a section over it. -/
structure IsRoundSection (S : SeifertFibration M) (T : Set (ℂ × Circle → M))
    (R : Set (Quotient S.fibres)) (s : Quotient S.fibres → M) : Prop where
  /-- The members of `T` are tubes. -/
  isTube : ∀ φ ∈ T, S.IsTube 0 1 φ
  /-- They cover the regular part. -/
  cover : ∀ x, S.fibreMk x ∈ S.regularPart → ∃ φ ∈ T, x ∈ range φ
  /-- Their changes are isometries. -/
  change : ∀ φ ∈ T, ∀ φ' ∈ T, ∀ a a', φ' a' = φ a →
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u : Circle, φ' (a'.1, a'.2 * u ^ ε) = φ (a.1, a.2 * u)
  /-- The set is open. -/
  isOpen : IsOpen R
  /-- The set is regular. -/
  subset : R ⊆ S.regularPart
  /-- The section is continuous. -/
  continuousOn : ContinuousOn s R
  /-- It is a section. -/
  fibreMk_eq : ∀ b ∈ R, S.fibreMk (s b) = b

/-- A quarter turn. -/
def quarter : Circle := Circle.exp (Real.pi / 2)

/-- A quarter turn is not the opposite one. -/
theorem quarter_inv_ne : quarter⁻¹ ≠ quarter := fun h => by
  have := congrArg (fun z : Circle => (z : ℂ).im) h
  simp [quarter, Circle.coe_exp] at this
  norm_num at this

/-- The circle kept or inverted. -/
def turnBy (k : Bool) (u : Circle) : Circle := if k then u else u⁻¹

/-- Turning twice changes nothing. -/
@[simp] theorem turnBy_turnBy (k : Bool) (u : Circle) : turnBy k (turnBy k u) = u := by
  cases k <;> simp [turnBy]

/-- The turns keep the unit. -/
@[simp] theorem turnBy_one (k : Bool) : turnBy k 1 = 1 := by cases k <;> simp [turnBy]

/-- The turns are continuous. -/
theorem continuous_turnBy : Continuous fun q : Bool × Circle => turnBy q.1 q.2 :=
  continuous_prod_of_discrete_left.2 fun k => by cases k <;> simp [turnBy] <;> fun_prop

/-- The turn is read off the quarter point. -/
theorem turnBy_quarter_injective : Function.Injective fun k => turnBy k quarter := by
  intro k k'
  cases k <;> cases k' <;> simp [turnBy, quarter_inv_ne, quarter_inv_ne.symm]

variable {S : SeifertFibration M} {T : Set (ℂ × Circle → M)} {R : Set (Quotient S.fibres)}
  {s : Quotient S.fibres → M} {ψ χ : ℂ × Circle → M} {i j : ℂ → Quotient S.fibres}

/-- The quarter points of the normal discs. -/
def directions (S : SeifertFibration M) (T : Set (ℂ × Circle → M))
    (R : Set (Quotient S.fibres)) (s : Quotient S.fibres → M) : Set M :=
  {x | ∃ (ψ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres),
    S.IsNormalDisc T R s ψ j ∧ ∃ v, ψ (v, quarter) = x}

/-- Either quarter point of a normal disc is a direction. -/
theorem turnBy_mem_directions (hψ : S.IsNormalDisc T R s ψ j) (v : ℂ) (k : Bool) :
    ψ (v, turnBy k quarter) ∈ directions S T R s := by
  cases k
  · exact ⟨_, j, hψ.flip, v, by simp [invTorus, turnBy]⟩
  · exact ⟨ψ, j, hψ, v, by simp [turnBy]⟩

/-- The round coordinate with a given quarter point. -/
def dirCoord (x : directions S T R s) (u : Circle) : M :=
  x.2.choose (x.2.choose_spec.choose_spec.2.choose, u)

/-- The base point of a direction. -/
def directionMap (x : directions S T R s) : R :=
  ⟨S.fibreMk x.1, by
    obtain ⟨x, ψ, j, hψ, v, rfl⟩ := x
    rw [hψ.fibreMk_eq]
    exact hψ.subset (mem_range_self _)⟩

namespace IsRoundSection

variable (hs : IsRoundSection S T R s)
include hs

/-- Every point of the set is the centre of a normal disc. -/
theorem exists_disc {b : Quotient S.fibres} (hb : b ∈ R) :
    ∃ ψ j, S.IsNormalDisc T R s ψ j ∧ j 0 = b := by
  obtain ⟨φ, hφT, hφb⟩ := hs.cover (s b) (by rw [hs.fibreMk_eq b hb]; exact hs.subset hb)
  have hO : IsOpen (S.fibreMk '' range φ ∩ R) :=
    (S.isOpenMap_fibreMk _ (hs.isTube φ hφT).isOpenEmbedding.isOpen_range).inter hs.isOpen
  obtain ⟨_, j, hD, hj0, hjO⟩ := S.exists_isRegularDisc (hs.subset hb)
    (hO.mem_nhds ⟨⟨_, hφb, hs.fibreMk_eq b hb⟩, hb⟩)
  obtain ⟨ψ, hψ⟩ := S.exists_isNormalDisc hφT (hs.isTube φ hφT) hs.continuousOn hs.fibreMk_eq
    hD.isOpenEmbedding (hjO.trans inter_subset_right) fun x hx => (hjO hx).1
  exact ⟨ψ, j, hψ, hj0⟩

/-- Two normal discs with one quarter point have one coordinate on that fibre. -/
theorem disc_eq_of_quarter (hψ : S.IsNormalDisc T R s ψ j) (hχ : S.IsNormalDisc T R s χ i)
    {v w : ℂ} (h : χ (w, quarter) = ψ (v, quarter)) (u : Circle) : χ (w, u) = ψ (v, u) := by
  have hvw : j v = i w :=
    (hψ.fibreMk_eq (v, quarter)).symm.trans
      ((congrArg S.fibreMk h.symm).trans (hχ.fibreMk_eq (w, quarter)))
  obtain ⟨ε, hε, hu⟩ := hψ.exists_sign hχ hs.change hvw
  have h1 : quarter ^ ε = quarter := congrArg Prod.snd
    (hχ.isTube.isOpenEmbedding.injective ((hu quarter).trans h.symm))
  rcases hε with rfl | rfl
  · simpa using hu u
  · exact absurd (by simpa using h1) quarter_inv_ne

/-- The coordinate of a direction in a normal disc. -/
theorem dirCoord_disc (hψ : S.IsNormalDisc T R s ψ j) {v : ℂ} {k : Bool}
    {x : directions S T R s} (hx : (x : M) = ψ (v, turnBy k quarter)) (u : Circle) :
    dirCoord x u = ψ (v, turnBy k u) := by
  have hc := x.2.choose_spec.choose_spec.1
  have hcv := x.2.choose_spec.choose_spec.2.choose_spec.trans hx
  cases k
  · simpa [invTorus, turnBy, dirCoord] using hs.disc_eq_of_quarter hψ.flip hc
      (by simpa [invTorus, turnBy] using hcv) u
  · simpa [turnBy, dirCoord] using hs.disc_eq_of_quarter hψ hc (by simpa [turnBy] using hcv) u

/-- A direction over a normal disc is one of its two quarter points. -/
theorem exists_eq_turnBy (hψ : S.IsNormalDisc T R s ψ j) {x : directions S T R s} {v : ℂ}
    (hv : (directionMap x : Quotient S.fibres) = j v) :
    ∃ k, (x : M) = ψ (v, turnBy k quarter) := by
  obtain ⟨χ, i, hχ, w, hw⟩ := x.2
  have hvw : j v = i w := by
    rw [← hv, ← hχ.fibreMk_eq (w, quarter), hw]
    rfl
  obtain ⟨ε, hε, hu⟩ := hψ.exists_sign hχ hs.change hvw
  rcases hε with rfl | rfl
  · exact ⟨true, by rw [← hw, ← hu (turnBy true quarter)]; simp [turnBy]⟩
  · exact ⟨false, by rw [← hw, ← hu (turnBy false quarter)]; simp [turnBy]⟩

/-- The coordinate is over the base point. -/
theorem fibreMk_dirCoord (x : directions S T R s) (u : Circle) :
    S.fibreMk (dirCoord x u) = directionMap x := by
  obtain ⟨ψ, j, hψ, v, hv⟩ := x.2
  rw [hs.dirCoord_disc hψ (k := true) (v := v) (by simpa [turnBy] using hv.symm), hψ.fibreMk_eq]
  exact (hψ.fibreMk_eq (v, quarter)).symm.trans (congrArg S.fibreMk hv)

/-- The unit is on the section. -/
theorem dirCoord_one (x : directions S T R s) :
    dirCoord x 1 = s (directionMap x : Quotient S.fibres) := by
  obtain ⟨ψ, j, hψ, v, hv⟩ := x.2
  rw [hs.dirCoord_disc hψ (k := true) (v := v) (by simpa [turnBy] using hv.symm), turnBy_one,
    hψ.apply_one]
  exact congrArg s ((hψ.fibreMk_eq (v, quarter)).symm.trans (congrArg S.fibreMk hv))

/-- The coordinate is injective on each fibre. -/
theorem dirCoord_injective (x : directions S T R s) : Function.Injective (dirCoord x) := by
  intro u u' h
  obtain ⟨ψ, j, hψ, v, hv⟩ := x.2
  simp only [hs.dirCoord_disc hψ (k := true) (v := v) (by simpa [turnBy] using hv.symm)] at h
  simpa [turnBy] using congrArg Prod.snd (hψ.isTube.isOpenEmbedding.injective h)

end IsRoundSection

/-- The part over the set. -/
abbrev bundleOver (S : SeifertFibration M) (R : Set (Quotient S.fibres)) : Set M :=
  S.fibreMk ⁻¹' R

/-- The round coordinates of all directions. -/
def directionProd (hs : IsRoundSection S T R s) (a : directions S T R s × Circle) :
    bundleOver S R :=
  ⟨dirCoord a.1 a.2, by
    rw [mem_preimage, hs.fibreMk_dirCoord]
    exact (directionMap a.1).2⟩

/-- The inverse of a normal disc on the part over it. -/
theorem exists_normalDisc_inverse (hψ : S.IsNormalDisc T R s ψ j) :
    ∃ σ : (S.fibreMk ⁻¹' range j : Set M) → ℂ × Circle, Continuous σ ∧
      (∀ m, ψ (σ m) = m.1) ∧ ∀ m, S.fibreMk m.1 = j (σ m).1 := by
  have hr : S.fibreMk ⁻¹' range j ⊆ range ψ := fun m ⟨v, hv⟩ => by
    obtain ⟨θ, hθ⟩ := (hψ.isTube.rel_iff (v, 1) m).1
      (S.fibreMk_eq_iff.1 ((hψ.fibreMk_eq _).trans hv))
    exact ⟨_, hθ.symm⟩
  let e := hψ.isTube.isOpenEmbedding.isEmbedding.toHomeomorph
  refine ⟨fun m => e.symm ⟨m.1, hr m.2⟩, by fun_prop, fun m => ?_, fun m => ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply ⟨m.1, hr m.2⟩)
  · rw [← hψ.fibreMk_eq]
    exact congrArg S.fibreMk (congrArg Subtype.val (e.apply_symm_apply ⟨m.1, hr m.2⟩)).symm

namespace IsRoundSection

variable (hs : IsRoundSection S T R s)
include hs

/-- The directions over a disc are two copies of it. -/
theorem exists_sheets (hψ : S.IsNormalDisc T R s ψ j) :
    ∃ k : {x : directions S T R s | (directionMap x : Quotient S.fibres) ∈ range j} → Bool,
      Continuous k ∧ ∀ x v, (directionMap x.1 : Quotient S.fibres) = j v →
        ((x.1 : M) = ψ (v, turnBy (k x) quarter)) := by
  obtain ⟨σ, hσc, hσ, hσj⟩ := exists_normalDisc_inverse hψ
  let ρ : {x : directions S T R s | (directionMap x : Quotient S.fibres) ∈ range j} → Circle :=
    fun x => (σ ⟨x.1.1, x.2⟩).2
  have hρc : Continuous ρ := by fun_prop
  have hρ : ∀ x, ρ x ∈ range fun k => turnBy k quarter := fun x => by
    obtain ⟨k, hk⟩ := hs.exists_eq_turnBy hψ (x := x.1) (v := (σ ⟨x.1.1, x.2⟩).1)
      (hσj ⟨x.1.1, x.2⟩)
    exact ⟨k, (congrArg Prod.snd
      (hψ.isTube.isOpenEmbedding.injective ((hσ ⟨x.1.1, x.2⟩).trans hk))).symm⟩
  let e : Bool ≃ range fun k => turnBy k quarter := Equiv.ofInjective _ turnBy_quarter_injective
  refine ⟨fun x => e.symm ⟨ρ x, hρ x⟩,
    (continuous_of_discreteTopology (f := e.symm)).comp (hρc.subtype_mk hρ), fun x v hv => ?_⟩
  have hk : turnBy (e.symm ⟨ρ x, hρ x⟩) quarter = ρ x :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hv' : (σ ⟨x.1.1, x.2⟩).1 = v :=
    hψ.isOpenEmbedding.injective ((hσj ⟨x.1.1, x.2⟩).symm.trans hv)
  rw [hk, ← hv']
  exact (hσ ⟨x.1.1, x.2⟩).symm

/-- **The directions are a double cover.** -/
theorem isCoveringMap_directionMap :
    IsCoveringMap (directionMap : directions S T R s → R) := by
  intro b
  obtain ⟨ψ, j, hψ, hj0⟩ := hs.exists_disc b.2
  obtain ⟨k, hkc, hk⟩ := hs.exists_sheets hψ
  have hj : IsOpen (range j) := hψ.isOpenEmbedding.isOpen_range
  let σ : range j ≃ₜ ℂ := hψ.isOpenEmbedding.isEmbedding.toHomeomorph.symm
  have hσ : ∀ b : range j, j (σ b) = b := fun b =>
    congrArg Subtype.val (hψ.isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply b)
  have hc : Continuous (directionMap : directions S T R s → R) :=
    (S.continuous_fibreMk.comp continuous_subtype_val).subtype_mk _
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Bool)
    ⟨inferInstance, {b | (b : Quotient S.fibres) ∈ range j}, ⟨0, hj0⟩,
      hj.preimage continuous_subtype_val, (hj.preimage continuous_subtype_val).preimage hc,
      { toFun := fun x => (⟨directionMap x.1, x.2⟩, k ⟨x.1, x.2⟩)
        invFun := fun q => ⟨⟨_, turnBy_mem_directions hψ (σ ⟨q.1.1.1, q.1.2⟩) q.2⟩, by
          show S.fibreMk _ ∈ range j
          rw [hψ.fibreMk_eq]
          exact mem_range_self _⟩
        left_inv := fun x => Subtype.ext (Subtype.ext
          (hk ⟨x.1, x.2⟩ _ (hσ ⟨(directionMap x.1).1, x.2⟩).symm).symm)
        right_inv := fun q => ?_
        continuous_toFun := ((hc.comp continuous_subtype_val).subtype_mk _).prodMk
          (hkc.comp (continuous_subtype_val.subtype_mk _))
        continuous_invFun := ?_ }, fun x => rfl⟩
  · have hb : S.fibreMk (ψ (σ ⟨q.1.1.1, q.1.2⟩, turnBy q.2 quarter)) = q.1.1.1 :=
      (hψ.fibreMk_eq _).trans (hσ _)
    refine Prod.ext (Subtype.ext (Subtype.ext hb)) ?_
    have h := hk ⟨⟨_, turnBy_mem_directions hψ (σ ⟨q.1.1.1, q.1.2⟩) q.2⟩, by
      show S.fibreMk _ ∈ range j
      rw [hψ.fibreMk_eq]
      exact mem_range_self _⟩ _ (hb.trans (hσ ⟨q.1.1.1, q.1.2⟩).symm)
    exact (turnBy_quarter_injective
      (congrArg Prod.snd (hψ.isTube.isOpenEmbedding.injective h))).symm
  · refine ((hψ.isTube.isOpenEmbedding.continuous.comp ((σ.continuous.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
        _)).prodMk (continuous_turnBy.comp (continuous_snd.prodMk continuous_const)))).subtype_mk
      _).subtype_mk _

/-- **The round coordinates are a double cover of the part over the set.** -/
theorem isCoveringMap_directionProd : IsCoveringMap (directionProd hs) := by
  intro y
  obtain ⟨ψ, j, hψ, hj0⟩ := hs.exists_disc y.2
  obtain ⟨k, hkc, hk⟩ := hs.exists_sheets hψ
  obtain ⟨σ, hσc, hσ, hσj⟩ := exists_normalDisc_inverse hψ
  have hj : IsOpen (range j) := hψ.isOpenEmbedding.isOpen_range
  let τ : range j ≃ₜ ℂ := hψ.isOpenEmbedding.isEmbedding.toHomeomorph.symm
  have hτ : ∀ b : range j, j (τ b) = b := fun b =>
    congrArg Subtype.val (hψ.isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply b)
  let U : Set (bundleOver S R) := {y | S.fibreMk y.1 ∈ range j}
  have hU : IsOpen U := hj.preimage (S.continuous_fibreMk.comp continuous_subtype_val)
  have hpre : directionProd hs ⁻¹' U =
      {a | (directionMap a.1 : Quotient S.fibres) ∈ range j} := by
    ext a
    exact iff_of_eq (congrArg (· ∈ range j) (hs.fibreMk_dirCoord a.1 a.2))
  have hdc : Continuous fun a : directions S T R s × Circle =>
      (directionMap a.1 : Quotient S.fibres) :=
    (S.continuous_fibreMk.comp continuous_subtype_val).comp continuous_fst
  -- the coordinate of the disc over a sheet
  have hcoord : ∀ a (ha : (directionMap a : Quotient S.fibres) ∈ range j) u,
      dirCoord a u = ψ (τ ⟨_, ha⟩, turnBy (k ⟨a, ha⟩) u) := fun a ha u =>
    hs.dirCoord_disc hψ (hk ⟨a, ha⟩ _ (hτ ⟨_, ha⟩).symm) u
  have hsheet : Continuous fun a : directionProd hs ⁻¹' U => directionProd hs a.1 := by
    refine Continuous.subtype_mk ?_ _
    have : (fun a : directionProd hs ⁻¹' U => dirCoord a.1.1 a.1.2) = fun a =>
        ψ (τ ⟨_, hpre.subset a.2⟩, turnBy (k ⟨a.1.1, hpre.subset a.2⟩) a.1.2) :=
      funext fun a => hcoord _ _ _
    rw [this]
    exact hψ.isTube.isOpenEmbedding.continuous.comp
      ((τ.continuous.comp ((hdc.comp continuous_subtype_val).subtype_mk _)).prodMk
        (continuous_turnBy.comp ((hkc.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
          _)).prodMk (continuous_snd.comp continuous_subtype_val))))
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Bool)
    ⟨inferInstance, U, ⟨0, hj0⟩, hU, by rw [hpre]; exact hj.preimage hdc,
      { toFun := fun a => (⟨directionProd hs a.1, a.2⟩, k ⟨a.1.1, hpre.subset a.2⟩)
        invFun := fun q => ⟨(⟨_, turnBy_mem_directions hψ (σ ⟨q.1.1.1, q.1.2⟩).1 q.2⟩,
          turnBy q.2 (σ ⟨q.1.1.1, q.1.2⟩).2), hpre.symm.subset (by
            show S.fibreMk _ ∈ range j
            rw [hψ.fibreMk_eq]
            exact mem_range_self _)⟩
        left_inv := fun a => ?_
        right_inv := fun q => ?_
        continuous_toFun := (hsheet.subtype_mk _).prodMk
          (hkc.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
        continuous_invFun := ?_ }, fun a => rfl⟩
  · have h1 : σ ⟨(directionProd hs a.1).1, a.2⟩ =
        (τ ⟨_, hpre.subset a.2⟩, turnBy (k ⟨a.1.1, hpre.subset a.2⟩) a.1.2) :=
      hψ.isTube.isOpenEmbedding.injective ((hσ _).trans (hcoord _ _ _))
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · show ψ ((σ ⟨(directionProd hs a.1).1, a.2⟩).1, _) = _
      rw [h1]
      exact (hk ⟨a.1.1, hpre.subset a.2⟩ _ (hτ ⟨_, hpre.subset a.2⟩).symm).symm
    · show turnBy _ (σ ⟨(directionProd hs a.1).1, a.2⟩).2 = _
      rw [h1, turnBy_turnBy]
  · set v := σ ⟨q.1.1.1, q.1.2⟩
    let a : directions S T R s := ⟨_, turnBy_mem_directions hψ v.1 q.2⟩
    have hav : (directionMap a : Quotient S.fibres) = j v.1 := hψ.fibreMk_eq _
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
    · show dirCoord a (turnBy q.2 v.2) = _
      rw [hs.dirCoord_disc hψ (x := a) (v := v.1) (k := q.2) rfl, turnBy_turnBy]
      exact hσ ⟨q.1.1.1, q.1.2⟩
    · have ha : (directionMap a : Quotient S.fibres) ∈ range j := ⟨v.1, hav.symm⟩
      exact (turnBy_quarter_injective (congrArg Prod.snd
        (hψ.isTube.isOpenEmbedding.injective (hk ⟨a, ha⟩ _ hav)))).symm
  · have hq : Continuous fun q : U × Bool => σ ⟨q.1.1.1, q.1.2⟩ := hσc.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
    refine (((hψ.isTube.isOpenEmbedding.continuous.comp ((continuous_fst.comp hq).prodMk
      (continuous_turnBy.comp (continuous_snd.prodMk continuous_const)))).subtype_mk _).prodMk
      (continuous_turnBy.comp (continuous_snd.prodMk (continuous_snd.comp hq)))).subtype_mk _

/-- The two quarter points over a point. -/
theorem exists_pair {b : Quotient S.fibres} (hb : b ∈ R) :
    ∃ x : directions S T R s, (directionMap x : Quotient S.fibres) = b := by
  obtain ⟨ψ, j, hψ, hj0⟩ := hs.exists_disc hb
  exact ⟨⟨_, turnBy_mem_directions hψ 0 true⟩, (hψ.fibreMk_eq _).trans hj0⟩

/-- The other direction over a base point has the inverse coordinate. -/
theorem dirCoord_of_ne {x x' : directions S T R s} (h : directionMap x = directionMap x')
    (hne : x ≠ x') (u : Circle) : dirCoord x' u = dirCoord x u⁻¹ := by
  obtain ⟨ψ, j, hψ, hj0⟩ := hs.exists_disc (directionMap x).2
  obtain ⟨k, hk⟩ := hs.exists_eq_turnBy hψ (x := x) (v := 0) hj0.symm
  obtain ⟨k', hk'⟩ := hs.exists_eq_turnBy hψ (x := x') (v := 0) (by rw [← h]; exact hj0.symm)
  rw [hs.dirCoord_disc hψ hk', hs.dirCoord_disc hψ hk]
  have : k ≠ k' := fun e => hne (Subtype.ext (by rw [hk, hk', e]))
  cases k <;> cases k' <;> simp_all [turnBy]

end IsRoundSection

/-- Round tubes for a section exist. -/
theorem exists_isRoundSection (hM : TopManifold.boundary 3 M = ∅)
    (hR : IsOpen R) (hRreg : R ⊆ S.regularPart)
    (hsc : ContinuousOn s R) (hsmk : ∀ b ∈ R, S.fibreMk (s b) = b) :
    ∃ T, IsRoundSection S T R s := by
  obtain ⟨T, h1, h2, h3⟩ := S.exists_round_tubes hM
  exact ⟨T, h1, h2, h3, hR, hRreg, hsc, hsmk⟩

end NormalSurfaces.SeifertClass
