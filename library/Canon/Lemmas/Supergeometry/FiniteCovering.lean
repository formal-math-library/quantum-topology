import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal
import Canon.Lemmas.Supergeometry.LocalSections

/-!
# Families on finite coverings

The sections of a family of topological vector spaces on a finite covering of the parameter space
form a family again.

## Main definitions

* `Supermanifold.FiniteCovering S`: the finite coverings of `S`.
* `Supermanifold.FiniteCovering.sheaf M A`: the sections of the family `A` on the covering `M`.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

open ModuleSheaf

/-- A finite covering of `S`, given by its fibres and its continuous sections. -/
structure FiniteCovering (S : Supermanifold.{0}) where
  /-- The fibre over a point. -/
  fibre : S.space → Type
  /-- A section over an open set is continuous. -/
  IsSection : ∀ {U : Opens S.space}, (∀ s : U, fibre s) → Prop
  isSection_restrict : ∀ {U V : Opens S.space} (h : U ≤ V) {σ : ∀ s : V, fibre s}, IsSection σ →
    IsSection fun s : U => σ ⟨s, h s.2⟩
  eq_near : ∀ {U : Opens S.space} {σ τ : ∀ s : U, fibre s}, IsSection σ → IsSection τ →
    ∀ s, σ s = τ s → ∃ W : Opens S.space, s.1 ∈ W ∧ ∀ t : U, t.1 ∈ W → σ t = τ t
  exists_frame : ∀ s, ∃ V : Opens S.space, s ∈ V ∧ ∃ (n : ℕ) (σ : Fin n → ∀ t : V, fibre t),
    (∀ i, IsSection (σ i)) ∧ ∀ t, Function.Bijective fun i => σ i t

namespace FiniteCovering

variable {S : Supermanifold.{0}} (M : FiniteCovering S) (A : ModuleSheaf S)

/-- The continuous sections over an open set. -/
def Section (U : Opens S.space) : Type := {σ : ∀ s : U, M.fibre s // M.IsSection σ}

variable {M} in
/-- The restriction of a section. -/
def Section.restrict {U V : Opens S.space} (σ : M.Section V) (h : U ≤ V) : M.Section U :=
  ⟨fun s => σ.1 ⟨s, h s.2⟩, M.isSection_restrict h σ.2⟩

theorem exists_sections (s : S.space) : ∃ V : Opens S.space, s ∈ V ∧ ∃ (n : ℕ)
    (e : Fin n → M.Section V), ∀ t, Function.Bijective fun i => (e i).1 t := by
  obtain ⟨V, hV, n, e, he, h⟩ := M.exists_frame s
  exact ⟨V, hV, n, fun i => ⟨e i, he i⟩, h⟩

/-- The sections over the open subsets of an open set. -/
abbrev Index (U : Opens S.space) : Type := Σ V : {V : Opens S.space // V ≤ U}, M.Section V.1

/-- The sections of `A` on the covering: sections of `A` on the domains of all sections of the
covering, compatible with restriction. -/
def values (U : Opens S.space) : Submodule ℝ (∀ j : M.Index U, A.sections j.1.1) where
  carrier := {x | ∀ (V V' : {V : Opens S.space // V ≤ U}) (h : V'.1 ≤ V.1) (σ : M.Section V.1),
    A.restrict h (x ⟨V, σ⟩) = x ⟨V', σ.restrict h⟩}
  add_mem' hx hy V V' h σ := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx V V' h σ) (hy V V' h σ))
  zero_mem' _ _ _ _ := map_zero _
  smul_mem' c _ hx V V' h σ := (map_smul _ c _).trans (congrArg (c • ·) (hx V V' h σ))

theorem isClosed_values (U : Opens S.space) :
    IsClosed (M.values A U : Set (∀ j : M.Index U, A.sections j.1.1)) := by
  simp only [values, ofPred_forall, Submodule.coe_set_mk, AddSubmonoid.coe_set_mk,
    AddSubsemigroup.coe_set_mk]
  exact isClosed_iInter fun V => isClosed_iInter fun V' => isClosed_iInter fun h =>
    isClosed_iInter fun σ => isClosed_eq ((A.continuous_restrict h).comp (continuous_apply _))
      (continuous_apply _)

instance (U : Opens S.space) : Module (S.functions U) (M.values A U) where
  smul a x := ⟨fun j => S.restrict j.1.2 a • x.1 j, fun V V' h σ => by
    rw [A.restrict_smul, S.restrict_restrict, x.2 V V' h σ]⟩
  one_smul x := Subtype.ext (funext fun j =>
    (congrArg (· • x.1 j) (map_one (S.restrict j.1.2).toAlgHom)).trans (one_smul _ _))
  mul_smul a b x := Subtype.ext (funext fun j =>
    (congrArg (· • x.1 j) (map_mul (S.restrict j.1.2).toAlgHom a b)).trans (mul_smul _ _ _))
  smul_zero a := Subtype.ext (funext fun j => smul_zero _)
  smul_add a x y := Subtype.ext (funext fun j => smul_add _ _ _)
  add_smul a b x := Subtype.ext (funext fun j =>
    (congrArg (· • x.1 j) (map_add (S.restrict j.1.2).toAlgHom a b)).trans (add_smul _ _ _))
  zero_smul x := Subtype.ext (funext fun j =>
    (congrArg (· • x.1 j) (map_zero (S.restrict j.1.2).toAlgHom)).trans (zero_smul _ _))

variable {M A} in
/-- A section of `A` on the covering is given by its restrictions to an open cover of the base. -/
theorem existsUnique_value {ι : Type} {U : ι → Opens S.space} {x : ∀ i, M.values A (U i)}
    (hx : ∀ i j (V : Opens S.space) (hi : V ≤ U i) (hj : V ≤ U j) (σ : M.Section V),
      (x i).1 ⟨⟨V, hi⟩, σ⟩ = (x j).1 ⟨⟨V, hj⟩, σ⟩) {V : Opens S.space} (hV : V ≤ iSup U)
    (σ : M.Section V) : ∃! a : A.sections V, ∀ i (W : Opens S.space) (h : W ≤ V) (hi : W ≤ U i),
      A.restrict h a = (x i).1 ⟨⟨W, hi⟩, σ.restrict h⟩ := by
  refine A.existsUnique_of_near (P := fun W hW a => ∀ i (W' : Opens S.space) (h : W' ≤ W)
    (hi : W' ≤ U i), A.restrict h a = (x i).1 ⟨⟨W', hi⟩, σ.restrict (h.trans hW)⟩)
    (fun h hW a ha i W' h' hi => ?_) (fun a ha i W hW hi => ?_) fun s hs => ?_
  · rw [A.restrict_restrict]
    exact ha i W' _ hi
  · refine A.ext_near fun s hs => ?_
    obtain ⟨W', h', hs', ha'⟩ := ha s (hW hs)
    refine ⟨W ⊓ W', inf_le_left, ⟨hs, hs'⟩, ?_⟩
    have h₁ := ha' i (W ⊓ W') inf_le_right (inf_le_left.trans hi)
    rw [A.restrict_restrict] at h₁ ⊢
    exact h₁.trans ((x i).2 ⟨W, hi⟩ ⟨W ⊓ W', inf_le_left.trans hi⟩ inf_le_left
      (σ.restrict hW)).symm
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV hs)
    refine ⟨V ⊓ U i, inf_le_left, ⟨hs, hi⟩, ⟨(x i).1 ⟨⟨_, inf_le_right⟩, σ.restrict inf_le_left⟩,
      fun j W h hj => ?_⟩, fun W h a b ha hb => ?_⟩
    · exact ((x i).2 ⟨V ⊓ U i, inf_le_right⟩ ⟨W, h.trans inf_le_right⟩ h _).trans
        (hx i j W _ hj _)
    · have h₁ := ha i W le_rfl (h.trans inf_le_right)
      have h₂ := hb i W le_rfl (h.trans inf_le_right)
      rw [A.restrict_refl] at h₁ h₂
      exact h₁.trans h₂.symm

variable {M A} in
/-- The restriction of sections of `A` on the covering to an open set of the base. -/
def restrictValues {U V : Opens S.space} (h : U ≤ V) : M.values A V →ₗ[ℝ] M.values A U where
  toFun x := ⟨fun j => x.1 ⟨⟨j.1.1, j.1.2.trans h⟩, j.2⟩,
    fun V V' h' σ => x.2 ⟨V.1, V.2.trans h⟩ ⟨V'.1, V'.2.trans h⟩ h' σ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_value {U : Opens S.space} (j : M.Index U) :
    Continuous fun x : M.values A U => x.1 j :=
  (continuous_apply j).comp continuous_subtype_val

theorem continuous_restrictValues {U V : Opens S.space} (h : U ≤ V) :
    Continuous (restrictValues (M := M) (A := A) h) :=
  continuous_induced_rng.2 (continuous_pi fun _ => M.continuous_value A _)

/-- The sections of a family on a finite covering, as a family over the base. -/
def sheaf : ModuleSheaf S where
  sections U := M.values A U
  isScalarTower U := ⟨fun c a x => Subtype.ext (funext fun j =>
    (congrArg (· • x.1 j) (map_smul (S.restrict j.1.2).toAlgHom c a)).trans (smul_assoc _ _ _))⟩
  isUniformAddGroup U := inferInstanceAs (IsUniformAddGroup (M.values A U).toAddSubgroup)
  completeSpace U := (M.isClosed_values A U).completeSpace_coe
  locallyConvexSpace U := .induced ((M.values A U).subtype)
  continuous_smul U := by
    let (V : Opens S.space) := functionsTopology S V
    refine continuous_induced_rng.2 (continuous_pi fun j => ?_)
    exact (A.continuous_smul j.1.1).comp
      ((((functionsSheaf S).continuous_restrict j.1.2).comp continuous_fst).prodMk
        ((M.continuous_value A j).comp continuous_snd))
  parity U :=
    { toFun := fun x => ⟨fun j => A.parity _ (x.1 j), fun V V' h σ => by
        rw [A.restrict_parity, x.2 V V' h σ]⟩
      map_add' := fun x y => Subtype.ext (funext fun j => map_add _ _ _)
      map_smul' := fun c x => Subtype.ext (funext fun j => map_smul _ _ _) }
  parity_parity U x := Subtype.ext (funext fun j => A.parity_parity _ _)
  parity_smul U a x := Subtype.ext (funext fun j => (A.parity_smul _ _ _).trans
    (congrArg (· • A.parity _ (x.1 j)) ((S.restrict j.1.2).map_parity a).symm))
  continuous_parity U := continuous_induced_rng.2 (continuous_pi fun j =>
    (A.continuous_parity _).comp (M.continuous_value A j))
  restrict := restrictValues
  restrict_refl U x := rfl
  restrict_restrict h h' x := rfl
  restrict_smul h a x := Subtype.ext (funext fun j =>
    congrArg (· • x.1 ⟨⟨j.1.1, j.1.2.trans h⟩, j.2⟩) (S.restrict_restrict j.1.2 h a).symm)
  restrict_parity h x := rfl
  continuous_restrict h := M.continuous_restrictValues A h
  glue U x hx := by
    have hx' : ∀ i j (V : Opens S.space) (hi : V ≤ U i) (hj : V ≤ U j) (σ : M.Section V),
        (x i).1 ⟨⟨V, hi⟩, σ⟩ = (x j).1 ⟨⟨V, hj⟩, σ⟩ := fun i j V hi hj σ =>
      congrFun (congrArg Subtype.val (hx i j)) ⟨⟨V, le_inf hi hj⟩, σ⟩
    choose y hy hu using fun j : M.Index (iSup U) => existsUnique_value hx' j.1.2 j.2
    refine ⟨⟨y, fun V V' h σ => hu ⟨V', σ.restrict h⟩ _ fun i W h' hi => ?_⟩,
      fun i => Subtype.ext (funext fun j => ?_), fun z hz => Subtype.ext (funext fun j => hu j _
        fun i W h hi => ?_)⟩
    · rw [A.restrict_restrict]
      exact hy ⟨V, σ⟩ i W _ hi
    · have h := hy ⟨⟨j.1.1, j.1.2.trans (le_iSup U i)⟩, j.2⟩ i j.1.1 le_rfl j.1.2
      rw [A.restrict_refl] at h
      exact h
    · exact (z.2 j.1 ⟨W, h.trans j.1.2⟩ h j.2).trans
        (congrFun (congrArg Subtype.val (hz i)) ⟨⟨W, hi⟩, j.2.restrict h⟩)
  isInducing_restrict {κ} U := by
    have hc : Continuous fun (y : M.values A (iSup U)) (i : κ) => restrictValues (le_iSup U i) y :=
      continuous_pi fun i => M.continuous_restrictValues A _
    refine ⟨le_antisymm hc.le_induced (continuous_id_iff_le.1 ?_)⟩
    let := TopologicalSpace.induced (fun (y : M.values A (iSup U)) (i : κ) =>
      restrictValues (le_iSup U i) y) inferInstance
    refine continuous_induced_rng.2 (continuous_pi fun j => ?_)
    refine A.continuous_of_near fun s hs => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (j.1.2 hs)
    refine ⟨j.1.1 ⊓ U i, inf_le_left, ⟨hs, hi⟩, Continuous.congr (((M.continuous_value A
      ⟨⟨_, inf_le_right⟩, j.2.restrict inf_le_left⟩).comp (continuous_apply i)).comp
        continuous_induced_dom) fun y => ?_⟩
    exact (y.2 j.1 ⟨j.1.1 ⊓ U i, inf_le_left.trans j.1.2⟩ inf_le_left j.2).symm

variable {M A}

/-- The value at a section of the covering. -/
def value {U V : Opens S.space} (h : V ≤ U) (σ : M.Section V) :
    (M.sheaf A).sections U →ₗ[ℝ] A.sections V where
  toFun x := x.1 ⟨⟨V, h⟩, σ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_value' {U V : Opens S.space} (h : V ≤ U) (σ : M.Section V) :
    Continuous (value (A := A) h σ) :=
  M.continuous_value A _

theorem ext_value {U : Opens S.space} {x y : (M.sheaf A).sections U}
    (h : ∀ (V : Opens S.space) (h : V ≤ U) (σ : M.Section V), value h σ x = value h σ y) : x = y :=
  Subtype.ext (funext fun j => h j.1.1 j.1.2 j.2)

theorem value_smul {U V : Opens S.space} (h : V ≤ U) (σ : M.Section V) (a : S.functions U)
    (x : (M.sheaf A).sections U) : value h σ (a • x) = S.restrict h a • value h σ x :=
  rfl

theorem value_parity {U V : Opens S.space} (h : V ≤ U) (σ : M.Section V)
    (x : (M.sheaf A).sections U) :
    value h σ ((M.sheaf A).parity U x) = A.parity V (value h σ x) :=
  rfl

theorem value_restrict {U U' V : Opens S.space} (h : V ≤ U) (h' : U ≤ U') (σ : M.Section V)
    (x : (M.sheaf A).sections U') :
    value h σ ((M.sheaf A).restrict h' x) = value (h.trans h') σ x :=
  rfl

theorem restrict_value {U V W : Opens S.space} (h : V ≤ U) (h' : W ≤ V) (σ : M.Section V)
    (x : (M.sheaf A).sections U) :
    A.restrict h' (value h σ x) = value (h'.trans h) (σ.restrict h') x :=
  x.2 ⟨V, h⟩ ⟨W, h'.trans h⟩ h' σ

end FiniteCovering

end Supermanifold

end
