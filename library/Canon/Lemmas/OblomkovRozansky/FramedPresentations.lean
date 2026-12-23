/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FrameMinors
import Canon.Lemmas.OblomkovRozansky.GeneratorLoci
import Canon.Lemmas.OblomkovRozansky.InvariantFrame
import Canon.Lemmas.OblomkovRozansky.LocusSpace
import Canon.Lemmas.OblomkovRozansky.ProductPresentations

/-!
# Presentations on framed configurations and invariant subsets

Invariant functions presenting a subset of the configurations present the configurations over it
among those with a framing vector, and a relative presentation is one inside the smaller space.
Any equations of the unit present its locus among the common zeros of the others.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.framedLocus`: the framed configurations over an invariant subset.
* `OblomkovRozansky.framedSection`, `MatrixFactorization.StrongSection.restrict`: sections.

## Main results

* `OblomkovRozansky.isRelativePresentation_framed`,
  `MatrixFactorization.IsRelativePresentation.restrict`.
* `OblomkovRozansky.isRelativePresentation_unitRows`.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- A section on an invariant subset. -/
def StrongSection.restrict (γ : StrongSection S) (Z : SubMulAction (EquivGroup G n ℓ) S.Point)
    [Fact (S.IsClosedLocus Z)] : StrongSection (S.restrictSpace Z) where
  copy := γ.copy
  right := γ.right
  toFun z := γ.toFun z.1
  equivariant h z := γ.equivariant h z.1
  regular a ha := ⟨_, γ.regular a ha, rfl⟩
  right_regular := γ.right_regular

/-- An invariant function on an invariant subset. -/
def BorelSpace.restrictInvariant (Z : SubMulAction (EquivGroup G n ℓ) S.Point)
    [Fact (S.IsClosedLocus Z)] (a : S.leftInvariants) : (S.restrictSpace Z).leftInvariants :=
  ⟨fun z => (a : S.Point → ℂ) z.1, ⟨_, a.2.1, rfl⟩, fun g z => a.2.2 g z.1⟩

/-- **A relative presentation inside the subset**, given a section. -/
theorem IsRelativePresentation.restrict (γ : StrongSection S)
    {Z₁ Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point} [Fact (S.IsClosedLocus Z₁)] {ι : Type}
    [Fintype ι] [LinearOrder ι] {row : ι → S.leftInvariants}
    (hP : IsRelativePresentation S Z₁ Z₂ row) :
    IsRelativePresentation (S.restrictSpace Z₁) ⊤ ((S.inclusion Z₁).preimageLocus Z₂)
      fun i => BorelSpace.restrictInvariant Z₁ (row i) where
  le := le_top
  vanishes i z hz := hP.vanishes i z.1 hz
  exact j c hsupp hzero hcyc := by
    classical
    choose b hb using fun A => γ.exists_eq_on (Z := Z₁) (c A).2
    have hc : ∀ A (z : Z₁), ((if A.card = j then b A else 0 : S.leftInvariants) : S.Point → ℂ)
        z.1 = (c A).1 z := fun A z => by
      split_ifs with h
      · exact hb A z
      · rw [hsupp A h]
        rfl
    obtain ⟨y, hy, hyc⟩ := hP.exact j (fun A => if A.card = j then b A else 0)
      (fun A hA => if_neg hA) (fun hj z hz => (hc ∅ ⟨z, hP.le hz⟩).trans (hzero hj _ hz))
      fun hj z hz A' hA' => by
        simpa only [funext fun A => hc A ⟨z, hz⟩, BorelSpace.restrictInvariant] using
          hcyc hj ⟨z, hz⟩ trivial A' hA'
    exact ⟨fun A => BorelSpace.restrictInvariant Z₁ (y A),
      fun A hA => Subtype.ext (funext fun z => by simp [BorelSpace.restrictInvariant, hy A hA]),
      fun z _ A' hA' => (hyc z.1 z.2 A' hA').trans (hc A' z)⟩

end MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- The framed configurations over an invariant subset of the configurations. -/
def framedLocus (Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n ℓ) (configurationSpace n ℓ).Point) :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n ℓ) (framedSpace n ℓ).Point where
  carrier := {z | z.config ∈ Z}
  smul_mem' h z hz := Z.smul_mem h (x := z.config) hz

instance {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n ℓ) (configurationSpace n ℓ).Point}
    [hZ : Fact ((configurationSpace n ℓ).IsClosedLocus Z)] :
    Fact ((framedSpace n ℓ).IsClosedLocus (framedLocus Z)) :=
  ⟨fun z h => hZ.out z.config fun _ ha h0 => h _ (config_mem_framedRing ha) fun _ hy => h0 _ hy⟩

/-- The group coordinate `g_k` of a framed configuration. -/
def framedSection (k : Fin ℓ) : StrongSection (framedSpace n ℓ) where
  copy := k
  right := (borelSubgroup n).subtype
  toFun z := z.config.g k
  equivariant _ _ := rfl
  regular a ha := config_mem_framedRing ((coordinateSection k).regular a ha)
  right_regular := (coordinateSection (n := n) k).right_regular

theorem config_mem_leftInvariants (a : (configurationSpace n ℓ).leftInvariants) :
    (fun z : FramedPoint n ℓ => a.1 z.config) ∈ (framedSpace n ℓ).leftInvariants :=
  ⟨config_mem_framedRing a.2.1, fun g z => a.2.2 g z.config⟩

/-- An invariant function of the configuration. -/
def framedInvariant (a : (configurationSpace n ℓ).leftInvariants) :
    (framedSpace n ℓ).leftInvariants :=
  ⟨_, config_mem_leftInvariants a⟩

/-- The vector of a framed configuration in the frame of a copy. -/
def sectionVec (k : Fin ℓ) (z : FramedPoint n ℓ) : Fin n → ℂ :=
  ((z.config.g k)⁻¹).val *ᵥ z.v

theorem sectionVec_mem (k : Fin ℓ) (i : Fin n) :
    (fun z : FramedPoint n ℓ => sectionVec k z i) ∈ (framedSpace n ℓ).leftInvariants := by
  refine ⟨?_, fun g z => ?_⟩
  · have hgi : ∀ j, (fun z : ConfigPoint n ℓ => ((z.g k)⁻¹).val i j) ∈ configRing n ℓ := fun j => by
      simpa [Matrix.coe_units_inv] using
        matrixInv_mem (g_mem_configRing k) (detInv_mem_configRing k) i j
    convert Subalgebra.sum_mem (framedRing n ℓ) (t := Finset.univ) fun (j : Fin n) _ =>
      mul_mem (config_mem_framedRing (hgi j)) (v_mem_framedRing (ℓ := ℓ) j) using 1
    funext z
    simp [sectionVec, mulVec, dotProduct, Finset.sum_apply]
  · refine congrFun ?_ i
    show (((((g, 1, 1) : EquivGroup _ n ℓ) • z.config).g k)⁻¹).val *ᵥ
      ((((g, 1, 1) : EquivGroup _ n ℓ).2.2.1 : ℂ) • g.val *ᵥ z.v) = sectionVec k z
    simp [sectionVec, smul_g, mulVec_mulVec, Matrix.mul_assoc]

/-- The point with given configuration and vector in the frame of a copy. -/
def sectionGlue (k : Fin ℓ) (w : (configurationSpace n ℓ).Point) (f : Fin n → ℂ) :
    FramedPoint n ℓ :=
  ⟨w, (ConfigPoint.g w k).val *ᵥ f⟩

theorem sectionGlue_sectionVec (k : Fin ℓ) (z : FramedPoint n ℓ) :
    sectionGlue k z.config (sectionVec k z) = z := by
  refine FramedPoint.ext rfl ?_
  show (z.config.g k).val *ᵥ (((z.config.g k)⁻¹).val *ᵥ z.v) = z.v
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

/-- An invariant function at a glued point is a sum of products. -/
theorem exists_sectionGlue_eq_sum (k : Fin ℓ) (c : (framedSpace n ℓ).leftInvariants) :
    ∃ (m : ℕ) (a : Fin m → (configurationSpace n ℓ).leftInvariants)
      (b : Fin m → (Fin n → ℂ) → ℂ),
      (∀ i, (fun z => b i (sectionVec k z)) ∈ (framedSpace n ℓ).leftInvariants) ∧
        ∀ w f, c.1 (sectionGlue k w f) = ∑ i, (a i).1 w * b i f := by
  let P := (configurationSpace n ℓ).Point × (Fin n → ℂ)
  let M : Submonoid (P → ℂ) :=
    { carrier := {h | ∃ (a : (configurationSpace n ℓ).leftInvariants) (b : (Fin n → ℂ) → ℂ),
        (fun z => b (sectionVec k z)) ∈ (framedSpace n ℓ).leftInvariants ∧
          h = fun p => a.1 p.1 * b p.2}
      one_mem' := ⟨1, 1, one_mem _, funext fun p => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
        exact ⟨a * a', b * b', mul_mem hb hb', funext fun p => by simp; ring⟩ }
  let e : (FramedPoint n ℓ → ℂ) →ₐ[ℂ] (P → ℂ) :=
    AlgHom.pi fun p => Pi.evalAlgHom ℂ _ (sectionGlue k (framePoint k p.1) p.2)
  have h : framedRing n ℓ ≤ (Algebra.adjoin ℂ (M : Set (P → ℂ))).comap e := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · refine Algebra.subset_adjoin
        ⟨(coordinateSection k).retraction ⟨a, ha⟩, 1, one_mem _, funext fun p => ?_⟩
      simp [e, sectionGlue, framePoint]
    · refine Algebra.subset_adjoin ⟨1, fun f => f i, sectionVec_mem k i, funext fun p => ?_⟩
      simp [e, sectionGlue, framePoint_g]
  have hc : e c.1 ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (M : Set (P → ℂ))) := h c.2.1
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.mem_span_set'] at hc
  obtain ⟨m, t, g, hg⟩ := hc
  choose a b hb hab using fun i => (g i).2
  refine ⟨m, fun i => t i • a i, b, hb, fun w f => ?_⟩
  have hfix : c.1 (sectionGlue k (framePoint k w) f) = c.1 (sectionGlue k w f) := by
    refine Eq.trans ?_ (c.2.2 (ConfigPoint.g w k)⁻¹ (sectionGlue k w f))
    refine congrArg c.1 (FramedPoint.ext ?_ ?_)
    · show (coordinateSection k).frameInv w • w = _
      rfl
    · show (ConfigPoint.g (framePoint k w) k).val *ᵥ f = ((1 : ℂˣ) : ℂ) •
        ((ConfigPoint.g w k)⁻¹).val *ᵥ ((ConfigPoint.g w k).val *ᵥ f)
      simp [framePoint_g, mulVec_mulVec]
  rw [← hfix]
  refine (congrFun hg (w, f)).symm.trans ?_
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [hab i, mul_assoc]

/-- **Presentations lift to the framed configurations.** -/
theorem isRelativePresentation_framed (k : Fin ℓ) {ι : Type} [Fintype ι] [LinearOrder ι]
    {Z₁ Z₂ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n ℓ) (configurationSpace n ℓ).Point}
    {row : ι → (configurationSpace n ℓ).leftInvariants}
    (hP : IsRelativePresentation (configurationSpace n ℓ) Z₁ Z₂ row) :
    IsRelativePresentation (framedSpace n ℓ) (framedLocus Z₁) (framedLocus Z₂)
      fun i => framedInvariant (row i) :=
  hP.product (S := framedSpace n ℓ) FramedPoint.config (sectionVec k) (sectionGlue k) Set.univ
    config_mem_leftInvariants (fun _ hz => ⟨hz, trivial⟩) (fun _ hz => ⟨hP.le hz, hz⟩)
    (fun _ hw _ _ => hw) (fun _ hw _ _ => hw) (fun _ z _ => by rw [sectionGlue_sectionVec])
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (exists_sectionGlue_eq_sum k)

/-! ### The equations of the unit -/

/-- The coordinate in the frame of the first copy of an equation of the unit. -/
def frameRootVar (a : Root n 2) : FrameVar n (0 : Fin 2) :=
  if a.copy = 0 then .inl (a.col, a.row) else .inr (.inl (⟨1, one_ne_zero⟩, a.col, a.row))

theorem frameRootVar_injective : Function.Injective (frameRootVar (n := n)) := fun a b h => by
  unfold frameRootVar at h
  rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.1 ⟨b.copy, rfl⟩ with hb | hb <;>
    simp [ha, hb] at h <;> exact Root.ext (ha.trans hb.symm) h.2 h.1

theorem frameHom_frameRootVar (a : Root n 2) (z : (configurationSpace n 2).Point) :
    (frameHom n 0 (X (frameRootVar a))).1 z = unitRow a z := by
  rw [frameHom_apply, eval_X]
  rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with ha | ha
  · simp [frameRootVar, unitRow, ha, coordValue, FrameVar.toConfig, framePoint_X, framedX]
  · simp [frameRootVar, unitRow, ha, coordValue, FrameVar.toConfig, framePoint_g, transition]

theorem frameGVar_notMem_range_frameRootVar (k : Fin 2) (hk : k ≠ 0) (i : Fin n) :
    frameGVar (0 : Fin 2) hk i i ∉ Set.range frameRootVar := by
  rintro ⟨a, ha⟩
  rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with hc | hc <;>
    simp [frameRootVar, frameGVar, hc] at ha
  exact a.row_lt_col.ne (ha.2.2.trans ha.2.1.symm)

/-- **Any equations of the unit present its locus among the zeros of the others.** -/
theorem isRelativePresentation_unitRows {ι : Type} [Fintype ι] [LinearOrder ι]
    {r : ι → Root n 2} (hr : Function.Injective r)
    {Z₁ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    (hZ₁ : ∀ z, z ∈ Z₁ ↔ ∀ a ∉ Set.range r, unitRow a z = 0) :
    IsRelativePresentation (configurationSpace n 2) Z₁ (unitLocus n)
      fun i => ⟨unitRow (r i), unitRow_mem (r i)⟩ := by
  classical
  let l : List ι := Finset.univ.toList
  let L : List (Root n 2) := (Finset.univ.filter fun a => a ∉ Set.range r).toList
  have hL : ∀ a, a ∈ L ↔ a ∉ Set.range r := fun a => by simp [L]
  have hn : ((L ++ l.map r).map frameRootVar).Nodup :=
    (List.nodup_append.2 ⟨Finset.nodup_toList _, (Finset.nodup_toList _).map hr,
      fun a ha b hb => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
        rintro rfl
        exact (hL _).1 ha ⟨i, rfl⟩⟩).map frameRootVar_injective
  have hsub : ∀ L' : List (Root n 2), {v | v ∈ L'.map frameRootVar} ⊆ Set.range frameRootVar :=
    fun L' v hv => let ⟨a, _, ha⟩ := List.mem_map.1 hv; ⟨a, ha⟩
  have hU : CutsOutRegularly (frameDet n (0 : Fin 2)) ((L.map frameRootVar).map X) :=
    cutsOutRegularly_variables (List.Nodup.sublist
      ((List.sublist_append_left _ _).map _) hn) (killVars_frameDet_ne_zero fun k hk i h =>
          frameGVar_notMem_range_frameRootVar k hk i (hsub _ h))
  refine (isInvariantCoordinates_frameHom n (0 : Fin 2)).isRelativePresentation_of_cutsOutRegularly
    hU (l := l) (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i))
    (E := fun i => X (frameRootVar (r i))) ?_ (fun i => ?_) (fun z => ?_) fun z => ?_
  · have h :=
      cutsOutRegularly_variables hn (killVars_frameDet_ne_zero fun k hk i h =>
          frameGVar_notMem_range_frameRootVar k hk i (hsub _ h))
    simpa [List.map_map, Function.comp_def] using h
  · exact Associated.of_eq (Subtype.ext (funext fun z => frameHom_frameRootVar (r i) z))
  · rw [hZ₁]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hL]
    exact forall₂_congr fun a _ => by rw [frameHom_frameRootVar]
  · rw [mem_unitLocus, hZ₁]
    refine ⟨fun h => ⟨fun a _ => h a, fun i => h (r i)⟩, fun h a => ?_⟩
    by_cases ha : a ∈ Set.range r
    · obtain ⟨i, rfl⟩ := ha
      exact h.2 i
    · exact h.1 a ha

end OblomkovRozansky
