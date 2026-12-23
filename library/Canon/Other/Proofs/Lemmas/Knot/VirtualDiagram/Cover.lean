import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Complexity
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Coverings of diagrams by labelled edges

Labels of the edges in a group `Γ` give, for each action of `Γ`, a diagram on the product of the
points with the acted set. The labels are flat when their product round each face is one, said by
a function of the ends that they shift along faces. A pairing fits the labels when the intersection
numbers of cycles of the covering are those of their values under a cocycle of `Γ`.
-/

noncomputable section

open Function

namespace Canon

/-- A function of a group and an acted set that adds along products: a crossed homomorphism. -/
def IsActionCocycle {Γ Ω A : Type*} [Mul Γ] [SMul Γ Ω] [Add A] (Φ : Γ → Ω → A) : Prop :=
  ∀ γ δ ω, Φ (γ * δ) ω = Φ γ (δ • ω) + Φ δ ω

namespace IsActionCocycle

variable {Γ Ω A : Type*} [Group Γ] [MulAction Γ Ω] [AddCommGroup A] {Φ : Γ → Ω → A}
  (hΦ : IsActionCocycle Φ)

include hΦ

lemma one (ω : Ω) : Φ 1 ω = 0 := by
  have := hΦ 1 1 ω
  rw [mul_one, one_smul] at this
  exact left_eq_add.1 this

lemma inv (γ : Γ) (ω : Ω) : Φ γ⁻¹ ω = -Φ γ (γ⁻¹ • ω) := by
  have := hΦ γ γ⁻¹ ω
  rw [mul_inv_cancel, hΦ.one] at this
  rw [eq_neg_iff_add_eq_zero, add_comm, ← this]

end IsActionCocycle

namespace PairedPoints

variable {P : Type*} (G : PairedPoints P) (τ : Equiv.Perm P)

/-- A flow on the ends that is kept by the step along faces gives a cycle with intersection
number zero against every cycle. -/
theorem faceFlow_mem {v : P × Bool →₀ ℚ} (hv : ∀ s, v (G.face τ s) = v s) :
    Finsupp.linearCombination ℚ (edgeChain τ) v ∈ G.cycles τ ∧
      ∀ z ∈ G.cycles τ, G.inter τ (Finsupp.linearCombination ℚ (edgeChain τ) v) z = 0 := by
  have shift : ∀ g : P × Bool → ℚ,
      ∑ s ∈ v.support, v s * (g s - g (G.face τ s)) = 0 := fun g => by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    refine (Finset.sum_bij' (fun s _ => G.face τ s) (fun s _ => (G.face τ).symm s) ?_ ?_ ?_ ?_ ?_).symm
    · intro s hs; rwa [Finsupp.mem_support_iff, hv, ← Finsupp.mem_support_iff]
    · intro s hs
      rw [Finsupp.mem_support_iff] at hs ⊢
      rwa [← hv, Equiv.apply_symm_apply]
    · intros; exact Equiv.symm_apply_apply _ _
    · intros; exact Equiv.apply_symm_apply _ _
    · intros; rw [hv]
  have hlin : ∀ L : (P →₀ ℚ) →ₗ[ℚ] ℚ, L (Finsupp.linearCombination ℚ (edgeChain τ) v) =
      ∑ s ∈ v.support, v s * L (edgeChain τ s) := fun L => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine ⟨(G.mem_cycles τ).2 fun y => ?_, fun z hz => ?_⟩
  · rw [hlin]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (shift fun s => G.incidence y s.1)
    rw [netFlow_edgeChain, face_apply]
    congr 2
    simp only [turn]
    split <;> simp [G.incidence_mate]
  · rw [← LinearMap.flip_apply, hlin]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_)
      (shift fun s => G.endTerm τ s z + 2 * outflow τ s z)
    rw [LinearMap.flip_apply, inter_edgeChain, face_apply, G.endTerm_turn τ _ hz, outflow_edgeEnd]
    ring

variable {Γ : Type*} [Group Γ] (ℓ : P → Γ)

/-- The label of the edge at an end, read away from it. -/
def endLabel (s : P × Bool) : Γ := if s.2 then ℓ s.1 else (ℓ (τ.symm s.1))⁻¹

/-- The labels are flat: a function of the ends is shifted by them along the faces. -/
def IsFlat : Prop :=
  ∃ h : P × Bool → Γ, ∀ s, h (G.face τ s) = endLabel τ ℓ s * h s

/-- The labels changed by a function of the points. -/
def gaugeLabel (g : P → Γ) (p : P) : Γ := g (τ p) * ℓ p * (g p)⁻¹

lemma gaugeLabel_gaugeLabel (g g' : P → Γ) :
    gaugeLabel τ (gaugeLabel τ ℓ g) g' = gaugeLabel τ ℓ (g' * g) := by
  funext p
  simp [gaugeLabel, mul_assoc]

@[simp] lemma gaugeLabel_one : gaugeLabel τ ℓ 1 = ℓ := by
  funext p
  simp [gaugeLabel]

lemma endLabel_gaugeLabel (g : P → Γ) (s : P × Bool) :
    endLabel τ (gaugeLabel τ ℓ g) s = g (edgeEnd τ s).1 * endLabel τ ℓ s * (g s.1)⁻¹ := by
  obtain ⟨q, _ | _⟩ := s <;> simp [endLabel, gaugeLabel, mul_assoc]

variable {G τ ℓ}

/-- Flatness does not depend on the gauge. -/
lemma IsFlat.gauge (h : G.IsFlat τ ℓ) {g : P → Γ} (hg : ∀ p, g (G.mate p) = g p) :
    G.IsFlat τ (gaugeLabel τ ℓ g) := by
  obtain ⟨h, hh⟩ := h
  refine ⟨fun s => g s.1 * h s, fun s => ?_⟩
  have : g (G.face τ s).1 = g (edgeEnd τ s).1 := by
    simp only [face_apply, turn]
    split <;> simp [hg]
  simp only [this, hh, endLabel_gaugeLabel, mul_assoc, inv_mul_cancel_left]

variable (G τ ℓ)
variable (Ω : Type*) [MulAction Γ Ω]

/-- The next point in the covering given by the labels. -/
def coverNext : Equiv.Perm (P × Ω) where
  toFun x := (τ x.1, ℓ x.1 • x.2)
  invFun x := (τ.symm x.1, (ℓ (τ.symm x.1))⁻¹ • x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] lemma coverNext_apply (x : P × Ω) : coverNext τ ℓ Ω x = (τ x.1, ℓ x.1 • x.2) := rfl

@[simp] lemma coverNext_symm_apply (x : P × Ω) :
    (coverNext τ ℓ Ω).symm x = (τ.symm x.1, (ℓ (τ.symm x.1))⁻¹ • x.2) := rfl

/-- The covering diagram: each crossing is repeated over every element. -/
def cover : PairedPoints (P × Ω) where
  mate x := (G.mate x.1, x.2)
  over x := G.over x.1
  positive x := G.positive x.1
  mate_mate x := by simp [G.mate_mate]
  over_mate x h := G.over_mate x.1 fun e => h (Prod.ext e rfl)
  positive_mate x := G.positive_mate x.1

variable {Ω}

@[simp] lemma cover_mate (x : P × Ω) : (G.cover Ω).mate x = (G.mate x.1, x.2) := rfl

@[simp] lemma cover_flips (x : P × Ω) : (G.cover Ω).flips x = G.flips x.1 := rfl

/-- Turning in the covering lies over turning in the diagram. -/
lemma cover_turn (s : P × Bool) (ω : Ω) :
    (G.cover Ω).turn ((s.1, ω), s.2) = (((G.turn s).1, ω), (G.turn s).2) := by
  by_cases h : G.mate s.1 = s.1 <;> simp [turn, h]

/-- A step along a face of the covering lies over one of the diagram. -/
lemma cover_face (s : P × Bool) (ω : Ω) :
    (G.cover Ω).face (coverNext τ ℓ Ω) ((s.1, ω), s.2) =
      (((G.face τ s).1, endLabel τ ℓ s • ω), (G.face τ s).2) := by
  obtain ⟨q, _ | _⟩ := s
  · simpa [endLabel] using G.cover_turn (τ.symm q, true) ((ℓ (τ.symm q))⁻¹ • ω)
  · simpa [endLabel] using G.cover_turn (τ q, false) (ℓ q • ω)

variable {A : Type*} [AddCommGroup A] [Module ℚ A]

/-- The value of a flow on the covering under a cocycle. -/
def coverValue (Φ : Γ → Ω → A) : (P × Ω →₀ ℚ) →ₗ[ℚ] A :=
  Finsupp.linearCombination ℚ fun x => Φ (ℓ x.1) x.2

omit [Group Γ] [MulAction Γ Ω] in
@[simp] lemma coverValue_single (Φ : Γ → Ω → A) (x : P × Ω) (r : ℚ) :
    coverValue ℓ Φ (Finsupp.single x r) = r • Φ (ℓ x.1) x.2 := by
  simp [coverValue]

lemma coverValue_edgeChain {Φ : Γ → Ω → A} (hΦ : IsActionCocycle Φ) (s : P × Bool) (ω : Ω) :
    coverValue ℓ Φ (edgeChain (coverNext τ ℓ Ω) ((s.1, ω), s.2)) = Φ (endLabel τ ℓ s) ω := by
  obtain ⟨q, _ | _⟩ := s <;> simp [edgeChain, endLabel, hΦ.inv]

/-- A pairing of the values fits the intersection numbers of the cycles of the covering. -/
def Fits (Φ : Γ → Ω → A) (B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ) : Prop :=
  ∀ a ∈ (G.cover Ω).cycles (coverNext τ ℓ Ω), ∀ b ∈ (G.cover Ω).cycles (coverNext τ ℓ Ω),
    (G.cover Ω).inter (coverNext τ ℓ Ω) a b = B (coverValue ℓ Φ a) (coverValue ℓ Φ b)

variable {G τ ℓ}

/-- Fitting does not depend on the gauge. -/
theorem Fits.gauge {Φ : Γ → Ω → A} {B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ} (h : G.Fits τ ℓ Φ B)
    (hΦ : IsActionCocycle Φ) {g : P → Γ} (hg : ∀ p, g (G.mate p) = g p) :
    G.Fits τ (gaugeLabel τ ℓ g) Φ B := by
  set ℓ' := gaugeLabel τ ℓ g
  let j : P × Ω → P × Ω := fun x => (x.1, (g x.1)⁻¹ • x.2)
  have hj : (G.cover Ω).Embeds (coverNext τ ℓ Ω) (G.cover Ω) (coverNext τ ℓ' Ω) j :=
    { injective := fun x y e => by
        simp only [j, Prod.mk.injEq] at e
        obtain ⟨e₁, e₂⟩ := e
        rw [e₁] at e₂
        exact Prod.ext e₁ (smul_left_cancel _ e₂)
      map_next := fun x => by simp [j, ℓ', gaugeLabel, smul_smul, mul_assoc]
      map_flips := fun x => rfl
      map_mate := fun x => Or.inl (by simp [j, hg]) }
  have hval : ∀ c ∈ (G.cover Ω).cycles (coverNext τ ℓ' Ω),
      coverValue ℓ Φ (Finsupp.mapDomain j c) = coverValue ℓ' Φ c := fun c hc => by
    have := (G.cover Ω).vanishing_of_potential (coverNext τ ℓ' Ω)
      (coverValue ℓ Φ ∘ₗ Finsupp.lmapDomain ℚ ℚ j - coverValue ℓ' Φ)
      (fun x => Φ (g x.1) (j x).2) (fun x => by simp [j, hg]) (fun x => ?_) hc
    · simpa [sub_eq_zero] using this
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, coverValue_single, one_smul, coverNext_apply, j, ℓ', gaugeLabel]
      rw [hΦ (g (τ x.1) * ℓ x.1), hΦ (g (τ x.1)), hΦ.inv]
      simp only [smul_smul, inv_mul_cancel_left, mul_assoc]
      abel
  intro a ha b hb
  rw [← hj.inter_map ha hb, h _ (hj.map_mem_cycles ha) _ (hj.map_mem_cycles hb), hval a ha,
    hval b hb]

variable (G τ)

/-- The relations saying that a generator for each end is shifted along the faces by the
generators for the edges. -/
def faceRelations : Set (FreeGroup (P ⊕ P × Bool)) :=
  Set.range fun s : P × Bool => (FreeGroup.of (Sum.inr (G.face τ s)))⁻¹ *
    endLabel τ (fun p => FreeGroup.of (Sum.inl p)) s * FreeGroup.of (Sum.inr s)

/-- The group of flat labels of a diagram. -/
abbrev FaceGroup : Type _ := PresentedGroup (G.faceRelations τ)

/-- The universal labels. -/
def faceLabel (p : P) : G.FaceGroup τ := PresentedGroup.of (Sum.inl p)

lemma map_endLabel {Γ' : Type*} [Group Γ'] (φ : Γ →* Γ') (s : P × Bool) :
    φ (endLabel τ ℓ s) = endLabel τ (fun p => φ (ℓ p)) s := by
  obtain ⟨q, _ | _⟩ := s <;> simp [endLabel]

/-- The universal labels are flat. -/
theorem isFlat_faceLabel : G.IsFlat τ (G.faceLabel τ) := by
  refine ⟨fun s => PresentedGroup.of (Sum.inr s), fun s => ?_⟩
  have := PresentedGroup.one_of_mem (rels := G.faceRelations τ) ⟨s, rfl⟩
  simp only [map_mul, map_inv, map_endLabel] at this
  rw [← inv_mul_eq_one, ← mul_assoc]
  exact this

/-- Values for the generators of the universal group that obey the relations of the faces come
from a cocycle. -/
theorem exists_cocycle_faceGroup {Ω A : Type*} [MulAction (G.FaceGroup τ) Ω] [AddCommGroup A]
    [Module ℚ A] (c : (P × Ω →₀ ℚ) →ₗ[ℚ] A) (η : (P × Ω) × Bool → A)
    (hη : ∀ s, η ((G.cover Ω).face (coverNext τ (G.faceLabel τ) Ω) s) - η s =
      c (edgeChain (coverNext τ (G.faceLabel τ) Ω) s)) :
    ∃ Φ : G.FaceGroup τ → Ω → A, IsActionCocycle Φ ∧
      ∀ p ω, Φ (G.faceLabel τ p) ω = c (Finsupp.single (p, ω) 1) := by
  set ℓ := G.faceLabel τ
  let gen : P ⊕ P × Bool → Ω → A := Sum.elim
    (fun p ω => c (Finsupp.single (p, ω) 1))
    (fun s ω => η ((s.1, (PresentedGroup.of (Sum.inr s) : G.FaceGroup τ) • ω), s.2))
  let act : P ⊕ P × Bool → Equiv.Perm (Ω × A) := fun x =>
    { toFun := fun y => ((PresentedGroup.of x : G.FaceGroup τ) • y.1, y.2 + gen x y.1)
      invFun := fun y => ((PresentedGroup.of x : G.FaceGroup τ)⁻¹ • y.1,
        y.2 - gen x ((PresentedGroup.of x : G.FaceGroup τ)⁻¹ • y.1))
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  have hlab : ∀ s ω a, endLabel τ (fun p => act (Sum.inl p)) s (ω, a) =
      (endLabel τ ℓ s • ω, a + c (edgeChain (coverNext τ ℓ Ω) ((s.1, ω), s.2))) := by
    rintro ⟨q, _ | _⟩ ω a
    · simp [endLabel, act, gen, edgeChain, ℓ, faceLabel, Equiv.Perm.inv_def, sub_eq_add_neg]
    · simp [endLabel, act, gen, edgeChain, ℓ, faceLabel]
  have hrel : ∀ r ∈ G.faceRelations τ, FreeGroup.lift act r = 1 := by
    rintro _ ⟨s, rfl⟩
    have hmul : endLabel τ ℓ s * PresentedGroup.of (Sum.inr s) =
        (PresentedGroup.of (Sum.inr (G.face τ s)) : G.FaceGroup τ) := by
      have := PresentedGroup.one_of_mem (rels := G.faceRelations τ) ⟨s, rfl⟩
      simp only [map_mul, map_inv, map_endLabel, mul_assoc, inv_mul_eq_one] at this
      exact this.symm
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, map_endLabel, mul_assoc, inv_mul_eq_one]
    refine Equiv.ext fun y => ?_
    obtain ⟨ω, a⟩ := y
    rw [Equiv.Perm.mul_apply]
    simp only [act, gen, Equiv.coe_fn_mk, Sum.elim_inr] at hlab ⊢
    rw [hlab, Prod.mk.injEq, smul_smul, hmul, add_assoc]
    refine ⟨rfl, congrArg (a + ·) ?_⟩
    rw [← hη, G.cover_face τ ℓ s, smul_smul, hmul, add_sub_cancel]
  let ρ : G.FaceGroup τ →* Equiv.Perm (Ω × A) := PresentedGroup.toGroup hrel
  let S : Subgroup (G.FaceGroup τ) :=
    { carrier := {γ | ∃ φ : Ω → A, ∀ ω a, ρ γ (ω, a) = (γ • ω, a + φ ω)}
      one_mem' := ⟨0, fun ω a => by simp⟩
      mul_mem' := fun {γ δ} ⟨φ, hφ⟩ ⟨ψ, hψ⟩ => ⟨fun ω => ψ ω + φ (δ • ω), fun ω a => by
        simp [hφ, hψ, mul_smul, add_assoc]⟩
      inv_mem' := fun {γ} ⟨φ, hφ⟩ => ⟨fun ω => -φ (γ⁻¹ • ω), fun ω a => by
        rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hφ]
        simp⟩ }
  have hS : ∀ γ, γ ∈ S := PresentedGroup.generated_by _ S fun x =>
    ⟨gen x, fun ω a => by simp [ρ, act]⟩
  choose φ hφ using hS
  refine ⟨φ, fun γ δ ω => ?_, fun p ω => ?_⟩
  · have h := hφ (γ * δ) ω 0
    rw [map_mul, Equiv.Perm.mul_apply, hφ δ, hφ γ] at h
    simpa [add_comm] using (congrArg Prod.snd h).symm
  · have h := hφ (ℓ p) ω 0
    simpa [ρ, ℓ, faceLabel, act, gen] using (congrArg Prod.snd h).symm

/-- A functional on the edges that vanishes on the boundaries of faces is the difference of a
function of the ends along the faces. -/
theorem exists_endValue {M : Type*} [AddCommGroup M] [Module ℚ M] (c : (P →₀ ℚ) →ₗ[ℚ] M)
    (hc : ∀ v : P × Bool →₀ ℚ, (∀ s, v (G.face τ s) = v s) →
      c (Finsupp.linearCombination ℚ (edgeChain τ) v) = 0) :
    ∃ η : P × Bool → M, ∀ s, η (G.face τ s) - η s = c (edgeChain τ s) := by
  let D : (P × Bool →₀ ℚ) →ₗ[ℚ] (P × Bool →₀ ℚ) :=
    Finsupp.lmapDomain ℚ ℚ (G.face τ) - LinearMap.id
  let E : (P × Bool →₀ ℚ) →ₗ[ℚ] M := c ∘ₗ Finsupp.linearCombination ℚ (edgeChain τ)
  have hker : LinearMap.ker D ≤ LinearMap.ker E := fun v hv => LinearMap.mem_ker.2
    (hc v fun s => by
      have := DFunLike.congr_fun (LinearMap.mem_ker.1 hv) (G.face τ s)
      simp only [D, LinearMap.sub_apply, Finsupp.lmapDomain_apply, LinearMap.id_coe, id_eq,
        Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapDomain_apply (G.face τ).injective,
        Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero] at this
      exact this.symm)
  obtain ⟨η, hη⟩ := LinearMap.exists_extend
    (((LinearMap.ker D).liftQ E hker) ∘ₗ D.quotKerEquivRange.symm.toLinearMap)
  refine ⟨fun s => η (Finsupp.single s 1), fun s => ?_⟩
  have := LinearMap.congr_fun hη ⟨D (Finsupp.single s 1), LinearMap.mem_range_self D _⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply] at this
  simpa [D, E, map_sub] using this

/-- For every action of the universal group some pairing fits the universal labels. -/
theorem exists_fits_faceLabel {P : Type} (G : PairedPoints P) (τ : Equiv.Perm P) (Ω : Type)
    [MulAction (G.FaceGroup τ) Ω] :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (Φ : G.FaceGroup τ → Ω → A)
      (B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ), IsActionCocycle Φ ∧ G.Fits τ (G.faceLabel τ) Φ B := by
  set T := coverNext τ (G.faceLabel τ) Ω
  set Z := (G.cover Ω).cycles T
  let f : Z →ₗ[ℚ] Z →ₗ[ℚ] ℚ := ((G.cover Ω).inter T).compl₁₂ Z.subtype Z.subtype
  have hsym : ∀ u v : Z, f u v = -f v u := fun u v => (G.cover Ω).inter_swap T v u
  let R := LinearMap.ker f
  obtain ⟨L, hL⟩ := LinearMap.exists_extend R.mkQ
  have hL : ∀ c (hc : c ∈ Z), L c = Submodule.Quotient.mk ⟨c, hc⟩ := fun c hc =>
    LinearMap.congr_fun hL ⟨c, hc⟩
  obtain ⟨η, hη⟩ := (G.cover Ω).exists_endValue T L fun v hv => by
    obtain ⟨h₁, h₂⟩ := (G.cover Ω).faceFlow_mem T hv
    rw [hL _ h₁, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    exact LinearMap.ext fun z => h₂ z z.2
  obtain ⟨Φ, hΦ, hΦL⟩ := G.exists_cocycle_faceGroup τ L η hη
  let F : Z →ₗ[ℚ] Z ⧸ R →ₗ[ℚ] ℚ := (R.liftQ f.flip fun u hu =>
    LinearMap.mem_ker.2 (LinearMap.ext fun v => by
      rw [LinearMap.flip_apply, hsym, LinearMap.mem_ker.1 hu]
      simp)).flip
  let B : Z ⧸ R →ₗ[ℚ] Z ⧸ R →ₗ[ℚ] ℚ := R.liftQ F fun u hu =>
    LinearMap.mem_ker.2 (LinearMap.ext fun v => by
      induction v using Submodule.Quotient.induction_on with
      | H v => exact LinearMap.congr_fun (LinearMap.mem_ker.1 hu) v)
  refine ⟨Z ⧸ R, inferInstance, inferInstance, Φ, B, hΦ, fun a ha b hb => ?_⟩
  have hval : coverValue (G.faceLabel τ) Φ = L := Finsupp.lhom_ext fun x r => by
    rw [coverValue_single, hΦL, ← map_smul, Finsupp.smul_single_one]
  rw [hval, hL a ha, hL b hb]
  rfl

end PairedPoints

end Canon
