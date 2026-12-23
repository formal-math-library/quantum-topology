/-
Chains of a group with coefficients in an ungraded complex with an action.
-/
import Canon.Lemmas.StableMappingClass.Closing.Complex
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.Tactic.Module

/-!
# Chains with coefficients in a complex

For a group `G` acting on a complex `A` by chain maps, `Chains A` totalises
`(Fin j → G) →₀ A` with the differential of inhomogeneous chains.  It is functorial in the pair,
turns quasi-isomorphisms of coefficients into quasi-isomorphisms, and commutes with cones.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

/-- A complex with an action of a group by chain maps. -/
structure GCx (G : Type) [Group G] where
  /-- The complex. -/
  X : Cx
  /-- The action. -/
  ρ : G →* AddMonoid.End X
  ρ_d : ∀ g x, ρ g (X.d x) = X.d (ρ g x)

/-- An equivariant map along a homomorphism of groups. -/
structure GHom {G H : Type} [Group G] [Group H] (f : G →* H) (A : GCx G) (B : GCx H) where
  /-- The map of complexes. -/
  hom : Cx.Hom A.X B.X
  equivariant : ∀ g x, hom.f (A.ρ g x) = B.ρ (f g) (hom.f x)

namespace GCx

variable {G H : Type} [Group G] [Group H]

/-- The cone of an equivariant map, with the componentwise action. -/
@[reducible]
def cone {A B : GCx G} (F : GHom (MonoidHom.id G) A B) : GCx G where
  X := Cx.cone F.hom
  ρ :=
    { toFun := fun g => AddMonoidHom.prodMap (A.ρ g) (B.ρ g)
      map_one' := AddMonoidHom.ext fun x => by
        change (A.ρ 1 x.1, B.ρ 1 x.2) = x
        simp
      map_mul' := fun g h => AddMonoidHom.ext fun x => by
        change (A.ρ (g * h) x.1, B.ρ (g * h) x.2) = (A.ρ g (A.ρ h x.1), B.ρ g (B.ρ h x.2))
        simp }
  ρ_d g x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_
    · change A.ρ g (-A.X.d a) = -A.X.d (A.ρ g a)
      rw [map_neg, A.ρ_d]
    · change B.ρ g (F.hom.f a + B.X.d b) = F.hom.f (A.ρ g a) + B.X.d (B.ρ g b)
      rw [map_add, B.ρ_d, F.equivariant]
      rfl

/-- The product of a family, with the componentwise action. -/
@[reducible]
def pi {ι : Type} (A : ι → GCx G) : GCx G where
  X := Cx.pi fun i => (A i).X
  ρ :=
    { toFun := fun g => AddMonoidHom.pi fun i =>
        AddMonoidHom.comp ((A i).ρ g) (Pi.evalAddMonoidHom _ i)
      map_one' := AddMonoidHom.ext fun x => funext fun i => by
        change (A i).ρ 1 (x i) = x i
        simp
      map_mul' := fun g h => AddMonoidHom.ext fun x => funext fun i => by
        change (A i).ρ (g * h) (x i) = (A i).ρ g ((A i).ρ h (x i))
        simp }
  ρ_d g x := funext fun i => (A i).ρ_d g (x i)

/-- The action pulled back along a homomorphism. -/
@[reducible]
def res (f : G →* H) (B : GCx H) : GCx G where
  X := B.X
  ρ := B.ρ.comp f
  ρ_d g x := B.ρ_d (f g) x

/-- The coefficient complex as a representation over the integers. -/
@[reducible]
def rep (A : GCx G) : Rep ℤ G :=
  Rep.of (X := A.X.carrier)
    { toFun := fun g => AddMonoidHom.toIntLinearMap (A.ρ g)
      map_one' := LinearMap.ext fun x => by
        change A.ρ 1 x = x
        simp
      map_mul' := fun g h => LinearMap.ext fun x => by
        change A.ρ (g * h) x = A.ρ g (A.ρ h x)
        simp }

end GCx

variable {G H : Type} [Group G] [Group H]

/-- The boundary of inhomogeneous chains. -/
def bdry (A : GCx G) (j : ℕ) : ((Fin (j + 1) → G) →₀ A.X) →+ ((Fin j → G) →₀ A.X) :=
  Finsupp.liftAddHom fun g =>
    (Finsupp.singleAddHom fun i => g i.succ).comp (A.ρ (g 0)⁻¹) +
      ∑ k : Fin (j + 1), ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
        (Finsupp.singleAddHom (k.contractNth (· * ·) g) : A.X.carrier →+ (Fin j → G) →₀ A.X.carrier)

/-- The boundary of a generator. -/
theorem bdry_single (A : GCx G) (j : ℕ) (g : Fin (j + 1) → G) (a : A.X) :
    bdry A j (single g a) = single (fun i => g i.succ) (A.ρ (g 0)⁻¹ a) +
      ∑ k : Fin (j + 1), ((-1 : ℤ) ^ ((k : ℕ) + 1)) • single (k.contractNth (· * ·) g) a := by
  simp [bdry]
  rfl

/-- The boundary is that of inhomogeneous chains. -/
theorem bdry_eq (A : GCx G) (j : ℕ) (x : (Fin (j + 1) → G) →₀ A.X) :
    bdry A j x = (groupHomology.inhomogeneousChains.d A.rep j).hom x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]; exact (map_add _ a b).symm
  | single g a =>
    rw [bdry_single]
    exact (groupHomology.inhomogeneousChains.d_single (A := A.rep) j g a).symm

/-- The boundary squares to zero. -/
theorem bdry_bdry (A : GCx G) (j : ℕ) (x : (Fin (j + 1 + 1) → G) →₀ A.X) :
    bdry A j (bdry A (j + 1) x) = 0 := by
  rw [bdry_eq, bdry_eq]
  have h := (groupHomology.inhomogeneousChains A.rep).d_comp_d (j + 1 + 1) (j + 1) j
  simp only [ChainComplex.of_d] at h
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h) x

/-- Relabelling and mapping the coefficients of chains of degree `j`. -/
def chainMapDeg (f : G →* H) {A B : Type} [AddCommGroup A] [AddCommGroup B] (F : A →+ B) (j : ℕ) :
    ((Fin j → G) →₀ A) →+ ((Fin j → H) →₀ B) :=
  Finsupp.liftAddHom fun g => (Finsupp.singleAddHom (f ∘ g)).comp F

/-- The value of the map on a generator. -/
@[simp]
theorem chainMapDeg_single (f : G →* H) {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (F : A →+ B) (j : ℕ) (g : Fin j → G) (a : A) :
    chainMapDeg f F j (single g a) = single (f ∘ g) (F a) := by
  simp [chainMapDeg]

/-- Along the identity the map of chains is the coefficientwise one. -/
theorem chainMapDeg_id {A B : Type} [AddCommGroup A] [AddCommGroup B] (F : A →+ B) (j : ℕ)
    (x : (Fin j → G) →₀ A) :
    chainMapDeg (MonoidHom.id G) F j x = Finsupp.mapRange.addMonoidHom F x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g a => simp

/-- An additive map that intertwines the actions commutes with the boundaries. -/
theorem chainMapDeg_bdry (f : G →* H) (A : GCx G) (B : GCx H) (F : A.X.carrier →+ B.X.carrier)
    (hF : ∀ g x, F (A.ρ g x) = B.ρ (f g) (F x)) (j : ℕ) (x : (Fin (j + 1) → G) →₀ A.X.carrier) :
    chainMapDeg f F j (bdry A j x) = bdry B j (chainMapDeg f F (j + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g a =>
    rw [chainMapDeg_single, bdry_single, bdry_single, map_add, map_sum, chainMapDeg_single, hF]
    refine congrArg₂ (· + ·) (by simp [Function.comp_def]) (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_zsmul, chainMapDeg_single, Fin.comp_contractNth _ _ (map_mul f) k g]

/-- Coefficientwise map of finitely supported functions to a complex. -/
@[reducible]
def finsuppCx (ι : Type) (A : Cx) : Cx where
  carrier := ι →₀ A
  d := Finsupp.mapRange.addMonoidHom A.d
  d_d x := Finsupp.ext fun i => A.d_d (x i)

/-- The chains of `G` with coefficients in `A`, by degree. -/
@[reducible]
def chainsLadder (A : GCx G) : Ladder where
  V j := finsuppCx (Fin j → G) A.X
  φ j :=
    { f := bdry A j
      comm := fun x => by
        change bdry A j (mapRange.addMonoidHom A.X.d x) = mapRange.addMonoidHom A.X.d (bdry A j x)
        rw [← chainMapDeg_id, ← chainMapDeg_id]
        exact (chainMapDeg_bdry (MonoidHom.id G) A A A.X.d (fun g x => (A.ρ_d g x).symm) j x).symm }
  φ_φ j x := bdry_bdry A j x

/-- The total complex of chains of `G` with coefficients in `A`. -/
abbrev Chains (A : GCx G) : Cx := (chainsLadder A).tot

namespace GHom

/-- The composition of equivariant maps. -/
@[reducible]
def comp {K : Type} [Group K] {f : G →* H} {f' : H →* K} {A : GCx G} {B : GCx H} {C : GCx K}
    (F' : GHom f' B C) (F : GHom f A B) : GHom (f'.comp f) A C where
  hom := F'.hom.comp F.hom
  equivariant g x := by
    simp [F.equivariant, F'.equivariant]

/-- The map of chains of an equivariant map. -/
@[reducible]
def ladder {f : G →* H} {A : GCx G} {B : GCx H} (F : GHom f A B) :
    Ladder.Hom (chainsLadder A) (chainsLadder B) where
  f j :=
    { f := chainMapDeg f F.hom.f j
      comm := fun x => by
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single g a => simp [F.hom.comm] }
  comm j x := chainMapDeg_bdry f A B F.hom.f F.equivariant j x

/-- The map of total complexes of an equivariant map. -/
abbrev chains {f : G →* H} {A : GCx G} {B : GCx H} (F : GHom f A B) :
    Cx.Hom (Chains A) (Chains B) := F.ladder.tot

end GHom

/-- Chains of a composite are composed. -/
theorem chains_comp {K : Type} [Group K] {f : G →* H} {f' : H →* K} {A : GCx G} {B : GCx H}
    {C : GCx K} (F' : GHom f' B C) (F : GHom f A B) (x : Chains A) :
    (F'.comp F).chains.f x = F'.chains.f (F.chains.f x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of j v =>
    simp only [GHom.chains, Ladder.Hom.tot, DirectSum.map_of]
    congr 1
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g a => simp [Function.comp_def]

/-- Equivariant maps with equal underlying maps have equal maps of chains. -/
theorem chains_congr {f f' : G →* H} (hf : f = f') {A : GCx G} {B : GCx H} (F : GHom f A B)
    (F' : GHom f' A B) (hF : ∀ x, F.hom.f x = F'.hom.f x) (x : Chains A) :
    F.chains.f x = F'.chains.f x := by
  subst hf
  obtain ⟨⟨a, _⟩, _⟩ := F
  obtain ⟨⟨b, _⟩, _⟩ := F'
  obtain rfl : a = b := AddMonoidHom.ext hF
  rfl

/-- Maps of chains of a commutative square commute. -/
theorem chains_square {G₁ G₂ G₃ G₄ : Type} [Group G₁] [Group G₂] [Group G₃] [Group G₄]
    {a : G₁ →* G₂} {b : G₂ →* G₄} {c : G₁ →* G₃} {d : G₃ →* G₄} {A : GCx G₁} {B : GCx G₂}
    {C : GCx G₃} {D : GCx G₄} (F₁ : GHom a A B) (F₂ : GHom b B D) (F₃ : GHom c A C)
    (F₄ : GHom d C D) (hgrp : b.comp a = d.comp c)
    (hhom : ∀ x, F₂.hom.f (F₁.hom.f x) = F₄.hom.f (F₃.hom.f x)) (x : Chains A) :
    F₂.chains.f (F₁.chains.f x) = F₄.chains.f (F₃.chains.f x) := by
  rw [← chains_comp, ← chains_comp]
  exact chains_congr hgrp (F₂.comp F₁) (F₄.comp F₃) hhom x

/-- Maps of chains of a commutative triangle commute. -/
theorem chains_triangle {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃] {a : G₁ →* G₃}
    {b : G₁ →* G₂} {c : G₂ →* G₃} {A : GCx G₁} {B : GCx G₂} {C : GCx G₃} (F : GHom a A C)
    (F₁ : GHom b A B) (F₂ : GHom c B C) (hgrp : c.comp b = a)
    (hhom : ∀ x, F₂.hom.f (F₁.hom.f x) = F.hom.f x) (x : Chains A) :
    F₂.chains.f (F₁.chains.f x) = F.chains.f x := by
  rw [← chains_comp]
  exact chains_congr hgrp (F₂.comp F₁) F hhom x

/-- The identity equivariant map. -/
@[reducible]
def GHom.id (A : GCx G) : GHom (MonoidHom.id G) A A where
  hom := Cx.Hom.id A.X
  equivariant _ _ := rfl

/-- Chains of the identity. -/
theorem chains_id (A : GCx G) (x : Chains A) : (GHom.id A).chains.f x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of j v =>
    simp only [GHom.chains, Ladder.Hom.tot, DirectSum.map_of]
    congr 1
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g a => simp

/-- A quasi-isomorphism gives one on finitely supported families. -/
theorem finsupp_qis {ι : Type} {A B : Cx} {F : Cx.Hom A B} (h : Cx.Qis F)
    {Fι : Cx.Hom (finsuppCx ι A) (finsuppCx ι B)}
    (hF : ∀ i a, Fι.f (single i a) = single i (F.f a)) : Cx.Qis Fι := by
  classical
  have hFι : ∀ x i, Fι.f x i = F.f (x i) := fun x i => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single j a => rw [hF]; by_cases hij : j = i <;> simp [hij]
  refine Cx.Qis.mk (fun x hx y hy => ?_) fun y hy => ?_
  · have : ∀ i, ∃ a, A.d a = x i := fun i =>
      h.injective (x i) (DFunLike.congr_fun hx i) (y i)
        ((DFunLike.congr_fun hy i).trans (hFι x i))
    choose a ha using this
    refine ⟨∑ i ∈ x.support, single i (a i), Finsupp.ext fun i => ?_⟩
    simp only [map_sum, Finsupp.finsetSum_apply, mapRange.addMonoidHom_apply, mapRange_single]
    by_cases hi : i ∈ x.support
    · rw [Finset.sum_eq_single i (fun b _ hb => single_eq_of_ne hb.symm) (absurd hi),
        single_eq_same, ha]
    · rw [Finset.sum_eq_zero fun b hb => single_eq_of_ne (show i ≠ b from fun e => hi (e ▸ hb))]
      exact (notMem_support_iff.1 hi).symm
  · have : ∀ i, ∃ a, A.d a = 0 ∧ ∃ w, F.f a + B.d w = y i := fun i =>
      h.surjective (y i) (DFunLike.congr_fun hy i)
    choose a ha w hw using this
    refine ⟨∑ i ∈ y.support, single i (a i), ?_, ∑ i ∈ y.support, single i (w i), ?_⟩
    · simp [map_sum, ha]
    · simp only [
          map_sum, hF, mapRange.addMonoidHom_apply, mapRange_single, ← Finset.sum_add_distrib,
        ← single_add, hw]
      exact y.sum_single

/-- Chains turn quasi-isomorphisms of coefficients into quasi-isomorphisms. -/
theorem GHom.chains_qis {A B : GCx G} (F : GHom (MonoidHom.id G) A B) (h : Cx.Qis F.hom) :
    Cx.Qis F.chains :=
  F.ladder.tot_qis fun j => finsupp_qis h fun g a => by simp

/-- The chains with coefficients in a cone map to the cone of the map of chains. -/
def chainsConeHom {A B : GCx G} (F : GHom (MonoidHom.id G) A B) :
    Cx.Hom (Chains (GCx.cone F)) (Cx.cone F.chains) :=
  (Ladder.totConeHom F.ladder).comp (Ladder.Hom.tot
    { f := fun j =>
        { f := (Finsupp.mapRange.addMonoidHom (AddMonoidHom.fst _ _)).prod
            (Finsupp.mapRange.addMonoidHom (AddMonoidHom.snd _ _))
          comm := fun x => by
            induction x using Finsupp.induction_linear with
            | zero => simp
            | add a b ha hb => simp only [map_add, ha, hb]
            | single g a => simp [Finsupp.single_neg] }
      comm := fun j x => by
        refine Prod.ext ?_ ?_
        · change mapRange.addMonoidHom (AddMonoidHom.fst A.X.carrier B.X.carrier)
            (bdry (GCx.cone F) j x) = bdry A j (mapRange.addMonoidHom (AddMonoidHom.fst _ _) x)
          rw [← chainMapDeg_id, ← chainMapDeg_id]
          exact chainMapDeg_bdry _ (GCx.cone F) A _ (fun _ _ => rfl) j x
        · change mapRange.addMonoidHom (AddMonoidHom.snd A.X.carrier B.X.carrier)
            (bdry (GCx.cone F) j x) = bdry B j (mapRange.addMonoidHom (AddMonoidHom.snd _ _) x)
          rw [← chainMapDeg_id, ← chainMapDeg_id]
          exact chainMapDeg_bdry _ (GCx.cone F) B _ (fun _ _ => rfl) j x })

/-- The comparison with the cone of the map of chains on a generator. -/
theorem chainsConeHom_inc {A B : GCx G} (F : GHom (MonoidHom.id G) A B) (j : ℕ) (g : Fin j → G)
    (a : A.X) (b : B.X) :
    (chainsConeHom F).f ((chainsLadder (GCx.cone F)).inc j
        (single g ((a, b) : A.X.carrier × B.X.carrier))) =
      ((-1 : ℤ) ^ j • (chainsLadder A).inc j (single g a),
        (chainsLadder B).inc j (single g b)) := by
  simp only [chainsConeHom, Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  rw [Ladder.Hom.tot_inc]
  refine (DirectSum.toAddMonoid_of _ _ _).trans ?_
  refine Prod.ext ?_ ?_
  · change (chainsLadder A).inc j
        (DistribSMul.toAddMonoidHom ((Fin j → G) →₀ A.X.carrier) ((-1 : ℤ) ^ j)
      (mapRange Prod.fst rfl (single g (a, b)))) = _
    rw [mapRange_single, DistribSMul.toAddMonoidHom_apply, map_zsmul]
  · change (chainsLadder B).inc j (mapRange Prod.snd rfl (single g (a, b))) = _
    simp

/-- The comparison with the cone of the map of chains is a quasi-isomorphism. -/
theorem chainsConeHom_qis {A B : GCx G} (F : GHom (MonoidHom.id G) A B) :
    Cx.Qis (chainsConeHom F) := by
  refine (Ladder.totConeHom_qis _).comp (Ladder.Hom.tot_qis _ fun j => Cx.Qis.of_bijective ?_)
  refine ⟨fun x y h => Finsupp.ext fun g => Prod.ext (DFunLike.congr_fun (congrArg Prod.fst h) g)
    (DFunLike.congr_fun (congrArg Prod.snd h) g), fun y => ?_⟩
  refine ⟨Finsupp.mapRange.addMonoidHom (AddMonoidHom.inl _ _) y.1 +
    Finsupp.mapRange.addMonoidHom (AddMonoidHom.inr _ _) y.2, ?_⟩
  refine Prod.ext (Finsupp.ext fun g => ?_) (Finsupp.ext fun g => ?_) <;> simp

end StableMappingClass.Closing
