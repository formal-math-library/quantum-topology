/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Pullback
import Canon.MatrixFactorization.Equivariant.PotentialEq
import Canon.MatrixFactorization.Equivariant.Push
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Maps of equivariant factorizations with constant coefficients

A linear map of the underlying representations that commutes with the group, with the parities
and, on constants, with the total operators is a map of equivariant factorizations, with no
corrections; a linear equivalence gives an isomorphism.  Pullback, tensor product and push-forward
carry such maps to such maps.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.IsConstantMap`: the three conditions on a linear
  map.
* `MatrixFactorization.EquivariantFactorization.IsConstantMap.iso`: the isomorphism given by a
  linear equivalence.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}

variable (S) in
/-- The field of degree zero with a constant value. -/
abbrev constField (L : W →ₗ[ℂ] W') : S.Field W W' :=
  Forms.single ∅ fun _ => L

/-- A linear map compatible with involutions is fixed by their conjugation. -/
theorem conjParity_pow_of_comm {L : W →ₗ[ℂ] W'} (hσ : ∀ w, σ (σ w) = w)
    (hL : ∀ w, L (σ w) = σ' (L w)) (k : ℕ) : (conjParity σ σ' ^ k) L = L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    refine LinearMap.ext fun w => ?_
    rw [conjParity_apply, ← hL, hσ]

/-- A constant field acts on forms pointwise. -/
theorem act_constField {L : W →ₗ[ℂ] W'} (hσ : ∀ w, σ (σ w) = w)
    (hL : ∀ w, L (σ w) = σ' (L w)) (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' (S.constField L) m = fun T z => L (m T z) := by
  rw [act, Forms.single_empty_mul]
  funext T z
  rw [conjParity_pow_of_comm hσ hL]
  rfl

end BorelSpace

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F F₁ F₂ : S.Point → ℂ}
  {X : MixedFactorization S F} {Y : MixedFactorization S F₁}
  {Z : MixedFactorization S F₂}

/-- The conditions for a linear map to be a map of factorizations with constant coefficients; the
potentials of the two factorizations need only be equal in value, and are allowed to differ. -/
structure IsConstantMap (X : MixedFactorization S F) (Y : MixedFactorization S F₁)
    (L : X.carrier →ₗ[ℂ] Y.carrier) : Prop where
  map_rep : ∀ h v, L (X.rep h v) = Y.rep h (L v)
  map_sign : ∀ v, L (X.sign v) = Y.sign (L v)
  map_total : ∀ v T z, L (X.total (Forms.single ∅ fun _ => v) T z) =
    Y.total (Forms.single ∅ fun _ => L v) T z

namespace IsConstantMap

variable {L : X.carrier →ₗ[ℂ] Y.carrier}

theorem comp_single (L : X.carrier →ₗ[ℂ] Y.carrier) (v : X.carrier) :
    (fun T z => L ((Forms.single ∅ fun _ => v : Finset (Root n ℓ) → S.Point → X.carrier) T z)) =
      Forms.single ∅ fun _ => L v := by
  funext T z
  by_cases h : T = ∅
  · subst h; simp [Forms.single_apply_self]
  · simp [Forms.single_apply_ne h]

theorem isHomogeneous (hL : IsConstantMap X Y L) :
    S.IsHomogeneous X.rep X.sign Y.rep Y.sign 0 (S.constField L) where
  regular T w := by
    by_cases h : T = ∅
    · simpa [h, Forms.single_apply_self] using const_mem_regularMaps (R := S.ring) (L w)
    · simp only [Forms.single_apply_ne h]
      exact Submodule.zero_mem _
  parity T z w := by
    by_cases h : T = ∅
    · simp [h, Forms.single_apply_self, hL.map_sign]
    · simp [Forms.single_apply_ne h]
  equivariant s T z w := by
    by_cases h : T = ∅
    · simp [h, Forms.single_apply_self, hL.map_rep]
    · simp [Forms.single_apply_ne h]

theorem act_eq (hL : IsConstantMap X Y L) (m : Finset (Root n ℓ) → S.Point → X.carrier) :
    S.act X.sign Y.sign (S.constField L) m = fun T z => L (m T z) :=
  BorelSpace.act_constField X.sign_sign hL.map_sign m

/-- A constant map commutes with the totals on all cochains, as a field. -/
theorem act_total (hL : IsConstantMap X Y L) :
    ∀ m ∈ S.cochains X.carrier, S.act X.sign Y.sign (S.constField L) (X.total m) =
      Y.total (S.act X.sign Y.sign (S.constField L) m) :=
  comm_of_const X.rational Y.rational X.sign_sign Y.sign_sign hL.isHomogeneous.regular
    hL.isHomogeneous.parity X.homogeneous.parity Y.homogeneous.parity fun v => by
      show S.act X.sign Y.sign (S.constField L) (X.total (Forms.single ∅ fun _ => v)) =
        Y.total (S.act X.sign Y.sign (S.constField L) (Forms.single ∅ fun _ => v))
      rw [hL.act_eq, hL.act_eq, comp_single]
      funext T z
      exact hL.map_total v T z

/-- A constant map commutes with the totals on all cochains. -/
theorem map_total_apply (hL : IsConstantMap X Y L)
    {m : Finset (Root n ℓ) → S.Point → X.carrier} (hm : m ∈ S.cochains X.carrier) :
    (fun T z => L (X.total m T z)) = Y.total fun T z => L (m T z) := by
  rw [← hL.act_eq, ← hL.act_eq]
  exact hL.act_total m hm

theorem id (X : MixedFactorization S F) : IsConstantMap X X LinearMap.id where
  map_rep _ _ := rfl
  map_sign _ := rfl
  map_total _ _ _ := rfl

theorem comp {L' : Y.carrier →ₗ[ℂ] Z.carrier} (hL : IsConstantMap X Y L)
    (hL' : IsConstantMap Y Z L') : IsConstantMap X Z (L' ∘ₗ L) where
  map_rep h v := (congrArg L' (hL.map_rep h v)).trans (hL'.map_rep h (L v))
  map_sign v := (congrArg L' (hL.map_sign v)).trans (hL'.map_sign (L v))
  map_total v T z := (congrArg L' (hL.map_total v T z)).trans (hL'.map_total (L v) T z)

theorem symm {e : X.carrier ≃ₗ[ℂ] Y.carrier} (he : IsConstantMap X Y e.toLinearMap) :
    IsConstantMap Y X e.symm.toLinearMap where
  map_rep h v := e.injective <| by
    simpa using (he.map_rep h (e.symm v)).symm
  map_sign v := e.injective <| by
    simpa using (he.map_sign (e.symm v)).symm
  map_total v T z := e.injective <| by
    have := (he.map_total (e.symm v) T z).symm
    simpa using this

section Hom

variable {X Y Z : MixedFactorization S F} {L : X.carrier →ₗ[ℂ] Y.carrier}

/-- The map of factorizations given by a linear map. -/
def hom (hL : IsConstantMap X Y L) : X ⟶ Y where
  field := S.constField L
  homogeneous := hL.isHomogeneous
  comm := hL.act_total

theorem hom_field (hL : IsConstantMap X Y L) : hL.hom.field = S.constField L :=
  rfl

/-- Maps with one constant value are equal. -/
theorem hom_congr {L' : X.carrier →ₗ[ℂ] Y.carrier} (hL : IsConstantMap X Y L)
    (hL' : IsConstantMap X Y L') (h : ∀ v, L v = L' v) : hL.hom = hL'.hom := by
  obtain rfl : L = L' := LinearMap.ext h
  rfl

theorem hom_id (X : MixedFactorization S F) : (IsConstantMap.id X).hom = 𝟙 X :=
  rfl

theorem hom_comp {L' : Y.carrier →ₗ[ℂ] Z.carrier} (hL : IsConstantMap X Y L)
    (hL' : IsConstantMap Y Z L') : hL.hom ≫ hL'.hom = (hL.comp hL').hom := by
  refine Hom.ext ?_
  show Forms.mul (LinearMap.llcomp ℂ X.carrier Y.carrier Z.carrier) _ (S.constField L')
    (S.constField L) = S.constField (L' ∘ₗ L)
  rw [Forms.mul_single, if_pos (Finset.disjoint_empty_left _), Finset.empty_union]
  congr 1
  funext z
  simp
  rfl

variable {e : X.carrier ≃ₗ[ℂ] Y.carrier}

/-- The isomorphism of factorizations given by a linear equivalence. -/
def iso (he : IsConstantMap X Y e.toLinearMap) : X ≅ Y where
  hom := he.hom
  inv := he.symm.hom
  hom_inv_id := by
    rw [hom_comp, ← hom_id]
    exact hom_congr _ _ fun v => e.symm_apply_apply v
  inv_hom_id := by
    rw [hom_comp, ← hom_id]
    exact hom_congr _ _ fun v => e.apply_symm_apply v

theorem iso_hom (he : IsConstantMap X Y e.toLinearMap) : he.iso.hom = he.hom :=
  rfl

end Hom

end IsConstantMap

/-! ### Functors on constant maps -/

section Functors

namespace IsConstantMap

variable {L : X.carrier →ₗ[ℂ] Y.carrier}

/-- The same linear map between factorizations of equal potentials. -/
theorem ofPotentialEq {F' F₁' : S.Point → ℂ} (h : ∀ z, F z = F' z) (h₁ : ∀ z, F₁ z = F₁' z)
    (hL : IsConstantMap X Y L) :
    IsConstantMap (ofPotentialEqObj h X) (ofPotentialEqObj h₁ Y) L where
  map_rep := hL.map_rep
  map_sign := hL.map_sign
  map_total := hL.map_total

/-- The same linear map between the pullbacks. -/
theorem pullback {ℓ' : ℕ} {S' : BorelSpace G R₀ n ℓ'} (φ : BorelSpace.Morphism S' S)
    (hL : IsConstantMap X Y L) : IsConstantMap (φ.pullbackObj X) (φ.pullbackObj Y) L where
  map_rep h v := hL.map_rep _ v
  map_sign := hL.map_sign
  map_total (v : X.carrier) T z := by
    have hv := BorelSpace.const_mem_cochains (S := S) (W := X.carrier) v
    have hv' := BorelSpace.const_mem_cochains (S := S) (W := Y.carrier) (L v)
    show L (S'.totalOp (φ.pullRep X.rep) X.sign (φ.comap X.diff) (Forms.single ∅ fun _ => v) T z) =
      S'.totalOp (φ.pullRep Y.rep) Y.sign (φ.comap Y.diff) (Forms.single ∅ fun _ => L v) T z
    rw [← φ.comap_single_empty v, ← φ.comap_single_empty (L v), φ.comap_totalOp X.rational _ _ hv,
      φ.comap_totalOp Y.rational _ _ hv']
    by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
    · obtain ⟨U, rfl⟩ := h
      rw [BorelSpace.Morphism.comap, Forms.comap_apply_map, BorelSpace.Morphism.comap,
        Forms.comap_apply_map]
      exact hL.map_total v U _
    · push Not at h
      rw [BorelSpace.Morphism.comap, Forms.comap_apply_of_forall_ne _ _ h,
        BorelSpace.Morphism.comap, Forms.comap_apply_of_forall_ne _ _ h]
      exact map_zero L

section Tensor

variable {G₁ G₂ : S.Point → ℂ} {X' : MixedFactorization S G₁}
  {Y' : MixedFactorization S G₂} {L' : X'.carrier →ₗ[ℂ] Y'.carrier}

/-- The tensor product of constant maps on products of forms. -/
theorem map_tensor (hL : IsConstantMap X Y L)
    (x : Finset (Root n ℓ) → S.Point → X.carrier) (y : Finset (Root n ℓ) → S.Point → X'.carrier)
    (T : Finset (Root n ℓ)) (z : S.Point) :
    TensorProduct.map L L' (Forms.tensor X.sign x y T z) =
      Forms.tensor Y.sign (fun T z => L (x T z)) (fun T z => L' (y T z)) T z := by
  have hk : ∀ (k : ℕ) v, L ((X.sign ^ k) v) = (Y.sign ^ k) (L v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro v; simp [pow_succ', hL.map_sign, ih]
  simp [Forms.tensor, Forms.mul, hk]

/-- The tensor product of the linear maps, between the tensor products. -/
theorem tensor (hL : IsConstantMap X Y L) (hL' : IsConstantMap X' Y' L') :
    IsConstantMap (tensorObj X X') (tensorObj Y Y') (TensorProduct.map L L') where
  map_rep h v := by
    show TensorProduct.map L L' (X.rep.tprod X'.rep h v) =
      Y.rep.tprod Y'.rep h (TensorProduct.map L L' v)
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Representation.tprod_apply, hL.map_rep, hL'.map_rep]
    | add a b ha hb => simp only [map_add, ha, hb]
  map_sign v := by
    show TensorProduct.map L L' (tensorSign X X' v) = tensorSign Y Y' (TensorProduct.map L L' v)
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [tensorSign, hL.map_sign, hL'.map_sign]
    | add a b ha hb => simp only [map_add, ha, hb]
  map_total (v : X.carrier ⊗[ℂ] X'.carrier) T z := by
    let M := TensorProduct.map L L'
    let A : (Finset (Root n ℓ) → S.Point → X.carrier ⊗[ℂ] X'.carrier) → _ :=
      fun m => fun T z => M (m T z)
    have hρ := BorelSpace.isRationalRep_tprod X.rational X'.rational
    have hρ' := BorelSpace.isRationalRep_tprod Y.rational Y'.rational
    have hA : ∀ a b, A (a + b) = A a + A b := fun a b =>
      funext fun T => funext fun z => map_add M (a T z) (b T z)
    have hA0 : A 0 = 0 := funext fun T => funext fun z => map_zero M
    have hAm : ∀ m ∈ S.cochains (X.carrier ⊗[ℂ] X'.carrier),
        A m ∈ S.cochains (Y.carrier ⊗[ℂ] Y'.carrier) := fun m hm T =>
      linearMap_comp_mem_regularMaps M (hm T)
    have key : A (tensorTotal X X' (Forms.single ∅ fun _ => v)) =
        tensorTotal Y Y' (A (Forms.single ∅ fun _ => v)) := by
      refine BorelSpace.eq_of_tensor_const X.sign (fun m => A (tensorTotal X X' m))
        (fun m => tensorTotal Y Y' (A m)) ?_ ?_ (fun a b ha hb => ?_) (fun a b ha hb => ?_)
        (fun w u => ?_) v
      · exact (congrArg A (totalOp_zero hρ _ _)).trans hA0
      · exact (congrArg _ hA0).trans (totalOp_zero hρ' _ _)
      · exact (congrArg A (totalOp_add_of_mem hρ _ _ ha hb)).trans (hA _ _)
      · exact (congrArg _ (hA a b)).trans (totalOp_add_of_mem hρ' _ _ (hAm a ha) (hAm b hb))
      have hw := BorelSpace.const_mem_cochains (S := S) w
      have hu := BorelSpace.const_mem_cochains (S := S) u
      have hLw := BorelSpace.const_mem_cochains (S := S) (L w)
      have hLu := BorelSpace.const_mem_cochains (S := S) (L' u)
      have hts : ((fun T z => L (Forms.totalSign X.sign (Forms.single ∅ fun _ => w) T z)) :
          Finset (Root n ℓ) → S.Point → Y.carrier) =
          Forms.totalSign Y.sign (Forms.single ∅ fun _ => L w) := by
        rw [← comp_single L w]
        funext T z
        simp [Forms.totalSign, hL.map_sign]
      refine (congrArg A (totalOp_tensor X X' hw hu)).trans ?_
      rw [hA, show A (Forms.tensor X.sign (Forms.single ∅ fun _ => w)
          (Forms.single ∅ fun _ => u)) = Forms.tensor Y.sign (Forms.single ∅ fun _ => L w)
            (Forms.single ∅ fun _ => L' u) from
        funext fun T => funext fun z => by
          rw [← comp_single L w, ← comp_single L' u]; exact hL.map_tensor _ _ T z]
      refine Eq.trans ?_ (totalOp_tensor Y Y' hLw hLu).symm
      congr 1 <;> funext T z
      · refine (hL.map_tensor _ _ T z).trans ?_
        rw [hL.map_total_apply hw, comp_single, comp_single]
      · refine (hL.map_tensor _ _ T z).trans ?_
        rw [hts, hL'.map_total_apply hu, comp_single]
    refine (congrFun (congrFun key T) z).trans (congrFun (congrFun (congrArg (tensorTotal Y Y')
      (show A (Forms.single ∅ fun _ => v) = Forms.single ∅ fun _ => M v from ?_)) T) z)
    funext T z
    by_cases hT : T = ∅
    · subst hT; simp [A, Forms.single_apply_self]
    · simp [A, Forms.single_apply_ne hT]

end Tensor

section Hom

variable {X Y : MixedFactorization S F} {L : X.carrier →ₗ[ℂ] Y.carrier}

/-- The field of the map of a constant map determines it. -/
theorem eq_hom_of_field (hL : IsConstantMap X Y L) {f : X ⟶ Y}
    (hf : f.field = S.constField L) : f = hL.hom :=
  Hom.ext hf

theorem pullbackMap_eq {ℓ' : ℕ} {S' : BorelSpace G R₀ n ℓ'} (φ : BorelSpace.Morphism S' S)
    (hL : IsConstantMap X Y L) : φ.pullbackMap hL.hom = (hL.pullback φ).hom := by
  refine eq_hom_of_field _ ?_
  show φ.comap (S.constField L) = S'.constField L
  rw [BorelSpace.Morphism.comap, Forms.comap_single, Finset.map_empty]

theorem tensorHom_eq {F' : S.Point → ℂ} {X' Y' : MixedFactorization S F'}
    {L' : X'.carrier →ₗ[ℂ] Y'.carrier} (hL : IsConstantMap X Y L)
    (hL' : IsConstantMap X' Y' L') : tensorHom hL.hom hL'.hom = (hL.tensor hL').hom := by
  refine eq_hom_of_field _ ?_
  show tensorField Y X' Y' 0 (S.constField L) (S.constField L') =
    S.constField (TensorProduct.map L L')
  refine BorelSpace.field_ext_of_const (σ := tensorSign X X') (σ' := tensorSign Y Y') fun t => ?_
  refine BorelSpace.eq_of_tensor_const X.sign _ _ (BorelSpace.act_zero _) (BorelSpace.act_zero _)
    (fun _ _ _ _ => BorelSpace.act_add _ _ _) (fun _ _ _ _ => BorelSpace.act_add _ _ _)
    (fun w v => ?_) t
  rw [act_tensorField _ (g := S.constField L') hL'.isHomogeneous.parity, Forms.passing_zero,
    hL.act_eq, hL'.act_eq]
  refine Eq.trans ?_ (BorelSpace.act_constField (tensorSign_tensorSign X X')
    (hL.tensor hL').map_sign _).symm
  funext T z
  exact (hL.map_tensor _ _ T z).symm

end Hom

end IsConstantMap

end Functors

end EquivariantFactorization

namespace BorelSpace.Projection

open EquivariantFactorization

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W}
  {ρ' : Representation ℂ (EquivGroup G n (ℓ + 1)) W'}

/-- An intertwiner applied to the values of invariant forms on the fibre. -/
def fibreMap (L : W →ₗ[ℂ] W') (hL : ∀ h v, L (ρ h v) = ρ' h (L v)) :
    P.fibreModule ρ →ₗ[ℂ] P.fibreModule ρ' where
  toFun w := ⟨fun V y => L (w.1 V y), fun V => linearMap_comp_mem_regularMaps L (w.2.1 V),
    fun c => funext fun V => funext fun y => by
      have h := congrFun (congrFun (w.2.2 c) V) y
      simp only [torusAction] at h ⊢
      rw [← hL, ← map_smul, h]⟩
  map_add' v w := Subtype.ext (funext fun V => funext fun y => by simp)
  map_smul' r w := Subtype.ext (funext fun V => funext fun y => by simp)

@[simp] theorem fibreMap_apply (L : W →ₗ[ℂ] W') (hL : ∀ h v, L (ρ h v) = ρ' h (L v))
    (w : P.fibreModule ρ) (V : Finset (Root n 1)) (y : P.fibre.Point) :
    (P.fibreMap L hL w).1 V y = L (w.1 V y) :=
  rfl

/-- Flattening commutes with the map on values. -/
theorem flattenFibre_fibreMap (L : W →ₗ[ℂ] W') (hL : ∀ h v, L (ρ h v) = ρ' h (L v))
    (m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    P.flattenFibre ρ' (fun U x => P.fibreMap L hL (m U x)) =
      fun T z => L (P.flattenFibre ρ m T z) := by
  funext T z
  simp [flatten]

variable {F F₁ : S.Point → ℂ} {X : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}
  {Y : MixedFactorization S' fun z => F₁ (P.toMorphism.toFun z)}
  {L : X.carrier →ₗ[ℂ] Y.carrier}

/-- A constant map pushes forward to the constant map that applies it to values. -/
theorem isConstantMap_fibreMap (hL : IsConstantMap X Y L) :
    IsConstantMap (P.pushObj X) (P.pushObj Y) (P.fibreMap L hL.map_rep) where
  map_rep h (w : P.fibreModule X.rep) := Subtype.ext (funext fun V => funext fun y => by
    show L (P.rawRep X.rep h w.1 V y) = P.rawRep Y.rep h (P.fibreMap L hL.map_rep w).1 V y
    simp [hL.map_rep])
  map_sign (w : P.fibreModule X.rep) := Subtype.ext (funext fun V => funext fun y => by
    show L ((P.fibreSign X.rep X.sign X.sign_rep w).1 V y) =
      (P.fibreSign Y.rep Y.sign Y.sign_rep (P.fibreMap L hL.map_rep w)).1 V y
    simp [hL.map_sign])
  map_total (w : P.fibreModule X.rep) U x := by
    suffices h : (fun U x => P.fibreMap L hL.map_rep
        ((P.pushObj X).total (Forms.single ∅ fun _ => w) U x)) =
        (P.pushObj Y).total (Forms.single ∅ fun _ => P.fibreMap L hL.map_rep w) from
      congrFun (congrFun h U) x
    refine P.flattenFibre_injective Y.rep ?_
    have hw := const_mem_cochains (S := S) (W := P.fibreModule X.rep) w
    have hw' := const_mem_cochains (S := S) (W := P.fibreModule Y.rep) (P.fibreMap L hL.map_rep w)
    refine ((P.flattenFibre_fibreMap L hL.map_rep _).trans ?_).trans (P.flatten_total Y hw').symm
    refine (funext fun T => funext fun z => congrArg L
      (congrFun (congrFun (P.flatten_total X hw) T) z)).trans ?_
    refine (hL.map_total_apply (P.flatten_mem_cochains X.rep hw)).trans (congrArg Y.total ?_)
    refine (P.flattenFibre_fibreMap L hL.map_rep _).symm.trans (congrArg (P.flattenFibre Y.rep) ?_)
    funext U x
    by_cases hU : U = ∅
    · subst hU; simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne hU]

theorem pushMap_eq {Y : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}
    {L : X.carrier →ₗ[ℂ] Y.carrier} (hL : IsConstantMap X Y L) :
    P.pushMap hL.hom = (P.isConstantMap_fibreMap hL).hom := by
  refine Hom.ext (field_ext_of_const (σ := P.fibreSign X.rep X.sign X.sign_rep)
    (σ' := P.fibreSign Y.rep Y.sign Y.sign_rep) fun w => P.flattenFibre_injective Y.rep ?_)
  show P.flattenFibre Y.rep (S.act (P.fibreSign X.rep X.sign X.sign_rep)
      (P.fibreSign Y.rep Y.sign Y.sign_rep)
      (pushField (P.isFibreOperator_act X.sign_sign hL.hom.homogeneous))
      (Forms.single ∅ fun _ => w)) =
    P.flattenFibre Y.rep (S.act (P.fibreSign X.rep X.sign X.sign_rep)
      (P.fibreSign Y.rep Y.sign Y.sign_rep) (S.constField (P.fibreMap L hL.map_rep))
      (Forms.single ∅ fun _ => w))
  rw [flatten_act_pushField X.sign_rep Y.sign_rep X.sign_sign _ (const_mem_cochains w)]
  exact (hL.act_eq _).trans ((P.flattenFibre_fibreMap L hL.map_rep _).symm.trans
    (congrArg (P.flattenFibre Y.rep) (act_constField (P.pushObj X).sign_sign
      (P.isConstantMap_fibreMap hL).map_sign (Forms.single ∅ fun _ => w)).symm))

end BorelSpace.Projection

end MatrixFactorization
