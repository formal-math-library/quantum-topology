/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantIso
import Canon.Lemmas.MatrixFactorization.CopyMap
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.InvariantComap

/-!
# Transporting the homology of Čech complexes of factorisations

The Čech homology of a factorisation in a weight is that of an isomorphic one, that of its
pullback along an inverse pair of maps of spaces, and, for a factorisation pushed forward along a
projection, that of the factorisation upstairs in the weight pulled back to the larger torus.

## Main results

* `MatrixFactorization.EquivariantFactorization.nonempty_cechHomology_constantIso`.
* `MatrixFactorization.EquivariantFactorization.nonempty_cechHomology_pullback`.
* `MatrixFactorization.EquivariantFactorization.nonempty_cechHomology_push`.
-/

noncomputable section

open LocalizedCech

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The twist of a weight by the trivial character is the weight. -/
theorem mul_twistCharacter_one (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    c * twistCharacter (1 : ScaledTorus n ℓ →* ℂˣ) 0 = c :=
  MonoidHom.ext fun x => by simp [twistCharacter]

/-- The identity of the torus gives the identity of its product with the signs. -/
theorem signedTorusMap_id :
    signedTorusMap (MonoidHom.id (ScaledTorus n ℓ)) = MonoidHom.id _ :=
  MonoidHom.ext fun _ => rfl

namespace EquivariantFactorization

open BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {F F₁ : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]

/-- Isomorphic factorisations have isomorphic Čech homologies. -/
theorem nonempty_cechHomology_constantIso {P : MixedFactorization S F}
    {Q : MixedFactorization S F₁} (e : ConstantIso P Q) (φ : S.CoverFamily ι)
    (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty ((P.cechModule φ).Homology Finset.univ c ≃ₗ[ℂ]
      (Q.cechModule φ).Homology Finset.univ c) := by
  have hmem : ∀ m ∈ S.fixedCochains P.rep,
      (fun T z => e.toEquiv (m T z)) ∈ S.fixedCochains Q.rep := fun m hm => by
    refine ⟨fun T => linearMap_comp_mem_regularMaps e.toEquiv.toLinearMap (hm.1 T), fun g =>
      funext fun T => funext fun z => ?_⟩
    have h := congrArg e.toEquiv (congrFun (congrFun (hm.2 g) T) z)
    simp only [formRep, Pi.smul_apply, mapRep_apply, map_smul] at h ⊢
    exact (congrArg (_ • ·) (e.isConstant.map_rep _ _).symm).trans h
  have h := nonempty_cechHomology_equiv P Q φ φ (MonoidHom.id _) Function.surjective_id
    (fun _ => rfl) (fun _ _ => rfl)
    { toFun := fun m => ⟨_, hmem m.1 m.2⟩
      map_add' := fun m m' => Subtype.ext (funext fun T => funext fun z => map_add e.toEquiv _ _)
      map_smul' := fun r m =>
        Subtype.ext (funext fun T => funext fun z => map_smul e.toEquiv r _) }
    (fun m m' h => Subtype.ext (funext fun T => funext fun z =>
      e.toEquiv.injective (congrFun (congrFun (congrArg Subtype.val h) T) z)))
    (fun i m m' h => by
      funext T z
      show e.toEquiv (m'.1 T z) = (φ.fn i : S.Point → ℂ) z • e.toEquiv (m.1 T z)
      rw [h, ← map_smul]
      rfl)
    (fun m m' h => by
      show (fun T z => e.toEquiv (m'.1 T z)) = Q.total fun T z => e.toEquiv (m.1 T z)
      rw [h]
      exact e.isConstant.map_total_apply m.2.1)
    1 0
    (fun s m m' h => by
      funext T z
      show formsAction S Q.rep s (fun T z => e.toEquiv (m.1 T z)) T z =
        ((1 : ScaledTorus n ℓ →* ℂˣ) s : ℂ) • e.toEquiv (m'.1 T z)
      rw [h, MonoidHom.one_apply, Units.val_one, one_smul]
      simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, map_smul]
      exact (congrArg (_ • ·) (e.isConstant.map_rep _ _)).symm)
    (fun m m' h => by
      funext T z
      show Forms.totalSign Q.sign (fun T z => e.toEquiv (m.1 T z)) T z =
        (-1 : ℂ) ^ 0 • e.toEquiv (m'.1 T z)
      rw [h, pow_zero, one_smul]
      simp only [Forms.totalSign, map_smul]
      exact (congrArg (_ • ·) (e.isConstant.map_sign _)).symm)
    (fun w m' _ => by
      have hm : (fun T z => e.toEquiv.symm (m'.1 T z)) ∈ S.fixedCochains P.rep := by
        refine ⟨fun T => linearMap_comp_mem_regularMaps e.toEquiv.symm.toLinearMap (m'.2.1 T),
          fun g => funext fun T => funext fun z => e.toEquiv.injective ?_⟩
        have h := congrFun (congrFun (m'.2.2 g) T) z
        simp only [formRep, Pi.smul_apply, mapRep_apply, map_smul,
          LinearEquiv.apply_symm_apply] at h ⊢
        refine Eq.trans (congrArg (_ • ·) ((e.isConstant.map_rep _ _).trans ?_)) h
        exact congrArg _ (e.toEquiv.apply_symm_apply _)
      exact ⟨⟨_, hm⟩, Subtype.ext (funext fun T => funext fun z =>
        e.toEquiv.apply_symm_apply _)⟩)
    c
  rw [signedTorusMap_id, MonoidHom.comp_id, mul_twistCharacter_one] at h
  exact h

section Pullback

variable [Subsingleton G] {S' : BorelSpace G R₀ n ℓ}

/-- Pulling back along one of two inverse maps of spaces keeps the Čech homology. -/
theorem nonempty_cechHomology_pullback (P : MixedFactorization S F) (φ : CopyMap S' S)
    (ψ : CopyMap S S') (hφ : φ.copies = id) (hψ : ψ.copies = id)
    (hψφ : ∀ z, ψ.toFun (φ.toFun z) = z) (hφψ : ∀ z, φ.toFun (ψ.toFun z) = z)
    (hlift : ∀ w, ∃ f ∈ regularMaps S.ring P.carrier,
      (∀ (r : Root n ℓ) t, S.mapRep P.rep (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w)
    (κ : S.CoverFamily ι) (κ' : S'.CoverFamily ι)
    (hfn : ∀ i z, (κ'.fn i : S'.Point → ℂ) z = (κ.fn i : S.Point → ℂ) (φ.toFun z))
    (hweight : ∀ i s, κ'.weight i s = κ.weight i s) (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty ((P.cechModule κ).Homology Finset.univ c ≃ₗ[ℂ]
      ((φ.pullbackObj P hlift).cechModule κ').Homology Finset.univ c) := by
  have hroot : φ.rootMap = id := funext fun a => Root.ext' (congrFun hφ a.copy) rfl rfl
  have hroot' : ψ.rootMap = id := funext fun a => Root.ext' (congrFun hψ a.copy) rfl rfl
  have hpull : ∀ (m : Finset (Root n ℓ) → S.Point → P.carrier) T z,
      φ.pull m T z = m T (φ.toFun z) := fun m T z => by
    have h := congrFun (congrFun (Forms.reindex_id fun T z => m T (φ.toFun z)) T) z
    rw [CopyMap.pull, hroot, Forms.reindex_apply]
    rwa [Forms.reindex_apply] at h
  have hpull' : ∀ (m : Finset (Root n ℓ) → S'.Point → P.carrier) T z,
      ψ.pull m T z = m T (ψ.toFun z) := fun m T z => by
    have h := congrFun (congrFun (Forms.reindex_id fun T z => m T (ψ.toFun z)) T) z
    rw [CopyMap.pull, hroot', Forms.reindex_apply]
    rwa [Forms.reindex_apply] at h
  have hone : ∀ (g : G), ((g, 1, 1) : EquivGroup G n ℓ) = 1 := fun g =>
    Prod.ext (Subsingleton.elim g 1) rfl
  have hfixed : ∀ (T' : BorelSpace G R₀ n ℓ) (ρ : Representation ℂ (EquivGroup G n ℓ) P.carrier)
      (m : Finset (Root n ℓ) → T'.Point → P.carrier) (g : G), T'.formRep ρ (g, 1, 1) m = m :=
    fun T' ρ m g => by
      rw [show ((g, 1, 1) : StrongGroup G n ℓ) = 1 from Prod.ext (Subsingleton.elim g 1) rfl]
      funext T
      simp [formRep]
  have hgroup : ∀ s, φ.groupHom (torusIncl G n ℓ s) = torusIncl G n ℓ s := fun s =>
    Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (funext fun k => by simp [CopyMap.groupHom, hφ]) rfl)
  have h := nonempty_cechHomology_equiv P (φ.pullbackObj P hlift) κ κ' (MonoidHom.id _)
    Function.surjective_id (fun _ => rfl) hweight
    { toFun := fun m => ⟨φ.pull m.1, φ.pull_mem_cochains m.2.1, hfixed _ _ _⟩
      map_add' := fun m m' => Subtype.ext (map_add φ.pull m.1 m'.1)
      map_smul' := fun r m => Subtype.ext (map_smul φ.pull r m.1) }
    (fun m m' h => Subtype.ext (funext fun T => funext fun z => by
      have h' := congrFun (congrFun (congrArg Subtype.val h) T) (ψ.toFun z)
      have h₀ := (hpull m.1 T (ψ.toFun z)).symm.trans (h'.trans (hpull m'.1 T (ψ.toFun z)))
      rwa [hφψ] at h₀))
    (fun i m m' h => by
      funext T z
      show φ.pull m'.1 T z = (κ'.fn i : S'.Point → ℂ) z • φ.pull m.1 T z
      rw [hpull, hpull, h, hfn]
      rfl)
    (fun m m' h => by
      show φ.pull m'.1 = _
      rw [h]
      refine (φ.totalOp_pull P (φ.isRationalRep_pullRep P.rational) (fun _ _ _ => rfl) rfl m.2.1
        fun r t T => ?_).symm
      rw [CopyMap.rootPart, hone, map_one, Module.End.one_apply])
    1 0
    (fun s m m' h => by
      funext T z
      show formsAction S' (φ.pullRep P.rep) s (φ.pull m.1) T z =
        ((1 : ScaledTorus n ℓ →* ℂˣ) s : ℂ) • φ.pull m'.1 T z
      rw [MonoidHom.one_apply, Units.val_one, one_smul, hpull, h]
      simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, hpull, φ.toFun_smul, map_inv,
        MonoidHom.comp_apply, hgroup]
      rfl)
    (fun m m' h => by
      funext T z
      show Forms.totalSign P.sign (φ.pull m.1) T z = (-1 : ℂ) ^ 0 • φ.pull m'.1 T z
      rw [pow_zero, one_smul, hpull, h]
      simp [Forms.totalSign, hpull])
    (fun w m' _ => ⟨⟨ψ.pull m'.1, ψ.pull_mem_cochains m'.2.1, hfixed _ _ _⟩,
      Subtype.ext (funext fun T => funext fun z => by
        refine (hpull _ T z).trans ((hpull' _ T _).trans ?_)
        rw [hψφ])⟩)
    c
  rw [signedTorusMap_id, MonoidHom.comp_id, mul_twistCharacter_one] at h
  exact h

end Pullback

section Push

variable {T' : BorelSpace G R₀ n (ℓ + 1)} (Q : Projection T' S)
  (X : MixedFactorization T' fun z => F (Q.toMorphism.toFun z))

/-- A factorisation pushed forward has the Čech homology of the one upstairs, in the weights that
the torus of the forgotten copy fixes. -/
theorem nonempty_cechHomology_push (φ : S.CoverFamily ι) (φ' : T'.CoverFamily ι)
    (hfn : ∀ i z, (φ'.fn i : T'.Point → ℂ) z = (φ.fn i : S.Point → ℂ) (Q.toMorphism.toFun z))
    (hweight : ∀ i s,
      φ'.weight i s = φ.weight i (restrictTorus n (Fin.succAboveOrderEmb Q.copy) s))
    (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty (((Q.pushObj X).cechModule φ).Homology Finset.univ c ≃ₗ[ℂ]
      (X.cechModule φ').Homology Finset.univ
        (c.comp (signedTorusMap (restrictTorus n (Fin.succAboveOrderEmb Q.copy))))) := by
  set θ := restrictTorus n (Fin.succAboveOrderEmb Q.copy) with hθdef
  have hsplit : ∀ s : ScaledTorus n (ℓ + 1),
      s = extendTorus n Q.copy (θ s) * copyTorusHom n Q.copy (s.1 Q.copy) := by
    intro s
    refine Prod.ext (funext fun j => ?_) (by simp [extendTorus, copyTorusHom, hθdef, restrictTorus])
    cases j using Fin.succAboveCases Q.copy with
    | x => simp [extendTorus, copyTorusHom, hθdef, restrictTorus]
    | p j => simp [extendTorus, copyTorusHom, hθdef, restrictTorus]
  have hθext : ∀ s, θ (extendTorus n Q.copy s) = s := fun s =>
    Prod.ext (funext fun j => by simp [hθdef, restrictTorus, extendTorus]) rfl
  have hmem : ∀ m ∈ S.fixedCochains (Q.pushObj X).rep,
      Q.flattenFibre X.rep m ∈ T'.fixedCochains X.rep := fun m hm => by
    refine ⟨Q.flatten_mem_cochains X.rep hm.1, fun g => ?_⟩
    have h := Q.formRep_flattenFibre X.rep ((g, 1, 1) : StrongGroup G n ℓ) m
    rw [show S.formRep (Q.fibreRep X.rep) (g, 1, 1) m = m from hm.2 g,
      show extendStrong G n Q.copy ((g, 1, 1) : StrongGroup G n ℓ) = (g, 1, 1) from
        Prod.ext rfl (Prod.ext (funext fun j => by
          cases j using Fin.succAboveCases Q.copy <;> simp [extendStrong]) rfl)] at h
    exact h
  have haction : ∀ (s : ScaledTorus n (ℓ + 1))
      (m : Finset (Root n ℓ) → S.Point → Q.fibreModule X.rep),
      formsAction T' X.rep s (Q.flattenFibre X.rep m) =
        Q.flattenFibre X.rep (formsAction S (Q.fibreRep X.rep) (θ s) m) := fun s m => by
    conv_lhs => rw [hsplit s, map_mul, Module.End.mul_apply]
    rw [show formsAction T' X.rep (copyTorusHom n Q.copy (s.1 Q.copy)) (Q.flattenFibre X.rep m) =
      Q.flattenFibre X.rep m from Q.isFibreInvariant_flatten X.rep m _]
    exact Q.formRep_flattenFibre X.rep ((1 : G), θ s) m
  have h := nonempty_cechHomology_equiv (Q.pushObj X) X φ φ' θ
    (fun s => ⟨_, hθext s⟩) (fun _ => rfl) hweight
    { toFun := fun m => ⟨_, hmem m.1 m.2⟩
      map_add' := fun m m' => Subtype.ext (Q.flattenFibre_add X.rep m.1 m'.1)
      map_smul' := fun r m => Subtype.ext (Q.flatten_smul r fun U x => (m.1 U x).1) }
    (fun m m' h => Subtype.ext (Q.flattenFibre_injective X.rep (congrArg Subtype.val h)))
    (fun i m m' h => by
      funext A z
      show Q.flattenFibre X.rep m'.1 A z =
        (φ'.fn i : T'.Point → ℂ) z • Q.flattenFibre X.rep m.1 A z
      rw [h, hfn]
      exact smul_comm _ _ _)
    (fun m m' h => by
      show Q.flattenFibre X.rep m'.1 = _
      rw [h]
      exact Q.flatten_total X m.2.1)
    1 0
    (fun s m m' h => by
      show formsAction T' X.rep s (Q.flattenFibre X.rep m.1) =
        ((1 : ScaledTorus n (ℓ + 1) →* ℂˣ) s : ℂ) • Q.flattenFibre X.rep m'.1
      rw [MonoidHom.one_apply, Units.val_one, one_smul]
      exact (haction s m.1).trans (congrArg _ h.symm))
    (fun m m' h => by
      show Forms.totalSign X.sign (Q.flattenFibre X.rep m.1) =
        (-1 : ℂ) ^ 0 • Q.flattenFibre X.rep m'.1
      rw [pow_zero, one_smul, h]
      exact (Q.flattenFibre_totalSign X.rep X.sign X.sign_rep m.1).symm)
    (fun w m' hm' => by
      have hi : Q.IsFibreInvariant X.rep m'.1 := fun d => by
        have h1 : (w.comp (signedTorusMap θ) * twistCharacter (1 : ScaledTorus n (ℓ + 1) →* ℂˣ) 0)
            (copyTorusHom n Q.copy d, (1 : ℤˣ)) = 1 := by
          have hθd : θ (copyTorusHom n Q.copy d) = 1 :=
            Prod.ext (funext fun j => by simp [hθdef, restrictTorus, copyTorusHom]) rfl
          rw [mul_twistCharacter_one, MonoidHom.comp_apply]
          show w (θ (copyTorusHom n Q.copy d), 1) = 1
          rw [hθd]
          exact map_one w
        have h2 := congrArg Subtype.val (hm' (copyTorusHom n Q.copy d, (1 : ℤˣ)))
        refine (X.fixedAction_one_right _ m').symm.trans (h2.trans ?_)
        show (((w.comp (signedTorusMap θ) * twistCharacter (1 : ScaledTorus n (ℓ + 1) →* ℂˣ) 0)
          (copyTorusHom n Q.copy d, (1 : ℤˣ)) : ℂˣ) : ℂ) • m'.1 = m'.1
        rw [h1, Units.val_one, one_smul]
      refine ⟨⟨fun U x => ⟨Q.unflatten m'.1 U x, Q.unflatten_mem X.rep m'.2.1 hi U x⟩,
        fun U => Q.unflatten_regular X.rep m'.2.1 hi U, fun g => ?_⟩,
        Subtype.ext (Q.flatten_unflatten m'.1)⟩
      refine Q.flattenFibre_injective X.rep
        (((Q.formRep_flattenFibre X.rep ((g, 1, 1) : StrongGroup G n ℓ) _).symm).trans ?_)
      rw [show extendStrong G n Q.copy ((g, 1, 1) : StrongGroup G n ℓ) = (g, 1, 1) from
        Prod.ext rfl (Prod.ext (funext fun j => by
          cases j using Fin.succAboveCases Q.copy <;> simp [extendStrong]) rfl)]
      refine (congrArg (T'.formRep X.rep (g, 1, 1)) (Q.flatten_unflatten m'.1)).trans ?_
      exact (m'.2.2 g).trans (Q.flatten_unflatten m'.1).symm)
    c
  rw [mul_twistCharacter_one] at h
  exact h

end Push

end EquivariantFactorization

end MatrixFactorization
