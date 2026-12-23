import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Pullback
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.BaseChange

/-!
# The universal level frame

The changes of a level frame of a family of torsors are the points of a basic open subset of an
affine space over the parameters.  So every family with a level frame has a universal one over a
smooth algebra over its parameters.

## Main results

* `MvPolynomial.exists_smooth_isUnit`: basic open subsets of an affine space.
* `SatakeTheory.MainEquivalence.exists_smooth_coordinates`: derivations of a family over a basic open
  subset of an affine space.
* `SatakeTheory.MainEquivalence.exists_universalLevelFrame`: the universal level frame.
-/

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor
open TrivSqZeroExt (fstHom inl inr)

/-- **Basic open subsets of an affine space** over an algebra are smooth. Their points are the
points of the affine space at which the polynomial is invertible. -/
theorem MvPolynomial.exists_smooth_isUnit {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {σ : Type} [Finite σ] (v : MvPolynomial σ R) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (f : R →ₐ[k] R') (x : σ → R'),
      f.toRingHom.Smooth ∧ IsUnit (aevalTower f x v) ∧ ∀ {S : Type u} [CommRing S] [Algebra k S],
        (∀ {p q : R' →ₐ[k] S}, p.comp f = q.comp f → (∀ s, p (x s) = q (x s)) → p = q) ∧
        ∀ (g : R →ₐ[k] S) (y : σ → S), IsUnit (aevalTower g y v) →
          ∃ p : R' →ₐ[k] S, p.comp f = g ∧ ∀ s, p (x s) = y s := by
  let ι := IsScalarTower.toAlgHom k (MvPolynomial σ R) (Localization.Away v)
  refine ⟨_, inferInstance, inferInstance, ι.comp (IsScalarTower.toAlgHom k R _),
    fun s ↦ ι (.X s), ?_, ?_, fun {S} _ _ ↦ ⟨fun h₁ h₂ ↦
      IsLocalization.algHom_ext (.powers v) (algHom_ext' h₁ h₂), fun g y hy ↦ ?_⟩⟩
  · have : Algebra.Smooth (MvPolynomial σ R) (Localization.Away v) := .of_isLocalization_Away v
    have : Algebra.Smooth R (MvPolynomial σ R) := ⟨inferInstance, inferInstance⟩
    exact (RingHom.smooth_algebraMap.2 this).comp (RingHom.smooth_algebraMap.2 ‹_›)
  · convert IsLocalization.Away.algebraMap_isUnit (S := Localization.Away v) v
    exact DFunLike.congr_fun (algHom_ext' (by ext; simp) (by simp) : aevalTower _ _ = ι) v
  · have hv (a : Submonoid.powers v) : IsUnit (aevalTower g y a) := by
      obtain ⟨_, n, rfl⟩ := a
      simpa using hy.pow n
    exact ⟨IsLocalization.liftAlgHom hv, AlgHom.ext fun r ↦ by simp [ι], fun s ↦ by simp [ι]⟩

namespace SatakeTheory.MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n ℓ N : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R}

/-- Derivations along maps out of a basic open subset of an affine space over a family are the pairs
of a derivation of the family and a change of the coordinates. -/
theorem exists_smooth_coordinates {σ : Type} [Finite σ] (v : MvPolynomial σ R) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (f : R →ₐ[k] R') (x : σ → R'),
      f.toRingHom.Smooth ∧ IsUnit (MvPolynomial.aevalTower f x v) ∧
      (∀ y : σ → R, IsUnit (v.eval y) → ∃ g : R' →ₐ[k] R, ∀ a, g (f a) = a) ∧
      ∀ {T' : TwoChartTorsor H C R'} (h : TwoChartTorsor.Hom f T T') {S : Type u} [CommRing S]
        [Algebra k S] {f' : R' →ₐ[k] S} {T'' : TwoChartTorsor H C S}
        (h' : TwoChartTorsor.Hom f' T' T''), Function.Bijective fun D : FamilyDerivation h' ↦
          (D.precomp h, fun s ↦ D.base (x s)) := by
  obtain ⟨R', _, _, f, x, hf, hx, hx'⟩ := MvPolynomial.exists_smooth_isUnit (k := k) v
  refine ⟨R', _, _, f, x, hf, hx, fun y hy ↦ ?_, fun {T'} h {S} _ _ f' T'' h' ↦
    ⟨fun D D' e ↦ ?_, fun ⟨E, y⟩ ↦ ?_⟩⟩
  · obtain ⟨g, hg, -⟩ := hx'.2 (.id k R) y hy
    exact ⟨g, DFunLike.congr_fun hg⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have e₃ : dualHom f' D.base D.leibniz = dualHom f' D'.base D'.leibniz := hx'.1
      (AlgHom.ext fun a ↦ congrArg (inl (f' (f a)) + inr ·)
        (LinearMap.congr_fun (congrArg FamilyDerivation.base e₁) a))
      fun s ↦ congrArg (inl (f' (x s)) + inr ·) (congrFun e₂ s)
    refine FamilyDerivation.eq_of_precomp_eq (LinearMap.ext fun a ↦ ?_) e₁
    simpa [dualHom_apply] using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e₃ a)
  · let g := dualHom (f'.comp f) E.base E.leibniz
    have hg : (fstHom k S S).comp g = f'.comp f := AlgHom.ext fun a ↦ by simp [g, dualHom_apply]
    have hu : (fstHom k S S).comp (MvPolynomial.aevalTower g fun s ↦ inl (f' (x s)) + inr (y s)) =
        f'.comp (MvPolynomial.aevalTower f x) := by
      ext a
      · simpa using DFunLike.congr_fun hg a
      · simp
    obtain ⟨p, hp, hp'⟩ := hx'.2 g (fun s ↦ inl (f' (x s)) + inr (y s)) <|
      TrivSqZeroExt.isUnit_iff_isUnit_fst.2 <| (DFunLike.congr_fun hu v).symm ▸ hx.map f'
    have hpf : (fstHom k S S).comp p = f' := hx'.1 (by rw [AlgHom.comp_assoc, hp, hg])
      fun s ↦ by simp [hp']
    obtain ⟨D, hD, hDE⟩ := E.exists_precomp_eq_of_algHom p (DFunLike.congr_fun hpf) fun r ↦ by
      simp [show p (f r) = g r from DFunLike.congr_fun hp r, g, dualHom_apply]
    exact ⟨D, Prod.ext hDE (funext fun s ↦ by simp [hD, hp'])⟩

/-- **The universal level frame** over a family with a level frame: there is a smooth algebra over
the parameters, with a retraction, over which the family has a level frame such that the derivations
along the maps out of it are the pairs of a derivation of the family and a change of the frame. -/
theorem exists_universalLevelFrame (hc : FDComod.IsComatrix (k := k) c)
    {φ₀ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})} (hφ₀ : IsLevelFrame T φ₀) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (f : R →ₐ[k] R') (g : R' →ₐ[k] R),
      f.toRingHom.Smooth ∧ (∀ a, g (f a) = a) ∧
      ∀ {T' : TwoChartTorsor H C R'} (h : TwoChartTorsor.Hom f T T'),
        ∃ φ : Fin ℓ → EvalModule T'.P₀ c (Ideal.span {C.t ^ N}), IsLevelFrame T' φ ∧
          ∀ {S : Type u} [CommRing S] [Algebra k S] {f' : R' →ₐ[k] S} {T'' : TwoChartTorsor H C S}
            (h' : TwoChartTorsor.Hom f' T' T''), Function.Bijective fun D : FamilyDerivation h' ↦
              (D.precomp h, (fun j ↦ D.eval₀ (φ j) : Fin ℓ → EvalModule T''.P₀ c _)) := by
  obtain ⟨b, hb⟩ := id hφ₀
  let U : Matrix (Fin N × Fin ℓ) (Fin N × Fin ℓ) (MvPolynomial ((Fin N × Fin ℓ) × Fin ℓ) R) :=
    .of fun p q ↦ ∑ s, .C (b.repr (((1 : R) ⊗ₜ[k] C.t ^ (q.1 : ℕ)) • b s) p) * .X (s, q.2)
  have hU {S : Type u} [CommRing S] [Algebra k S] {f : R →ₐ[k] S} {T' : TwoChartTorsor H C S}
      (h : TwoChartTorsor.Hom f T T')
      {b' : Module.Basis (Fin N × Fin ℓ) S (EvalModule T'.P₀ c (Ideal.span {C.t ^ N}))}
      (hb' : ∀ i, EvalModule.map h.hom₀ (b i) = b' i) (y : (Fin N × Fin ℓ) × Fin ℓ → S) :
      MvPolynomial.aevalTower f y U.det =
        b'.det fun q ↦ ((1 : S) ⊗ₜ[k] C.t ^ (q.1 : ℕ)) • ∑ s, y (s, q.2) • b' s := by
    rw [AlgHom.map_det, Module.Basis.det_apply]
    congr 1
    ext p q
    have hr (z) : b'.repr (EvalModule.map h.hom₀ z) p = f (b.repr z p) := by
      conv_lhs => rw [← b.sum_repr z, map_sum]
      simp_rw [LinearMap.map_smulₛₗ, hb']
      exact congrFun (b'.repr_sum_self _) p
    have hm (s) : b'.repr (((1 : S) ⊗ₜ[k] C.t ^ (q.1 : ℕ)) • b' s) p =
        f (b.repr (((1 : R) ⊗ₜ[k] C.t ^ (q.1 : ℕ)) • b s) p) := by
      rw [← hr, EvalModule.map_smul, hb']
      simp
    simp only [U, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.aevalTower_C, MvPolynomial.aevalTower_X, Module.Basis.toMatrix_apply,
      Finset.smul_sum, smul_comm _ (y _), map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, hm, smul_eq_mul, mul_comm]
  obtain ⟨R', _, _, f, x, hf, hx, hg, hD⟩ := exists_smooth_coordinates (T := T) U.det
  obtain ⟨g, hg⟩ := hg (fun p ↦ b.repr (φ₀ p.2) p.1) <| by
    have hid (i) : EvalModule.map (TwoChartTorsor.Hom.id T).hom₀ (b i) = b i := by
      obtain ⟨v, hv⟩ := EvalModule.mk_surjective _ _ _ (b i)
      exact hv ▸ rfl
    refine ((hU (.id T) hid _).trans ?_).symm ▸ isUnit_one
    simp_rw [b.sum_repr, ← hb]
    exact b.det_self
  refine ⟨R', _, _, f, g, hf, hg, fun {T'} h ↦ ?_⟩
  obtain ⟨b', hb'⟩ := hφ₀.map hc h
  replace hb' (i) : EvalModule.map h.hom₀ (b i) = b' i := by
    rw [hb', hb, EvalModule.map_smul]
    simp
  refine ⟨fun j ↦ ∑ s, x (s, j) • b' s, ?_, fun {S} _ _ f' T'' h' ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := (Module.Basis.is_basis_iff_det b').2 (hU h hb' x ▸ hx)
    exact ⟨.mk h₁ h₂.ge, fun i ↦ Module.Basis.mk_apply ..⟩
  obtain ⟨b'', hb''⟩ := (hφ₀.map hc h).map hc h'
  replace hb'' (i) : EvalModule.map h'.hom₀ (b' i) = b'' i := by
    rw [hb'', ← hb', hb, EvalModule.map_smul, EvalModule.map_smul]
    simp
  have hev (D : FamilyDerivation h') (j) : D.eval₀ (∑ s, x (s, j) • b' s) =
      ∑ s, f' (x (s, j)) • (D.precomp h).eval₀ (b s) + ∑ s, D.base (x (s, j)) • b'' s := by
    have hp (s) : D.eval₀ (EvalModule.map h.hom₀ (b s)) = (D.precomp h).eval₀ (b s) := by
      obtain ⟨v, hv⟩ := EvalModule.mk_surjective _ _ _ (b s)
      exact hv ▸ rfl
    simp_rw [map_sum, D.eval₀_smul, hb'', ← hb', hp, Finset.sum_add_distrib]
  refine ⟨fun D D' e ↦ ?_, fun ⟨E, e⟩ ↦ ?_⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    refine (hD h h').1 (Prod.ext e₁ (funext fun p ↦ ?_))
    have e₃ := ((hev D p.2).symm.trans (congrFun e₂ p.2)).trans (hev D' p.2)
    rw [show D.precomp h = D'.precomp h from e₁, add_right_inj] at e₃
    have := congrArg (b''.repr · p.1) e₃
    simpa only [b''.repr_sum_self] using this
  · obtain ⟨D, hDE⟩ := (hD h h').2
      (E, fun p ↦ b''.repr (e p.2 - ∑ s, f' (x (s, p.2)) • E.eval₀ (b s)) p.1)
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hDE
    refine ⟨D, Prod.ext e₁ (funext fun j ↦ (hev D j).trans ?_)⟩
    simp_rw [show D.precomp h = E from e₁, show ∀ s, D.base (x s) = _ from congrFun e₂,
      b''.sum_repr]
    exact add_sub_cancel _ _

end SatakeTheory.MainEquivalence
