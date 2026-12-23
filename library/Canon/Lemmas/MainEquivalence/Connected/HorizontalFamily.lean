import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.AffineGroup.TorsorLifting.SplitForms
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections
import Canon.Lemmas.MainEquivalence.Connected.FamilyConnection
import Canon.Lemmas.MainEquivalence.Connected.HorizontalRow
import Canon.Lemmas.MainEquivalence.Connected.SmoothElimination

/-!
# Horizontal lines in a family

In a family of torsors with connection on a curve, the members that have a section of an associated
bundle, with values in a cone, whose line is horizontal form a closed set: such sections are the
zeros of homogeneous equations over the parameters.

## Main results

* `MvPolynomial.exists_opens_forall_row_eq_zero`: the equations.
* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.exists_opens_isHorizontalLine`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve bijective_chart_baseChange)
open LanglandsStatement.ProjectiveLine (baseDerivation_tmul)

universe u

/-- A finite projective module is the image of an idempotent matrix, after every change of
rings. -/
theorem Module.exists_idempotent_coordinates (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ (N : ℕ) (w : Fin N → M) (e : Fin N → Fin N → R), ∀ (K : Type u) [CommRing K] [Algebra R K],
      (∀ z : K ⊗[R] M, ∃ v : Fin N → K, (∀ i, ∑ j, e i j • v j = v i) ∧ ∑ j, v j ⊗ₜ w j = z) ∧
        ∀ v : Fin N → K, (∀ i, ∑ j, e i j • v j = v i) → ∑ j, v j ⊗ₜ[R] w j = 0 → v = 0 := by
  obtain ⟨N, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let w (j : Fin N) : M := p (Pi.single j 1)
  have hw (x : M) : ∑ j, s x j • w j = x := by
    refine .trans ?_ ((congrArg p (pi_eq_sum_univ' (s x)).symm).trans (DFunLike.congr_fun hs x))
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (map_smul p _ _).symm
  refine ⟨N, w, fun i j ↦ s (w j) i, fun K _ _ ↦ ?_⟩
  let t (i : Fin N) : K ⊗[R] M →ₗ[R] K :=
    TensorProduct.rid R K ∘ₗ (LinearMap.proj i ∘ₗ s).lTensor K
  have ht (i) (a : K) (x : M) : t i (a ⊗ₜ x) = s x i • a := by simp [t]
  have ht' (v : Fin N → K) (i) : t i (∑ j, v j ⊗ₜ[R] w j) = ∑ j, s (w j) i • v j := by
    simp [ht]
  refine ⟨fun z ↦ ⟨fun i ↦ t i z, ?_⟩, fun v hv h0 ↦ funext fun i ↦ ?_⟩
  · have : ∑ j, t j z ⊗ₜ[R] w j = z := by
      induction z with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, Finset.sum_add_distrib, hx, hy]
      | tmul a x => simp only [ht, smul_tmul, ← tmul_sum, hw]
    exact ⟨fun i ↦ by rw [← ht', this], this⟩
  · rw [← hv, ← ht', h0, map_zero, Pi.zero_apply]

namespace MvPolynomial

/-- **Horizontal lines in a cone are a closed condition.** -/
theorem exists_opens_forall_row_eq_zero {k R S : Type u} {A : Type*} [CommRing k] [CommRing R]
    [CommRing S] [CommRing A] [Algebra k A] [Algebra k R] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [Algebra.Smooth R S] [Module.FaithfullyFlat R S] {N n : ℕ}
    (e : Fin N → Fin N → R) (w z : Fin N → Fin n → S) (a : Fin n → A) :
    ∃ U : TopologicalSpace.Opens (PrimeSpectrum R), ∀ (K : Type u) [Field K] [IsAlgClosed K]
      [Algebra R K] [Algebra k K] [IsScalarTower k R K],
      PrimeSpectrum.comap (algebraMap R K) ⊥ ∈ U ↔ ∀ v : Fin N → K,
        (∀ i, ∑ j, e i j • v j = v i) →
        IsConeSpecialization k a (fun l ↦ ∑ j, v j ⊗ₜ[R] w j l) →
        (∀ i l, (∑ j, v j ⊗ₜ[R] w j i) * (∑ j, v j ⊗ₜ[R] z j l) =
          (∑ j, v j ⊗ₜ[R] w j l) * ∑ j, v j ⊗ₜ[R] z j i) → v = 0 := by
  let row (w : Fin N → Fin n → S) (l : Fin n) : MvPolynomial (Fin N) S := ∑ j, C (w j l) * X j
  have hrow (w) (l) : (row w l).IsHomogeneous 1 :=
    .sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _
  let ι := Fin N ⊕ {F : ℕ × MvPolynomial (Fin n) k // F.2.IsHomogeneous F.1 ∧ aeval a F.2 = 0} ⊕
    Fin n × Fin n
  let F : ι → MvPolynomial (Fin N) S := Sum.elim
    (fun i ↦ ∑ j, C (algebraMap R S (e i j)) * X j - X i)
    (Sum.elim (fun F ↦ aeval (row w) F.1.2)
      fun p ↦ row w p.1 * row z p.2 - row w p.2 * row z p.1)
  let d : ι → ℕ := Sum.elim (fun _ ↦ 1) (Sum.elim (fun F ↦ 1 * F.1.1) fun _ ↦ 1 + 1)
  have hF (i : ι) : (F i).IsHomogeneous (d i) := by
    rcases i with i | i | i
    · exact (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _).sub (isHomogeneous_X _ _)
    · exact i.2.1.aeval _ (hrow w)
    · exact ((hrow w _).mul (hrow z _)).sub ((hrow w _).mul (hrow z _))
  obtain ⟨U, hU⟩ := exists_opens_forall_eq_zero_iff (R := R) F hF
  refine ⟨U, fun K _ _ _ _ _ ↦ (hU K).trans (forall_congr' fun v ↦ ?_)⟩
  let i₁ : S →ₐ[R] K ⊗[R] S := Algebra.TensorProduct.includeRight
  let θ : MvPolynomial (Fin N) S →ₐ[k] K ⊗[R] S :=
    { eval₂Hom i₁.toRingHom fun j ↦ v j ⊗ₜ[R] 1 with
      commutes' r := by
        refine (eval₂_C _ _ _).trans ?_
        rw [IsScalarTower.algebraMap_apply k R S]
        refine (i₁.commutes _).trans ?_
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply] }
  have hθ (w) (l) : θ (row w l) = ∑ j, v j ⊗ₜ[R] w j l := by
    refine (eval₂_sum _ _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [eval₂_mul, eval₂_C, eval₂_X]
    exact (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by rw [one_mul, mul_one])
  have h₁ (i) : θ (F (.inl i)) = (∑ j, e i j • v j - v i) ⊗ₜ[R] 1 := by
    rw [sub_tmul, sum_tmul]
    refine (map_sub θ _ _).trans (congrArg₂ (· - ·) ((map_sum θ _ _).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)) (eval₂_X _ _ _))
    refine (eval₂_mul _ _).trans ?_
    rw [eval₂_C, eval₂_X]
    exact (congrArg (· * _) (i₁.commutes _)).trans (Algebra.smul_def _ _).symm
  have h₂ (f) : θ (F (.inr (.inl f))) = aeval (fun l ↦ ∑ j, v j ⊗ₜ[R] w j l) f.1.2 := by
    refine (comp_aeval_apply (φ := θ) _ _).trans ?_
    simp only [hθ]
  have h₃ (i l) : θ (F (.inr (.inr (i, l)))) = (∑ j, v j ⊗ₜ[R] w j i) * (∑ j, v j ⊗ₜ[R] z j l) -
      (∑ j, v j ⊗ₜ[R] w j l) * ∑ j, v j ⊗ₜ[R] z j i := by
    rw [← hθ, ← hθ, ← hθ, ← hθ, ← map_mul, ← map_mul, ← map_sub]
    rfl
  rw [← and_imp, ← and_imp]
  refine imp_congr_left ⟨fun h ↦ ⟨⟨fun i ↦ ?_, fun d f hf ha ↦ ?_⟩, fun i l ↦ ?_⟩, fun h i ↦ ?_⟩
  · exact sub_eq_zero.1 ((Algebra.TensorProduct.includeLeft (S := R) : K →ₐ[R] K ⊗[R] S).toRingHom
      |>.injective (((h₁ i).symm.trans (h (.inl i))).trans (zero_tmul K 1).symm))
  · exact (h₂ ⟨(d, f), hf, ha⟩).symm.trans (h _)
  · exact sub_eq_zero.1 ((h₃ i l).symm.trans (h _))
  · rcases i with i | i | ⟨i, l⟩
    · exact (h₁ i).trans (by rw [h.1.1, sub_self, zero_tmul])
    · exact (h₂ i).trans (h.1.2 _ _ i.2.1 i.2.2)
    · exact (h₃ i l).trans (sub_eq_zero.2 (h.2 i l))

end MvPolynomial

namespace HopfAlgebra.AffineTorsor

variable {k H R R' A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] [CommRing A] [Algebra k A] [Algebra R R'] [IsScalarTower k R R']
  {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}

/-- The functions on a torsor over a chart after a change of the parameters. -/
theorem Hom.exists_injective_tmul [Algebra R P.A] [IsScalarTower k R P.A]
    [IsScalarTower R (R ⊗[k] A) P.A]
    (f : Hom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R R') (AlgHom.id k A)) P P') :
    ∃ g : R' ⊗[R] P.A →ₐ[k] P'.A, Function.Injective g ∧
      ∀ s a, g (s ⊗ₜ a) = algebraMap (R' ⊗[k] A) P'.A (s ⊗ₜ 1) * f.toAlgHom a := by
  let i : R' →ₐ[k] P'.A := (IsScalarTower.toAlgHom k (R' ⊗[k] A) P'.A).comp
    (Algebra.TensorProduct.includeLeft : R' →ₐ[k] R' ⊗[k] A)
  let : Algebra R' P'.A := i.toRingHom.toAlgebra
  let : Algebra R P'.A := (i.toRingHom.comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' P'.A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k R' P'.A := IsScalarTower.of_algHom i
  let j : P.A →ₐ[R] P'.A :=
    { f.toAlgHom with
      commutes' := fun r ↦ by
        refine (congrArg f.toAlgHom (IsScalarTower.algebraMap_apply R (R ⊗[k] A) P.A r)).trans
          ((f.map_algebraMap _).trans (congrArg (algebraMap (R' ⊗[k] A) P'.A) ?_))
        exact congrArg (algebraMap R R' r ⊗ₜ[k] ·) (map_one (AlgHom.id k A)) }
  let g : R' ⊗[R] P.A →ₐ[R'] P'.A :=
    Algebra.TensorProduct.lift (Algebra.ofId R' P'.A) j fun _ _ ↦ Commute.all _ _
  have hg (s a) : g (s ⊗ₜ a) = algebraMap (R' ⊗[k] A) P'.A (s ⊗ₜ 1) * f.toAlgHom a := rfl
  obtain ⟨e, he, he'⟩ := bijective_chart_baseChange (k := k) (R := R) R' (A := A) (M₀ := P.A)
  obtain ⟨e', he''⟩ := f.exists_equiv_tmul
  refine ⟨g.restrictScalars k, ?_, hg⟩
  have h0 (x y) : (e' ∘ e) (x + y) = (e' ∘ e) x + (e' ∘ e) y :=
    (congrArg e' (he' x y)).trans (map_add e' _ _)
  have h (z) : g z = e' (e z) := by
    induction z with
    | zero => rw [map_zero, ← map_zero (AddMonoidHom.mk' (e' ∘ e) h0)]; rfl
    | add x y hx hy => rw [map_add, hx, hy, he', map_add]
    | tmul s a => rw [he, he'', hg]
  exact fun x y hxy ↦ e.injective (e'.injective ((h x).symm.trans (hxy.trans (h y))))

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

open MainEquivalence (IsHorizontalLine)
open MvPolynomial (IsConeSpecialization)

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [CommRing R] [Algebra k R] {C : TwoChartCurve k} [Nontrivial C.A₀] [Algebra.Smooth k C.A₀]
  {E : C.CoordinateFields} {T : TwoChartTorsor H C R} {n : ℕ} {c : Fin n → Fin n → H}

/-- **The members of a family without horizontal lines in a cone form an open set.** -/
theorem FamilyConnection.exists_opens_isHorizontalLine (κ : FamilyConnection E T)
    (hc : FDComod.IsComatrix (k := k) c) {m : ℤ} (hT : Function.Surjective (T.cech c m))
    {A : Type*} [CommRing A] [Algebra k A] (a : Fin n → A) :
    ∃ U : TopologicalSpace.Opens (PrimeSpectrum R), ∀ (K : Type u) [Field K] [IsAlgClosed K]
      [Algebra k K] (f : R →ₐ[k] K) (T' : TwoChartTorsor H C K) (κ' : FamilyConnection E T')
      (h : Hom f T T'), h.IsHorizontal κ κ' → (PrimeSpectrum.comap f.toRingHom ⊥ ∈ U ↔
        ∀ w ∈ T'.sections c m, IsHorizontalLine k a κ'.conn₀ (w.1 : Fin n → T'.P₀.A) → w = 0) := by
  obtain ⟨hfin, hproj⟩ := T.finite_projective_sections hc hT
  obtain ⟨N, w, e, he⟩ := Module.exists_idempotent_coordinates R (LinearMap.ker (T.cechBase c m))
  let : Algebra R T.P₀.A :=
    ((algebraMap (R ⊗[k] C.A₀) T.P₀.A).comp (algebraMap R (R ⊗[k] C.A₀))).toAlgebra
  have : IsScalarTower R (R ⊗[k] C.A₀) T.P₀.A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k R T.P₀.A := .to₁₂₄ k R (R ⊗[k] C.A₀) T.P₀.A
  have := T.P₀.isTorsor.smooth
  have : Algebra.Smooth R T.P₀.A := .comp R (R ⊗[k] C.A₀) T.P₀.A
  have := T.P₀.isTorsor.faithfullyFlat
  have : Module.FaithfullyFlat R T.P₀.A := .trans R (R ⊗[k] C.A₀) T.P₀.A
  obtain ⟨U, hU⟩ := MvPolynomial.exists_opens_forall_row_eq_zero (k := k) e
    (fun j l ↦ ((w j).1.1 : Fin n → T.P₀.A) l)
    (fun j l ↦ κ.conn₀ (((w j).1.1 : Fin n → T.P₀.A) l)) a
  refine ⟨U, fun K _ _ _ f T' κ' h hh ↦ ?_⟩
  let : Algebra R K := f.toRingHom.toAlgebra
  have : IsScalarTower k R K := .of_algHom f
  obtain ⟨g, hg, hg'⟩ := AffineTorsor.Hom.exists_injective_tmul (R := R) (R' := K) h.hom₀
  obtain ⟨s, hs⟩ := Hom.exists_sectionsEquiv (h : Hom (IsScalarTower.toAlgHom k R K) T T') hc hT
  have hconn (r : K) (x : T.P₀.A) : κ'.conn₀ (g (r ⊗ₜ x)) = g (r ⊗ₜ κ.conn₀ x) := by
    rw [hg', hg', Derivation.leibniz, κ'.isConnection₀.apply_algebraMap, baseDerivation_tmul,
      Derivation.map_one_eq_zero, tmul_zero, map_zero, smul_zero, add_zero, smul_eq_mul,
      hh.isRestriction₀ x, map_one, one_mul]
  have hval (v : Fin N → K) (l) : ((s (∑ j, v j ⊗ₜ w j)).1.1 : Fin n → T'.P₀.A) l =
      g (∑ j, v j ⊗ₜ ((w j).1.1 : Fin n → T.P₀.A) l) := by
    let F : LinearMap.ker (T'.cechBase c m) →+ T'.P₀.A :=
      ⟨⟨fun x ↦ (x.1.1 : Fin n → T'.P₀.A) l, rfl⟩, fun _ _ ↦ rfl⟩
    refine (map_sum (F.comp s.toAddMonoidHom) _ _).trans (.trans ?_ (map_sum g _ _).symm)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine (congrFun (congrArg (fun x ↦ (x.1 : Fin n → T'.P₀.A)) (hs (v j) (w j))) l).trans ?_
    exact (Algebra.smul_def (v j ⊗ₜ[k] (1 : C.A₀)) _).trans (hg' _ _).symm
  have hline (v : Fin N → K) : IsHorizontalLine k a κ'.conn₀
      ((s (∑ j, v j ⊗ₜ w j)).1.1 : Fin n → T'.P₀.A) ↔
      IsConeSpecialization k a (fun l ↦ ∑ j, v j ⊗ₜ[R] ((w j).1.1 : Fin n → T.P₀.A) l) ∧
        ∀ i l, (∑ j, v j ⊗ₜ[R] ((w j).1.1 : Fin n → T.P₀.A) i) *
          (∑ j, v j ⊗ₜ[R] κ.conn₀ (((w j).1.1 : Fin n → T.P₀.A) l)) =
          (∑ j, v j ⊗ₜ[R] ((w j).1.1 : Fin n → T.P₀.A) l) *
            ∑ j, v j ⊗ₜ[R] κ.conn₀ (((w j).1.1 : Fin n → T.P₀.A) i) := by
    have h₁ (l) : κ'.conn₀ (g (∑ j, v j ⊗ₜ ((w j).1.1 : Fin n → T.P₀.A) l)) =
        g (∑ j, v j ⊗ₜ κ.conn₀ (((w j).1.1 : Fin n → T.P₀.A) l)) := by
      simp only [map_sum, hconn]
    rw [show ((s (∑ j, v j ⊗ₜ w j)).1.1 : Fin n → T'.P₀.A) = _ from funext (hval v)]
    refine ⟨fun h ↦ ⟨fun d F hF ha ↦ hg ?_, fun i l ↦ hg ?_⟩,
      fun h ↦ ⟨h.1.trans (MvPolynomial.isConeSpecialization_comp _ g), fun i l ↦ ?_⟩⟩
    · rw [map_zero, MvPolynomial.comp_aeval_apply]
      exact h.1 d F hF ha
    · simpa only [map_mul, h₁] using h.2 i l
    · simpa only [map_mul, h₁] using congrArg g (h.2 i l)
  have hsec (x) : x ∈ LinearMap.ker (T'.cechBase c m) ↔ x ∈ T'.sections c m := by
    simp [T'.cechBase_apply]
  refine (hU K).trans ⟨fun h0 w' hw' hl ↦ ?_, fun h0 v hv hcone hmul ↦ (he K).2 v hv ?_⟩
  · obtain ⟨v, hv, hz⟩ := (he K).1 (s.symm ⟨w', (hsec w').2 hw'⟩)
    have hz' := (congrArg s hz).trans (s.apply_symm_apply _)
    obtain ⟨h₁, h₂⟩ := (hline v).1 (by rw [hz']; exact hl)
    rw [h0 v hv h₁ h₂] at hz'
    simpa using (congrArg Subtype.val hz').symm
  · refine s.injective ((Subtype.ext (h0 _ ((hsec _).1 (s _).2) ((hline v).2 ⟨hcone, hmul⟩))).trans
      (map_zero s).symm)

end ClassicalLanglands.BunG.TwoChartTorsor
