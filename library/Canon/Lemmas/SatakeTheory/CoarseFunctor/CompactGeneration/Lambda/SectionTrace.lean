/-
Derivations of a torsor from endomorphisms of its bundle at the generic point, and their traces.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EulerTrace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.FormBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.FormDerivations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Trace

/-!
# Infinitesimal automorphisms of a torsor on a curve and their traces

An endomorphism of the bundle of a faithful comatrix that kills the invariant forms is the action of
an infinitesimal automorphism of the torsor.  Its traces on the cohomology of the twists of the
bundle are those on the Čech complex.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.exists_atiyah_toFibre`
* `SatakeTheory.CoarseFunctor.Lambda.eulerTrace_eq`
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct SatakeTheory.CoarseFunctor.Point
open HopfAlgebra (AffineTorsor PointDerivation)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

section Trace

variable {k K V M N : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Operators that correspond under an isomorphism have the same trace. -/
theorem trace_eq_of_equiv (e : M ≃ₗ[k] N) {f : End k M} {g : End k N} (h : ∀ v, e (f v) = g (e v)) :
    LinearMap.trace k M f = LinearMap.trace k N g := by
  rw [← LinearMap.trace_conj' f e]
  refine congrArg _ (LinearMap.ext fun v ↦ ?_)
  rw [LinearEquiv.conj_apply_apply, h, e.apply_symm_apply]

/-- **The trace on the first cohomology** on two charts. -/
theorem trace_onH1_eq_trace_mapQ [IsAlgClosed k] [IsCurveField k K] {L : Place k K → Submodule k V}
    (hL : IsLatticeFamily L) {t : K} (ht : Transcendental k t) (g : M →ₗ[k] V)
    (hgM : ∀ v, v ∈ Set.range g ↔ ∀ x : Place k K, t ∈ x.ring → t⁻¹ ∈ x.ring → v ∈ L x)
    {D : Submodule k M} (hD : ∀ a, a ∈ D ↔ ∃ v₀ v₁ : V, (∀ x : Place k K, t ∈ x.ring → v₀ ∈ L x) ∧
      (∀ x : Place k K, t⁻¹ ∈ x.ring → v₁ ∈ L x) ∧ v₀ + v₁ = g a) {X : endomorphisms L}
    {f : End k M} (hf : D ≤ D.comap f) (hX : ∀ a, g (f a) = X.1 (g a)) :
    LinearMap.trace k (M ⧸ D) (D.mapQ D f hf) = LinearMap.trace k (H1 L) (onH1 L X) := by
  obtain ⟨e, he⟩ := exists_quotient_equiv_H1 hL ht g hgM hD
  refine trace_eq_of_equiv e fun v ↦ ?_
  obtain ⟨v, rfl⟩ := D.mkQ_surjective v
  exact he X.1 X.2 f hX v

end Trace

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {T : TwoChartTorsor H C k} {ψ : k ⊗[k] C.A →ₐ[k] F} {n : ℕ}
  {c : Fin n → Fin n → H}

/-- The action of a derivation over the first chart at the generic point. -/
theorem toFibre₀_mapRows {h : Atiyah T} {X : T.Fibre ψ c →ₗ[F] T.Fibre ψ c}
    (hX : ∀ v, T.toFibre ψ c (h.mapRows v) = X (T.toFibre ψ c v)) (v : T.P₀.rows c) :
    T.toFibre₀ ψ c (h.isDerivation₀.mapRows v) = X (T.toFibre₀ ψ c v) := by
  rw [← T.toFibre_mapRows₀, ← T.toFibre_mapRows₀, ← hX]
  exact congrArg _ (Subtype.ext (funext fun j ↦ (h.map_ι₀ _).symm))

/-- The action of a derivation over the second chart at the generic point. -/
theorem toFibre₁_mapRows {h : Atiyah T} {X : T.Fibre ψ c →ₗ[F] T.Fibre ψ c}
    (hX : ∀ v, T.toFibre ψ c (h.mapRows v) = X (T.toFibre ψ c v)) (v : T.P₁.rows c) :
    T.toFibre₁ ψ c (h.isDerivation₁.mapRows v) = X (T.toFibre₁ ψ c v) := by
  rw [← T.toFibre_mapRows₁, ← T.toFibre_mapRows₁, ← hX]
  exact congrArg _ (Subtype.ext (funext fun j ↦ (h.map_ι₁ _).symm))

/-- Roots at the generic point are roots on sections. -/
theorem applyRoots_mapRows (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) {h : Atiyah T} {X : T.Fibre ψ c →ₗ[F] T.Fibre ψ c}
    (hX : ∀ v, T.toFibre ψ c (h.mapRows v) = X (T.toFibre ψ c v)) {l : List ℤ}
    (hl : ∀ v, applyRoots (X : T.Fibre ψ c →+ T.Fibre ψ c) l v = 0) (v : T.P.rows c) :
    applyRoots (h.mapRows (c := c)).toAddMonoidHom l v = 0 :=
  T.toFibre_injective hψ hc ((map_applyRoots hX l v).trans ((hl _).trans (map_zero _).symm))

/-- The constants act on sections at the generic point. -/
theorem toFibre_smul_const (r : k) (v : T.P.rows c) :
    T.toFibre ψ c (r • v) = r • T.toFibre ψ c v := by
  rw [← algebraMap_smul (k ⊗[k] C.A) r v, T.toFibre_smul, ψ.commutes, algebraMap_smul]

/-- The constants act on sections at the generic point. -/
theorem toFibre₀_smul_const (r : k) (v : T.P₀.rows c) :
    T.toFibre₀ ψ c (r • v) = r • T.toFibre₀ ψ c v := by
  rw [← algebraMap_smul (k ⊗[k] C.A₀) r v, T.toFibre₀_smul, (C.res₀ k).commutes, ψ.commutes,
    algebraMap_smul]

variable [IsAlgClosed k] [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)]

/-- **An endomorphism of an associated bundle that kills the invariant forms** is the action of an
infinitesimal automorphism of the torsor. -/
theorem exists_atiyah_toFibre (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤) {α : Type*}
    {p : α → ℕ} {β : ∀ l, (Fin (p l) → Fin n) → k} (hβ : ∀ l, IsInvariantForm c (β l))
    (hL : ∀ X : Fin n → Fin n → k, (∀ l, formDeriv X (β l) = 0) →
      ∃ δ : PointDerivation k H, ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j)
    (S : StabiliserForms (T.lattice ψ c) p) (hS : ∀ l, S.form l = (T.generic ψ).rowForm (hβ l))
    {X : T.Fibre ψ c →ₗ[F] T.Fibre ψ c} (hX : ∀ x, X ∈ homLattice (T.lattice ψ c) (T.lattice ψ c) x)
    (hXS : X ∈ S.stabiliser) :
    ∃ h : Atiyah T, h.base = 0 ∧ ∀ v, T.toFibre ψ c (h.mapRows v) = X (T.toFibre ψ c v) := by
  have hXβ l (v : Fin (p l) → T.Fibre ψ c) :
      ∑ s, (T.generic ψ).rowForm (hβ l) (Function.update v s (X (v s))) = 0 := by
    have h := DFunLike.congr_fun (S.mem_stabiliser.1 hXS l) v
    rw [derive_apply, hS] at h
    exact h
  obtain ⟨δ, hδ⟩ := exists_verticalDerivation_of_hom (X := X) hψ.injective (T.genericHom ψ) hc htop
    hβ hL hXβ fun v ↦ (T.mem_range_toFibre_iff hψ hc _).2 fun x hx hx' ↦
      hX x _ ((T.mem_range_toFibre_iff hψ hc _).1 ⟨v, rfl⟩ x hx hx')
  obtain ⟨δ₀, hδ₀⟩ := exists_verticalDerivation_of_hom (X := X)
    (show Function.Injective (ψ ∘ C.res₀ k) from hψ.injective.comp (C.res₀_injective k))
    (T.genericHom₀ ψ) hc htop hβ hL hXβ fun v ↦ (T.mem_range_toFibre₀_iff hψ hc _).2 fun x hx ↦
      hX x _ ((T.mem_range_toFibre₀_iff hψ hc _).1 ⟨v, rfl⟩ x hx)
  obtain ⟨δ₁, hδ₁⟩ := exists_verticalDerivation_of_hom (X := X)
    (show Function.Injective (ψ ∘ C.res₁ k) from hψ.injective.comp (C.res₁_injective k))
    (T.genericHom₁ ψ) hc htop hβ hL hXβ fun v ↦ (T.mem_range_toFibre₁_iff hψ hc _).2 fun x hx ↦
      hX x _ ((T.mem_range_toFibre₁_iff hψ hc _).1 ⟨v, rfl⟩ x hx)
  have h₀ (v : T.P₀.rows c) : δ.2.mapRows (T.ι₀.mapRows v) = T.ι₀.mapRows (δ₀.2.mapRows v) :=
    T.toFibre_injective hψ hc ((hδ _).trans (hδ₀ v).symm)
  have h₁ (v : T.P₁.rows c) : δ.2.mapRows (T.ι₁.mapRows v) = T.ι₁.mapRows (δ₁.2.mapRows v) :=
    T.toFibre_injective hψ hc ((hδ _).trans (hδ₁ v).symm)
  obtain ⟨h, hb, -, -, h'⟩ := exists_atiyah T hc htop δ₀.2 δ₁.2 δ.2
    (fun v hv j ↦ congrFun (congrArg Subtype.val (h₀ ⟨v, hv⟩)) j)
    fun v hv j ↦ congrFun (congrArg Subtype.val (h₁ ⟨v, hv⟩)) j
  refine ⟨h, hb, fun v ↦ Eq.trans ?_ (hδ v)⟩
  exact congrArg (T.genericHom ψ).mapRows
    (Subtype.ext (congrArg (fun g : T.P →ₗ[k] T.P ↦ g ∘ (v : Fin n → T.P)) h'))

variable (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c)
  {P : Place k F →₀ ℤ} (hP₀ : ∀ x, ψ (C.coord k) ∈ x.ring → P x = 0)
  (hP₁ : ∀ x, (ψ (C.coord k))⁻¹ ∈ x.ring → P x = -ord x (ψ (C.coord k))) {m : ℤ} {h : Atiyah T}
  {X : endomorphisms (twist (T.lattice ψ c) (m • P))}
  (hX : ∀ v, T.toFibre ψ c (h.mapRows v) = X.1 (T.toFibre ψ c v))

include hψ hc hP₀ hP₁ hX

/-- The trace of an infinitesimal automorphism on the sections of a twist. -/
theorem trace_onSections_eq :
    LinearMap.trace k _ (h.onSections c m) = LinearMap.trace k _ (onH0 _ X) := by
  have hg v := T.mem_H0_twist_iff hψ hc hP₀ hP₁ m v
  let g : T.sections c m →ₗ[k] H0 (twist (T.lattice ψ c) (m • P)) :=
    { toFun := fun v ↦ ⟨T.toFibre₀ ψ c v.1.1, (hg _).2 ⟨v, v.2, rfl⟩⟩
      map_add' := fun v w ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r v ↦ Subtype.ext (toFibre₀_smul_const r _) }
  have hbij : Function.Bijective g := by
    refine ⟨fun v w hvw ↦ Subtype.ext (T.eq_of_toFibre₀_eq hψ hc v.2 w.2
      (congrArg Subtype.val hvw)), fun v ↦ ?_⟩
    obtain ⟨w, hw, hv⟩ := (hg _).1 v.2
    exact ⟨⟨w, hw⟩, Subtype.ext hv⟩
  exact trace_eq_of_equiv (M := T.sections c m) (N := H0 (twist (T.lattice ψ c) (m • P)))
    (.ofBijective g hbij) fun v ↦ Subtype.ext (toFibre₀_mapRows hX v.1.1)

/-- The trace of an infinitesimal automorphism on the first cohomology of a twist. -/
theorem trace_onH1_eq : LinearMap.trace k _ (h.onH1 c m) = LinearMap.trace k _ (onH1 _ X) := by
  have := hψ.isCurveField
  let g : T.P.rows c →ₗ[k] T.Fibre ψ c :=
    { toFun := T.toFibre ψ c
      map_add' := map_add _
      map_smul' := toFibre_smul_const }
  have hD (a : T.P.rows c) : a ∈ LinearMap.range (T.cech c m) ↔ ∃ v₀ v₁ : T.Fibre ψ c,
      (∀ x : Place k F, ψ (C.coord k) ∈ x.ring → v₀ ∈ twist (T.lattice ψ c) (m • P) x) ∧
      (∀ x : Place k F, (ψ (C.coord k))⁻¹ ∈ x.ring → v₁ ∈ twist (T.lattice ψ c) (m • P) x) ∧
      v₀ + v₁ = g a := by
    constructor
    · rintro ⟨⟨p, q⟩, rfl⟩
      refine ⟨_, _, (T.mem_range_toFibre₀_iff_twist hψ hc hP₀ m _).1 ⟨p, rfl⟩,
        (T.exists_smul_toFibre₁_eq_iff hψ hc hP₁ m _).1 ⟨-q, rfl⟩, ?_⟩
      rw [map_neg, smul_neg, ← sub_eq_add_neg]
      exact (T.toFibre_cech m (p, q)).symm
    · rintro ⟨v₀, v₁, h₀, h₁, hv⟩
      obtain ⟨p, rfl⟩ := (T.mem_range_toFibre₀_iff_twist hψ hc hP₀ m _).2 h₀
      obtain ⟨q, rfl⟩ := (T.exists_smul_toFibre₁_eq_iff hψ hc hP₁ m _).2 h₁
      refine ⟨(p, -q), T.toFibre_injective hψ hc (Eq.trans ?_ hv)⟩
      rw [T.toFibre_cech, map_neg, smul_neg, sub_neg_eq_add]
  exact trace_onH1_eq_trace_mapQ ((T.isLatticeFamily_lattice hψ hc).twist (m • P))
    hψ.transcendental g (T.mem_range_toFibre_iff_twist hψ hc hP₀ m) hD _ hX

/-- **The traces of an infinitesimal automorphism** on the cohomology of the twists of an associated
bundle. -/
theorem eulerTrace_eq : Atiyah.eulerTrace h c m = eulerTrace _ X :=
  congrArg₂ (· - ·) (trace_onSections_eq hψ hc hP₀ hP₁ hX) (trace_onH1_eq hψ hc hP₀ hP₁ hX)

end SatakeTheory.CoarseFunctor.Lambda
