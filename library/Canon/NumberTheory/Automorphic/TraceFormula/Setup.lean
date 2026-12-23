import Canon.NumberTheory.Automorphic.AdelicQuotient
import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Basic
import Canon.AlgebraicGeometry.Group.Reductive.Parabolic

universe u

open CategoryTheory MeasureTheory Polynomial Filter Topology
open scoped ContDiff Manifold Pointwise

noncomputable section

namespace AlgebraicGroup

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

def centralizerPlus (γ : G.obj (.of k k)) (R : CommAlgCat.{u} k) : Subgroup (G.obj R) :=
  Subgroup.centralizer {(G.map (CommAlgCat.ofHom (Algebra.ofId k R))).hom γ}

open Classical in
def arthurCanonicalPoint {G W 𝔞 : Type*} [Group G] [Group W] [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (ρ : Representation ℝ W 𝔞) (𝔞G : Submodule ℝ 𝔞) (M₀ : Subgroup G) (H : M₀ →* Multiplicative 𝔞)
    (w w' : W → G) (hw : ∀ s, (w s)⁻¹ * w' s ∈ M₀) : 𝔞 :=
  if h : ∃! T, T ∈ 𝔞G ∧ ∀ s, (H ⟨(w s)⁻¹ * w' s, hw s⟩).toAdd = T - ρ s⁻¹ T then
    h.exists.choose else 0

end AlgebraicGroup

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
  [(G ⋙ forget GrpCat).IsCorepresentable]

def connectedCentralizer (γ : G.obj (.of K K)) (R : CommAlgCat.{u} K) : Subgroup (G.obj R) :=
  ⨆ (C : ClosedSubgroup G) (_ : IsConnected C.group)
    (_ : ∀ S, (C.ι.app S).hom.range ≤ AlgebraicGroup.centralizerPlus G γ S), (C.ι.app R).hom.range

end AlgebraicGeometry.AffineGroupScheme

def Matrix.GeneralLinearGroup.ellipticConjClasses (F : Type*) [Field F] :
    Set (ConjClasses (GL (Fin 2) F)) :=
  {o | ∀ g ∈ o.carrier, Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) F)) ∧
    (g ∈ Subgroup.center (GL (Fin 2) F) ∨
      ∀ a : F, ¬ (g : Matrix (Fin 2) (Fin 2) F).charpoly.IsRoot a)}

section TestFunctions

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) (Ginf : Type*) [TopologicalSpace Ginf] [ChartedSpace H Ginf]
  (Gfin : Type*) [Group Gfin] [TopologicalSpace Gfin]

def adelicSmoothCompactSupport : Submodule ℂ (Ginf × Gfin → ℂ) where
  carrier := {f | HasCompactSupport f ∧ (∀ y, ContMDiff 𝓜 𝓘(ℝ, ℂ) ∞ fun x => f (x, y)) ∧
    ∃ U ∈ 𝓝 (1 : Gfin), ∀ x y, ∀ u ∈ U, f (x, y * u) = f (x, y)}
  zero_mem' := ⟨HasCompactSupport.zero, fun _ => contMDiff_const, Set.univ, univ_mem,
    fun _ _ _ _ => rfl⟩
  add_mem' := fun ⟨hf, hf', U, hU, hfU⟩ ⟨hg, hg', V, hV, hgV⟩ => ⟨hf.add hg,
    fun y => (hf' y).add (hg' y), U ∩ V, inter_mem hU hV,
    fun x y u hu => by simp only [Pi.add_apply, hfU x y u hu.1, hgV x y u hu.2]⟩
  smul_mem' := fun c f ⟨hf, hf', U, hU, hfU⟩ => ⟨hf.mono (Function.support_const_smul_subset c f),
    fun y => (contMDiff_iff_contDiff.2 (contDiff_const_smul c)).comp (hf' y), U, hU,
    fun x y u hu => by simp only [Pi.smul_apply, hfU x y u hu]⟩

def normOneSmoothCompactSupport (A₁ : Set (Ginf × Gfin)) : Submodule ℂ (A₁ → ℂ) :=
  (adelicSmoothCompactSupport 𝓜 Ginf Gfin).map (LinearMap.funLeft ℂ ℂ ((↑) : A₁ → Ginf × Gfin))

def Submodule.kFinite {X : Type*} [Group X] (S : Submodule ℂ (X → ℂ)) (K : Subgroup X) :
    Submodule ℂ (X → ℂ) where
  carrier := {f | f ∈ S ∧ FiniteDimensional ℂ
    (Submodule.span ℂ (Set.range fun k : K × K => fun x => f (k.1 * x * k.2)))}
  zero_mem' := ⟨S.zero_mem, Submodule.finiteDimensional_of_le (S₂ := ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => (Submodule.mem_bot ℂ).2 rfl))⟩
  add_mem' := fun {f g} hf hg => ⟨S.add_mem hf.1 hg.1, by
    have := hf.2; have := hg.2
    exact Submodule.finiteDimensional_of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
      Submodule.add_mem_sup (Submodule.subset_span (Set.mem_range_self k))
        (Submodule.subset_span (Set.mem_range_self k))))⟩
  smul_mem' := fun c f hf => ⟨S.smul_mem c hf.1, by
    have := hf.2
    exact Submodule.finiteDimensional_of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
      Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self k))))⟩

def heckeAlgebraNormOne [Group Ginf] (A₁ : Subgroup (Ginf × Gfin)) (K : Subgroup A₁) :
    Submodule ℂ (A₁ → ℂ) :=
  Submodule.kFinite (normOneSmoothCompactSupport 𝓜 Ginf Gfin (A₁ : Set (Ginf × Gfin))) K

end TestFunctions

structure MeasureTheory.LeviHaarNormalisation (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K P M M₁ A N : Subgroup G)
    (Γ : Subgroup N) where
  (dx : Measure G) (dk : Measure K) (dp : Measure P) (dm : Measure M) (dm₁ : Measure M₁)
    (da : Measure A) (dn : Measure N)
  isHaar : dx.IsHaarMeasure ∧ dk.IsHaarMeasure ∧ dp.IsHaarMeasure ∧ dm.IsHaarMeasure ∧
    dm₁.IsHaarMeasure ∧ da.IsHaarMeasure ∧ dn.IsHaarMeasure
  dk_univ : dk Set.univ = 1
  dn_quotient : ∃ D : Set N, IsFundamentalDomain Γ D dn ∧ dn D = 1
  integral_pk : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
    ∫ x, f x ∂dx = ∫ k, ∫ p, f (p * k) ∂dp ∂dk
  integral_mnk : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
    ∫ x, f x ∂dx = ∫ k, ∫ m, ∫ n, f (m * n * k) ∂dn ∂dm ∂dk
  integral_mank : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
    ∫ x, f x ∂dx = ∫ k, ∫ m, ∫ a, ∫ n, f (m * a * n * k) ∂dn ∂da ∂dm₁ ∂dk

def MeasureTheory.LeviHaarNormalisation.dH {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {K P M M₁ A N : Subgroup G}
    {Γ : Subgroup N} (D : LeviHaarNormalisation G K P M M₁ A N Γ) {𝔞 : Type*} [AddCommGroup 𝔞]
    [MeasurableSpace 𝔞] (H : A ≃* Multiplicative 𝔞) : Measure 𝔞 :=
  D.da.map fun a => (H a).toAdd

def MeasureTheory.QuotientHaarData.conjOrbitalIntegral {H : Type*} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] {γ : H} (μ : QuotientHaarData H (Subgroup.centralizer {γ}))
    (f : H → ℂ) : ℂ :=
  ∫ q, f (q.out⁻¹ * γ * q.out) ∂μ.quot

namespace Representation

variable {F Γ V : Type*} [Field F] [Monoid Γ] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def weylDiscriminant (ρ : Representation F Γ V) (γ : Γ) : F :=
  ((ρ γ).charpoly.comp (X + 1)).trailingCoeff

def normWeylDiscriminant {ι : Type*} (S : Finset ι) {F Γ V : ι → Type*} [∀ v, Field (F v)]
    [∀ v, Monoid (Γ v)] [∀ v, AddCommGroup (V v)] [∀ v, Module (F v) (V v)]
    [∀ v, FiniteDimensional (F v) (V v)] (absv : ∀ v, F v →*₀ NNReal)
    (ρ : ∀ v, Representation (F v) (Γ v) (V v)) (γ : ∀ v, Γ v) : ℝ :=
  ∏ v ∈ S, (absv v ((ρ v).weylDiscriminant (γ v)) : ℝ)

end Representation

def Subgroup.inducedClass {G ι : Type*} [Group G] [TopologicalSpace G] (N : ι → Subgroup G)
    (γ : G) : Set G :=
  {x | ∀ i, (conjugatesOf x ∩ γ • (N i : Set G)).Nonempty ∧
    ∃ U : Set G, IsOpen U ∧ U ∩ γ • (N i : Set G) = conjugatesOf x ∩ γ • (N i : Set G)}
