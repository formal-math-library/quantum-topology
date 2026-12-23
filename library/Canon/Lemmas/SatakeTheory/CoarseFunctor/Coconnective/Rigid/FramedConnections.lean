import Canon.Lemmas.LanglandsSpectral.ICN.AdaptedPoleChart
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleDerivations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.DerivativesAtPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.MapDescent

/-!
# Families with a connection and a frame at a point have no hidden isomorphisms

Let families of torsors with a connection with poles have frames at a point of the second chart.  If
two of them become isomorphic over a larger algebra of parameters, compatibly with the frames, then
they are isomorphic: an isomorphism is determined by its derivatives at the point.

See more: Simpson, *Moduli of representations* II, Section 4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_map_of_frame`: the statement.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open HopfAlgebra (AffineTorsor)
open LanglandsSpectral LanglandsSpectral.PoleChart
open LanglandsStatement.ProjectiveLine (baseDerivation)
open AlgebraicGeometry (Spec)
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor

section Chart

variable {k H A R R' R'' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A]
  [Algebra k A] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R''] {β : R →ₐ[k] R'} {φ : R →ₐ[k] R''} {φ' : R' →ₐ[k] R''}
  {T : AffineTorsor k H (R ⊗[k] A)} {T' : AffineTorsor k H (R' ⊗[k] A)}
  {T'' : AffineTorsor k H (R'' ⊗[k] A)} {δ : Derivation k T.A T.A} {δ' : Derivation k T'.A T'.A}
  {δ'' : Derivation k T''.A T''.A}

/-- The composite of the maps of the bases. -/
theorem parametersMap_comp (hβ : φ'.comp β = φ) (z : R ⊗[k] A) :
    Algebra.TensorProduct.map φ (AlgHom.id k A) z =
      Algebra.TensorProduct.map φ' (AlgHom.id k A)
        (Algebra.TensorProduct.map β (AlgHom.id k A) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul r a => simp [← hβ]

/-- A map of torsors through which a map compatible with connections factors is compatible with
them. -/
theorem isRestriction_of_comp
    {g : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k A)) T T''}
    {j : AffineTorsor.Hom (Algebra.TensorProduct.map φ' (AlgHom.id k A)) T' T''}
    {f : AffineTorsor.Hom (Algebra.TensorProduct.map β (AlgHom.id k A)) T T'}
    (hj : Function.Injective j.toAlgHom) (hf : ∀ p, j.toAlgHom (f.toAlgHom p) = g.toAlgHom p)
    (hg : g.IsRestriction 1 δ δ'') (hj' : j.IsRestriction 1 δ' δ'') : f.IsRestriction 1 δ δ' :=
  fun p ↦ hj <| by
    have h := hj' (f.toAlgHom p)
    have h' := hg p
    rw [map_one, one_mul] at h h' ⊢
    rw [← h, hf, h', hf]

/-- **On a chart with a point** a map of torsors with connections and frames descends along an
injection of the parameters. -/
theorem exists_factor_of_frame [CharZero k] [IsDomain A] {s : A}
    (hs : (Polynomial.aeval s : Polynomial k →ₐ[k] A).toRingHom.IsIntegral) (D : Derivation k A A)
    {t : A} (ht : D t = 1) (x : A →ₐ[k] k) (hβ : φ'.comp β = φ) (hφ' : Function.Injective φ')
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k A)) T T'')
    (j : AffineTorsor.Hom (Algebra.TensorProduct.map φ' (AlgHom.id k A)) T' T'')
    (hδ : T''.IsConnectionOver (baseDerivation R'' D) δ'') (hg : g.IsRestriction 1 δ δ'')
    (hj : j.IsRestriction 1 δ' δ'') (e : T.A → R) (e' : T'.A → R') (e'' : T''.A →ₐ[k] R'')
    (he : ∀ r f, e'' (algebraMap _ _ (r ⊗ₜ[k] f)) = x f • r)
    (hge : ∀ p, e'' (g.toAlgHom p) = φ (e p)) (hje : ∀ p, e'' (j.toAlgHom p) = φ' (e' p)) :
    ∃ f : AffineTorsor.Hom (Algebra.TensorProduct.map β (AlgHom.id k A)) T T',
      ∀ a, j.toAlgHom (f.toAlgHom a) = g.toAlgHom a := by
  have hmul : ∀ n (y z : T''.A), (∀ m, e'' (δ''^[m] y) ∈ φ'.range) →
      (∀ m, e'' (δ''^[m] z) ∈ φ'.range) → e'' (δ''^[n] (y * z)) ∈ φ'.range := by
    intro n
    induction n with
    | zero =>
      intro y z hy hz
      exact (map_mul e'' y z).symm ▸ mul_mem (hy 0) (hz 0)
    | succ n ih =>
      intro y z hy hz
      rw [Function.iterate_succ_apply, δ''.leibniz, smul_eq_mul, smul_eq_mul, iterate_map_add,
        map_add]
      exact add_mem (ih y _ hy fun m ↦ hz (m + 1)) (ih z _ hz fun m ↦ hy (m + 1))
  let S : Subring T''.A :=
    { carrier := {z | ∀ n, e'' (δ''^[n] z) ∈ φ'.range}
      zero_mem' := fun n ↦ by
        rw [iterate_map_zero, map_zero]
        exact zero_mem _
      one_mem' := fun n ↦ by
        cases n with
        | zero => exact (map_one e'').symm ▸ one_mem φ'.range
        | succ n =>
          rw [Function.iterate_succ_apply, δ''.map_one_eq_zero, iterate_map_zero, map_zero]
          exact zero_mem _
      add_mem' := fun hy hz n ↦ by
        rw [iterate_map_add, map_add]
        exact add_mem (hy n) (hz n)
      neg_mem' := fun hz n ↦ by
        rw [iterate_map_neg, map_neg]
        exact neg_mem (hz n)
      mul_mem' := fun hy hz n ↦ hmul n _ _ hy hz }
  have hmap : Function.Injective (Algebra.TensorProduct.map φ' (AlgHom.id k A)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) φ'.toLinearMap hφ'
  refine j.exists_factor_of_subring hmap (fun c ↦ parametersMap_comp hβ c) g S (fun p n ↦ ?_)
    (fun p n ↦ ?_) fun c hc ↦ ?_
  · have := (show Function.Semiconj j.toAlgHom δ' δ'' from fun p ↦ by
      rw [hj p, map_one, one_mul]).iterate_right n p
    exact this ▸ hje _ ▸ ⟨_, rfl⟩
  · have := (show Function.Semiconj g.toAlgHom δ δ'' from fun p ↦ by
      rw [hg p, map_one, one_mul]).iterate_right n p
    exact this ▸ hge _ ▸ ⟨β _, DFunLike.congr_fun hβ _⟩
  · have hx : ∀ z, e'' (algebraMap _ T''.A z) =
        TensorProduct.rid k R'' (x.toLinearMap.lTensor R'' z) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul r f => simp [he]
    obtain ⟨c', hc'⟩ := mem_range_of_iterate hs D ht x φ'.toLinearMap (b := c) fun n ↦ by
      have := (show Function.Semiconj (algebraMap _ T''.A) (baseDerivation R'' D) δ'' from
        fun b ↦ (hδ.apply_algebraMap b).symm).iterate_right n c
      exact hx _ ▸ this ▸ hc n
    exact ⟨c', hc'⟩

end Chart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X}

/-- **A map of families with a connection and a frame descends along an injection.** -/
theorem exists_map_of_frame (hP : P.IsAdapted) (x : P.C.A₁ →ₐ[k] k) {a a' b : PoleFamily H P}
    (u : a ⟶ b) (u' : a' ⟶ b) (β : a.family.base ⟶ a'.family.base)
    (hβ : β ≫ u'.map.base = u.map.base) (hu' : Function.Injective u'.map.base.hom)
    (e : a.family.family.P₁.A →ₐ[k] a.family.base)
    (e' : a'.family.family.P₁.A →ₐ[k] a'.family.base)
    (e'' : b.family.family.P₁.A →ₐ[k] b.family.base)
    (he'' : ∀ r f, e'' (algebraMap _ _ (r ⊗ₜ[k] f)) = x f • r)
    (h : ∀ p, e'' (u.map.map.map₁ p) = u.map.base.hom (e p))
    (h' : ∀ p, e'' (u'.map.map.map₁ p) = u'.map.base.hom (e' p)) :
    ∃ θ : a ⟶ a', θ.map.base = β ∧ θ ≫ u' = u := by
  obtain ⟨δ₀, δ₁, δ, hA, -⟩ := exists_poleDerivations a.conn
  obtain ⟨δ₀', δ₁', δ', hA', -⟩ := exists_poleDerivations a'.conn
  obtain ⟨δ₀'', δ₁'', δ'', hA'', -, c₁, -⟩ := exists_poleDerivations b.conn
  obtain ⟨i₀, i₁⟩ := (isPushforward_iff_isRestriction hA hA'').1 u.isPushforward
  obtain ⟨i₀', i₁'⟩ := (isPushforward_iff_isRestriction hA' hA'').1 u'.isPushforward
  obtain ⟨φ, -, hφ⟩ := hP.exists_coordinate₁
  have hβ' : u'.map.base.hom.comp β.hom = u.map.base.hom := congrArg CommAlgCat.Hom.hom hβ
  have hmap : ∀ {A : Type u} [CommRing A] [Algebra k A],
      Function.Injective (Algebra.TensorProduct.map u'.map.base.hom (AlgHom.id k A)) :=
    fun {A} _ _ ↦ Module.Flat.rTensor_preserves_injective_linearMap (M := A)
      u'.map.base.hom.toLinearMap hu'
  -- The second chart.
  obtain ⟨f₁, hf₁⟩ := exists_factor_of_frame P.C.finite₁.to_isIntegral P.F.D₁ hφ x hβ' hu'
    u.map.map.hom₁ u'.map.map.hom₁ c₁ i₁ i₁' e e' e'' he'' h h'
  -- The overlap.
  let f : AffineTorsor.Hom (Algebra.TensorProduct.map β.hom (AlgHom.id k P.C.A))
      a.family.family.P a'.family.family.P :=
    a.family.family.ι₁.extend (fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul r g => simp)
      (a'.family.family.ι₁.comp f₁ (χ := ((P.C.res₁ a'.family.base).restrictScalars k).comp
        (Algebra.TensorProduct.map β.hom (AlgHom.id k P.C.A₁))) fun _ ↦ rfl)
  have hfι : ∀ p, f.toAlgHom (a.family.family.ι₁.toAlgHom p) =
      a'.family.family.ι₁.toAlgHom (f₁.toAlgHom p) := a.family.family.ι₁.extend_apply _ _
  have hf : ∀ p, u'.map.map.map (f.toAlgHom p) = u.map.map.map p := fun p ↦ by
    have := a.family.family.ι₁.ext_of_apply
      (e := u'.map.map.homOverlap.comp f (parametersMap_comp hβ'))
      (e' := u.map.map.homOverlap) fun p ↦ by
        refine (congrArg u'.map.map.map (hfι p)).trans ?_
        refine (DFunLike.congr_fun u'.map.map.comm₁ _).trans ?_
        refine (congrArg b.family.family.ι₁.toAlgHom (hf₁ p)).trans ?_
        exact (DFunLike.congr_fun u.map.map.comm₁ p).symm
    exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom this) p
  -- The first chart.
  obtain ⟨f₀, hf₀⟩ := u'.map.map.hom₀.exists_factor_of_subring hmap
    (fun z ↦ parametersMap_comp hβ' z) u.map.map.hom₀
    (u'.map.map.map.range.comap b.family.family.ι₀.toAlgHom).toSubring
    (fun p ↦ ⟨_, DFunLike.congr_fun u'.map.map.comm₀ p⟩)
    (fun p ↦ ⟨_, (hf _).trans (DFunLike.congr_fun u.map.map.comm₀ p)⟩)
    (fun z hz ↦ by
      obtain ⟨p, hp⟩ := hz
      obtain ⟨y, hy⟩ := u'.map.map.homOverlap.mem_range_of_eq_algebraMap hmap
        (hp.trans (b.family.family.ι₀.map_algebraMap z))
      exact mem_range_of_lTensor P.C.i₀ P.C.injective₀ u'.map.base.hom.toLinearMap ⟨y, hy⟩)
  let M : ClassicalLanglands.BunG.TwoChartTorsor.Hom β.hom a.family.family a'.family.family :=
    { map₀ := f₀.toAlgHom
      map₁ := f₁.toAlgHom
      map := f.toAlgHom
      map_algebraMap₀ := f₀.map_algebraMap
      map_algebraMap₁ := f₁.map_algebraMap
      map_algebraMap := f.map_algebraMap
      isEquivariant₀ := f₀.isEquivariant
      isEquivariant₁ := f₁.isEquivariant
      isEquivariant := f.isEquivariant
      comm₀ := AlgHom.ext fun p ↦ u'.map.map.homOverlap.injective hmap <| by
        refine (hf _).trans ((DFunLike.congr_fun u.map.map.comm₀ p).trans ?_)
        refine (congrArg b.family.family.ι₀.toAlgHom (hf₀ p).symm).trans ?_
        exact (DFunLike.congr_fun u'.map.map.comm₀ _).symm
      comm₁ := AlgHom.ext hfι }
  let m : a.family ⟶ a'.family := ⟨β, M⟩
  exact ⟨⟨m, (isPushforward_iff_isRestriction hA hA').2
    ⟨isRestriction_of_comp (u'.map.map.hom₀.injective hmap) hf₀ i₀ i₀',
      isRestriction_of_comp (u'.map.map.hom₁.injective hmap) hf₁ i₁ i₁'⟩⟩, rfl,
    ConnectionFamily.hom_ext (ChartFamily.hom_ext_of_agrees
      ⟨hβ', AlgHom.ext hf₀, AlgHom.ext hf₁, AlgHom.ext hf⟩)⟩

end SatakeTheory.CoarseFunctor

end
