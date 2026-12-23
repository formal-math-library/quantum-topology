import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameLift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Dictionary.AdjointRows
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothPowers
import Canon.Lemmas.SatakeTheory.VacuumChart.Submersive

/-!
# The locus where a family of torsors is submersive

The multipliers that carry all vertical derivations over the overlap into the image of the
Kodaira–Spencer map form an ideal of the parameters. It is carried into that of a smooth change of
the parameters, and it is not contained in the ideal of a point where the Kodaira–Spencer map is
onto. So a family is submersive near such a point.

## Main definitions

* `SatakeTheory.CoarseFunctor.smoothIdeal`
* `SatakeTheory.CoarseFunctor.IsSubmersiveAt`

## Main results

* `SatakeTheory.CoarseFunctor.map_mem_smoothIdeal`
* `SatakeTheory.CoarseFunctor.IsSubmersiveAt.exists_mem_smoothIdeal`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Derivations of a torsor over one derivation of the base agree if they do so on the image of a
map of torsors. -/
theorem IsTorsorDerivation.ext_of_apply {B₀ B B' : Type u} [CommRing B₀] [Algebra k B₀] [CommRing B]
    [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B₀ →ₐ[k] B} {χ : B →ₐ[k] B'}
    {P₀ : AffineTorsor k H B₀} {P : AffineTorsor k H B} {Q : AffineTorsor k H B'}
    (f : AffineTorsor.Hom ψ P₀ P) {g : AffineTorsor.Hom χ P Q} {d : B →ₗ[k] B'} {δ δ' : P →ₗ[k] Q}
    (h : IsTorsorDerivation g d δ) (h' : IsTorsorDerivation g d δ')
    (hf : ∀ a, δ (f.toAlgHom a) = δ' (f.toAlgHom a)) : δ = δ' :=
  LinearMap.ext fun a ↦ by
    induction a using f.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | mul x a => rw [h.leibniz, h'.leibniz, h.apply_algebraMap, h'.apply_algebraMap, hf]

variable {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

namespace ExtendChartLifts

variable {D D' : Derivation k R R} {e₀ e₁ e₀' e₁' : Module.End k T.P}

theorem zero (T : TwoChartTorsor H C R) : ExtendChartLifts T 0 0 0 where
  isDerivation₀ := by simpa using IsTorsorDerivation.zero (TwoChartTorsor.Hom.id T).homOverlap
  isDerivation₁ := by simpa using IsTorsorDerivation.zero (TwoChartTorsor.Hom.id T).homOverlap
  exists₀ := ⟨0, by simpa using IsTorsorDerivation.zero (TwoChartTorsor.Hom.id T).hom₀, by simp⟩
  exists₁ := ⟨0, by simpa using IsTorsorDerivation.zero (TwoChartTorsor.Hom.id T).hom₁, by simp⟩

theorem add (h : ExtendChartLifts T D e₀ e₁) (h' : ExtendChartLifts T D' e₀' e₁') :
    ExtendChartLifts T (D + D') (e₀ + e₀') (e₁ + e₁') := by
  obtain ⟨d₀, hd₀, hr₀⟩ := h.exists₀
  obtain ⟨d₁, hd₁, hr₁⟩ := h.exists₁
  obtain ⟨d₀', hd₀', hr₀'⟩ := h'.exists₀
  obtain ⟨d₁', hd₁', hr₁'⟩ := h'.exists₁
  have hc (A : Type u) [CommRing A] [Algebra k A] :
      ((D + D' : Derivation k R R) : R →ₗ[k] R).rTensor A =
        (D : R →ₗ[k] R).rTensor A + (D' : R →ₗ[k] R).rTensor A := by
    rw [Derivation.coe_add_linearMap, LinearMap.rTensor_add]
  refine ⟨?_, ?_, ⟨d₀ + d₀', ?_, fun a ↦ by simp [hr₀, hr₀']⟩,
    ⟨d₁ + d₁', ?_, fun a ↦ by simp [hr₁, hr₁']⟩⟩
  · rw [hc]; exact h.isDerivation₀.add h'.isDerivation₀
  · rw [hc]; exact h.isDerivation₁.add h'.isDerivation₁
  · rw [hc]; exact hd₀.add hd₀'
  · rw [hc]; exact hd₁.add hd₁'

theorem smul (r : R) (h : ExtendChartLifts T D e₀ e₁) :
    ExtendChartLifts T (r • D) (paramHom T.P r • e₀) (paramHom T.P r • e₁) := by
  obtain ⟨d₀, hd₀, hr₀⟩ := h.exists₀
  obtain ⟨d₁, hd₁, hr₁⟩ := h.exists₁
  have hc (A : Type u) [CommRing A] [Algebra k A] :
      ((r • D : Derivation k R R) : R →ₗ[k] R).rTensor A =
        (r ⊗ₜ[k] (1 : A)) • (D : R →ₗ[k] R).rTensor A := by
    rw [Derivation.coe_smul_linearMap, rTensor_smul_param]
  refine ⟨?_, ?_, ⟨paramHom T.P₀ r • d₀, ?_, fun a ↦ ?_⟩, ⟨paramHom T.P₁ r • d₁, ?_, fun a ↦ ?_⟩⟩
  · rw [hc]; exact h.isDerivation₀.smul _
  · rw [hc]; exact h.isDerivation₁.smul _
  · rw [hc]; exact hd₀.smul _
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hr₀,
      apply_ι₀_paramHom]
  · rw [hc]; exact hd₁.smul _
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hr₁,
      apply_ι₁_paramHom]

/-- The difference of the extensions is vertical. -/
theorem sub_mem (h : ExtendChartLifts T D e₀ e₁) : e₀ - e₁ ∈ verticalDerivations T.P := by
  have := h.isDerivation₀.sub h.isDerivation₁
  rw [sub_self] at this
  exact ⟨this.leibniz, this.isEquivariant, this.apply_algebraMap⟩

/-- Chart lifts extend along a map of families. -/
theorem exists_extend {φ : R →ₐ[k] R'} (f : TwoChartTorsor.Hom φ T T')
    (h : ExtendChartLifts T D e₀ e₁) {D' : Derivation k R' R'} (hD : ∀ r, D' (φ r) = φ (D r)) :
    ∃ e₀' e₁', ExtendChartLifts T' D' e₀' e₁' ∧ (∀ a, e₀' (f.map a) = f.map (e₀ a)) ∧
      ∀ a, e₁' (f.map a) = f.map (e₁ a) := by
  obtain ⟨d₀, hd₀, hr₀⟩ := h.exists₀
  obtain ⟨d₁, hd₁, hr₁⟩ := h.exists₁
  have hc (A : Type u) [CommRing A] [Algebra k A] (x : R ⊗[k] A) :
      paramDerivation D' A (Algebra.TensorProduct.map φ (AlgHom.id k A) x) =
        Algebra.TensorProduct.map φ (AlgHom.id k A) (paramDerivation D A x) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [hD]
  obtain ⟨d₀', hd₀', hs₀⟩ := IsTorsorDerivation.exists_extend
    (i' := (TwoChartTorsor.Hom.id T').hom₀) (fun _ ↦ rfl) (fun _ ↦ rfl) f.hom₀ (hc C.A₀) hd₀
  obtain ⟨d₁', hd₁', hs₁⟩ := IsTorsorDerivation.exists_extend
    (i' := (TwoChartTorsor.Hom.id T').hom₁) (fun _ ↦ rfl) (fun _ ↦ rfl) f.hom₁ (hc C.A₁) hd₁
  obtain ⟨e₀', he₀', ht₀⟩ := hd₀'.exists_extend (i' := (TwoChartTorsor.Hom.id T').homOverlap)
    (fun _ ↦ rfl) (fun _ ↦ rfl) T'.ι₀ (d' := paramDerivation D' C.A) (paramDerivation_map D' C.i₀)
  obtain ⟨e₁', he₁', ht₁⟩ := hd₁'.exists_extend (i' := (TwoChartTorsor.Hom.id T').homOverlap)
    (fun _ ↦ rfl) (fun _ ↦ rfl) T'.ι₁ (d' := paramDerivation D' C.A) (paramDerivation_map D' C.i₁)
  have hcc : ((paramDerivation D' C.A : Derivation k _ _) : _ →ₗ[k] _) ∘ₗ
      (Algebra.TensorProduct.map φ (AlgHom.id k C.A)).toLinearMap =
        (Algebra.TensorProduct.map φ (AlgHom.id k C.A)).toLinearMap ∘ₗ
          ((paramDerivation D C.A : Derivation k _ _) : _ →ₗ[k] _) := LinearMap.ext (hc C.A)
  refine ⟨e₀', e₁', ⟨he₀', he₁', ⟨d₀', hd₀', ht₀⟩, ⟨d₁', hd₁', ht₁⟩⟩, fun a ↦ ?_, fun a ↦ ?_⟩
  · have h₁ := he₀'.precomp (g := f.homOverlap) (e := f.homOverlap) fun _ ↦ rfl
    have h₂ := h.isDerivation₀.postcomp (g' := f.homOverlap) (e := f.homOverlap) fun _ ↦ rfl
    refine LinearMap.congr_fun (h₁.ext_of_apply T.ι₀ (hcc ▸ h₂) fun a ↦ ?_) a
    show e₀' (f.map (T.ι₀.toAlgHom a)) = f.map (e₀ (T.ι₀.toAlgHom a))
    rw [f.map_ι₀, ht₀, hr₀, f.map_ι₀]
    exact congrArg T'.ι₀.toAlgHom (hs₀ a)
  · have h₁ := he₁'.precomp (g := f.homOverlap) (e := f.homOverlap) fun _ ↦ rfl
    have h₂ := h.isDerivation₁.postcomp (g' := f.homOverlap) (e := f.homOverlap) fun _ ↦ rfl
    refine LinearMap.congr_fun (h₁.ext_of_apply T.ι₁ (hcc ▸ h₂) fun a ↦ ?_) a
    show e₁' (f.map (T.ι₁.toAlgHom a)) = f.map (e₁ (T.ι₁.toAlgHom a))
    rw [f.map_ι₁, ht₁, hr₁, f.map_ι₁]
    exact congrArg T'.ι₁.toAlgHom (hs₁ a)

end ExtendChartLifts

/-- **The ideal of the locus where a family is not submersive**: the multipliers that carry the
vertical derivations over the overlap into the image of the Kodaira–Spencer map. -/
def smoothIdeal (T : TwoChartTorsor H C R) : Ideal R where
  carrier := {f | ∀ η ∈ verticalDerivations T.P, ∃ D e₀ e₁,
    ExtendChartLifts T D e₀ e₁ ∧ e₀ - e₁ = paramHom T.P f • η}
  add_mem' {f g} hf hg η hη := by
    obtain ⟨D, e₀, e₁, h, he⟩ := hf η hη
    obtain ⟨D', e₀', e₁', h', he'⟩ := hg η hη
    exact ⟨_, _, _, h.add h', by rw [add_sub_add_comm, he, he', map_add, add_smul]⟩
  zero_mem' η _ := ⟨0, 0, 0, .zero T, by simp⟩
  smul_mem' r f hf η hη := by
    obtain ⟨D, e₀, e₁, h, he⟩ := hf η hη
    refine ⟨_, _, _, h.smul r, LinearMap.ext fun a ↦ ?_⟩
    show paramHom T.P r * e₀ a - paramHom T.P r * e₁ a = paramHom T.P (r * f) * η a
    rw [← mul_sub, show e₀ a - e₁ a = paramHom T.P f * η a from LinearMap.congr_fun he a, map_mul,
      mul_assoc]

theorem isSubmersive_iff_one_mem : IsSubmersive T ↔ 1 ∈ smoothIdeal T :=
  forall₂_congr fun η _ ↦ by simp only [map_one, one_smul]

section Smooth

variable [Algebra.FiniteType k H] {φ : R →ₐ[k] R'}

attribute [local instance] AffineTorsor.rowsModule

/-- **The submersive locus under smooth changes of the parameters.** -/
theorem map_mem_smoothIdeal (hφ : φ.toRingHom.FormallySmooth) (f : TwoChartTorsor.Hom φ T T')
    {x : R} (hx : x ∈ smoothIdeal T) : φ x ∈ smoothIdeal T' := by
  let : Algebra R R' := φ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have : Algebra.FormallySmooth R R' := hφ
  obtain ⟨r, b, d, hd, hc⟩ := exists_adjointMatrix k H
  obtain ⟨e, he⟩ : ∃ e : R' ⊗[R] T.P.rows _ ≃ₗ[R'] T'.P.rows _,
      ∀ s v, e (s ⊗ₜ v) = (s ⊗ₜ[k] (1 : C.A)) • f.homOverlap.mapRows v :=
    AffineTorsor.Hom.exists_rowsEquiv (f := f.homOverlap) hc
  intro η hη
  obtain ⟨w, hw⟩ := (adjointDerivation T'.P hd).surjective ⟨η, hη⟩
  obtain rfl : (adjointDerivation T'.P hd w).1 = η := congrArg Subtype.val hw
  clear hw hη
  obtain ⟨t, rfl⟩ := e.surjective w
  induction t with
  | zero => exact ⟨0, 0, 0, .zero T', by simp⟩
  | add t t' h h' =>
    obtain ⟨D, e₀, e₁, h, he⟩ := h
    obtain ⟨D', e₀', e₁', h', he'⟩ := h'
    exact ⟨_, _, _, h.add h', by
      rw [add_sub_add_comm, he, he', map_add, map_add, Submodule.coe_add, smul_add]⟩
  | tmul s v =>
    obtain ⟨D, e₀, e₁, h, hv⟩ := hx _ (adjointDerivation T.P hd v).2
    obtain ⟨D', hD⟩ := exists_derivation_algebraMap (B := R') D
    obtain ⟨e₀', e₁', h', h₀, h₁⟩ := h.exists_extend f hD
    have h₂ := (h'.smul s).sub_mem
    have h₃ : paramHom T'.P (φ x) • (adjointDerivation T'.P hd (e (s ⊗ₜ v))).1 ∈
        verticalDerivations T'.P := by
      have := (adjointDerivation T'.P hd (e (s ⊗ₜ v))).2.smul (algebraMap R' (R' ⊗[k] C.A) (φ x))
      rwa [smul_zero] at this
    refine ⟨_, _, _, h'.smul s, h₂.ext_of_apply f.homOverlap h₃ fun a ↦ ?_⟩
    show paramHom T'.P s * e₀' (f.map a) - paramHom T'.P s * e₁' (f.map a) =
      paramHom T'.P (φ x) * (adjointDerivation T'.P hd (e (s ⊗ₜ v))).1 (f.map a)
    rw [he, adjointDerivation_smul_apply, h₀, h₁, ← mul_sub, ← map_sub,
      show e₀ a - e₁ a = paramHom T.P x * (adjointDerivation T.P hd v).1 a from
        LinearMap.congr_fun hv a, map_mul,
      show f.map (paramHom T.P x) = paramHom T'.P (φ x) from f.homOverlap.apply_paramHom x,
      show f.map ((adjointDerivation T.P hd v).1 a) = _ from
        apply_adjointDerivation hd f.homOverlap v a]
    exact mul_left_comm _ _ _

/-- A smooth change of the parameters that inverts an element of the ideal makes the family
submersive. -/
theorem isSubmersive_of_isUnit (hφ : φ.toRingHom.FormallySmooth) (f : TwoChartTorsor.Hom φ T T')
    {x : R} (hx : x ∈ smoothIdeal T) (hu : IsUnit (φ x)) : IsSubmersive T' :=
  isSubmersive_iff_one_mem.2 <| (Ideal.eq_top_of_isUnit_mem _ (map_mem_smoothIdeal hφ f hx) hu).ge
    trivial

end Smooth

/-- The Kodaira–Spencer map of a family is onto the vertical derivations over the overlap of a
restriction of the family, for instance to a point of the parameters. -/
def IsSubmersiveAt {φ : R →ₐ[k] R'} (h : TwoChartTorsor.Hom φ T T') : Prop :=
  ∀ η ∈ verticalDerivations T'.P, ∃ D e₀ e₁,
    ExtendChartLifts T D e₀ e₁ ∧ ∀ a, h.map (e₀ a - e₁ a) = η (h.map a)

/-- Nakayama's lemma for a submodule with finite quotient. -/
theorem exists_smul_mem_of_forall_sub_mem {V : Type*} [AddCommGroup V] [Module R V] (I : Ideal R)
    (N : Submodule R V) [Module.Finite R (V ⧸ N)]
    (h : ∀ v, ∃ w ∈ N, v - w ∈ I • (⊤ : Submodule R V)) : ∃ x, x - 1 ∈ I ∧ ∀ v, x • v ∈ N := by
  obtain ⟨x, hx, hxN⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I
    (⊤ : Submodule R (V ⧸ N)) Module.Finite.fg_top fun q _ ↦ by
      obtain ⟨v, rfl⟩ := N.mkQ_surjective q
      obtain ⟨w, hw, hvw⟩ := h v
      have hv : N.mkQ v = N.mkQ (v - w) := by
        rw [map_sub, (N.mkQ_apply w).trans ((Submodule.Quotient.mk_eq_zero N).2 hw), sub_zero]
      have := Submodule.mem_map_of_mem (f := N.mkQ) hvw
      rwa [Submodule.map_smul'', Submodule.map_top, N.range_mkQ, ← hv] at this
  exact ⟨x, hx, fun v ↦ (Submodule.Quotient.mk_eq_zero _).1 (hxN (N.mkQ v) trivial)⟩

section Rows

attribute [local instance] AffineTorsor.rowsModule

variable [Algebra.FiniteType k H] {r : ℕ} {b : Module.Basis (Fin r) k (PointDerivation k H)}
  {d : Fin r → Fin r → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

variable (T) in
/-- The adjoint rows over the overlap in the image of the Kodaira–Spencer map. -/
def spencerRows : Submodule R (T.P.rows fun i j ↦ antipode k (d j i)) where
  carrier := {v | ∃ D e₀ e₁, ExtendChartLifts T D e₀ e₁ ∧ e₀ - e₁ = (adjointDerivation T.P hd v).1}
  add_mem' {v w} hv hw := by
    obtain ⟨D, e₀, e₁, h, he⟩ := hv
    obtain ⟨D', e₀', e₁', h', he'⟩ := hw
    exact ⟨_, _, _, h.add h', by rw [add_sub_add_comm, he, he', map_add]; rfl⟩
  zero_mem' := ⟨0, 0, 0, .zero T, by simp⟩
  smul_mem' x v hv := by
    have := T.P.isScalarTower_rows (c := fun i j ↦ antipode k (d j i))
    obtain ⟨D, e₀, e₁, h, he⟩ := hv
    refine ⟨_, _, _, h.smul x, LinearMap.ext fun a ↦ ?_⟩
    rw [← algebraMap_smul (R ⊗[k] C.A) x, adjointDerivation_smul_apply, ← he]
    exact (mul_sub _ _ _).symm

/-- The image of the Kodaira–Spencer map has finite corank. -/
theorem finite_quotient_spencerRows
    (hc : FDComod.IsComatrix (k := k) fun i j ↦ antipode k (d j i)) :
    Module.Finite R ((T.P.rows fun i j ↦ antipode k (d j i)) ⧸ spencerRows T hd) := by
  obtain ⟨a, ψ, hψ⟩ := T.exists_surjective_coprod hc 0
  refine Module.Finite.of_surjective ((spencerRows T hd).mkQ ∘ₗ ψ) fun q ↦ ?_
  obtain ⟨y, rfl⟩ := (spencerRows T hd).mkQ_surjective q
  obtain ⟨⟨x, w⟩, rfl⟩ := hψ y
  refine ⟨w, (Submodule.Quotient.eq _).2 ?_⟩
  rw [LinearMap.coprod_apply, sub_add_cancel_right, (spencerRows T hd).neg_mem_iff,
    T.cechBase_apply]
  refine ⟨0, (adjointDerivation T.P hd (T.ι₀.mapRows x.1)).1,
    (adjointDerivation T.P hd (T.ι₁.mapRows x.2)).1, ⟨?_, ?_, ⟨_, ?_,
      fun a ↦ (apply_adjointDerivation hd T.ι₀ x.1 a).symm⟩, ⟨_, ?_,
      fun a ↦ (apply_adjointDerivation hd T.ι₁ x.2 a).symm⟩⟩, ?_⟩
  any_goals
    rw [Derivation.coe_zero_linearMap, LinearMap.rTensor_zero]
    exact isTorsorDerivation_adjointDerivation hd (fun _ ↦ rfl) _
  simp only [TwoChartTorsor.cech, zpow_zero, Units.val_one, one_smul, LinearMap.coe_mk,
    AddHom.coe_mk, map_sub, Submodule.coe_sub]

/-- **A family is submersive near a point where its Kodaira–Spencer map is onto.** -/
theorem IsSubmersiveAt.exists_mem_smoothIdeal {φ : R →ₐ[k] R'} (hφ : Function.Surjective φ)
    {h : TwoChartTorsor.Hom φ T T'} (hT : IsSubmersiveAt h) : ∃ x ∈ smoothIdeal T, φ x = 1 := by
  let : Algebra R R' := φ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  obtain ⟨r, b, d, hd, hc⟩ := exists_adjointMatrix k H
  have := T.P.isScalarTower_rows (c := fun i j ↦ antipode k (d j i))
  have := finite_quotient_spencerRows (T := T) hd hc
  obtain ⟨e, he'⟩ : ∃ e : R' ⊗[R] T.P.rows _ ≃ₗ[R'] T'.P.rows _,
      ∀ s v, e (s ⊗ₜ v) = (s ⊗ₜ[k] (1 : C.A)) • h.homOverlap.mapRows v :=
    AffineTorsor.Hom.exists_rowsEquiv (f := h.homOverlap) hc
  obtain ⟨x, hx, hxN⟩ := exists_smul_mem_of_forall_sub_mem (RingHom.ker (algebraMap R R'))
    (spencerRows T hd) fun v ↦ by
      obtain ⟨D, e₀, e₁, h', he⟩ := hT _ (adjointDerivation T'.P hd (h.homOverlap.mapRows v)).2
      obtain ⟨w, hw⟩ := (adjointDerivation T.P hd).surjective ⟨_, h'.sub_mem⟩
      refine ⟨w, ⟨D, e₀, e₁, h', (congrArg Subtype.val hw).symm⟩,
        TensorProduct.mem_ker_smul_top_of_one_tmul_eq_zero hφ (e.injective ?_)⟩
      have hvw : h.homOverlap.mapRows v = h.homOverlap.mapRows w := by
        refine (adjointDerivation T'.P hd).injective (Subtype.ext (LinearMap.ext fun x ↦ ?_))
        obtain ⟨a, rfl⟩ := h.homOverlap.surjective (TwoChartTorsor.surjective_map_id hφ _) x
        rw [← apply_adjointDerivation hd h.homOverlap w, hw]
        exact (he a).symm
      rw [he', map_zero, map_sub, hvw, sub_self, smul_zero]
  refine ⟨x, fun η hη ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (adjointDerivation T.P hd).surjective ⟨η, hη⟩
    obtain ⟨D, e₀, e₁, h', he⟩ := hxN v
    refine ⟨D, e₀, e₁, h', he.trans (LinearMap.ext fun a ↦ ?_)⟩
    rw [← algebraMap_smul (R ⊗[k] C.A) x, adjointDerivation_smul_apply, hv]
    rfl
  · rw [← sub_eq_zero, ← map_one φ, ← map_sub]
    exact hx

end Rows

end SatakeTheory.CoarseFunctor
