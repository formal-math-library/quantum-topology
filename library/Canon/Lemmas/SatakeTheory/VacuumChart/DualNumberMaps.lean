import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualFamily
import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterBundle
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightComponents

/-!
# Maps of line bundles over the dual numbers

Line bundles on a family of curves over the dual numbers have no maps other than zero if their
restrictions to the first order have none.

## Main result

* `SatakeTheory.CoarseFunctor.HasNoMaps.of_dualNumber`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

section Chart

variable {k Λ D B : Type u} [Field k] [AddCommGroup Λ] [CommRing D] [Algebra k D] [CommRing B]
  [Algebra k B] {ρ : D →ₐ[k] B} {ε : D} {U V : AffineTorsor k (AddMonoidAlgebra k Λ) D}
  {U₀ V₀ : AffineTorsor k (AddMonoidAlgebra k Λ) B} (u : AffineTorsor.Hom ρ U U₀)
  (v : AffineTorsor.Hom ρ V V₀) {χ ψ : Λ}

/-- A function of a weight that vanishes modulo `ε` is a multiple of `ε`. -/
theorem exists_eq_smul_of_mapWeight_eq_zero (hρ : Function.Surjective ρ)
    (hε : ∀ x, ρ x = 0 → ε ∣ x) {a : torusWeight V ψ} (ha : mapWeight v ψ a = 0) :
    ∃ b, a = ε • b := by
  have h1 : (a : V) ∈ v.ker := congrArg Subtype.val ha
  rw [v.ker_eq_map hρ] at h1
  have h2 : (RingHom.ker ρ.toRingHom).map (algebraMap D V) ≤ Ideal.span {algebraMap D V ε} :=
    Ideal.map_le_iff_le_comap.2 fun x hx ↦
      Ideal.mem_span_singleton.2 (map_dvd (algebraMap D V) (hε x hx))
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (h2 h1)
  refine ⟨⟨weightPart V.coaction ψ b, coact_weightPart _ _ _⟩, Subtype.ext ?_⟩
  rw [← weightPart_eq_self a.2, hb, ← Algebra.smul_def, weightPart_smul]
  rfl

/-- A function of a weight that is killed by `ε` vanishes modulo `ε`. -/
theorem mapWeight_eq_zero_of_smul (hε : ∀ x, ε * x = 0 → ρ x = 0) {a : torusWeight V ψ}
    (ha : ε • a = 0) : mapWeight v ψ a = 0 := by
  have := V.isTorsor.faithfullyFlat
  obtain ⟨n, c, y, hy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Fin 1 ↦ ε) (x := fun _ ↦ (a : V)) (by simpa using congrArg Subtype.val ha)
  refine Subtype.ext (?_ : v.toAlgHom a = 0)
  rw [show (a : V) = _ from hy 0, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Algebra.smul_def, map_mul, v.map_algebraMap, hε _ (by simpa using hc j), map_zero, zero_mul]

/-- The functions of a weight modulo `ε` lift. -/
theorem surjective_mapWeight (hρ : Function.Surjective ρ) :
    Function.Surjective (mapWeight u χ) := fun y ↦ by
  obtain ⟨x, hx⟩ := u.surjective hρ y
  refine ⟨⟨weightPart U.coaction χ x, coact_weightPart _ _ _⟩, Subtype.ext ?_⟩
  exact (u.isEquivariant.reynolds_apply _ _).trans ((congrArg _ hx).trans (weightPart_eq_self y.2))

/-- A map of functions of weights that vanishes modulo `ε`, divided by `ε`. -/
theorem exists_linearMap_of_mapWeight_eq_zero (hρ : Function.Surjective ρ)
    (hε : ∀ x, ρ x = 0 → ε ∣ x) (hε' : ∀ x, ε * x = 0 → ρ x = 0)
    (f : torusWeight U χ →ₗ[D] torusWeight V ψ) (hf : ∀ a, mapWeight v ψ (f a) = 0) :
    ∃ g : torusWeight U₀ χ →ₗ[B] torusWeight V₀ ψ,
      ∀ a b, f a = ε • b → g (mapWeight u χ a) = mapWeight v ψ b := by
  have key {a a' b b'} (h : f a = ε • b) (h' : f a' = ε • b')
      (haa : mapWeight u χ a = mapWeight u χ a') : mapWeight v ψ b = mapWeight v ψ b' := by
    obtain ⟨c, hc⟩ := exists_eq_smul_of_mapWeight_eq_zero u hρ hε (a := a - a')
      (by rw [map_sub, haa, sub_self])
    have h1 := mapWeight_eq_zero_of_smul v hε' (a := b - b' - f c) (by
      rw [smul_sub, smul_sub, ← h, ← h', ← map_sub, hc, map_smul, sub_self])
    rwa [map_sub, hf, sub_zero, map_sub, sub_eq_zero] at h1
  choose b hb using fun a ↦ exists_eq_smul_of_mapWeight_eq_zero v hρ hε (hf a)
  choose s hs using surjective_mapWeight u (χ := χ) hρ
  refine ⟨{ toFun x := mapWeight v ψ (b (s x)), map_add' x y := ?_, map_smul' c x := ?_ },
    fun a b' h ↦ key (hb _) h (hs _)⟩
  · rw [← map_add]
    exact key (a' := s x + s y) (hb _) (by rw [map_add, hb, hb, smul_add])
      (by rw [hs, map_add, hs, hs])
  · obtain ⟨c, rfl⟩ := hρ c
    rw [RingHom.id_apply, ← mapWeight_smul]
    exact key (a' := c • s x) (hb _) (by rw [map_smul, hb, smul_comm])
      (by rw [hs, mapWeight_smul, hs])

end Chart

/-- The functions on a chart over the dual numbers and the parameter. -/
theorem surjective_and_dvd_of_dualNumber {k R S : Type u} [Field k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (e : DualNumber R ≃ₐ[k] S) {π : S →ₐ[k] R}
    (hπ : ∀ x, π (e x) = x.fst) (A : Type u) [CommRing A] [Algebra k A] :
    Function.Surjective (Algebra.TensorProduct.map π (AlgHom.id k A)) ∧
      (∀ x, Algebra.TensorProduct.map π (AlgHom.id k A) x = 0 →
        algebraMap S (S ⊗[k] A) (e (.inr 1)) ∣ x) ∧
      ∀ x, algebraMap S (S ⊗[k] A) (e (.inr 1)) * x = 0 →
        Algebra.TensorProduct.map π (AlgHom.id k A) x = 0 := by
  have h := isDualBase_tensorProduct k R A
  let E : DualNumber R ⊗[k] A ≃ₐ[k] S ⊗[k] A := Algebra.TensorProduct.congr e .refl
  have hE (x) : Algebra.TensorProduct.map π (AlgHom.id k A) (E x) =
      Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k R R) (AlgHom.id k A) x := by
    refine DFunLike.congr_fun (f := (Algebra.TensorProduct.map π (AlgHom.id k A)).comp E.toAlgHom)
      (Algebra.TensorProduct.ext' fun r a ↦ ?_) x
    simp [E, hπ]
  have hε : E (algebraMap (DualNumber R) _ (.inr 1)) = algebraMap S _ (e (.inr 1)) := by
    simp [E]
  refine ⟨fun y ↦ ⟨E _, (hE _).trans (h.retract y)⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := E.surjective x
    rw [hE] at hx
    have h1 := congrArg E (h.decomp x)
    rw [hx, map_zero, zero_add, map_mul, hε] at h1
    exact ⟨_, h1⟩
  · obtain ⟨x, rfl⟩ := E.surjective x
    rw [hE]
    rw [← hε, ← map_mul, map_eq_zero_iff E E.injective, h.decomp x, mul_add, ← mul_assoc,
      h.mul_self, zero_mul, add_zero] at hx
    have h1 := congrArg (((TrivSqZeroExt.sndHom R R).restrictScalars k).rTensor A)
      ((mul_comm _ _).trans hx)
    rwa [h.part_mul, h.part_epsilon, mul_one, map_zero] at h1

variable {k Λ R S : Type u} [Field k] [AddCommGroup Λ] [CommRing R] [Algebra k R] [CommRing S]
  [Algebra k S] {C : TwoChartCurve k}

/-- **Line bundles without maps** over the first order have none over the dual numbers. -/
theorem HasNoMaps.of_dualNumber (e : DualNumber R ≃ₐ[k] S) {π : S →ₐ[k] R}
    (hπ : ∀ x, π (e x) = x.fst) {U V : TwoChartTorsor (AddMonoidAlgebra k Λ) C S}
    {U₀ V₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C R} (u : TwoChartTorsor.Hom π U U₀)
    (v : TwoChartTorsor.Hom π V V₀) {χ ψ : Λ} (h : HasNoMaps U₀ V₀ χ ψ) : HasNoMaps U V χ ψ := by
  obtain ⟨hρ₀, hd₀, ha₀⟩ := surjective_and_dvd_of_dualNumber e hπ C.A₀
  obtain ⟨hρ₁, hd₁, ha₁⟩ := surjective_and_dvd_of_dualNumber e hπ C.A₁
  obtain ⟨hρ, hd, ha⟩ := surjective_and_dvd_of_dualNumber e hπ C.A
  let ε (A : Type u) [CommRing A] [Algebra k A] : S ⊗[k] A := algebraMap S (S ⊗[k] A) (e (.inr 1))
  have hε₀ (b : torusWeight V.P₀ ψ) : V.ι₀.toAlgHom (ε C.A₀ • b : torusWeight V.P₀ ψ) =
      ε C.A • V.ι₀.toAlgHom b := (congrArg Subtype.val (mapWeight_smul V.ι₀ ψ _ b)).trans
    (congrArg (· • V.ι₀.toAlgHom b) ((C.res₀ S).commutes _))
  have hε₁ (b : torusWeight V.P₁ ψ) : V.ι₁.toAlgHom (ε C.A₁ • b : torusWeight V.P₁ ψ) =
      ε C.A • V.ι₁.toAlgHom b := (congrArg Subtype.val (mapWeight_smul V.ι₁ ψ _ b)).trans
    (congrArg (· • V.ι₁.toAlgHom b) ((C.res₁ S).commutes _))
  -- maps that vanish over the first order vanish up to the second one
  have key (f₀ : torusWeight U.P₀ χ →ₗ[S ⊗[k] C.A₀] torusWeight V.P₀ ψ)
      (f₁ : torusWeight U.P₁ χ →ₗ[S ⊗[k] C.A₁] torusWeight V.P₁ ψ)
      (f : torusWeight U.P χ →ₗ[S ⊗[k] C.A] torusWeight V.P ψ)
      (h₀ : ∀ a, (f ⟨_, apply_mem_torusWeight U.ι₀ a.2⟩ : V.P) = V.ι₀.toAlgHom (f₀ a))
      (h₁ : ∀ a, (f ⟨_, apply_mem_torusWeight U.ι₁ a.2⟩ : V.P) = V.ι₁.toAlgHom (f₁ a))
      (hf : ∀ a, mapWeight v.homOverlap ψ (f a) = 0) (a b) (hab : f a = ε C.A • b) :
      mapWeight v.homOverlap ψ b = 0 := by
    have hf₀ (a) : mapWeight v.hom₀ ψ (f₀ a) = 0 := by
      refine Subtype.ext (V₀.ι₀.injective (C.res₀_injective R) (?_ : _ = V₀.ι₀.toAlgHom 0))
      exact (DFunLike.congr_fun v.comm₀ (f₀ a).1).symm.trans ((congrArg v.map (h₀ a)).symm.trans
        ((congrArg Subtype.val (hf _)).trans (map_zero _).symm))
    have hf₁ (a) : mapWeight v.hom₁ ψ (f₁ a) = 0 := by
      refine Subtype.ext (V₀.ι₁.injective (C.res₁_injective R) (?_ : _ = V₀.ι₁.toAlgHom 0))
      exact (DFunLike.congr_fun v.comm₁ (f₁ a).1).symm.trans ((congrArg v.map (h₁ a)).symm.trans
        ((congrArg Subtype.val (hf _)).trans (map_zero _).symm))
    obtain ⟨g, hg⟩ := exists_linearMap_of_mapWeight_eq_zero u.homOverlap v.homOverlap hρ hd ha f hf
    obtain ⟨g₀, hg₀⟩ := exists_linearMap_of_mapWeight_eq_zero u.hom₀ v.hom₀ hρ₀ hd₀ ha₀ f₀ hf₀
    obtain ⟨g₁, hg₁⟩ := exists_linearMap_of_mapWeight_eq_zero u.hom₁ v.hom₁ hρ₁ hd₁ ha₁ f₁ hf₁
    rw [← hg a b hab, h g₀ g₁ g (fun a ↦ ?_) (fun a ↦ ?_), LinearMap.zero_apply]
    · obtain ⟨a, rfl⟩ := surjective_mapWeight u.hom₀ hρ₀ a
      obtain ⟨b, hb⟩ := exists_eq_smul_of_mapWeight_eq_zero v.hom₀ hρ₀ hd₀ (hf₀ a)
      have h3 := hg (mapWeight U.ι₀ χ a) (mapWeight V.ι₀ ψ b)
        (Subtype.ext ((h₀ a).trans (hb ▸ hε₀ b)))
      rw [hg₀ a b hb]
      exact (congrArg (fun x ↦ (g x : V₀.P)) (Subtype.ext
        (DFunLike.congr_fun u.comm₀ a.1).symm)).trans ((congrArg Subtype.val h3).trans
          (DFunLike.congr_fun v.comm₀ b.1))
    · obtain ⟨a, rfl⟩ := surjective_mapWeight u.hom₁ hρ₁ a
      obtain ⟨b, hb⟩ := exists_eq_smul_of_mapWeight_eq_zero v.hom₁ hρ₁ hd₁ (hf₁ a)
      have h3 := hg (mapWeight U.ι₁ χ a) (mapWeight V.ι₁ ψ b)
        (Subtype.ext ((h₁ a).trans (hb ▸ hε₁ b)))
      rw [hg₁ a b hb]
      exact (congrArg (fun x ↦ (g x : V₀.P)) (Subtype.ext
        (DFunLike.congr_fun u.comm₁ a.1).symm)).trans ((congrArg Subtype.val h3).trans
          (DFunLike.congr_fun v.comm₁ b.1))
  intro f₀ f₁ f h₀ h₁
  have h2 (a) : mapWeight v.homOverlap ψ (f a) = 0 := by
    refine key (ε C.A₀ • f₀) (ε C.A₁ • f₁) (ε C.A • f)
      (fun a ↦ (congrArg (ε C.A • ·) (h₀ a)).trans (hε₀ (f₀ a)).symm)
      (fun a ↦ (congrArg (ε C.A • ·) (h₁ a)).trans (hε₁ (f₁ a)).symm) (fun a ↦ ?_) a _ rfl
    rw [LinearMap.smul_apply, mapWeight_smul]
    simp [ε, hπ]
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨b, hb⟩ := exists_eq_smul_of_mapWeight_eq_zero v.homOverlap hρ hd (h2 a)
  obtain ⟨b', rfl⟩ := exists_eq_smul_of_mapWeight_eq_zero v.homOverlap hρ hd
    (key f₀ f₁ f h₀ h₁ h2 a b hb)
  rw [hb, smul_smul, ← map_mul, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero, map_zero, zero_smul]
  rfl

end SatakeTheory.CoarseFunctor
