/-
A linear map with kernel and cokernel of finite dimension has a framing.
-/
import Canon.InstantonFloer.Framing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Existence of framings

A map that is linear on a space `U0` of good unknowns, with values in a space `T0`, has a framing
when its kernel in `U0` has finite dimension, finitely many vectors span `T0` modulo its image, and
the admitted forms are linear on `U0` and separate its points.  No topology is used.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isFraming`: the framing.
* `FarTopology.InstantonClosed.Cylinder.isFraming_of_bijective`: framings from bases.
-/

open SingularInstanton Module

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- Forms that separate the points of a space of finite dimension contain a basis of its dual. -/
theorem exists_bijective_pi {𝕜 K : Type*} [Field 𝕜] [AddCommGroup K] [Module 𝕜 K]
    [FiniteDimensional 𝕜 K]
    (S : Set (Dual 𝕜 K)) (hS : ∀ k, (∀ φ ∈ S, φ k = 0) → k = 0) :
    ∃ (n : ℕ) (φ : Fin n → Dual 𝕜 K), (∀ i, φ i ∈ S) ∧ Function.Bijective (LinearMap.pi φ) := by
  have hspan : Submodule.span 𝕜 S = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span 𝕜 S)]
    suffices h : (Submodule.span 𝕜 S).dualCoannihilator = ⊥ by simp [h]
    refine (Submodule.eq_bot_iff _).2 fun k hk => hS k fun φ hφ => ?_
    exact (Submodule.mem_dualCoannihilator _).1 hk φ (Submodule.subset_span hφ)
  obtain ⟨s, hsS, hs, hli⟩ := exists_linearIndependent 𝕜 S
  rw [hspan] at hs
  let γ := Basis.mk hli (by simp [hs])
  have : Fintype s := FiniteDimensional.fintypeBasisIndex γ
  let en := (Fintype.equivFin s).symm
  set φ : Fin (Fintype.card s) → Dual 𝕜 K := fun i => (en i).1 with hφ
  have hinj : Function.Injective (LinearMap.pi φ) := by
    refine (injective_iff_map_eq_zero _).2 fun k hk => ?_
    refine (forall_dual_apply_eq_zero_iff 𝕜 k).1 fun ψ => ?_
    have hψ : ψ ∈ Submodule.span 𝕜 (Set.range φ) := by
      rw [show Set.range φ = s by simp [hφ, Set.range_comp' Subtype.val en], hs]
      trivial
    induction hψ using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact congrFun hk i
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  refine ⟨_, φ, fun i => hsS (en i).2, hinj, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
  rw [← Subspace.dual_finrank_eq, finrank_eq_card_basis γ, finrank_pi, Fintype.card_fin]

/-- A border whose vectors give a basis of the cokernel and whose forms give coordinates on the
kernel is a framing. -/
theorem isFraming_of_bijective {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {D : U → T} {D0 : U0 →ₗ[ℝ] T0} (hD0 : ∀ u, (D0 u : T) = D u)
    (hQ : ∀ q ∈ Q0, IsLinearMap ℝ fun u : U0 => q u) {m n : ℕ} (ψ : Fin m → T0)
    (q : Fin n → U → ℝ) (hq : ∀ i, q i ∈ Q0)
    (hψ : Function.Bijective fun p : Fin m → ℝ => (LinearMap.range D0).mkQ (∑ j, p j • ψ j))
    (hφ : Function.Bijective fun (k : LinearMap.ker D0) i => q i ((k : U0) : U)) :
    Border.IsFraming (⟨m, n, fun j => (ψ j : T), fun u i => q i u, 0⟩ : Border U T) D U0 T0 Q0 := by
  refine ⟨fun j => (ψ j).2, fun i => hq i, fun u hu v hv => ?_, fun c u hu => ?_,
    fun f hf y => ?_⟩
  · funext i; exact (hQ (q i) (hq i)).map_add ⟨u, hu⟩ ⟨v, hv⟩
  · funext i; exact (hQ (q i) (hq i)).map_smul c ⟨u, hu⟩
  let Qm : U0 →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => (hQ (q i) (hq i)).mk' _
  -- the border as a linear map
  let G : U0 × (Fin m → ℝ) → T0 × (Fin n → ℝ) := fun x => (D0 x.1 + ∑ j, x.2 j • ψ j, Qm x.1)
  have hclass : ∀ u, (LinearMap.range D0).mkQ (D0 u) = 0 := fun u =>
    (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self D0 u)
  have hG : Function.Bijective G := by
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [G] at h1 h2
      have hp : x.2 = x'.2 := hψ.1 (by
        have := congrArg (LinearMap.range D0).mkQ h1
        simpa only [map_add, hclass, zero_add] using this)
      rw [hp, add_left_inj] at h1
      have hk : (⟨x.1 - x'.1, by simp [h1]⟩ : LinearMap.ker D0) = 0 := hφ.1 (by
        show Qm (x.1 - x'.1) = Qm 0
        rw [map_sub, h2, sub_self, map_zero])
      exact Prod.ext (sub_eq_zero.1 (congrArg Subtype.val hk)) hp
    · obtain ⟨p, hp⟩ := hψ.2 ((LinearMap.range D0).mkQ z.1)
      obtain ⟨u, hu⟩ : z.1 - ∑ j, p j • ψ j ∈ LinearMap.range D0 :=
        (Submodule.Quotient.eq _).1 hp.symm
      obtain ⟨k, hk⟩ := hφ.2 (z.2 - Qm u)
      refine ⟨(u + k, p), Prod.ext ?_ ?_⟩
      · simp [G, hu, LinearMap.mem_ker.1 k.2]
      · show Qm (u + k) = z.2
        rw [map_add, show Qm (k : U0) = z.2 - Qm u from hk, add_sub_cancel]
  obtain ⟨x, hx⟩ := hG.2 (⟨f, hf⟩, y)
  have hext : ∀ z : U0 × (Fin m → ℝ),
      Border.extend D (fun j => (ψ j : T)) (fun u i => q i u)
        (0 : Matrix (Fin n) _ ℝ) ((z.1 : U), z.2) = (((G z).1 : T), (G z).2) := fun z => by
    refine Prod.ext ?_ ?_ <;> simp [Border.extend, G, Qm, hD0]
    rfl
  refine ⟨((x.1 : U), x.2), ⟨x.1.2, (hext x).trans (by rw [hx])⟩, fun z hz => ?_⟩
  have hzG : G (⟨z.1, hz.1⟩, z.2) = G x := by
    rw [hx]
    have h := (hext (⟨z.1, hz.1⟩, z.2)).symm.trans hz.2
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (·.2) h)
  exact congrArg (fun w : U0 × _ => ((w.1 : U), w.2)) (hG.1 hzG)

/-- **Framings exist.**  If the kernel has finite dimension, the image has finite codimension and
the forms separate, some border is a framing. -/
theorem exists_isFraming {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) (hmaps : ∀ u ∈ U0, D u ∈ T0)
    (hker : ∃ K : Submodule ℝ U, FiniteDimensional ℝ K ∧ ∀ u ∈ U0, D u = 0 → u ∈ K)
    (hcoker : ∃ V : Submodule ℝ T, FiniteDimensional ℝ V ∧ V ≤ T0 ∧
      ∀ f ∈ T0, ∃ u ∈ U0, f - D u ∈ V)
    (hQ : ∀ q ∈ Q0, IsLinearMap ℝ fun u : U0 => q u)
    (hsep : ∀ u ∈ U0, (∀ q ∈ Q0, q u = 0) → u = 0) :
    ∃ b : Border U T, b.IsFraming D U0 T0 Q0 := by
  classical
  let D0 : U0 →ₗ[ℝ] T0 :=
    (hD.mk' (fun u : U0 => D u)).codRestrict T0 fun u => hmaps u u.2
  have hD0 : ∀ u : U0, (D0 u : T) = D u := fun u => rfl
  -- the kernel
  obtain ⟨K, hK, hKmem⟩ := hker
  have hfinker : FiniteDimensional ℝ (LinearMap.ker D0) :=
    FiniteDimensional.of_injective
      ((U0.subtype ∘ₗ (LinearMap.ker D0).subtype).codRestrict K fun u =>
        hKmem _ u.1.2 (by
          show D ((u : U0) : U) = 0
          rw [← hD0]; exact congrArg Subtype.val (LinearMap.mem_ker.1 u.2)))
      fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : K => (z : U)) h :))
  -- the cokernel
  obtain ⟨V, hV, hVle, hVmem⟩ := hcoker
  have hfincoker : FiniteDimensional ℝ (T0 ⧸ LinearMap.range D0) := by
    refine Module.Finite.of_surjective
      ((LinearMap.range D0).mkQ ∘ₗ Submodule.inclusion hVle) fun z => ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨u, hu, huV⟩ := hVmem f f.2
    refine ⟨⟨_, huV⟩, (Submodule.Quotient.eq _).2 ⟨-⟨u, hu⟩, Subtype.ext ?_⟩⟩
    simp [hD0]
  let β := finBasis ℝ (T0 ⧸ LinearMap.range D0)
  have hψ0 : ∀ j, ∃ f : T0, (LinearMap.range D0).mkQ f = β j := fun j =>
    Submodule.Quotient.mk_surjective _ (β j)
  choose ψ hψ using hψ0
  -- the forms
  let S : Set (Dual ℝ (LinearMap.ker D0)) :=
    {φ | ∃ q ∈ Q0, ∀ k : LinearMap.ker D0, φ k = q ((k : U0) : U)}
  obtain ⟨n, φ, hφS, hφ⟩ := exists_bijective_pi S fun k hk => by
    refine Subtype.ext (Subtype.ext (hsep _ k.1.2 fun q hq => ?_))
    exact hk ((hQ q hq).mk' _ ∘ₗ (LinearMap.ker D0).subtype) ⟨q, hq, fun _ => rfl⟩
  choose q hq hφq using hφS
  refine ⟨⟨_, n, fun j => (ψ j : T), fun u i => q i u, 0⟩,
    isFraming_of_bijective hD0 hQ ψ q hq ?_ ?_⟩
  · convert β.equivFun.symm.bijective using 1
    funext p
    simp [hψ, Basis.equivFun_symm_apply]
  · convert hφ using 1
    funext k i
    exact (hφq i k).symm

end FarTopology.InstantonClosed.Cylinder
