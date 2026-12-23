/-
Linear systems over group rings of abelian groups are solvable when they are in finite quotients.
-/
import Canon.Lemmas.GroupRing.ResidualFinite
import Mathlib.RingTheory.Ideal.Operations

/-!
# Submodules detected in finite quotients

Over the integral group ring of a finitely generated abelian group `H`, a vector lies in a
submodule if, for every finite quotient of `H`, its image lies in the span of the image of the
submodule.  So a linear system with solutions in all finite quotients has one.

* `TwistedAlexanderB.Detection.mem_of_forall_finite_mem_span`
-/

open MonoidAlgebra

namespace TwistedAlexanderB.Detection

/-- A vector whose image lies in the span of the image of a submodule lies in the submodule up to
the kernel of a map to a quotient ring. -/
theorem mem_sup_smul_top_of_mem_span {R S : Type*} [CommRing R] [Semiring S] {n : Type*} [Finite n]
    (φ : R →+* S) {I : Ideal R} (ψ : S →+* R ⧸ I) (hψ : ψ.comp φ = Ideal.Quotient.mk I) (N : Submodule R (n → R)) (x : n → R)
    (hx : φ ∘ x ∈ Submodule.span S ((fun y => φ ∘ y) '' (N : Set (n → R)))) :
    x ∈ N ⊔ (I • ⊤ : Submodule R (n → R)) := by
  classical
  have := Fintype.ofFinite n
  have hψ' : ∀ y, ψ (φ y) = Ideal.Quotient.mk I y := fun y => RingHom.congr_fun hψ y
  have hpi : ∀ y : n → R, (∀ j, y j ∈ I) → y ∈ N ⊔ (I • ⊤ : Submodule R (n → R)) := fun y hy => by
    refine Submodule.mem_sup_right ?_
    rw [pi_eq_sum_univ y]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hy j) Submodule.mem_top
  suffices key : ∀ z ∈ Submodule.span S ((fun y => φ ∘ y) '' (N : Set (n → R))), ∀ y : n → R,
      (∀ j, ψ (z j) = Ideal.Quotient.mk I (y j)) → y ∈ N ⊔ (I • ⊤ : Submodule R (n → R)) from
    key _ hx x fun j => hψ' (x j)
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, rfl⟩ := hz
    intro y hy
    rw [← add_sub_cancel w y]
    refine add_mem (Submodule.mem_sup_left hw) (hpi _ fun j => ?_)
    rw [Pi.sub_apply, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hy j]
    show ψ (φ (w j)) - _ = 0
    rw [hψ', sub_self]
  | zero =>
    intro y hy
    refine hpi _ fun j => Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [← hy j, Pi.zero_apply, map_zero]
  | add z z' _ _ hz hz' =>
    intro y hy
    choose w hw using fun j => Ideal.Quotient.mk_surjective (ψ (z j))
    rw [← add_sub_cancel w y]
    refine add_mem (hz w fun j => (hw j).symm) (hz' _ fun j => ?_)
    rw [Pi.sub_apply, map_sub, ← hy j, hw, Pi.add_apply, map_add, add_sub_cancel_left]
  | smul c z _ hz =>
    intro y hy
    choose w hw using fun j => Ideal.Quotient.mk_surjective (ψ (z j))
    obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (ψ c)
    rw [← add_sub_cancel (c' • w) y]
    refine add_mem (Submodule.smul_mem _ _ (hz w fun j => (hw j).symm)) (hpi _ fun j => ?_)
    rw [Pi.sub_apply, Pi.smul_apply, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hy j,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hc', hw, sub_self]

/-- A vector lies in a submodule if it does so in every finite quotient of the group. -/
theorem mem_of_forall_finite_mem_span {H : Type} [CommGroup H] [Group.FG H] {n : Type*} [Finite n]
    (N : Submodule (MonoidAlgebra ℤ H) (n → MonoidAlgebra ℤ H)) (x : n → MonoidAlgebra ℤ H)
    (h : ∀ (A : Type) [CommGroup A] [Finite A] (χ : H →* A),
      mapDomainRingHom ℤ χ ∘ x ∈ Submodule.span (MonoidAlgebra ℤ A)
        ((fun y => mapDomainRingHom ℤ χ ∘ y) '' (N : Set (n → MonoidAlgebra ℤ H)))) :
    x ∈ N := by
  classical
  have : Algebra.FiniteType ℤ (MonoidAlgebra ℤ H) := MonoidAlgebra.finiteType_of_fg
  have : IsNoetherianRing (MonoidAlgebra ℤ H) := Algebra.FiniteType.isNoetherianRing ℤ (MonoidAlgebra ℤ H)
  have := Fintype.ofFinite n
  by_contra hx
  -- a maximal ideal whose powers do not absorb the class of `x`
  let x' : (n → MonoidAlgebra ℤ H) ⧸ N := Submodule.Quotient.mk x
  let ann : Ideal (MonoidAlgebra ℤ H) := LinearMap.ker (LinearMap.toSpanSingleton (MonoidAlgebra ℤ H) _ x')
  have hne : ann ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    intro h1
    simp only [ann, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1
    exact hx ((Submodule.Quotient.mk_eq_zero N).1 h1)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal ann hne
  obtain ⟨i, hi⟩ : ∃ i : ℕ, x' ∉ (m ^ i • ⊤ : Submodule (MonoidAlgebra ℤ H) ((n → MonoidAlgebra ℤ H) ⧸ N)) := by
    rw [← not_forall, ← Submodule.mem_iInf, Ideal.mem_iInf_smul_pow_eq_bot_iff]
    rintro ⟨r, hr⟩
    refine hm.ne_top (m.eq_top_iff_one.2 ?_)
    have h1 : 1 - (r : (MonoidAlgebra ℤ H)) ∈ ann := by
      simp only [ann, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul, one_smul, hr,
        sub_self]
    simpa using m.add_mem (hle h1) r.2
  have : Finite (MonoidAlgebra ℤ H ⧸ m ^ i) := GroupRing.finite_quotient_pow_of_isMaximal (MonoidAlgebra ℤ H) m i
  -- the quotient by the power factors through a finite quotient of the group
  let χ : H →* (MonoidAlgebra ℤ H ⧸ m ^ i)ˣ :=
    ((Ideal.Quotient.mk (m ^ i)).toMonoidHom.comp (MonoidAlgebra.of ℤ H)).toHomUnits
  let L := MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ H ⧸ m ^ i) _ (Units.coeHom _)
  have hL : L.toRingHom.comp (mapDomainRingHom ℤ χ) = Ideal.Quotient.mk (m ^ i) := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [L, χ, show single (1 : H) r = (r : MonoidAlgebra ℤ H) from rfl]
    · intro a
      simp [L, χ]
  have h' := h ((MonoidAlgebra ℤ H ⧸ m ^ i)ˣ) χ
  have hK : x ∈ N ⊔ (m ^ i • ⊤ : Submodule (MonoidAlgebra ℤ H) (n → MonoidAlgebra ℤ H)) :=
    mem_sup_smul_top_of_mem_span (S := MonoidAlgebra ℤ (MonoidAlgebra ℤ H ⧸ m ^ i)ˣ)
      (mapDomainRingHom ℤ χ) L.toRingHom hL N x h'
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hK
  refine hi ?_
  have e : x' = N.mkQ b := by
    rw [show x' = N.mkQ x from rfl, ← hab, map_add, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero N).2 ha, zero_add]
  rw [e]
  have := Submodule.mem_map_of_mem (f := N.mkQ) hb
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

end TwistedAlexanderB.Detection
