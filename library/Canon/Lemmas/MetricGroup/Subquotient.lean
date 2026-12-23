import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Subquotients of non-degenerate quadratic forms on finite abelian groups

Let `Q` be a quadratic form on a finite abelian group `G` with values in an abelian group `N`,
whose polar form identifies `G` with its homomorphisms to `N`. Then for every subgroup `H` a
quadratic form on `H^⊥ / (H ∩ H^⊥)` with the values of `Q` is again non-degenerate in this sense
(`polarBilin_bijective_of_quotient`). No assumption is made on `N`: the identification forces
`N` to have at most `p` elements killed by `p` for every prime `p` dividing `|G|`
(`card_torsion_le`), so that a finite abelian group `A` killed by `|G|` has at most `|A|`
homomorphisms to `N` (`card_hom_le`), and the usual count `|K| |K^⊥| = |G|` follows.
-/

universe u v w

namespace MetricGroupLemmas

/-- Over a finite field `K`, if the linear maps from a non-zero finite space `V` to a space `W`
inject into a set with at most `|V|` elements, then `W` has at most `|K|` elements. -/
theorem card_le_of_injective_linearMap {K V W X : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [Finite V] [Nontrivial V] [AddCommGroup W] [Module K W] [Finite X]
    (hX : Nat.card X ≤ Nat.card V) (φ : (V →ₗ[K] W) → X) (hφ : Function.Injective φ) :
    Finite W ∧ Nat.card W ≤ Nat.card K := by
  classical
  let B := Module.Free.chooseBasis K V
  have hι : Nonempty (Module.Free.ChooseBasisIndex K V) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : Subsingleton V := B.repr.toEquiv.subsingleton
    exact not_subsingleton V this
  have hinj : Function.Injective (φ ∘ B.constr K) := hφ.comp (B.constr K).injective
  have hfin : Finite (Module.Free.ChooseBasisIndex K V → W) := Finite.of_injective _ hinj
  have hW : Finite W := by
    obtain ⟨i⟩ := hι
    exact Finite.of_injective (fun w : W => fun _ : Module.Free.ChooseBasisIndex K V => w)
      fun w w' h => congrFun h i
  refine ⟨hW, ?_⟩
  have h1 : Nat.card W ^ Nat.card (Module.Free.ChooseBasisIndex K V) ≤
      Nat.card K ^ Nat.card (Module.Free.ChooseBasisIndex K V) := by
    rw [← Nat.card_fun, ← Nat.card_fun, ← Nat.card_congr B.equivFun.toEquiv]
    exact (Nat.card_le_card_of_injective _ hinj).trans hX
  exact (Nat.pow_le_pow_iff_left Nat.card_pos.ne').mp h1

variable {G : Type u} {N : Type v} [AddCommGroup G] [AddCommGroup N]

/-- The kernel and the cokernel of multiplication by `p` on a finite abelian group have the same
number of elements. -/
theorem card_torsion_eq_card_quotient [Finite G] (p : ℕ) :
    Nat.card {x : G // p • x = 0} =
      Nat.card (G ⧸ LinearMap.range (LinearMap.lsmul ℤ G (p : ℤ))) := by
  have hμ : ∀ g, LinearMap.lsmul ℤ G (p : ℤ) g = p • g := fun g => by
    rw [LinearMap.lsmul_apply, natCast_zsmul]
  have h1 := Submodule.card_eq_card_quotient_mul_card
    (LinearMap.range (LinearMap.lsmul ℤ G (p : ℤ)))
  have h2 := Submodule.card_eq_card_quotient_mul_card
    (LinearMap.ker (LinearMap.lsmul ℤ G (p : ℤ)))
  rw [Nat.card_congr (LinearMap.quotKerEquivRange (LinearMap.lsmul ℤ G (p : ℤ))).toEquiv] at h2
  have h3 : Nat.card {x : G // p • x = 0} =
      Nat.card (LinearMap.ker (LinearMap.lsmul ℤ G (p : ℤ))) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [LinearMap.mem_ker, hμ])
  rw [h3]
  have hpos : 0 < Nat.card (LinearMap.range (LinearMap.lsmul ℤ G (p : ℤ))) := Nat.card_pos
  rw [h1, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos h2.symm

/-- If a bilinear map `b` on a finite abelian group `G` identifies `G` with its homomorphisms to
`N`, then for a prime `p` dividing `|G|` the group `N` has at most `p` elements killed by `p`. -/
theorem card_torsion_le [Finite G] (b : G →ₗ[ℤ] G →ₗ[ℤ] N) (hb : Function.Bijective b)
    {p : ℕ} (hp : p.Prime) (hpG : p ∣ Nat.card G) :
    Finite {t : N // p • t = 0} ∧ Nat.card {t : N // p • t = 0} ≤ p := by
  have hpF : Fact p.Prime := ⟨hp⟩
  have hμ : ∀ g, LinearMap.lsmul ℤ G (p : ℤ) g = p • g := fun g => by
    rw [LinearMap.lsmul_apply, natCast_zsmul]
  have hV : ∀ x : G ⧸ LinearMap.range (LinearMap.lsmul ℤ G (p : ℤ)), p • x = 0 := by
    intro x
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨g, hμ g⟩
  have hW : ∀ t : (nsmulAddMonoidHom p : N →+ N).ker, p • t = 0 := fun t =>
    Subtype.ext (AddMonoidHom.mem_ker.mp t.2)
  obtain ⟨_⟩ : Nonempty (Module (ZMod p) (G ⧸ LinearMap.range (LinearMap.lsmul ℤ G (p : ℤ)))) :=
    ⟨AddCommGroup.zmodModule hV⟩
  obtain ⟨_⟩ : Nonempty (Module (ZMod p) (nsmulAddMonoidHom p : N →+ N).ker) :=
    ⟨AddCommGroup.zmodModule hW⟩
  have : Finite (G ⧸ LinearMap.range (LinearMap.lsmul ℤ G (p : ℤ))) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hcard := card_torsion_eq_card_quotient (G := G) p
  have : Nontrivial (G ⧸ LinearMap.range (LinearMap.lsmul ℤ G (p : ℤ))) := by
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hpG
    have hx0 : x ≠ 0 := fun h => hp.ne_one (by rw [← hx, h, addOrderOf_zero])
    have : Nontrivial {x : G // p • x = 0} :=
      ⟨⟨⟨x, hx ▸ addOrderOf_nsmul_eq_zero x⟩, ⟨0, nsmul_zero p⟩, fun h => hx0 (congrArg Subtype.val h)⟩⟩
    exact (Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ Finite.one_lt_card))
  let toHom : ((G ⧸ LinearMap.range (LinearMap.lsmul ℤ G (p : ℤ))) →ₗ[ZMod p]
      (nsmulAddMonoidHom p : N →+ N).ker) → (G →ₗ[ℤ] N) := fun f =>
    ((nsmulAddMonoidHom p : N →+ N).ker.subtype.toIntLinearMap).comp
      ((f.toAddMonoidHom.toIntLinearMap).comp (Submodule.mkQ _))
  have htoHom : Function.Injective toHom := by
    intro f f' h
    refine LinearMap.ext fun v => ?_
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ v
    exact Subtype.ext (LinearMap.congr_fun h g)
  have hmem : ∀ f, p • (Equiv.ofBijective b hb).symm (toHom f) = 0 := by
    intro f
    apply hb.1
    rw [map_nsmul, map_zero]
    have h := (Equiv.ofBijective b hb).apply_symm_apply (toHom f)
    rw [Equiv.ofBijective_apply] at h
    rw [h]
    refine LinearMap.ext fun g => ?_
    exact AddMonoidHom.mem_ker.mp (f (Submodule.Quotient.mk g)).2
  obtain ⟨hfin, hle⟩ := card_le_of_injective_linearMap (K := ZMod p)
    (X := {x : G // p • x = 0}) hcard.le
    (fun f => ⟨(Equiv.ofBijective b hb).symm (toHom f), hmem f⟩)
    (fun f f' h => htoHom ((Equiv.ofBijective b hb).symm.injective (congrArg Subtype.val h)))
  rw [Nat.card_zmod] at hle
  have e : (nsmulAddMonoidHom p : N →+ N).ker ≃ {t : N // p • t = 0} :=
    Equiv.subtypeEquivRight fun t => AddMonoidHom.mem_ker
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e).symm.le.trans hle⟩

/-- If a bilinear map `b` on a finite abelian group `G` identifies `G` with its homomorphisms to
`N`, then a finite abelian group `A` killed by `|G|` has at most `|A|` homomorphisms to `N`. -/
theorem card_hom_le [Finite G] (b : G →ₗ[ℤ] G →ₗ[ℤ] N) (hb : Function.Bijective b) :
    ∀ (n : ℕ) (A : Type w) [AddCommGroup A] [Finite A], Nat.card A = n →
      (∀ a : A, Nat.card G • a = 0) →
      Finite (A →ₗ[ℤ] N) ∧ Nat.card (A →ₗ[ℤ] N) ≤ Nat.card A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A _ _ hn hA
    by_cases h1 : Nat.card A = 1
    · have hsub : Subsingleton A := (Nat.card_eq_one_iff_unique.mp h1).1
      have : Subsingleton (A →ₗ[ℤ] N) :=
        ⟨fun f g => LinearMap.ext fun x => by
          rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      exact ⟨inferInstance, h1 ▸ Finite.card_le_one_iff_subsingleton.mpr this⟩
    · obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd h1
      have hpF : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' p hpA
      have hpa : p • a = 0 := ha ▸ addOrderOf_nsmul_eq_zero a
      have hpG : p ∣ Nat.card G := ha ▸ addOrderOf_dvd_of_nsmul_eq_zero (hA a)
      obtain ⟨hfin, hle⟩ := card_torsion_le b hb hp hpG
      let B : Submodule ℤ A := AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples a)
      have hBcard : Nat.card B = p := by
        rw [← ha, ← Nat.card_zmultiples a]
        rfl
      have hAB := Submodule.card_eq_card_quotient_mul_card B
      rw [hBcard] at hAB
      have : Finite (A ⧸ B) := Finite.of_surjective _ (Submodule.mkQ_surjective B)
      have hpos : 0 < Nat.card (A ⧸ B) := Nat.card_pos
      have hlt : Nat.card (A ⧸ B) < n := by
        rw [← hn, hAB]
        exact lt_mul_of_one_lt_left hpos hp.one_lt
      obtain ⟨hfinQ, hleQ⟩ := ih _ hlt (A ⧸ B) rfl (by
        intro x
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective B x
        rw [← map_nsmul, hA y, map_zero])
      have hker : ∀ g : A →ₗ[ℤ] N, g a = 0 → B ≤ LinearMap.ker g := by
        intro g hg x hx
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
        rw [LinearMap.mem_ker, map_zsmul, hg, smul_zero]
      classical
      let s : N → (A →ₗ[ℤ] N) := fun t => if h : ∃ f : A →ₗ[ℤ] N, f a = t then h.choose else 0
      have hs : ∀ f : A →ₗ[ℤ] N, s (f a) a = f a := by
        intro f
        have h : ∃ f' : A →ₗ[ℤ] N, f' a = f a := ⟨f, rfl⟩
        simp only [s, dif_pos h]
        exact h.choose_spec
      have hsub : ∀ f : A →ₗ[ℤ] N, (f - s (f a)) a = 0 := fun f => by
        rw [LinearMap.sub_apply, hs, sub_self]
      let J : (A →ₗ[ℤ] N) → {t : N // p • t = 0} × ((A ⧸ B) →ₗ[ℤ] N) := fun f =>
        (⟨f a, by rw [← map_nsmul, hpa, map_zero]⟩, B.liftQ (f - s (f a)) (hker _ (hsub f)))
      have hJ : Function.Injective J := by
        intro f f' h
        have h1 : f a = f' a := congrArg Subtype.val (congrArg Prod.fst h)
        have h2 := congrArg (fun g : (A ⧸ B) →ₗ[ℤ] N => g.comp B.mkQ) (congrArg Prod.snd h)
        simp only [J, Submodule.liftQ_mkQ] at h2
        rw [h1] at h2
        exact sub_left_injective h2
      have hfinJ : Finite (A →ₗ[ℤ] N) := Finite.of_injective J hJ
      refine ⟨hfinJ, ?_⟩
      calc Nat.card (A →ₗ[ℤ] N)
          ≤ Nat.card ({t : N // p • t = 0} × ((A ⧸ B) →ₗ[ℤ] N)) :=
            Nat.card_le_card_of_injective J hJ
        _ = Nat.card {t : N // p • t = 0} * Nat.card ((A ⧸ B) →ₗ[ℤ] N) := Nat.card_prod _ _
        _ ≤ p * Nat.card (A ⧸ B) := Nat.mul_le_mul hle hleQ
        _ = Nat.card A := hAB.symm

open QuadraticMap

/-- For a quadratic form `Q` on a finite abelian group `G` whose polar form identifies `G` with
its homomorphisms to `N`, and a subgroup `K`: `|K| |K^⊥| = |G|`. -/
theorem card_mul_card_orthogonalBilin [Finite G] (Q : QuadraticMap ℤ G N)
    (hQ : Function.Bijective Q.polarBilin) (K : Submodule ℤ G) :
    Nat.card K * Nat.card (K.orthogonalBilin Q.polarBilin) = Nat.card G := by
  have : Finite (G ⧸ K) := Finite.of_surjective _ (Submodule.mkQ_surjective K)
  obtain ⟨hfinG, -⟩ := card_hom_le Q.polarBilin hQ _ G rfl fun a => card_nsmul_eq_zero'
  obtain ⟨hfinK, hleK⟩ := card_hom_le Q.polarBilin hQ _ K rfl fun a =>
    Subtype.ext (by rw [Submodule.coe_smul_of_tower, Submodule.coe_zero]; exact card_nsmul_eq_zero')
  obtain ⟨hfinQ, hleQ⟩ := card_hom_le Q.polarBilin hQ _ (G ⧸ K) rfl fun a => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective K a
    rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
  let r : (G →ₗ[ℤ] N) →+ (K →ₗ[ℤ] N) :=
    { toFun := fun f => f.comp K.subtype
      map_zero' := LinearMap.zero_comp _
      map_add' := fun f g => LinearMap.add_comp _ _ _ }
  have hker : Nat.card (K.orthogonalBilin Q.polarBilin) = Nat.card r.ker := by
    refine Nat.card_congr ((Equiv.ofBijective _ hQ).subtypeEquiv fun x => ?_)
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro hx
      refine LinearMap.ext fun n => ?_
      have h := hx n n.2
      rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply] at h
      exact h
    · intro hx n hn
      have h := LinearMap.congr_fun hx ⟨n, hn⟩
      rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]
      exact h
  have hker_le : Nat.card r.ker ≤ Nat.card (G ⧸ K) := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun f : r.ker => K.liftQ f.1 fun n hn => ?_) fun f g h => ?_) hleQ
    · have h := LinearMap.congr_fun (AddMonoidHom.mem_ker.mp f.2) ⟨n, hn⟩
      exact h
    · refine Subtype.ext (LinearMap.ext fun x => ?_)
      have h' := LinearMap.congr_fun h (Submodule.Quotient.mk x)
      exact h'
  have hrange : Nat.card r.range ≤ Nat.card K :=
    le_trans (Nat.card_le_card_of_injective (fun f : r.range => f.1) Subtype.val_injective) hleK
  have hhom : Nat.card (G →ₗ[ℤ] N) = Nat.card G := (Nat.card_congr (Equiv.ofBijective _ hQ)).symm
  have hsplit : Nat.card (G →ₗ[ℤ] N) = Nat.card r.range * Nat.card r.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup r.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange r).toEquiv]
  have hG : Nat.card G = Nat.card (G ⧸ K) * Nat.card K :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K.toAddSubgroup
  rw [hker]
  apply le_antisymm
  · rw [hG, mul_comm]
    exact Nat.mul_le_mul_right _ hker_le
  · rw [← hhom, hsplit]
    exact Nat.mul_le_mul_right _ hrange

/-- For a quadratic form on a finite abelian group whose polar form identifies the group with
its homomorphisms to `N`: `(K^⊥)^⊥ = K` for every subgroup `K`. -/
theorem orthogonalBilin_orthogonalBilin [Finite G] (Q : QuadraticMap ℤ G N)
    (hQ : Function.Bijective Q.polarBilin) (K : Submodule ℤ G) :
    (K.orthogonalBilin Q.polarBilin).orthogonalBilin Q.polarBilin = K := by
  have hrefl : Q.polarBilin.IsRefl := fun x y h => by
    rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]
    exact h
  have hle : K ≤ (K.orthogonalBilin Q.polarBilin).orthogonalBilin Q.polarBilin :=
    Submodule.le_orthogonalBilin_orthogonalBilin hrefl
  have h1 := card_mul_card_orthogonalBilin Q hQ K
  have h2 := card_mul_card_orthogonalBilin Q hQ (K.orthogonalBilin Q.polarBilin)
  have hpos : 0 < Nat.card (K.orthogonalBilin Q.polarBilin) := Nat.card_pos
  have hcard : Nat.card ((K.orthogonalBilin Q.polarBilin).orthogonalBilin Q.polarBilin) =
      Nat.card K := by
    rw [← h1, mul_comm (Nat.card K)] at h2
    exact Nat.eq_of_mul_eq_mul_left hpos h2
  exact (Submodule.toAddSubgroup_injective
    (AddSubgroup.eq_of_le_of_card_ge hle (le_of_eq hcard))).symm

/-- For a quadratic form `Q` on a finite abelian group whose polar form identifies the group
with its homomorphisms to `N`, and a subgroup `H`: a quadratic form on `H^⊥ / (H ∩ H^⊥)` with
the values of `Q` has again a polar form that identifies the quotient with its homomorphisms
to `N`. -/
theorem polarBilin_bijective_of_quotient [Finite G] (Q : QuadraticMap ℤ G N)
    (hQ : Function.Bijective Q.polarBilin) (H : Submodule ℤ G)
    (Q' : QuadraticMap ℤ (H.orthogonalBilin Q.polarBilin ⧸
      H.comap (H.orthogonalBilin Q.polarBilin).subtype) N)
    (hQ' : ∀ x : H.orthogonalBilin Q.polarBilin, Q' (Submodule.Quotient.mk x) = Q x) :
    Function.Bijective Q'.polarBilin := by
  have : Finite (H.orthogonalBilin Q.polarBilin ⧸
      H.comap (H.orthogonalBilin Q.polarBilin).subtype) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  obtain ⟨hfin, hle⟩ := card_hom_le Q.polarBilin hQ _ (H.orthogonalBilin Q.polarBilin ⧸
      H.comap (H.orthogonalBilin Q.polarBilin).subtype) rfl fun a => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ a
    rw [← map_nsmul]
    have hy : Nat.card G • y = 0 := Subtype.ext (by
      rw [Submodule.coe_smul_of_tower, Submodule.coe_zero]; exact card_nsmul_eq_zero')
    rw [hy, map_zero]
  have hpolar : ∀ x y : H.orthogonalBilin Q.polarBilin,
      Q'.polarBilin (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = Q.polarBilin x y := by
    intro x y
    rw [polarBilin_apply_apply, polarBilin_apply_apply, polar, polar,
      ← Submodule.Quotient.mk_add, hQ', hQ', hQ', Submodule.coe_add]
  have hinj : Function.Injective Q'.polarBilin := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ p
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hx : (x : G) ∈ (H.orthogonalBilin Q.polarBilin).orthogonalBilin Q.polarBilin :=
      fun y hy => by
        have h := LinearMap.congr_fun hp (Submodule.Quotient.mk ⟨y, hy⟩)
        rw [Submodule.mkQ_apply, hpolar, LinearMap.zero_apply] at h
        rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]
        exact h
    rw [orthogonalBilin_orthogonalBilin Q hQ] at hx
    exact hx
  exact hinj.bijective_of_nat_card_le hle

end MetricGroupLemmas
