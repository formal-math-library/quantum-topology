import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# A class of degree one that composes bijectively

Let `J` be the left ideal of pairwise commuting elements, regular in every order, and `a`, `b`
elements commuting with them and regular modulo `J`. Right multiplication by `b` gives an
extension of `D/(J + D b)` by `D/(J + D a)` with middle term `D/(J + D a b)`. Into a module on
which `a b` acts bijectively the middle term has no extensions, so composition with the class of
the extension is bijective. For `a = x`, `b = ∂` and a module on which `x` is locally nilpotent,
`x ∂` is bijective: this is the step between the delta modules of a coordinate flag.

## Main results

* `SatakeTheory.bijective_smul_mul`: `x ∂` is bijective on an `x`-torsion module.
* `SatakeTheory.bijective_rightMul_ext`: a commuting element bijective on `L` is bijective on
  extensions of a quotient by a regular family into `L`.
* `SatakeTheory.exists_class_bijective`: the class.
-/

universe t u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

noncomputable section

namespace SatakeTheory

section Torsion

variable (k : Type t) [Field k] [CharZero k] {D : Type u} [Ring D] [Algebra k D] {L : Type u}
  [AddCommGroup L] [Module D L] {x d : D}

theorem mul_pow_succ_of_commutator (h : d * x = x * d + 1) :
    ∀ a : ℕ, d * x ^ (a + 1) = x ^ (a + 1) * d + (a + 1 : ℕ) * x ^ a := by
  intro a
  induction a with
  | zero => simp [h]
  | succ a ih =>
    rw [pow_succ x (a + 1), ← mul_assoc, ih, add_mul, mul_assoc, h, mul_add, ← mul_assoc, mul_one,
      mul_assoc _ (x ^ a) x, ← pow_succ x (a + 1), add_assoc, Nat.cast_succ (a + 1), add_mul,
      one_mul,
      add_comm (x ^ (a + 1)), ← pow_succ x a]

include k in
/-- Natural numbers other than zero act invertibly. -/
theorem eq_zero_of_natCast_smul {a : ℕ} (ha : a ≠ 0) {ℓ : L} (h : (a : D) • ℓ = 0) : ℓ = 0 := by
  have hone : algebraMap k D (a : k)⁻¹ * (a : D) = 1 := by
    rw [← map_natCast (algebraMap k D), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 ha), map_one]
  rw [← one_smul D ℓ, ← hone, mul_smul, h, smul_zero]

include k in
/-- `x ∂` is bijective on a module on which `x` is locally nilpotent. -/
theorem bijective_smul_mul (h : d * x = x * d + 1) (hnil : ∀ ℓ : L, ∃ a : ℕ, x ^ a • ℓ = 0) :
    Function.Bijective fun ℓ : L => (x * d) • ℓ := by
  have key : ∀ (a : ℕ) (ℓ : L), x ^ (a + 1) • ℓ = 0 →
      x ^ a • ((x * d) • ℓ + ((a + 1 : ℕ) : D) • ℓ) = 0 := fun a ℓ hℓ => by
    have h0 : (d * x ^ (a + 1)) • ℓ = 0 := by rw [mul_smul, hℓ, smul_zero]
    rw [mul_pow_succ_of_commutator h, add_smul] at h0
    rw [smul_add, smul_smul, smul_smul, ← mul_assoc, ← pow_succ,
      ((Nat.cast_commute (a + 1) (x ^ a)).eq).symm]
    exact h0
  refine ⟨fun ℓ ℓ' he => sub_eq_zero.1 ?_, fun ℓ => ?_⟩
  · obtain ⟨a, ha⟩ := hnil (ℓ - ℓ')
    have h0 : (x * d) • (ℓ - ℓ') = 0 := by rw [smul_sub, sub_eq_zero]; exact he
    revert ha h0
    generalize ℓ - ℓ' = m
    induction a with
    | zero => exact fun ha _ => by simpa using ha
    | succ a ih =>
      intro ha h0
      have h1 := key a m ha
      rw [h0, zero_add, smul_smul, ← (Nat.cast_commute (a + 1) (x ^ a)).eq, mul_smul] at h1
      exact ih (eq_zero_of_natCast_smul k (Nat.succ_ne_zero a) h1) h0
  · obtain ⟨a, ha⟩ := hnil ℓ
    induction a generalizing ℓ with
    | zero => exact ⟨0, by simpa using (show ℓ = 0 by simpa using ha).symm⟩
    | succ a ih =>
      obtain ⟨m, hm⟩ := ih _ (key a ℓ ha)
      dsimp only at hm
      refine ⟨algebraMap k D ((a + 1 : ℕ) : k)⁻¹ • (m - ℓ), ?_⟩
      have hone : algebraMap k D ((a + 1 : ℕ) : k)⁻¹ * ((a + 1 : ℕ) : D) = 1 := by
        rw [← map_natCast (algebraMap k D), ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero a)), map_one]
      change (x * d) • _ = ℓ
      rw [smul_smul, ← Algebra.commutes, mul_smul, smul_sub, hm, add_sub_cancel_left, smul_smul,
        hone, one_smul]

end Torsion

variable {D : Type u} [Ring D] [HasExt.{u} (ModuleCat.{u} D)]

/-- The quotient by a left ideal. -/
abbrev idealQuotient (J : Submodule D D) : ModuleCat.{u} D :=
  ModuleCat.of D (D ⧸ J)

/-- Right multiplication by an element between quotients by left ideals. -/
def rightMulQuotient (J J' : Submodule D D) (a : D) (h : ∀ P ∈ J, P * a ∈ J') :
    idealQuotient J ⟶ idealQuotient J' :=
  ModuleCat.ofHom (Submodule.mapQ J J' (LinearMap.toSpanSingleton D D a) h)

omit [HasExt.{u} (ModuleCat.{u} D)] in
/-- Right multiplication into the quotient by a larger ideal is a short exact sequence. -/
theorem shortExact_rightMul (J₁ J₂ J₃ : Submodule D D) (a : D) (h : ∀ P ∈ J₁, P * a ∈ J₂)
    (hle : J₂ ≤ J₃) (hmem : ∀ P, P ∈ J₃ ↔ ∃ Q, P - Q * a ∈ J₂)
    (hinj : ∀ P, P * a ∈ J₂ → P ∈ J₁) :
    ∃ w, (ShortComplex.mk (rightMulQuotient J₁ J₂ a h)
      (ModuleCat.ofHom (Submodule.mapQ J₂ J₃ LinearMap.id hle) :
        idealQuotient J₂ ⟶ idealQuotient J₃)
      w).ShortExact := by
  refine ⟨ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun P => ?_)), ?_⟩
  · exact (Submodule.Quotient.mk_eq_zero _).2 ((hmem _).2 ⟨P, by simp⟩)
  refine { exact := (ShortComplex.moduleCat_exact_iff _).2 fun y hy => ?_
           mono_f := (ModuleCat.mono_iff_injective _).2 ?_
           epi_g := (ModuleCat.epi_iff_surjective _).2 ?_ }
  · obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨Q, hQ⟩ := (hmem P).1 ((Submodule.Quotient.mk_eq_zero _).1 hy)
    exact ⟨Submodule.Quotient.mk Q, ((Submodule.Quotient.eq _).2 hQ).symm⟩
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).2 (hinj P ((Submodule.Quotient.mk_eq_zero _).1 hy))
  · intro y
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk P, rfl⟩

omit [HasExt.{u} (ModuleCat.{u} D)] in
/-- Right multiplication commutes with the projection to a larger quotient. -/
theorem rightMulQuotient_comp_mapQ {J J' : Submodule D D} (hle : J ≤ J') (a : D)
    (h : ∀ P ∈ J, P * a ∈ J) (h' : ∀ P ∈ J', P * a ∈ J') :
    rightMulQuotient J J a h ≫ ModuleCat.ofHom (Submodule.mapQ J J' LinearMap.id hle) =
      ModuleCat.ofHom (Submodule.mapQ J J' LinearMap.id hle) ≫ rightMulQuotient J' J' a h' :=
  ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

omit [HasExt.{u} (ModuleCat.{u} D)] in
/-- An element adjoined to a left ideal. -/
theorem mem_sup_span_singleton (J : Submodule D D) (a P : D) :
    P ∈ J ⊔ Submodule.span D {a} ↔ ∃ Q, P - Q * a ∈ J := by
  rw [sup_comm, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨Q, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨Q, by simpa using hz⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨Q * a, Submodule.mem_span_singleton.2 ⟨Q, rfl⟩, _, hQ, by abel⟩

omit [HasExt.{u} (ModuleCat.{u} D)] in
/-- Elements commuting with generators keep their left ideal on the right. -/
theorem mul_mem_span_of_commute {G : Set D} {a : D} (hc : ∀ g ∈ G, Commute g a) {P : D}
    (hP : P ∈ Submodule.span D G) : P * a ∈ Submodule.span D G := by
  induction hP using Submodule.span_induction with
  | mem g hg =>
    rw [(hc g hg).eq]
    exact Submodule.smul_mem _ a (Submodule.subset_span hg)
  | zero => simp
  | add P Q _ _ hP hQ => simpa [add_mul] using add_mem hP hQ
  | smul r P _ hP => simpa [mul_assoc] using Submodule.smul_mem _ r hP

/-- Bijectivity on extensions passes to a cokernel. -/
theorem bijective_comp_of_shortExact {S : ShortComplex (ModuleCat.{u} D)} (hS : S.ShortExact)
    (g : S ⟶ S) (L : ModuleCat.{u} D)
    (h₁ : ∀ j, Function.Bijective fun α : Ext S.X₁ L j => (Ext.mk₀ g.τ₁).comp α (zero_add j))
    (h₂ : ∀ j, Function.Bijective fun α : Ext S.X₂ L j => (Ext.mk₀ g.τ₂).comp α (zero_add j))
    (j : ℕ) : Function.Bijective fun α : Ext S.X₃ L j => (Ext.mk₀ g.τ₃).comp α (zero_add j) := by
  have e₁₂ : ∀ {i} (β : Ext S.X₂ L i), (Ext.mk₀ g.τ₁).comp ((Ext.mk₀ S.f).comp β (zero_add i))
      (zero_add i) = (Ext.mk₀ S.f).comp ((Ext.mk₀ g.τ₂).comp β (zero_add i)) (zero_add i) :=
    fun β => by simp [g.comm₁₂]
  have e₂₃ : ∀ {i} (β : Ext S.X₃ L i), (Ext.mk₀ g.τ₂).comp ((Ext.mk₀ S.g).comp β (zero_add i))
      (zero_add i) = (Ext.mk₀ S.g).comp ((Ext.mk₀ g.τ₃).comp β (zero_add i)) (zero_add i) :=
    fun β => by simp [g.comm₂₃]
  have eδ : ∀ {i} (α : Ext S.X₁ L i), (Ext.mk₀ g.τ₃).comp
      (hS.extClass.comp α (add_comm 1 i)) (zero_add (i + 1)) =
        hS.extClass.comp ((Ext.mk₀ g.τ₁).comp α (zero_add i)) (add_comm 1 i) := fun {i} α =>
    (Ext.comp_assoc (Ext.mk₀ g.τ₃) hS.extClass α (zero_add 1) (add_comm 1 i) (by omega)).symm.trans
      ((congrArg (fun z => Ext.comp z α (add_comm 1 i)) (hS.extClass_naturality hS g).symm).trans
        (Ext.comp_assoc_of_second_deg_zero _ _ _ _))
  refine ⟨fun γ γ' he => sub_eq_zero.1 ?_, fun γ => ?_⟩
  · have h0 : (Ext.mk₀ g.τ₃).comp (γ - γ') (zero_add j) = 0 := by
      simpa [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, add_neg_eq_zero] using he
    revert h0
    generalize γ - γ' = z
    intro h0
    have hq : (Ext.mk₀ S.g).comp z (zero_add j) = 0 := (h₂ j).1 (by
      dsimp only
      rw [e₂₃, h0, Ext.comp_zero, Ext.comp_zero])
    cases j with
    | zero =>
      have := hS.epi_g
      exact Ext.precomp_mk₀_injective_of_epi L S.g
        (hq.trans (Ext.comp_zero _ _ _ _ (zero_add 0)).symm)
    | succ i =>
      obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ hS L z hq (add_comm 1 i)
      obtain ⟨α, hα⟩ := Ext.contravariant_sequence_exact₁ hS L _ (add_comm 1 i)
        ((eδ β).symm.trans h0)
      obtain ⟨α, rfl⟩ := (h₂ i).2 α
      dsimp only at hα
      rw [← e₁₂] at hα
      rw [← (h₁ i).1 hα]
      exact hS.extClass_comp_assoc _
  · obtain ⟨α, hα⟩ := (h₂ j).2 ((Ext.mk₀ S.g).comp γ (zero_add j))
    have hf : (Ext.mk₀ S.f).comp α (zero_add j) = 0 := (h₁ j).1 (by
      dsimp only at hα ⊢
      rw [e₁₂, hα, Ext.mk₀_comp_mk₀_assoc, S.zero, Ext.mk₀_zero, Ext.zero_comp, Ext.comp_zero])
    obtain ⟨γ', rfl⟩ := Ext.contravariant_sequence_exact₂ hS L α hf
    dsimp only at hα
    rw [e₂₃] at hα
    have hd : (Ext.mk₀ S.g).comp (γ - (Ext.mk₀ g.τ₃).comp γ' (zero_add j)) (zero_add j) = 0 := by
      rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hα, add_neg_cancel]
    cases j with
    | zero =>
      have := hS.epi_g
      refine ⟨γ', (sub_eq_zero.1 (Ext.precomp_mk₀_injective_of_epi L S.g
        (hd.trans (Ext.comp_zero _ _ _ _ (zero_add 0)).symm))).symm⟩
    | succ i =>
      obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hS L _ hd (add_comm 1 i)
      obtain ⟨β, rfl⟩ := (h₁ i).2 β
      dsimp only at hβ
      refine ⟨γ' + hS.extClass.comp β (add_comm 1 i), ?_⟩
      dsimp only
      rw [Ext.comp_add, eδ, hβ, add_sub_cancel]

variable {ι : Type*} (w : ι → D) (L : ModuleCat.{u} D)

/-- An element commuting with a regular family and bijective on `L` is bijective on the extensions
of the quotient into `L`. -/
theorem bijective_rightMul_ext (s : Finset ι) (hw : ∀ i ∈ s, ∀ l ∈ s, Commute (w i) (w l))
    (hreg : ∀ G ⊆ s, ∀ l ∈ s, l ∉ G → ∀ P, P * w l ∈ Submodule.span D (w '' ↑G) →
      P ∈ Submodule.span D (w '' ↑G))
    {P : D} (hP : ∀ l ∈ s, Commute (w l) P) (hL : Function.Bijective fun ℓ : L => P • ℓ)
    (h : ∀ Q ∈ Submodule.span D (w '' ↑s), Q * P ∈ Submodule.span D (w '' ↑s)) (j : ℕ) :
    Function.Bijective fun α : Ext (idealQuotient (Submodule.span D (w '' ↑s))) L j =>
      (Ext.mk₀ (rightMulQuotient _ _ P h)).comp α (zero_add j) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    have hbot : Submodule.span D (w '' ↑(∅ : Finset ι)) = ⊥ := by simp
    have : Projective (idealQuotient (Submodule.span D (w '' ↑(∅ : Finset ι)))) :=
      Projective.of_iso ((Submodule.quotEquivOfEqBot _ hbot).symm.toModuleIso)
        ((IsProjective.iff_projective _).1 (inferInstanceAs (Module.Projective D D)))
    cases j with
    | succ j => exact ⟨fun α β _ => (Ext.eq_zero_of_projective α).trans
        (Ext.eq_zero_of_projective β).symm, fun α => ⟨0, by simp [Ext.eq_zero_of_projective α]⟩⟩
    | zero =>
      let ev := fun f : idealQuotient (Submodule.span D (w '' ↑(∅ : Finset ι))) ⟶ L =>
        f.hom (Submodule.Quotient.mk 1)
      have hev : Function.Bijective ev := by
        refine ⟨fun f f' he => ModuleCat.hom_ext (Submodule.linearMap_qext _
          (LinearMap.ext_ring he)), fun ℓ => ⟨ModuleCat.ofHom (Submodule.liftQ _
            (LinearMap.toSpanSingleton D L ℓ) (by rw [hbot]; exact bot_le)), ?_⟩⟩
        simp [ev]
      let E := (Equiv.ofBijective _ (Ext.mk₀_bijective
        (idealQuotient (Submodule.span D (w '' ↑(∅ : Finset ι)))) L)).symm.trans
          (Equiv.ofBijective _ hev)
      have hcomm : ∀ α, E ((Ext.mk₀ (rightMulQuotient _ _ P h)).comp α (zero_add 0)) = P • E α := by
        intro α
        obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 α
        simp only [E, Equiv.trans_apply, Ext.mk₀_comp_mk₀, Equiv.ofBijective_symm_apply_apply,
          Equiv.ofBijective_apply, ev]
        change f.hom (Submodule.Quotient.mk (1 * P)) = P • f.hom (Submodule.Quotient.mk 1)
        rw [one_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      exact (E.comp_bijective _).1 (by
        convert hL.comp E.bijective using 1
        funext α
        exact hcomm α)
  | insert l s hls ih =>
    have hs : ∀ Q ∈ Submodule.span D (w '' ↑s), Q * P ∈ Submodule.span D (w '' ↑s) := fun Q hQ =>
      mul_mem_span_of_commute (by
        rintro _ ⟨i, hi, rfl⟩; exact hP i (Finset.mem_insert_of_mem hi)) hQ
    have hl : ∀ Q ∈ Submodule.span D (w '' ↑s), Q * w l ∈ Submodule.span D (w '' ↑s) :=
      fun Q hQ => mul_mem_span_of_commute (by
        rintro _ ⟨i, hi, rfl⟩
        exact hw i (Finset.mem_insert_of_mem hi) l (Finset.mem_insert_self l s)) hQ
    have hmem : ∀ Q, Q ∈ Submodule.span D (w '' ↑(insert l s)) ↔
        ∃ R, Q - R * w l ∈ Submodule.span D (w '' ↑s) := fun Q => by
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      exact mem_sup_span_singleton _ _ Q
    obtain ⟨_, hS⟩ := shortExact_rightMul _ _ _ (w l) hl
      (Submodule.span_mono (Set.image_mono (Finset.subset_insert l s))) hmem
      (hreg s (Finset.subset_insert l s) l (Finset.mem_insert_self l s) hls)
    have ih' := ih (fun i hi i' hi' => hw i (Finset.mem_insert_of_mem hi) i'
        (Finset.mem_insert_of_mem hi'))
      (fun G hG i hi => hreg G (hG.trans (Finset.subset_insert l s)) i
        (Finset.mem_insert_of_mem hi))
      (fun i hi => hP i (Finset.mem_insert_of_mem hi)) hs
    exact bijective_comp_of_shortExact hS
      { τ₁ := rightMulQuotient _ _ P hs
        τ₂ := rightMulQuotient _ _ P hs
        τ₃ := rightMulQuotient _ _ P h
        comm₁₂ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun Q =>
          congrArg Submodule.Quotient.mk (by
            simp [mul_assoc, (hP l (Finset.mem_insert_self l s)).eq])))
        comm₂₃ := rightMulQuotient_comp_mapQ _ P hs h }
      L ih' ih' j

/-- **The class.** For `a`, `b` commuting with a regular family and regular modulo it, a class from
the quotient by the family and `b` to that by the family and `a` composes bijectively into every
module on which `a b` is bijective. -/
theorem exists_class_bijective (s : Finset ι) (hw : ∀ i ∈ s, ∀ l ∈ s, Commute (w i) (w l))
    (hreg : ∀ G ⊆ s, ∀ l ∈ s, l ∉ G → ∀ P, P * w l ∈ Submodule.span D (w '' ↑G) →
      P ∈ Submodule.span D (w '' ↑G))
    (a b : D) (ha : ∀ l ∈ s, Commute (w l) a) (hb : ∀ l ∈ s, Commute (w l) b)
    (ha' : ∀ P, P * a ∈ Submodule.span D (w '' ↑s) → P ∈ Submodule.span D (w '' ↑s))
    (hb' : ∀ P, P * b ∈ Submodule.span D (w '' ↑s) → P ∈ Submodule.span D (w '' ↑s)) :
    ∃ ε : Ext (idealQuotient (Submodule.span D (w '' ↑s) ⊔ Submodule.span D {b}))
        (idealQuotient (Submodule.span D (w '' ↑s) ⊔ Submodule.span D {a})) 1,
      ∀ L : ModuleCat.{u} D, (Function.Bijective fun ℓ : L => (a * b) • ℓ) →
        ∀ q r (h : 1 + q = r), Function.Bijective fun α : Ext (idealQuotient
          (Submodule.span D (w '' ↑s) ⊔ Submodule.span D {a})) L q => ε.comp α h := by
  classical
  let J := Submodule.span D (w '' ↑s)
  have hcomm : ∀ {c : D}, (∀ l ∈ s, Commute (w l) c) → ∀ Q ∈ J, Q * c ∈ J := fun hc Q hQ =>
    mul_mem_span_of_commute (by rintro _ ⟨i, hi, rfl⟩; exact hc i hi) hQ
  have h1 : ∀ Q ∈ J ⊔ Submodule.span D {a}, Q * b ∈ J ⊔ Submodule.span D {a * b} := fun Q hQ => by
    obtain ⟨R, hR⟩ := (mem_sup_span_singleton J a Q).1 hQ
    exact (mem_sup_span_singleton J (a * b) _).2 ⟨R, by
      simpa [sub_mul, mul_assoc] using hcomm hb _ hR⟩
  have hle : J ⊔ Submodule.span D {a * b} ≤ J ⊔ Submodule.span D {b} :=
    sup_le_sup_left (Submodule.span_le.2 (Set.singleton_subset_iff.2
      (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton b))))) J
  obtain ⟨_, hS⟩ := shortExact_rightMul _ _ _ b h1 hle (fun P => by
      refine ⟨fun hP => ?_, fun ⟨Q, hQ⟩ => ?_⟩
      · obtain ⟨Q, hQ⟩ := (mem_sup_span_singleton J b P).1 hP
        exact ⟨Q, Submodule.mem_sup_left hQ⟩
      · obtain ⟨R, hR⟩ := (mem_sup_span_singleton J (a * b) _).1 hQ
        exact (mem_sup_span_singleton J b P).2 ⟨Q + R * a, by
          simpa [add_mul, mul_assoc, sub_sub] using hR⟩) (fun P hP => by
      obtain ⟨R, hR⟩ := (mem_sup_span_singleton J (a * b) _).1 hP
      exact (mem_sup_span_singleton J a P).2 ⟨R, hb' _ (by simpa [sub_mul, mul_assoc] using hR)⟩)
  refine ⟨hS.extClass, fun L hL => ?_⟩
  have hab : ∀ l ∈ s, Commute (w l) (a * b) := fun l hl => (ha l hl).mul_right (hb l hl)
  obtain ⟨hT0, hT⟩ := shortExact_rightMul J J _ (a * b) (hcomm hab) le_sup_left
    (fun P => mem_sup_span_singleton J (a * b) P)
    (fun P hP => ha' P (hb' _ (by rwa [mul_assoc])))
  have hbij := fun j => bijective_rightMul_ext w L s hw hreg hab hL (hcomm hab) j
  have hzero : ∀ j, Subsingleton (Ext (idealQuotient (J ⊔ Submodule.span D {a * b})) L j) :=
    fun j =>
    subsingleton_of_forall_eq 0 fun z => by
      have hq : (Ext.mk₀ (ModuleCat.ofHom (Submodule.mapQ J (J ⊔ Submodule.span D {a * b})
          LinearMap.id le_sup_left))).comp z (zero_add j) = 0 := (hbij j).1 (by
        dsimp only
        rw [Ext.comp_zero]
        exact (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ((congrArg (fun f => Ext.comp (Ext.mk₀ f) z
          (zero_add j)) hT0).trans
            (by rw [Ext.mk₀_zero, Ext.zero_comp])))
      cases j with
      | zero =>
        have := hT.epi_g
        exact Ext.precomp_mk₀_injective_of_epi L _
          (hq.trans (Ext.comp_zero _ _ _ _ (zero_add 0)).symm)
      | succ i =>
        obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ hT L z hq (add_comm 1 i)
        obtain ⟨β, rfl⟩ := (hbij i).2 β
        exact hT.extClass_comp_assoc _
  intro q r hr
  obtain rfl : r = q + 1 := by omega
  refine ⟨fun α β he => sub_eq_zero.1 ?_, fun γ => ?_⟩
  · have h0 : hS.extClass.comp (α - β) hr = 0 := by
      simpa [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, add_neg_eq_zero] using he
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS L _ hr h0
    have := hzero q
    rw [← hy, Subsingleton.elim y 0, Ext.comp_zero]
  · have := hzero (q + 1)
    exact Ext.contravariant_sequence_exact₃ hS L γ (Subsingleton.elim _ _) hr

end SatakeTheory

end
