/-
From isomorphisms in low-degree homology of extendable finite quotients to bijections on
homomorphisms into finite solvable groups.
-/
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index

/-!
# Inclusions that are isomorphisms on prosolvable completions

For a homomorphism `f : A → B` and a normal subgroup `L` of `B` with preimage `K`, the two
conditions `f(A) ⁅L, L⁆ = B` and `f⁻¹ ⁅L, L⁆ = ⁅K, K⁆` say that `f` gives an isomorphism from
`A / ⁅K, K⁆` to `B / ⁅L, L⁆`; by Shapiro's lemma this is the same as isomorphisms in degrees `0`
and `1` of homology with coefficients in the group ring of `B / L`.

Let two homomorphisms `p m : A → B` satisfy them at the kernel of every homomorphism of `B` to a
finite group in which `p` and `m` become conjugate, that is, which extends to the HNN extension.
Then they satisfy them at the kernel of every homomorphism to a finite solvable group, and
composition with either is a bijection on such homomorphisms (Friedl–Vidussi, Proposition 1.7).
The induction is on the derived length; a homomorphism is made extendable by replacing it with
all homomorphisms into its target at once.

* `MonoidHom.bijective_comp_of_quotient`: the step through an abelian normal subgroup.
* `MonoidHom.comap_commutator_le_of_le`: passage to a larger normal subgroup.
* `TwistedAlexanderB.bijective_comp_of_isSolvable`: the bijections.
* `TwistedAlexanderB.sup_commutator_eq_top_of_isSolvable`: the conditions at solvable kernels.
* `TwistedAlexanderB.conditions_restrict_ker`: the hypothesis passes to covers.
* `TwistedAlexanderB.exists_extendable_ker_le_of_bijective`,
  `exists_extendable_ker_le_of_restrict`: extendable homomorphisms with small kernels.
-/

universe u v

namespace MonoidHom

variable {A B : Type*} [Group A] [Group B] (f : A →* B)

/-- Two homomorphisms that send a subgroup `L` to commutative subgroups and agree after `f` agree,
when the image of `f` and `⁅L, L⁆` generate. -/
theorem eq_of_comp_eq_of_sup_commutator {G : Type*} [Group G] {L : Subgroup B}
    (htop : f.range ⊔ ⁅L, L⁆ = ⊤) {β₁ β₂ : B →* G} (h : β₁.comp f = β₂.comp f)
    (h₁ : ⁅L, L⁆ ≤ β₁.ker) (h₂ : ⁅L, L⁆ ≤ β₂.ker) : β₁ = β₂ := by
  have hle : f.range ⊔ ⁅L, L⁆ ≤ β₁.eqLocus β₂ := by
    refine sup_le ?_ fun x hx => ?_
    · rintro _ ⟨a, rfl⟩
      exact DFunLike.congr_fun h a
    · exact (MonoidHom.mem_ker.1 (h₁ hx)).trans (MonoidHom.mem_ker.1 (h₂ hx)).symm
  ext b
  exact hle (htop ▸ Subgroup.mem_top b)

/-- A homomorphism that is killed on `⁅f⁻¹ L, f⁻¹ L⁆` factors through `f`, when the image of `f`
and `⁅L, L⁆` generate and the preimage of `⁅L, L⁆` is no larger; the factor kills `⁅L, L⁆`. -/
theorem exists_comp_eq_of_sup_commutator {G : Type*} [Group G] {L : Subgroup B} [L.Normal]
    (htop : f.range ⊔ ⁅L, L⁆ = ⊤) (hker : ⁅L, L⁆.comap f ≤ ⁅L.comap f, L.comap f⁆)
    (α : A →* G) (hα : ⁅L.comap f, L.comap f⁆ ≤ α.ker) :
    ∃ β : B →* G, β.comp f = α ∧ ⁅L, L⁆ ≤ β.ker := by
  let q : A →* B ⧸ ⁅L, L⁆ := (QuotientGroup.mk' _).comp f
  have hsurj : Function.Surjective q := by
    rw [← MonoidHom.range_eq_top]
    have h : f.range.map (QuotientGroup.mk' ⁅L, L⁆) = ⊤ := by
      have h1 := congrArg (Subgroup.map (QuotientGroup.mk' ⁅L, L⁆)) htop
      rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h1
    rwa [MonoidHom.range_comp]
  have hq : q.ker ≤ α.ker := by
    intro a ha
    exact hα (hker ((QuotientGroup.eq_one_iff (f a)).1 ha))
  refine ⟨(q.liftOfSurjective hsurj ⟨α, hq⟩).comp (QuotientGroup.mk' _), ?_, fun x hx => ?_⟩
  swap
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      show QuotientGroup.mk' ⁅L, L⁆ x = 1 from (QuotientGroup.eq_one_iff x).2 hx, map_one]
  ext a
  exact MonoidHom.liftOfRightInverse_comp_apply q (Function.surjInv hsurj)
    (Function.rightInverse_surjInv hsurj) ⟨α, hq⟩ a

private theorem commutator_le_ker_of_map_le {C G : Type*} [Group C] [Group G] {I : Subgroup G}
    (hI : ⁅I, I⁆ = ⊥) (γ : C →* G) (S : Subgroup C) (hS : S.map γ ≤ I) : ⁅S, S⁆ ≤ γ.ker := by
  rw [← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, eq_bot_iff, ← hI]
  exact Subgroup.commutator_mono hS hS

private theorem abelianization_of_eq_one_iff {C : Type*} [Group C] (S : Subgroup C) (x : S) :
    Abelianization.of x = 1 ↔ (x : C) ∈ ⁅S, S⁆ := by
  rw [← MonoidHom.mem_ker, Abelianization.ker_of, ← Subgroup.map_subtype_commutator, Subgroup.mem_map]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy⟩

/-- The step through an abelian normal subgroup: composition with `f` is a bijection on the
homomorphisms into `G` if it is one on those into `G ⧸ I` and `f` satisfies the two conditions at
their kernels. -/
theorem bijective_comp_of_quotient {G : Type*} [Group G] (I : Subgroup G) [I.Normal]
    (hI : ⁅I, I⁆ = ⊥) (hbij : Function.Bijective fun β : B →* G ⧸ I => β.comp f)
    (hcond : ∀ β : B →* G ⧸ I, f.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
      ⁅β.ker, β.ker⁆.comap f ≤ ⁅β.ker.comap f, β.ker.comap f⁆) :
    Function.Bijective fun β : B →* G => β.comp f := by
  constructor
  · intro β₁ β₂ h
    have h' : (QuotientGroup.mk' I).comp β₁ = (QuotientGroup.mk' I).comp β₂ :=
      hbij.1 (MonoidHom.ext fun a => congrArg (QuotientGroup.mk' I) (DFunLike.congr_fun h a))
    refine eq_of_comp_eq_of_sup_commutator f (hcond ((QuotientGroup.mk' I).comp β₁)).1 h
      (commutator_le_ker_of_map_le hI _ _ ?_) (commutator_le_ker_of_map_le hI _ _ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact (QuotientGroup.eq_one_iff _).1 hx
    · rintro _ ⟨x, hx, rfl⟩
      rw [h'] at hx
      exact (QuotientGroup.eq_one_iff _).1 hx
  · intro α
    obtain ⟨β', hβ'⟩ := hbij.2 ((QuotientGroup.mk' I).comp α)
    refine (exists_comp_eq_of_sup_commutator f (hcond β').1 (hcond β').2 α
      (commutator_le_ker_of_map_le hI _ _ ?_)).imp fun _ h => h.1
    rintro _ ⟨a, ha, rfl⟩
    refine (QuotientGroup.eq_one_iff _).1 ?_
    exact (DFunLike.congr_fun hβ' a).symm.trans (MonoidHom.mem_ker.1 ha)

/-- The preimage condition passes from a normal subgroup `L'` to a larger subgroup `L`. -/
theorem comap_commutator_le_of_le {L' L : Subgroup B} [L'.Normal] (hle : L' ≤ L)
    (htop : f.range ⊔ ⁅L', L'⁆ = ⊤) (hker : ⁅L', L'⁆.comap f ≤ ⁅L'.comap f, L'.comap f⁆) :
    ⁅L, L⁆.comap f ≤ ⁅L.comap f, L.comap f⁆ := by
  have hN : ⁅L', L'⁆ ≤ L := ((Subgroup.commutator_le_self L').trans hle)
  have hmap : L.map (QuotientGroup.mk' ⁅L', L'⁆) =
      ((L.comap f).map f).map (QuotientGroup.mk' ⁅L', L'⁆) := by
    refine le_antisymm ?_ (Subgroup.map_mono (Subgroup.map_comap_le _ _))
    rintro _ ⟨l, hl, rfl⟩
    have hl' : l ∈ f.range ⊔ ⁅L', L'⁆ := htop ▸ Subgroup.mem_top l
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hl'
    obtain ⟨_, ⟨a, rfl⟩, c, hc, rfl⟩ := hl'
    refine ⟨f a, ⟨a, ?_, rfl⟩, ?_⟩
    · exact Subgroup.mem_comap.2 (by simpa using L.mul_mem hl (inv_mem (hN hc)))
    · rw [map_mul, show QuotientGroup.mk' ⁅L', L'⁆ c = 1 from (QuotientGroup.eq_one_iff c).2 hc,
        mul_one]
  intro a ha
  have ha' : QuotientGroup.mk' ⁅L', L'⁆ (f a) ∈
      ((⁅L.comap f, L.comap f⁆).map f).map (QuotientGroup.mk' ⁅L', L'⁆) := by
    rw [Subgroup.map_commutator, Subgroup.map_commutator, ← hmap, ← Subgroup.map_commutator]
    exact Subgroup.mem_map_of_mem _ ha
  obtain ⟨_, ⟨k, hk, rfl⟩, hka⟩ := ha'
  have hmem : k⁻¹ * a ∈ ⁅L', L'⁆.comap f := by
    rw [Subgroup.mem_comap, map_mul, map_inv]
    exact QuotientGroup.eq.1 hka
  have h := Subgroup.commutator_mono (Subgroup.comap_mono hle) (Subgroup.comap_mono hle) (hker hmem)
  simpa using mul_mem hk h

/-- The two conditions in terms of the abelianisations of `L` and of its preimage. -/
theorem sup_commutator_eq_top_and_comap_le_iff (L : Subgroup B) [L.Normal] :
    (f.range ⊔ ⁅L, L⁆ = ⊤ ∧ ⁅L, L⁆.comap f ≤ ⁅L.comap f, L.comap f⁆) ↔
      f.range ⊔ L = ⊤ ∧ Function.Bijective (Abelianization.map (f.subgroupComap L)) := by
  have hinj : Function.Injective (Abelianization.map (f.subgroupComap L)) ↔
      ⁅L, L⁆.comap f ≤ ⁅L.comap f, L.comap f⁆ := by
    rw [injective_iff_map_eq_one]
    constructor
    · intro h a ha
      have haL : a ∈ L.comap f := Subgroup.commutator_le_self L ha
      exact (abelianization_of_eq_one_iff _ ⟨a, haL⟩).1 (h _ ((Abelianization.map_of _ _).trans ((abelianization_of_eq_one_iff _ _).2 ha)))
    · intro h x
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      exact fun ha => (abelianization_of_eq_one_iff _ a).2 (h ((abelianization_of_eq_one_iff L _).1 ha))
  refine ⟨fun ⟨htop, hker⟩ => ?_, fun ⟨htop, hi, hs⟩ => ⟨?_, hinj.1 hi⟩⟩
  · refine ⟨top_le_iff.1 (htop ▸ sup_le_sup_left (Subgroup.commutator_le_self L) _),
      hinj.2 hker, fun y => ?_⟩
    obtain ⟨⟨l, hl⟩, rfl⟩ := QuotientGroup.mk_surjective y
    have hl' : l ∈ f.range ⊔ ⁅L, L⁆ := htop ▸ Subgroup.mem_top l
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hl'
    obtain ⟨_, ⟨a, rfl⟩, c, hc, hac⟩ := hl'
    have haL : f a ∈ L := by
      have h := L.mul_mem hl (inv_mem (Subgroup.commutator_le_self L hc))
      simpa [← hac] using h
    refine ⟨Abelianization.of ⟨a, haL⟩, ?_⟩
    rw [Abelianization.map_of]
    have heq : (⟨l, hl⟩ : L) = f.subgroupComap L ⟨a, haL⟩ * ⟨c, Subgroup.commutator_le_self L hc⟩ :=
      Subtype.ext hac.symm
    show Abelianization.of _ = Abelianization.of (⟨l, hl⟩ : L)
    rw [heq, map_mul, (abelianization_of_eq_one_iff L ⟨c, Subgroup.commutator_le_self L hc⟩).2 hc, mul_one]
  · rw [eq_top_iff, ← htop]
    refine sup_le le_sup_left fun l hl => ?_
    obtain ⟨x, hx⟩ := hs (Abelianization.of ⟨l, hl⟩)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    have h : Abelianization.of ((f.subgroupComap L a)⁻¹ * ⟨l, hl⟩) = 1 := by
      rw [map_mul, map_inv, ← hx]
      exact inv_mul_cancel _
    have h2 : (f a.1)⁻¹ * l ∈ ⁅L, L⁆ := (abelianization_of_eq_one_iff L _).1 h
    rw [← mul_inv_cancel_left (f a.1) l]
    exact Subgroup.mul_mem_sup ⟨a.1, rfl⟩ h2

end MonoidHom

namespace TwistedAlexanderB

/-- Homomorphisms from a finitely generated group to a finite group form a finite set. -/
theorem finite_monoidHom (B : Type*) [Group B] [Group.FG B] (G : Type*) [Group G] [Finite G] :
    Finite (B →* G) := by
  obtain ⟨S, hS⟩ := Group.fg_def.1 (inferInstance : Group.FG B)
  exact Finite.of_injective (fun (β : B →* G) (x : S) => β x) fun β₁ β₂ h =>
    MonoidHom.eq_of_eqOn_dense hS fun x hx => congrFun h ⟨x, hx⟩

variable {A B : Type u} [Group A] [Group B] [Group.FG B] (p m : A →* B)

/-- If composition with each of `p` and `m` is bijective on homomorphisms into the finite group
`G`, every homomorphism into `G` has a kernel above that of an extendable one: all of them
together form an extendable one, as the two bijections differ by a permutation. -/
theorem exists_extendable_ker_le_of_bijective {G : Type u} [Group G] [Finite G]
    (hp : Function.Bijective fun β : B →* G => β.comp p)
    (hm : Function.Bijective fun β : B →* G => β.comp m) (β : B →* G) :
    ∃ (H : Type u) (_ : Group H) (_ : Finite H) (ρ : B →* H) (g : H),
      (∀ a, g * ρ (p a) * g⁻¹ = ρ (m a)) ∧ ρ.ker ≤ β.ker := by
  have := finite_monoidHom B G
  let σ : (B →* G) ≃ (B →* G) := (Equiv.ofBijective _ hp).trans (Equiv.ofBijective _ hm).symm
  have hσ : ∀ (γ : B →* G) a, σ γ (m a) = γ (p a) := fun γ a =>
    DFunLike.congr_fun ((Equiv.ofBijective _ hm).apply_symm_apply (γ.comp p)) a
  let ρ : B →* Equiv.Perm ((B →* G) × G) :=
    { toFun := fun b =>
        { toFun := fun z => (z.1, z.1 b * z.2)
          invFun := fun z => (z.1, (z.1 b)⁻¹ * z.2)
          left_inv := fun z => by simp
          right_inv := fun z => by simp }
      map_one' := Equiv.ext fun z => by simp
      map_mul' := fun b c => Equiv.ext fun z => by simp [mul_assoc] }
  let g : Equiv.Perm ((B →* G) × G) := σ.prodCongr (Equiv.refl G)
  have hconj : ∀ a, g * ρ (p a) * g⁻¹ = ρ (m a) := fun a => Equiv.ext fun z => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    show (σ (σ.symm z.1), σ.symm z.1 (p a) * z.2) = (z.1, z.1 (m a) * z.2)
    rw [← hσ (σ.symm z.1) a, Equiv.apply_symm_apply]
  have hle : ρ.ker ≤ β.ker := fun b hb => by
    have h1 := congrArg Prod.snd (Equiv.congr_fun (MonoidHom.mem_ker.1 hb) (β, 1))
    simpa [ρ] using h1
  exact ⟨_, inferInstance, inferInstance, ρ, g, hconj, hle⟩

/-- If composition with each of `p` and `m` is bijective on homomorphisms into the finite group
`G`, the conditions for extendable homomorphisms give them for all homomorphisms into `G`. -/
private theorem conditions_of_bijective
    (h : ∀ (H : Type u) [Group H] [Finite H] (β : B →* H) (g : H),
      (∀ a, g * β (p a) * g⁻¹ = β (m a)) →
        (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
        (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆))
    {G : Type u} [Group G] [Finite G]
    (hp : Function.Bijective fun β : B →* G => β.comp p)
    (hm : Function.Bijective fun β : B →* G => β.comp m) (β : B →* G) :
    (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
      ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
    (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
      ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆) := by
  obtain ⟨H, _, _, ρ, g, hconj, hle⟩ := exists_extendable_ker_le_of_bijective p m hp hm β
  obtain ⟨⟨hp1, hp2⟩, hm1, hm2⟩ := h _ ρ g hconj
  have mono : ∀ f : A →* B, f.range ⊔ ⁅ρ.ker, ρ.ker⁆ = ⊤ → f.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ :=
    fun f hf => top_le_iff.1 (hf ▸ sup_le_sup_left (Subgroup.commutator_mono hle hle) _)
  exact ⟨⟨mono p hp1, p.comap_commutator_le_of_le hle hp1 hp2⟩,
    mono m hm1, m.comap_commutator_le_of_le hle hm1 hm2⟩

variable
    (h : ∀ (H : Type u) [Group H] [Finite H] (β : B →* H) (g : H),
      (∀ a, g * β (p a) * g⁻¹ = β (m a)) →
        (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
        (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆))

include h in
/-- **Friedl–Vidussi, Proposition 1.7, as a statement on groups.**  Composition with each of
`p m : A → B` is a bijection on homomorphisms into finite solvable groups if the two conditions
hold at the kernel of every homomorphism to a finite group in which `p` and `m` are conjugate. -/
theorem bijective_comp_of_isSolvable (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] :
    (Function.Bijective fun β : B →* G => β.comp p) ∧
      Function.Bijective fun β : B →* G => β.comp m := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  induction n generalizing G with
  | zero =>
    have : Subsingleton G := subsingleton_of_forall_eq 1 fun x =>
      Subgroup.mem_bot.1 (hn ▸ (derivedSeries_zero G).symm ▸ Subgroup.mem_top x)
    have : Subsingleton (B →* G) := ⟨fun β γ => MonoidHom.ext fun b => Subsingleton.elim _ _⟩
    constructor <;>
      exact ⟨fun β γ _ => Subsingleton.elim β γ,
        fun α => ⟨1, MonoidHom.ext fun a => Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    rw [derivedSeries_succ] at hn
    obtain ⟨hp, hm⟩ := ih (G ⧸ derivedSeries G n) (by
      rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (derivedSeries G n)),
        QuotientGroup.map_mk'_self])
    exact ⟨p.bijective_comp_of_quotient _ hn hp fun β => (conditions_of_bijective p m h hp hm β).1,
      m.bijective_comp_of_quotient _ hn hm fun β => (conditions_of_bijective p m h hp hm β).2⟩

include h in
/-- The two conditions hold at the kernel of every homomorphism to a finite solvable group. -/
theorem sup_commutator_eq_top_of_isSolvable {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]
    (β : B →* G) :
    (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
      ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
    (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
      ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆) :=
  conditions_of_bijective p m h (bijective_comp_of_isSolvable p m h G).1
    (bijective_comp_of_isSolvable p m h G).2 β

omit [Group.FG B] in
/-- The homomorphism of `B` induced from the kernel `B'` of a surjection `b₀` by the choice `s` of
representatives, as permutations of pairs of a coset and an element of the target. -/
private noncomputable def inducedPerm {R H : Type*} [Group R] [Group H] (b₀ : B →* R) (s : R → B)
    (hs : ∀ r, b₀ (s r) = r) (β : b₀.ker →* H) : B →* Equiv.Perm (R × H) :=
  let u : B → R → b₀.ker := fun b r => ⟨(s (b₀ b * r))⁻¹ * b * s r, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs, mul_assoc, inv_mul_cancel]⟩
  MonoidHom.toHomPerm
    { toFun := fun b z => (b₀ b * z.1, β (u b z.1) * z.2)
      map_one' := funext fun z => by
        have h : u 1 z.1 = 1 := Subtype.ext (by simp [u])
        simp [h]; rfl
      map_mul' := fun b c => funext fun z => by
        have h : u (b * c) z.1 = u b (b₀ c * z.1) * u c z.1 :=
          Subtype.ext (by simp [u, mul_assoc])
        show _ = ((_ : Function.End (R × H)) * _) z
        simp only [map_mul, h, mul_assoc]
        rfl }

omit [Group.FG B] in
private theorem inducedPerm_apply {R H : Type*} [Group R] [Group H] (b₀ : B →* R) (s : R → B)
    (hs : ∀ r, b₀ (s r) = r) (β : b₀.ker →* H) (b : B) (z : R × H) :
    inducedPerm b₀ s hs β b z = (b₀ b * z.1, β ⟨(s (b₀ b * z.1))⁻¹ * b * s z.1, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs, mul_assoc, inv_mul_cancel]⟩
        * z.2) := rfl

omit [Group.FG B] in
include h in
/-- An extendable homomorphism of the kernel of an extendable one has a kernel above that of an
extendable homomorphism of `B`, the one induced from it. -/
theorem exists_extendable_ker_le_of_restrict {Q : Type u} [Group Q] [Finite Q] (b₀ : B →* Q) (g₀ : Q)
    (h₀ : ∀ a, g₀ * b₀ (p a) * g₀⁻¹ = b₀ (m a)) (m' : b₀.ker.comap p →* b₀.ker)
    (hm' : ∀ a, (m' a : B) = m a) {H : Type u} [Group H] [Finite H] (β : b₀.ker →* H) (g : H)
    (hg : ∀ a, g * β (p.subgroupComap b₀.ker a) * g⁻¹ = β (m' a)) :
    ∃ (H' : Type u) (_ : Group H') (_ : Finite H') (ρ : B →* H') (g' : H'),
      (∀ a, g' * ρ (p a) * g'⁻¹ = ρ (m a)) ∧ ρ.ker ≤ b₀.ker ∧
        ρ.ker.subgroupOf b₀.ker ≤ β.ker := by
  obtain ⟨⟨hp0, -⟩, -, -⟩ := h Q b₀ g₀ h₀
  -- representatives of the cosets in `A`, and their images under `p` and `m`
  let R := b₀.range
  let b₁ : B →* R := b₀.rangeRestrict
  have hsurj : ∀ r : R, ∃ a, b₁ (p a) = r := by
    rintro ⟨_, b, rfl⟩
    have hb : b ∈ p.range ⊔ ⁅b₀.ker, b₀.ker⁆ := hp0 ▸ Subgroup.mem_top b
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hb
    obtain ⟨_, ⟨a, rfl⟩, c, hc, rfl⟩ := hb
    refine ⟨a, Subtype.ext ?_⟩
    show b₀ (p a) = b₀ (p a * c)
    rw [map_mul, MonoidHom.mem_ker.1 (Subgroup.commutator_le_self _ hc), mul_one]
  choose a ha using hsurj
  have hconj : ∀ x, (b₁ (m x) : Q) = g₀ * (b₁ (p x) : Q) * g₀⁻¹ := fun x => (h₀ x).symm
  let c : R → R := fun r => b₁ (m (a r))
  have hc : ∀ r : R, (c r : Q) = g₀ * (r : Q) * g₀⁻¹ := fun r => by
    simp only [c, hconj, ha]
  have hcinj : Function.Injective c := fun r r' hr => by
    have h := congrArg (Subtype.val : R → Q) hr
    rw [hc, hc, mul_left_inj, mul_right_inj] at h
    exact Subtype.ext h
  let e : R ≃ R := Equiv.ofBijective c (Finite.injective_iff_bijective.1 hcinj)
  let β₁ : b₁.ker →* H :=
    β.comp (Subgroup.inclusion (le_of_eq (MonoidHom.ker_rangeRestrict b₀)))
  let ρ : B →* Equiv.Perm (R × H) := inducedPerm b₁ (fun r => p (a r)) ha β₁
  let ρ' : B →* Equiv.Perm (R × H) :=
    inducedPerm b₁ (fun r => m (a (e.symm r))) (fun r => e.apply_symm_apply r) β₁
  -- the two sets of representatives differ by a translation in each fibre
  let d : R → b₁.ker := fun r => ⟨(m (a (e.symm r)))⁻¹ * p (a r), by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ha,
      show b₁ (m (a (e.symm r))) = r from e.apply_symm_apply r, inv_mul_cancel]⟩
  let T : Equiv.Perm (R × H) :=
    Equiv.prodShear (Equiv.refl R) fun r => Equiv.mulLeft (β₁ (d r))
  have hT : ∀ b, ρ' b * T = T * ρ b := fun b => Equiv.ext fun z => by
    simp only [Equiv.Perm.mul_apply, ρ, ρ', inducedPerm_apply, T, Equiv.prodShear_apply,
      Equiv.refl_apply, Equiv.coe_mulLeft]
    refine Prod.ext rfl ?_
    show β₁ _ * (β₁ _ * z.2) = β₁ _ * (β₁ _ * z.2)
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [d, mul_assoc])
  let P : Equiv.Perm (R × H) := e.prodCongr (Equiv.mulLeft g)
  have hP : ∀ x, P * ρ (p x) = ρ' (m x) * P := fun x => Equiv.ext fun z => by
    have h1 : e (b₁ (p x) * z.1) = b₁ (m x) * e z.1 := Subtype.ext (by
      show (c _ : Q) = (b₁ (m x) : Q) * (c z.1 : Q)
      rw [hc, hc, hconj, Subgroup.coe_mul]
      simp [mul_assoc])
    simp only [Equiv.Perm.mul_apply, ρ, ρ', inducedPerm_apply, P, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.coe_mulLeft]
    refine Prod.ext h1 ?_
    show g * (β₁ _ * z.2) = β₁ _ * (g * z.2)
    have hmem : (a (b₁ (p x) * z.1))⁻¹ * x * a z.1 ∈ b₀.ker.comap p := by
      rw [← MonoidHom.ker_rangeRestrict b₀]
      show b₁ (p _) = 1
      rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, ha, ha, mul_assoc, inv_mul_cancel]
    have h2 := hg ⟨_, hmem⟩
    rw [mul_inv_eq_iff_eq_mul] at h2
    refine (mul_assoc _ _ _).symm.trans ((congrArg (· * z.2)
      ((congrArg (g * ·) ?_).trans (h2.trans (congrArg (· * g) ?_)))).trans (mul_assoc _ _ _))
    · refine congrArg β (Subtype.ext ?_)
      show (p (a _))⁻¹ * p x * p (a z.1) = p ((a (b₁ (p x) * z.1))⁻¹ * x * a z.1)
      simp [mul_assoc]
    · refine congrArg β (Subtype.ext ?_)
      rw [hm']
      show _ = (m (a (e.symm (b₁ (m x) * e z.1))))⁻¹ * m x * m (a (e.symm (e z.1)))
      rw [← h1, e.symm_apply_apply, e.symm_apply_apply, map_mul, map_mul, map_inv]
  have hext : ∀ x, (T⁻¹ * P) * ρ (p x) * (T⁻¹ * P)⁻¹ = ρ (m x) := fun x => by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, hP, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * P) ?_
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hT, mul_inv_cancel_right]
  -- the kernel of the induced homomorphism lies in the kernel of `β`
  have hker₀ : ρ.ker ≤ b₀.ker := fun b hb => by
    have h1 : b₁ b * 1 = (1 : R) := congrArg Prod.fst
      (Equiv.congr_fun (MonoidHom.mem_ker.1 hb) ((1 : R), (1 : H)))
    rw [mul_one] at h1
    exact congrArg (Subtype.val : R → Q) h1
  have hker : ρ.ker.subgroupOf b₀.ker ≤ β.ker := fun b hb => by
    have h1 : b₁ (b : B) = 1 := Subtype.ext (MonoidHom.mem_ker.1 b.2)
    have h2 : β₁ _ * 1 = (1 : H) := congrArg Prod.snd
      (Equiv.congr_fun (MonoidHom.mem_ker.1 hb) ((1 : R), (1 : H)))
    rw [mul_one] at h2
    let q : b₀.ker := ⟨p (a 1), congrArg (Subtype.val : R → Q) (ha 1)⟩
    have h3 : β (q⁻¹ * b * q) = 1 := by
      refine Eq.trans (congrArg β (Subtype.ext ?_)) h2
      show (p (a 1))⁻¹ * b * p (a 1) = (p (a (b₁ b * 1)))⁻¹ * b * p (a 1)
      rw [h1, mul_one]
    rw [MonoidHom.mem_ker]
    rw [map_mul, map_mul, map_inv] at h3
    exact (conj_eq_one_iff (a := (β q)⁻¹)).1 (by rwa [inv_inv])
  exact ⟨_, inferInstance, inferInstance, ρ, T⁻¹ * P, hext, hker₀, hker⟩

omit [Group.FG B] in
include h in
/-- **Passage to covers.**  Let `b₀` be a homomorphism of `B` to a finite group in which `p` and
`m` are conjugate.  The hypothesis on `p` and `m` passes to their restrictions to the common
preimage of the kernel of `b₀`. -/
theorem conditions_restrict_ker {Q : Type u} [Group Q] [Finite Q] (b₀ : B →* Q) (g₀ : Q)
    (h₀ : ∀ a, g₀ * b₀ (p a) * g₀⁻¹ = b₀ (m a)) (m' : b₀.ker.comap p →* b₀.ker)
    (hm' : ∀ a, (m' a : B) = m a) {H : Type u} [Group H] [Finite H] (β : b₀.ker →* H) (g : H)
    (hg : ∀ a, g * β (p.subgroupComap b₀.ker a) * g⁻¹ = β (m' a)) :
    ((p.subgroupComap b₀.ker).range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
      ⁅β.ker, β.ker⁆.comap (p.subgroupComap b₀.ker) ≤
        ⁅β.ker.comap (p.subgroupComap b₀.ker), β.ker.comap (p.subgroupComap b₀.ker)⁆) ∧
    (m'.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
      ⁅β.ker, β.ker⁆.comap m' ≤ ⁅β.ker.comap m', β.ker.comap m'⁆) := by
  obtain ⟨H', _, _, ρ, g', hext, hker₀, hker⟩ :=
    exists_extendable_ker_le_of_restrict p m h b₀ g₀ h₀ m' hm' β g hg
  obtain ⟨hp, hm⟩ := h _ ρ g' hext
  have descend : ∀ (f : A →* B) (f' : b₀.ker.comap p →* b₀.ker), (∀ x, (f' x : B) = f x) →
      (∀ x, f x ∈ b₀.ker → x ∈ b₀.ker.comap p) →
      (f.range ⊔ ⁅ρ.ker, ρ.ker⁆ = ⊤ ∧
        ⁅ρ.ker, ρ.ker⁆.comap f ≤ ⁅ρ.ker.comap f, ρ.ker.comap f⁆) →
      f'.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
        ⁅β.ker, β.ker⁆.comap f' ≤ ⁅β.ker.comap f', β.ker.comap f'⁆ := by
    rintro f f' hf hmem ⟨h1, h2⟩
    let N := ρ.ker.subgroupOf b₀.ker
    have hN : (⁅N, N⁆).map b₀.ker.subtype = ⁅ρ.ker, ρ.ker⁆ := by
      rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hker₀]
    have htop : f'.range ⊔ ⁅N, N⁆ = ⊤ := eq_top_iff.2 fun b _ => by
      have hb : (b : B) ∈ f.range ⊔ ⁅ρ.ker, ρ.ker⁆ := h1 ▸ Subgroup.mem_top _
      rw [← SetLike.mem_coe, Subgroup.mul_normal] at hb
      obtain ⟨_, ⟨x, rfl⟩, c, hc, hxc⟩ := hb
      rw [SetLike.mem_coe, ← hN] at hc
      obtain ⟨c, hc, rfl⟩ := hc
      have hx : f x ∈ b₀.ker := by
        rw [eq_mul_inv_of_mul_eq hxc]
        exact mul_mem b.2 (inv_mem c.2)
      rw [show b = f' ⟨x, hmem x hx⟩ * c from Subtype.ext (by rw [← hxc]; simp [hf])]
      exact Subgroup.mul_mem_sup ⟨_, rfl⟩ hc
    have hcomap : ⁅N, N⁆.comap f' ≤ ⁅N.comap f', N.comap f'⁆ := fun x hx => by
      have hx' : (x : A) ∈ ⁅ρ.ker, ρ.ker⁆.comap f := by
        rw [Subgroup.mem_comap, ← hf, ← hN]
        exact Subgroup.mem_map_of_mem _ hx
      have hmap : (⁅N.comap f', N.comap f'⁆).map (b₀.ker.comap p).subtype =
          ⁅ρ.ker.comap f, ρ.ker.comap f⁆ := by
        have he : (N.comap f').map (b₀.ker.comap p).subtype = ρ.ker.comap f := by
          ext y
          refine ⟨?_, fun hy => ⟨⟨y, hmem y (hker₀ hy)⟩, ?_, rfl⟩⟩
          · rintro ⟨z, hz, rfl⟩
            have h3 : (f' z : B) ∈ ρ.ker := hz
            rwa [hf] at h3
          · show (f' _ : B) ∈ ρ.ker
            rw [hf]
            exact hy
        rw [Subgroup.map_commutator, he]
      have hx'' := h2 hx'
      rw [← hmap] at hx''
      obtain ⟨z, hz, hzx⟩ := hx''
      exact Subtype.ext hzx ▸ hz
    exact ⟨top_le_iff.1 (htop ▸ sup_le_sup_left (Subgroup.commutator_mono hker hker) _),
      f'.comap_commutator_le_of_le hker htop hcomap⟩
  refine ⟨descend p _ (fun x => rfl) (fun x hx => hx) hp, descend m m' hm' (fun x hx => ?_) hm⟩
  have h1 : g₀ * b₀ (p x) * g₀⁻¹ = 1 := (h₀ x).trans (MonoidHom.mem_ker.1 hx)
  show b₀ (p x) = 1
  simpa using conj_eq_one_iff.1 h1

end TwistedAlexanderB
