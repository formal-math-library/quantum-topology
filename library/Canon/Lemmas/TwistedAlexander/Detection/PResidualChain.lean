/-
The chain of the p-power index normal subgroups and the residual they cut out.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Chain
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Normal subgroups of prime power index

For a prime `p` let `pStage p G n` be the intersection of the normal subgroups of index dividing
`p ^ n`.  In a finitely generated group these have `p`-power index, consecutive ones differ by
abelian quotients of exponent `p`, and their intersection is the `p`-residual.  When the
homomorphisms of every stage into `ℤ/p` lift to `ℤ`, they form a chain for representability.

* `TwistedAlexanderB.Detection.pStage_commutator_le`, `exists_hom_zmod_ne_one`
* `TwistedAlexanderB.Detection.hom_apply_eq_one_of_mem_pResidual`: integral homomorphisms of a
  stage kill the residual.
* `TwistedAlexanderB.Detection.isChain_pStage`
-/

open VirtualFibring
open scoped commutatorElement

namespace TwistedAlexanderB.Detection

variable (p : ℕ) (G : Type*) [Group G]

/-- The intersection of the normal subgroups of index dividing `p ^ n`. -/
def pStage (n : ℕ) : Subgroup G :=
  ⨅ K : {K : Subgroup G // K.Normal ∧ K.index ∣ p ^ n}, K.1

/-- The intersection of all stages. -/
def pResidual : Subgroup G :=
  ⨅ n, pStage p G n

variable {p G}

theorem pStage_le {n : ℕ} {K : Subgroup G} (hK : K.Normal) (hn : K.index ∣ p ^ n) :
    pStage p G n ≤ K :=
  iInf_le (fun K : {K : Subgroup G // K.Normal ∧ K.index ∣ p ^ n} => K.1) ⟨K, hK, hn⟩

instance (n : ℕ) : (pStage p G n).Normal :=
  Subgroup.normal_iInf_normal fun K => K.2.1

instance : (pResidual p G).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

theorem pStage_antitone : Antitone (pStage p G) := fun _ _ h =>
  le_iInf fun K => pStage_le K.2.1 (K.2.2.trans (pow_dvd_pow p h))

theorem pStage_zero : pStage p G 0 = ⊤ :=
  top_unique <| le_iInf fun K => (Subgroup.index_eq_one.1 (Nat.dvd_one.1 (by simpa using K.2.2))).ge

theorem pResidual_le {n : ℕ} {K : Subgroup G} (hK : K.Normal) (hn : K.index ∣ p ^ n) :
    pResidual p G ≤ K :=
  (iInf_le _ n).trans (pStage_le hK hn)

/-- A homomorphism to a finite `p`-group kills the residual. -/
theorem pResidual_le_ker {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P) (σ : G →* P) :
    pResidual p G ≤ σ.ker := by
  obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.1 hP
  exact pResidual_le inferInstance
    ((Subgroup.index_ker σ).symm ▸ (Subgroup.card_subgroup_dvd_card σ.range).trans hn)

variable [hp : Fact p.Prime]

/-- A stage has index a power of `p`. -/
theorem exists_index_pStage_dvd [Group.FG G] (n : ℕ) : ∃ m, (pStage p G n).index ∣ p ^ m := by
  classical
  have hfin : {K : Subgroup G | K.Normal ∧ K.index ∣ p ^ n}.Finite := by
    have : Finite (G →* Equiv.Perm (Fin (p ^ n))) := by
      obtain ⟨S, hS⟩ := Group.fg_def.1 (inferInstance : Group.FG G)
      exact Finite.of_injective (fun (σ : G →* Equiv.Perm (Fin (p ^ n))) (x : S) => σ x)
        fun σ τ h => MonoidHom.eq_of_eqOn_dense hS fun x hx => congrFun h ⟨x, hx⟩
    refine (Set.finite_range fun σ : G →* Equiv.Perm (Fin (p ^ n)) => σ.ker).subset ?_
    rintro K ⟨hK, hn⟩
    have hpos : 0 < p ^ n := pow_pos hp.out.pos n
    have : K.FiniteIndex := ⟨ne_zero_of_dvd_ne_zero hpos.ne' hn⟩
    let e : G ⧸ K ↪ Fin (p ^ n) := ((Finite.equivFin (G ⧸ K)).toEmbedding).trans
      (Fin.castLEEmb (Nat.le_of_dvd hpos hn))
    refine ⟨((Equiv.Perm.viaEmbeddingHom e).comp (MulAction.toPermHom (G ⧸ K) (G ⧸ K))).comp
      (QuotientGroup.mk' K), ?_⟩
    show MonoidHom.ker (MonoidHom.comp _ (QuotientGroup.mk' K)) = K
    rw [MonoidHom.ker_comp_of_injective, QuotientGroup.ker_mk']
    exact (Equiv.Perm.viaEmbeddingHom_injective e).comp fun a b h => by
      simpa using Equiv.congr_fun h 1
  have key : ∀ s : Finset (Subgroup G), (∀ K ∈ s, K.Normal ∧ K.index ∣ p ^ n) →
      ∃ m, (s.inf id).index ∣ p ^ m := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | insert K s _ ih =>
      intro hs
      simp only [Finset.mem_insert, forall_eq_or_imp] at hs
      obtain ⟨m, hm⟩ := ih hs.2
      have := hs.1.1
      refine ⟨n + m, ?_⟩
      rw [Finset.inf_insert, id, pow_add, ← Subgroup.relIndex_mul_index inf_le_right,
        Subgroup.inf_relIndex_right]
      exact mul_dvd_mul ((Subgroup.relIndex_dvd_index_of_normal K _).trans hs.1.2) hm
  obtain ⟨m, hm⟩ := key hfin.toFinset fun K hK => hfin.mem_toFinset.1 hK
  refine ⟨m, ?_⟩
  convert hm
  rw [Finset.inf_id_eq_sInf, hfin.coe_toFinset, sInf_eq_iInf', pStage]
  rfl

theorem finiteIndex_pStage [Group.FG G] (n : ℕ) : (pStage p G n).FiniteIndex := by
  obtain ⟨m, hm⟩ := exists_index_pStage_dvd (p := p) (G := G) n
  exact ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero m hp.out.ne_zero) hm⟩

/-- An element of a stage outside the next has nontrivial image under a map to `ℤ/p`. -/
theorem exists_hom_zmod_ne_one {n : ℕ} {x : pStage p G n} (hx : (x : G) ∉ pStage p G (n + 1)) :
    ∃ χ : pStage p G n →* Multiplicative (ZMod p), χ x ≠ 1 := by
  obtain ⟨⟨K, hK, hKn⟩, hxK⟩ : ∃ K : {K : Subgroup G // K.Normal ∧ K.index ∣ p ^ (n + 1)},
      (x : G) ∉ K.1 := by simpa [pStage, Subgroup.mem_iInf, and_assoc] using hx
  obtain ⟨m, hm, hKm⟩ := (Nat.dvd_prime_pow hp.out).1 hKn
  obtain rfl : m = n + 1 := by
    by_contra h
    exact hxK (pStage_le hK (hKm ▸ pow_dvd_pow p (by omega)) x.2)
  have : K.FiniteIndex := ⟨by rw [hKm]; exact pow_ne_zero _ hp.out.ne_zero⟩
  have hQ : IsPGroup p (G ⧸ K) := IsPGroup.of_card hKm
  have : Nontrivial (G ⧸ K) :=
    Finite.one_lt_card_iff_nontrivial.1 (by
      rw [← Subgroup.index_eq_card, hKm]; exact Nat.one_lt_pow n.succ_ne_zero hp.out.one_lt)
  have := hQ.center_nontrivial
  obtain ⟨z, hz⟩ : ∃ z : Subgroup.center (G ⧸ K), orderOf z = p :=
    exists_prime_orderOf_dvd_card' p <| ((hQ.to_subgroup _).card_eq_or_dvd).resolve_left
      fun h => not_nontrivial_iff_subsingleton.2 (Nat.card_eq_one_iff_unique.1 h).1 ‹_›
  let Z : Subgroup (G ⧸ K) := Subgroup.zpowers (z : G ⧸ K)
  have hZc : Nat.card Z = p := by rw [Nat.card_zpowers, ← hz, ← orderOf_injective _ (Subgroup.subtype_injective _) z]; rfl
  have hZn : Z.Normal := ⟨fun a ha g => by
    rw [(Subgroup.mem_center_iff.1 ((Subgroup.zpowers_le.2 z.2) ha) g), mul_inv_cancel_right]
    exact ha⟩
  have hle : pStage p G n ≤ Z.comap (QuotientGroup.mk' K) := by
    refine pStage_le (hZn.comap _) (dvd_of_eq ?_)
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective K)]
    refine Nat.eq_of_mul_eq_mul_left hp.out.pos ?_
    rw [← pow_succ', ← hKm, ← hZc, Subgroup.card_mul_index, Subgroup.index_eq_card]
  have : IsCyclic Z := isCyclic_of_prime_card hZc
  let e : Z ≃* Multiplicative (ZMod p) :=
    (zmodCyclicMulEquiv (inferInstance : IsCyclic Z)).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hZc).toAddEquiv)
  refine ⟨e.toMonoidHom.comp (((QuotientGroup.mk' K).comp (pStage p G n).subtype).codRestrict Z
    fun y => hle y.2), fun h => hxK ((QuotientGroup.eq_one_iff _).1 ?_)⟩
  exact congrArg Subtype.val (e.injective (h.trans e.map_one.symm))

theorem pStage_commutator_le (n : ℕ) :
    ⁅pStage p G n, pStage p G n⁆ ≤ pStage p G (n + 1) := by
  refine Subgroup.commutator_le.2 fun a ha b hb => ?_
  by_contra h
  obtain ⟨χ, hχ⟩ := exists_hom_zmod_ne_one (x := ⟨⁅a, b⁆,
    Subgroup.commutator_le_self _ (Subgroup.commutator_mem_commutator ha hb)⟩) h
  refine hχ ?_
  rw [show (⟨⁅a, b⁆, _⟩ : pStage p G n) = ⁅(⟨a, ha⟩ : pStage p G n), ⟨b, hb⟩⁆ from rfl,
    map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

theorem derivedSeries_le_pStage (n : ℕ) : derivedSeries G n ≤ pStage p G n := by
  induction n with
  | zero => rw [pStage_zero]; exact le_top
  | succ n ih =>
    rw [derivedSeries_succ]
    exact (Subgroup.commutator_mono ih ih).trans (pStage_commutator_le n)

omit hp in
/-- The residual of the quotient by the residual is trivial. -/
theorem pResidual_quotient_eq_bot : pResidual p (G ⧸ pResidual p G) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [QuotientGroup.eq_one_iff, pResidual, Subgroup.mem_iInf]
  intro n
  rw [pStage, Subgroup.mem_iInf]
  intro K
  have := K.2.1
  have hle : pResidual p G ≤ K.1 := pResidual_le K.2.1 K.2.2
  have hmap := (K.2.1.map (QuotientGroup.mk' (pResidual p G)) (QuotientGroup.mk'_surjective _))
  obtain ⟨k, hk, hkg⟩ := pResidual_le hmap
    ((K.1.index_map_eq (f := QuotientGroup.mk' (pResidual p G))
      (QuotientGroup.mk'_surjective _) (by rwa [QuotientGroup.ker_mk'])).symm ▸ K.2.2) hx
  simpa using K.1.mul_mem hk (hle (QuotientGroup.eq.1 hkg))

/-- A homomorphism of a normal subgroup of `p`-power index into the integers kills the residual. -/
theorem hom_apply_eq_one_of_mem_pResidual {L : Subgroup G} [L.Normal] {m : ℕ}
    (hL : L.index ∣ p ^ m) (Θ : L →* Multiplicative ℤ) {x : L} (hx : (x : G) ∈ pResidual p G) :
    Θ x = 1 := by
  have : L.FiniteIndex := ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero m hp.out.ne_zero) hL⟩
  have key : ∀ k, ((p ^ k : ℕ) : ℤ) ∣ (Θ x).toAdd := by
    intro k
    let χ : L →* Multiplicative (ZMod (p ^ k)) :=
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (p ^ k)))).comp Θ
    let Φ : L →* (G → Multiplicative (ZMod (p ^ k))) := MonoidHom.pi fun g =>
      χ.comp (MulAut.conjNormal g).toMonoidHom
    let K : Subgroup G := Φ.ker.map L.subtype
    have hΦ : ∀ (l : L) g (h : L), Φ l ((h : G) * g) = Φ l g := fun l g h => by
      show χ (MulAut.conjNormal _ l) = χ (MulAut.conjNormal g l)
      rw [map_mul, MulAut.mul_apply, show MulAut.conjNormal (h : G) (MulAut.conjNormal g l) =
        h * MulAut.conjNormal g l * h⁻¹ from Subtype.ext (by simp), map_mul, map_mul, map_inv,
        mul_comm (χ h), mul_inv_cancel_right]
    have hK : K.Normal := ⟨fun a ha g => by
      obtain ⟨l, hl, rfl⟩ := ha
      refine ⟨MulAut.conjNormal g l, funext fun g' => ?_, by simp⟩
      show χ (MulAut.conjNormal g' (MulAut.conjNormal g l)) = 1
      rw [← MulAut.mul_apply, ← map_mul]
      exact congrFun hl (g' * g)⟩
    have hI : ∃ j, Φ.ker.index ∣ p ^ j := by
      let Ψ : L →* (G ⧸ L → Multiplicative (ZMod (p ^ k))) := MonoidHom.pi fun a =>
        χ.comp (MulAut.conjNormal a.out).toMonoidHom
      have e : Φ.ker = Ψ.ker := by
        ext l
        refine ⟨fun hl => funext fun a => congrFun hl a.out, fun hl => funext fun g => ?_⟩
        have hg : g * (g : G ⧸ L).out⁻¹ ∈ L := by
          refine (QuotientGroup.eq_one_iff _).1 ?_
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', mul_inv_cancel]
        have h := hΦ l (g : G ⧸ L).out ⟨_, hg⟩
        rw [inv_mul_cancel_right] at h
        exact h.trans (congrFun hl (g : G ⧸ L))
      classical
      have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
      refine ⟨k * Nat.card (G ⧸ L), ?_⟩
      rw [e, Subgroup.index_ker]
      refine (Subgroup.card_subgroup_dvd_card _).trans (dvd_of_eq ?_)
      rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_mul]
    obtain ⟨j, hj⟩ := hI
    have hKi : K.index ∣ p ^ (j + m) := by
      rw [Subgroup.index_map_subtype, pow_add]
      exact mul_dvd_mul hj hL
    obtain ⟨l, hl, hlx⟩ := pResidual_le hK hKi hx
    obtain rfl : l = x := Subtype.ext hlx
    have h := congrFun hl 1
    simp only [Φ, MonoidHom.pi_apply, MonoidHom.comp_apply, map_one, Pi.one_apply] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
  refine Multiplicative.toAdd.injective (Int.eq_zero_of_abs_lt_dvd (key ((Θ x).toAdd.natAbs + 1)) ?_)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.out.one_lt)

/-- **The chain.** If maps of the stages to `ℤ/p` lift to `ℤ` and the residual is trivial, the
stages form a chain. -/
theorem isChain_pStage [Group.FG G] (hres : pResidual p G = ⊥)
    (hlift : ∀ n (χ : pStage p G n →* Multiplicative (ZMod p)),
      ∃ Θ : pStage p G n →* Multiplicative ℤ,
        (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod p))).comp Θ = χ) :
    IsChain (pStage p G) where
  antitone := pStage_antitone
  finiteIndex n := by
    have := finiteIndex_pStage (p := p) (G := G) n
    infer_instance
  normalised n := fun g _ h hh => (inferInstance : (pStage p G n).Normal).conj_mem h hh g
  separated x hx := Subgroup.mem_bot.1 (hres ▸ Subgroup.mem_iInf.2 hx)
  radical_le n := fun x hx => by
    by_contra h
    obtain ⟨χ, hχ⟩ := exists_hom_zmod_ne_one (x := ⟨x, charRadical_le _ hx⟩) h
    obtain ⟨Θ, rfl⟩ := hlift n χ
    obtain ⟨_, h0⟩ := mem_charRadical_iff.1 hx
      ⟨fun y => ((Θ y).toAdd : ℝ), fun a b => by simp⟩
    refine hχ ?_
    simp only [Int.cast_eq_zero] at h0
    simp [h0]

end TwistedAlexanderB.Detection
